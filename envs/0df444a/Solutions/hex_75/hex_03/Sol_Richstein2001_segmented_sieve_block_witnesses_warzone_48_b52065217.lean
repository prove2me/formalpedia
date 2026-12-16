-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065217
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:39:56.748542+00:00
-- url     : https://prove2.me/submissions/d5dea84b-be1e-4699-9bb3-d2e83156ec7b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065217. Every even n in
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
  0xa302c006c08103490006e4802608004bd015b30803a0806e3b015774805421a7ac002a0810a750003008012046b84000c08010e701ed2c806201b200005a09460c001624eca00030080051702d5408020080028700f580801e0803eef00061c80242cd2ec00ee08013af29472080380295d0013c080002b06c138c12c080024b74022084dc080e16d0054c881c00806443000468802608cbc4500008c80181f07e4003c08000c508001cd03a54d007608083ff012b58800608006df1f9b6c80060809c49000330809208071e100175c8012080014b01cce8801e08003cbb4a22c806a080095f0599888024080b1dd0078f08032080298300107c8016489d80000608042cb0004bc807e33205800060811d31000744802a186888000223746400040805d0b005ebc8054081ce8b001c4480740e732c001e0800b47263fc080540700e800640800397ac41f080380800b290040a080180809343000770803a03deb41622,
  0x8004c167dfb8802c0805ea5000d60809408004a302065880062e3d7c0068a7ad540076080002b0ef5b080960819f4f0003848110019784001c0800a9f005c94807a080417700081880300b7cc8001c249420003e080526d00161c821c0800f3100571c829808012df0229ec8152080442904fcd880fc2021e0001c08170bd001458800c8268f0001208003e51fb54c801a0800dd308f4b880dc139a400050082d8fb0002608028080013901d1908048080071345114080328b400c001c08023c900063c803c0cbf7c002ad41a98000808bcb5500006880106c33a80092080c0d30001f4806c08000a32dc85480ea047ff8016e10618c002e0800c077f63208038b828b000b408009550d8fb881f208381550002fc80be03481800de836454021e080b98900097081020802b4b08708c801e0736900004359478007e0800a7f063dbc800ea908100088080157d0492008036,
  0x822fbb0002708114080327b000ca880202c4478009686b09c046c08000ad01a6dc8018d0fbe40024080033d009fcc800e8b24d00034080100f0012488014080052901054080d0080298f002ca0800e08008bd0022ac800c6c171400220800abd048318800206fbe4002a329110000a036a8c001a0801aad04458880660dae9400c002cc14001208005e795a53882d42763f0013e793194007408017b31d9884800a0800e1d29ef68809008001cf16ef78803c080092302d7e0805a05be840020097274b00001c8004080122b02f2bc801a0800ad90b1250803c085420b000058811208000bf080015d0694450266082fb7300008882e608000d3018c3c80060a85700018080007109e7c0807e08011ef00d3a4800247abc00016026b1400c813fedc007e198fe800120ba8dfd000004805a0572f000460824c1f000e94804808005fb0a2c24800e13fcd800d60800ec300bc94802a,
  0xc252000327b9484001c0882cc0012080017b015ae0806e08000470800071a1eec500460800a99102318801e080a5f700c0e4801e180000b080006b21b4c1003e08075fb0112cc810608b0d5500004883b0c4ecb800600800d55031438800a0a74e4000e082ec49000128808810d56800860719840016082e44d0001e080080801319004090801608037f7001194803c080099b0a6cd480960800cb32ae04080c21c59ac00d827ec140072d4eaf8001008000fb4774f8805408bf200036080089b2c604c8060096408f00000c80060801d7d124c38810e0800251070a1c80c2080008308aad88024082fdd3000140802208001df00df4480681451bc00160800059122a00800201f94c002808089fb000da4805c28343c003a08000e301ae8080420881f5300002480a408085a50001b48034080177b02c9f480b40800c730343bc80680802149000f5c806a4c05c000145bc3a801965e383c00de01d61001b0,
  0x3a090000ca79ea8007c03c480003c756348001801990800f60814f4500041480180805e31006984802608173210007d0804008008ef0799b080080867d710000e08076080058f24624c80320806341003250808a07cd0c00541e61b40006028b08007206ade4003408003710070d48122080083f007318804e057dc4002a1c76380018061588002a081e33b00017c802a0666d0026a0c801402aa080079f26c1d880ce081dc510000bc80be0807d1b01173080b470bcd8000c08003df027c90803e4ab0c40046058a880038026468001608008db0735b48068080025700a7848006080002908001cd18ac9100285029e0003c021048002601bf5c000a0805df10060a880a4080077900ff4081181ca0d000ec08062ad00042880660801f0d01ed84831608031f7052bc080bcbe1c1800dea0549c0018090a6c002207ff68009c,
  0x8008dd0168608060950fa000140805623018fc8802e18b4cc00140b4e8c00100800e1d00c7ec801e08024fb0bfb08801827c5e80026081d2c100034c801c0800dcd087924805a08010c902c1f080a8080690b010da0809c080063d013ea882901b3f28057608013df01fef48064080259f012a7480320a34f59000010801609216c001811c0040024080219714c724801808004c16e0e448024080014b0800151014d0d00302fdb1c0024074574000e0800a39003a3080041a6868002a08000472148fc806c0aa274005a081aa710017888006142164000e0215000066086301900007480421e4010003008fc7f9000010801838222000a0955320000808000e301a1d0803a046344001a027cc80058182d4801ac080006b04a920805a53c92401720802dc70020588540080fe69002748802c080c4cf000490800c0800509009da88034136b30001a08007090683b48036,
  0xea3180104080116f008b40802a09ea2c01da08a8380078080c02f0012c880de08002ef009a4c832a081a7d100129881a40846c31000230800c0804dcf000358802806d6f800c60820437000a14804e08a420000c080017f343de88002086f32f0000d4801608735cb0000a880064ede3c00860800427302a8080107d0fa0000c661b180020130168013018f5e8001e48b94c0018080112d0361a48152a4945800e41bcd9003a809008001c8083247d000050801c40e888004812955800900f0fa8000e080403f001eec80281e0edc007287ca980038536548007c080065b199e90800601dc64008c34ba7c0034080c85300012c801e080009708000ef0a552900540802d8905c220806c0800161130608800c08b11000300ec370000849b3800036181cc400221c2390007a080017f07c18c8120080050b0135d4805e,
  0x8042c5003f94800c081524004e0803c11005200800a090d483000054804a36e948004c4959c000140807685000418800a56f5d4008408001bb78864c800c08023c50139a4803208006a362b900804e080091d00805c800a0804e1d0062708020042a10004e082c6030004c48036162d28001c0804d410263d0803c14d168009664f07400c89b6fd4008e08466e100018080aa01e7340072456ab8002213971c00ba08055001e6081dc890001bc818e0815a4b0002388304080025101512080146bf5480030080021d9e9c18804c0809b630076808054552c78005608982030000a4800c080687100035c8136068e9801980800bcf00130880560d8ea40036080534101f1e0803608076df009d4c80580800125377634804ebb4e680066a1499c000c082ed3b00066c800c0814c2300020480140241dc005427c1b4009608000c70462b0807c08d946b0000188078,
  0x80024102c0d880940804c1b005d0081467687f4002e080009708000e9242869000c08000e50bbe00800c5ae688001260bc9401460800dd5001d98800c0ffbe0000a0808c27002db480320802f510013888018081d7a10002188036080349100047c82be42ee10014e081066100039c801e083f03b0003d8802c080051b03b860801e087b2e3000044806608001a308002f900a209000a080125f0174e4807808003a901e3fc800c0396b403fe63ba400030030760000a08805030000fc805608015bb00dea0806a19be04005403e46c00420801609084ae0801a08019a3000ba4805a1f920800640800679007e90805a08056d5000bf480140804bb5004f248030083592d000484801e07a6a8004c104760001e08000590800065082a35008a084a5b10001b08002049144001c30a88400800ed72400a008000b302709c807808002bd87585c87703127b400b2080003b247ce08008080029300aeb0803a0b274c0014,
  0x804e050037cc817a0801a21019e38801619c464003c080049d015954802a080406d0015f08008080027703f400801c080061f0c8d4880ae0de30c0018024e7c00660801c3d018e70829c08097b7000248802e08015650284ac803c0802a6d000954804e0800167022548808a0800281080033b00d855002008010b100a964801208ee0cd000050801c080c773000af880241ce690003c0bf2f804163a5c14001c08005db02730c803606e8c80024083c40000e0800c5f01cce480240803c01003fc4804809b71c001e022e7000480801b5512ff808028080047f00525080f00800ad90064b080bc55a848004808074e7003c98800c974e7000367353a4006a08b410000859aca00046b97f24003209acf0012c087b4790000e881f208025e100229c80220fbd9000060d104c004e096a98000e0829165000574802e08034ff012e70800e175d240226232cf80260,
  0x80a5c500c168801208a5bd700003c8036080158333b2988038080004f1281088070080195b15106884861e120c01f20894a5f0000488056080057700394c80062688b00004080062300370880261d0854010e0800287b8b040806008007132465008048080c3110009b08082097d4c0030322c14002c0800bb90139948010b4dca4001ab8d56000281bb3d0008a081eb5d000204805a1092d800505504a8002a08061c70023ec803608024bb001aa880660233d4001ed1d760001203c8ec00160606300020642110000c08091270008a880180adc227000008807e2d566c0006080010706a400808a080080500448c80280800a8b9c474c804a026c08003020dd4800ea243e44006a02df0000c008d78000aa080235302f8cc800608000c50225e080d8357610006c07e868029a080867500127c81966c8268001a056a7c0084,
  0x80051100b838800c0869e5f000060814607a3bc0060085530900004480721844f00018080477d006d0082b008008c37d2da0810417a68800ac0800f6704ee408128081d45300053081240cfeb8008c10897001020800233007a7480a602e440003603d7f4009202293000460dba1400320806f53014d408004084ab5b000048802a08015d701cd7c8044a502b400042c4edc0008077f24007c0887dc002ca573f400160831bc1000078804e0848ed5000054800c01a9dc008c54a5c401ce46b9e001d2080061f15704480c22e29880102083d65b0001f484142c515c000a0801f99128778801e0800d0f36c6b48024081f55b0000b480200800623004174804608011d700640880b0091af800340801aab12b6a080660802f270011048026080795d0007a881b605e4bc003409603c001203f5d000140863c37000098802e0801c550008dc808a,
  0xaf646400a2283aa001ec0810ca900055880e0878df8002a3255dc001208003b94a29d0800608055f30097348018080b37d00022c80460849a51000138805a03084c005a0800a9303d92080324fb22c001e288c80004c083feff000048806e08016690021a4801e024470007203438400109197ac00620809c9d0008d88088080085f00bc28805ca5e9c001201cee0001aa080461300230c8114193da4003c0399a400ca082f81f000138803c01e600004208069b301c7f480d23f9c48008408002c50379b0802c080078b00ac48805a01bd84003a5c61f0009608009eb13041c813e080890900025880cc0800d000bc76cf5800f6235f7c00d608008bf004500816a0802ce3000cd480180800ceb2fab8c804c217bfc00180804faf011d24803c080370300354c805a0198a8001402d7a0000a04e3e40020080030503f28c800a,
  0x83ae1f000048807201b1a400785bddfc004e0807c690061f88018080144d003558802408072cb000c308020026db0000a080cf07003b7c800608119ed004710806ecf6e8c0052080095f00a5f080320800d3f0038cc8016080003d04cc80802a08040f9000d748006080224b003a20801408014a11538f8803624dafc00f61d43e000361a8b0400043199a4000c026c640030080008904961480020a59b0003c01fbf80306080008b01c384800a08177b30004c8819a16d074011809bea40134080075500650c829a0800709192838801e081013b00202c8034220e0c00129e51d000320802bfd0836248018080042d00aa54802e08044db0067e080726021cc01160824a4b0007d0803c79001800280800dd5066648803c080025904e1b08026081643f0001848028c3a61400740b632c001c0810525002124803008dc84004e08003a1004f6882fa080043f28529481e0,
  0x805471001cb4801c080546d0022ec8078044b7400487ad87c00480800fbb47562c800e025f90000470d9e800140806d7b00aa80801e0809ff500293c800a464d900012083c3400b4074bbc00321ffcc00360022a8003d20801c8103ef748030080065500233c803c0803e1103c2bc803a026b5000c2080905300288480120800a67012cc88030505f88004008000b3018bb8804205951400322b0ee00034054b2800181463e8004ed00ac400060c91e000200800fa309dc6080223029dc00060800cb50d2ff08008080009547b7c08016025d64001e0859080036080c36700024c806806afe4007c327dbc01dc05c884004002bbb4000208001990135f880640223e000364e05f4001e02a258000e0bca14002408012b90b304486303400840016080b6e300019880080800a490027988010,
  0x12a4b4003a08017b3005be080844fc3f8000608024b50113c4800e037d50039612d52c00fc080133703fb3c800a08142b50006d880025ee56c001c08010c103f18c80a2723ee8004a0800e9b1374ec80340802c59001cd4800e84b4e0001008023d5003480800e08000a708000e9022bf5002208003df3e0820805a519204002a0f7008000c080170f000c00802a0815df70020f480c6489060001266ab0c0008087657d00002c803c080489703fefc80600801345016d74802203da70001a0800e4b0cd624801c099288300000c813232a4e00186d2350402ae0801f91001a9880642534d0002c0d989800ba61ac0c0274080246b000aa4807e052a400048081762f0000f0800808b660006006c9a000120800cf1005e048042080033d00cde8806014e5e8000616e64400fa08013f90f1608806839f178002413cea00058180990000e,
  0x8225b90000d8807408010c900bcf080840200a80016080863f00057c801a08004cf660f2880186cb3d8000c080041b0048e08006070b34002a0849baf000040810208052b100049c8076080003b0ad49080500802fd105a49080f0080259d0116b0808425f23802a00800095055b2881200826f0b000e38800408006a30348c0808a87087c0078080033728b744803208000f101a138816e080011b01829c81a4886cf401c826ac4c000408009ad766aac8014261e6c000a10d220003c080050b0e60b8802a08006b9042144803c080023b0f4c2c8018080eb81004aac80420803b81024018804e080732b00285c80540800515003774802a08005270052b080740e940800281edea8002c3a00400010080006b04f1a0804e08002570a1c94804201dd0000ba0e1e4c002c1d957c00a81d4ca40024081c23b0008b4801608000d308001a526ccd1002a174b94008471db34004eaf01e80032,
  0x603bc002403adb40072080132d000ee08006080344500135480760804d6502b7e881ce07b7bc0560bfec6c0048080aa5d00019480522086980008020c08000a080010d01adb4803208b28e9000070800c080169f01cfb8809c08008710ea1008052028a1c0014083489d0004e4802a09a7ca7000020800a0800b8d001c8c8026a9ef8000420c149c006a0833ebd0000a8812204148c001e0802fdb00423880060b37f4001c0f2dcc001a0813c7f003050805808073df001c80805c080020b04ed88804608005ab45588c800e08013f302efa08004080756b0007c8805a019944004e108a38004408003d711bcc0809c080d8730053d88196080047f0034bc814a08015b5028c0881b00800985027c4880082e4258003408135a9000150820a087d14d00009c81c20256f800ba080009704d79c804abd1c7000224fc7f4000c0803b2d001644808021f65c000c08951c0052,
  0x80012561a33085e80809f9100c2608094080856d0003d8801e080157f006c9c80500890a7b00003480160801877007e9080323f0854003a0800f47021978801a06b7dc0030089c78b0000bc80f005839c001c080120d26cba480540815eb300036c800602749800900218e8004e080c62300027c807a0804ab1002578804065a64800560800337025dcc804e0c280000960806fa30040b4806a080002ba7d600802a08008f91c89b48048080139d000eac810402cb84003a30ab60013a0af61c003608013f92594c0810830c79004360821cd3000ec480360243a8000e0ec15c001e099c8000220801a51011a9c803c0800821074664809e08025430ddf6880dc08016a902b4d0810408a44650000288106082c9ad00039c80560804531013d90801005da500024154848005408009550f5d00801a085deef000064804e0804b0b000470802808015370e17e0801e0513e4001e375c48006e,
  0x8008bf0225bc81a202b05002d003b0d0043a1368a4001c0806607001df480320800175104ea0803a1e5d0c01920803e11007758800208054d10011d480ae056ff80016080631d000834800e080919d00fce0800a0b50d40024080015d08001cf01613500360800b51011898800e080151f0026ec80180810b550000ec808a081102d001c4881564b133c001c0c8f640002aa44d0005a080055108005f30062450024118b64000c08002f51e553c80047540d400620801eef04b9d080c0031cd004864277d40052082022100048080421796ac003e08000b5080035908338100100802717045660803e0643ac02020800ffb0022e08038080181d002210808e01f044005a01aca0010a651c4400040280d400ec8a3eec00d8086109d00002c800a08001e700c438802c080e257005170803408000890800e8800c2d4ef000060c1f2c004808002a101253480261abe38003c,
  0x82860f0003d8801e080017b1530e4801269ac08002c080555b0008e080f43bad3800200802875015b08803408054df0019b080380814f21000760804608123e90033fc8032094f95d00001080046b52480038080187f003718808e0802e25001a7c817c080010102420c802809b2bc00309941dc0042067470001808004cf036e40802c434de8007e080e43100091c801e7d0b7000b891a4c001fa080063d002b54834e08007c90043908022080280700d9d480e0080e7d700061480285f1354001a032ea800220522b40096084cbe30000a8800cc9ada000061185b4006e082227300098880be0806f1700021c802008002b304858480100631ec003c08002091d067c800c0804d050027248032025fa8006606311c00420800f0d2255688048a28758005895b5480002ce9f8c0022459e1000080800239096980807e067e5c00280800b5d0afe8480b0,
  0x80018d00bac0802401ef4800120801e010075248026080ffd90006688040080149909a4b880a8107a78000614705400f0080152b0e5e3c809c03581400c808003a900536c814a0267100010080d06f00483080260802ce101361c80060801c090089d88004080085317211080140525e80156080042d0263548396080276d00107080220800f310d5edc801e084d32100009080260896d510000dc80280801867004d1c802c0bef540042346958007c083880001e09db3c000e671d280022080249b04530c804801f974000e0806b2d000338802e08000e509ed8480420808995007698802a24c6b400420a188000480802113062250800c08003df1f3a58801e09bfac001e0801fb50013e080600ee2600018936270003003d590000c1b3dc80110080023912078880c609438e700002c8282d38f9802e00817f8300025882d20e6d74003008099fb0002e48016,
  0x1f8b98003002ec78001c080008904cd10805a5b647c005a273cd800a2a8bc34001ac80dd00048bd89e00004080dc9d007de8808a760bfc005a05fb50000808009a34b208080540801edd001228801208002810089a4804e019ac8005a080051504757c8018080154301532c800611aff8006c080076d009c5083a831af0003120800035172294801802ff3c0004d1910c006e6e481800048e5240005a2c718c005c080079fc4c38480640af4dc01260804273019bc080183280b00024081563d0017b881ce051b1c001e502cb0000e0804c150003f480120352d000700807f3d0176d08086080008301b40c800a08185810007b08020036dd00078093080009a0801a3519bbf48266080058128a9808322080003d393e4c800e190760004e01ed6400301ed4bc004e0800035080028d09900900421dcef40022,
  0x82d683000110801e0e654c002208016250014108002033e8c005ec3a83000240232f8002a08003c7089e8c807e0804799000948801402c27000a216786c002a1ca3f80048b91c2800404c92480066080ae13000294809e0fe3e0026e0808aa30034bc806c0819b7d000144802004603c005a08088610032788028080028d2c58a8803c08000c50800101015bd1002a5e19f40038da873c0070080026900a26c80480800dd508aaec821e080055d1147408012080ace7008e9c804e08000fb0426808084850a780028082329f0001f8801426d800000a0829f8d0002c480240800e6b012474800601a3e8006008007270037c880e60800be1274b4c80ea01ce88002e02699400360800f7f4ebc70800808004550f9b2080be08040a30003e480140800107041c2480f60802ce300065080280800611a0638081c801c3b003967c38cc0042085986d0000c080ea080575f015e348002,
  0x24ad800f09809c8001608005cb7913c48014080a2bb0004dc80a008000bf0177248042082b8e3000b408078282b7000120c6684002c080051b1dec5480460800a619a3ea8811005810800100800515015888800c247dd000660801b910733ec805608001cf00b158807c08418db000480829a080061100dee4802c8831fc00a00802821000ffc827008048b90048fc800e080006702eaf8801c08000f1034f808002764f5c004c080122343167c80ce066b18002408005cb00be008030028a600066089931900010482342f3224000497d214000c0e5efc000e081a957000e30802805436000d808354050000f082a80648200102881c84005e0889e000240825bf50000d880240800167022350800e09332df00001c8018bc69ec008408017a50038bc80a8462fdc0154580fec005a1af01000de0804bd900b6ac82c0245594002865ee6c001a,
  0x8025810cbf38806c080f58d0001108082080557900d77c800c08000e90182dc803808010b10205e480360b6548010008003290061f880329080e400f40801d3f0e9424804e08031190054f08026080e40b0058fc801648a42800f8080049300903882be07106c031c030c2400c00802e39002db48030080063d004404801a080cf370009e0802408fb88001e08017b3020a1c801808005ad0054d4800a0339d800727cc7f40072080de0b0016b0805c0877729000068801c08000c7014520802004eb20005a0806a6701a59c80880745a400da0800dfd00107880820bf1240014080556300092c8034080095f029acc800c13f8840014080078b159d4c811408000f10722b480700801997000d5c8044051f140156074c48042606423400a2114b98004c080085f39d230800208001c1008d5c800c0493240040a0674c00a2080a0db000a508012080102b0128c48084a3715400b6,
  0x8005091d2bb0800a080b5df00027c800608a8bff000030800e0bd18400b408dd4bf00001c809c154dec005839d764007e083219100031880b6047b6c016c08005170071648302080031313bca0802e7c338c0102a92300014c081cd290010b880660b7d44d0000048010080038b0c33b4800e20ab600070080004f030180803006972000480802615000b10821208411c100018480060805a1f0008208004140628001208007730042b4804e226488005a0802db5001194801408008a5001ff480f0080048100bf548016566910000218df0c001c0830e65000594803c09d89c002404d6dc0036094c6800140804ac3014da081b60593440120080ab110008a480a6c98e0800306529380096080711500078c804417f3cc007c1fab7400125c6a78002a044c34000608006a367e64880ae05e20c00080806f1f003344800a080cb3b0091988188,
  0x80092b006a18800c02c4e0008e08156590006e4809038229c000208173b1000e60800c0802849000b388124080035917d60080fe0807bb30005d486ae080109d038f388006080655300088c80101a1d8c0036080f72d0023d0801408064ab008a38803a01c0ec000c08000fb173ea4804e081bfef0000c0800808183a10005508066a95e3c00641bc1d4002004a5cc0004082abbf0000cc8020080035500dcb4808208bdd00012a15fbc0006080158f0a12e08006080040900b784800e08b3d8001e121a3c0006084b4bb0000508004067ba800506395f8018c068510033c0800bfb1d38a88004080089fbc6a90807a0b5864000a08f49e1000048800e4cb34400d20804e2b000338802222fbe4002a08000d305e59080bc08018eb00a26882f80802e3f00073880e408000b563bbe0806c080010f14d558801414bd20000c080028100d5e88040c4bc18001a4d132c0012,
  0x8047170006048052095953500001880300800e8f0050288078080061717eff8800c08036d1013e30804245ed24007a08021d7001478803c036ec0002846dbb00026bbc7bc000a0803029001dd080aa08001510800581020b4d00a61868100158082a5b90007c080726d1264000a740e9800b00802be70005488046030ef40014a32e6c0054081ba7f0000ec83460802ccf052080804a08c777500004480221e3678000617d2c40056080015102aad080222ab0c4001e0806a2b020af080ae088c6ed000024801e8143c800540462f00042080085d5f478c8318080642b01020c80020350380016c319bc00320800d13021f28805a080069d2e62a480401d700c00840807489000924806808013bb007b4c801c08011590231b48048080cce5000a2c80680801b311a99b4805408baf4d00002c802e5f64c000020f652c000c0800d3d00a33c8142080346d004fe08008080125f00c9d0806c,
  0xfaf9c019208012d100d240802e08006650070bc80440803e770213ac80fca9f81c000a08004630078f080c808005ad0373c08082020c4c006e08003775f5960802808010e72894708026032b84002eb1a188007e09117c000c0800c5f0028a480240d5324002a08000ad048a08803602115c00e001b4b400d80800eb76a537c801c080055700e58c80a208465890004e08024080055d4e5e08802a0800fad358e5480a208033a30039008114048af800ea080014b08003770242f500560801ba7001298813e14983c009008001af08fd5c8030080d925000e9c80160b3910007e0f9c3c000c0807e0501269c800c05f30400ce08024430949e88192751da400520816d330007e080661ab89c037e082f65d0001c8806e080074f01d8648028084f29b00009c801e0803307032c70800e08039a7002434804c093231100000c803808060cd007bc4801808aa44f00007480521801c800140800515011d50814a,
  0x809809009d08801e0803af3003da480020800ffd10bb68800c080009711b1908010080065b0fd4d080fc08010bb002b08803e0815db10006c4802e07c74000620c46fc0024034dec005e0801db7000e2880327b80ec00180803d0d009bd4827608005fb066ba8804e27e78c00460804ab1002a30800c267978000209970c00ea080649f000620804c2e37e800500cda48018c15a3100202c5034c016e04047002600ee4f0000408807cb0000a880120801237047cac80487603ec004e0802c3900c198800c080065320dc00800c080243d019ff880aa080141b09862c803a08000df2c68e080140b8378006a080137b1be45480b6080013d00d9a88090a4079800180800959002f78800c81f010000432e698037ea836cc006608004d535c28080320847adf000064801e021160003002ab80002e0556740068081c8fd0003f4805408045ef0050bc81a4,
  0x800b03003c308032080a3ff005be48040083d7350000848012080085900bce8804a2fbc0400f605bf180028039fa80030504d6800d408000e90214d0809a080006d081f8481f437bae400f002315c000a08000292a5be080ae054144005a2ab2b000f002331000d41a6fa8016c080098f0655b081e808007270188e080340814080018585a38003e082fe2b00035c80462fbd40004804c5f00026080275f075ea480481024c4001e1a96d8006008005170d2f9880040800115080016f01797100120ab41401160800d3d4d470081860809aff00022480180804c0f004a84853808012290229448014081f90d00011c8054023374003a08000c56be770800c084c6ff0002b8809e08b51f500008c805476d06c001208002951d4fb080fa7bb544003824035c002e08050b702e9b080080ac360002a30d5ac001891a7ec002414e87400a6,
  0x12e6e8001e39ff6c019a030c28011a081ca030002cc850201b6000224081c09f0002d8805a0447c4004608aa3b7000018800c0800cf703a0e080560802e190aebb480360801b3700498880462061b400425e9ae80012329244006e08003cb0183988040080654d007c6880063a71e4001e08000fb080020901b451003e0801231002c7480ca0857181000120801e38ff34008a0800f31036c908036062754008008007bb003dc4806a40fef0001e0bfa0c001e082d27d00088880140999d6900001080b4080518900dda8800a08025b1000c24802a08004450041a0802a080010f5fac3c80e6080594b004340803417a4680008680e18002401c880001608007c30d6ca48072075390031a180e6c01ae7570e000d83e5a700140092b81b000010801c077ef801d62b2c7c001cd6266c000808019b1002d048024b713ac00900265040046,
  0x5ca79801ca0804307021c6481200801169259bec81b0080016f0800283061abd000c080157d001bc4801cbec5e4001208037d5001bc0800e358c1c0046041328001ac11da403f6080019161a67880d20f5b1c005a0802c9f0061a0805208392690002f4800608001eb05c2b0804a08001670ff6bc80101926fc00f004b924000289b6e8000c0800119010840803a080107b0392f480e40806d250017ac80300801fff006204805c2b523c00be912b70000c0800a39076e488048159108002ca35e90020808223bd0011a080ce081428b00032c810c080e5cf000bac80ce080007f08002831384110010080611b0018f0832008056f300425080b80d434001b001a5e00044db660800282b2df8003e1fa0a4004e0803f0b00097080100811617000150805a22647c0026038830001c05575800020804bbb000f5c800c08008530792c48012080be9f000238804c080010707d1c0800c,
  0x808021005d8480ea026208007804f7e800383524d800180800f3102499880d8548ff8004608005f300b78480082aa34c002204e1f8001408010730031a0800c2ccc78003a080c81d000b3480aa0800095048a008070081af9b0007e08018080268f019d108014080134308a158803408005b3004560803c082a96b000bb88044080a17d0019608018080741b0042b0807e08004551f3814807229c3b0004e080098500440c805408135610005ec80f62108e00244131118004e0815605000444802c08002e3080057700e865000c4e3aac001e2a9670013208076b700143c803a8d7398001a080018d00e5cc802e0800eed01510880140b39c0028e0803491001eac84360846780030042978000208000e9080059300f43d001c0800c91017124800e10000f1036080801808005e7395570800a303e040036080281b000d50800c0803d73001668801e08002b364f43480180685d400688b409c000a,
  0x80098f00511883840804b650006908048080402b04e9008078afe570007e07aba400f20806c91000230801e08f98b1000014801208003d7523670802811b6800002080012505943480160800a7b0b0f1080840e12b80030081b0dd001c68802a0fb6640008bb4f44000a0800dc9005130806289ae540016080335b000d80821808000fb06d9f08234080c11500029880a2038d3401da0874177000110802208002a1016c2c807a082494f0000e8807e04a7f400ca08007730a53a88098847228007c08010b1002a008018080640900a830806608006f70358bc801e1d56f800089f2cc8003c08021970cf7c0805210e35400364980f00024058f38005a05c5ec004208042050004b0803e080074b25a01480060800af320f188804608008231603d4810a0801a69099d5880060800859038374800408000c52d075c8062037cf000880814a010037e081bc0800c9500622882f003e60800a6,
  0x53088000c0800551138e4080020809bcf00a894802460edec008e08100b50009d88036218094007e080387d01167082c003947000ba08001c1080026b00e615029e0800287027240803604a91c01940fdbac005e03f8d00042435e1c004ab084f8000a0800be1002604803808a21bd0000ec802204d1f0006e83a68c006a15a7a00006156ec40014a0b4ac001208f1c8026e0a830c00b0080127104e0ac801c044e14007a111f20014ed9fc8c00c2080010dc37000804001b18000320e182c000a08058d5000798802601e3ac0036048e30004c3b83c800126bc5bc001808008e11fa91c80da29a4f0005408275750001a881aaa6b63400120806ceb000d9081da790d1400060800eb100ad30800a080062b00e6048036436b90000c08002a10800493005a4900060803991016d64801e080025901a8b0812c,
  0x80003b0971b881500803fd304b8e8819a23b0f401a2080749b0005408354080a9bb000258819e0cf5f4003003d044001a0807225000ec8801608001190369fc803e08c4b6d00002080240800257dbbfd8801e0803b1b00eb94800608109b700035080e40885e8001003064800540800d691d43008014116488001e345244003a08006fb02c808804a080017502cd34806c0800a9301738c800a120648004e08016c316cd1c81ac080075702c22481b008000b501b634803a08016d9021120814608066c500034c80461f66c800325fe3f40024085b74003a08f7a800140800a7f006f808066080c763001054817402de0c022c08007eb009ec480240823e8b0002f4800e08000ad026090807e6d44c400284f4ba4005408006070036e4801e08005c90157e08038087bdb5000070808808012533e2920809e080931f002bdc80880802c590075548030d2e334015221683000180d68a00004,
  0x800a7f15187880cc0800e3b012c6082f402c8f8006c080009d0334208104080010f0acda8800c08002570122008040437e8000080803feb020c9080123710a400787b10c4001e02daa00030080008308000e301ffc1006a32996403320800c6100506880de0b71aa1000004805a0646580006080002918ac048028081ade3001554800c079f74001e08002a1b583188026080024b08002e702fa95003c080033543e89c80280e9c64009e08007db6bbf2880040240f0003c021d0800780800bf5002928839803af78015c0800295080051b00e2410016083178d00045c808a080d1bd0061808002080bc6f000724801608003e522c6b0809c08001eb176178800c0800493026100808a08009ef04cf2c80144f33dc0018c43624002e08005fb018858809806d5b8002eca94f4000636dce000380800fad0019f0801e235d8400ca080016f262920803808009250ffd1080162cd774001e0864480018,
  0x269f940090024abc00ba0801327267e1082160d6dac02e80238a402be1f7d1801b6077ae40018080058f3c49a4806231dff80004080125f004e30804a080146f08204c8006cbfdd0003608059ed014414805e7082e800029c62b40006031628007c8609a0007e080013702d9248020086beab00007c807e439b68003c180000d124ed08006cce834007e0801f1b001dd8803a0dbb04002a034620003e9a0924002e4c3c3800382b4ee8000a08000e30218ac824e06c488045608080ab002324812608001a574fcb082700808f6500349080ac0802e1f053388801a080007f44e3dc804e02ae48000c0802beb000b90802808004bd003fc080360808be100044480180802d890a9d648020992b7c001c15f3cc000620d3600012080013701311c8006071370001808151c3001440804801a5500042080015b080016105a835005a,
  0x4b444000230cfc800905ca3b80004080c97d0042f0804a01e5fc006c0800617b356b4800c61a3bc01000800119019524807802b02c005c08001c908002f5009b8d003610b66800123c7d7400160801e2500cac8806e080ba650005848028190a3400724cae38002c08000592a5320803c080052f2591188046080501b003a8c802a165f78008051d3e800b20802b3f01476c81267706e804220800a570065fc803a08007270032a080980800b890787108318080010d8a53c08040080b5bb00a440801e05cebc00020800e9b37ff00804e080cc2300046c8016087618002608da9a100001c8018c3d774003a08000f1418728800c0807b010061b08038080fb2f000d4080d8081357f000170803a08006df08a9848048081602500114c800e0efef00004180fa8001202a24c0080044fcc001885b32c00100800a3d02b554802a08000430a82a0801208072c7002844800c,
  0x801fe100b99c80280810a83000e9480060800c073342d880480800409022e48805c0227b0015c0800c1109ada8808e50d3e4000c0861f9d00002480e00829dc01ba080048b366ff08026044474001008189010001d4806c08016af184c44800c0800599bb134c81160b40081000008835a0f5a6400844c1f24014a0fadd80030080b5df000398800405085000060697bc00080801a691a0744800408000ef080026502e68d002a1bb02800740f43d000165fc124002414505c002a08004cf0043f8804e0a940400360804e0500036080980801aad00313080400800185064ef0805002bf1001781655a001c815bfd000900800419765810803204769c005a2226b8004209676f90000148388080026b00ce6480c2080260b000bc08028055b30000e35699c007e0847d370000888004080160f009450802093e5300030086e9d10000d0802a68fdac0040,
  0x80023b0161ac81340813363000a6c80dc083f0a300005480e6080363500833882d60813991000694821c08285c1000b3c80220820bc7000270803e080082731e4e4800a080033d00fb4080900476a0005007de00010e0afc7c01200f92fc0016080004308002690c88390024080025723145080360f9a2c0008080036dac12848052080008302e170800604f4ac0050027c7c00040315e400180809bbd0096848078086244f0000248060292ddc0080cef294000a090b4210000488026083a2010001cc807016d0c400442690e400580801343002e44804a080007108001df1156d1003a08037450006cc803208024af002f08857a080109d0540cc822e08028f7001d88806e08045f501b7c480164140c00008032b900012080a5430008e4800608001b701f00080244fe3b8004608009a3018a7480441e31f400180807967003bcc801008008330147cc803e31a0d8003c08122d1000820802208000d3080025701fdf50044,
  0x5b51bc007895b79400320738e8008a0800a99054ba483ba0d88e0005220ae1c0024080175d0ee6ec803c0800a672f6afc801e08006cd007800800203109400160806187015ab0800e54046c00045714640012a10ec80036092f3cd00000c81280800623035cb480fa08001a5ac1b38800208000d30b33fc807e02685800163611f40044081567700109c83cc080033b0600a480ca979998002a08104e7004adc803c50f40c001e6fe5b000380800e210f5c808370184020000ebc7f440012088ffbf00002080d8aa6a70002e0803a310010bc800e084d87b000268805208007cd11b9bc80a809c25a100000c80b61465b80004081ae2700051080444d9db8008a0812e1b0003ac8046080067f006a68800e2722c4004671190000a89f7350002a0800f53020064804e08009fd1ad0c0810a08023dd011c8480cc0808365002dd48010083191f0003cc8048,
  0x13b830003a15d584000c105d5c004e080832100037880142322a000c408005dbaf1da880a4080351703b6b0801e08a8dc300002c8016080055d005bc88054027840012208001990480c480a20800d1f058a98822e0801d4b0928fc841e082b2a7000060803c0800e950ee0f8800c082a6910008d080380800cb3003160800c082d41b000058803a08017b300ae9c808c08030d701fd9c801608137c300021080440801a1119f528809018b2180010224ef8006c080291101c47080ae433e0c001a08ca735000020803408097d90027d880021c45040034bd420c004e081d04d0007b0820008003df008350801c080033d01b6d880d8080204d013ed8807a080157d01d4ac802208002090156f0800629735400c202bd0000b2082501500009c804e1aa90000540212e8001a080038b2c0ccc801c0800acf047eec801a06b1b80018476b2800ac087cd5f0000f08014211628000a1fca34003c,
  0x800eb713017c8002080307d000820805a107fd40018080004f1466fc807e08044ad01b5808018741eb0003008004eb20e3f0801202858c00ca35eab8005c080008b1a5480812a08014b701b7a481ca5d842801d80817a59001638801217ecec0018080050312bbd4806205a8f0003c0802203003c08801c0815d2b001860802608017950355f4801828c84c00167f9de8006808000c508001c9056a59002a081b5f9001ff4803c0815bd100049c8162105ed80120a4e078004c0243c0002a1bc27c009e5256d0000a6a9cd4000c08000b3015aa4800c892224000c0ca44c00301e978c0354080181300213c81be0800ed1047590800a085b4e300012c80440457b4008408043a9027934810c14d81c00ec080142100fd3c80c65d4450006c080a91b000c0881600921d8001a0806253000e8c803c1222b4004c080062b01758c801243fa700020,
  0x3e0c000360802f6f0008a480460801d3f110b6881da312bc400b41cccd400d408045130011b48010080006b0d4f9480500801d4107a60c806c72a144003c080748900653c80240801f3905aa4c806008049e5000e9c80460800dd50a51e0800e08029f3001ce4801e08066d10180088046d8d23c00140893cb90000448076080091d00901880c801b278011e0c8a84023608493850002b0802408b847b00002880486e72180010b033280104080085f00dc308162081189d000134821a08004b1353ec8804e16af7c00aecdc7400098556eb000881800003604000804a4e2fa4001c0800c31073aac8008056a2c002a2cd190005a08071950076c4810c080485b00099c803c0a26fc00121cd238006607bffc004e082d5a70006008038080189d00dbd080242f780800b41dbfa0007608002ef01de2c82b208005ab115050804a080bf3300495480240800c8974b21c8028,
  0x80277f000860802e1f9fd4003008250db000a7480200801ce1002a14802e0b8c680030080251900d428803204cb1400d20802da90048a08036083146900063480f60aa4fe700000880281e2988000c0800c070aa460804a0801e6d110494827a08001af019a888020081daa3000118807c0810c1f00042080d81e4dd000bc08007510035688360080be250045f881961494e4002a2000005597b28802050a6f8001c08000b508001e7079a41001e0803551066bac8068cc02ec001c082149f000bac8024080016706f54c80922d959000420800e17001cfc803446fb84002408179830002348018089424001408003b303bc848066873488004608014e7035c1c803008142610000e4800809ddf3d000014800a08024d9017688800c029f100026080050308005cf006bbd40d00e391c010818be4400c60408a80044080033701e40081ea5d8cc401260800fa70086a0801e0803daf001f74809e7c34180054,
  0x74928006e081b3e900015480d0080a2a9003c0c806e0aee000070214260028a083073d0000dc831e0d591000460c393c0036078f18003c08006ad006d208038bda8b0007c88b0d80042080d387000f6c800e080095f00f998803a08041150003fc801e69e62802060bb3f4005426851c000691c7a800904eb078004c9697b0001455ec38005208002ab0e775c8020099153f00001c8010193ecc001803fe7c01500db0e4017437f80c003e2a2390002451fff8000a082cea300017481140a3c92100000c81aa080025737cff8808a1274dc002008079a30165448016c9ddb800140b0b70003c080021d162938800ad67c4c025a080247f0c4c30808a080a37900029c804c09f8ac004a0377b0000c0811cdb0012f8813608003590b694c801a0917a8005a0f913c00ae08001f700f3c88054,
  0x80011505931080180801aad040e0081dc0804b1f001b88819e0800b1500158c80100801b31001b548042080ea710001088006a6d40c002c0805f11000f2c802208000f106f84083e0080031d687e00803441884800120802cff03294c8018080039705b50c80060800043037398804e0800b2901ce8480849275ac00080803b8100145c8070080035901eb7c8090083f00d00018c800e01d5b80042080096b01175c80120b42c0000630072400a684877800260800a3110fa8c81ce472d8002a60800fb509c2cc810e8c8d3800960800209008344804e5c8370009a080161500204c80120804021004e1880622cb244000a080105100d7a0803c08000610800083091cf90018080115f06e4788042080b1d30026ac8078021f0c00900800125022d6481584ec8e40036080723b008b78803a080e07100021c8008080c4f7002b4c805e0800f6700bd18806001ab3800020800bf5115f6c807074fab400aa05e690001c,
  0x800d810056308018022e80000a80c0ac0008080016f0eb0dc80640802af105616c8036489af8039c0805e4900501084388cd780011c1885180058080014b0afde880083538580006080295d000694800608002953566f080120804ad5001e2c8036080cc890002e0804e08011690071fc809a08060bf028650800e0809f6d005cb4800450c874004208c628000618048c007e0baae0007888365000146ca688006c88bbf000bad2d0c4007636b43000327100cc003a0842317000078816209b8bc0092080007fa651d081e41d7e580150082e61f00016883aa019a74002a0edbc0005a59c93c00360809017004de080100802287091500807a0a2484003a08029d502d528801e0f9eac000e2a6c40015408035bf0027788054b1f75000320818e1d0020ec800c0800dc704298c80840808f4b0042c480b20bce08006c,
  0x3aa3f00018285ac000540ab6b800122e6f6c007c0800e170060b480560202100034471a98000608006b925b99c8020080033d3c490c80161bb8b0000c578fb8003803f4a8010808270c1000f68821608039cd01432c80a2080036d01b78880960822ced00010483ae08022ed006b2081c8080ca09000770804201ebfc001c0801949007fd480306993e4002a08075fb00a9e0804e080013701575c805a0800ad9079ef0804e43206c005608b04800100812973002418800e08008a5001da480220800aed0484c8802408000e300fc00804208024b5088eb48012147438000c0800a57a710c0801208001bb0800371008ed5001e08000ad31c2608018043050003008003b901b9908020060890002a080c211000554800a05a6a8014a08364790000fc80267d24c8006a0801aa7000dec801404943c00165348a0001808089f50065108012044c4c005ca0ac9c0072,
  0x80065300c87c803c08206f900149480020393200030082474b000080802e4bf96c002408058ab0053f4801804188c000c4f8c9c0072312cf0001208026cb011a0c803e08010f108e0f0801e44cfec005a08002cf0096e0841a0801ec70036d4839c2adebc005a051a0000a6080628d000a2c8074080008b08001851050f500160802e93059ca0800808024d700127080180baca0002e084480f00012c806e0d90580054080f2b30021808010080026503246080c0d006e0000c01ecd800140979489000020802408005db0646b8800ad06164005a080020b01d5b0801808007db00216080308682000084520ea8009008368e70000a880b420fc7000ae153c2404c208001eb03edf080446a5d28011204a1240240080e7490044dc80b01e0bfc005a080100f00275080043380580060080876b0015a8803c03f7b000080905000006080040f0a25148042,
  0x8002331251008014287d6800fa080044901b9fc80ba12bf10001408091f10008988018080254305952880280800097080009d055f990006080025f005dfc807208006850088c88102080071f0032c48732cf4fb00014493a78002297f884004230fd80001402df8800280819f7b0001088026172b8c00780800fd300182c800c02d3a4003059bea4001e82661800420c5d4c0018082eafb00037c807608955f300007880c0080abc5002e98800c0801fe7000c6080081cd75000063c3a4c0006705d18007836c8c800068b40fc00284363a4000808036bb00284c80042ed2bc007e08016331b3b58802008145e7000208801c083479b000060837a07936403f6081538f000b00808a0637cc0034096a08300000c80060b16a800b40800f7f015b1080d2080103d0c327c801808000b5030dbc807408061550015d4801e3852b8001808001f308005570098790046,
  0x4f03800008027e50005a0800bf5373424c00c027de400ca1dd69000120801b47024cfc8062080012508001bb0125c900220841d730000cc80060800a6100e1d8803e16880c005e02b2600030080404500aa40801a0802e19000d5480720800a67007c2880280802479002388819814d8b8008406132000081775f0006608000ad03ceb4802a01f1b000d80332c0004826a47002fe958fec005608014bd004fb88112689a5400201156fc000a08002410800337006451002a081174f0004a48026080123115301080042c39e8006808069a30008a880ea03f2ec0316080040f00793880c608033c10100a4806c08011ef023ebc80180a9fbc00064158d800961aa6b40014aa222c002833aa4c0014310d14001091a0c400380802ff9011954800c080661d007ffc80ba04dbd00004069e2800441911800036080119b0020ec800a,
  0x807033005f1880181a06c80042abda2c0022080da0b00021080140802635025ce88064d5f5a0005c420dd800701bcdc8051608e602100006c82c45afe94000c0803d37001bb48008080109d001c04800a18c5e80204b405d000200802e0d0294508028080119b002580800e01f7ec000a343a10001a08022a3028e4c8090080032b01594c804601ca10000e29d0dc000c08007cf6766dc802253c71800140fab500012080933b00028480101b3e3400600800277098c3480620803437000b9880ba01d0440018080018d00c95c802a081eaf7000cb0802208041930006848038080a5a300289c802408000a73d992480125e6b1001060800641102b4c803e2f7f5800ee03b4fc06180800511005b2c800c08007610048248080080e16d000b2c80f4080025100c5f480140800d8b01d354806a023be0000c080303b0010388062085a10f00017c804808060df01c3c4803a,
  0x140298001e01cc5c000c084b0b50000b4800e02808800227b00b4002a08000bf1e14a081b2145d9c01c2080599f002bb880a6084d61d00003c803e0a35e11000010817a01fe8c0276061670018001d990000401b2b8000c0800043177ff08048d73460001a0b630c00a21c7fc8003008a24800a6080c0650005ac80120800a977f543880320808dcb000214806463078c001e444ff0003008001670197d0801808051df000ba08024353b08000c0804429000480802008005fb07c540802808012b500237080aa080668900370c8010086e55100003c80c2080d6a5003b788166080543b02a75c85d0080139100468c804433141400360b6a76b0000088088080002b11446880181845d800241cc6b000b6166afc001c08f18400c008daa400c20ae3380030037328001e2470dc005808000c7d2eed480440aa4340006,
  0x800e092df468800e0805fe7008e7c80540800a8500194c811a080e14f0030e080e2462a4400140917fa700001480120cb4b000342f5a5800300d0ed800546cd020043e0800595060bac80b0080491900e10480ba0536b0002a08061c7000374801c2faa4401b8086c2c00be8a1e48005008005b3057aa8803408002a10e92b0801a0800be1093b44802e1f0bc00018609b7000020800985001f04801808c2340022080481d002988808c5d4780002806f870002c07a3480240080551b0023d880880845e800e408004bd4522808008080451102e9f0803c0ab658007803063800f0080026908955881f608463f30004d482300804f8700101c801e0f21a0001c08000a72b90f88026054c14007e01cbe00082080621700044480d24e7728001808039bb000d68801e080017503f33c80360816ec5000360805a020874002aa20df80018,
  0x8001cf2a0034800a084f9a9000030807208021f10086ac82b40800d030061648144d33dfc002208006650184688114080003b080007120dbd100c806e4a00018080006508006b903e51100067f2c8c000605f878000605f1a4000a0801f7b0c78a880b40ab810000c080059f003be8803c08001a529b14080425b7f7c00f29b7f08002a01cccc00b21e5460003208015c1272cd4815642f3d00114085c4b90000888016080004708000530835a500900a6944002ccb941c00f6080aa5d00081880e20801ad5014d8480d40802e9700b26c8280080312d002a54815e08222cd000310802e83d66c0006082aec3000378803808000970a8f98801e393dac0016080010109c750800cb81c280030080b8550002e88026423ed4000408111e90004a480aa204d9000580e8560000c09c258012608011c3001d348188773cec0076080042d1329c0802a080187f033a2c800e035ef000dc,
  0x592a4000eb3a550031208000a7022dbc80300583840010a6c5e4003c080177b01c5e480424247d00012019d4c001e0806c29000570803833f760001008009f50106808138080009708002090695d1001a5020cc0124811dac000208118db001210802e08003e50417fc80d808560110000e48056043328007604407c01a026009c001e4340300064082cef9000a68803808005e70a755881cc54bbe003500ed10000fc5b1288001608003130800805006ef5001208002b3005b68803008000e303bce8808c0279400010082b1cf000060800808053db0015b0801e2a24a40010ad72640002490bb00040080026508002d701287100e439ecb8000c0802285003090801e08cbe2d000024809e08000e99ae3c8804e082ab8d00008c801204b5a80028080020b07ab38802a080227300dd04806676fc0800120801f4b01a00480500e07a403e2080059543a9a0800e,
  0x800d4f00453c80180cf21c003c4a544c004803be4400ba080062301f3b080663dc53c0006081069f000a088002083692900026c8040d25fc400320810fd90007f08028080041907a520820c08015bb000cb880f410f9e00012080718700bbbc803201b698003061ee3800908aa1f8058c01d7c000c64eac14001e23d7c8000e35fb7c000615a4500004026508008008004ff0d23388024080009d07fb8080481484300012742e5c0040c332f4006e1859b0003a0800fbb0b976c802c0800833221d7c808808003f10800665004bb50050080d3750001cc8076080335b02c3b8802408363790000c0801a080467900b8c480340221ac000208004bd0039e0801201c21c002408036ad001b74802a24d420010e04723402b008000b3080023b0dd7cd014608002e3009e388064034a100014037bc800180517880090d93df80076,
  0x1d40c00180800dab0e85fc801402952400420802bbd000730808202835c04be0800e3b0494b08004080763d00274883d40446e0000c1d67f8002a4b80bc00300807057002a94802209329f7000030801208193970007d4803e0d9cf000f408001b70297d880480801475057648804a080b9dd004c6c802e0323e800440807f7900ac008006086a0b10001fc802808003470116f480260a33c8d000008803a08181c001e0800133b6e6f88078076f980066020cac00060801ca5017be0809608543b300009c80ba03c9c0002608aa55b0000ac8052032c7005060f7d8c00520800f2500462080ce185ef400be57c7f800068d7bcc0024080bdb3005d848018087f5b9000084802c6f5bb4001e130a30000a0805b0f00ad1c80240801b7f154b0c803808000b30349548018397eec007608002e3068898803e1b058c0004765414005635ed48005e,
  0x80031d00c71480060815247001fc88012080028174c67c8150080448f04ef9c802a08001c1016260801e08006fb00cabc804a07a69000220d272c0048db117c000c0800fd10e82cc81321041c00014af55d80016725fc40002080cb990015288010059898000e0800905003c4480460800097584be080a8080247d00069080e004c510012c1dd7e8023e08b32c0006077eb00024080184302fe6880120821ab700006c807e31759800680eb0a8029408002c500739082d00845fa900011080160e1834000804b5bc001e0802d61015b98800cbc1920001e080a5850078dc802a08070ff000d908034022188000e6285bc0096024da000220403a4001202b638006618909c00205d2084006a0809469001338801e041ab400182d3f3c003608058c7000540803c1935d80042080ee0900078c80e408124ab00036c80a8,
  0xce3e000520800e2700bf6480120805d5b027eb88164080221b0044508004080006b25ef48862a1e4704004e089d979000048800c5c9b80005c0806dc3003b78801e09a3f5700001c800a3166f800063e112c00029abd48000a0801945049854807a031be0001208001bb17d9dc803a04dfe80002077b640070487e3c00380982fc007e0afdfe5000008802403bc9000164bf39c0006080006104eb28800690b43c004e027db0002001e9d000600504100012091886d00003480b808007bb00234c802416e00c0006884bf80074027880001e08003d100431c803c0800fa70012d482ee08003b928861085dc0809eb30020f88028080413302bdb880120801fd3000ad480181295f4002a08006491c74c08014081da3b0000b8801208515f300004480160803edb0005e880740833ffb0006e0801808009ef3f635080460801655019b248080080368f01829c8010,
  0x20e2c00e4080575f02792483ce09e371f000008801e02e97c025e080099bba5fc0800a8ee03c00e60cee60000c46b92800546189a0001008029e9000f00808605a22c006a0801f1b0169e0801408000e9274c2880900816c370006e88004080033d0501f0805c080efad000118802208002a100e0dc80120dcad00056080fa5b0013b4801e15dd980034080382100582081e01075200012080d2e9001bb4800c1c1c0400b488db8c006c0801c09009f848006081429f001638804202f1fc02a6103ba800fc0890d0024e1dfdbc0030080051b24b69c800c048364001c080b3e3003f24807a080365301e9b08040093930003802aee00070066b400030538c20009e08cfecb00003480ba08abfb900007080dc2de32800ba01f11c000e5fefb80004080004f0cab60801408592af00014880900420c8001e168614001e,
  0x8250390001ec8024080062b0eaf84801e076530005c0dbe48009a080013d0193bc800e08013d90061b880240801e3d0168808022048eac00200d2d8400460802f750004b080200efd5000581a4780001e081a7f500012c807825d49c003603c9a800a80cc04800121038e4006252991001ae245484003223f29002520199f40294084802900036480ba02c71000420801b3700baec801e416530002e080258d024234806e9beb28000a2bb024002c156764000a080035b186948801e03bdcc00961b1650007804cda0008aaef5dc009c31f23c00144ba0f4002427c73c007608000b301e918803e1d8d44001005d714003208dab3700002880460800955096294809e08002b3047f508016080010d0f369c811c094818100001c808808040a9008304802006fa34000a081708d000c4880c6,
  0xc08e400b80807dbf00a494806ec5a050000c080283100d4a882d42b65900194058738022c080230904afd0822e08001fd08002870497350038081375300020c802a075df0001c080011b048ca88042029db4001e0267d8000e079a5c001819db84003008001e7027fc4800a08000b301add88050a56a1800300807d3900c3388016080af3300021c801408055630004c4802a0800209094bd080a80805f57000320803c080ad810004d8800c12f5f0003a23b5540078834834003008001c902d75c81380800347004a4c8014080366d019ba4800a080014b3a70a0802c080029348fb3880ae080132700159480189c0c4c00fc097b040136080002f052f38801e19e39c004408d544014888c23c023064a4c403720d3280006a0846051000234801408648490001ac80040818f110008dc802a080048b0bf2c880720fb79c01886f66d4001e0800e5d12f1888052,
  0x8001851f79d08140080002907283080122b575400467d1660002a08042b5013fec800209d6a8001c01d3d00002080037301b7b4801e085730002408017ff00b4e880820804adb001b848018080359b0631d480020801b830188b0800a0802975002dcc8030080025f0800377010a4d00080800469104adc80e80801fe10025a4801a083bfed000098800c03be70003a08008275ff87480ea080004311ae28810e0800907002c94802a483cd8004208003b30053ac80fc1869cc042e20e8e0006002cfe0000608003ad086dc4809a07d520008486dfa800120800c5b001adc83440800ce3001274803c08006a388dd7c806a188ee000180a7f1000080800853560260803a03fb4c00c80cdd0c00220806ccb0017b880120a36a6b00000c802a08000df10bf60800e087c2a1000044804208178ed0004c08064080064d0ce62880540891f01000030803271eda40066080094f05e7e0801c080014b08005ad0220990056,
  0xcd7b580072c4ce7c0064080963100273c807a04025801264c81c401740980e4000a17412000080800ddb05fc908022039fcc0024088ee4001e0802173000fd880180dc5480030cf1ae800eaa3781401c2080a2d700792081340800647150e68805208080410002f480149f58dc0022080a5a30016c880c808005b302097880045f9610001408007cf02ceb882da0f000c0332091294900005080660800ceb00ab4c80e211b080000e05348c0006080030106b4988034080017b00cb70800c080062f1c5a68809808000c70800277067c590006086506f0000648016543c300032a8df4c00060800035ce1a00803408010c1000d98800c081762d000d8080320a5b9c0016080095f0053d0807e080144500378c8044478a8c003408286150001a4802008004431246b4801c1000013659ab4801e0744f000445261a8047e11567403b6047de000e8,
  0x36638003a080d76b00083480440ee51c00041e51b400423a7790003608012b50846cc81140807b01000ef4802a081e61f000078818801d15800dc08009addb2760817c6d11c800780e1cc8008a072d94002ac38b70009c1ca7380006080546b0029148046080017b2c8500802403b71800bc149a4000e20807e4300108c80302ac84c0030080018519161c805a17077800b608000d3080017f04958d0066af2fb00118080041b013320801e08205ed00090c805004741c012a10773000d20806a3700978c800c01f704000e0364a800660801b6500139c800a056bf8008c08000c7023d20823a0f724c01e40801b9d04c224802408036ad04572c800208044bd0008f88028071448001a19a2c40034080074b031b3c814a0801073213c4880360a6fc2900000c8086831220019e080382106e87c80e4080037100d73c806c080090742bb64801e,
  0x1b3a4005223b5f0002c0803d7b000658811ad8b5e4005439502c003a2d4ab80056029e7c009a0801b05008f5880c0080b443002d188086030e74001808001cd05132c808a080033b0e571885080801d9f00d488805a045e7c003e1dfb28000ad1adbc004ad53a30001c080085daa54b8801e080373f017694802423619c0024080033b12990c80060934e0003e08c314003005288c0046080139f01eac8801801d658001407fae0002e0830dd90000b4802608069470077c880ac0857a000e40800097080024b01c6690158080b27b0034488058080097107e6a8802c0800ce51ed760800402e6c8002c053ec0003a08001075c1ffc811c0bfb4c01028b7dd0001205cef4000a08010e700d6388026379ce400a601d94000144ee8b8001c0800db7017820802008004d54d9920801008185d1001680840a08cafc900001c808a,
  0x80296f00d8e4801e0809271006300807225997400389fa6340030045d24007e080015d080049302551101c60808b5700081c824e01e5f8043602dbf400180800095080009725959d0050027724003a08894f50000d8801e0800af155023c8014465b24001c29aedc0078d70b2c005409e184005613c018001867d378004c55c530002a59c73c001ed1b2c000320349dc00d00800e5d07e32480c60684300014080025701b958802e42b4840014388e640012115420001209f0d45000014800473d79c00aa08002592981608024080010f01a108815408008f568277081fe57a404010e1421e803021a5fcc009a18666001260989dc001e08007510fa068803e08073c10005b4800c08035ef0496fc801e081979b0000e8803008008530079188018081bb59000128800a314c7c009c02baac002c0800b890245748120,
  0x8562fd00005080120866cb900005c802ead0e5000080b0320027c08142e10000b880481be158003c08007c304a420800405eb180030080013703fbe8806644cb5c0024b6961c003c0b115c00b6040c00002e1568340056080049d049e6880600803023002828802208034e1000d4480144c19d40040080011903765c82be0800d3f001950800c0957477000018848608566d10000b4804e080013901a7f080540802a89013cf880200800a8b001c58800a08661e7000054802608030a900851880e808003d12d45a880680bc108006a0801e6d001bb4803203b890002208005030271748060024ccc005608008275c06c0800c3f2128000c028fd0003c28b308000626ed8c00785c46940048081328300098c802a08031db000aa8800a080877f0007ec80080bd63fd000004801208000490338b0800c8246a8000c08021f510a840801e0807853000d1c80240804b0b002a448040,
  0x9fce7000f20a769c00ee6b703000a838694004460c60f1b00000483664519a8000609d9069000014801c0817fdd000174800c080031d06fcfc806e08023950014f0802a70947400340800cfb1e0774802c0829f99000134800607d6b0000a03e964005608031ff03df908028319200006e0818bf300215c801e08a41df0000c8800a082d03100047480720800fb500ae90807e02259c002003b834003008005513b1bcc800a0e3940003008000b508001cd0d1fa1000c080000b1ee62880180805bb1000468802408005110800581005551001e0800185b161ec800c07a34c001e0800ddb005ac0806c026a48000c080058f5a3e7080300800287028b90802c088648004e08006170d964c804608018d7002790800608031990353dc801e5ed6b8002a0800175090bdc805a33a4a0001408186d10006b880700809e5300031880a210023c004e04a898018608ab5cf0000248452081ea97000c68800c,
  0xc4cc80000603fd2c000e0800d03003ab880100800b4701e8e8808c080014b0e8b208064081ab4f00061880206a6f88006621467c001e0c1450002e51750c0012085b8c1000030807a08058bd000cbc808e0c5b80006c080002b080050b14b9c900b6095ca9f00001c826808019a302ab7c85540803cdd00160c802e03cb58001409109f30000408066081d9dd000d0c802803eea4006e4d4c9800340800c7734dd6080a20804625006ffc80680e70ec008408052ab01660c808a402fd00004080009d1c75f8804e080022d08002a500e755002a080207d003a68806c08004cd010c20801210308c001e080006708000d31b168100541564f8003c0958e0002a4748f400180803d9100048c80180291fc00025d8cf800420d1dbc001666a608007a0800d810cef8c801e0800f53006128805e0804897000abc802c081ab9f00040c80460803d75012d38801420e000005a080b0410010b480be,
  0x39f2a4004c08001eb0106a4804408b42c008405554402ce080010708001190457b1003c0803c11010a58804206110400480704f4005c09b8f4004808028d5001b8c8040080d1950072cc80f2542978005408046d50006708088080017b3e9f4080bc08316a30000b8802a24ded4019011405400620803c53005770800c080003b0741f8803a08005d500fa44804208000e917e38080786a3d1000740800067023348800a5a0f3c005a080017f135f6080c8080037327d03080302beb300040061c50032604c3dc02082fbecc000c0b9154003611f9100008044180000a687aec002a74266800260839b3300004c805a74e71800480810e49000148804210000e3038504805e08026dd043758803c04fb3001e80826f35000700819608035170150fc80fe082e68000c41c140000a080e695002c94800e0800617034e5080427c576c0046,
  0x81b5ef0008d0809c08002650c06d880926fae8c00a2296f90001680deac002c0808eff0003dc80100a149fd00000c806c04c05c005a19206000060801eef00222c80240cefdc00504f8dac00b40251cc003a0802a1300ef70801e081495d00036c806c0e8a94000e0811fe30000e080b2090e4210000248278019f24009a0803d3f001c088386080031300fb2c802248a4e8003808030fb000488801898aa48000a0802b6d0590dc8018636b94001a21959000300cef50019008000e908000f1031111003c080016f047d1880aa08000bf096e44812a02ba70006e08001bb02be948064080006b0800409027ccd00c20ba208001801e3380018080091d611d08801606000c00b40800bf500c66c8032080ff0d000f708088070080009e35407c011a08100c3002170814e0800b11027f3c81c21b44d0001a914ca400343302c4003008005570693848080,
  0x8019150e4f3c804205f4180122524b3404fe080229100276880602f760800100801a690029888024030ed0001808675790000608006159ce400620bb1300070080006103e850803608018df003294804e039d08001e019e8400080ec374006c083a58f0000f480ba0803d1b01e530802208dbc401bc1578e4003255c2d0004e10cfac0046278058008c0800fe901e230808e08000df01a4cc80500808da70001b4820a0801fff01012081bc030968005208002e303ea6c80360826f030003788008d208080058106968006605054400a80800443007e548012ad66e8003e128c5c003002a9c401f6080d09f00069080260801237042184802a080011908001c1015e510078085c8df0002808078080d9f10041f0801c0800b650056e8805c080042d0046a0808a080102b002ec4816863fb9c000c08042f10258dc816009cd2c00200d7114009a,
  0x80035974e83c806e080170f05c61880186335c8005a08014a10013fc801e033f5800060802ec30422e48066080033b00460080460801d950735b480020800f0b0b5070805808001f75c5440802020f480001c76a4a8004a019d8c001801bb54002e085684f0000a8805008001d301fa98802e1610ac001e081b7db000e108008080037305282080660800407003dcc808e083eb7900028880561d40bc0052080179f035fe88104080022d0065e083640803c85004968826c08003cb00850080047cf938001a0239e40016085c56f00007880180805ea50033a880060801871026e44802c0803fbf000b0c801e0801387332ca880fa990b1c00261d7de801ba080dc31000aa480500802a6d00334c802208078dd000510802a9365ac00440801d990008bc80344000003a9b5648014d38344012c080252706a39c80d008079730001ec801408006d9005fe4801e08005bf028e28801e09b22400ac963cb4006c,
  0x800e1d278f08800408161b30000c08060035700003208000b308001b7157cdd0018046b34006c081c1401e604a258013209ef3c0024080f071000514801c11577c000605248800240800c91027e7080144ef2780076086d2dd00009c80c00b7534000208006fd016618808802980800a20801bd900c864804e080014b1f9818805698cb040010103254006e0801433010ae0803c08329990000c880220801c55004b0c80067220b80012090aa400960889c9500004883626a387c00ba092590002828000053b40c0800c05f32800960205d4002a045618002c080ab070016f0804008088f3002c70850c175438001008007db5ba0b8800e0bd6ad10000048010080021d28995c808a306dc8005c2127d0002808000f13f4bc08002051794002408001b700f3948010d389cc001a7658e00058023df004c808005b30077a08006,
  0x19fbfc00b008297d10009dc80469882c0007a082cfd7000154803008007371535cc801005b3d40096a168e0001e080044501812c801e05f71800620a4d5c017e0829fa10003d8806e0939ec0018029b34001008000bf08007b5015e1d006e080006502d760802808052db0174f080300807b3b000210801a0829c7b0000c480060801505357bb0804c081d1fd00061880c808000830bd62880a8080485901dd2880ac033360026c01989800be08c115f00003c803e0803ae50065508058b8b96000140819ee90001b8805a08001e705ad84801e0800fd300f84880580800e9b009b5880781e5f5803c6085ecd900006c80247345740012080142f019a10800e083f7a300031c801616bac80072162c6c00500bb1ed1000004800c080055700a154801249b18800709b50c8001404bfa0002a08020510559ac81000800287314ff4801a0827fbb00008884d40804031056270803c688a080078,
  0x809445010b0c803001a814008c080023900641c8010083264700063c80380800133127acc801c0bf85c00120414d80002055eac00060800aa924def880460800cf101a58c80480800d1f4703c48110080062b00bd94800a080076101ce18800c080000b189ea080440806e75006e9880a003d728010408f4ebf000010833433b4d80008080a29b0014c880760800eb700324c802a080434f050d488018019a58008007a7b80028082d88000c08004fd3b3f408146080add1000d8483ac06d7f400146ebf7c004e080cd67000568800a0825cb70010d4804807f8b400801d560c002808046d501c62c805014b51400640801b47000a74802a08474d9000438801e042b94000201a4b8000c5bd570007202c44c002a08003f1097e2880220801613001bfc8008080747b0004dc802ecb9f28004816276804d003f628004c080153d0f7ce0818808006230063108052,
  0x1d72dc0218080201b003af4803c03f4c4000a08257230000a8800c0803605022a108014658808000c1d83d0010608027b30007d480ec01b5bc000408001b702f25c805604e9f8000c08b0400028081172f000330807e170f64000e0db89801fc082e11d0001e0812e0800dbd105bd4806a268bf000ec08004cd03cfe8801c08a8a000b44ad888007e02c85c02b802954401620df158000613587c00680804219006ae480060802383094f6080060219bc00164703280008375cf8001e08000e5080013d0afb7d0028080035b08004d5005f650048080109d194ae4803e0800d3d0103c08018339250002a1bdf3c007251c9b8002208001a5008cf48336080098f0118c8836e73b7c401740855d4001e080029518792880480800059034ec8803c0436600028057ff00114080085300595880b0087c5b300015880300807c310127588016,
  0x815e99000114802a0801777000f78805c080021d01e100802a098854002e080120d0013b0805a08000ef08003c70115bd00a8080068500a674827202204800be39609c00da14aff80042077dac008e080066500322881040805cd7002e90817208022e506a2fc8300080b76d00a07480361e1ec000320c5fec00284033d400500804f6d001a5c802a09ef6800181117b800220800959148a1c804408041590033f4805206b38800480855780042080546b0144248066080017b099468801203a764000ca7552400620801f010037788018080251300c0c880f60da35401ea08017ff0a5d98803c080018d224070800e0803ae10199e4803c08006a301e31c809609de5fd000010801209c5bf900001c802a089a1830000388022080082903b4cc808408018f5182bbc8062025c5800242292e0006008006ad17f020800c0803d43001648803c05c5900070080856d000270808c4b2948012a,
  0x2b658002e0801ea10015cc804e083c3d3000060805429d2e8008a093620700003c808c159d0c006424cffc001e08005f30035e8807a08095ad007ed4803c13318c013c4f4d6c00b6024fb8049e080f6970005d483be08010af000f008014b8afd8003408025070035d0800604602c002a08108f50002d08014057788000405f2e000180805bf3029a3080360800ab500200480560dad08007e080081500294480040a795b300000c801a025060004c081a3f500160880b608009250278248012083afeb0001b880941d95b000de0811b1500065480cc2c9bd40032124bc8008a2a3fbc02640806cc00b808d90c018cb52a4402cc5501a4007808054f70002bc80360800b9b004900809cc6cd4800280b8b78006e080142111128c800431091400682d80ec00180590a4000a0829123000180800651560400b4,
  0x1370d4001608377b3000168803e0765ec00a20800a9301aa9880e208060df00210c80b40812dd500021c8348180000dc3f0b482f6080022301640080040d5e8800509456e8000a530874000c0801253015834815e081a3cb0003108018080103d0022c080ca493a7c006e0819cb10002308048603440000a7d43cc0008080844700733c801808737c000409d067100000c8036080094d259f988030430008002a071ba40032278d200024137848000c08100ab00050080a20845d4300022c804c0800c071e25ec80a4033b8400a8080017f079bbc82f802178c042208006a101b59880183df1d8000c08e09d50000108028080013d588fc0804e081282d0004a4801a08003fd01a53080402b335000323ae2140034081612700024c800e0323780010080010d01fcf88024033ea0002c2cdce8004c08003a100a05080023beb2c002408324370002148006,
  0x8001cd080042500ecdd007804fadc003c0800503014484803008028db03ddc480120800c9d0046f8800e520f3400340ea65400120802b6d0015f08020080010103ab50805808384350000c080140803b230009c8804208024c50009dc8004080222500144c8012080011901fc98801e03000c009e0802dc5000dd081900801541014c108006107fdc0500080059f01806480243065ec000c0801acf00bd6480d208cd8cd000040803a081f2a100030c800808000e91c31548072080158f08f938801c0800599064aa0816808025f7050910802c08000e3080020b0106490030080a4c500356880120a6054001c080c491008ae48054cac35c0066080b1dd001848800e0830db50003648042080074b862bc880100804fd9000438802a551ab4004408148ff000104801608002a50bca00804808019b50251d080244b25f800186855a8002408007b50069f0806c080010d02dfa880687288a800240800f3117894080520800a7507ad3c80363585f0000e,
  0x7417400060826c930001a080220a7f14900000c809e08063eb003020809608006c50073b48022080be27008cd0809c3c4d5801e808017cb1e8e7882085d268800140a35d0001008000b508000c7017fd1002c02c098004c0625e003808e2a60007c080052f0160c880260800c0700297480660cc07000b8037620003c0801b4f000b88803e0800067080006d06d4d5000408055c900071480240804fff00d05c801e080028346eba0803c080146f000d98803e081d9b7000ed4806006fd34009a176928002608008210c07c480a20800335008a08802a0800b1586154480043c87240014080232f000dc480be0800061080006b0872b901d602863405700803c5b015cac8028080181d13df1c8012a31e0800740949c000ea080045563136c80280806917008b8c802c0439b40076080930b0018d8800e063904014a082bd5d00029880120690ec002e0801e0705dcd88036081c24001408006f700ab1c8028,
  0x80134301760480c2080010f367d0882442e51e003440802e39000e48806006b8e800421bec5c001c6371f4001804a9f4003c1d094c00080495ac021c1f61fc004e1a2270006696d3f4000a0809af3006db08018019a4000120ebc5c004e60cc00002c08006f703eae88024535de00012080065b003b2c800c9b0834011208001f30183008018072870003c0802a8301a718800c08000e508003c7010a41001e0802c350007bc80320608600022080d24700200482ea080038f022538823231371c000c3602640012080002b080082307aec9003e083f93b000224801c08c61b1000024802a08062ff0004e080608ff8e0000e080eabb0009a4819030804c0006500a780030080d4810004f880c008000e91123f880687c3ac8007840311800dc080003508003cb181081000e038174001e08008690026f88048085a28300002880a04e52c800b6,
  0x7c85500016080008b07b444800208002591edea0804608790ab00002480200800313130cfc800408142b10003cc80368a04e00044b894a8003abc9bbc000e0800b9b002e88804cb4a9500018080804b003b40802a08013573a10ac80060803497008ca0800c080089f061c688096a76d84006008000df055a4c831808000a71ced14854008018eb094314804e080024108003590063f1003e08091f1000f44801008000c12c928c80024089100046080247d00947480743d9cb4003609b98a5000010800a080031300897c800cc4686c0044080028106add4804ccb85e400f215bda0000c296ac8000c060b90001e05728c001e7ba0a800400734b80036032fc4008c081034f000164801216ba70003c080006b08000b316d8e90016c73c1400260803f5f00c26080660e6d44003c25192c005208152ef0000d88032031504001e0801999000f68803a0ae414009c,
  0x80091d00d9388048080041902a528803c05487000ec08422690000c88130080483d002bf883e4080002908000710de5d1005c85506800240735b000180801f9d00ae2080347dbb78009c20000030800061bd2cc14098080081506599080580800f0d5c0760800211c79400a812d43c0036080002f063260804c080015d1e1338802608001bb17dd1c801003270c000808007e101a7f4806408005ad049464808c0eb1140034afad540018d6f5cc006008000b508004e103222d0014080285d06274c80820800449003fa880d808000670ae94880501f650800720800bcb17253481fe7969a804740801ec70064708028080f9e900594080362784e4002a0800a6100d980803c08001cd007d28805401fce0004408010c111fd588006080033708007c9006855002e08070190005d08056080cca3002d8c802a08000c508003a102f9f100100815f6b00111081aa03324c0032080546d01e178805a08005810142b48036080986b0013b8801e08012c1005e0c8096,
  0x8032cf0008fc800408013ed00161480080800115080072701508d009ca0ebcc01604c7a0c01bc08002bd0069fc80c83df474002408020ab013e5c80b40817cc001e0610d0002a58d51c0012080e8ed003818802808009eb05a078801418c68000340d6b1800aa027374004608007bb0098b880620b1724003a0bdc0002005000002bf4dc0c10c068a4801a01f742800402fc8c8000c08001d31d21d0801e167c7c00260a35fed000008801e0807e9d00188c802819e924001a335728000a080673f0009fc80c8080016708c24c801208012b900590080700800cf101d8e08350497a8001480a8b10000c0800fd900a0f881be10c85c00060807d3f001e7080580801cc9003ea08062164eb4000449eaa4006808073e7000434815a080031d01641080244302d800080808dcb0001a880428795d400120801d87001330804e080151700139c808e,
  0x7806c000e0806073004820801c08cd48002001b9f80046080094926a41480425f677801460f1904013e06f49000820801e4907e21c808a0807b35005208803c0800b8d00d5c0836e87d6cc02046ff1cc008205041800b408092bf003db08044080059503887880060802f41001594800a023b9800680801e9503f3f880240800c310362b0802a0800ec308b13c80dc08000fb01889480e40419ac001e0800065080023302ee6101320827ccd000ad4804408030df0662848006080020b014228802444dce0003007c28000460b14ec007a080014b309e0080760804a89018c24817a30516002dc3e27e8031205022c011c080179f0096ec804e01a270003c08001e734f508803408116510002108032082eebb0005d480160801a6b040e00801e080bd1700453c800e0800e7106bf788034080010d030840802c085916d000278803c0805f6301ae70801e08320db00016480420808981000230801e,
  0x143ab400020801ca50012f880220805455002964805608006bbd4a118800408004a3087c008024839e6800140800e5708d350801e0cbb605000004801803233c00280eb9d400c8082b30300043c816c05f1fc03960806251026ac080800800115b170c080ac080ceed008a48810808004fd254fe8800e0803445000b5c803c081e76100076480843a5a8400120807a1b007228807208010e70769ac800618980800240800191018460801e08001991470ec802208032b300426080480803b7b04137080de0804a1d0021b4803c0811f0b0002c4807a080444b00df7880be0e3a9c00b00830b630002bc80dc08002a534047c86bc0800da300217c80060800f7f002d50800c050c180078027428002411d3400036301e4c002a080012501b380800a08013d9294b1c8078057a2c000847b414002a0801acf003218800430729000aa0800a75362b7c800c44140c002209ae60004e4852bc0024,
  0x80019100dbb080042b93380032080429d001934801e08059210053388204080042752fb208144583ca8002202661c050a083013f00018080607ef0c0001a0803ae5004a24802a0839aff000238806a081c7ef0001748002080017f0747208052039c3c006608000b5016e3080180f7d40009008000bf06e1608084081cab7000108803204ff94004c13860c0032080004f0567988012065594004225fa90002e8883e4019e03151800320800d850052ac800607e068001291024c00280800805065b2c80180e109c001407f7b4004608005d1003c9080027cfc8400240806c35001c34805a080092b018830800c0800829066d18830c081006f000100822808026ef0f49f0805e084fd59000054800e0841c7500003880ba05dd3c0042894320009a0d799400180800f0d070f2c806603639000060365c4005a0802eb7001950807808003010096008282,
  0x845c400f008007c32f369481ce049c8000ec04cfb803be08035a100699c801e03bc1000020dbcf4002a59dfe80030080062300c05880905f9708000a50d41400260a865cb000008809c0ce380003408000c1080016f1008d9004803bc8800200263a80030080088306444880120801ec500bf5480d008081c7003e0480360bc3580008142648002a05eedc0012061d500012080112711530c8052082ed8001e0800049bac804c1d41155fc003e0812515002468801e080493d0227cc8066639b000084261dd801aa04642404f808038ff008f2c8010080202d0508a48038080475d007c84807e6ff0b8000a08002a10115bc81561c50a800060239040020080041b0fafb4807c080b3cb000804804404d0a40034080abc500c63c8006080079d00ead8801290c42c002a30741000022a0584004c0751bc0002,
  0x8001f7080023901895d00223a941000ce08021f50d96ac805a217a00007008008bf0021608032a22884005a0812ec50011d8804e08008f5388d6c807005f964001a5a34b8003c18d0a000340805e73000e888140178d3800040801cf9087450801a02ae2c00040d81d400900809acf004044803e1855d8000c080010f022700818c08030910078f88034080006d39be80804e0937bc00060800b47005e688030a3744800c0080035f008118802c08010a30e25a085920800b6502d24c800608085fd0002d0803208032350038cc800c080be5d0037f4802491c5d4002208002810da628812208194a700014c80060800e9528d01880103d9e480026089564002e081770d0028b0800208000a329b7748040080804700041480120d6f68002035690800d008bb9af00001880600dbb88002c08007d38944308010084d9150001b08048080307901ef0080e608001fd21ca3c80fa08030fd074f4080a2,
  0x1cda74001c080033500f6cc810803809400120801b91013b188156096534037408011a700bd1c814e08001c130295880740800859d6d410802a2b9a6c001808040eb0271c4800408002a10eba34802a0800d1f03a2f080120803dab005b448014d565fc00361a8f78001e0801723001514800c0396c40046db3678002c084a695000100802808003d70054f080241f3968008c0800529772c10811822b120019e08019931f59fc80020800c891da6a0801e10aedc003c08930e50000dc807c0216e40008176c8c002aa7e79000125f11b400f00800fd90c828481de4382d00062087e91f00005c800490addc0012028320005008002c515248080583d1bb000982739e000360802fed001f0c80dc08072cb0022148126b3a570006602e284003230a70000a80d12d0053208000970a401c801403b7dc000408008ad0c3d448044,
  0x8002a508003cb007b3100240802e03009798801e733bcc00422b2e5800383592d8000c0e1ca0006601d74c003c080017b0800377009bfd00b20803533081918807a16144c0088080d02100074482fc1bf98c00960802f57015cd0851008000e5040330802208005ad160bb4801e26a9f0001a08001070dc924803007f34c001e04f0a00010b1bf4000060802275008124800e0800c730101c880220e853c002a0804db3004b00801e2a4c5c00bc08001cf00c58c804c7a609400a40ebea40046080017f2aca20802a080497301d6dc800e0251b0006c08017e1006ef8824c0800071025d00813808002811822d0802e02b59c00501a77e4009a36f360000c094e69300001881324ead7c0248080555103152c81120803d19018db0800e55203400120805bf1000550808e4068e400200252a4003c2c458c008208015912e11a8805408009ad0fc8d0800e,
  0x800db70029dc80420c795000564f53bc005e063d3800cc08d917b000030800e023b34019038b14c021e08000c54a5058823808001e70923b880a8080098521ef5880980800cb30042588120093d0b9000028805e0eecec0018257e7400200808a0b00085c805a257f38007208eba4005e01aef800060800e57008d0c800e08023290713c0805e0867e11000024804e28b6a800140ca6c0002a023864008a0801727000a28803a08045f700062481d6080657d007a78817e080021dbbeb1c831e080055d0072008032080e0b900635c81e66baa1000180804fa50376a0807e0800151020adc80a07b873c00961d98f8003c2cbec0007e92f34c00442e7474000c08008ef1dca7c8004080762d00036c804208206d100007880320784c4002ab1cd60000a080c70d00690c80260800c0b027380802a2f6f54008a3be8680016169efc001e,
  0x55df300006c69a6400060b556800360800f474a420c80b40801b8302b58c806008007f70055b4801c08001c901203c804a0442d8001e08006f1003e5c801e082a41f0004c0803402fd4800080806553009b48805a149534001e08002dd080042700a0490088080249b017d48803c92ecb001be3701fc000a0805ba300b4c080c237040c02ca033a58004608052bb008ff4813e0800013abdce0c140083ed3b0000a0808a13889c00701160ac006e083008f0002308004155718003603bcdc004a08002330194a8802a0801a2308900c804205ee70007c080625300b08880bc039380002e2ddfa401ce466d8800080858e800540291700052080011901772481260810e8f002e2081a00805cd1003ee0807ca47c780020023c08003c08fb6630000508028172aa0000202873c00060800e75001690801e3306a4006a04ff800036,
  0x80263502ebec80401f3f5c003e3d31d8000a07791c00440344d4003a352a2800b40800347ae5e20811c080312d008d388280ba2d7800a401a3e003b808006d91d1ff0801e8382cc001e12298800e608112b100436c80a808010e700154480220800c2f0934f8801e0800c6d001a9480260805e2b029d1080160811c5d0010ec802a0800133ceea7080148e5b080018080dd7d001348805a08a91400060800ce50940b8800a08018a70aa3c4808a091250500003080080800199088cc08090225820007e08001f308006fd00841d00f402eefc01b6080b813001cb081e604695c007807988400060802fd10123a880740804109001360801208005fb02a87480166aa130017a08073df01902c8084214ecc01e00e739c01ec070ca40002080468d001a48802208001b700aecc8014083f38500056c80360802dc703b720801e03b98c001e0a433e5000008805a02bbbc0042,
  0x58909c001c08000c1080011506a1f500c6ae2a18000e08005810034dc80060542900040154fb0000801f2400084042028006408007513e7b70802c0806e7700b2288034086306b0000f0803033d770005a088b22f0000cc800632a270024801dc8003100803b530004e08006087534006808ab60b0000a4803a3848700072080107900212480ba080044956f4788002080545f00bdac806a080078dae0a2080744bb9a80072080d6430002a4825e08001c9080048b0083a900400801c3300eb08808613df540066077800008a0804a8100369480b20800c611e1c988020082bd1b0003b880661400740030086b987000034806c092f95b00001480960801619001d38812408074fb0003f082040800427004a58800c05b59000082e3660006a724134004a027ba8002a08168d1000a3c800a0fb13000320837e130001f48058084150300009c804a0807243000a4881720464040038,
  0x800d1f00dfc880c849c3b8003408000a33e84a0804a359ccc000c083745d0001cc80340804adb01ef5480fc0ce28c004e08003fd069a6882fa0801acf0056c480ae08092ad00a6f8836c022050008c0804a39002888804c3e2ce000020800d3f020aac8030cd05140004080038f010c4480381782d4001e243da800182bbfc8001008037f1012c78809602907c0044049564008408012370d08f48036245930007234447c003497557c006e08020c3154d9880ae080132705d26c803608077030010a0807e08021b50008a48006492118007008b8b7f00001880600801f0100eef8816e08000fb05b85480d808005fb5f4f24800e58c5b0008a0800d2105e5a4805a021a780010080298f0772c880145c7f8000781f2cb0000c0811e990011f8806c7817e00024bc669800600803463012598800c69368000420c88291000004801e0800eef06db408042,
  0xc511000280667e0001202e62c004e54c720000e080300100059c8046915e5800326d778c006a0802f7d00ca8080fe08123d3000754804208001ebcb5c00801621c53400f020eb24000c10003d10c267c8038081c42700049c801e055910001208013ed1ede3480040800d2d00b4248030086afcf00003c8050cfe914022e0236c800d20403240126080e003000b9883480804e0503f2d881aa081bfd9001094800c08003fb1eda5c8040026d0c006001a0f40012131478000609150c003608098090006608002080512500051480040a81d40018080f04f00018c803e08013d90018888016080028d080033501958500622bffe800e813b1f8002a0808bd9001d34806c1175940006426e70001810a100006008008050075c0805a0f4bcc00560800b93b2b0a0805e083a13b00044480060807993000d0880300800ffb0034c88002080149f00c95c80ee,
  0x800ceb03b26480060804f850019e880100803b23006e28800208000e3080040701089500a6096f87f00001880020d74c40046080ced7003e58803c08003fd316230800208005990089a4800c02c8ac004004bf8400668293f801a4080018d086c408636080007f080014b1201ed001eaf4e9800b408004c1034710802a0803ba7014a248042080ab0b0014e88020142468001e02f8dc003c08e93b100001480480859aa90000ac80420801a89003410801e08928b100002c802a080010d0800a3d00d341000c080092f08c49880120800c770135748054080e4cd00037c803a0aca880092081aaf70007cc802808080bd00225c803203439000100800581006ab08050041ef000a80800277098980815401b67800420802dc5007f14800c0800049080010705b915007a081836500215880e40800043535480830026b280032e0800cb31e7bcc80800709cc001224f700003c0801a05038378808802b2d800920247fc003a08055850017a08038,
  0x8060cd0141e480263b7f9800840800095056200808a0804a8f0456ec804208025f900fd7880540800757011840802e08000110e820c80026ac160003a08006172ec0ec801e080011b181b30803c08017f5000a38803e080742d000514801e137180004001cb000072081ca03000444800c08674830000b4808a0804e1900e670804a08067ab00190c819810c8f4009631f6000012086c46d0000bc800a3b2548002c654a300076ab81b400200802ea5004784813c08001b107782c800602a0c000680802cb700179080240818dcf000328809a1069ec001e08002ef0e8038801e18147c0038080dc9300086c80dc087b90700018c801208005b300a1708152693a34062e08a5d0002a041d6c0044080c46100016c806011ef0c000c0802a5501d61480a008003a900738c80b4026dcc006c080e377000234801808000a705430c8060080654d01a8bc8032086051b0000b8800c0801e8f0007d0804e,
  0x8059f5001e9c80080803d2100372480280519e4002608fe8250000288070080290300127880f28f17ac06be08005a70109c880e6779674003027e93c000c080258100c5bc80120803e2f000cb0800408f6071000018800c062670001a03974c00045250240024077a240012ad9118000e0810b5f00045480de083632f0004d08058080045dbd3c00804808036230443708054080004708000590be7b9003e34c6dc001e0800b890c1750802801eb4000a8081d3b90001b080e60800805017fb4802223aa20003808000d345e150805a8e6dd40100080575f00a58481860801c13000810849201d994001a08247270004888030d25d2800362fd824004c2fa324000e9ce048003005ac58006622a354004601eba0005008275d500010080e205c19c000c01b7ec0002080045500ed2080600bf2a0007c08002f50800449008a190020036b3801ea,
  0xaa408009c08001f333a900803608102f5000164800408005db004b248042080043f3efb388006080014b05a5dc800c3769d4000609241e7000018800609894c00140e1efc01120ed18000483b23b000145ead580004080056500b340806274e2c400c413fd4c00f6b890c80026a17de4000a01a2c800140801d4b00560080de0ae724029208027b90007e0811028610000061b0b84005217cd900014065d58002808003cb1c1928806e0807079000cf4802a098fc80004123ba00090080003b8fbc8081b60804625002094819a4966a000ee0800b11005cdc80920859e3d00026080280802f510a4850805010f390004c08000e50354a8803605f544005a0806c5b000228800e08004550063bc805a080e68d0022b8801e0815e5100031480162ae400004a080107b4e7184800408115a900132c80382de2ac0006221ed80022,
  0x80481d00e6dc801408001c90369ac803c081eb7500053c8054080010100e3b4810e0800515005f3881b40500a002960a5314000c8b4744001c167e4400260800137047f18803c0c152000040200e8001808000df080027701f75900543297c002ea080652100a87c80521a0ce8001e0801f7516bd2c801408128d70001048016033c780002923f6c0042080d855002d50811292ad1400240803e8704ed2c80fc0805a11001e548008080009d03b2f480369813700022164b5c0038080d94009a08018d715472880fe0d098402104f75040186080010102d8c0808a040f0c001e03b1b000220806b3901fe8480020802bfd00924880280398880018023f8800381022a80100082f7df0008e880547a0d9000f83657a0000a08000df071f1c81140807c73002a0c8032080591b00038080520810675000a1481b89beb1402020877dfb0000a88398,
  0x80880004408000d308001b7029c49001211aab4000a0807e2f000540801e36ac8c00740804bdf0117dc811e08146b9000960804e0a5092b00000c806edbfde8004c01bab0004e080746b00c5f4800c082c5f700006c804e0231000516080047f0593dc80aa048380000497300800024c8844004e953588002e0807f610017948012177e28002602de2400582738940146083c3fd0000d080066f809c004609b118001808d99ff000048800e08c0f11000094803c16c69c0028084949f00024c806e081c5bf0001d881fe363b2400b40858ac001004f0d4009c0801f67002cc480300800c2500bf64841a0e563801aa42abcc002611ee08000c0804ccd00f040801c0559c80032082a191000254809408020b10025bc80620801cb5164bd880060c652c0036050ec000240808995000ad8801010ba08007208008235615ac8024,
  0xb84a00018142d10002417e638002c0803637001fd0802a080055100f5b4804e080041b072860800604e364006408000ef012d74807210b67804da02ae7c0020080217d087734806602e25800060800251035854801608034ff0006f0804208234710000cc80a42baf7400d2080065310b3808010080013d080033d012c61000c08020ff06439880b602cb7c00a23d6a68012a361c7400ec08086a70028548070080586f000294807205aee8000e0811cf9000bb4801e8f5510002e08a0697000024801a806240001e3f5e1c00840808ab300562480a8084791d000334801e751bb0001e0800a6f6ad18c85fa1561c00076080366101641c805408030e5003c24800c3edbdc0032080727f00f5308010264b70000808016d9002d80807c0801b23088a28802002ecb800040800d3f01bfc080c22823c400fc02a77c01360802089016608804a080e24300056c8022,
  0x198040028099cc6700000c805c0805b6700038c826a8d2c68015a080694700762c841063cc8c000a09e0d00018080f863002520800808077ef00055080a01d05b0004a6ad17c00180831a570006948022358cc8011a080021d00e34c8068080023304248480d6081230b002c2880262e91cc00360800e6b0d5fa080240800c6d610be8804e080ab190022648016080448f03c2d0804408062fb000388800a0800a495a072c801a0803b7b04bf80801003a3e0001e08007136e98bc80a208002f900be20823a08019ed007c8c80320800d0300948880de1ee6cc009c080443b0019b480280802ee700a884802c0806fd70037ac807c080135d07878c811a111fc0039808002e701171081620826533000d3c808208016690026588030d2355800da080035b0987c4803a07b24000ea36fd5c00b0135a1c00101999140014100007f29e6fc80764b5d7800780802b4f007b18800804a1c8007c,
  0x1cf89c02606cdcac0210080013d080021d02f415002e049518000608094e700495c80321a31280102bb4c1402b205cb0000a60800f4301db7480bc080ddcf000184802e0800c11475f2080680800ed50020f0802408169870001a8802e402aec00060a24e000900801639005040802429092800de08008f9004a64803c08063d900426c807a54ebf0000401c7b8001408003350295a0800c0802e5700156880340867de10001208032080035b08005810064f501b6080582d0005f0830a0a506f900000c818202a74800d666ecf40144080207d002e1480b013253c001808106eb0014ec80e808006d902cab48026543188001c08015290100e08062994edc0034d2099c00260fe45800720801e8f0038fc803a416e5000d290cd740020697204002e0a68f0003208011d70336ac8022080006708005270457c9000267a03c00720804ed7008f8080040d62a80032,
  0x1a65400540802333008794801608067ab0070c8800e0801981002e6c801035112c00080801a350083e480340800425293bbc80080801b6b00164c807e5e784804b607033400100800059080026b26198500362cba70001e7ed1ac00300a980c0026082bdcb0006b8801ca3b270002004b410000a080032b1581b480120800e3b00cee8801808002330093188002035bac000a020130001408136c9003298803008cf91f00008881382f7478032a080086901150c800608531800040578d00030489990003c0800ed1022f08800c23fa60008c4640c8001c45f3f00038038f200016be7b5c001e03dba8003e0246f4002e0801f850509a08006b37834001e023448002c086bf9f000080800a08007570d4ff4807e08002d70d8b10801e08029f3015c54807e098238000c02a36000200800b5d3e0c20807e0804c7f00053c80e8,
  0xaba5b4001e08001c90d0950802a02df3c00629015b800100800fd30e5908800e08016330f2c3c800c216b140112080019900de0080060800851167e5c80c80eba3c006608012313a27488094426b70001498127801e405b38001dc0800ddb05fe88800c02d5b00030081473d000eb0801c5f2998001a2498540088080ae6b0023dc817c08001f37eb92c837e080035fa38e20801e17cb34003c01c2a4001c08071c3002754802a0816e9b0028e080180803be302d09080500806d0d001c308034080d2e90035e8800c471f90001a0810a6f00470c801808001610800449018cd5009403d7ac00545eac64009e2141e000940800d5550fa78815c080188f1b8700829066f9200028248df0002c36411800225cb0a40012497cd000480807a570006c0815008001fd02b92082463ba5c401f404e49400480c7fd590000048024083010700004c803c,
  0x1bb6c001c06fc6c004808005db21db84801abdcc70030a080c6f100806480660800b0300dc5080323ec2cc00460806caf003a208012ba567c0048083d87100003c80020800e0902fd58806408010af01d520800808000c108000f1141b310070080013700d5f0800c080417b0066788038111e08003c05ec90004808004fd33146080240edfb80048024068017e32964c038a08001b108003d100a9f9001a0873bb500002c801008020c3002f94803608016e50111d8800608006f1007f448026080006d080055d043de10010096c0000080800c73079d30802408127bb0000f88036077a44001008001370220d480020825c670000c8808a981e2c01c20ba38000c04e7f0000dc0a1478017c080300100ea10800c8fff78002a080042d00638c802e0802e3f000ac8804e081064500018c80424ebfe8007e0803637062cdc80b60800a97002c0081d8080314500df5082c4080214f0097f8802008ccf05000038805e,
  0x41a0000b4084fd23000078801e080a0df0053ac800e0818a5d000c40803c086b519000058800601f48c00ac080080f002a5480429a09e00002acd974003a73bbb8001a0287cc0036080281b000718803c08225c5000d90804808000fb00e740805e0800ed101542c8036402f78005a08024a104235481b20800097234c8084bc0809b9500038880244c5f4000e80870681000030803e08018df000fec80540802755001204800a2bd3e8001e03a914007e080243d009a80801e08064150269ac80620a328000ee06804c00720905400012340efc00320803f3d0007d88016080013300ed9c81b20b2b08003c0802b2701a9308082081a857001854803808026c3000bbc80126edc380088448b1800662d86c4001217bed8000c0800e7107788080a8026310004a08329ef00014c800c08010a5000f3480b4080026900e1ac818a08190090005e8820c0800463023ab08282,
  0x80100f009d80806808031390115f08042bf140400120801d9500077880540deaa00024081d04d001228803408000b508001250856b1003e0309f400de0800971007498801c02ba400056088474500010c826408016b502a0448300c7a0e4032e0221100030093990005a0f5e74002c0806ee3008cec8024080004f0fd8a4804e08055510033a08034082ddf9000078803c0800097080017f01be41003e080030500a324802490e66c000a759648002ac2accc001808000ef00f06c804210000a71d33a0804e08012291d7f0c800e0479180016083d84300015c800e0811ed90003e08016080706300047480302450940060552ad400120813c4300207080260802f4b00242c803c137504005e0e36d000129c02c40012a3a86800ea0800e95002034802433da4c01a608075b500394082040803901001df880b81a1318041c09b3793000010802208044a101d964802a0800b3f009948803c,
  0x800293022c0881d00845b2100003881560806cb3004ccc80d60803167011ac085002fe94000f6080013700bd74800a01a0400054cdaa180024080016f080038f01b7b1003c2b58b8000c0801d4101f740806606054c004a0817761000160801e0422b40028080332f07ea7480060805fcf000378801e08175a3000f84801401c024003032fbdc000c0805dc101d12c807c081556f000114805c51d22c00be08000614ea5c0802602fdac00041c529400060887a0006804d2f001ea5033640006067e90000c19d598004408079d9003e90804c080279b000e588620059c78005a09c63400ca080010718f390801e2f213400240dbf2400260228e000342d5028006811e418004e080a69900020c8094080113900c33c802608003d70800425013169002e080066500381c80124d9088001e0807033000cb4800608041e701c5f080389313600010,
  0x83955f000144802608003d7005c0081380800935427990802e12f2dc003c08000bf08000c5898cbd0020080754d01a354803401b8040030036cfc006008001f3021bdc816e35ee780026080010f00e744806408006d35846948026482ee8000c0928bcd000020800608005cb02020c8016080040f968868802c0641b00006a32bcc00160d981800204f22f80022cfba9c02a208001370660b0804e8566dc007828210c00d608b025b00001884c2a735d4003808001cd4f6aec801e0800cc700371880700817c95000168806e08006790a7ddc800a08017f3001068802a08005d55ea85c80380800a57001ef48118080044335766c801409387b100002c801608006234123508098096f2000ac0812afd001c688008070d4800120800fd9005294800a7425c00018098bb0001a139c64000c1c2a2400129bf3200036081e107000434804e2f7c080066026f2c000a,
  0x2c31c003c0809bb7000384803208001191410b88094081849f000d8080b4080632f003ac8809681af5c002a0fe808000cc37680001e080020b08004d501149d0050639bd4001625ecd80044082dddf0001f08034083226f0001c8800e32b4cc002208003a1005d18801e088008d000114804eca071000840e82a8000c253170003201d98c003a0801f510101e8806003e8080038080391d007868824a0800347063ccc814c0284440052080055107cc9881080d9de801d6081b09d00023c801e78476000700800b5d03b880803e080874700e11c802805556c0074080151f01f6c4803c031f8400400800da307598480da0800bcb0240e081ce0ad8ac000c0253040004082ae8d00024c8114088d18b00009c8006260bb0001e08131cb000e4c80140886e403d80813bd100016c82da08440530000d8806008000c12b0098808a080009d17f8bc80140c312e70000048010,
  0x80ca37000b7c809808069c500113c800c337c1c045425f79401fa0850a8000616171c004208003711ac318804008013d503e658800e085be4f0001e48034080f4550003fc808a080169f129cf0800e0612dc002a237a600042082bf690002bc80b2080048b3de97882540801b4700d990808a0eb7ec0088947cc4000c9aeda4005a080708d00096080541069c800e466315001fe080139f00557482d208049e1001070801807a4200036cfcf0400b208002cf0abf9080140800f2914c8788004080007f075ea0803806f950002808002d708004ff01536100020199dc01e00803835000d2480120800e8f022cb8806c0813d5100116080100800b290526808012080930b001adc8012080c3010082c8806e080d0ab0008848438daa6ec00040809931007f5c80180800bf5004b6c800608159670012d8803c08329890006f0803804bdc0006412b718005c51e5c0015645da3c0088,
  0x20df0000e7444dc002e080002b622ed8805c225a00000a3491f40024080013901245c803608007c3007f688012080118d0408e4801e0801d8703b8f8800808003cb040bb88052080044f247854804e73a658006025f818000e6c7ad40004080010d028ddc8008718d24005e08166af000798802408002934193d08036a0388400720819a3f0000c0803608252cb0005048008080326b00240480040820c110002f480aa06c388001e05f6e40096081605b000700810c0800e570ba378843e16983c034808c6bef0000848020080d355000a648046080010f021390801808003d70163e080500800fe901e7c0808a3e84b4000608009490018e0801e72196c00784f26f400360a1e16500000880105a445800140800a6300b3c080660801147002a94805803408c00141e979c00a2093281d00002880700802e3300079880080800a998f16c8802829119800140d7230000a,
  0x800d01022db8804266240c002a1aad5000124c72140018080eac500015c80c808006fd102004800a080872f0003a8813208f7b4002a08efe000320805e45004b44808e08009eb099120801831d7f0003e17e364000a077a6000080807e010001f0805a080300d0466c4819602e230024c08352130000488404a24310010c080772d01a3e8803608017b3003474802a0800161b3cef880080800a210022b8801008e7280068083ce690000f880660809da500056c80180801ea109c4e480163709b0000e089113300001c80180800df3071504801e080094d0019e8800c08003130f16d08004080015d013668800e14a2b4004208001f3108008804e080b9cb0007ac806a080210d0e9c58804a24dce4000a080078d0024f0804e0801471092ff4801204b210003816ed000102080040f09521c80f6080038f062630839c0800985bd09b8809408001f30692d080b6080b5ab002c8c829a08000f17b92908070,
  0x800fd3000e9880cc0336e0000c969ce800106462480030081b9730003d880361ad0cc001a0803a2b0010d8804202ad9c006a01d790024e7ba304020a0800aab011d2080b205d1ec004a06f328002204197c001e0800425093e588060081994b000af8802c0800a3101d6b0802808008dd13fe00802a0800139140eec800c0373a400740800dd5002984809c08047e1004e64809008016af02f084823a0c8ce002d008001076b1dc0805a08025810020d4801008002c564bc24800805065c001c01e3fc001208001cd03ab00801808000a70abb10806028a250001e47624400020800bdd06275080400801337002310800e080306700a6b48034080060d33831c803e03f1700300041a50005808046390037208060b5272000240800133015d38806608dab75000024803242c118001eb8439c02b20801087002d88802a0810f3300022c801008002874c683c8036,
  0x801d4b007920801e080035901d784801e08004fd0134588002a9a68c006c080015b027a0c80180801f490038ec80300800407006694803459cde40060080037312bff4802a08007ed012c00801e080433700254480121b61e00002080263b047a7c803a0297a801080804859008ce884080803127000b28808c080826f000850801c9a447801980800727027df880180840813000108816e0a7094003e0c250000f608000fb97957c800c0939a0f0000148028080065500837c801808005ab0211d4805004a044007e081f7690000a080120817d2f00019c8018080df690004848028080009d08000e50657e500620acbe8001c0231c000ce0803c710005bc80120801e8910cd808088aa1030007a5bef8c014804c92c019a0801b3101d008814208166a50007bc804a851c200406082a839000a2c801a0807969007b2080520800c070039b4803c080017f0800713012ce5008c2f2684002a2d1348006008000e901c6d88030,
  0x12502c001001b7d4005472d284000c06fedc00620800ad90c1990807c024d98002614d8540028080015d5a67d480480821419000204818c029c94000e080f86f0000f8810c750300005008016390d0a2083d80a8d10018009e7831000010804c87b7a800780802185003468809608001d303d494801a08001eb36bfc8800a045d44000c0efb2c00060801a2309c7b0803208009ef9b771c801009d4640012080080f7324988044bfc660003c03c4d8000a739efc004804523400560808f3f009a18807c080002f08000670a01a10014600908003404f110001a0800c83080aac80162ee75000240805afb019b488014080008b080016f040cc1009c081505f0002d881b608c6bb700002c84f608043a5037b30803808003c700efc0802208006fd01e5c480780800ad90041f4808008002c505ef9c808a62a1a8005a080b3770001fc80c40800aa94c9434800809b51c00a6,
  0x7aa0cc00087f659400240ce1c4003c0818dcd0002b480221ebe38006c08000b501e3c0800e15c16400e402b3dc001cb16a5c004808025070175ec8032080006d1db5d08094080022d016c38819259beb402400805deb01551c83ce0c441800340821703000720801e0244ec00361394b80290080465d005ba880540800c4100149080180801229001ac0800a08a3e89000024804e082470900069080260805f9900fb6c80060831faf00024880101e1428003e08003f51f9a2c801208000b508002410142a9002a564b3c003a080007f08001b705f371002c08a38f1000088804205efc400ac9beddc0024080cf6100306c81580801b73000b14817e032b08011c08003732168b082bc080094f015dc883800726b800040800d690051f080020821ea5000334800402f2a400080654440042080010f03107080040800061090dc8806c080042702ffd0801408006410031d8807808111970001188012,
  0x8000970553ec81f4b660a4000aaf1940054c08008cb293928802c080ad65002c9080120803a67006e3c801c09fc3c00b60800f4d0086d88004080025f03f900809608265990007d48026031208000c0816add000310807e990aac000403570c005002099c007203abe8004608c3247000024801e081d3950004208002424514003c080144d0e987c8018188e3c004c0800233162bdc80da080394d017a58802e08007c9ad6d3c80ba074b0800a489e0d0003c080e02d0062a8803a080025117ab04803806da8401e008037f7011ccc8178080042d2136548050046f34043c3daae400660800e87128d60802c0ff3c8007e0800a930021348048707ad4008a0879b97000028801c080013d08001850161d1005a108e04000c7cc6bc0048535f2c001408041b700f01c803441fa6c00da0800ac16f70f0800a1647b400060819edf000210802c080015d226aa88016,
  0x31620c0018080622700b64c8066080076d01e40880ec08034450025308046081afc50004ec80489135cc0024080189d27780c833608000c551f360820c08020c50c7e2880040813ba30004808048080047f012cf080020800b11002e9480460837f7f00036080748455d80040083b36500055880062a0114003e0fd250000c88d3c80034031170002c0801795009d28800c0803437002a808022080143b09dbb4824208013eb027e0881b60a3d54009a0800be91ed578804e06c7ec003203bb5801f2080335b013de480be7b5778001e73d5d400a808000fb00e1e4800c080028158ad548188080051501e124805a0804285000430807005b7d0005008007cd0058f0804670ed5c002c080279d0016cc802808017a5001134800208015c50fdd688046080003b0920f4800c03858c00b6048fb8001e080fc6100220c800a08009559d31e88062080080558c3dc806608012c10082a8805a4c44d4001c,
  0x8006d90389b08136080145901d94c80600821aff00021c803c080064d08af0c806c080332501f68c80063537d800540406e0001a498214011e0735f0013e081b7cd0000e481bc0801105002424809c0801f1b00824481bc177c0c01980c9c0c000821725c005441f63c000a08f90ef0000308026666dcc000c080ae61007e14806c031b14009008005cb036ab4809604dd9800a8080a49b000d18803408034bb0014d0806091389000204b9e500024080026b0f6508803c08082930137b0809c9002a8004008002bd2499188006082ea8f00057c806843a3cc006a08a2e9300001881160290d403fc10806401841288ec006273df7800ea0800c73003c04802a1e6ad0001808067ab0009e080101caf40001e08038b70293f4806803394c00240800e7500137c821c0800fa7003464801c084e017000054803e146800004616c2fc0018,
  0x1cc40001008002d73398a0802071b060005e55c3ec001201a280014a5e3b6c008a080c0130039a881d4080001d0c10b08084081122700061880081273a8000c3df90000640801f9900c6488036103884018c03cb04006c01edbc004208b02d300001880900801147286c388038026b580024345080002a0800f0b009f2c80346c42cc006208b4000058080007113a5b0807808005d5086a60800e08bff4007208002950518e0801617316c000208016d906c6d080e4473038006c01c910002a0801ecb003d54800a047ce800f20b8a84003a08143630000f0810204fc740192080594b02f23881d60800f0d007c2480520f4488009e2fe414019e08001c9080026507bce10010058d40004408000fb080028d06ae59000a0b3f04012202b5a0006016d7a000726031840036355f90003002a8f00090,
  0x8007cf043f54824c08029690014148028cdbb1c00020801a510101d880e208092c3008f64803c080c51b00117c805a30484800781d3448002a25533c000e1c19d80072045694002208001374bc720802a8dc92400129f211800080800a2109198880820caecc001207f7d002e48ffd8801363b334c01100801bf712f05c823a04e8680004080003d16ed2080d2638e14004e532860010acc0b2c01442a1484007e86808800040800119018c008002349f1c000409f521500000c80240801c811a7c9c803008001070109ec8002080025908003ad007d4900880237a8003e08038e1000b9c800a6b8f0800de087ad6b0000fc800608012df21c1e0805c06fcb802a00530780294080018d02a340805e08011150427bc810401adac006a9ab558008c0845bc90004d0806c173f98000a5278d4000c0803d91000a448026,
  0x1c91400066eb950000c0800dc90015d88048034ab8005008005958f57688024080016708002b30109a1001c1c087800240801e130f0de080065cf5bc004abb4380002e01eec4002a51d7d0001a541f54008208026c90099188036080004f93534c80440801f670286cc804008020ff000a7483421cba200014086e08300008880060815623000f448028080042700660c807227f1f80132080098f0026648092080032908003b900f9b100540802345000f58804208006b9067ffc813e0205d800de0800e3500e11480480595fc001c03e45400444dbc8400960806e750006d0803c5cdcb8012c07570000dc09bad80024080015b0800241019b01003608005ab334c148048081268f000294802022448c00e4082824d0002bc8022027fa80218080b00500039880ca2f115c026c06748400300800cb9809ddc802238fc88005a080416b00087c800610d358007a,
  0x805e39002a00800e08009a3003c7c80b4040994000c089e9b30000bc8010040d1c00f2080c541001be0819008009ef01ca40850c11508800128e97ec00c608000b33c066880040800ac109ab308018080900d0006c080244430e800060803c6b00549c8008082835d00016c800408005c9002dfc800c080197901ee1c800e080b327006160800408005ab00a1e880740a4f64f000010806a08028070031a482fc08047bf0014a4800c080013d09572c804808066b500cadc8070502914000808000b502285c802e0801ab901b3908002081439f0001f48054082892d00013c803c0802291005f6c807c08017b3050bd4807e080013d0f9408802c082060b000080805e0298bc000c08025d90009cc8056080003b049c0080280200d0000e08077e9000b5c80100248c400b60b345801867d9ffc00643acdf400800802a73000dac820a0480e000847d805801f8025e5801140800083080041b041e01023e080229f0d65cc8024,
  0x800833023c60821408046810008e882060800c730021dc8042047908007c08ae073000030802c0802f0901634880780352b8000608306230000d4802e0800b65072180804e0800a610703ec8056080024102c6d8c02a02bf84002206d7a0001401d6a800c6a44adc000c0fac840022080065535dc30802c0809575000238808e59d204013408038d503a664801c08047e100a5b4810e042ea0022e04efb4003cd5a7ac002aba1e18000e08000ad229d5c80360800cfb049490816c4e0018050a048dec000809241400760816f7f0002888038153698007e0803d7900268480360800c070016708006080059500afb4801802671c0028027624000e0803db5000548801e080a86d003814804c0805315002b8c800e08007c9005288800c0c6d4000301017e000c40477a8022a09d70c0010067c440036421b78002a080158f00df5c8012,
  0x192690003206e6e400400358bc00120802d4d00061880140800ad90e74a0801208008511794bc801008045e30057fc801a1f8d58003c0479f0002a199a3c00480895c4005ebee690019a599b0c0046080eb630019b08150081c9310008d0836c0800a970f57a880441cd39000b808000a3017220c0440920635000028804634d94c00680800095d08ee481840804fdb0006e4807a08001df431a808046080102500df4480781f31040026082d359000508806c08001010681a0801e082122f0001cc8036080132d0787788012080083f00a96c804608073570011b8806c0803ee100087080c808020ff004a6080f008009854a3bc0807c087a38000e08001370911ec80c008000830414ec81a808378fd00005482343d68fc004808004cd00acbc80209e8a6c000a08031ff0269108006032c4c00020800923004600807029556000200801499109a6080880800167079d10803008be25f00003080c8,
  0xd50aec006008000df080036d05976d00620805a3b0292d0802a75532c0042082445d0007a88030084bd190003c880820810453000174804aaa426000340805d95013c38805a08000d301dd8481be64b6f8003608190fd00012480a60800d790546f080d4080d51f00012880280808e7f007998807a08004630097c48006751688001625a5d402ea1cfce800f4a4715000a20a1c08f00000c8024080186700198c80301c3404000e0f8a58002e7a163c007447c35c000608001cd1402a8802a080249b02494c80a803a8a4016c26cc64024e06f700002ea14924000e188a9800248413400004080004f080041b037e790012080008908000950f43ed004443b2140040081451300018c800e0801eef00d55080c00803d1f012070805408182b7000d88806a08004250f7044801432367402502503bc011410f29c0032092f20000a08312790001bc800e0800a99010e108010,
  0x45d8b400020cda38008e729e7c00720272e8008408175730001e0801e08000e308005110131dd00ae0800c6d0033a881346e296006ac01d628002a080a11b002f64801a01c280000c080014b00f848805408013af06a6c0802208033f100081c800c4fddb4000e12d6b8004e080058107be3c8052586d88004a080024100890c80040800de70012cc801e023670007e147edc00240cbb44001808023ef005c7c80680f736c002808004cd0075cc800220958800040808d85000d5080320801ec50041bc802e0800223021c9080bc08002f55a1c58802448917000163cfb04004a080645d00b9b08090080b91b00061080f40f05b8002a08024dd000d2c80ba0801139190c8080e40820ce10001c881c80802051002568831237035c00d20800565006ea08086080013300c13c802412e774008402608c000608fc68003601cd74000c080052f0bc4ec8040,
  0x800097a3ee40801808000590800083142831002426356800209312680096a699cc00280f52740008158bb4000a08000ef080032b0117d9000c0827cad000150802a4efe04006008002e70051cc80720806b0f000498801208028490022a4801a15ac0000100568e00032080010106d51c801c4d5524001a080d2bf0032908022080624b00645c8032a7bb98004608006c500759c8084041d3c00500800751004f9480a008215630002ac81d00800f955fc5fc851a08654d100006080623aa954003a08030a30047b8806233e6b400600800cbb65b84c81444af29c0016080003b0f5370807804d1c0002008001cf6e4580803a042414000c043464000c08001af00caa4800e0801e2b00e0c0802801a55000380800883051d0080c6080d7bd00023c803c573b44005821942c0008045064005e080055d02d48080480800acf0f1d70800e08003fb04ad4c80041f60a40030,
  0x800f6b10d934826615502000ae120434004c0464f4001202812800305b4898026008001398fb258800602961404981250fc0028080096b001b6c801e080166f0b7660802a0bcfdc000808008bd18bd34808208007b5026fe88002081930f000b148016560598001207bdd4000808040bd022b8c80040807ea700024c80300802afb0144cc802608247ab0000a080280a54b0002a07a004003c70cb240002080675101e100804603455400186c24cc00020a7440007611172c007e0802263000768801e09543c0038091c8250000148078081363f000104805a4c56f8001e080009d080026b04d24d002a01b4d8002e35ee9c000c0804307000d5c807a080051b372a70808408002a101be388054080072734cea0805e1b4c1400020459a0029a080049308004cd00b89d054640786000a20801e4900d2d4808802b7c40060080049d03dc748006,
  0x236690000c08137470002a8800408006072ab910805408020b9002958802c080019100ad50810c085ff39000078800e080e833000df48006080102b050ff0811a0800445083ce4813808012d1001cb4807208186830008a88016ac920c0002094ca8002e4e86f40036b590b00098080179f05b46080180834af9000110807208016250058dc806a0800e95036f48800608227a50009b4803cb9d77400ea05ee6002fa10ee4c002c8a7fe400580801ae303f414802a080d23500273080a808008cb006240807e038c1c03f608297a1000288808c090dd9d0000408042080a1ab000854802e0800b11870c60804a1586e400360962365000020803a0eccac00c006b60400088a622c0030021f2c000c0804735009cf4805208002592a66c0803208008f98b43e48012080158301295880188d9aa80024078dc000c0080020b010c4080ac0800167015dc8801a1511fc001e02ca380046,
  0x3def401300307d401c44d4f7c000c16e23c060a080015b08002f900f9f1009008014d505f01080201a9ef000100800277080048101b5d1000c058398001e07f494001208ee18003e110efc0010082bc790006e4800e080d891004b40803008002ab009a6080780804be502acb080040800ab502d9a880540800ae50bc4c080ec082ffbf000178801208008591d569c80240802f4d000674805a52049800360803929000ff48076188fd0002a322fec003008071050186b48002024c28000a043a7c0038268604001e0804db101d138800c080071f010ae0801208213610004dc800a080152900a218802c2a45700048032e4000e20d104c03a20802905000f78801e105fcc015c0800d0f0124a480b01ffcc403fa029370000c080011b01f2188044083ed0002409048800366c6fd400060801c090052f080460802c8700ce4c80665c4c480044,
  0x72ef64000e86f36000d8080044f009b30801208052c9000494802a0800a67012bc8801808017f500cbf8808e0802b3f003cb4801808010c10343ec80e406c4d401b608070a5000bb88026095110f00001c801e08027170103c080480504b0005a0a8cdc001808001df00bb7c801238b268005a81d4d4000c2d4154001e08355370005208060080002f0c63e0801204396c005401e8140214080391d00a0a481fa045da80022087d44002c080017f02d00481085d9fc400d00800a991ff3ec806ca64e44002a080003d0726008044080689f0003f880160815247000c6c80440800209080021d008385001eb8d8d8001632df0c00d258d4780026021404003c0802c770404a4802e08006f7039138802c0a3540002e080078d0b229c806e08097390025d88004180000bd65c0080241f0db800cc0803f410004e0802008000c7a762a0802a1e577400660814741002140801e,
  0xc0f00006cc6cbe8009608025f9001b0c801ab80a780016081631b0014648078080144d00b6948398080148d04543480940800ce502d06c8138080007f145f8c80960807b71002508802008039fb000658800a4ed14c015208009fd206d40802a39215c004808005cb0e8e4c802206d488004a0800a639ee1ec8042080012510b680800408000a70269e880200802f51000f888072080080500ae1c828c0801c450114cc80480a4874010edb291001be0806b930009f4807208136ab0006d0801008005771827f08056077b840028080464500e8d480140801d41000b84803056d5540024083a8a70003c4800a091737f000030806e0800a4903efec80640809c9700255c8024080097108e23c80620823a7100038081020801fbb01804c80b208019cf09808880f009a244500001880b616d44c00ee08005270bbb9083540840e5b0004388036080e3230002f4801a45a62800160801181000edc81e0097697b00000c80bc080835100607c8004,
  0x801c4b0092b480ca4132b000080214c0020a0801c4f01835c809a0800f950014e88020080031d012f98800c2960200006138d24001608010690281b880148591c0000a0818233002634809608002ef042900803c080a2d700043881da08001f304c614815e85983801e4086177500003080840c5d78004e13274400666d7d60006e07df3c007007c8b400064e1e780068080c3cb000548803a080027702394c8014080079d6a4dac80c001a174002408010f110d4bc80d604a1d8014c089d1290000208006080017f705b8480be08007cd0a93f8802c4fd0c0001e24aa7405c4080894d007e7c80400800ae51553ac803c02568c003803f4e4001608008050464b880120800b9b025a9480901170b400060807f630038b881080800c070988f880087e2618013e01b4f40082080087101b37880fe0882f5700005c8012259378001e08008cb0328c4808e,
  0x1c040001659f45400180939e4007a738f70001e0bb9cc001c08003d7007a64800207f418007808536270002f88004080001d177600c03c080094d007848801e080011501074c801408008ad0163f480940806dcf000f8480a8173d240068b0ac7400220800be106b5c880426ca0ec046a08001af01afc0813635736c0158080d39300407c8016399d38012208086c500f6f4805a08001b700dc0082160804e3d0004dc804208003710601d0802808062d7000f008030057d20003801ded0001e2eb85c00060801d890a7f088022080281f0152c4802421d02c001e0809883009060801e0800dab0c34ec801243e840000c080139301f8d8801e3b1c6c008408fa70f00002480240849fb500006c80a4080266502f44480fc024ae4057c48ef44009a0dfcb0000601c02c001e08000f10800293078a09007a3910fc001c0800611063b1c802a08e9680002,
  0x8011c301ea348016082cccb00015080541d6298005a06c144000c08008830164f48032584e18001e13d15c001e08020a1001f408108b3cdd000760800a7b3c30b48012080001f0fb5e0805a2b9b84025a1d1c3803964572d4032e080022d0108908038080730d0026c0802a8417a4001e080009702633080280800607080064d003ba100020807b010001dc802801ecb40078115cbc00265e3d300010081d23f0007508048080189d0270608090080d021004800807202e44c001e08000c103b8e0800616850400380800b89034c4c801808001b100ff7c802e080007107f4b8806231eeec00dc066744000c08001150156e482100800083080016706e1e5018079cdac02c6128968001e09710e300001c8042080003508001252622c90084c390b00004bca4380008080024b01ac1880840a4810017a2dbbac0166bae7300030100006109aa70803c08009d9016c08802c,
  0x80035506cbc4800c0995c370000248014088099500007c8006080b23f0001a8807e7b87c4012a0800b3f002cb882ea08000c5a6f31c800408003350409ec803c08001c1008fdc80140802c0f04b50c800608009eb0059e08052080045d18dbfc801808150910006b48014c0a76c004e08023290cf7a8806a40683c00020804b430408d08094056028004a03d15c022c080048b5722ec825a08042070263688054027980000a56a2c400080938cc000c0800293cbcb34802817427c001e08009430021d8804e080008b307a9480320b2928007e08038cf0004fc8006252af0002e05e3bc000c0c237c0012080024babfb58803c08045f700bd608012080032901758c80c80800821018af4808e1bb9d001d0650ed001e44c63f802000492c803242bcba0001e0806ff50007fc801c10892400380801fe1035d1c80045b9494002a0266a000a808039a102d93080aa,
  0x20b90c001e08002ab0084b08010080068300e5b08284081034f001f4881e05e1c180054080018d0c0a00802408181810021688058049038013408000b308001e7030b610040080013900dfe080381cf25000706487b0006608006230045e480421a2980000e085924001c080006508000c514c215007a082af8014e0801fb5017334802a080ada50005288014080684b000320805e0acadc0030070be40066aa45e8001aba6e54003008085d300077c807c1a2d94005c08023c900518c804608023090036188320019da8016c0828ed1000bd08014080ef71001cd8803c038d50000a24d3ec00060807759000b108012080051505db6480080814261000f8c800408000613ffef48036080103d03fca88054080215b1215c080082bc91000a008001071936b080800800b990154d08070081ccd9000690848c08010a5010308800e8a12c4002808020ef01f8fc80021231a8006688532c001c,
  0x10f4c0017808017b9014d9080d80e5920001e082043d00029480201bea8c001c08028ed04ef8480180804ee900a04480e608008e10022708256083f62b000054804204674001dc08001a30b0f988148ab7d58006c03a7a000080812ca10023308016080337f01a8ec800208779b900002080340a79e80006080018d2a0bac80484d0b74001408072ef006614800608009ad0044d880100813b1f001b4880180328c800ce502a74007e080cabb0010408388aa34f0006c72fd9800380807ea7000218803408001c90800377008701006e080fa99001edc80e808007c3003b3481980806be1000744802640c9e800420505f40030080260501caa4819c080026b08002d70303e501267854f0003805d40000100866a0003c08010e74b62e8806c08001611c8690800e077af4009c0802597001474803c08013bb21557c807208114a70006a0800c02f1c8005e080034726ca0c8110080a1ed0016e48090,
  0x638fd0007a8674c40030076214000408009250035dc80540801e8900abe48002030d180022421a04004a3b5bb000600b741000280800ddb1918208014021ce800907ff4080034119e500026135e2400048a0e7c00200800e4b017fb480220801a11001398800218d79c001c05eee400060803ab7001530805a0c4e8400ae080003b08d0c08038029150058214110403be5bcd10001a0800841001afc800a0842c710000a8806008001750fcca8800807e2780096080335f000a24802a01bf28002e0800a7f00fa14808a083054700064880720d413c000801bdb4001c0800fb362522480025a6fb800283768d800021c32f400100830dc0018080a52b00024c80126414f0000e08089c007e08008ef002288806408003731630508066088062d000114805002a8bc00300802543004dbc81f2,
  0x85ea4000c0328340082084cc91000078805a0800eef002d3c8008080006b16683480240adca40072155d980064080480b000630803e09e7745000014804008000950185f480086d36f4002e08322570003a8800c0b33d000a8080002b080011b0ab4810014d0c1080034082337d0002d0806e08029230076ac80b808047170071f482e803651c03cc08001191dfb1481b60800f291c9fb0800203427400280813843000834800e08001bb1ef860801e03adfc002808134c30002f4801a09f1a0001206616400185c2dd4001e08771d9000070807e08019ab0009bc800403c5c400961800007c2a12080200800115039a608010080f0bf005280800e08064f901d33c806037490c001608008e102b1e880b4c440d000660583ec006e80d8c800280256c800080e92b800c02ca65800c60404bc06b8cffd2c003053eb0c00f20447f8001c,
  0x8281c30000fc802c15aafc0070167c1c001a8e2970000a73c7c400e404b09c0020056e3c001608049030009a880120805a0101db8c8050080d3eb0005b480306bef94002a08001390800167032c3100b40806c2b001108804008004bd45ee98827005842800d4080059f5d5020800c08007371785e88292065e8c024608cd643000018801a45184400840800c4100c92c80e808008214328ac8002bd546800121d4be40016037a58002c9753a0009a0ec094001208002a1024f18801817f838010e0867d15000084801207e378009e0800083086a748072080091d001a388022126a1400a4099793900001c81ce653990009c0800b11215cc885f23bc9f400120890e270000f0805008005110037f08036080032b009b5c80a8082a2f3000554805a080232704940080167a2884007205e2f0000c080803f004e4880846d21b0001208005cf00d9448044,
  0x80f6cb000150802005fa500120a344d001f0080137b0391b0800e06280c005a4e4000003408058a9002c8881860ad46c01a4080067900ddf4808c2f1c8c0018081c20b000284806c0a685c004c0803f7d01b27c80360801a2f03942080480b4450000e080174101b0ec80900552ac000695048800400378180050080e78002808003e5017bf884b242943400ee0804c73001098802061fe3800245318300090080024b0c2c50801c0801d9f0259c8809208011591c085c800a08000c5035b8080249a9e48002652753c002e080d427005e50800e08f08cb00003480ba08000e508003a1023e01008e0dce24001e0801c2b005d48802a0800e09038afc806e0800d69001238803a0443f400bcc27e6c005e087b8710000308282099d8a300000c80e6080156500220083de34e80c00a808060c006027a4a40040080303709425480847bede40018,
  0x86cb7100002c80280989cf100000c850a0981a29000018800c0270f0000e8499c40016080217d0028c88036080032b0441fc8056081e715000370802a0802635000824804e080033d0060e0801208673f300003480340800623004614800c0800f6b0011dc803e080004708000e9605601001c0831819000048809e080019129f23480661537c000120fa5dc001c0ebb240002081cc1b000aa08004035808003608056750007ec800c0809fb30003848012082315f000090802a0800655062fac8044064ad40118026514002c0818d3d0020d4820e,
]

theorem S0 : RSFrame.seg 52065217000000 52065217998842 0x410400000151540114011154111400415410014451545105441010510404010015104401504414400054510400400455010150044501011010410500105441050110540015014110411405511451104550141410454014141400400410044400505510440050551004415010100541504010414114401441411410140011441510001154450004015441104511400014415044101404410414014411040401405100500544415055055511441441550554555555555551451555555455455555554555555555555555515555415515515555455515555555545555551555555555555555555555555455555555555555555555555555555515555555511555555555554555555515555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065216991808 0x0 D0 7673 = true := by decide +kernel

theorem F : RSFrame.finOK 52065217000000 52065218000000 52065217998842 0x410400000151540114011154111400415410014451545105441010510404010015104401504414400054510400400455010150044501011010410500105441050110540015014110411405511451104550141410454014141400400410044400505510440050551004415010100541504010414114401441411410140011441510001154450004015441104511400014415044101404410414014411040401405100500544415055055511441441550554555555555551451555555455455555554555555555555555515555415515515555455515555555545555551555555555555555555555555455555555555555555555555555555515555555511555555555554555555515555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065217 * 1000000 ≤ n → n < 52065218 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065217000000 52065216991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065217 <= b) (hhi : b < 52065218) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065217 52065218 RSData.cov b hb hlo hhi
