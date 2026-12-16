-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065223
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:40:29.202472+00:00
-- url     : https://prove2.me/submissions/d8ef2672-f4ab-4308-9ef9-9e559b1e4cab

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065223. Every even n in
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
  0x8014cb0013ec805c0773a400760808bd500429080265bbd04018a08006833a41f0803e080257300069481660802717002e98818cced210016e67cd7c0042d80db0000e08016d9030184801c0826a9b0001448012080010f02aa08800808075fb009d48800c080552b000d70802a080268f0010dc802a0849c850001a8813208005570800593002ef5013008052eb00036c810a0802755016fd0800a1f1c4c0032080e87900386880400805aef016488801a3e1aac00480cbb46d000004847a08005a7013ac08144c429b800940802089020a30802c080359b000428808a080c93d0006ec804c08003350197ac802a08022030032288002080013703ba94802409d15400100816f61001a64802c0803afd00061c8042080092f00a250801c49ae980006095607300000c80240807b3b00059480540802e97006d4480484ea4940012080026905a0d8800c01eff0000c20f7a8001e0215f400020c48e8008208022db0104ac95ce,
  0x80026901ddfc80a8080dd690017ac805098fcec002208002e70301088014080abdd00a6f08030081fe7f000290801e81a804000a08002f91de140802a0800239016b3c80369d4e800056080006508000a302344500e49b3f14007e033ad002580199a004e60800a99024424801622f8d800540800241080051700d441000c0810b55000168807205e2fc007808aaedf00006c80aa080040f008f80809608001df62f4ec8004a45f14007e0385b0003608006b900c39c800c0800a7501002c803e080d50d0025f080104028700006080624102760c803c0561cc003808cb8df00008c802a11bd0800280802bfd0057d880080800d81006568800a080f73100030c80480800679062784803001bbac00540999da700000c80180800ad900450c800c0882f7f00003c800c19d3ac009e08026dd0026c083407242c000de808fd400268349e800300afe880004080116f11619080121467e4006c,
  0x80752500020881c6cf1014008a082c23900019881200331f804740af500002a0800f5301779c806001b75c002cb65484001e083d28000c080169f02dbc08018039130013ca124e8018c080033514a780800e084fc2d00005c8012080038f0223c0802a080022308002c502585d00420bf5180048080011908002d7012b49003c153b60007e7de234007c085411b0000fc80b60802f510142008012807934000c0805a3b000c8c801008030a9001af4805a3eab70003e035bdc0052083185900015080440805b790042e880100803be10449e880aa03a09c001804d7bc001e759a5800120cd38400160edb58005c3c2d20001c08157e50005888282080e749003b94837a0820ed300011081de080483d012b9480560800653002c988016080010f02aa44807a0817b910003588012080e9ef00080c803c0736cc005ec2d8700024081dfcb000258805408004bd0800665003ea1008a,
  0x7213c000180800329007910804e0b8eec000c0800fa3015e5c802808001d3080058f00ce95006c7f530c00142b7d4c001e080187d00c9b080640cdab800420801c8b001d6483b080b39c001e08e3b8001208018f5039e5480580800e8700599480729c6e7000260806965000974801e080003b0a46788034081b6d1001d40801408008a5009058802406a0d0003c17484801300805147000588851c08013c3000b40806e96e6b400580823a890002648054022bfc001408004d594a654808401ce2c004608028d5001cb0801a041974000c08481bd0000d4800c0809cfd000584800a2a13c80054080004708000c1039c31000e183d04000c031b04002806cfb400260a31e0000c08010e70035f8802e08000530c17dc803e03adb0003008000590741d0803c0811cf50002a8802a0b9bac002a08043c7036d1080180800d850052c08052aaf6040090080008b01a64c801a,
  0x8020ff027024803208db7390000288018134e1800281c0d2800380808f23005ed88034080017f07a8e080560801597000fec802e134d78000e080010194734480cc18c184006408001cf01535482302cdc8c002e08000290cb3a080d20a85c4003e08002a550a640801202608c00104ddd14002c0809bcb000ea480460326e800749e8a5002620800101012834801808016d91b9c248002080095557d2f8800a087e5ab00003c801414b61c01480549b4002a080cd490063d880720583d40006082149f00007880547c578000f60809a9d0080ac802c023c2400ea082051f0000b88142080f23300056480320800907058e808064214698004414ac50000c1d12a803100eeed8001e8bd6f400180640ec0006080bbf7002880804408002958f318880306dce28008208002e7a6f3ec8096085853b000168835a08001cf0bce5c80600fd194001a,
  0x8013690031cc82800800fb303335481760875587000058801c080011b068100800e023b6c000a080044901b4b080680800233008000807c08214ff000288800672c4d40020080cd2500088480d208001151ca5e881f208017a5016c1c8006081070f00033880060805d0501d77c802a080795d000b388010574de8008c08007bb0326508036080021d006ed4803a0801541005550801808006478fe680801ea0f86c004e0cbe68006c08086990004b081340d45e80154104ac00086028c3400349ca31404860805cc3001bc0805a802b6c00deb0ad500042097cd401922abf88001a080bea900112c803608005ab2045c8800603598c00060999500078248980002406ebb80022080ae130008c480080801039001a9c801e6f942800060809a0f00d12c8024080a5e90008a4808a05f6c000fa0805d190179c480ba0801a2303b59880840800fe9033810818e084871b00007480ac,
  0x37f0500108bcba4002de080094306532c82d408121e10016148006325290006804798000460bbcbc0026080013908003fd032619001e080703300184c800a05b6f800a8080098f007de8803c08000710490508066348dd4004e0a9ed800480800281105d3880a4080e8af0001108030073df0008408021a1000f38801002d7080068cfd0b8006c19bda0001c085305d000348802c68f030029e08005510051b4801e08350170002b882249d0c30001c0803b4501c9f880260f7124001e6f3770000a58aa24003e20d280003615978400e2080001708000b30a45b100e0084b5002561af22c00140814369000e6c801628e5d0001e956b140024034a1c00bc4e6bcc004808012b502bbec807601b528001425fbb0002a0800647005794802808024a100747c8044045a54012c08079b1009fdc80ca0810c19002e6880da,
  0x80036d10b78080141008b80016080060700782480300ea9b400920800a63064dd8801e08295670006ec80360800a135ab20080940802ddf020c88800c08041110027c0802008221ef0003808054093ea80048080094d031808800a02c484007808016af000c6c80441a8cc400c008019490d622c80363a17b0004c080103d0025f8803ed89c7c001c08011390d5e1c80840a98b6500000c805008007db0f1c1c807808003d70045dc80ee0801639000ff0804a75d7cc064e126ee0009c0231c800360807591000b44805208016b50054d88072081316f0008dc803004ea440008a21cb40090080183b0019cc80060800f0d0048588004c811b00030080121f008a308006096404d00000c805a08001fd00a8f0801808012d1002f40800615213c00a4305b54000a1d74080044081a9bf000550803a080038b006444800608016750193b0808c080021d195c68801c081203700030080aa080b3c00ee,
  0x8003f140dac080080800859054470806408002d7a96fc8806e2a8c6c013608001b11f08608156080534502f7b480b603dfe800f40801ac90ceca0809008000bf02568080420802f110007d4802008030b9028a3c800c31a7dc000c2c3d4c00224b6468005008003052e9be8818655a75c04ec090002500002c80040276fc000608009e3005c70803c08023e3001db8800608019330036b4800806b68c003402d4440042080010f15a7708018081c89100030080920800151080029500d64d000c0810f0d000fac801608000bf01daa881b80800f67003cf8815c080048b0800577003cd1003c64a0480016080031d29d92480080b7544000a0914e800120801367008cdc801823370c00503b4ba400b8daf2a400c002c7cc0008080169f0011848016081495d000ca880120f144c001a080017f0189508028080089f0d80608012080e6bd00015c807a64862801e408000a301ad0082280e8e900318,
  0x82309500025880440813f25001df0805a08200dd0000a480781567dc0006080092b0148408006082763b00049c80280808023016ddc806c8ed07c000e0802bcd003290804608001331644e4804e09c4c800c2af21b4004e2b4ba8006a0800d8b002484800250b8b000ea270974000a1dfbf801d0080a70f0024f8802a083d44700008c810804564c02ac42d3540156080de5b0006e08028080a98700069080440800c2f09a55880280800f4d5ae3e880660384b4006ed8653000be05445c008430746400620223a801fe091f7cd00001480220800ce50014e88030080c6eb000fd88020080100301505880180811545000c28808eb13fb4000e08030d70005808010080e9630010e0804e080029300660c801e080015b05a8b8807a08000fb2d049c82be60d41800ee080065508fa848090176364000e080172311f50081680422500004080031d103f68802408006a30061e08090,
  0x8001616a2e80800c08000ef4080c8807e150bb4004cd0dd84010e04282800124585d400443324440004080363b04962c800e1168a800160803cb5017a0c804e08021950067e0800c080569b00d368800208054e9005d74800c0e1afc001202534800460803f7d0217a480307371fc013a17e628011808026350097f8808008016cf005e28819c080529300ae00800608013910165e480780ad6c4000207af00002e08055f30070d4802c041dec000a06a3c800f6080062f00ffcc853c11d1dc001622fa88002c22b7700012cfbeb400606068bc0084ceb24c00120800cc70d36c0804c084b5750000488024515d600002081c9870014cc801c28d0ac000208009710060a080522c9364002408008c3007cec8008a6e04c0042080854f000ee08082080148d000ef4819eb15460010e08051a300075c800e14ef780058,
  0x910b3d00001c80543d853c0030387aac00fa08009552e6080804e081580f001a6480480800095167cf4802a08007c9507900802003b840008a1a6b7c00b44942340028080070905394c800608003fd647268806e080137b02cb048036080013d1fca608052080aa7100027c8086939c50027c521a3802e808068ef00861880e2ae89ac02a22c19a0009c0ac13800120804c07004dcc803406003c00060800611012ed080020802cef03af24801c0801b37024324800e112a780076333684004208c628000c080006b1fea50803c0ed828002a082ace50000e4805608549b90001a880880800da300e1d88060137838003c08001d3015db080262ac3ac003608008e10ef908809c1dbac0003c887d580064086f8b100018081d6080106900147480fa0800dc9013620803c08011a50418f880481db1b8002606a27c00480802a5f00251c825808552d30002bc8366,
  0x69f29401e807800400ae3901f000a208091bb007f0c8046081fccd0004e08056080035f00f7e4802a080644f00f76081002f02e0002c056938000613e5740048037dd4001608000a301ae80800c08009893c5508802408028df01f0e08050080107305c08080640801d8905d5e880e608ee993000014801e080038f005a5081a20800b1534a48480060802dc5026fa0804e0801e130b676c80080804d290006a48076030df80330080033b0048d880a408011c50a85608070080013d08003f5022ec1004a080162506c154810c081f6ff0003b480ec348d0400061aecf0013e02e484001c080467b00092480fe080055d04ff00804608016cf031af4800e080013d04f7f88022080de3d0009cc8048025014002c0812ea700139480343f8694003e0654f8022e054efc05440af5fc00fe0800b0300e66880340800223016b00801e08005bf00bfac80080a06dc00100801ad70238a48036081e8330010f88056,
  0x971edd00001480220805f5d00048080240eb488002a0ae3cc001a5e00f0001608013490034bc801e081c8d9000d9880140800053080017b0b4461007247bdfc0058575154000808008f90abe8c801608062dd001f50801403269800060fb974004c080393d046b8480c2080004f24730080100801b47061aa0808a084d4a7000054806c14a0b400182424fc042001d574009e3e4268002e0df6d4000e08004e1007870801808270c1000e20801e019fac00060821563000a1880ae080da5d00010c801004530c02d6081b89300063080ea0575ac00d83511a4000807f4ec00060813987000430800c08049e7009da8800c08004072b006080060800ab5600574800a0801319001440800c08002cf034b48802c5ac6d0003608012370141ac803c12a51c00f608018850b0600803a113f940062080002b05d958801242887c003608446b900006880a68fa7440228,
  0x8023270057308036080254f0332948008080305b00064c80a0080b9a10004bc802a03c90000800803a2700520080460802b7b002fc4801465fdd40046025ec000844d182800245e2450006208554d7000074806a026628006e080179b005e348010080006103cbf480144fcaa40054089c427000034809a08024a101ca8882a009bd4800c0080ab5b00073881100274180388080ac4f003d0880d2080015101ca64802a65be9000180802807006b40802c085f76b00005880480814e49000118806c0800287007100800608013670aec348010044afc0014065aa400a001c41c0012080552b00bd48800e08044a1002ec48058080015d03f084800814aa9c00168990400002c0eb4c001e5800002d408b2c00c0907880022320f1c00860805b2b0247d8820413e1300358080024b7565a0804204a4fc002008000711e003483f002164c001e533900001e,
  0x8e732400a008000ef2f0f648012083f1bb00013880122982cc0044080041b011bcc80a008002ab095214814c79a19400180c10cc02622998b0004a0801087135acc80600801de1014144801c020c640014dc170400486c215c00220c47880048080098f2091a882f608002f5007fc4811a2c6ed801ce01b11c006a0644e80006083f0e500048c800601a8b000a2080184300f2dc803e049b5000120800265051dfc80645f6a24000c106ee400a838f58c004246f1e8007a08000df063bb48078080289f05d124824c08002e300783480060800dab01189080a80bc8c0051c0800c83001c4880a80808617001ac880462679b40020080db31000a3c806c0800bb73a29dc80100802c930012b4803c0800ab52addc4804408003b300859c800a0590a0000608072d9002bbc801a12b120002e08071cb000384802a2e983000060800ceb04692c802a,
  0x800fd1001b18802a080b8850004a4801208002e30091b0803808005cf02338080d208002237cee3c80600804c67010cdc81da2bd75801060800be102d21c82c601d6f00012078df400fa0f90a80036316c8c000c08002875c2e6c805408044bd0027b480060807591000480804e3a665c006208001e700d66083cc080130d005428802411b64000044add3800840801723009f908062a9e08c0016022bc00008097df000160950ac00322c8a2000600800e7d02cce080640ec748002c08a5eb300004080100800107080011b025621000809a2595000010801038b59000568dbd64003a0839ee700009080680b8a8000240803c17001e988144080793f007b5081c01198b00018080452b005100804208023f3003444801213678800721966a4000c080127d05255480180800bf50f3fe4802a0800dbd009858800208024bb00b14c803a0801e0b001fe0802a086c64f00006c8020,
  0x8017d5019690805808013eb00624080140806719003e98802a34100c0016082dd150001088006ba111c003eb57a70016ccf736801820800c73001e8c8066080136d001c28800a08a4d95000024801a01e02001440801df90056c8832207cb0c00aa08003f5068480804c080511100ac088002242dec0064080084101aae48080b799f40078080020b04d4f480220a3248001e08016c3001a1c80180800d4f001e84807a0bce58004e079f3400a008013c300c8f4802a08007b511c8f880120801ab10a098c800c0932c40036aecc900344080060d0079b881c008000e5051d98802408013370658e0802c0800de500c54880285c0bf800360812dd50001d4806e0801a510b7310805a0d2b5c003c080022d10568c800a08002ef12b25080de0802c87038fdc80e40800493003aa4818e08001d300965080640825d2f000e88800e0800d1f13b9a4811e0800d2d004290805008012fd011170800c0c74c80028,
  0x11f88c00bc080eeab00069482d01e1d8c02220c55e80064078750001a0800da311024c8066725ad0001603b6940038080094d01e2e4803c081626b00017c807022092c0042080138100f22880c0080442301a568801208004c70236ac80188b4ea40012bce0800012080ca730003cc800c023f640086080783500c338804c08002c506e820819a08006fd083edc8364080bb3d00546c801408137c5000f1c800402927400020401b00022080f0d900090c805c099c55b00001480160ac128003e706294003a019f0800240801ec70077708038089da470000e0823a23a12402c20a4358000c0800161024ff0809c6d5888000e05106400482356fc001c3ae5340014030f1c0006084216100004080c40800133012fa880960be92c009204f58801240801d1b037ce0820a0800f430c01bc801a080486b005b18806c0f11000048,
  0x800cb30041f4801a3c56f0017208000950dcfbc80720861d800120820a290014dc80140800685b72f3c803c08030fb0853cc80840349e4001609ed300260080022d0077508550080595d0040508038080138b030040803c026668000613bbd4009411ab64001404ed4c002a6712d8007201c25c001008093d7002124800e08012b500dd9880820758c4005a08003130048c0802c08003b3a6a21880160904a4005a022a580030562c08003e119774001e152870002808002b301b7e0800e0801843000f44801608000ad479208802aabbafc000c0801c4b048f54804e051690000801a540001e0864f6f000064804e08048790191d8810006bce8000609238e300003c806208001e7039188801e08026c9006bec804808025430b4d84800ac95a18004802737800de0815e47002d84808c0a53c400d2080016f0bd7d080cc08006d91603188142,
  0x801c99001f10807e057b9c000a019f8000420854ccd00033c802408031ed005d84809808018d100670483f408078070004d48044081dacb00016c811a080a3f10004a0803c08016e50070d8808808000b50a5528805c158360003a0803a2b00201c82a6041e20005c08001bb00ec68803a08003a1013764800c114054006836f74c00cc7149ac00461b6858003e0807d5300a0b48036545b4000726d76cc000c080328d01417c803c0803d21034bac800ada8ab800200b3f7d5000008801c082533d0003c0801208015f700e5bc80484e3aa40036397b60000808007270067d0802a08002a100707c81f008001e701a7fc810401c5d4009a080090500c960810408068d7000568803c08000c150bde082700800ceb0b044081960800e95018b948074080040712e51c8054af86a4005a080c8ed002270802808003b3006600805408004eb004f988096080073700a3bc801806035400266f28900016,
  0x80018504d8ac800c0800eed000fdc808208000e5080033d0883b10002038b8402a60805cbf00b18080820800445c163bc801e3708c0001808003ad0bb47080d2080085d877344803c3bf4cc006c08022e109921c803801b3a400f40a5414000c0858c3d0000cc8006080317f024720802606dc1c00ae01b6380100817b1800ea084b8f500008480c608001a508518880de0859ec00660872ebf000030802c08018f501fe38800603437c00100801619010a04800ca0d7fc00380251140070081ca150008ac8014080002b080003b07c18d0106080047f016410854c1a6778002c080023910d50080ba4137ec001e080027725beb0804808000d3019640800a967a94001208002230d669880200c17c8001208005570417ec8036aba4d8006408003b901125080f008000650231f08002080434f04ba848040094ecc003e0805957001a90801808000df025ae0805e080079d617b5c801405ef340036,
  0x7f64c40074080007108000e5051975034208003c70071e0825e0ec87c000405f784004208388db0000a8808a0dbe04002a08090df0036308024080143b069438803c08077f3001770801408161270006b8801e20fa9400a00239c400e4080010f011a84808c08e00c001e7ff15000b808008ad002e80800808003f100e8d080460800d8b1b86048032022d80003c01d1c8000408007273afb00812c0802ea50013f880380800e8f07c85880c00801459000f98837c086cd850000c081d6080214f071f6c8190328e3c00440c2407900000480d0028d34004e0808821003f3080140ae9c8000424c00000a8080004718885080120800805004aac8002085688005808ceb81000048802004f178002a08040f90046c480120803ee70056e080280800b11023370804e0335dc005001fb7c000c100f54010c740d3c000e03398801fe0a081401381c684c01f8,
  0x518a0011408e9a83000018803e080863f0001f4812a2903b8001408005ab0029c080360804639018e44801c049c140048080130d00ab3c8008080007f0256fc801c025b9c00248773ec006c1426bc006208001610186a0804e1e76b400f008030fd0507a481260c31e80016080048100e16c80f808525c00d2080bb61000728824603164c001c08002f5c611f480a80801a23000e4c812e0a2ea800d0083377900043880f00800a61380fb880c808001af218a68801c0801f670019e0801e0a39b8b00000c80180800c9d04aa0c800c080788b0008f480360219900032080132d004ef481243b6d0c017c01a284001c082dfbf000504803e13e77800188734e80006b243b40016081387300243080241d45b801e008019810039d881d608009590049548024081cbd900031480365fa7780024080b2ff0002c0801008023f9000d20800e08025b100e7c48018082521d0002248064,
  0x2ddf8004ac0ca94000a31d9a000020808c990030ac80b2080ce80138080954b002aa881f4046fa0005e080524300035480b0081546f0002bc839a02b710008a08005cf002e2c80502422dc00168a795000560800dc714b24480240803e05006b0c81309901bc01044a26cc00060661a8004008001070800191078b59008c08002ef00571080100802f0500e370804a123fec001608026ad0013b0801e0800c77032e74801e08234b3000078807208002dd0e286c80ec0804a8902330c8144080095500244c823401dd8c029a083602b00005880be0a0f2c00124907b80012085e6bb00003c802a080044f01aca080140801ad5001088802e0800581027f54800e081494b000340801c080004708000f107dc59004e0803d1b033924804201b8b8005a74f49c003208000e55bb6d08004080588d012798802a08018eb01a34c80120847797000150804a08067df00a51c801e08118c9000100803c064df80154,
  0x8006850283e480720814a1d0001a8800a0802a65002d6c801a080143b01b700807608009f7008ba48048c1ecb401ac0804f2d012ca480ac08078fb0008c480ec4a64ec010c927ccc00720803ae1009c00800208007bb01d48c8058d70d3c0074080041b02482c818cccc91c018a18edd8001407c19000164d68a400900acf17900000c805a0802add012ff0801801c1a000320ca87170000048018483194003408033fd0190d4801ac8573000962d3994010839a5ac05f408025cf0ca4ec8016080392f00b9a08014080bbcf0002a8801c08021f101d70080240821193000468802408206590000f0802a080007106d2fc808408014452dd89c809060018c00180802beb0008c480060224b8004a080650b00c4b4800a08021b50173108098024b20006c095ac800700814129000108800801a5a8001c08000ef0800139026161008012f3a0002408004d5080055d007889001207981c0016,
  0x97617c0074099495d00001c805a678bf0005a0839feb00007c80045b974c00200cbd7c00e80806f4d000ccc805a0831589000090802608113c021408047e100095483fe08000bf01774080ba080a4e1003aac801c043c8c002408000f1017664802611f780001c076098001406cb600016080067f00fb1c8066022158000e080259d00c6bc800c08002a501dccc80220c507000260800a49006adc801c16b4bc000e866e30004c30202800960800a81683b5c807a080033500740880a2081902100054482a6215648002808042e301789881b8080127d096e48827401cb600062171d8400281efbac002c0dfc9c002e08a768001e419fdc00060803e77002c70806008045ef007ad08048765e40003e05eb7400c408003b300a014801e08000e501428080681a6a10004608227a70004a4803208acf1300004080dc2b5ee8006e,
  0x12aa70001e119c34005a0807e790001e08048080009702055080622cdd3c015608003732361e08010080012500d38080a2918f84001e080016f022b00804408028db070498809a080155f026b2c801408005772e9a2c80280801d71002d0c80960808939001260807a093c6400241845ac002a0801cc900b23080700800c5b41ac90801408002419d7488800a0801a3501b48c82660800427012418800a0c987c000e080191b0633e880ee0800df3001be4812c359ae404c808075d90003cc8038080232f00431c801e0800d0100b8d880180886e2d0000e8803a2ad0a400020800a210565a0801201e704004601cd100014099c38003045549800a80417e8006008007b5033c68803627f364002208005654fba3880561679440028080258100cf3c800c08039a1004e84802a046f80002008012290083c0802e080121d106a9481d608003710800419004cb90016080fe05000234801e08002b3006a508042,
  0xab6780038121d48000a08008ad05f0f48026080043f0035f880842c738000a80800b573208f080fc0801543001828804e080c28f008224801208001bba97ab8802208007db91cd94801e0803e0f010cc8804e080098900ea3c83e68950d0042c5ced180022560fc400120808233003930802a0600b400120800329027ee8800c84f24000789bfb50001e8c9a54003c1f38b4000276c358005408ff60d000010802e081e8170006b4801e01e2e8004e08062510005f4801208002b305fa7880082e4608002808000df04402880420815b0b001c2c80380805c7d0023b4802808016c3000bf4804a0802ae30a4720804c08025cf000ac88068d4b2b8001e1263640018080c1c300073c809a0800dd306c8e881aa080d4dd00068480d41129ac0346083590f000330819a0800f471b4dfc803608003df0f76d0801c0800b2d002b98801406c430003008312dd0000d0806a04485c0006,
  0x16585c00ac1cd244006834788400d61b861000200800dcd001eb0801c02650800145c7e30003c8393f800300800869200eb88468080e8750019a883d8080f821000908801607afac0030080058102f8a48026080155f003ac0802808541210000f0803005607000060f161400126f40e000063b1e04000e022dd8005808053ef005a78807226cb7400320ff4c00012773894004e9ddf00001808005ab0192b0801c668868001a0831ab90000a48052080002b0800043c1fd4100080807d030120b0801819768000ac08065ff0004c881d0ad03a8016040477802ca0801d690010bc803008062db000864805a08078d9002d6081a608014e7002dd4807c0800455007014800ca226dc004e08000bf047238805a08010871ca5bc800e08288490000f88010532cc8003e0818afd000ba480400442ec000803ad84003008075fb00544c803a,
  0x236490000e10c244001208081050043d0803c0f01b8007c080c85700060081160303dc000620d448005209cb94002c4023ac004008850c000208b2685000028801c0800c73016590800e0805449002b64805808005e7058fd4804e08001b1156078802a082329f000b7c81b0b1621c002a080074f04d6a080440806caf00056880d8086c805000068800a5630ac000609fc78004208035ef00120c802a067ef000441a6eb8003a08009ad014c64802008004639d30dc8052ba3630013e01cb9c001e080469d04657880e024d8b802ec05574005100800e3b0229e0804866ae9000083e9c80002a080d9730020e48046da84a0000808063d901c3d0801e080245f0141d4800c0800c830c9964801c0801e3d0198e48014a6729c00820802ba500f4c8802c036b80000c080222b000ab8800a15a6ec0030080261501ea5c804208093ef0023108086,
  0x802c5703e5e0801a03cbbc000c8497fc000a08003550250808020080146b002140801e1200c4001008017bf0148ec80060a72c8004e08004ff00615c802401d964001a08018ad028340800405434800ba2b1cdc00500800607823b94808208026c301a76080180804483008f108038080149f04b400823a0802e5709c75483ba08000b30de0e883c00ccfc800700800eb10266888020086bd8001e084f47d000374803a080020b057918801206e094000c0800fd90837fc80022b1d380016080044903c18c80120a7598002408000ad0219f08024c5fb08006e0800e2100c53c8004314f7c00680803cf1024ca48064b445cc008c080010d080058f01cf6d00dc35c8a40006080a65d0002108078080086929a06080ea09c6cc00d802e6d4006818db4c006058eba4001819ce14010c0507e40062343f400124080503f00052884a00444980004,
  0x80139d002ca880ac08000b30220b0800c2fe878001e0800049080045d0783cd00140800ffd0016b4802a08001c16cc8008054080015b0225c88022080276d03e0dc804e193818008a99615c03cc0240cc028e100001dbcc2b0803808047e10224c0803407a928000c3f5940003cc1aa7800260ffc7c00281c06a4003248dbc8000608000a32d7384805a0800af1001648813208113cf000ea481f20814dcb002fc080ee0313bc000808668a100002c804008219e3000d44800c080358d018684801e080ce15006480800636e1240008080e58500020c804c3e2f1400620800aab7de77880240800b93003f40806a05daa400860800d5500e0e08570081270d000a00801c0804603006438802408005950130808056080010101fa2c80821cc230003c08012fd00a938804e0805c47004e5480362196f0002608232c9000e7480ae4ca73802e01b5e6800200826a01000c9880523617340012,
  0x13434c00ba0825c2d0003c08156729e4c0276080377f001b7881860801b7f000bac8002daf2a800360ccdd2500000481d80817cad00030c81740800565045b4c801208004bd00b6d0806c01d688003808006fd08e808802801f878000e08003f500be2480060cdf30003008e6d000240cf98800063cddd400e2082e75d000168804e05d14400180810d93000ffc801a080b9d1002098805a32f284001808196b100009480128156f0004e08002bd03105480ba080045520cae080f6513164014a301a6006a81fda50005808029a7009720800612984c00603054b40006080051707e5b8801e0a259400020c0e98000c08020290008b0808a0806df7007cf4805208014210712988072c6831c000c124f440062223a78001806f398001c2c74500008080013d016d8080a0080e29d000240803c0800071199c98803c0806ebf0002708014,
  0x2480e800665475cc00260b5870001808016bd000da0802408026350023a8800a0fc2ac0072080003b08000fb0bc761005a17874c002608005ab467620801208001fd03a1b480520801d710025f8806638316c003c08001df008f0480e601f25800a808007090025a88028081b5c3000348808c06dc9001420800727022644825a02d448025213628c0040035574003c02091c00423a318800420801229002b8c8018081ae27000f9c8098080f21d00026c800a0800043080014b2ffd01001208fbc7b00002480720827bdb000198807e080079f010c448020a24b940066080353b00bf30800a080016f08005170270fd004803252c00720800cb529adf880a45a7e20013e0800655080071f002abd00e4d222b400c007c024005e0a9f20008a08008efcce1cc80201092f400183c6bb4000a083534d0002e8802c086048100011080fa0b17bc0042021648001403b710002e,
  0x78299000222ca03c0024080144d001b6c802a019cb0001208005090322bc80fc0800dab003b1c8024081e8bd0003e48096046560001808021f5002130810a01a254003c080164f007a8c800a0805c8900d8f0800c080002910c728815e080039716fabc803007aeb4006a0459a800aa080c41f000194803c02801c002408013ff0bf5f48046071d18002a0419ac002605d45800720867d9300002c81d2aff140044c08002bd02c3f8800408018fd1921e080380800b6f0e35d08012b08d14000c08000bf0c236c810608008270031f880b408009c7027c00805008000ad080013d0153a1003c37db180010529938003c0803983001e90802a080b2010021fc803c080032b0d89b480440815d930001fc802284d7b8005c2570000252080013308001910257fd00460407d000381afda00012085500300016c801008101bd00117c80de08011c501b1208138036d50028a9073dc033a,
  0x8008e90088808372080215b029bbc806e080016f01054080a809ab63f00001080fa08007c3006bc4802a1b622800780800427006b58801408a8215000050805a0803059031d6c802808002650104dc80024d4d28000c08004a901e0d08012023abc0046132e40000208004eb080077900486500a6131af0001401a1580078180000d91e5d8800c08203650014c0809408006ad0189488026080064d0538dc803608134ef00116080840b2647f00000881c008044bf0003a8824c989040004804e0f000020ab0ac004c080023b047d9c800c04f11c001e08003fd1571408014080ab190052d880068ae05c001e08000b37b8b708028080125f00978080fe01d50c02620318c00014087ec8010208002830159dc801219f790000c080136d065a6880f40705f00044084c43f0000988010081584100109880660e6154005063c19403a60800b576d0230811620ee4c007e08041ab007348800c,
  0x80eeab001ba8801808009254144c8804a080aced001cf4802409f7840004080001f085a4c801a0800af31d8100803c9560080042bb612400b208196d5000420800e08cae7300004c806692aa78007c08000d35ddbc0802c040148001220a47c005a09e39000b80801a93001aa0805608000a708000d30a65a5001e080010f080020909c6f900160800427003a74813e496bf001ca2f9944017808001b708007cd00b575026001c56403000801fe1005b7c8028080002f613884c0022b926800100d6d28000e06f95c0042028e680004487710001401c748001e140f0c001c01dd6c002a025140006002a180006094fbc00014021028001c080079d0151e0802a3f7404008608002a1009e00802a39b624001699828000505af4a0004c081497b002118805a080172702d8648092080e9150053b082800801bd702fd3080c601e63c0132,
  0x80024b4e1f08802437869000480801f750030c0803e1f55b4003a080006b226d70813e02c69402460800751004998801408003df18b960805808026150225f0802c0809eb3000b38802408000b508c95080240801e13002d888148080011b04fd288012044994003008004ff014d5480500493ac000408581c50002c4809208020ff0014688070080116906d2188048080296f022008832c0ccb200004124cc8007a1e5a8c000c04489400280800359080b14803203c27803540334700196080040910442480321180a00048080175d01ff108046d94c940008080927d00689c800a3b9160000cb04318002607df8c004809028a700005c804c082728d0001d480140436b4005a08054d10011d8807c080007f080008b0f324100380bfed00070080e0b7000690806629c6ac00141483fc00b2080043f0236b883540250b00084080410b01d2f88030080556701090884e0,
  0x8032cb02fa40806a036b64003e061cd0000c08017f30045c880461fbffc0030080b13100a98c80080806cfd01769c80b4098ca6f000014802a080012508003f50264a10030240a40001e11b6c4048a08008bf01a250818c0822ad70001c8800e73438c007608000f10b793080620b8d8bf00000480040808a41000324800c02e65c00180cf30c007a08000bf08003fb05ac5901d808080950004f88084080069d22c4d081586a5ce0003402dd98000808033790067d88006061354001c0406ec006c0800a1f1fa7848002080215f03e548801c218130000e080909d0074ec801808013d50014a4800a080e7cd002bb0803e62233400840811d830000ec80a20800107207a48817827c9780068083f46f0000b8806010ec58007c39813001d0992e70011e37299c0384084ad910001bc803810043c003c08003f5073b2c800c08009c7002bf4806608664b1000040803c0800e6b001b288058,
  0x8041bf000834802c048a7c00e4080352d000d6480120643c001680f43d0002202abf4000e080101f06be708268080063d04194082900800bdd0017208004a90728007e08000ad0a17fc80123a93680312080009709aaac8050080013d3d6acc8010217794004e038f28003e8a064c00543b065c002264d190000e17fa8c001c080058fbed64c801408002e704d60c80160806a3d00f588804e08003cb0052bc8068022b94001e0800977003dc0801e04dd74005a0baaf00180080ac6100191081ce07513400360a0aa6100000882bc037a1000420802af10028148066080010108001a3010f810008db6d70000c08c5b800780806f8f0006e8804e08012b30143fc801c06cc9c002c08084f1010ed4800a080f60b000a988140080003b08001d31b4aa901d208000b5162594813237d7600086173c3c00e8080157f000ce4801e08002a5012318809604d88c000e,
  0x389f400724b9fc001ce08e23cf00003c81ee3e2f48000442594000320802afb0238c48064082775b000b94804a1e5600005a0803b5300c0a480480a628c015a43bd68008001bf88001e044eac0022080064d002fb880c60801d3900855c805c0800943019ebc81c8080004f075064813208004090086f0802e1aca8400480800151012c9c807801f86c0024081216d0018e4828208009ef00511880e607e02c002a0750e80048082277b00087880d60802f81000714816e08112910041d080180800d010564c0800e08075a70063dc80060816a95000238802ea3c614000608059b30011d08050d7af50006401c188004a3a56f40274620bd401be080002f189b908006394bdc00780800c730ae4f4802e08051e3001c98800c08061550055e0808047702000ea08000c701ae9c800a08014e30ef9b8805a02151c00420800b8d110940800208000fb1d4adc801c,
  0x80114521561c801208000e50800617023fb9014c08005170031a0815a2f342400c029283c01101e7c94019805886400d008005033eecd48014083501d00017c8004183a8c0054080071361581c8002045ce000d0080cd81000a808092081e5b10003ec80302ccb5401aa9ab81802f21800013080004911883d004408a39f100008c806c08003ad008204800408006b900377480060800ab5004e30801a04a6cc006a080076198e7e880aa1a0e3c003a0802f0b008b80802407864800740800511017ed0829e080398b004bb4802a45c240004816809000540899ec30000a880d40de3a00064080059365b1e8800e080029500ecfc804c080f463004434807a0843b0b0001308034d5f8e800083fe5b8011a4375840036093a180078570578005e05c6dc02942b15d4001e081d63f0000d880b626de5c00540800dd315abec80280fe58c001a3573b00046,
  0x2487e4006e08003290090b880b808000c708001a3015499003c08000591bd4d0c014083357b0003c8800a0800c31001ecc802008006f7009fd4801817300c002808000a701eabc8032b955700028080245f007a40809cbb102801d609dff400240800581a815c4805846fe3c00aa357df0000a0649bc02dc080051508005db0052bd0188b62da40052036870001862f0a000560ade7c001c034f74001a0806d9900fae88036084afcb00014c810285aae800b411e810000c0811041000ab8802a08023bf003d9480120879e7900002080c00319a0004c081c2010018d880180811519002b6880361af424001801dff4001e0800eef4cb240802a83493c005a0808e750035b880140198d0016208004810052cc8144080194900cf7482f408025130a9594801e081f5230001a0800c09800370000288028080553d002aa880121aea1c001e049d88000c52a1c00072,
  0x21e5e400962eb580005218bb5c000209fd5630000088028751668008c080524b007b50804608105f500057c807e01b828028431b0e00024080afa300020880640982b0008008192830003d080728e5944024008a68c031c08057c500110480600479dc006c071f4c00021adc68006c0800d1f0b2f40802a0813649000c4480a008424c100012c800845ed44002a109618003a0c8d9c0002080001708005ad201a71001c0818efb0000a88002080035f006af480b40804fff002a1c80340803a8700176480d208003290721e081380fc930001a0811a9500017c80160606f0001208016cf0142bc80689046cc00e20878c8b000078809815783800b4080092b129b80803a019e2403ec0801849034ccc80fa0806809000e4080e608007c921c86c809c081eb2f0007e4808a0805fbd002cc88004080051b05a360805a0455f4002a0bdbe8000863edc8006a,
  0x813711000144807e01d3b8000c080017b014dc080540800509005508801a0e6ce400ea0d6c7000fa0812f9b001e5482760800449004b90805608f5ac04e40800fd9022c748056024550001608000592a29ac803007caf4006e08000f10e12d8804203f16c0004080007f08001df10a0350054066204007eac89a8001808536c50000a8803007e018003653ace40014b5a08c006c08002ef513ee48078d3b7cc0030a0731400de080f06b001c3080340800ddb05488880260a8d34004e080311900f320800a08055e702a24c81080ee17c011c0a069c01ea0ec970002a475be4000203c728002408087c500095080041abd88006c08001d316323080488593e0007a080f4bd00052c80300801cf900976c828208003f508004450064d90196bc343c0102080073704f9f881ce0812e3900254480840804dc902334c8002481b70003a080085d02fdcc8008,
  0x6b6580068080283d002a68808e086e26f00003c80481b5dfc01dc0305bc01260821029000128809647cf14038a645cc802983b1b580006254c4c003e080637d000be0807208102ad0055cc80640800df374630480540332940020082457500067c8022022b18004e080043f0051fc80080800c730018c4802847d984002a214098001a096ad1700001c800404200c00c00880e6d00005480a42c4644008e3a90f8009e49928c000c0800e2700580c80703aef8400200ef17c006c024c1c025e08dde6d000010823a08000ad0171948034080532300038480d477920c02fa0286880028080023900be98810401970000040809e530005e880200800a97052238801e08009e3017944802a0802501002068801c108150006c08002091eff48801e080006708003470c50ad00a40801a050239bc800a08023bf001980801e08071510054b4803c082830d0000e4803c,
  0x81b88001a0802e3907cdbc80180af2a4005a08012cd217de080fa08004c1991cd48018080014b5d189c8020080079d49a69c80900804a030048a480461d3f70017608009fd05f68c8006085ba9300006880060251d400580801e01001f74809808006bb3e6e6c801808051470016848042191a68005801a3b8006608011390b8ac480300685a4002a0800449095bc8815808049e5009338801c08019150532e082d8080006b08000b305717101f80800cb5001c0081860806fe9000b3c800695cd88001c0801e49003e70802a08004c7007a1c801e027ba00012085a18500018c80ea7f8c4800266d728400d008005ad2b79ac814040914401560800b9b663cd0805e5bd91c001208267bb000210808c080070902b20880100cf228000621eab401700340f4001c08013f32925fc80267c42b8004808021490007a880760803d03010ee480780c0ffc000c32beb4002008040b100677c8016,
  0x80083f0134d0810a08007370067fc8096547c700046080c43300459c80260805aa1004658802a0800cc700240480363aade8003c1028200022080074fa8216c8024100000d0800053264ead001eaf31280032034b1c001c08009550022d480e4080006b080022d0c73bd00120800139080025f09b0d1001a04d80c02da080ce5100709881dc08008231c4b70800c9abbc80048080051500ee5880281c7aa800420f3444004e080aa81000198800cdb5880005a63603c00f08aeea4034a08c484f000038800c08fd1690000408028019dd00014080045d12a5b8801e0807e73006cec801e080094f08e390806a080007fda87ac80440853cb30003448006c7f6b8006408030df0037e08006080a85500cabc8032080020b02503080709d2f300020745e70006a080c51d005c94801808d7bc000e088b1000b4077548005ad7e564014a200000d3722c0820e0805d31004aac806807480c002e,
  0x29ec8003e186b5c00be0ca920005c08146c50027288148098222b00001880660995c4011c32e274002208003591ff2f0803008225070000f0800e100010f0393048030101eb400940801387018a7480200865cfb0000ec805208010b10207188038080f6df00129880460a878c00c60801feb0011a0802c0801583008498802808188802120800527140b1c801c7ed59c00960800dc90a2b70830608f55b1000054801e01fa88002c0800b11003370801e0800821009bec80b4086dacb00002c8006080150500d3a0806a0801f0102db7c805408001fd009774808a08000c506ca50802608ba16300006480d208001616797608340080577d0059a0801e4656b4000608039790004f8801a07505c001002e02c002c0800b99002194801e498dd0003c0f0bd8004c080df73007260813a08a95e300004c804c080402102a06c8122bff81002440800c110dc488800c16a31000b6056264000a,
  0x8001cd0138d0801e08002a502e4b480d008002510a362c821878b4ec044a048910002e0800d3d001404800208001af0291d0803adbc174001e08016ed146b20800e08018b9184964800a080055d049ef0800c100638005a08043eb0076148108031464001408003d700acdc804c01e24c001208683f5000030800604a2bc0020040e5c001c082fbfd00062480360800685080a008012034b84000c20abf400120822cd30010e08014292fe8018077b4180204085cf9300005080520800655c4509c80120800277008958805c080808f00ec5080100801ba70009308042080091d0154a4801e0840cf300009080060812faf0006cc800c080244300dca480660800b47001da081620ff444003e08984110000a080460800b5105823c81a60800377018f98804e0d4e54007208136250003b8800408009251e1380805408005cf0286388056083808f0003bc83ea51e8480058088c7c5000048803608b43490000248012,
  0x2a7eac001637ab20002024b42000881a60d0000c08007d3309c188030aee68800140570d0002a61b7e400340801a51007b24804e08000a708c268807e019c74002023aab400ca0800ec3040488802a01ed14004208006ad0c5c108018083aadd00018080125c55b4003802398c0036819580001615ab24008a08030e5024840803c080392f0033d8806c08003a11e7e90819e3005c40266081c279000638801e04186c0016080038f115f808002080116f00a694802a12c8c800100815aed000ca8806c0800b150a46d08384080a60d0030a881da08003b9469eb4815e081dd050017d88030080e02d0003e8800a05be3c006c100016f00b85c80322f7068000608368290000a48006080044900e4708030094870001008004ff0b8890808a080f3670005f480120811ed9001068814403e5b0009e3dff9c019208013af05545080100802c350156308050,
  0x9c3ee8008c168e600004080068302ed288054080016f29b1d08038080074f0022008004080260f00faf880ae0afeb4000c0800115116c34802c533b4c001008057e500d61480560762a0005e080e7df0008f4805008de7ff000044801e0819edf0001888060086f4fd0000c8808a21628c007005634c005c0800119014f8482080800c9d004ecc801274a798014c252df003b2080018d2d7adc816e11bad000a808001f701080080320c12dd100000480640801da500087c8024252d8c000e0557500006081c41d0018dc801608000d301aa1880120803b8905334c80c008031b106336c802601e968000c08000e5015770803c073b68004e08109750007ac8004093dd4000208011a737cd3080060823269000974809a0801f0f003bd081586eeee002860801aad02273481942f2f8400a208018370011a88016080ea4d00528c807802895c00146f7f3c022808061910004f48024,
  0x8486d7000054805a0802e7f05ec08801408f0f2f0000108012025d74003a080240b064ed8802a0367bc006c1cef6c005a0801a231b86b8800c0804729001da082300800d8500568083d60802e3f02535c804a080074b07f3c080222c5aac00380fffbc006004c564003c9b377c002408060f500044c803c116b9c005e0800283017a7880301ce6a800780709f80044080021d009b00817408002ab2ad9288114080077300d9708028180000b31d460c03208002650e23348016080013908006b90127510018085b89b00006080501a9bc000282a94b0001808005119156c080486a3290003208007cf08701480ac0cd77c002613e8180016080340103b124802608003b90050f0809a42c84c005a18c49800860801a69029254800c0801885014ec48016108918006c03c1e0004849401001ca0802f29000fdc82563e7210007e08302890000e481e60bae280168,
  0x803f41005dc0804a02ab8c013070406401da08000c50800223031d8902226b7bf40050080317300af1c800a080028300d6e080ce08022db006c148006080024100840880780801183000f28800a08000ad102cb480788cd96c00a40802fdb03a4d4800a0800029080069d079279002402a4e0000899cb500052043bfc00cc081d8a900009c80620610f00006465f5c000c080015d09f4fc8072038ee800a80804087018ab8809c080b1f1000ac0801643748400a2081254b00033081100813b2b000110844808000d302c2e0827808004d5110a70800c080031300e638800a0800c910f5bbc803208041bd02b820800603c5b4002a08004cf4ca240801208005ab18437c803c0802e7908ef6c80040803c850053f4802c25f5c400400bd57c000c0808963000d44801a7c8508007c305b80006810ab90000c080143b1ba828800c0800a1f1a0a80806a08018710340ec803c0804e79004f14818c17067c0168,
  0x8000891b8654800c08039cd00254c800a5f8e78000808019b5001bf8800c0822433000ce080163000cc002408092870007bc8078177d5c01c40820ab500070c826a08029ab020da081240800185086b688066081f5110004a480060304800030080014b019f208014080118100143880ea24afc400a2054460002e656ea4001408047c3013cf480160800dc705781080260debfc001e06f478008a1d3dbc001088161c00a8086149b000234812e0800c7356d77881aa0800125032b5481062ffec8001e5d8454007a080064d0052d8805a0b4c64002808a425d0000548068029b7c006a080ba0d000bd080740d3978012008002a10961d8804608a33c100008480141609fc00480ca4a400d0083149900069c80e608004c15c504880660800e176fb7ec8058081264900048c80ea02bd8800d40801c730178c08012a6f6dc000c0a73cc006a08002e757bd908078,
  0xaa49140258029ce4004e0826849000bc8801008001cf0cb418802403cc90003608004cf11facc80062e5678007208172750000cc800607ff38001a1ba4cc000a080009708001990221a1002608017d51016cc80421307f0002208003ad00999c80d8080b989002484800608000530b5ef0808a02fa3c0072c636d8018602076c01d408005a708006fd003ad501d618738800d660c63c0164062c1400cc0823dfd0000f4800a08002e70276a880ba080006105402480022f8d6000d2085e52300002c801c0839dfd0000b4800808043390091cc800a3e586000500803df30208c0801608005cb0eaeac80660814c2d00013880080d79d800cc0800c614e7a2080360805f0900146c80240865e5b0000ac800408030010160ec818c0800a93003b1c8086215a40003c181288018608277930001c4802853a12c01b2080746b0052e881183c5628004205657400e0081201700038c8030,
  0x2f10f8005e0801d4100d6bc80260237d000700391b0002408619730000a8801814ddf800320f19fc001e0802d71000b088060614c1800ae0835f770002b481fe035e4003c6081a4650007f4802e08015b52cdd9880360800c1101440c806e08005d51b8530809a080157d058fec809c0909a1700002480020b64e0000409620c1000018803c02a7e0000e08000ad08000b575bb7d005408012b31e4b04800c080c1bd000f2c801002259c00141904ec02526a5ed8001c082f3d50004e0800c02b158001e1b3c24005a082eff10002b8804e031f2c000808dbbc50000148012082752f0007e880047ddb40006c1c072805f008005092d0d4880280801b2f0f9c1880800a94671000008801e080071f9a2e74804208000ef2da288800a080103d0fe004802c6168bc00960800599443ce0800ad30764004a08003d700db08808405ec30003c028f88001203868c0048,
  0x9a7f0003a080a3550032c480080278bc00360208600060d9936000187c2cb000126b4e44005a17a488001e3033a402a05e9dd4035851606c004408031a9000764802804da54003608002c52bc18880120800151134c648014278fbc00340ab0e6500000c81ca0802f4503caa0823204dba400260800c110f0370811808002bd013b00800e1344ec00040811e57001104800252cfd80046080082100ee5c804408053e9002e1c806a3359d0002c08003df03b9f880360800c7389fd74809c8fc3ec0022061bf0003c0800151658068805c080003d1c7680800a080194507385483e461edec006208f263300002080600800527456520803c4e6668004e0800db70019f48160095904019a0801a930015e8824a080201b000b04801201f620001a085dbef0000348060092a913000014803a080035508005a7004369000c080195b0010e0802ca379f80018,
  0x82f3e90000cc80240af20c0024082723500063c806825a35c0132022f28051008214a90001b880120914d490000348040107e8c00060800c25029b38803c65ded00018c184800042080c0bb0005f4801e0b6c40002a080187f02d03c801e08000c508000e920a0310036080257307c41c801214efe0005c085eb8002e0199ec00125703d80020080391d02f8788022081ba3d000204800821e824001008017ff00f24c802c081424b0035b4800a08006d90070c88012734c7c0002080bdbb001820800c0804c0f0018b880540802969040ea0807c0827905000d088030080007f080023b0e62f902e208000e908002f503c3b501440809df1008f9480e4080187d00201c80120824a2d0008d081aa0949f7700000c809cceb5e4007a0801f5101de3080460802ce105d20482e2388b00001803891000680800481003e00801e07660c000c9797440036080bb910012408040080529d000e40801a080ada50036bc801e,
  0x80e61b000b60803a0800301080030500df8d009c42cd14002a120de0000e0803457008bdc801848dc7c0004080207700e514802408aaec005a9f20d0008c08076f10125a8801808021c70016888076080013908002c500b5a50096080002508003770b7b11014a0808ddf0002948120080b141006b64803e08012731a2ca0805e204e4c0032081c055000c4080580800593042930800c082dafd000108801e08c8fc900006c800808466e1000094801e0e0bd0001e0480f4002401e28400060de82000b808032e905e05080140800abd00162881920804297002c9c80120801051005380801608000590e8f4480b4026b74030016299c009810000470e4944804e03bd20002e9c90840042080169707d64080964d8cbc000208019a300da3080a201c18c02e808000672062f48022080c173001188803008022b7000ca880de03b1840020080508300326c8030042e54005899a32c002008023d50062548028,
  0x8023c908eeb8808208000c1080017b3398ad00440bca2c000c080202d0620d4800a081a73b001e00805407666800080b96780028080043f1fc218803208070c7000574801c2576dc00660350d0007e0801f51017244801e0800c41013ed88048080002f0c16388026550bac0016080040904d2b080621fc8dc001e05b9d0000c2df2a803881388580036079fbc000ed4b360002e080847701230c80ea0804e9500033082ee0803f0d00122481a608001c1171148800408003d7bb7340800608007550ef55c8026080187d001f8880a80801433192e18812a093c0c00321bec60004c0801cf900aab8802c082db0000c2bc028000408004cd005130803008000bf019e90801a080169f0043c48042082f48f000878803002211800100805435002e988092037f0c06d0080064d0068ac802a08032ed04c4a0804401f8f8006a0e6f1c0006080036d06745880140313300018,
  0x3772dc001e01df50002416a82800840f0e0000b20800f07001824806c083f8870000cc80320808a770004a0805e0a803c00c008168d90012248086aa5b5800340803209011850800c0802a4f0050b8806670e1d40018080098f07b1bc802c02f36c003c95965400760800727063f6080a2080e3390062f48182080cd93002b8884480953b80056088d899000064804601b0300050085731300019080960611840288227074004009c2df100000c80262c9b8800400805e490059e8805a08005fb00711c8062080471700fad0802808024c50550208002218c440004020c7c00486258540008080103d00ad6c80241f89bc00060802c870158608028080048b986d9080480801d3904c5008012080023b01d5ec80660802c770072308006703f5c002a8aa110004e08077c50002f48090325d7c0044080032b03e6fc850808021b30026dc81dc080074519df8c80f6,
  0x8d12c4003608006df01da40813048696002520800a390063e4800c087d2c004a08001af018230800a080022340188c8014082116d000b3c8028086e9590000848056080049d0800623005999005e4582a4002002222c00040800f250c34a48012080b3770074d0806e0e1614001e0800089174d18807e021ae4002e05a0c000d2240e1c00261169b0001e770774001e5200b80024081b3310000d080845834c8005e14e6bc008c080125f07a18c803010dc3c006a080002508000290a2181001a02c6bc003c023d8c0024080011b034b5c8004080179f00b6c482a2053a4001cc07bd38024e08008db003374805208023bf02bae880c68b605c0002275d08001808033eb0032f880301dd568001204fb64003a0a88d0001e08001d30acb24801404c10c000a084629b0001388020080289f033ce88018086afd9000058801c8936100002,
  0x800d3f1420d4801a080055702d020826416f5f8003003c0b80034569cd0001e0921e4000e3d7288001c02eec0003c15a99800300632b8001208006b901862480420411c000623f5824011a7446580268080009d080031d08329900b60bfa7402f4086b96500004480160803325061c38800c01d1600042245d3c003c047c94001e564be800ba0812efb0003e480d20818199001a7080e009ec893000010801608001df045f2480e00c5af400600800301553e1c801208005cb5fe90080fa08016f70956048072498c18002408002391879e0800276703c00460fd8900098081594d0000e0802808000c5080062f017131003201bd94002403545c00280803fd3001b84802c080738d00b3b4802eb0fbe0000e06b48c00960801a7d025d4882f408004ff0049f082800edb10016e0800a1301599c802412519c00182b4d240038,
  0x34ce0c0020030db4005802a51c002a0800125023da8800c0428d00024058278001408000bf02c240801e1e010400341aa60c002608002331342f080041a7a680062080004303b46480820802add00138084440564d800240800eb10077108002080036d1e737c812408031d5004ddc801e080032b06b958804a08005e72b1594801008011c3001ac480509aed4c001804541c009c1fd924001e08008e1002d70800431c008001a080a8d70001e4803008049e5005d04815604bf5800100b182800fe083b84b00023c8040080007108000830d932d000608003df00b34080ea0aeb1c0002080046900c2d8800c08016a9005ed080420809043002da480be0801e3d03a5f0835c60d3480052080015100d7dc806c08129430002ac820008086cf002b34812652e1700028844f800014080680301c6e88010083b3f90001688020082e0a3000128805a23770c00fa081daeb0018f0801e,
  0x165428003402b3e00068355cd001c20802d07001b5c80420800e09001b588004082af010000c0803008021130ad3a08030080092f01c20080020804e7900059c801c25e48c013e0824b87000f18800ca2ea90000e080f30b00022c803008064db00091c80480b6c8c019e0224d80052094aac000c042e7c008c080059939cd0c8228080359901b11c82e2080166d03d700801e07bfbc000a08097b7000c90800605e884005417b644003c0a830c00060887fd90000d88054819150000c080018d0971b8807e08110f500012c804808004c100917480067a5860001e567a8c0084084af4100003c801e0802c81000d208050262f00008e080017b00ae0c801e0c847801c4180520007c082946b000198802008016f70213688030813e38002a072b1400048bdb7400b4081c9330005948014080010d08001b1015015014808121c0230040b1c00d0,
  0x602048000408149a50008408050136ae0000a1a7954001854efc4007e0801ce100342080140811a3b0000f880400a492800b028b9680306019f0c031808004270a3804812008baee900002c800a08007db005718801e08003b900f1ec800c08003f11a3cf4802607a948002408028d50705a080760803ea100170480d4bc86b400460800a6100c2408060080009503c000806e098eb5d00001480ae0801391002f988028080022383a858800608022bd00a974803c0808609000ce4800e08bb380046057d44002461f0bc004e06dc38003c080adf90003308018080026b129b40802408c20cf0000488006080011917f5bc804e537090000c0803d1b006438801e0800d13007f8c801a36f8f80064080adc300438080448ee4d80034050cd0001827c1e00090080009708000c70771c100fc080022d19084880f802b888021c080429d001ca0816c08011fb10e318800c0804e1902e0b08194,
  0x665a000208e9160008808000e901d970802c0636f80010183828000809cfd4700000880340800c9501392080140801e4f001658804001fcc80006080bf6b003ad4802c814c0c005a49816000042abf280066080375d06606c800e080a8c7001f108010c49d70005c19d1e8001c0818f6d001c20808c080fc29000a78802aa5d13c00e8080094d024f0c83480925de900000c8254c8a08c01f20869dfd0000688034080000d399ae080080800679023ab08024d6d6f8004008004ff003168803c0dfad00018220fe00006080020901035c80060597a8009047653800360806e3300fc3c80c608041b7026f70802067b9d0002a0688cc005a080c0110044388040131268006e07ec2c000a02cf2800380804b250042f88010080266f00e268800e08030df0121f4803a0800c9d0062b8801a080007113558c807008000670328d480f2468d60006c,
  0x80277f08e62080180928d53000030806c68ce380024084ae13000390802019f550004e080911300325480dea35548001c8c59800036080a493002d9c8012026610003209d97c0054080d8f500023c85fe03fc18002a0801d71095d6c804a11b40000460d6104003c0800eb100786c8006080004708002d710aa91001408009a9085778804001dd78003c402990008c08013ed033b98812a080069d015834803c2bdcdc000802416c001e080003d080015b0404210048080df99002650801008f01000020f83a400120801fe7003128803408001fd01cf2080260802ddf025fb4801e0a2bd8001e080c56f007e44804c6f341400360800043080006b2634d90002297584001e05b888009a0800cfb01c524802c08008f54a1e6c814408008ef084afc87ae0577f80014080037702714080040800e7d1bb538800611061c00323e3eb800220803d0d000d44809e080232f03dce88034,
  0x8005fb0047e080160317ac002a1b34e000240800dd5044fe880e408009f701ebd08048080004708000a3205f81002c781ad800580806a8700c528803e1f7e4c001006eba400087aaa24007803fe54014e08008e900fe40843ed01904019a90a3f000ac0800af10dd478809802a9e8002403dac0000a0801c8100aa348054201954003c0233dc000808041bd004c048064093f8f500003c8138035e740060c2267400020800dbd016a8080120b6aa400100801e17006f0c805608030850979f080220802d4300e0dc802608018d907790080100800c3102cee080565d57ac0006080026b005e8880e441a160000c080093501aba8802a3b186c002e0803e09015228812e01f5a4025c06dfbc01522a4c600060080022301cd208214c617b8008012d538001608038dd01d844800208006f1750cf880484bc3080006083281f0002e48046,
  0x8057610007f080340801499018b8880f0080263b01a9e880a82536c8001a0bc14bd00000480840fc2ec023e0a1d00038a08001f3022c2c81d4082341900006c8042056dc0000e08011c302eb7c80240800c6101baac8012080016101080880fc0802b6f0016c080460806bbf00024c8012d2c2d000440801db7017bd8803c804c1000220a077c0030080089f005a6c8032081328f0006988010080092f003bb8801e0801c8b005214802012316c00b4080110b005a1480a81039e400dc08009770040a480020802ec301655881420809b9f00036c8074080b0fb0013e480661ccb400016c0b09400d201b450015e335f4401de0805b19007f08832c198560006008067310039208010080236b0ee1408030080bd67007320801a1c913c001008098a7000dec80440801e9501adac802e2667480066a1deac00500cc04c001c081bbd70008dc803825f92400b22de8500008,
  0x8008bf0fc87080980800c2f00938080528433cc07fe083ba9d0000608048c9e37000440800df315b1f8800a04c74c00141d0294000c0812ccb00067c81262f64980058080018d00d06880302b19e8001ea90ac4000240f4f8002e08001c116aa5480180850c470001bc8098046c24004608036610339908074035db8000c4737d00048392e00004e5998ac002a08053ab001b10802408001eb015338803c0800e170027108004076fc8002c078c10019e081209b00037c8184025224042201e2c8002a080146f0090ec805a02ada000286d76d000620294a40016032fa0005a080010d1ed76480540800061031884802c0f2fa40070081d0f9000a14808c08003290580ac807813de7c000408099e500033c801e1af34000061b69e40014c05cec00186867dc000a08015c10022988072435474004a,
  0x801633039fd8816e080e7f100042c801a0803e81000d4880360c05b400960801b370022008006080013d08001b10320b5001e08019b1009038800a0411cc00300801999123c248054080092f01218c80442b186c00842781f4001c09249af00003c805064975400180800b8901c1b48058081fddb0001bc80081c078c00700800e21129d5c80d40c0fac001008fc6400140800949010964801208007d323cef0800a08032ed074544802008540e500008c80180d592c007208046cf001a48816e08004070039a480640802285004584845cca7934001205aeb8005002d6c800e219aa0c011408032e90042cc81760807907001010804e087161d0000c4800c08006553eab2c80280810399000a448018044b2c000e019ee0006a0802ac50006e480140800377010ffc801806820c00480800f530015d480242800005a83194c01c0805cbf003474800c08025cf02c8bc80080804a3900e26480400800425020c948006,
  0x87fc30001e0b3d6c002c080eef1000df480a0080826f0002dc804a08001fd019c788678080035f7603a8801808002e7018d28800a08017e100fc9c803208024c50192708042085786300005c80880802bfd03ed3c8012080036d02b968803c0801f4b0009008018080012500e0d080980dd6e0001c1f5948005a0aafda900000c8008080156520a4cc801c248dcc000c01fc5c0030085017d00015c80420800061080017f02ddb1006e0801ec707c6e480e20926d0003e0800623304d5480340c9174004e0879c91000030804836b340001203decc0002084362b0004a8803008116a1001e98800a01df1c001a06f1f000ca08003d1548a6c803077409c001e0806929000240802a080fd99004524800c065fac006c086bb630000b481020801933080f58802a08096e5000564804e08047b1007c98805c0216b001c60800b1b00dcbc83e603f8d8006a0800a130037ec8006080024b0d56a8807408018d1008a708184,
  0x80e12500385c804c01b294013408020b1010f3484f2daba8000060c7068100000480280a9f2c001e080249b01c788806c0801a3f01fdd0800c080f257000e58804e080c7390007a481ec0804bad0016748062c2d2c000b23bd594000802afc4002208073ab0023888042080489b000534806e5a6c6800041420e0001e095bc3b00002480800802a8b0009748052cd70400074084f9370000588060030538009c087c49f0000a084f80800db75a74b08016080028300bd6c80560801ad503cc58806c3521c00022082f1b5000624801e028bc00002080148d028204803c080ef9f0016cc8040080099b1e615c80180c4dac00300aaf64002004551400065286e8008e0800eb705a3fc80360803b53002160802408008e90048a880660cd8cc0122080dfb70004b882387ef1f800300630180002a821a4004e0804c7f0007488006080023b0789a48004082a4f10000cc802a,
  0x5b0c94000484719400500800e6b07648480060a5fb800c4d2726000ae08838f70000248006608178008a05c34c007e021df800ea0802969008064805601edb8001c0800ce5014970801408000f1096568805208000ad01c194803003534c00f20800511012a6080581b249000260801ab1061c9c800c0820a410008e4803a289128003c080004304092080840800517155c288164086a9330001f082da5d660c027c08bb540008080cd57004a84802a080207d004dc0806a08000a306129c80085dbce4004208041f9000b38801c13b720006634221c010208000d302bf508188080181d0022408060080102520a080804809c9037000010801205cd1400820804d8d002058800c2d2f7000262129240054080022d036994803c0976fe100002c80961b00b8002e0807b010016bc804e0805ebb001560800c080051b00ddb880500805ca7021a4880cc0804d0f000cb08036,
  0x233b74003c05184c003e08057010293f08106080017b01cf14821811141c06e408004ff006184802461fc9c000a41799000080800bf500560080100209a000121d3c64000608008330113108038080442900ae40800a080cc89007a0480bc0806869000c4c802a0815e00018082cee7000070800408037f101f458804e3459cc001206b2f8001e080035f04014c80023beb380078188738001e01cf0c013e080290501ad8080b422b298026408056d5019730800a01fa04006c313a34004a08009e32970b0801c667e480018473688003008001af0af1e8805a0800e5900eb2c809608015cd0277c882f0080146f0261f880040800647042e40801a08867c00100801733003a5c8066b40ba0005608c85400483019fc001c35097c007e0800fbb5eea5080180803c35008580805c08001c9028bb8822e08b814020a080024b157b88819e,
  0x8820fd000020870e08000ad0800223058de5000608001a508004a9014849001e02efcc00280bce44000202b82800160a1ebc700000c800e2af3200084080195b014348804805e4d80088101ce8003808005e7002c18801008016e5000bb880080800ce50014f880400806d990003d88014363f700058080004f0800241073c8100481746f0000ca8f52800a82d0cd8008008062d700d8b8802207dd240006080018d080043f0108d9007808035dd00c46880020820ba50003a480a60800c610068288326080012501cf1c861c1e83ac0002035c5000580804d830051c080386272f00006211d44001608893ab000048800808011a72393a8802808035810022388014115d50008a0622c4007803f77c0016028aa000081c8e900046080081502a81c80560801f85006698805a7776ec004c0804f670255e48014067c3c000a080008b6fcb10802a08484f7000054803c080044907c83c8030,
  0x80ec690015f8822e0806b270003c48208080096b0137948282080011b0736f88024080b0e90005a0803c08006790eeea88014afff0000180800a6700187080a80801aab01c880803485a928001208016bd21decc80ba080065507cf8081820805d130009f4800608015c50bd97080402dc75000060808c2700065480080801a0304cc64801e044ed8002a0219440016b38ba800c008000df02383880242d1770000289916400480801ba7008114800a22d4780074080092b0026c082ee13d9cc014a0808eb100109081ba0804bf700ae3c802a0645d800540a8d20006e55646c007008b7f40044080384b00165480060da51000124c108c0076020580000c0800b9b003b28800618edfc007e0800f5313e4e0804a0800167024e2c809008694a300020c807e04be50001608003fb00533480621a92c0003408009d9019a2881260801357015984805408002950099e48122,
  0x80bc1d0002e884260800949592374839c08080470008dc801a080010109ecf0803a08008c30d191c8020d12b94000c0800c41033a34801c0804e95002cc48018080594d011ebc80320811c170003f88022a6a0dc005a080179f0094e0805c0802353000a2880540800083040580803008018b9016ca080160c9a8c000eb5739800400843871000108805c0803871000ee0803cc02338005495e180009c08005c908006df0050090108644eb8011a0800647006cac82620800fe945024080bc10163802b613ef54000c08054df003a4480567f343800b20543540018d8a56c00126f46e0000205af44001c0800aed0843b48068080187700412480b20815d0015e080027708002cf0208f5001e0800e6b006b788034381e10001a08052c9001004801e080037301216080f4080232f01be28801e0800a61001614801a0356d8001c390b100014060398001805789800de02d64c00d2,
  0x94ebc0000c080c41f002168804c03201000fe04765c059e0804bbb000e88801828c09800140815e9f001a8080180805a5b000cb080224d59440032080085d01859880c032bf2800a80932f8029a0285ac002a335b3000483e62c0002807b450000c08002d71571288018081489900019880240d42e000500803749000f40802e0802fe703b9ac803012699c00200803bcb00152c8018080038b40a2c480d00869a5100009c802a5737e002a84506b002e0228b700030041c10005454d818004e2c5f74000e0800907001a30809027e8300010074f70008c0801115015e48821601a674005208001e71878d8802608010bb00190c80060801c55006670801c085d9b900004880140800a6f0124f080ac764ec800860cb79400820312d8000e080a757007a2c80100c0f24004a77e3a8005a080c6c002e,
  0x801ee316c7e080180b0a1000761381a400020edb00000a08025e10006e4803608214190004808024161e68004e08000f103efac801204f7b8002c0198e0007e26da7c0016075438002a089d7b1000054802c032b1c001608008c3005fa08080085060002a08000110e2edc802a080b6830031588058b880a8030e08088cf00119c82501000089063f0c8380087fd530000648030080089f0027948016080787900618080440800805006d78800c18b1e000180a3ab0000408007570262f88084aeb460002601a044000a5621400024084337b000108800e0807fc9002f54800458d6f4009607ec18006008005e70202988108080094307498882401287d8002c08033a1010d00800a08000670ad5448008081370f0000dc800a06c5e800540bdae0003c0814a9500349880140804601027680801c0804f0900382880122c480400080933abf00001c802a,
  0x8001615b58008066155d74003c080201b01543c801e5ebc8001ec0802bf905d028803a292fd40008083bf0900019480220dc1a0001e08008530508a4802a3ff630001a08e3a4100001480720804919000338801003dab8000e083ad470000448046082a7f30000908030c795300008833b0000662e4aec00e40801b6b03f2148084080044f779d9483dc39d35c0144080368b0014c4803202aec000960dc46c00408b017c00728642d000260860b950000dc8048703c0c00460800445008538832c08043e700a4f08012d78054002ab75948006a55c314004e0663480042ac439400a4080319f044dec806a080127946303880180802e0703d2d8805036e0d8000c0800065766100805a02f7ec00040800265044724805a08007370bab10800608106390028148104080429d000cbc8138080285b01bb2c83b8096299700000c812247ff48009c,
  0x80023b01a19c8002080055101e500800c298508001e09cf4c006a0465a8005a08004192346e4800c09af74005a1e9b28000808236d5000b48803c266390002e68fae400260802f7d001bc880c408567fd0002a08018019c500092080316d0008e480366851e00228080004303de70861e0800b154dab0c8094082e62500006c80060801273001620805403b4180056083b0cb0000a4801c0806f8f01596c800c2bceb400261131b0001208000ef0107fc801808040db007c94805886ea64005a1c804800c8da4938008e03d1dc00420288480030927ee800240801aad001920804aaca08c000408008710a5b3480c801c15401de0e4b8802a60800e5d60f3fc801e0b5b90004a0807a050014d4806a08000c7426168818208a4b8500002c801c08018770009b4801a841ad80004080189d00309080025f6e84005802246400ce,
  0x816b1f0015d480400804f3f00af74805a080e431000108802401d04000e442bec8001208b19bb0000b4801e080021d009498803608135610000e483740801b23001354802a08018e50009b080340802b6d005da8800c08019cf05511080180500400024083538003602d69c011419fd9400860804679008d9880241b24d00088145c80002acd2da4005a0801c55002f2880a802f0580192080df870001148002081cdc3000e0080360abddc0016c3afc8000e080036d00478480120814ddd000158803026b2b8000c0b00300012080277f008a348072083f3c1000088804e02c93c003401d2140008080364f03ed5c8558080299b0c209c803a08004090069308032405c64005a0801a6900111880160802e3900945c8054080095f1a5d7c803c9dbc0c0018081851b000ffc807e082dcf50004e081aa026e440224a245ac00521b6660002a08670c0024,
  0xbd71f402ee91f1e80002080014b00c9a48016080016f080046300bd79006c03048000b408002390137b880484e4308002001abb8002e0800281484dc4801208000e308004e1029f59005a080be21007764800661e768005605c74c0004080038f153654809608014e701f4b88092080004f04cc848094aa4cfc0096080348b000b70807a080868700346c80ae08011ef002c2080601554a000f408059ed012b2880800a2428006a0327fc00140800c4100534480160e7db00008080cfb30021808022079e84003035532c001e081005d0001e0819219229400500891a0900007c84741e4c640136085dcbb000048817008001bb049ef880d20842240072cdfc60001c547f3800080800a6f00d688802204067400080804b25002aec807001c4ac001408983210000ec80060842c5f000050801608006a3295884800c0801d630339848054b2eccc0126080009d08003df031879003e,
  0x52fb800de4aa0a4007ca70ab4001408003d700f1b48052080003d0cab48808008151db000278800a0800dab0041f4801e10000597337b8803c080108727a4a08042020f040090080ae13005f1c8018035d9c0048056a6c0038201d7c005a082f0590002a88004083d8c5000150805a0800c07356a54800e08147a10004008024281cc80088035688004a080f7a500254c800a080b17900060080e45a95e8041608035bf019cb4803c096ef4900001c8156080012508002230e2479000caf0b1000100800e2f0574b0808c066488001608005651f5b94815e082c875000230800403d758006226156c001c0a5bf400184f781400120804a81000318805008000c50319d88064080649300bd9080120215ac010e08787000080acd600024080018504d43880ba08019b50b9a8c805e080006708000b512be6900120831d810007748048088bba9000024806c2480ac005008253570008e4804c,
  0x80010d0ab0c080242bc608017408000670be5f0801808000e9bab6a0805420c8c80002057184002802d03c0012080006508000c526e5c1009608026ad00078c80660890787000078801408001e708002c505302101ba023b5c02b40e8a740018092537d00002c800ac81480003843e35000040e2b780066137bbc0054249b6405042d2cf4003e080002907a21080120c951b1000004801017f85c000ec852b000704cdd3000085a9640001024b2e0000e0504d4007008000a78fad2c8014080037103ebac8036080074f0479b0800a0800a13013b54802c08346ff00022c803c080684d01af148016100004908000c7055501002a080103f021e648038127bac00043cbd3c00140818a4006c39fe2c01720803c1100c2108090a882b0000e08030ef0236fc802a0802113001540801808003fd06cdf0805421b27801da0801367005e84847208003d10168f080d4,
  0x800da30833e480820895a53000030800c080092502e5188018024078001e080f50b0000fc805089deb401203c02cc019808002830080fc83b80807361001f5c8008081f29b00008c800401b54c00aa080068300a360802267404c005c080008901b27480e40bd56a700000481ce0801ea10104008004122d78009002fa18001e080021d2148fc8066080014b377850801e0800b03012084803e080f2770057c880520243e4003c0800c2f007884801a19778800ae0806c7701d53c801008002ab01a52c802a0800757007908803c0801391047e80802424fac800c8080039728c928807008000ef051d3880180823b15000b588008253eb8021a08000491abc7482d808058d300059c80040800599004b248006023bb0008c063a580066080cb35000d3484320815ad5000128804e0d59a4003c0a68bc000c0805e75005eb4800a0a5ee8001208281f50004d4804e3987a800203cd4980064,
  0x801aff08e798801e088c0400ac05c1fc004a08299830000b080a0080071f0024f082e40800ce502d218801c072ed0006e031274012a024720023aa4f2a4002070847c00241caddc000608417fb000058801801d248001e08001b700d41480040800e2f1ac40c801e0501d8009208011a7120f4c8052080023308004fd00db61002608018490a0ef4802208006d3365df0812c7543f8008408010af0817b0802c0834741000358809a08004b10d0104807802157c0044c13d9c007601a700000e1cf8ac00420873a00204495b9801aa023104001201d9600010080184302ebc080f60824cfb000e4c80c0091875900002480d2389f70001208001f301a784804e0800d6900f1508098c5f44000dc080065300d908815e08025ab077704812608214ff00130080e20801b2f00675c80b608009d901b9708010d17c30001a03e0cc002e04f1a00026,
  0x800ae700a808811419bb30055e0801229002f2480280803fad0008c4801e091f98000e08005f3080060700388d005e080130d20ce50802408021a1004ab8807208000e301599c800c081e757000abc800806acf4003a7ac718001e12fbc4006e3d00900052081b3ef00081c8030142f440002086ebdf000058802a1a2f9400580801c2d0017dc8012bf496000440800cf7001b988072080062f19b8b480060800a310016b880180a6d87700000880160800595b5a73c803266c33802e2ab240401a20f3660000e196934002e200f58007a177a8400e208271f30003f081082bbea001b009cb40027e08114c5003fdc8010080264b004af48014281c54002a080006d08000a7030f990028080007108001c932b069000e03ad6c001e43bc80000608004e100d96c800a0800481742020801e08035770542048044044b1c002e051fc0001e0807e4100597c803c08002a1027a14804a,
  0x802e01000d9880a20800ae70027e4803c08ed040026080089b06941080041da798002615682c00ca3eb15800801f6b38001e081689d00013c8012080002534cdf8807c0b1e70003208027af03c764801003e7240002028468003c76f99000820a86eb500000c801e080962f00dfb0800802ef4000ac1c9a88003e0837dc021c0820c8f00028c821025b26c058008000f112870c8050192ecc0078080303b022de4800a034e90002a13d7b40020080016f2835bc80286a146c0018384e64003208012bf0fad08802e02bf44001e04fc20001a080453100097480164ddc0000060800727038d548024036a2c0014080b5fd001ffc809c08079b70009ec8048080041900f944803a080008b382f98808008001af977ab8804c08000b5051e108018134280002408305c30008888014081bb2d000b30801c0805e690047288096064efc025a,
  0x2f9e8000e08018670072f4809c11b63c00100ff2940018cddb2c0044080c293006c1480460803551043aa0802a0808491004cd4808a080052903c678835a1c3e3c00360801b41006a988008024aa8000605ea44003c053924000c080442904eebc800c080103d050bdc806a080c46100084083de022c5c02180445f4005a080183b004660806408003df182a78802c9e2580002a080048b98cd94800c3478ac000c2380940010160044000e080730d0040c080a80800095028010800a1b21840050311b4c0058080233500639c80020801cf30710f880581f5798004e080033d01241480fe08000a70c14c0802a33770c004c0800233080040701386d007a0800373006f2080c6588a7c00ac054c9c0014080d159004d24804c08aff3f00009c815608007c906b2b0812e4b883c017a083808300064081fe080035f4b26d4801c08002e389217c80a20800595364cc88078,
  0x80007f62e8a080f0080041901414080220a4793900000c80ba08003fd008d18814c0800335018cb08088b43ea0003e0256fc00280db5c4001e071fe800140aa9b0005a0a4114003008030e50005e480ac2d911400d20800a630e592080b6080006d08001014b86bd020edc0158047a080069d04caac8012080001108001df408c01004408007ed03d978800c089ea7300002080243fe218001833f0380064079aa000063d69ec00aa08006b90176c080480800a211676f0807201b164003a1e42a8003e02dddc013630c99000080800223080023b00e661004e0805399001acc80365e8958001e08006c55d03ec80220801e2b008718806608e751b00003c81200803c5b002e7480b65d52a0003aa4c24400ce080038b24175080603bc9f000ea328c4c009acad26802ae0818e030002d4801008000c5080014b0751d500840922140096083988f0000a8828a081282d00014c8016,
  0x8003fb015dd4801801df34003c04af1c00b0080013d080018d043505027ccd3334030635a2c0020a080112d20040481d4986b3c0066968908004621170400840801d99008a3c801a01e610000608172450005bc80120857377000040801c08011050070f8802a0808af1000684801204be10001e06c8f4000c080076d3773ac80302b2ec4003c9f50c4001208000831284c0806e02471c002e08009c71389a88060035868002a33267c00660380580006764d3c001408bdc3d000014800c3c00f4007610a6d00012039054004802cd6c001e080107b4a08808138dc179000d208016e100bd3c8014080d6d9000314802e0800bdd975708800e0827b290000c4800a080015b0193c8817a080032b005424804e0804a45000978800e080018d016dbc806a276be801eec0e35c020e08404630002408050d716a00052085e6c006e,
  0x20e10001c08001f7039468800843a8d8002a1b39ec00280364d4000212512000580826e730000f08014080041b0ff208801e080021d72b654802808011594cba44802a02fef8001204fac400120800b6f1ab4a08048476c100122080e4a900670c8040080044f05d1d48018080092301611c807a0801b7f0052a880820d479c01080806b410010d480f8080100300d6b485c4080d8d70015d480042d3924003207aab000240800061080024b037bf90016080a8e500b7fc80180800c3135b5548054bfa114004a080015d0bc870802e2317ec001436ad8400280800067035dfc802a08002651143d881b28210ec005a0804255000490801c0802e3901c6988006080236b00180c804a7ec3e80078291578018408002512f7240800c08005a70159188014570400001c08091bd002d78801201a994002008036b901b40480340867a2d000054800c08139bd00072c80b408001e700fc248018,
  0x80010100ea248096184020000e0801eef00e444803c082594007610000970c996080020801b590731b48022080016f04d778804808003710dac28802617a88c000a0800a7f18db788014444140000c08003d700b798801e0877e1f00010480300da14401a40800151085c54801e08c731900009881b40801e9503e82080500800115623c80800408003c7003a68806802baf8002e080952700bd6c80f21296e80304080080f0275a0801222d10c003e082ac7d000340804c0800d0f02b03880d80d7aa8007809676110000188042080025922374c817a38ea100018060ba00006080025f032bd480209c622400120221300046a2aeb40014080008b01a69c8054081bf7300037c801009a374300000c8050823c040180080d35500019c846c080bc3b00600c8050022a6c001c08137a10000fc801a038cf00004080c029000fd8801a0800463004b5c80540808ef70007c4806401d5bc019a,
  0x7ca14007835b864004208006f70056688004080032913d40080a8080314b047df0808c0803d97004c288030080ebdf000a2882ee0801709002a9481ce08000b5072440801eb56a9c004608b7bd1000018804e135c540012080ba7f000a6880420800d03017a54801801e1ec001e08015f70014e8802a02100c004808001cd02c7b480803e182c032802546400e6082f7b3000068801e02036c004c17f7240014080577d031e44801c14ed7c000c02766c002c0aa89c002a01f3100018080438b000ee0801c4362d8002a08005f318acbc804a080e2c1005800805e08010a300270c800c1ec12c00b4086ebe100018c81c20800823003cc0802c7bd268001e08038d5001bf4800409c12c00260800dd30015b880460434f400da2168c8002a082344300015480f408357ef0007ec84f4c0eca4001213e6b0000a08000670390e480200ce65c0058,
  0x800053080015b732c9141ca2efa4400ee08000dfc60c00814c294298000a0a058400b008012372276d4805aa8b8c000280cbc10004a0814057000674804c0800059080040903f77500380aad14009abbaa60005008003ad01138080180a6c33500001080521faa0c000e19b67000480804729006e008036080098917ef04808269ed90008c66ba5800a6080279508fd54803006a3140096a5c66000022802bc01f6080127d0052b08222080406702706c83fc08268eb00006c800c080de0b00012c80021e216800240693500042083329b00025c801809167f1000044800608321370000b0801c4585680102052a94000e678898000a080028d0187bc8026c2e6b8002e080010d08001a3027ffd004a2cd17800160800af15f83d4801e08070e5000240803004caa000020801741025bdc8088080598902e6bc82a808000430477d4811a0538a80012052b340054,
  0x32e380014080012504c720804e03130c0040080690b0002f4807a080434f000590800408001f300781880060801d3504dd248036087eda30000308042bc06f400180800293067254802464f64400560801bf700ba6880b4167600066033884001aa08918c01b0046424003a57748800241fe2100014080062b013a08800a43bd1400060804111049cc8802a080013d00f87c800608008e903eef880321d62640034080357b0038f4806221e228001608000b524dc2c800208011a500120880160c047400060801fe1015090801208004490982d4805c08019db044264805a0809b350078a081fcac71180032029f7400720800af300b320802a0802e0d03f5a4822603bdc000421e4a4c000c100007f8c87f4803c0801af30186e4806e080031d08005db0091710060733b50004612ef64004a080904300f0d081143f3de801f07454e8000612cce40036,
  0x800223071cdc8018733e0c001e08b79610000188018865fc8003c08024a10014d0800c9069d80002179fec002e0800d0349b10880200805c0f003188801809ee1a9000008813008004250321788036080040900804c80300800097191e148008072cbc0006031660002208066c500561c8002080341b000578805e0800397280f5c802c086f6c0118319a04005608005ad002db880e20800bfb08dd74808030f3ac00840e405c055008005b300639c8036881cd00038c680e0007808006650045b080180800bb7047f8080580804705036a50804e0b3fc40030095f0400360812cd9001f08800c033ed000501f16f000d208011c506f22480063fbb00007c08a78790000a8802c08010bb001c1080d60f060c0122504f40001c081be2d0007f88050081cd1b000208808a0c4eec0082080007f030510801808420d9000360803e718c1c00280800c5b009b348006,
  0x800053080011b05377900a448d40001020802aeb0024bc810e080003508001c16dffa1008a3dfb44010c0f8724002a08069890010e08030080001f08c400801e0819fc900024c8018026b8c000628d38800320800e3547419c80040808a5f0002f4801a0a33e8000c1cd77003782919200246080309504400c802a1d6300015008007eb00b7a08070080013702e680805c081e26b00017880064847b4004616dc10008411e33801382e11a800380800be1045988803420d960001e0803701000b04808ac38790003201b95c000a0800257011d48800c0801777182400806e0800c110215fc803401b9e4005a0800b2d00d1e880020802cb30007848004081c80b0001ec80c80802ba9019b5c8052091de801340804a5d001e2084020807207019cdc8058473db40050084bfc50000f4806008019970059cc808e08006f1016ad0804e08068e1000cfc802008075d900166c817a0800ef9013be0817e,
  0x801bef013d4c80d24fa46000180804c79014670807808001c1c96000802aa3fd04005c090228300002c803a080008908001c90dbd81000e01b6ec000a67515000ba08015f70060cc80123722b8001808004a935ed888060081d6db0004c8800c080008b0800277051db100a40807bef015538801c0804c99011bb08044080229d000d48801e0800a93057e2c80e8080067f02fb8c80ce104e0001e608001fd0800869009c8d02c2080fb8f001d1080ae1858a400bc080335b007f0c800a0801ebb010e4880140800a1306e7a080a80801ca5058b1080300692f0011a08006cd09c78480160800d2b175530806c08005ad035b388050082988014a100015b05c51c81720800e8f0385e0801808000b3043110803208000a308003cb06819500041482fc00180800bc3004e54801e5bf638001a1765840046027648001e0811237000eac80327124a8028e0251bc042a08001010527e880247297800030081196b001b60805c1b87b80010,
  0x8006bb02bfa48060082ef0f00021c80fe5fd218007e4b7594000c21b93c0064080081500252c805a08009c700dff88056069a940360079dcc02bc1a6a84023008001af08001b700e92500520eadb0001a08178e700049c80040807a11001ee48018289d7c000601c488005a083a71700006c800e08003a92469088004080871f0007e080500800fd1430000801008004091e066080b40d2ee8001e1c7a6c001a020338000a0801a7d0210e4801a0800641217dc080460800251022a4c8018081c3b5000984801a080a141000190804e0808eaf001534809a02c7000110094b4f300002084d2220764002a08000170c6b88803c0800115759810802a3e6eec00060800cb906d170803e0800e6b3967b4800ccb0ccc00fc086437900016c802e1ed63802ba080015122de2480160345a800b605920c002407b434000c0800139017e1c800c20f204006c5156bc0004,
  0x80826f0007b0806808438bf000040800c08003e508cae88040079cf8001e0802ddf001974806608009710311a08008080025100d370801608000f109da9480660801a170365e8800c08003d7016500800e081708700119c80820800463008e20805008006c50a73c08010081966f0022e080360962dc000e0826fdb00018882760803dcf00047c813e08000832f7a1082524b6ee40040141c6c02f0080263b0139ac80c00834c550001648058084b9a700003c800c08000538d1cbc800c8b728c00540826c5300066c807208001af00e640805c096278002408277e1000140800a080025f03582c801e355c50002a251bbc002a0805d7900dab880685725b80016080153d0194c481760801b2f0009a080ae080c5d70003ec804ca57ee40012400cc800020817429000d9c8064049b6c004e08008ad082c20800c0805fbd0064f8801e2156dc003c0306fc00182407ec001e08045f5001008801e08003970154a48024,
  0x818eb70002b88006080112d1c5dd4800208000a308004cd035639001808005e700a418802208017b3020c1c80b007157c0004080037300f51c8020b167dc00fa08007cf02bea880328b7d74026a0fd5800402047a8c004e08339110004a0801003dbc0001e08016e10596f4805416dd6c00740800dbd003f7c805208020ab003750804e08000a7080010701a6ad007a0800bfb03a0c08276b5acd4004e088286500003880644879b0001e0d5b94000c043f440066482a900030080002908000610753f1000201f544002a1b3538001c99e6a000fc08116ad0001f880124b878400381d002c000a080742d000540803c031f0800de13b03c03020844dd70001b8805e0800bb70027548036080337300066080180802bfd000b10801a3982fc001004ef3c001803110400500801ba704d7ac80460946800006080139d0036b48036390018002008004b1004bc8801c,
  0x8046b10257f880a002cc28013e139b54017c0c7b34002e0804b85022a28800e02cbf400285b4b4403a41d84e4001008cfdc00140295cc00408da95c0036080413f002910801403ce7800107f52e80008080008b1d9a28802a080e76b00016c80880800f590059c480141b95a40274056c4c004208002e3b3118081280b009000129f913c00040800b470beac4805c31dd7c01fe080230309c79080780803c11000ee080e48e7968000a11b70400480802d6101113c836e5297c8003c080ea890008608078a93bb0002e0832a950000548018023ea40006084bbcf0000488032086545900002c8004080007106f8ac800c023634014408003d108005ab00897d001a0cbca8000408004d508006470032d1017612853400580800a6fbeb9b4811a080195b05a300816a081be170013ac806a484ab8006c0c8580000e5a9bd40046,
  0x800595006a088026080037313207c800c0a3d140012085d90005e0818e6f000534816e080052f016d2880fe080235100289480c4080f277000b7c8020083a5cd00019c800c0344e4002e080269b007440803e47e2dc00644bb21400620810e1d000118807008017270487988080607f4800d2c05594014e9f24a800d208052930010bc800e08de3e3000038809009ce18000c9d5fe0005e080707500e91c804a080021d1740b0801208000e3056e64803cadb13c017e08063e900c4388006081d04d00008480b4080149f02c6f4800608002230f2a18842824e198009c080801500caf080940800139017148800c0800e5d00153080fe0815b330000ac800490806400b00800af30030648028b2dd54000c50832c001e23c7d8000c080003d1a511080503a4d70000a0804bb300fbdc8096a10970003c0259f8007a088ab7b000034807e03b7b8029208020510303e480ce,
  0x8332fb0000c4801e057e300012080180701e76c802a080136d09680880669599b4003c8e30fc006008134ef0004c48028041fdc00720800f070e68e08054086843d000138815e09c74c01260802c0f004c708148172aa00152032ca4000c08007cf027e84801807bd1c001c08011a10014ac802a60d9c8002c2631100052035034012208011c300b5b880480a15a8008e080c7e100059481fa080029501ca988028315c18004854c288008008002b3005de880e84a0b0800d40fa8d000dc2c6da8008605104400541d82f4024c13e8a4007c042b4c001a080062b003d40800c08052db00b31880281aed88007808002a1006b8880d82ce488003c08036af000540800c851088000208a36c300001c8058080152b000fb480a43d5c1c0036599a40027a05dd8c00aa0800a21079a488124095b13b000030824c,
  0x800c61001a4c80083e10bc005a49b1e8003c25cfc0003c0800b3f036c588006192c04002408027e302e5d480ba080501d00e380802a0c202c007e08002b300b83080fc0808281000578806408002c50485d080621ad83c01e66773600022080dfc003e08001911482a0803008003d753edc0804808028510007d08052080ed6500627c804210dfe8000e081d3c30008bc805808003d15d96fc804a8dd6a8009a02d78c01a40affbc004207d718001a686654000408005c900c12c80140795ec001008005d50089948030080233302fc0484bc05ffdc000c080ab0b0014f4807a036a40008808010a3139a7080440800e5915fae8802a080116f0010f48066101a68008e12eb8c000e0815cb500089080220800f4700ef948102080a65d0001688008080049300ca78801e080017f00dd0c807c067bcc002a0800bfb005130811c0801b65004378800c665120002a,
  0x81586900026c801c08020290056c4801e024ff0001836b760002658951c0076081d00f0004f88056092758b00001c805808014450046d48038080011908001e701ffdd005208000bf4aff88800c08005d50df9e0802008031ed00272081960809929003a5c80de0802f450006d8800206289c045a080238f000cc080680800fa31276708042080205f114b2c80700ebf14013804f8fc01640313fc0006aa2a38004080d048002c30e6b0002418fc5800522f8d34005002d7e40004080366d012fcc801a0800851bed318805434da8000100800269007da0800208001bb09b6848006080ba17000f7080220800e5900d164804202bd88001e100001db1486c806608001a50800293017e81023a43d85c058a1d5438004c12c360003605d06c0018080599900072c800c09fc3c0120379944005608005994885c0805a08002cf080046900d905000408040df0279b480660b6658001e,
  0x8059db0025708010037d700020412ed00012080083f00f244802201ddd8005408001eb0091808092080017f014054804c0807a690042cc800e1ab6a800be080491900225c82ae08014b700ca3081da115994031618c5d0000e0c5e34009a08003710149a0806e0801085062524803c080224f002f0c8034081478300024c80921192c00076056994001a0801d35007a60800aa3b06c007409cd4c00340243e40026080047f0084d0800408000ef08001af121549000808017e905a008800a0936540002080beb70061408076080582d00611480f060f5c4001208004e1003390801448cda800dc08001c900de30808a15ec04001808001850139bc8050176a640094080012508001cd0286a50276084f37500007882240800293008990804650186400c207fae0019804ef700052032e5c015e1d369000be1ff254000201ce50000469ded80002,
  0x84f6810000a882a67066d4015c35d57c002c02292400b28bbf18001a0802c930008a480280802851000ffc80680802e6f000dcc8124080023b08006fd0072fd016208018d901ff08800e0802c3900068c80a80800d8100260c808a08001c105d1b88046080010752bcfcc0560810dd10001a080060800e59015dc480040800805512274800e7b4ed0009c0800be1032678803008005990031b88030080170f22da58801e856934001e1b56c00102418b2c024a0657a80134227ec0001c080402b002c88801e080f8e7000294801e08037d50013b0806c2f8698005c0800065035c0080a0080042d015cc081709cede00028c724b0030208007092fd0a480100822db300039c803c070254005608000b3311f7880300801b4700b008806a0800ac101ab5c803608001672df978801a01e54400580808cab00662480120800a7b23ffa0801208000b3083e2c805a1b10f800180205680008080142f015c9880cc,
  0x20bc2000ce080cdf70039d4800c082d3b300076c80a22e03480048080ae8b0003b8810201bd540100080594b002964807a08013f9001d60810217ab3c016c080121f0028a48006081710d000138801a039e740046080003d08001c10fcb59008679e464011a080044501c4088028080009d087ca880182494f8001222dcdc006c08008512755ec803201e6b8010602df8402c6094a80000c02141800e20461f4005c080024b01bd0c802a3f9fe800281129f800b40800fb552086082a803d430009c0363f800cc08013910962c08018422d7000340800071080032b06ed49000c033d50001e1456bc000c08007550046bc804208003710b78b88054080007f08002f50353d10018027660008603926c00700855ced0001ec8092080098f2f80f0816608009e30047c4800617ddc800242b8630003211105c004808003cb00561480de498c800064,
  0x80020b029bbc806208079f7007fc0804809ad30005808000d314df0080380808a8500e810804e08b9fad00001c803a22c68000480800409006f30808a08037ab0007bc801208000c1080011504c5790042080a30900054c8242050710008804f02003742f13c80358142f680054087c52500006080423c8544003808087cb00078480100802947036114800e080044f241e708096080578900613c80040818ebd00027c802a08002a51176788018080074b011ec8805608328e100044c80120a8b5690000088028080028d0570d880a46a23d00028080118d0a8cc08048344a30001a039ae4001208003479681588010080010f08002b305170900da080329f0006ec82dc1f72ac003a08611801920803a5b00b0dc800e080477101f058805a7bc14c004c1a871c00ba0800a3900c55880de0800c2590158480e4700404014c1c7594003a0aa4d800c80800fad191f18807045dae8002408000b583ded08018,
  0xbe4140012080044926bfd080880cf060005403d818055a0898b8700004c804e08219b50000c8804e08001eb04cb8c800c0801021006d9c803c31b88400728f3c380024080028308003a90068b1003a08110e300066c800667bf300036ad2f7400360800aab034218800c2e8120000608000b3018f24800208011a108513080060806faf0009948066032708009a05d834001e085ff47000048805a08698bd000024802401b8dc005c1ed40c005808243af0000b480f20802b5502618082ce309e7c001208024d90078c0800e05876c0010a54ddc0066a34d78005a0800cb300288c8014080af5d00440c804e12cd40002e080431f001d7c8128083d90d0002e480cc080061701b82c827c080416b001c34805408037c90580b4806c996f14002808024cd0025ec80063758880042080ab71002ba4801e0803a27005718803c0838fbf000330804e0862ec00260287080082,
  0x2a9f40004080819d000dec8008040b4c00d00dc08c000206d810001e01de4c000c17614c0004089b44009c16a9ac00ea112d88001407ca80005a24239c00220ccac8001a05fbc4002a0800137a04b00800cdbcdb8001c08001bb026f7080441bdc18005a0c45481000004800c08006530052e4800c0851c910000c487e408009f5084edc812caad33c003c080092f37a82c8006045ae0004206c48c009008002ab1a3d24805001a9a400de08000a30294a0802808043f900af50800e037d540010080006d04a574802601c858003c0226d00046080015d0b2704800202fe40001e080214f15160c801c08c5e5b000024800e37da10000c282088002e0800e1d0a1f04800e08095b900f86080be08016150017f480143611ec0040080050908005290043ed001a0b997800ae0a232c00ca08073610007f882a2,
  0x8007570a098c801a08243730000c880cc0803f3d00628082c4080018502ee88809c081023b000d40808205c844003c0f3bac00240817ad30001d48018080051562f24480380eb574000415bebc000608004cd0d183880240bf400002a08008ef903ad4812e081e0310000b08012119114009c156e0c0018081135100013482aa2a525001e60802c2f00102c80d2080090761ad0080440800371037b38805208050b7010be48140075ae401020803607009ad0802e02eb84001e080b0cf001278805413fd10003c08015290170588074086341f0000b080a00800815004710801a09aa64100001480540800aed2b282c800408218170008dc811a38b9680020b5be78004e087ea9100008c802a07a138000a0806737002e74808008006d91112b48030080637d000784800a08009f71efa20808c0382d8031c0800b8d00fb70814609009c9000014832244118000b49b7df8000c0801c81000c00801a,
  0x27033000140801505002378805a09361b1000014807804ea84042c0375d4022608006792692e0801a0bce63f000004802e08005bf2c30d0803e19dcbc0066046388004008118ed001a8880024de70c001eb48cc8002207a67c00328543600028ac7df00032081624f000f9480044cc08c000608010bb0089b880b408008f9182f10808c080863f000f88800a08b9bc0014777a1c0004075c84002a0800281081d80808601c834004c0802c8100cb34806603f27000a808003972dec40803c3a2708002046740800ee080157d004fec81920802635046ab8808408000f1027f0080120220a400020801fd30008c880783f3d28001c08029ed000b70801208001a308145c8168207984025a31d368004e04e944002a08034e100176880420275d40006080ecf30015f880540807969009b60813016728000b40801f4b0009488066,
  0x801c8d0009e0807808002b301aa10829408052bb000d288418081548d0008e8807a080065311a40c800608a068008408a0c37000050801808005e7014ba0801808f1d000785dae40004008127fd0014408020080224f001000803a9511d4000c080016f080038f01ffd5007808016cf0040bc801e18fbe8005a080047f0093cc8036081363f000d38809cb837d0006008006fb01e0f080080807087000220802408754c300015880a00f16c8000ed415140046080f7bb00117080180800175752dc080920cd10c019613dc7000a80800e950e7c6084800800b5d01d160801e0878e0500006c800e02ba18008e0807c69001374800822eae400060813115000250806c0382b800600801b3b03cda88004479b50001a080d565002a7c800c0801069004aec80360a1dcd500000880303dc328000a145b9c00c004c9d400bc2fa46c01c00801a4d03f9e4800808005f30307e4800a08ad46b000018800c,
  0x8077ec00380fddec00182f0e4c003c1b913c00340809de700308480e60800e2100889080a00803ee702f85080ae0f88d40012080450500a47080060808ff900123c800208003779e49408030080431f005fe0800c070f580022080b2c7000414803008006cd020d24801e0801b5913f668800614bd7c00840d3824001e080335f02c4488026081f0390000c4807c080a5dd0002348008353414023a080018d057cb080d208007cd2b68bc82e29ddfd801724877ac00360802f57000558804e080684d0175d4802a0acf9800120800dff07bc3c802008043e1029fbc800607a128002a02a1fc004e4d8b080028081909f002598802008003b303617880280518880048080078b018438806208010c9056284809a0ca3e00086164104002808079a30109bc809008027c101713c82720800af3002c80802208000e9cc1ddc800c02787c00360800e2f1a9b38802a01ac340002,
  0x2afc0004a021c04003608000e903cf40803a0803209066c9c8002087a059000098802a085c65f0000ec804c15cad400c805c594001208085d500f9b8801608002570204cc802c794144003a0fe070006c0516a8002c198b0000d0080023b0421e080480802351010170806c10a7d803ea26c79c00b0d55494008e080efad00592880fc0803fe9054450815e0465c4003a0802f510415808024080096b17fb98806e0281bc0024080a427000704808a862c000060078340004c080b37d0095e88140417e08004e080dcc700082c804608000a70a830080240800b65017e3880420810c8700276c801a08002cf04a60080760822bd90004d4806e7f5de8001812a168003415b8e0000804ba70003a03b574012c101db40002080dff30001c086c042e8c0006c2a2f68000c08006070059b0801c041e98001a0be02610000048004,
  0x81ae030002a080181a427000300806a070031b0801e0800bf5044a0c80f004de2c00320825c13000230803c5f10b8019008000a31f64b8800c08ba971000060804e08016d9000bf480aa7f05d0004e6822f403760808365007ae880788d7ff800081361d800122f9aa400c02b7224011e046698013a099d94001e08021c10010e881020802b13009a4c803a1affa00072087085b000084802a0324a8001e6fc54c00300816da70012548024080265300608480ae177b28001408001a398c780804e0800a6f00364c80cc0801f1b000e84807208062fb0063c880de080696b0018ec803403875400920481a000420801247113ad48096080337f03299080be705eac029c239654004e257920003408005a7002f2880a20803f7900900c800695da08003c080f2b30002d0803201e53c0316082fd1d0001e0804e0ddcf4001810000490495b4802a,
  0x80008b03be18800a3686c4011c0800737346b7c808e08004190082b08090080043f1d8b30810409957802320800b5700b8ec82ba0818aa3000130804808000b313a7e08022082b199000624806e080051106e180804e04519c000a03fe70004808000e53c1d40806cc5e18800ec061450007201b0f4010e1e2b10004608005290049448008080b70d000f14808e50e188001e136c14001208008510082c880720802135001cec807440bf8c002208008bd00694880080800c4112b248801608058c7002fdc80244e258c00aa08000fb06d3d080b4c5cdf801f8081d28002e9dd604000801a53c06180801aab017a748028080028300a31480360800065080063d02b561004e08003f1258834800808000ef12de1c802a0800b65006d60803c074ba800841bcbe00034537d38004e080032b02b74c800632e1d0005a082714f00084c80020883d8001226d47c000a,
  0x270fe40068148acc0004080097100a1c480b408cc4c001a0815529001550801603fa5c005a0800679058e30805002d19002f20a329c001408025070006dc800408010393c735c806e10ef40000408001df007d88801a0802b3f0009f480222073c00032080d4930004b48046082546900015080420c893400140823bd500018480340814a010000b4800c0810ec500240c8014080055dd9fa9c801208004cf0049e880ac080179f05cb8081047575e80102c45784016608003e500c52880060594240008110264001e0800a31049c3084483c5340007e0800cb900410480120cbee0005665911c0028071f640018037af4003e067c58001c4995c0006008006df01f80080e00aabc000c6dad4dc013e080214f007ef880cc08001193dbfe080a00fb0a0004808183d9001110801ac87274009a08062650209e8803608003d100e6f48032,
  0x801f970702a0824001d4a0007e0804eb500604c8012023d8000340802a130059b8807808211b10007c880421e774c003247be4000660374e4000a0803c43004c208030080000d15450080540bec9800ae08023350009e481e208000fb04f768803424b6d0002a080098504a0dc80560804fbb005c30803687061c002e02dd98002c0801aad0ec8f0834c0802263001a288302080f377004c94802a9b8ac000300800313285ca0805e21c45c0032080c6b90003408012493edc0022081dd61000138803c0800c41144c60804a03ab0400e80801619004434803e0800265082b808048044c9000d2080535d00081480109b18c40036080002b1389c080120196d4004208001cf011da8804a048154001291fbe00190080004935d540802a61d61c001a08001c93e8e688036074bb400340804c5500048c80260801f49001b28805208001eb072b34851208113810008308016,
  0x8c007300004880aa0c64fc0042080085f00dd60805e080120d05793c8096083cd6f0001c8800601f7dc002408008e900c15c8078103bb4000e5b0c7800280c63d8000608013ed0d73348014411acc0090081ed03000364800a059b20003008034d303b4008002080d7150004ac808a175cb8009608002f902ab9c83c00905c0100003481004624d4000e0d8e200066b0023c0046035da800140800577005ba0801c08016ed001a28803c9e475000060698640066080124137eee8801208024df0012e48074096934002e0800059080009712fb1101b8080004f06af4080ac08020fb000738811a080076d78f0fc80c6083ddf9000048803008004ebaf74188002308f9c00300c72040036185c78003a02e44c004207f50001080815893000750816a080e97b00608c8376080045d025530802c0806f1f000458800408002656dd13080500802b99005f308036023d0400d2,
  0x801d6900d340815c0800175018a4881240804e370003c0802c080664d01a0a8815a0aed44050c01bdcc001608000ad12b070802c1eb998000408265cd000750809c0804bbf00e3e8802008000d3080016f0a1f69001238385400286f73bc005608000ef0864c8801c0969c000660800fad5a8ab480260582b8007e081600f0018d4806407c284015e01af7800ea0851fc000c084f4c0018086463d000044802201afe8002037a88800460807baf000a5c80180801db301c1f4802c0800823130d24804208008bf007ed0803408049730121388140080136d0376b8813e01f2a4025e08063670270d082400cf850007c523f980042080015101881c803c33e334000c080e0d5006e048024080004905cd84804208469a900031880301c1a48009e082a45d0002448028080586d003cb4800c080908b009564800616501801280800dcd0028b880420804eb3020774800c0800fb5063c8c80e2,
  0xa9440003c03b898007a08001fd020b348034083308500017484220804f190368f88012093c5c00fa06df50003ca24758006e0800e7d00334c800a04fcc8002c08030e5035a50831c084f4bf0003a8800603f51c0018080386500195c802009cf31b0000148040058d4c003803d61c001cc8718c00382397d400063fa9a8006c02f560001049758000e40800aed0051a88008ba2bd800120805b4901f85c809a0800fd10ead5080380803b390016a0841a108e74007808c51c00660800313081bf0809a0801acf0014ac8012080b4350008b88006081028f00035480546351240032080082103fc8081b40a135800182823a8001ed3733400442e8484000a080015d080025100e1f1000e0806f2f0004048006776c08006401f4a0006e0800419a5d8f481240800aa95b71e4801208002390084a8802a6aa664003008007ed02d5dc8032,
  0x1b7d14007c1b7c8c00d408008cb542974840e0bba38001c080010da4fa608026080094f08d574803c0802b3d01c6dc806a08105a1001188800e08036af05c0ec801001e714003c080d8d70027e4800e080002f05837880be08079b7017d8481107b7fdc009094bf1c00120f7c4801f23c259400463164880078038ec8003c20508000d43e7338003a02001c000e92f3a8004008006fb0050b88048328278008a080018d2be354801408027af019afc80281111140014080146f00250480640384e400320a96b8002e0800a7b6b89bc8086080bb1f001c908028cb3b200122273bb404000722ac00380801ebb0007c4805e100001f080007f16e151004e48231c0044080a15300682c80703ecd6c007a01ad080010046428000c080013d080079f014a010012080187f01788c801a022238009c0802485020350801808701530000408040,
  0x577f6400220849201000108804a23e69c002808051f500a02c8002082c0270003e0802e0600cc0018060d8c001208003c7018ed080020803d3f010604806408469bd000054803611aee8004a08047ed0052c4806406ede4001a0801e01000bc8800459076000080a0eb0002a02809c0064039054008008011d100107c8022109cb000a8080008301c92080d8080485b004ef0800c08001b76786a880660802fed00f44482360800cc7001160825203a184008208004273822d880060807b370003cc802c081012d00055c80280800a13003c8480020819f9d001c00801208005cf0066148064080898100168c806e0807b19000298836401fb3000681383e000882708d00044080368b0203d88016080298f000a8c802a080035f6049f8801e39425400020803841009a1880040e3dc000a46ea4e8001c0800511006540805408002410286f8802c110b40007c4f51f8001a,
  0x80009d3dd67080149d26b8007e08013eb0014bc80240813a590000dc8076080006b1be628815801bfe8001608021dd001d6480420800f7f02659880180800c2f01483880740800043080007f074c21001c11dd68006e081f5af000e6c804c035b2c00cc3338640038048c64000608a5bd70000a0801c1c828800140800a9f0034008034a3b2b8002a0809d0100612c82d2080135702b96080d618ec0400020808eff00055080dc161fe802480f9b380100080015d72ab788216103194002c08002dd07846c803608d208000a080004904d2bc8074c986bc00063fb7d000180801e0700248080ea1ba7e400346898bc000809fc1c000a08f8ffb000060803c110b08005a0802dc500d62c807e080234510021880601adb5802ca12239403260dfbf8001c02ece000080800805007a30801e019ce4006c08069df0003f4805a080368f0042f8843e,
  0x80091d08d9f880240800419a664e0800c08008290579e8804e080037700463c802aa0a408000c081d8270001008054059288004608124b50000cc803e030d90005e080bb91006eac803c07a064002408002bd0729fc803e0810b2f0000e8806c73e8800040082a5bd000600817606f8d401b406f90c00ae0800a8157b550861401c528006a08090b900056480120801c4b13a2508020080011b012bb0800cc3a568003c0800d55001be0805201c08c001a7b365800640802a8900b7c080120800df34cd58c805ca852b4000c520ed4001c0800095034b0c801e080a05b0008e8803e01befc00281caae4012208023e300ca88801c0802c87002490800c08000530800067033c190048030588001e0804d830075cc8074023564001808003fb017fcc808abe6300004608086d70039fc80740f962c01da0800377005198852008017f500316880140f245000040800b93029718803c,
  0x800a9701a194800a0800b1b1874a0806c08002590062b8805a02ca840018083184100042c800c08e3740026089d5f5000040804c0b662800ae01f47c007e080044f38d3f0805a265d64005c03d2ac002808027190008ac802a080031d007d4080240801aab05c748802c3c21a0004604230c00060d66080018080061f010b18808c102740005808173d7001d108002043394001c32c814001808085b7015564800e081950700012880284116d800380801867000b988018108598000a080119b00132c81085bd85c002a01b1e00072ce2104066ca75d7c000c08038d5000abc800e08ef10001e0803f9103bd4c80100800aa906477c8050080690b00022c80960802bf3000c38802e211f7400320810015002b4880dc080017f6b2dd0804a0800517003b8c800608039e50014f0805e120b1c00780802bbd001d34803c080d709004e9c8008080abaf00028c802a,
  0x8000df026ad880065943b400364beca000783a0f5000603000003661a108024080010708001cd02aa090018081886b0000a88162093c54008634cca80016080039741afe4806e0800407182ba08030273100002a297574001c080015108001a302ab1d00620800dbd002170814a19a744030005fcfc00ea086471d00006881b008a494b000098804208021f10026848052080502900d14080c60812be900335480305af8dc000208008f50043d0800a081f66d0003fc805a080042751df38805013deb800b473fa000070058aa0001208028f702e7348012993fd8013a0807e2b000394802a7317500058080040908005ab00afe1003002c100000c1cbb88005608004e1002f8c8022082dd030001988084337d10000605d5ac0062080035536bba081620803b5f000e5482e208008a50034a8832490985000fa2c706c002c1509a40034081391900029480086ae394000c,
  0x81e0970013fc8006080008b082f28802a106c84003c0669640006080036d602b90812402f7d8000e0800ce5275df480600800233020bfc8028083f7c0014652ad40028035124002a0800fbb244ef080bcc010e8002205a5c4020408006df9133a48426081ad07000ba080d20b1aa4018c1df4e4002c11528c000605854000108498a0003208002f50060ac802408008410152848004080660100026480446c85fc004e15e7f8008408e237500004080be08210a10003cc801210752000500800959051b808016080856d00035480b60805f27002548801810a6c800c00800185477ae88040080a81d000c48800e08175f90010e480540bc638500000480700818445000414802608001515c08e880e40800ad903c500845008131630004a080601c02a000b8080178d005790800808030b903902080822db88c003c02e32c0096080144526857881401311880010,
  0x8384a300012081b60b72dc0018d1996400080806e3b00032c804c09a104700000c80ce03d34000c408040b7000528803c080002b08001c9605f410008473710001e0800ec3000fc4803c73aeac00527ce318008c08179e3000140800a08001e7012f84802a08010a5421ab88062082c807000a64804808044530063bc8070080080f0051e484be1cde18006035b238009612a63400be080014bad10c08006082b12f00030c804a1349e00072080031300991480647c398c00360805cc9002e388066080940900072c800809010e100005c803c0801d63001474801c08000b505e07480de080015b0ec4c0808a0923b7d00003c81ce08005db00561080320800bf50c7bf480340802bfd0b86d480380801855001324800a255e4000682f57f0006a08000610fbacc8270caefe4022a47d5680036088fbc10000ec80820847e630000a880142e5650000a08293d10008648042080006b0800251169489002c40b9e00066,
  0x8063b300e39c820811f8bc001e080008b08001c101f891001a08014e30019cc80540725b4003a0800cf70fae60801402b3b8009408001af4d2890801a0657c400f0201394003a0801ae3006be8800c199b90016e08002dd007ecc82a80803865000fdc80120309a0001626bfec00620800da36cf6d0803c0b1c3bd000008823411cf5001c0080103f02b890800c0802e3701d6b88002080302300149c8030190e7c0052217350002c080146b002f4880100809b770005e8800e01df2c001008000f102e74c80265ae59000c4099c7cf00001880148536c000100800c0b032e2080ae0801505008c4c801e08002ef080051100ee3900180842e8001e02163c00b60941503000010806008015170091f0805808004073d0d40840a0a573c00940b47bc0014141a7c016c080874004a6afff0000a080076d46ef5480141a6ee400b4080033700868c80520203280084,
  0x1abe000063aa4fc00060800565507f4880540800655002520805c0807f190076e880583999a800062dc2f400260802921001c60804c08043a90088988048080058f002c88812e0800f2916111c805a0413d8004621123c0026080030100b0908054067ee800102ee258005a08344830000b480140803b9f003f3480d00804e85000c2481aa029b38018c080337f0014a084b80781f0000c08029e3000cf88012080671f00029c800c08054550157fc802201acb8003208031030007fc8006080241700093880040808f590083a0801e093d7e900000c801229e980003c08006d300b05880260811fdd00017c806c68da9c00045efbfc0020086bc0500010c802e0810ab9004740800287aaec001e08242bd00070080280811dad00057080c8080305500f1a082ce03582c00260b2bf8001e082358b00007480281d1b34002a08039dd01fba8800e54f2e40190081c4150004a48170,
  0x8e3a4f000010803c077888000408029a1007a7080141dd898004264bd7c004c080b57900051c80300800e351ec5ac80260801e4f00af00804805b250000c854b780022077d840114172f5c000e0198d000ac087618007a08000b36b63ec8082081ce190001808096080316700a98c80b0138794004008001eb01bc8480600a7394004208000c704aa30c2360800409008aac8414080aec01780800b111f22dc800e910850001e01a2f400363041a8000408023ef0485a08014080356f017d08804e87d2dc0022080977f0012788012199e6c002001ca2c000427ed24002c97966c001608015f70867d8810883c358010e081314d001764800c0828b0d0001a48050083815f00006480340801aff0012cc829008030fd00653c83f6019df0010c0800acf648c7881340c9e3000780814345000260800c475388000cd006f00028,
  0x81cd8002a0806d250122dc80080868b970001648052080059f005af080c60801acf0033fc800e080aea70006288006080224b01832c80160800d2d00b6d0806e08008e9002bfc81120b913001706dccd0004e080370700696480164f18380038080254f0009f880244593500010cf2790000208003a901863484180800683002f94800e1cbd00005e08058d50008c4807e26bcc8003809a5880066080100f00112c801008040df0324fc801e080134500cc308050083e309000070807208029d70908a480dc080ee0f0063b480920a041e700001081080801147127040815c08001cd01c3b8808e0804c7f0349ec805c08005990757348046080f79f00082880260801d21003d34810667521002ac05767801a67dfd34000a1c7d48008408000e3080011b04ce31001446af680012080107b075454801c0829b09000444803c086ad05000024802a0800ce309114081f408005c981ae98803008001913f5918837008022db0017b88014,
  0x2021c0002e0804d0f0059c48026080007f08d178800a080eb8500125480060bae58001808001b7035478806e0330c4001008207a90006e4801421ae6400580802a2500096c810208002a1020fd080121449cc001a0811ba5000158807812452800b80800eb10645d8804808033070807788018080023b0b6568801e080881f000e1c809601eb1000a8080032b004bc08030080020bb31960806e080003d080015105f1f5052208003012bd9c081f2080115f0102148052080b71d000198803208604f9000034801c0800fa309b004804e08000e9080015b133f8100360808df700366c801808005ad4cbbdc8006b47908001808653a50000d8802a0802b690704f480086672d4001608008f5021228800848cfc8002a0e7cac001c0f9804006008016330f9dec818e074e60017e08008511ad2dc801a0802b3300343080b8356a00015c08002815257f88152adc44c003c0800dd50197e48004426c6c0012080229d000c008024,
  0x14e530000c08005e722e9d880785218c8004e0805b4902759482a81f222401a249e918004e081c240354083ac0100003c802022a234004e080179b000e388004be9b3000420ab8c4000c08002e302da2c800c0803565000b64802c0800223018e9c801e080060d021668804c0800b57002f10800808884030000e08034b1d06800a42a6cb000780824ffd00038080ba0802aeb00218c80060eba00005e57348c004408033a10008148150081af65000124812c1bef9c004c08154ab0002c480080d336c001608c9e3b0000308018080029598d840802a080350904d36480186a6d940164080817d00611c856401e26c0016082e3cd000480803041172000c043ffe0000803da90005e04dcf4007202ccd00074259d08009c08000fb35fc508064581538000c08039bb002cd0801e081173b002844806008067c1000b94800c09162c000e,
  0x8693ad00004480a20275e001ea259d3401aa054df804b00800223ca8ca8800c036840000208079d9015584803c084cdb700010c80e2038b80002c0809b27000478807e0aa104007008004d5041ea4812c021954001a0809a75004cc0805a0801c4b000fbc802a5adc78001606056400261066c000520229bc006e0800935004840800c0802c23001378803c5f7bf0005a080299b058eec800408120f50008dc8050080813b0005d4806401effc035c08038410011248160110454001208015c1007ef080486e4ba0001e080913d00bff4807a0788300148080513500ae608018081e049000450803203eaf40012080634f00a08881200805d65018038837e0830685000464805e080a5110006308054095e68000214ef7c002e0de0a80018080763d0004988006080043f00fdd48008072274001e08c920000c020be8009608060530277048016,
  0x1b210004a1e377c008a02c608002803e3b8011a9b3de40038019744015c37be2c0010438eac001414bc6c00640800679112c5c801e08003e50800655009451003008003d7009a50804e08001b704329c80360801f01005cb8802415a0e0003c080024b007788802c6ff4700028080099b00420080aa081cd9b0000948022367398000c0805fcf0004b0800c119d1800480bdcd80018080c1db00019880021f00cc0124080e68d002e8c82240805a13001e1482bc08002dd7b9774801205c778007e081669f001ac480180215dc008c53b1cc0018258b0c00c606e488017e1efccc01282c8d5c00be0809c9700048080147425b800640959d0000e1be3fc000a0b0460000c0817b0f0028088006080089f001a048014080281f08aa8480164e7d8800bc188210004805e8e0000c08060d9006cf88012,
  0xcd6ae800780819b6b00064880320c9b085000004807008000c1012c6c804a08145070022c080041000025a03de8809201e83c00062848780054080015d34c2a080362fb58c004802d40c001c04afdc002a080086902e1e880080800aed0666c8804c0800c254c3e9080140805c3901f868803c0801a7b00b4b080366cdf640060081d0810000f480183f292c002a18000350cffe08096038d64001209646c300001081f208085db00e98480ea0ed3e802fe04d184001208016f7000fd880ae162a14001e01a0a000b054ae40024a0c8c4c003808000e91c195c802208000ad0770588008081b6cb00008880580a165800020810cd50013fc8010331d1c001a080094913b2608060047ea0005e0801297001d0480301298040012d7226000861bc3f4000408f1e4005a08007bb014e98803e5bc46c017408005fb2ca2b4855804e0ac000a,
  0x988dd400400b934c0096d7f508007808018770010c8808c0ce5f000420819b9d000fdc800a0512e8005c08105d9001a80805a01e5a4001602e9e00008080560b0002908024a8c628004001de68003c0807e7900f9908030080029304e9308032080a42100161c807817724400480807be9000524808808000c743e24c81ec093385300003c8002080025f079ca0852008010250106e0804a2dd6f400906c835400520800d6901ca28804e15bc7c0008da7ab400a08019fc0026080046976ef508006068854001208016db093220801008008e102d9008078080c88d009930805c08006c5137ba8806c0802c87002c80800c085e8f1000118801e080050901156c802a0895e800820a5fb3b00000c802608dca1d000028807202bf2400c608003df531f288066080ba79000d1c80b808001cd12bff481086037ec06a20817cdd001d88807283c1fc003c092ea40012,
  0x80030109e43080720800c9d05280c810808001a500f45c81ec08000b508f0ac801806d5b400180801cb7020e74801a08003f5019b7080180802531032420803c0803ec900047880060abf740078060d6c0006bc5660007001bcc00026043774003408019b1012ef4813206d8d8003e0792d4003c8bf4d4003c0800bfb00143c8012081e5b30000b88036024c6402680800c77269ed4800e2d43c0001608002a573166481ac0e887404ae08001992446e0802008003ad004820801c08006fd065bf8806c08f730001a09413ef00002c80180800a1f014ca480460c2460002015c3e0004017ca60008604cc240016080b32d000168802611e19c0034080025103be5c80b60802eb7004f5881cc0800a9900e910802607fae4000a0806bbf0091508018080dfc7001aa0803c08170e100283880a8083d157000378804817782800fe08005f3012f4482d4080018d06d9ec8170,
  0x8dce1700001c801c0800059092bbc801208052ff00063080180d86600110112580006a080619d013ca48084080036d184b84804208019a3001f20818208133330037fc800a08003b900d9c8806808eba93000058809a01d094001e08ac0690000a8802003d7a80046080079fbeaebc80420899b8009e4efd0c039c0800509070b14819808007d31183fc80c01ecf740066185c08000406bb80012c1bc9d8004807cc68002608034f10008a4802e076fb0001e089aa39000024804e4476780062080aa6b007d3c80701dc9f400600800c9501161c80020801c19001c708004035b980042080083300506480c6080020b080029500b149004208000f108004eb0139bd0006032f2800020806c7d00e38480840803a2b0134ec801e09f940003a0800b29016df4801e95feb0000c64b5e80036080083f0d6e6c803608028c1001320818c081b77b00100882f4080064903342080c8080167500107081f0,
  0x8034ff01473c800608008e9061c6880120800f590027fc8024219b1c0036029b5000021227ac004608003f104bf6080960800dc70de0248032bd8c50006a9a340400080dc5f4000a078e5800380800a492d3d78807841aae800c608a3fe5000034801e9f6290004c02a858005c15a72003660802ff90014b480c6a368b800460805e31003b9480185b9044001a9a8ad8000c0801fe1004d80800408689330001f88054080041b191370805408013450198d8806008001af0d98d8808411bb6001d42ec2d8007a08f7435000014800a0802653000ff080c20803c85001c1c80040802fb3027f54803e0801565275e48803486a0c0000604ccec0054bc4bf4000208cff0b000038806c1dcab000420241340114080387d000584813208013f3246b20822608027b905f064805a02076000bc08007c3003b0882e805f15800642901900032,
  0x8001bb01e300804208015d70db1a4808c08a524009a081941b000330800204ac54000c60f47c003c08010b1198eec812c08001390800335067cf5002e01ec48003e08001f709f9d480165e56c00008080011516f7b080b82715c00012100006b2da2fc807ab800b800540800aed08c9008024376a98002e0806b0f006a2c80bc351e24002a08001e7027dd0805e95c73c004e084ad830000a8858408002b311ad908030080116903343080d00801da7152bb08054084ea3100013880366a90a4005003a13c004016c7ac015666fc9000860800bc310fab4807e08006234edfa8808808000fb080047f022a890018080028704b768801812b41800920800f070044a48012024430000c0806b9f000268800a08002ef01758c802608005e74482888042b9cd9400ac08006410f7fbc8026297970000408046f9048d98801202f184001e0800d13084fa880324694fc00a21e0c200646,
  0x800e6b001218803c082a83f00090080569c7dcc05d6080092f001a7881446eb1e000461cb39c002a080001d308f4080323a8a5400400801c8b012eac801808060d9000e1c803e085b10009408037df02c028800c8d67b0003c087d92700007880363fa9a400120310080006080097131611c800e08003f50043c080480800f31001bb0804008004d508007b5004771001808000df080049303d801006608002f5777114800608178ed000618806602391c000808095b900f94c8076a0b660000c6cbad800187bf7f8002c0801d75009d408016047874006c083ecef00015c8036154ad00020080f5f9002ef080180801a7d0fd5e08004080bf39003258806c080273502760080182bce30016808001e708003a900b70106440a811800fa08000ad7bc8c4804808003e509a52480960803637046758801408018eb004ba08018080060d02c4b0802e0d7f64003c1ce8640012278f88003805e4780004,
  0x80319f0564dc80220884d0000e041e34000ca5574400220800a97772638802430ac500104082c3450002f8800c31e19000300800337119590800a08a86a300003c80a2039b28001a0b122c0010080008b8454fc805408005650a0aac80362ba0d0005c02e1780028024708008c08044db000d1081f24a3f5c00c008053450008a48090087a3c500004480100a31dc007e08179bf000e1080260807807000724803c047954048001aa2c01440806b870008b48004080599900f93c802a08050d5000f7880480800337004e7880500801af30064d8804602d42c001201dad8002ab32524000c07ebc4004e08002ab5890e0802005f360003608008a50c0cf4816c03e1b4003208002770092d8803c0800757006080826408099fb000548801c08000c708001911e1f81000603180c001e08000d30f9408800c6712e000200805ea50002e0802e080275500147c8006,
  0x8000f1085d0481020805413008fd0802acc6ec400500ba4b40048080ebdf0010fc80427883d8000a12228c003205dbf000180801091062a80802e0800b292c532c801a0800407768a1080460806df700dc4480560b56a80048080538f003a5880840842dc10003e0801e081bfe5000fa4802e0a327802481732d801c60801b31009ce4801a5329e80022080031d25bb348006080bfad0007988042320b2c00201b2f4400246889ac00060800b23b34230803c54ea58006a080010d093f6c8144080006b02a8c4810e68e4a0018208069a30002bc801809eecc01b60819d17000c40809c2dbbd800186084f80010080002b38afa880200800dcd016918803a22155c0006666d980014091aac70000108022080134f075f8480720802ba5001278849a,
]

theorem S0 : RSFrame.seg 52065223000000 52065223997854 0x410400000110500114000114100000414410014410104104000000110004010014514000504414404504514504514414514510515515515154515545505505555154555555155154555515545555155555554455554555555555555155555555555555555555545555555155555555555515555555545545555555555555555555554555555555555155555555555555555555545555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555154155555555555555555555555555555555545155555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065222991808 0x0 D0 7589 = true := by decide +kernel

theorem F : RSFrame.finOK 52065223000000 52065224000000 52065223997854 0x410400000110500114000114100000414410014410104104000000110004010014514000504414404504514504514414514510515515515154515545505505555154555555155154555515545555155555554455554555555555555155555555555555555555545555555155555555555515555555545545555555555555555555554555555555555155555555555555555555545555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555154155555555555555555555555555555555545155555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065223 * 1000000 ≤ n → n < 52065224 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065223000000 52065222991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065223 <= b) (hhi : b < 52065224) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065223 52065224 RSData.cov b hb hlo hhi
