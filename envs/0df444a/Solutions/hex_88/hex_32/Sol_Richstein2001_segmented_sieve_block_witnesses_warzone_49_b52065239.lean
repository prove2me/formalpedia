-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065239
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:42:54.401804+00:00
-- url     : https://prove2.me/submissions/dc325466-4cf8-4a4a-8bd1-8ce3b4026741

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065239. Every even n in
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
  0x801b5900334c802a024c7000544fd7c8003c0800641008170802813f2c0005004d7a001e40f07c80138b5b37800b62e02740070080566b02e7648018464ebc003608038b7012d80801e080babf00027c800805dafc001207d330001e08058b5003f44801608008cb003138803008021b50d3a28806e02b57c0028282ce4001a080f859001688801e0803173000af4802e08003f502a7b086ce08002c520f5c48024080281b007f2481b0564c4400a8019844001606f9f0000e02370400045c9e5c008608071db002f20804e080031d0a67fc8022080006d08001eb0d4281003c4fd59800f839da48003408055fd027a508018080411501b48080365e989c0042080128f0051f0801e8f9604002409b4a5d00000c800e100003b2dffd08040080010f01afd0803808003ad079300801098be6000600475e0001408000833cf578800c0800577005de09634,
  0x80118300856080d008003a10ae3c08066080017b032f9481080800859019b6c8096cf1038001e0800e352a75cc802c0f8f6c000a0800151016290812808014b100214080040907980050c10928013e63685c019886181400160459c00054080dc390013c8803008000a70288a8804408014991a8ab0802a080023b00e624801606ebb000180802033146d0080380ed5f000a84b8b40005a0b18a4000a0800233098a18806c08244930005a0806208165bf00064480f60e9870002e08016f70048e48048080006508003f102520d004844ca24006008000d3080010d3fc4750054059e4401dc080050300634c803a0803217002ca0802a01ea8c002a83ce6800140803c970028d0804e276a64005802a66c002c15a3cc029a1f6c180208626418006e3ae7340022a79b680096035d9c004808016af0013d480440b2cc4003a4069b00026,
  0x33a160005e08050ed013d6480020852a1d0000a0809a08008cb13d4e4802408c245900003c8078171f2400bc11a87400104fca1c008cbcf21c00d005361c0080080011b05dc14822e2128d80208201f78009c0800373790500809c087736f000078800c08004551b89d080120a02e400621616f80046056cdc002033dcf400820806c670003488080080377f0078088190048888000208d92fd000014803c05a94c0066048bb0001608db04004402ec64004e08018b90e024080a20801993000bec80f0080df850001ac800a09123eb00004880800802383003598808e92e5cc00e401ed5c00e6082e1db0002f8802ab06b9c00e822fc5c00500801e0100205480ba2eafe0001608fd2400661d81b800360806a6900f7d4800c0805047032244801e03b8f80044066a60002a08021c7048f9480fa0ea858011c,
  0x80017b17e404802a054528004884d008009e08009231a8d9c816e08190bb000710818a0faeb4003008001df00e574801408000ad080016702ed9d00b409257e30000148016a9fe6000426babdc000608004251372b0804408c84610000988088080082908e6c8829a08002390a2cfc809e080a535005678820e0800455009a2c80b6080088322b8c0803c345ff80046080009708001190657fd000c0801297004f1480380806b9f004264803c080538100280c8036074230000c0801d9503acd8802e287e2c00c045500400425bc308004a08001cf157d3c802a62245000301dfb700058081b4330001e0806613c2b4026c080a9eb0020cc81180340140230081152d003c3480c40800301004f2c806808041b7003adc807608002a501b0a880360800371646f8c800e08000df3b99608118019ad0024802bf600010063480003e0802419000ba480220806fe300bc40801408f66800280553080014,
  0x4f8a800360927547000024806c2d450c00500803cdf00106c801e08320030000e8803ca96600002a081b6eb001e7c809a0800727a492088060058248033c0864e730000c0806008008270ab48080062ce8e40008671504006c0801d9f00107c805406505c002e080003506baa8803e080094f008e248060157334003408010f1004344803c0804043015aa480300b4954004a080e6150010d88096083fdd3000484810603d8c001b2078cd400ba1c445800060d8cac002815381c001e0249f0004a08018fd094f04801c01a01c001208002bd00816080ae083806f0006fc853c08132410001848024080010108002b3022f9d00e408037ab00babc80420c10a80022080b80700027c809004e0240066080266f0016c880320804945009274800608018df12743880040801d39018bd080da8de59c008a03d8380028080033506db78800e68af2c007604f7100012,
  0x80b8eb0008f08018220be0001208010e70021d480400d82dc002c097065f00001c8034080365906570c80802df454004c080b39b0040d4803033780c00a21e84c000080f49d0009c07eb9800600802f4b001eb8801e08003fd20724480048ce6bc00a4083110b00052484029634d802f4d1a140005e0800b1b5cb2fc80d405968c00fc01c25c001c0800dbd01791c807213e5b800241afb800002080205f000b44805208001e7025e488006080089f0025448002080b3770042988094080753d00f9608096625c8c001208032e9063ff0800608000ef08001c90217ed004e558fa80006260fdc003601b0f0000808007eb0080208036080286701e47c825e0755f8005e38000034cc66c809c14355c00320a2760015c3f5848006a080151f19e24c80c8069cf402680802b3d011184800e0800db7104f088058337038004408032d10028a08064,
  0x153c7c003a080032908003a1009829000c0800083080023b226d7100020ad04400120e12a80094636420001a6e7e6c003a0800b6f00bc588084082afd90001b080e00800b8d003c70836c053a88007e08020ed00724c84c2080215f04fd48809a5480f40066080001720854880143e4cb000180803853005d8080428904c4000a202d28001216f2b40002080032901abc08054087ae8000c080033500be008016080042d0055bc801e0814ee50035b8802a0875289000084801e0c832800440800c2f026680803a02f10c0002084df2f0000e8803a080107300585c802a0f96c0005a099edc00a20d0a88006201bb74006a26f91000d810f200010403b4f8004e0809d270001b480d00800b470329c482640800191080022d022ecd01d40ea09c00e62e658000a00800013ce3c40c2700809bbd0004e080240838a1f000078801223ce740002080008b08001610382710030,
  0x80233501d6c081d854e43002dc0801fb5006d98807e04e7bc006e08000c5062780802a43e34c0054080a1110004f4801c5bef84002095bc4c000aa2af680008b2a0f8001606d0a4005a0806c310015d8806808052150312288060088f5370000f88012c951d400840800f4d0328c4802206b388000208001fd0ff5b48070175e0c0062614ae000fa25fa9402a00815c7d001b84801a0800b510030088430080230b03ee6880320803c0d00544c8064080003d08000d3c76e9d00020800c31012388801242601c004608007e103f318811608000b556153c8034080002f0800137441115008a5260b000900b41b000080b7ca0001808f83000be08005513cec1c802c080029302a4ac801e08069430093a0806a2320a4001a01db78001811a3580012081aff50000bc803c257884001c08004bd017124802608026b3033ed8804c03e730000e598c0c000c,
  0x801bd1013c34804c05c9ac00840d8d74000808006d903b5cc80360805615027430804203d3e400220800047080025711ef9900141349e0020a085032100003480d0cca22400840802d3b000bc4800e01f4d8025808000a7080013d0267b902d60804d9b000c4c81da080031d064568805e4552ec002a060df80030080094914b21880240800551105c00801e080017f0512c480066056b800140236b0003a15f0b4003c080222503bae4800c01e15c001202b428000808039ef00525880280b4e88004a0336d4000a0800053080007f2630a100060833eab000564808a08f640008408001c9109c0880200acca800120333c4004608000b5068cb88018be02d8005a080022d477e04809608245c50000d88072080786d000444801a912d60000608007790093bc800a0801139020d0080720800067659c64833c021bdc0008ab7304005208001911197f0817c2256f8009c,
  0x80026b153af4800a080013315e34080480199b0009e0256c4002a0747200012073574000a08067c1008208804208ebe4000e74c198021c0747100316994c2c028a08000c702e9908016080158f03aaac801e08002e3258ac880022e8e14000a082fb00024080149f014b38805c01cd90001e0800a6717951c809402292c00a2080042d0070f8805c081646b0002f0802823d36000322a94f400280edfcc004e08113db000870812e064ea400fa08001fd080035901218100440800377008ae880ca081a73700009c82ea93fb50001e3586f4002484f7ac0042080050b007a0882f20800ef9002514810a080124100c710806408549490000788002c349cc003a080f8ff0002d0803c0e90e800320802e79000b548046188c8800181b8f58003c1cb840002442f01800840cf87000800865057000190801c5285b80086,
  0x699b80004080004f0800449041e8100060ae2dc00020800dbd10ced0808e0807091000eac80500801f39000e2c810e080169f01b44880520803db50530948018034e240078080b30900a20c80601b6dd4007202cbb0023c08001a5810f88811a0804db300f31480280800a5775ad1c804e08361d5000078802cb2ccc000040894d47000048805403da70009c0805b0f00eef8815e075e0c0112470718002002cf48002408003df01f8b0803c0831a750007a880ac08cc20b000060802a080119b00474c801a080120d0032c8800a3c7fbc000208001b100a480806408000df080058f0213a9001277694c001424546400be0800b5d00447085480802921085d20803418e538002c080349d0016608160080009501e5a0803003a380001a083901100065c800614b54000220804b3100123c8038080138b07b214800c0801a35148bbc805a0800779004fc080240810e49000f88807c0853995000180803c108738001a,
  0x80642b00146083b80803ff1016ad08008076b2000880336f000502e4950004208059ed00114480a2021898022e94375c001e0802ff50050f080041a26980060100001f1f38a8800811cb48005e1bd1ac00264cf0900004054b880012031fd4003ea28cd8001219b50c00160de9780038039c3800b202163c00480803feb0003848078a55b2c008608004c10078f88178080d1c3002058804a321b74001c080258103ec1c815e08213010007608082080030502fe74807853f3dc001e1219b0000c083ed290000a88012038cf4004e03c43801c21800007b7e79c801433b1ac00360ee300007208038e304664c82fe08d4e000182d15f000060801acf001e2480560555c8000c03a3a0003005bcc00066040b0401e05c681c024601af48003a08008ad006bf48056,
  0x20c0c00fa083187d0001388078784cf800fe08338770001c4803608a5329000020814208469c008c082c9b900007c80040800b1500a9a48048023154001808058f901955480320852e4700006880360805ba3003b0c804208037f1001bc8807208005117896bc803408008ef00cc24800c16d7540014080080f0023448012030fe8000c0800335005260880408ebb8002e0800c8300bd9c805029f11c002808008c3006054802008000fb02f614801c04950c006808004ff1551c4804e080023901cf8880b208016550c6cb480080800c91063c748010a5b394004e0800065156708801e0af56c001208000bf0270d8804e136c14004a080a2f7000638804e0616ac007608008bd00a0e080141819a800f4083ce27000210801e01e41400604f97ac0018081ae2700026480240805cdd001df4800c05baf401221b238000461000071074cac801416051c007c080191b1b618c813a,
  0x817bd900249080120821bb3000f0c8066080217d00078081040801565001ec88262088d0b90000b4801e08142a9000348802a05fcac00060801a23005ef8807e0800ffb1f5ffc800e0f0d00000408005e7080062f006a39018c08001a3013da0801e0807c490001d4811a0280500018bee840006e03eee4006024502c00582e632c02f40801ba7003d5c8042080002909f8588026112edc00662edab000120551d4000c1866a4002a05aee0009c085a7e7000188812c12efb002440db7c8003208004e100bffc80cc08012530304f48118080565f00207c80aa080020903fd88804608023ef04c17c802a52d6e80032080183500a8648006ccb7f800dc08000b3080050b0443410020b0da000012065b6c007c7f44e4009c0ef7cc006e0804b85011350819c731d7801fa0801cb503f2ec805208068ef00870080120c4d0401560802eeb00de30809e0d39e40024,
  0x8004a91444148032084638000608004c1191ca4805e08001eb139b0080200226400022133b2400c00800355c80e74800e093129300002082380800013145950803e463c34026808003d7034b84804401a17402e60800607411450800808027e3006440807201d084003a0805213007c3880080f6b38000a04a0f4000c04437c001e080038b2e0b308086080524b000e8c801208005b32674c0800608049d30011a481380803d21001cfc801e0801a2d006928804e082f77f00020c802ece09700012212fc4007e080f9a900081080422f796c005a0800b4700baa881340804d0500365081b6b9d8cc009a08005ab002bb08018080044f036a80802408619b10000a880540f3b7000600862c11000030802c05e2f80004080819d0060f080420725f400507790e401383f889c00280800665584b5c800201f598000a20afb4003e743c08000438cc7000c0,
  0x2238640028080299b04aa24801408011c5004a7480361719580130020dd80020080436900e5d8800c0800a855daaf0802a2f30240058082703100069c80560809b45000520800c0803db5002198838e08001fd059c7c80260801ead01a3208046080017fa3145480020810c69003e30801608318e50001bc809e19bdd8003a0578f40018227ba400246818f4001a0805e2d0005a8801808042c5028c18804808000d3015338806408006c5061bc080cc080758b013788826a0800d211784c48092082d6290001d080880800a3d007fe080721baf8c012c09478b100000c800e030ba80034022620002446192800a8096d08001a080276b01f33480723d29b000b80811501000e40814cb42e28004e149e640052022338005408015410a05c08068080631d00be1080840811ea300347880100800e8f37cf088030080642100739880ce0805a0100485c8012080121f3d7578802a0800335006de48094,
  0x812f3100012c81a4080009d023dfc820008000bf02754480a0080cd49000fe48168080050b04ecfc805608061e100a66082ee44277400340280140020080036d02dd4c802e08041650039c080180807ea700d410801208000fb03ac1480680304b40006517430001622713c000c273cb400320818d31000728803008013691393e880880801d09003d08800e04831c012406fdbc03b04271bc0204072094005e080010f047910800608000d34a9f4c80440808321004f94800a08000ad018e88800c081023b0058b0802402cda800860803f3b0211f48004873e34001a13b9a0007e08008bf064dd480700800c9118edb4803e0bddd800946eefe00134080042dccedb88058080632f000a98802c0803bb704a11080a602a1ec00360ca5d8006e080235900293c808e087176500018081460832be7000104816c08a36c0266080031d02baf08130093150003076a0700032,
  0xd45940234081bec30007c4810e09ee8d9000008801c0f5a90000608000f1052b24802408000c71b744c802426d57c001e0c29e8001808011a50881b880421b59f400120801b05170880808408097c300151880480809f7300283880020800a7f357874801cbe752c000808067130010f4800cb1d40c00241a5ce400ae08004a3024aa08024154628000c14168001a20802c87000bdc807e0800503a97c40870412d47801ba0801a2f0099e4800c080011b080018509b4cd001a0800a1300539880180a03833000008806a0802b27015d748090026664002607cd68000c081b685000130802208054f700f06c800e08e19490000108034098898001422ff00000a01e624001a0800b0306704880583b1138001408008c3016d20809cd99228006008001075e2ab8800a080052700891c800c080f373001f8c800c3a4a3c006c0812d5100035480300805dc7011e2c808c081172f00035c8118,
  0x3f668009607a81c00540800551002c148034080000d12e1fc803208001c1080051b007f5900540805e2700c3b0801e0bb9b610000048024080090515548c80a0080025f008d5480b6083ed5b000100808ad0028c0046080669b002ee0801e08002f5498aa4800808001e70123ec802e82c9c800600809d27001608827808df28006a3321540020080004303df0480ea98bf6000d6084b72d0000cc84b20598d000046009d8001408086d700aa60800608509950001048034080016f085a4c806603ebe000265c9b9c004e08001f7011a08803c08001e707864080c004d740004c080004303fc18800c08001cd00fe10803e06bdc4000a5aa08000a20805567008ed4803c08014b701c26c800604738800260b96d400160800427024540807a01f72400120800b51123928802a08002230abc1c806008094e1000784802a08693eb00014080ea080012501e434806408057ef01a724836e01f9e8022e,
  0x800dd35a92ac800e75a08800842f10d0003a08004cd03bb748002080085f04f6b8801c081177f0007e080a80c2010002a080552700c534806e54f2200084b7e158029a1ec97c016c0802a8b0702fc803001a7b4001e21b910004208051790085a48174080fd85003e948026080898100ede880520800067024504800e08006fb002a28806c08074dd013a20803008001fd01ec808016081685b001164801408642c0016d8ba000044023e18004c14736000383ec53000060808ce900058c8066073288000a080ce990016d4818c0800137080065500cc6d05cc080c365000a9c803c8e3fcc00060802bf30238308016089626b00003c8018080bd590010bc808040d114001c44997c00aa086263b000028801e0801273002ef4802808000d3d1f0c48036025dd0003c08008ef0644e8801a080a85f000a3c80a803643c00460802849059478801e080309101f7f4800c08000fb026994800e,
  0x23f508003808146f50000f88088094ae8000e7d27fc00280817b850002c480380801ebb000ba48028080015102835c807adbd2680120083c8bd0001188136080144d00e04c80860800095057b0080240803119005bb8803a08019cf1e165c803215f260040c080025f0187c8818c2195d000620802947000cac800a0eb248006608cc0e900003c811a08ede7b000018800689cc1c0092080962f001918808a081bd1b00140c804eaab748000a0800cf7075d8c800e6b5d1800040dac40003c100002f0b5a888038080357d0006c8813012b3880032093f74019e0800a7f166498804c0801ec1001bc0816a03b20402ce080260f001230803208006170e422c805e0800e711b95708020080013708001b71002110004080666100a1e8800646275c002408005cf0d517480720801ff30582908006080795d003264808c02c3e40036092c8d7000020800a087396d000024806e91b410005a08000710628b481e4,
  0x800bdd10e798801e1ff35c000e080a5e30019c08052567444009050286c00260809af3000650805802fd0005160823cf90001bc80381326c4000a4e05d00048080004308000c7038f4101080806a37013110801294e8f4007a8ef4f8003608013ff00b92c8072100015d017d88804e0983e3900001480be08037f100d1108018b94f000038081191b003f70806c0800b6f0fe2d8801e27bd7c001008028db00d44c80189cd83c0096080009d02e80080de0805083000e4c800808091270054ac801e0800e5900a0588006080df2b00025480180802f4500325c807877efb4001e82bbb0000408001d3019548816a08347b70003648352080038b080074f00471103b404aa7800063e09ac000e0804fb700068080600371c000220800071182afc809c51791400143bdb2c002a037ac800120800bdd005b1c800a084364900009080060807993013ddc8050ccbfa40054080061f00cf648172,
  0x10f490003608000bf080024109ec2d0016080038b006a688018080127d00256880720800d01047c04801a08006a100467080122dca4c00480800653080074500352d000a024bb8003c176130002408000bf08000e505d4f9003c08000672e81508080080c1bd00383081f0041c100140031910005808011050621c080600324000048055b90006208009d900a8c4804c76abd401340804297000ac481a20a75f800300ad418003e080031d004e5c8082080085f0085988008080661d018758807208020ed00aa6c801c0800b9b61a5448018295d1c015208002e301fd08811e08006a10307bc805a08007bb005a188032ba32fc003c080499700758c80180805471003104802e25c89000b60804e2b0014b481620800025080015d0c16010136081bcad000504801e0357d8002c01c900005e06aa4c009e08019fd00e0d880e4080add10002c081bc01c168012073769800345ea5e0003c0817d490001f88048,
  0x890e290000c8802a08098810003048024080033d02fd4480460803b7b0010808042080d2bf0008c48032080040f00bfd8805a04933c0042080730d015c20803a03dc740036200280004808088cf001a708032081d7470004fc80fa08027550006a88012332db400020819e2f0023908042786f7c001e08001c929d83080521aa774015c080002f0bbddc83660807bb300c558806214c324000c1999ac00b208002b300568880e0080f8e70005d8801616f7ac007e080363100276081bc0f29e800bc0800107080021d0c4ff1004208006b9004784806a0808e1f001b1880b4080042d1e14d0809208005d50f503c8012090ea1b0000388006080351d030cbc80180800c77001b5c8046665460004a08006550292f480820806c35000768805a080150b00b3ac817c2c165c02b808cad40046080005308000c70860a1005a9dc46400b4d82e140176087bf801000800b9300292881a090d9d800ae08172b7001eac8006,
  0x11a9700064208a580108080163301a9b8800c0495c000200800409003a00803c7fc5f80010080036d02e3c880c82d5eb801bc9ca160003c0801a7b007ec8801c080261501e69080b6197e24003c08020e30062b480a6958c80000293c9ac00220c9e58007208001190533dc81f808008c33822e4800208002c50072208010b2fd4001b0080008b0e66a080c008016b5001b608060080120d0097e08032d309b4008a080269b019c2880240197e0004e01c32402620818569000180803c0800a2125b3a88026080105100cc748064080007f0800097887fad01ca080095903faa0802408123cb003998801c2aa4a0003008004eb7b0480803e080041b008dd480641802ac004e080008908001e70f32a1000208022b70b5804806c08030c7001b1c800a0800529015090836e4919e400a2040c900084081251d001678808202334c01aa0802c410541b08164b1ab58005ebe2ce40002,
  0x80dd2300021c802c0804cfd0040f4842a080ddbf004b0080440812c1d0007d8800a0800b6f00ae3c8036b49e58003008011c329d58880b47d91f0005c081d75f0000988024080139f0361908078c2b0c00016080ae6b0022ec800808050ef000524807008000b5080030101505500c2092355300002081e40801f9d1641d881bc0617a0002601ea64000c08000e508a83c804c12ab0c000e4cf2c80010612288005008003fd00600880b808006d9052f3880960811731001d04803008000b308000e90369fd00021855e8000c9266b00030080065b0052108198d53d6000540800445649fa8801c094b00000cb8be28015820fb5800420803821003cec8036b5c2380010080035b007578805008000c702aef8804c08000a30800373020491005408a52800aa0800c8904b9f481480805789018c9c808068d7c4048a080baa1000210801230762c00120197b800840800be9866a00804408006838b9d788024,
  0x8000e5090760c05a0802c8100839c809a0806673013428823a08001c11e93b480c2028fc003fa08009a3018984805006034c0036080033b008a40804c0368580110040b080066080626502002480b20803379021df880020809acf006e248004cefb2c001a0800209080042700beb9002808006850040f880180943dc1000018802c080b6a5009dc0801e0807163003d9480300827bdb00024480340800b030886a4802608046810039d080caac293c0048a7c514015e29bc90014a314ce40022080023339f9d880424f448400ba0804d6b000b40805a0c6264000e04ac5003429609dc003403be5c00120800a9301ce6080060a0467300000c80c622ae680012747d2c003602a6d80008408028001e080245f010c6c80060809f5300aae080100d38c000900804d510010208042236e44006206b848006c9aee800064080a86d0043f8812e05f5f40058,
  0x2f0d805be2e590400540822237000554806a08006fd0bca00805a1a16cc0084732684003207f8a0000a5a01a40066080002908000a733ff0100804e8e00001e228ecc001c08004eb00b6c480364d06a000a8080009d5fefb080a80800305043c80802c6722780010063e28002c0821e45000110800a5b5534002008026c3001fe48064080043f02046c80b40c43140050080010f08005db023055008a0800d8d003bc88100080018508001cd0095e901440802b99002910858812996000a40283b8000a0c6b04000c0451bc004a06fb68008408001e700a69080a208005a700c17c801c03537c0048080f0ad00084c801203a020000e0813c150000bc8042080c8ed005000801e0800053031934801808012b900158c803a255420006c0858c2b000258805c07a5f000960ccecc002408001af0114dc805a0800e7501c528800a172e0c00020292700018,
  0x5c2f14007e08011ef0899b880a8081fbeb0001f880180809f2f005478804e0800ffb00245480c008000e3080017507e1a500800af6cc0012080370301fca8800c08112f9000190802268b6ec007e084b58d0002d080f808008ef006140805a01b4c4004008016d30a470c8006945f00001e080201114b77c801e05b1b8000c0807fed0006908036080180705a324810a73523000b8080624b0130808102080097106608480060804bb5000330802408039dd0009a88044030860004e080035901e104804e769bc8004208006170d4f14847a33d790002813a6a0002c0801127034e58802e9b9a9c00cc460d94004408001990689a480940817b9300030c801808005b303243c803c105bc40018080015b66f00c8144081b3e900054c80022276c000360800709012104801608129fb00421880080800c253662d8801e080783500115c8078081929d000de480420a9ecdb00000880960800c9558aca480be3acbc000a4,
  0x809275002bc880260fb98c001e039fd0002ac281740048080091d00695c801c0c9ad4006e70eb7800660ad474000408000c50202bc80aa099a44d00001080220407ac02ee7d67f000d808199d5000de080600801387001aa0801a4e9b5c003608002ab020680801e47501c001e53f7b800120800071080068303692d0016080049d00e5088074080040f00cdf08034080020b01fde88020080178d00b4b8804c1000233009510800e786d640076081eebd00022880ce0804e5f03348480fc08007b500260c811a7238c0029e14408400ba0da910009801f72002ec0b4d38000e0eafa4008208099310003a880020ffd7c00121189c0000a09174c00c6bf9820007210911c002c1a89240016720768001e0846e370001a4808c0800eed015e8c826a0200b00066080a41d009d94800a31a3d00008984be0002e,
  0x80061121fb0480565e29b800ac081d43d001950805c0811b81004288815a01f9bc0024080008908002410f7f5d002c13f87c003c070b14000c08006fbadb204804608003290eddc8806e0d8a54002a0803607038cd882261c491c0012aabab800080801c2700333880460804e0b004aac802c01ce14020e08819170000a8828408008bf0234d080d0080def10002d08014080443b0181788016041d3c00f20a30d80036d9a5b401a412020c002e8c65f8004e08001cf033c6c80440801e01000974801e04ba780040080041b29e8d880960801505005b14808c26cca40054082aea500034c806a080028701c848801808002dd1f35788066080052907748480c8594f3400ee080033d09dfe080981482500154083525b00007880180c2058003808028510013888064076f2000c20cd4a2500000480e208008710cdb1880d40811173000fd080c4085779900019882d6bc4c840012,
  0x804c0016408000a708002cf0384b9012a02be24006c08078ad010a7c8008080020902a1dc804c08000f102049c8032429a4000420ba7ac001208005bf00b0f8824a18429c01820816589002f80812a0800f5900854480200800313004f4c809a0811e3d0001f8804a06b35c000a040e30003802e8a0008808002511772d0803e0800115010b5c801008080ff0034148014d0a02c00a2100007105d6388022c7fe3c004a08008e9005710800a0354840020b4b39c02f208000c712fe8880740800ef90101308052235374008a263ec801ce02ab64001e08004a98f7900801208015c10f585c800208003d1075e98806c080000d186a00801204b4cc000c03c58c00c60824dc3001088805228c65c00bc0802d07009154809608054610002b080220800283022494807452b22c000450310c005c07e55c006408003ad00417c80720804b6d0008588092080107b01b2d481c0,
  0x37f380122080024b51888482fe4131d8015c3ec46001aa0ba35400c22325680010111e88002408045d9006ea0800204e26c0006a2d0700052cd169401222737d8002a0331f400d0047ff4000e080067f016bf880100832f3900016880204463d800103c2178001ed9ae5c009808005fb00382c800c0e40c40046080009d06eaa8800208003297b784c804e080098f002a88809c08ca100042080127109d1ec803a08021b5002928806208114eb004844821c08018071961e480120809ba10027e881e015408800ba8cc30c010205972001fe0803e11050d6481f25627000048d70c500058080016fd0f5c08036cf48b40074080dae70013c480160802659006b40800601ca04000c0800425006c848018089208f0000248036407580002408001f3010d2880061188fc0066089520001e0800a3d43935c8132,
  0x25bdb0027e19c51c00b20804ab10038d080aa08b0e4000c083e0d100026c806608014cb0988d8804c24dc80002051c34000180800dd30121908046080b1f50046bc80740806d93000794817a0800cf14a58388072046bc401f608073c90002288032535574000a9bf2e000082b68100042080e6e9000a248016080017b015ea0801e08008ef024dec806c08019310016148072085758006e081126100089c80460800be1005f4080746fa9a8002e08003a100c26480f6080b041000e10823a1cb7a403000b336400b00800c0b004d84803c0b0534001c21d80c00080800c5f03f9448036080211300e7d0809a0813c250003cc805c765e6c00580800083c6abb481440660cc002a08005f314152880080e8448004208199ff001afc805a089bf0003c51aa080024376e70000605f974001e0801607138aa88054127a6000222a6a2c0042,
  0x80006d128ca082b808037ab018c30803205ce94002808047b1005bbc806e2d09e0000454efb80002601e2c0004094c7f700000c80120c178800568b9b8c004208008bf01d8e8803c0589c000181ec6d00052080003b8d0e64801e080006504dfd0802c0774280018afaba8003cdb69500036080242905ec4c807e080929900f728803c08015d701511080520607d4001408000491bfddc83420800185258400803008a0ddb0000208024080819d01596880d808193e70007b8803608046b1002494801640eb10003c0800355008a48805c05392000940800679040218805c0800fd133b200801c080e29d0034f8805c080ffa900067081d40821a79000b68819008020b900e178804e0808641000ccc80181db50c000605db70004a39bccc000c0800a99256574806c08001151985148082035898002a046d94005a080098f002e20803c08002bd00c43880ba0644c400a2,
  0x80c97d0018fc800209c7d0004c080089f0112388018081a66b001938800808002e36ba628801008108c1000a388006651204007241a8b8024801a8e8008208022ed003864802001eee4002e08004d518e778808093db38001608021fb0007448012cbe6c800681565d8000c9951a000400801a2f01d3a0801a35eb640022086bbe700004880c20802e0309443c835208045c70045c0803c42df9800b60db274001e01a8a0034c08076f10008b8800c15a59000a4084d551000038806408019db0a5f6080722277b40032327748001e17a9f401d2083f5b30004c880241952d0000e7d0b6400120821c0b0012108016449a84004a08000e3023e70800c0812701001748803a39eba400180bc70c00068993b8005406a200001e08001fd020124803208008f50611e080520800e2f0ae444833c3e9d0c002067b38c02f2,
  0x81374d00025080a20546ec00904f89dc000a08051df00d128800c02a8a000f008002d7518c4081740493f8012008001d30258788168080002b07a9b8807808004e1186348841408013810cd77080380828d630001408048080008908000fb1159f100060801ab1000afc8066082b50d0000c880041a58f0001226e5cc004e040bf000320800287307c1c80580803a67000da4801443c24c0072123970001e080121d00276480420516b000cc0800f074b6218833a0697a40032044bc00018082d6fb000070800a03f5640006080029523d5d08054087978000808e74630000288066080121f1f65a4815a08000c501d058841c08000e3055a0080300800bcf004ea080180806661020d7080520801ddb00084c805417eb6c000e080052f2073288010084126f0000a8807a08000b308005bf01507d000a03f66000080800115080013700cef1001834be60007630c12c004809461050000248030109cbc0048,
  0x8b7640002080083f373c00800a0801d2100102c805a0a4f8800201ebc7800160e763c00360800c25002e20806e084c0b10000ac801e08008c31501d8801004960800600cb4a801160ae63400660800175052b7080c049c6f000e4080059901b238812c08024af01f6d084aa911e9c00ae06e6600034080247f001248803cbbb84000783f8310000e041cec002e7b9288002a396c54008a081e9df0000f0802a0aae140002084b94f000038802201bd2c001808001e702759480240842ad900014480cc03e0c4004809280c500000c801808008dd88cc2c8024392db4007808003fda5f63c80ae0f8730001408000d31f4cc88016080365300047480c80800329024e1480a8080acaf000f3480c0078a3c006404fefc003e7013c8000a0800dfd0014ac80480b83ec001e080273702cd18801a08005d5c069bc80280842c400f2,
  0x76b0c00840801e250112d4801e08043330236a080120825e850003e480060986d00032085631d000034803408468cd00030c80140800683045fc480760802593002910862603af3c001c08304390000b48054080238300438c80b003ab4c008e321be8000c865c5000ce08001c9080055d00d805000a0c102000020f8564005808002777e4d34803603a14001b2082a2350009bc808408000c7080015103b09d00304a4f2c0016080025f3a01888020092a3800660800d8100119c801e08005c9012500802e0879240012080018518cd8080aa0803a1f013ce4801008004c71bf8ac8050085607d0002cc802e081a55b00069086f6080118d03fabc80140800b5d002f14801c289344005c080152900421c8016080b6390013e0803c02dc78001e4ce39c0062071698004804d10800043854d001fe082ff930002c4807e083d5530001c8801a0812eed0002bc800c0801ae301d854802a088007d0000e8809a,
  0x802653004814800a296ca00012080005915140480480a0a58100000c801a04c4d8036a0813c910002dc80200b77ac027035fdac01c8115fc40022023790001805d300003c08b4c470000188044722e00001808049970461b0809c080477d012ef880b85856180024080065b1c07a0805408009a9003c188012080040f69ed3c801e0811be7003378800c08000ef038c40806208009f5034b2c806c2878b400be0840a8005a0be4c400081d1b24000c0801c13019eec80480801d5d00680c81182ec88400da080052704f9488414080097700431081f808030850020c0807008041cb00852080302ab400015e0801cb700302c800608280d30007b8805a0800a670017b4801008349a50000b480140802b3d0006a4800a0d8c480014575800000408004cd01e2e880d203543c001203e19000e60800c73001544804208001c92a20e080100800e2700da4080420800ce32f4054800c,
  0x3f76800240841b3d0000608078086c7003c8080eef1001460824608002e300d3ac804c756624002a080097721b868800887417800040814b85000150800e0806b2300182c8004138f9c002603b560001cc97218002a0800841815c0480669b1948002608000c134943c801c08000ad08002a110de750066080055d0070f8801e3b838c0066080f6dd00051080a808058ab00942080122a0ad401f40770d4001e0804c4b00bc78802208187af0001ec8008080013d04b974804004aacc00c208004694caec081ec0800a6f10925884ea0800a1377b3148018080059f0110ac80060554b800963be71c002c0808a0b00e0bc80282c7fb4001e080028310c158800c08081a700c51080180807a0f003180803e08009050031248030080028703421c803417ee540098080a585001804809608038d50010a0806c08000a701f0b880540801733011d2080c40800c11006018800208029c3001a84804823b3b400a8,
  0x559d20012439754800120ff8c4001e08004070141788026490ffc006608002e728a62080464702a4002664ab1800360372f400b208004bd4888c8800808010f3010e288012080441700d114800c08072fd001b448012330a78005e0c87cc002008eaa4001c444d4400300803b3900a974803c08004eb003264800203dfa80046677904003e08001d302f1b0800a02ff04009028b00c00320801b2506d19880e8080280300d188818e0801ec700ec1485b6080083300fb4080b6037fcc00b201dd3001707b14f000180802d9d003b20802e080a72d006924800267ef80000408000e3080035b02482900183effe8001e129f5400420800a8b0fcb58805a08187b7000cfc803c08001a30113c48054166fec00200c84ec0016819ee80026080f1ed000a6480460813caf0020d0811c080008b4ca8e8823a0808c1d00127c814463fe14000a,
  0x1ad98003425b660009808036bb01baf082d0c45e900292b32b6c020c080823f014e048072080010f080028304da51002a080562f00ff1480960801ab1055730801c080ef9b0015a880ce0800a6f0b096c8018038b2400fa01c0c800f033ee6800066a68fc000608097b7001e00800e0800a2191840c801c0800593003dbc802a4065180030080010f017da8801e5abd0c003808212a1000374809c0800bf5032be4802e080022d36e1d883f208043b5008ee4802204d4f0007208001333c2934809820bc64020a0a47e800489c8818006008000e9059a38804e85bbfc002a1d25b8012a01c91400180863dc001210000355c1480802c080138b000cc8807808084830002988006080135700cfbc80d009030c00ba08009fd018a9880300520c80012080044900a8fc806297b1d000280810dff000180802423f56800260d8a1c04a20805bfd0005b88284,
  0x457df4001a08001c90400f082f2bc022c004a166298001008caaef000048801e2ac8ac00148de92c049e028ca8001608002810852cc8012080090506c7c8801208459c10001ec801a446210009a080229d013a64800e080026b08002f50068c10034114828007e080068505445c803c08004930070448044080dfd5000914804c080688700168c8054080086900539480cc08012b5058734801e08db9cb00001880500f0b48001c0817fdd002850803c08013ed00fac8805408140990017d080123a581c00420800097017c8880360302c4007e0800139629f40806e080170f1f9e5c80a60800f531657f8802418795000a20cbed4004e08067e50004b08014080bbdb0005c88066250054002e08169cf0029a0801a08009a9002c3c8006080007f0d7d208048080783d0021d08078080d5c10005e0801c08008c30066a88012080038f0619148092d03ca0006408af62b00001880360d38cc002c292fcc0006,
  0x6135d4000a08aa1b5000060807e09afcab00000c801a2772100072062ddc002a35f8b800400800b9302ce0880060edd140068180ea4003008050930003a48030adf85400120ce0a800222c1ad40056080010101932880420800c3100482c807276f220010827f6d001140803925028b288142a7196c000808041bf000e54808e08000b30146b880b6080013984d2c483a808005d1053f74802e0341a0000601d13c0032080933b0001908094080341902c6e8802a0801229065acc81ec08009d9002e44800608009710a36508038551960002422fcb80012902344006a08003ad012ae082300801c27000980800603622c004051954c003808ca1e100001480949410f400c20e2628000a08004eb003234800608056710161588014ca97f0002a028ec4003a0677b80002080058f00418c800a08992b10000f08036dbe10c0090,
  0x42d54004e09a5c8006c08018fd0eeac0800408018550009a880808a6608004e038d4c0030d3cdec0028042ec4000e0800655010cf0801c080031d1d13488032080dc75000b2c802a1537a0001e08080e100ca7c80e80710f4012c045c84000e03406000160801369000b7c803c406f8c0032233d68002a08033b90012bc80e40808ac10003ac81de080279b00ee8081560242ac002c084711f000194816c0516cc0014080075502350c8018080011908003c703eaa500b20800059080074f02ed8901f80807ced011bc8802c3524e000be08001b7080036d01260d00980800e1d1622cc801e01ce080094080005906ea90806602e464000c13c8fc004411aa1c0018086bc4001804b734000c08055670009ec809a065118000e0c21a0b00000480400811d530007a480600293f401ce083104b00078082dc0800dab00a608808a343e240002080134306bc30801e,
  0x80021d080048b01a64501ba081825300036080260800e210169f4800c7382840046080146b0035d08048b240a00080089683b00002080dc42d6680132080042736f8c48002020440000c080033b60f898801c080137b000c30805a08a9d4b00003c800e080041b7f02a0806008030fb001220833408001c10800599014a79002007233800f0080394d0056f8804819c528007208005cb2fbb1482fe0800e1d005a4880180800097417858807e055d640014080006108001390298fd001c0800f5900d8b48002097c2800060801d0904e1c4801e0800989001810802808002097092c08012080170902334c80aa8d276800a008018ad0de1688084080082924a68080e4080166d0cfbb88032b0707c0070080005307fddc828808034970009548294080348b007074803e0e6b40001e08010e7002a1c8030496db4002e082d280144080881b000840802a0800bfb00210c80020dcec8002a085079100028480602e0694008408040310023d4800c,
  0x8d1a59000040800601b904001601afe8005a1da2c4000613c278002a0801d95011f94802c2c911400ee160a4000560477bc005e080204d00f288807a45085400ee0800683143b6880a808000290bf29880261e96f40304080016f0fd41c80fc029d3c00380804d1b0091848042080055d2848188036109d8c000401ffbc004208002f504500080140cd778004821333800de05dc94000608002e7044c80801e080093534b3ec807208309290000e0802e435e1c03748f48d4002a01dba8001c08af6f3000090800c080cfd1004ed88062080ded100034c80160cd218004e0c73a401680726e400f6080821f001e90806608008f900c9cc80124baec000140a9d68f000008800602e88c003a34d1d80038046388001604cf2c01b6080ac27000270815e0803199000cf4804008922ff0000848074057b9c000c,
  0x802cff06a298802201dae4001a0832abf00005080840805c4701d048808208005fb004fbc805a080222501d910833e08023bf07159c80300800067080013912d52d001827307400120800ddb00bf20805807daf0003208001153bde2c8012085f4f5000148806004a548000408004633920a080ba082f65d0000e480122f25180062208eec0028230a3c014a080d2890001e0836e080074b0109fc801008017270bf82c804408016e1000a94800a026238001208848ab00003c802c0800aa900babc809408007790beac48032b662c00042084749d0001c4800c080033506bd64801e39096800521b9c24006c0800ed50014dc800801e1fc005e08004c1408720807a08021a1001814807eac98b0036a081f6750001ec80b00802f050712dc81680289c4008a0928b800100800acfc5662880420800fef10278c800c0c2454006e83f48000e8081c7ef0005d081160800a6f00b3cc805208060d901e3608050,
  0x7baabc001c0800a57004bb4803e30aad800780a462b1000008802a080151100382481181ab4ac01fe0801e0707330880142627e0018408042f100037881ce35c4b4010208080d700448881c295ee3c018c0801697004bfc80060bba10001a1bacc4004808040a30241f4801209a768007608e1d7b000024801a3a47c800542ec5e00042afc514000608025f7008a708058031da0002c0424580016617afc000807a9740028066bdc000207ac48004e08000d3019a0c806c081fe3d00017c81e40804963000a5c823a5e9308000e025eec00489bc8b4004e12ecc00018acb37000120817267000244802a03fd48003c08003ad0111e0800a068d3c001403191c001632cbf80018074a78001808001b708003b901e37900ec080020913b380804808044530178908054025c2800589fa0680008,
  0x80089bb6eb08807cbe6cb000ce02d26c00b808004d5156b1c816e080041902677881ca3d896400703101dc001214b6b00014be5f38001808004a39707f880d0019c0800980805957003e18805202b404009e71210801144e784001f608007c90be80c800e1c82f8005a0800dd30013ac805e159648002c0fbad0002808056d500a0208074080766f000bf8800a08000831d2d1c807e198cd8007e08017bf22374c803608001f708ea4080c6086eb5500005480060b9928003e2dfc1c00c60800e2101bf20811e1295f4026c0832d550002fc833a68e3680014080004f3d65d08142a0e624009e086444d00005080167adb1c006008004b103387c80144f05f4002a4eb7b800223efe8c00500801e170011b4800a08170ef000f9080360858cc7000054800208016c3009e2080c6077b34004602c298000c0800065198b108002,
  0x8000fb020d7c80160807a69000a3880741dcfe0005e08007d308439c8008375f1c017808390d30000e4800c0f6b1c0012080012508001a50c1e19000c08006ad0040b080440208a80022395b7404e00805fe300b07c80140802ce1000d34800a080025908005110138a90014080e5670006e0803008038cf006800802abd859400220367f800420805d190105548020b17924002408056e7000b3c803606fbb000420802e33002ffc800c0806cc700170c806c55d99c01621dd208001608500810000cc815e135670013008011c30124b0804209ea76500000c80548a86f400fe080247d00e3c88076064bcc006802f714002e0800029816e1080c2063e74004c080033db080ec802608011f50d6e888028080385303e028800208006d9003dcc8082080015d0fdc50815c1466880218a8b468006008005ab0180888040083c7e5000408806e174f04002e080091d01df10800c0291d80008,
  0x87e0a0007201ea740038088d52d0000d4803c06c1ac000608244250002a8800a0800eed0012fc802008055b70016f4801208150a3000b908018080080f54b860802e08002e702178cc09808005db18f4dc81140b87b402b20389380130080052f007d58806608011f50d406480bc03a1fc001e65f07800163128dc00180805585008f94801a080006d0217b88042080751f0007e4812c303cac01bc02b25c007637baf8001e01a3dc000c1683b40032024460012a622134008a5fa7f800265da7d40006080024bb5ec20800a11e74c001408072770012148040080007f3f8e2c822a0800e4b00265083960793c4003608009c7001c58801c0812dd5001bc08012091b74700003c8036080008b08002a50410d1003c0804a1d01d0b8800e0800137080015b01972d00360809b77004f7080467db1c4020a043a1001140802905058188801808051f500031880060800377005b2c805c,
  0x862bc3000094810e08052eb0038f080280800f250218a080140801d9f0127e880d60801003045564801408009f503b71c80460299b800420640a4005608014cb016d78801cb84df0000e080c6c002a172d8000ea080259d0007c480884e408c00721ebfe8001a0800101010ffc805e01d5c8003608057610093248032bd0758000c0802bf90027208004086eed50000a880980807163000898833c080006b08000e52b9bb1025c028e180114080675b01cd108186080107300bbd4800e08031b101949880460807781009f0c802a09421d100001880060809ef90014dc803c0800955006b9480540802e1900123c80322406b8005a0801e2f00424480360802dc506fe48802a0fa474000a080002b080031d06a3b100549e1f780014babce00024d30798001e080554f000f6480a2083eb2d0005388250080042d02698881140803865026d9084620800bdd0b1c0c80d2159408002008025e10aa188801e08006530ae08c8046,
  0x8031c7007a6880180648b8002408047bf00db408028091cea50000308006080051ba198a480540802af1015d5c86000802203008e2c8030066024003819181c0040080dd9b000f8480260740e0000c080004f08000a302d44900120800d1f00187480220800773004da08032080128f001e5c80220703f8000208031ff03172c8004080011908005c901392d0080d2be9400606d618c016cb991fc003c080240b039a148006080366d0020708038048860001e08919ed0000c480060a8ef800160802b310021cc808008001af0a6f0480780c54a4009608006530550f0801608004c700fcfc8042080e37d00432080780801421014df080140800347016588801801d91800060a645c01120805855015a988012080024b7a6b74802a08000c508001af01821100260227a4050ec1a238013a13552c00103f600c0054080d4c500255c80381e44140022628a5800540800337006210803003e0d000c2,
  0x5334c02d60800e6b438c3080360800a750015e4800e0dfb08005a08015c10274e48018082f51300032c811e08036ad00805880380805e3100303880581ab398001e031044004427e96c002a080166f069250801e08000470fe494803c0800cf1003cf4801c9a356c00440bb8ec00720aef68004e0802ccb009ed4803c191824001e060e78001e08016d904d5e4801c15fb34001e054eb800140814e61002dd080360813163000584822608bfc8001a080103f41905484a814cbd400de0800071029f8880440ec590001213822c00ba080de290001a88024bb3e10001c0818cfb000228800e31cc7c0006044bf000285aa3e0000e084ef3500007c803c056c6c0024081231f00047c8052080033d15ebe080080801a4d003c10800c0800af300c6e8801808009a9107e88805a028814004c44efbc02340bb23c00080f2c540006,
  0x2a4f2000320842fad0001c4801001ec84006c217cd402cc08a34400d6436bc001b04aa8a0009c3d34e8000c08211870009308006c92bbc00180d49dc000808045130114048022453f0000440800dbd05acb880340800a93009090805042767000180208c0005e08013f3002f6480320801c55021d6082681daff001404cf0d0001ea150b4000a1f188000560802eb10006ec816608033c10006a880b60873ce10001ac81180806631006d14803608018130033008054040bd800082fd578007207036c0256080107b16c06880481dd948000e080748d0098d4805a08166990019d880160740f40026080363703d4e08028080470500c810802c311308002808002591c5498800601989c003e080076d6b40e080400803b39019fe0812208001df0e51ec804603027002c608014e32447548012080065b125ba0803a08023ad092d2481f8,
  0x1efc401d20803a1504107080de08037f7003804800c01b714002419025400240802a2f0006b480060a8480005a080067904c7ac800808008710084a4802a08afe13000028805a080026904711c806408013370219e480080801e1300df6c8054059fd40006080e90f0008d8803408002e31818c0801413bed800a808001f7023288800c080008b0822d08072080120d002bb480120b639800a8080009508001a50eed1900a008006d376ff988266080074501a8b4810c0800859002a0c802a2408a005888dab30005c32ebe800488c04980022080366b0009b480b0084215700040c80060802b7b010b08802a07dfa4001210eaa00030784b80000c08009551a204880181766a8000a0805b0101776c80300b2d1c001e0800989013cf8805008028d5031708801c01b99000500ecd1002b209a81c00303226b400340801f85012cb4804a080102b0181908058062fa00060,
  0x8056f3027128802a03be5400160902daf000018806071e0f8005c207190006015f9100004080f2a7001c08808c08016e50c9070802e407a6c002054bce400b80802ce100528c80440800971004264802e080055d46c8c0815e084539500004c812c0801b7f005e9480be080051b0665708086080213504f39c8268081de1f00009c818808000e3218a0480a2080c49900020080ded6af6c01262721880048080360500197880180daf0800101c5318002602ad0400340cf0e4003c08095750001a48018080b983009b1c801408021d7003254801c5a9f84006c02d8ac0002080121d002680806601b94400b208000a306bb50800c2674980060087b9a9000078803c100002535bb008012080ed9500015c804202f4a800180812e2f00064880020800443015824808208004a902b3e0800eb6170c034c183ffc0330173db400060805ed9003c00801e0801357016b848098,
  0x802069000828800808003590616d8802a08004ff00ab5c8024080142f020774801608004cd004770800213535c00880800c9d01908c83664f76d0025201a9ac00f00821d3f00062480ce080d40f000190800c08031f7027b08800a8659ec002015bc3c00640802d1d000cfc8008057b4400060507e0003c08006c5002df880a0047b98008c083990000615431c001809913e300001c8028082cea3000b1c80384b70840094100002f4c44b480320848197000038800a04c49400da084654d00028080840802cb3001078804e4462f40016082b807000c908074c2ca28000a11e2b4002a6c85e0013808298f30007b080f01d07f0002606511c04c20802e3f017140802a08000c70eb76c80a80a087400a6025e3000540804735002f888038c84d2800100800097080013d02a739000c08000490d2300807e87c38400240801ad50e7bc4800808014cb0091cc8012,
  0x800443007d0480143fece400580bb0ec003202af980502959d9c006e0805a17020a3880c40ab360000e21265c001c7c4c04007e094114f0000308020642c10008266876c00966c89a0004867ee10000813ad8000403798000008025f10001236f434004830d9e400c4080298704da248006085dc43000138805abaa86c00188e4dfc003c3c410400aa0821097000e48803408001bb0096f0802c0bf21800ee032c64003c09298b300000c80b008ff43700001c85f2080052f271320802685372c00a00807393001e6c802403ad4c009e0800d8d00c5f08100081119700015081ee0800a3100b1ec802a56f7e0001e081f1bf000094800603b5d8001647736c003c15e724006c07c524000801e3c400040801b4701860c8002080193102e880809a08012530dab14800c0bd8940036,
  0x16ef8c001007d4b400ba2954280018267be80006085355500003c802608001010662f08018088c4b3000020803c08a61e100003880840802c170125608088080098f002a3080de08007e1004c74809e30bdf80054080483d007cd0801e0802309001d848028080059301065c80260817585000ea8806414d810009e080658f01183c80cc08003cb4a353c802208009fd0a1448806e0801c73000cdc8040baedb40020069a84019e080028701c8208004080386f017bf8800c030300002c08003ad685058807c1253d0030e02f3bc00a009dd38300000c800808038c9005b24801c08000c108001f713ef8501c20809c2b00025882241cf6c0004c060858001a34f954008a31aa2000400815bbd00072081680871ef10000308012088bf4500003c80860802bf30372a0801e080166f10a8e480425a6860004e0b194c001808039dd0348f48028048f3c00560ea32800240805003004f308046,
  0x8d5b4005a0801da7032b10807e7dfd7400040801237016c8c8056080136d000d6080d008011e7017a0080120862a4001413e19c002246a3d002ba1e86bc052e082fe490005e0800a781e0c006850b18400ca0800c61002838805006cb480054032420001008001fd0800305009b41006e27c59c001c03ebbc000608001eb45af20800635931c005608006f101f1a8801c08004bd4c7fd08002080336b005e4c8016080a4ef003a808066030fe4004a099b94900002080720b106400cacb5788001e02283c00140599b4001c097104001a0360f8007c0245a002c65efc4c00100516fc001a94580002741d473803c87b0ea8008e08ba8ef000054800608001c9015120801a04c37c0054084ef8f00038c80406cae54006e08019790cda1880100802ee7033ee8801ad49c4400300801d890020cc8024,
  0x81b2050005948362042dc000a801f1f001860800d2b22eac480d2080127130ba40803c0802e25001df8802808004453c9198805c080378d00d4c08024080089f0042b88028080079f01a568802c0802c0f00421080460803cdd02d4d480540800fd10015fc800208003a101d6c8800a0800209020094801e08000131f28b880180b81880018626d18000e0803ca705ba8c80344796640012080001f1af94080300803b71002ee08014080ac9d00084880a8080972b000ad88034630d8000ae080025942b91c80d80f53ac058e0803eb9000858808a01c764028239aec000de0801d2316929c804a08023e302bb50801603069c000e3c22280036c7f21c000608025930ad6908060022510002a081276300254c804208077410003c880065df3d4001215d5f800280800f1700adb8801408237ef0000d0804808fc64100002080040800827004068803801d9a8002808001a3080040900fb59000e0804c7300032c803c,
  0xc9a54001c08146a5000684802008bbbfb00006482b608018a7005d90824e080025701432c814882ec9c019a06d9d000460800c070104ac801a01f79000420820a65000304800a08b9f8001a01ca0c001e08543a90000c88076030d5c002c0800da30159f4800c3781dc00283de06c000808003550392548232024ac8004408013ff0052c0806a080709101251c802002a88c002878dc8c000e08d340001c08023ad00d7e880441c4f800046080d82500495c80a20800cb3009b7085f0023930000c0802c9308a7d88108080062b23d99880220828c790003cc8012488dc000300856e00002c83b2400123562480070080002508000651251d940da080cfc004c0eb5fc001408045ad003f948012143a400010080065b071820803605979c0074108e3c00280ccd8c001a080dabd006f5880dc08f490017604b14c0190,
  0x5d72c00382bf3e4002408bcdb900007480543c65e4006408007dba4d89480988d95b400ae08004cd005f9082a401fc98032408003c7007e6081166180ac0136604e18006c5ea5b0002c08027730442d8803608025cf03e80c80280801dc5008a24800e080055d00b600804808189f500121080f001d9b000780931b7900002080220ab8ac002c1226fc002408009fd05fe348034436c8c002a080137b0747008006080f06b0001bc80025183300016080121d000c54803e0800377027aa8869a08000c108f694803808009a30082b4800a08ecb000143176a800160a7b8c007a085ae93000068820e0817a7d000ec4800e0804e4f0079308022025d04004a72f75800062c69d4000c08005d55d0d5480222e629000265baecc0010080472900426c80608fe0a4015c0986f4003805c4ac00280800d555e2ec480020a8818005a,
  0x8001fd545328802408000d303cc30812e0807357007d2480fa0801387007740802008031450042808082283d3404d6080fe050048708012085c88500008c803a08004b1095f588032109e44010e08427db0002d8825e08007c902f2fc80b802a4bc001808024d90066cc802408002e304173c803ca479fc000c0462e4001e0811cff0016f8801e080019108001bb0194c5002608ba005000040802a080064703abc4803c49753c00280800b3f001f2c800208025bd0030a0804e0800f4f00a85c80be145c08003e3430ac004c0806e77000da4800c07119c01405820dc000404439400561d562800340805b2b014040822208882eb000054841c35ce9c010c08006b900366c800e0851ccb0002508094057cd8002c02bab0003c1b93f80010481db800208b4a88006408012b5038fd080380800bc30a1c808022029dcc0006080089b003810800201b31400d00800071020a248054,
  0x8000e99f60f08048d3e0c000e6080f13700059c801e08003d1048b68800c27ab20002e080701901a5a4801208001e7083760800c04b708000c080109105e4108050186790000a080035b00e79c800c16f62c008a084f47d000030804e049674008608002dd009d28805e080011b09d1c4803e05b0900004080166d035fb880125c51dc00ce08009eb0049d882ca0bc71c01ec14b084006413bccc039e081a8cf000848801611e41c004e0800d3f0019508054140958002477e5c0005c058358002a02593400a6080e447000258800c0802285008c10801e0936e8b00000c800208080410011908012b68c2400ac8def94003619e6a8000e3d94a400820804739002a48807e20fd24000c080050b0da19c800e0371c800128498b401140800b1b00f5fc803408001a30b7624808c687004001808000c708001b1071c85005a0806e9f0013288028,
  0x4405e00122039b8c000419818c00c00897201000024801a08c04ff0000a0805e08003f10058ec800e0801f97000818800c4cbfd0003a08005fb177edc824801d50c009493ae5400482d08dc002603f778000c02e21000280800d2b008040812c0acba805300808e1f00435880041abb000012107a24007e080016109ca20800208164c30003ac80160800511c67470801407cbf800ac08003f50372f0801a06d5740022bacd3800260805d31000cc4804808000b501c45c807c0800f590184448066044868000e20d13c006a080008b0886088018080150b0079088032028c5400d808006cd0026fc81560805b0f01e6e88204080dd89002fb0800a08001bb0a7c3480180bf4fc011008009f5001c4c845608001d3012ce0818c08003d700818880040800a1f00ab0080301cd3a000029d303400463a4d9000360571a4000c09f72c001e,
  0xc7d4c00440b840c0070080012500d0bc8014a4008c004208014bd0020f0802214097c00448bbd0c001c0800e1d00132c80502d04b40010065f1c0030a65d2c00da01e48800a808891800f4051d20014605e67c066a0bb080002a039da4002608003cb1cdea0800a109bcc0104080004f0809e4800a0802a5f007350801e085a74f00003c802a4c09e00002091e640012081be170000e8800c027f20001c841c68000c08002810b367080500808e9100053080224121dc003608002330900c0816a35e18c0078081c9af000314818430b6ac020662c7f8004808126590004188340cabc48002608943ed00004c80880e98bc0056030d10001c0800709008c88807a085e63d0000c480ae0aca2e1000008807002f7d800180801c990db8b8801e23d504005436cc9c002a0787800030,
  0xd1a6400a21fb7d8015c081533b000c2080400b3ee0006601eeac00f60224e8001e2dc59402ba17703802dab3a7bc008608000590349d880521d08d4001808000470800509057b65001408355210003c4805e080050b31e300800208b3a5500004c801e082e4000460d05b4004208013ff18f51080a808008ad01fce0801a080319900e91480600803d85022f9c804808004930072bc802a080003b17c09880c608d76c002e0811519002fa08006080040f13a3f4800608263cb000168810808e0cd7000018802687ea04001e0801a03083e1080700818449000150801208026530e3a3c81b008030df005de484d4080035502ed4c81ca080015101b130802808dc00001a3dfbc4001008000df08002390156e5002008023ef0018bc80487ed47400244b9fec002a0cfec000a8080bc8300023080460800139062f3480804060240054a5677c00a60804d8d00ae90800c08002693677e8802a,
  0x802011003088804805be38001c1216800012a67214005a080004315817881c402966001062c37cc001e081d401001398801a0801e130320b48054d9c00c003030bc44035802eaac004801bf6c000808001510139948048227fcc003a0800623014598805ad32bf4002001c55c0054019a4400540800d3d03664c8046025728000e083aae10000c480580810c870012fc80362b524000381aea5001ec089444d0000588052080006503fdec846e0804d65000a6880600f5658000e080c3a7002b6c805208001012ede98801e080022d0b250c80f838041c004891290400ca0d6ab8000c08004bd1ead108054080085913e6a8802c081058f0003d0801638442c0008094504001c5a16bc004e181380000e1a1cac00e40800f1700341c804e080728f00020080040802969083d48802a080232f0792cc80600802eb10a251c8044,
  0x95a13000180809b59001820800c45e27800121ccc8400483f6f4c00120800065080010d3184f100180808687000b0080164df43c00181ca1b4000e129488001e0ba2e400120804e5301d948801808030cb0005d880e40805029000490800a080116301af1c801a6cde38000401a160001a0801f75002edc8060080b80f004bf480420d1128007c08a3f000960813c0100044480bc0800373009d84807608001b716116081e04ae3e0016a2800007279284801212e7880064080028305e920805c080038f940568817215623402f00801fbb06ee84803c0801655003334800a01d5c800d212435c001a01b580001e1645cc001208128cb0011e0803601bab400060d187800100800773003708801e08009253e753480540803feb019344803c0335ac0002776ca8008408016f905e76080a8729e30041209a901d00000c80140800ffb02a994801e,
  0x216cc000a405bfe8014204512c001a8ef9400018080394d026c30801007c290001e08008cb54decc800c0804859018e64804e0801f97001e008174080d34b0005e8800208009351d96bc8678080298700067c804604012800a438737000280800025080033d2ba401003802acb00012080002f08000ad0bbffd00340b0acc00360801ec701d508801a0800a1f004c7c801608000b508f478801a0563d4004008016cf0027cc80306a50cc000e080069d00d52880f00802d65000698801c0e9130009c06b628000c08000c77801e0807a08008c30390f4805a4b8ac800580800065080051703577900500800b5d02b1388066020d94003c9e5f04002a0d7ef000d6086bf4500018c8084080006d08000e92a2fc5001408103e100125c80a202615000760801bf710ca34819208044ab0016e0837208017bf0b40cc8062080118d003718808a13b1cc003c10000351478b4803c033dc4002a01ece00048,
  0x8003292949c4809456fdfc000e03e06000a2041a2c0210039f14011abd8e28004c081c6870000f080840800233015678803c0800425018a50807e08311cf00006c801a0800851003580802241ed34001e0800329075900803608009777549d480a209aa7000621724cc001e0a51100016433c74001a08002391b607080ae08ef9c000a054a800044575758007017b09800780800565002ce8804402e42003548e99d8002ea94a0c00680801b31001124822e101e30040e08004c70a544c801c0a380bd00000c800c08016f918e034801808136f1001c7480300256ec0006049668000c100001f135e7080260831aa50002cc80100800cb5029a6c805004f75c001e08046090034888028080648d0028f880240249f0002a0963f2500000c802a6d9b78001a080c953003c648028080042d1c7c94800c1bfccc00da52bdb8001c,
  0x9ed2c4000c0800751009d448020080a5c100064c801608019c7063a08806c08004bd6dfe008020084aec30001c080280800517007bf080300801597256d708008d6d3000022080017b01f53c802cad501c00ea0806695000e50802818d5c00066019a3400140801b7302ca5c8100056a54013a6d5428027002189800a09d2e8800180803f41008b98802a08001e700bd6c80560812aaf0000c880161962240074080229f00355480340802285026f3480621442a800d607c5cc008a0826ab9000348800c080215f019470800208f73db00001c801e0800e7500833080be081c09f0004bc810a08017f504a56080942087e8014a08034d3003a8c81863e248803bc0802ce300d2e0800a08b908f0000248026080004708001a30c6e01002426a9c8002e9c149400380dd9b400dc08000e5087a8c806201e0d000040806ccb008718801407e4c000160ac02c001e0801f1b153be8801a,
  0x802e2d02d120800c080055100ac3880366f2c34009020de7c0008080eb5b0003d480660300a0000a7151dc006208001eb0f0488800c04e9500010020e50003604cb9c00080800e090275ec80a20804fbb004910806c0800eb700944880c6048be4008408be5fb000014810209fee0007001f6800048089629b0000308006a8d974000608ac21d000018803c083e2eb0002a0803c080b4c700931880ae0429e4002c080017501d42c808205223000740801afb05d7b8805208160c900198c800c082449f000144801a080b465000188859aa0a9a4005a08013d5005810800c0800097080014b03c549004c1485c00036080078d6237e480a408168e30000a482d0b8853c0024099fa40010080539f00972c807208005b300a020801e08000c106b25c800eb026180016080a8fd00021c8018080035f0242dc803c0819643000174802c08014a12ae6ec802208053ab0031c880420804207000444803c,
  0x1a101c021003e98c001e63e0f0000408007ed0020b88012466af400a2260280003e08075eb0009d4808808001914ea50c8054647f7c00060800b6f500dc08066081023b0001d480446adc54000a08001b10800713008c29034a0801f51000a848016080bbf90040c8806008365b7000528801408064c700631080128d173c00e20801b3700f67882c008012fd05e8288028083b0750005b8805410e5d0004e09063c000e220a1801e008020ed000788818c0803cd10006408004080d393004cf8803213786c00720803e230003d080400804c670003f08084080ba25007ba88086080041b0622f4802208022bd0018188008cff87800040800cc7006000801e9e651400360801ce10de3d8802a01f734006e032c0800342616c0030e0810c9f002704809a101af000680800f59002de08556020b8c0018a42c44001a080033508003df00b71100340800133080016f0d4aa9006e103e340016,
  0x8002dd86b6a480320802beb0022d8801e08011ef00b504800a080aa59003d68802a080374f00150c8092080d979003c708054198ce8008a01f8c4010602e03802e21c76f4006c7bfb6400500802eb10b1b2c801002c1cc007204060803a8080076d0155e880720815d490005ac801808003d1005d3c80306cb8440036029bc80008adf70800300800a93016af88090c2621800043a58a000740804963000ce8801209b23c0048080e61d00138480a8080013301cabc80600804e9b02bd8c8024c32e4c000601d560002a0bd041d0000048016068b20000e01a5c4001e081402100272880360fba940382464da8000c080028db2f44080740855c6f000088802e0800b2d0436bc800e08006d303a2e08018416c50009c044fa8008808162df0000a88026080e09f00010c802a0281c801fe0803635000b7481f20c3748004ca49cd00002,
  0x80e5a30006c481f608000616027f080f808000c76d1b00806a080092b008d9c80b0080e1fd0007e4803008cf540046194520014417278800f22e0ec4004608007270aa5388014080335f0121c0800a3bc51400720800a81003bb8801a0802849002324801c08004251ae0bc81027d5398008a0308dc00c23c92c000a8080008904a83080b40808ad10012e882380801f850265088156080d2b300198c804ac274a8005e126a5c0002c1a40800660b2e4c006008001a323531c8064080b3e3002694800c8ecc2c0234044d6c008650b28800181e2798002a080011505025480460804135003dc8803208001b73f9cdc8148334044002a089c6130000608024080325d000d988048081cde90001388024100002b26c7c0804a08021fb00cd948264036df401d4026fa4000a08ea305000018800c08012bf0536d0802c080085d0e60f8806a082a8e70005ac800e222a880016,
  0x2ac4d40036080c0650018f08038673d6000340820545000468801401c8b0007ec7d2840066087fd4d00002880340800d1300a7a0810e080955d00c8f480ce7268d800b805f59801ca08021f50182a484b40800a7500a4648006080028d08d630802608013d9016064802a0800949049610800403e3e8004a087059d00003480d86b433400640800a6701f41c803803ce74006401fa7c00620a9f00001808033eb00c370802a041074003a051a3800240833dbb00084080561cce640028b20344001408490a300007c809408a018d00002480320831e8b0003d083fa0c12b4004a1fbc68002e08584230000b4801e08005cb003ed08032080026508003e50075bd00180801247175244803a272418029a041d6c00e612a35800280824adf000288801808e895d000018800210a32c00220cd7a000a4bc28c8000c080058f02c840801208005030057a48060,
  0x84d1670000b8804c41dea0004808001b101275080260dc66c0006080016f080018500ae9900602cea9800040800f6b050d30802c0809b6f000478801608002e30132cc80a4262e7c004609d0ab90000188062668edc00ca0800337cf1500809e18f19c000c10870c0036299a400054083147700017880280828ae30000a8800208016eb007414800a1cc3500038055b400066080010102648c80247c92ac006608001c13b8ee0801c080285100d7e8802a080ca370001a4802a080016f2a1500801a18a1fc006683ea0003f414212802ba080023308002b300b285005e0802351000738806c08040eb000810801212b1b400660e39a000320a2a34004e0800eb122376080960804465016d3c806608000fb02c978800c02ac500010066b70010e08002d7007d6480480804e35001704801408008dd722e1c8052080274d0005b8801e08001f31ebf34800808444b3000044801e08054fd015cb0803a,
  0x8004550125e883140800355058c30810608019a91454c4804a0820a4d000ef0801004a97000508d991000ee080006b02730c8014080017500f5a480de08b86750000508156080ca5b0002fc80461753f8001208028bd000834800e028dd8000a0491340038cb2d84008408075a700802c808e04bf9000380213e0000a1793dc000208025b10137c8800a8f0574012e26a248015008011c307c08880520801b2f000f84805a052f20008408002f917e908805605b57c0166030ea00108027450029c13f62800340fd170005607e3f400160802fed0017e88266c3326c00180803e29000a34802e01dac000bc4693e8001c080049328b9f0801209114c000e08eeb0000c0801d21005d28803601f94c00ac04cc5c030c9caa7c008a0800095032148802a0800511006dec8014080299b003e448016080139303ae608014,
  0x137e40001008006a16fe0a0800214284c00a2086e453000038801855ca380006080025902026c8078081bc7700013c805e0808365000510801a106264008808006412a0c248002037ef8006c01fe500022086296900002480440813301002bcc80b201a220001e0f873c002a08006b900c3908048924600015c080013d01645880bc070d5000044a1d3800260807dbd0001fc80be080002b48840080fc08004cf024df880c621c63c03e61253900108080d48100076080220f3e040038080009d080051b0227b5000a08000e5080024b0145f9004408e8d001de030e1c003208002a1005e108022080617900033c8132080024105179880bc0801e07000f108088222c000008a636d00010080a9390058b0806e02753c0034045b64004808052190007d480de0321c00062629aa400240bf7f4007804894c00b80804bdf0002f481c40800779425b3c806a,
  0x80013308001a5040ae9008c533c00001c4c4e980002a587d4000408004cfd8d2848006080049d0034b080300800337d248f080423d3ecc000c080427d004fec801e080003d08001a34005d9002a0802e3f00b574802a0800b510351308006080489b001464803008002b308007db00554500061b4d5800180800035072258802c080013d01a410801c081cfd30007f8828e080f0e30005ac8080081eea7000d048046080127d05b230807402c188001e12ad2400a03bdf540204080026b03bb5c83b4080321d054edc805c35035c003004e07c0030080015db120ec803c073244002a0801a110b4238803c483260002a3ca304001808049e5000c1480160800175054ab0801e17ada400847c7eec010a1bbc480048080cbff000a28819c08084cd002d908008080089fc19580801608000c70800257021dbd00a808002230a66bc804a0801f97003b9080e208001df00de6c804e3fc8d00048123180009808005cb0207508048,
  0x2d7248007e03a41c004808064f1013b54806c084df5100030c80120819b0b0001508014d9e448002a080051b586844807604f698002c025c3000e20803ae50011ac832c0800b5107123c801c506ea4004826f7b40048080026508fcf480f2080aa390094a8825e8cf12c00183b2274003c0818a3f000134824a023fa0005c0828ec5000358805aad0d7400460809ba7004bd8801a599134006a08000711082a0800608010f100650480120801f67005fd08002040aec000a081a8b70007088084035490000c437f28007e08000351300ec800259478800160804c0f000a7480a808d6240308197e9c02040893c910000d4808a0305f001b008004930131b080c45142a800780802fdd08e96880360392ac000602328000260d73cc00404c710c004408005ab00643c805a0800469019ca88112080dc990002dc801ab12ce00004,
  0x9b910000e080da71000eb4801808004bd0b9fcc802a0800dd3001310801c08010870272e8808c0800a3d001600805e0803c4f004944854e0ca7d80040080179f0ea1f880060829bdb000dd4802c21b80c00d20800ec3003e6080420c065c001c0efcc4001e5d22c8000e085c00f00002c806a07bc48000e0852f970000448076080046300ad7080200807b9b009bb0807e080002908003a908633d00060800af300540880780a8024f00000880dc08002c50147c0801e0814543002c94801a0c88700018090ecaf000020803a0800295080041b00f90d00aa080c325002f98801c0800e21167a608018081b7130017d080140833c1d000688800603d3c4009a08001a30800443019f3901aa02970c0062080169f001690820e24135c04980801a7b0192e480960800869012f48800c05c9a0003e03089c001e023368001e100034005e0800b23019a10804a080010742514c8012020828002a0800c9d0de1948006c1ecb80010,
  0x1ee42000940802ac5039228817c08003d10082408010080010f4130a0815808000a71d10b08054080214f033598800c185b100010080005908001e71c0c510048379e00000c032b9800620801e0100ac54825e0db8c8012408000950b892081c2080012502b494809808007cf9215d4806008089510019f4803c1b3044011205b47000c0031d100068c86bc000d808004d5094eb08040c0eb50002c037c4800e2080016f43cc8c805458344c000ca677e400267aaa48004c085a38300009080200801b4f006c70804e7b575c00d60800dfd27e9888042081f58f00024c804a08365950003d0841801c20000b64058b4007e080366103bcc8800a082f4400020801223001180803c025f58003608238e1000194803a08015f7000be8800808020fb143638807c080538300192080300803e29005040809e080e4d30026fc8076080001f0e22a8817408004a36b823081ce5de2140012,
  0x801307000e0080460801c3d0dbc848014080151f05aa4c86ac08001c901e5c480385302ac002a08003f508005770086b1003003c49000240a703800121522f4003c0806c77000a9c803a080aae90008e8802a080e29d000f84801e0804d9b024d0880080805d190011a8801c080128f0052e0800208001e7022b14806cd840fc000408002b31ab3d48042080403f0339d88020080010d8be4a8806621b7bc00c402481c01f43854fc001e0804cf1004780800a080637f0043d4804804af4c004a088bd87000068801e02ef6c0046022f8000440cc478000c08004a3008720800a080110b008cf4805629086000580802e0100a830847a080f1d5002e74821026da440002bc5058000a0803aa503e07c800e02cdc8003408037ab004740804a08025d90064cc800408523e7000054801a0801b4703763080120803eb900160c806c08131530011bc802a08065570002e0800c0263c800120242b40102,
  0x372c8003008093b3001b08803c08022db000a00803a1c41b4000608013ff000d808030085cf2300006080661064940012080e70d001d7080bc247a48001e0808c1700139c80a8084284000c3ee61c0036735328011808009430025688072038b8c00cc080222500bc1c8246106dd000320803f0b05914c804eb01590000c0800a630084b8806a0802fdb000e4c805c034bec00fa080059323e728812c08005d116c680809e03e954001e080a3c70020a880040800551049b0080620802beb00203c801c080032b033a2c80364f33080512080770500406c801c08005cf0260ac802c0824c79000e6c805e080051512e9888098085d7070000288030080092500191880040852289000030800603d1c400200800427029be4808a08002e7074ad0800c080004f1f1648803c04286000406395a0005432218800d460a13000580802195001aa080fc082fdc100007880f00801bd70a318880a4,
  0x80ca01003d308012080477d000f7480120e6ed8005e4dcb5c001e077f7000546680e8005003188800180800a85c6b978804e080091d03e65c80fc1dd37400240bf2701000004801e08001cf2a5780842024cf4001fe0258040108080adcb0001e4802a08015f71bac608004080006d21dc688018080377f027f78804861ad78001e081a1770004ec800208010f302cfc88016069f2400124c5d0800620800e954454e4807c0811bc000608000490800755057e41005014a0a0003a22410c00420d98a8003c7e9390003c047508001a08023450051a4805e15ab480042161214001208005770070e0816e0941dc008c081165d000934801208211d500021880946bec2000660803c6b03ddac83020671f0011808004070124e08006080021d0452dc801eb58c78038008001e708df9880360801c4b041e048066080021d01d42080280827d0005c,
  0xb673b400c82e2af4000a087754b000180801208001250127a480aa08003fb0db928813258f3c403b84efcb4000e0800dfd003ec88036080458f00e8f4806a0800a8b0184c8808a05a4a40038b4e8dc008808001cd00b0dc808a082292d000270800c0c4db800120802be704bbc4833208000ad080076d01da11005a080178d000bcc80362942b0001c078fd800789563580042081598f00078c80144528ac002e0f09c00074080005908000c703d749000c41df400016080a69300248480ba3a0b6000020b89b7b00000480481dcb7c001008000fb08001d302ec5d000e05ca1000420802ac502330c80641d586c000c08002870202bc856a13d1a800ba3725dc003c5a47940018080d1b100123c820411390400ba080317303930080480801ce101107080080801b3b003020802a0800923002eb48042031828000a0cf39c0014080f6530059b4800c08004fd6744048072,
  0x800c0b0038dc80080303f400460803307000708800c0800e2f08adb08048086f59b00006080360800b511db9bc800c080051505df84800c3e382c003c080609d0084b4803208058f1001708809408002f500ff00800837e2b0012401e7f8016a305c2400fc0801af300095c803a176b98005a45af1400260800859ae0128801e080037300f4248040083c05b000084801e794fd000740978b65000028801e08016eb063d948190088e26b00003c80020964b8001218e1c4001c08258650002c48006080373f0156c080420801391008f348008061fac007c0b760c01c808bb60100006c82e408b609500002c809a080138b013458821e0801b59001e4c819608000df628a40804408474fd0002c88028080033b6305288024069ba0002c0802b550012b88060ada148000a5d3ec4001208070e5000f9080602eda30002c0809a7500111880480b4008005431a080002a081586900017c8004,
  0x1ff6c002833116400380800fb500b69c81bc080bbcf0059e4806008107cb00010c801873a9a400662f845000400800b89032a90806008001cd027db0803ca496b800060802c09000bf4803601bea000060804d0500371480cc081ab55001e54801e0800b5701db8080bc6dfe08000a04f82400c80800acf0b33a4811e0302b8048c08002e3197010803c080031d014a48804ebb9be4001409debaf000014803cb81d340034196ecc00420800355018e108054081cd2d0006a88020082218f00009880420f6694007208005a701e920801008011c50087008020080004910b7c080064403d400480812b8700215c800a080273700ad70806807c7c000d61f50fc012c08006cd01d5d4825a25d2a8003008057a90037a8801808043e70060e8805807249802240800a975be10081801db6000300026c00003c08032b7000e38802a080969d005d14800a2e37a0001e,
  0x57cba8003c0824c3b0000b080120bb3fc00246f208c00349c43d402d20bc648059e968214016a08030e5000d1880120800ce50be7e4801853c8f400220807019001cb0805a0801ca501e114800e0215e000422b114c002219e13800240802e0d005d908020102a70001808017270009e0802808008e1010170803208005d1016cdc80042d24840072079380003e080259f0687ec800aa61d900006025fbc00840800097405cfc8026080128f005e10801eb9c42c001c08023d5002dfc80020844f7d0000c8805e08003fd0b448c809c0802e5b0065f4801805d45c00ba080011b00e88085820805d67005c1c84283b8dbc002208140e90000d8800208024df023e4c8004025bcc0008080abbb00316c801036c29400600981acf000024804e05db700056083b46d0000c480060802e37014228801c08001010154e0800808001150a4bf0801808032b306c860804e,
  0xf5fd002c6263d6400640802b31003c9c80120223980030080215908ab8880320460b4000c0829afd0001e4800635cad00024080122301d0c880280800955002b68803808004cd195398800ab3397c005c08120f500041c800a2161380020084d08900006880040803bb9000c6080064e027c00362c09b80066ba54b4001433cc6400a8669124008e08a2d31000078811a0827a730000fc80068b92a800500805fc50035c88060123b78049c0801e4f0045f0800836aea0003c05ad180094027d800014081f4990005c881a2080051500ae3c82760a0d2800560807ced0004ac801c080510700f234801220000059965a0c03208328670002bc800c0802e2d00099480280804339000804801208004e107c470803c029b08001e0a3df400080933f0900001c802a08003470800557004da9002a0804289002584806408010a52302a4801a080076d0a5328805e080336b00324c8002,
  0x1947f4003a08042dd0006d880b40802f05029700802c0581780012080566b02cc2c805808005e703df44804a080b4770002c0801e0863140012080002f0bfea080180a91b000129a3174003c057f8c000a08007ed0048008024c161e80002a88734009a080321700108080964fc32c007408001258ae6fc8066b3ebe0007e047384003c0800167077dac81ae1aab7005d608071d10011c480a2110820003c0805c510025c88008080457d000b38801608002330e850c801a1d7fb8000c0800f291b532080c608001f31c8c34802a08030cb004700804c086fef3000048805408000710f8040800834c7900040200610005679d07400040a38fc00140809a8b004064803a080076100ed60805c08011c50019d8803c066970002e080006708003ad02f10d0020081500d000f7c80060803029003c38803c028fd0026808000f1080035f05ed4100a40802b270613a881c606eff402be,
  0x8000717eee80808c08015c50012c880460801ae3001ac480360533d0003e080028d0475f4805808006790062dc800c2b99a4000c0802cb700129c80b60bbd380046099d4c700000c80260866bf90000b0801e0800a6f004424816e0806037003a18811a01a914001c2a8e8c00060800e9b002ac080e4080081598e368802602d2e400640802b6d0bb65c817cc11bdc00fa08001bb018a38822a0801b3b014e6c828857ca6c0024080056512268c80180800029080063d09d625001c08038c9000ec48012080003d077ac0809808013490011308052080011b98b47c80060800053108c6080360ac367700000c804e080016f08003e5035d1900780800e5d001ba8820c097062f000010805804aee00012080f1fd0010a480082525d4000a080009703f528801e0876d7100006c8056080078d00deb080060801b0507ddd4800a080496d0112b0806e05a44c00b20d34700228202ec003740839e0b00006880100804973026fe8806c0707a00002,
  0x80346905ce30809c04931801741c6db00024081e18002251e8140012080038ba5e880805a01ca34003608374f90004e080180807c690146d0800c02113800a21b834c00f608008e115b718836004f90802ee08000df08000e909594d005c1f5ca400120803bf5001a30803a3d6ddc003608009d9003ab0807408926fb0000c88012083f04f000314805a08000fb772d30801e1a5fdc005439cc44003a10b91800122108ac004ad57ac001360a50e4001a0ee460007e0802a4f00086c803608152a5000ba880e20800061080016f5198c5001e03cb880038080062f03018880041f88400042032154002aa8ce280026081281100170c80a0080085d1e639c8026c72490000c82a1b80004bc181000380804db103f200801e0800c412af6d481ae0800047078ca8854e1000017bdd3348006080664101d8c08022080536301bccc803608c4f00048,
  0x9b9080114080d20d0001708010080024b08002590547b1000608700a500003c803ed414e800127e0d9c001c269a0c0038080745d0067b480dc14bb24004208007bb67f5c0800e9748cc004c39dbcc005a3a86a80008081c33900017880060800ac1001c9c800608007730046f080041337b80044080016703f560811e0803f0b007b3c803e062f9805040c9fa003a808005c900d0708034031f08005a062f04002a08047c30092a08008a84790008208005a7007e24801208000f1016c388014081c9f700014080900223a00022080574d005fc4802a08041110043f8801848dae8006887ce4800105d6018008608004cd0f10ac802e080281b001c8080180802cff044fd080180802803000c60806c083b5a5000168801805da680042080094900b1e480841db704007e080190009c020bf800083e7c8800884a77f80066080008908000b308f3f5000e,
  0xffce4000208000950ca0b8803a0586ec0036671928005a0801ee30007d486003d755c001208000c5080014b020ac1019e085f93f0001748060080013d02ec4480f2152f2000160800455004e6c805028a39c001e0800fd902b328805820a378006e08071fb0003d4800a087d557000078801e064dac002a08016b505e098803208aa1a7000094804e080c7f90012988018081a5e70001d8807215ac6c000c0801b310023148030080240b006ac48046ad4a50005c08000b34e4e68801c054720003c072f78000e0801241002fcc800601af80002e13db74006808013810494cc800405138400241ce78c007a2ba570001e0801813007c4c80b408008bd001e64801e0733700064080013d63fd08809e07be2c005e08030d1007f5080a8080077904c4a0800e080c97d00055c81ead2eaf0003808001b701784081cc08012c106e5c881b0080006b08bc08836c080904f0090f0802c,
  0x80abfd001390801008018fd067830809201d284001038f43c004a45bf38004e038404003a041d480002080029308003f1014b350010082be5f00096c80846f410400021fca68007008037f1007cf8804a24fcf4003c08007eb4806ec803408007615a567c807a1960f000300800a8100d750805e08587db000054802605706800940802531010e00807a6795a4049e0801b41002d70837820b42000fc080705700059880220801ef7001aac80240253a400061099b0000c080042d10f0c880200483080042ae77fc001e08077f900b2e8803a080b8c700060c800c08005cb0097a480301c7ae400240801591000b948018181284000e1527980012083f1f700053c801e38835800041fcdd0006c95b3c800600800065026118801808005950364388012080003d0ee50c801829cc7c004408020ed002174802e0800fad0187b0802008010c100e470800a,
  0x80d5b50002608034023c28001e08000891a718c80e60865b6f000170804e080023b0293a4802a0800dbd00d58080220818a9d00015c802a08002570068888012080d8370047ac803c08221b70000fc800e087610001208007cf10cc6480de029d70001e0806421009af480521fd31000e408004a32aed48815610538402ee080181306a9208018130350001a023e1c001857292c000a0800dd300acc88098ac212800280800b2d0241f883540801efd03cf30818849544000543512c8000c080069d1ede80800c8ef498004208065ad00268c8018080246b01b4b48012027dd000160820a4005a04d250003c20b93800500803a4b01abb8800a19a214000223c48000be03cd140062080011908004810218c101b008003b903c3e08172080026b02c154810e116760002408000c1080021d067909003c080189b033ea080d208239e9000294801e080005312ad40803c081d25d000e88805c,
  0xf4394004008323bf000774801218f4080084085f8000c808001f708002ef02057100f6080e1e50006048018080701900cff4805e03d7280024080102122cbf0801e0804bf10304d480180813b250001ec803e08003ad08003e500854900280800a7b0f3408803c08001cf00b5e083d40f980801d80804b6d00961880fc080325d001f50808623026400a2080004908002cf088181003008b3a0002a080729b000a3c803a08002596ce1d88024080a3b70001b080422281d4001e08166c10000f0802ca97a58009a08259ff0000cc8032080179b00ac60800a080229f00108c803e0809b27004150801208019ab002cb4822c0818e330008948182080051503bab0800408a5aed0000a880543371a0000e036a04000a0802b4f01f3508164080083305b61881a408000830d77208108080065307b050804c081cd110007c8803e080013d011864802a080013306f3288058190cf8000235948c004c08056ad00282c802a081bf8b00043881700251780144,
  0x93fcb4006ea95d60001202614c00122f9468004208068ef00089c8054089058100007c81ea4dcfe800c808a54f7000058840208003ad03f4b482ac08381c009008001df10c244805208002dd48d608800608571c300003c8012080029500a6f8805a080015d01080c8024096333300000c801e08000ad162a8080360801df9016ca480325eaf50000604febc001c5339c400260e69600040080080f05b620801208004bd9ad0dc808a080016f018b288066340464001a0801b6b00191880840805aef0006e0805a43006c004008003350f82d480181e28d40018085b8400f60801d63053fa080180658500008080064701c2a0801e08001070800167197595003a080002b05847081040801b3b001d98807085ca28012e080013d0354ec82e20807dad007328819e0a0e1c011e393c300002475b8c0048045514007808362290001dc801c01a304000c08001df00cbf48038,
  0x8012af01ecf4803c1d1efc00100e646c000e0a2c7fb000008804c08c6637000030802a0807e71003ad48020220db4001e1d7e200046080895700bc4c80140805341010094801008020fb001d1c802002b5d400640221dc0018080072700429c803c3e99c4000e1003c000240800bc3011c088082081b33100060c80787ea94400260808fd50003c8830c10292005c80ae4b000a2080065b0bc15480062f4cc0000e080027702c7bc8036080b21500062880488b49f80004080468d016e60803c080018d3e1918802623f464000c2b6f6400040806f3d00107480540800ae705cd9c804208000d3283b30802a023c94009608004fd07fcb0809e5382c4001808a751900007c8064081dad1000e0480621487c800ae086748300007c800a0808eeb004788800e840df40034080059f006b9480180902940008081f0d500112c802a3ebdf0010208018d9207eb48028,
  0x19830003011f2b0008402fa4800e41ec6c0002a080376100144c8038050fcc004205c03800bea1a6fc000849ed0c004c0211a4000c081eadb000dd480364fb1b0004a13a08c003408001df060dec803601b5b8000eba704c00700e69c4001e7028d00020080386f0006b082a601e60401fe08133810034a8808408004a30199a0800608024190014d48016080277702b3688054663cc000740800971003c2881ce08037f105230480103dcb6c003608005a71dae10801208000c731994480e00bf3533000004812008284b10003c4802475062c00040803805002c948012080004308002e31f7e09000c08018430a4e808012080146f007fbc802a08787970000488024080f96d0006c08006027cfc004402569c04024d4668000c080280d014e10853a06badc001608012b329379080480822dcf0004e08012080152500317480142c6834000c,
  0xd1334003c080279d0061d4821e08191170003b881980c5db8010c05f82000a2050f3400080b4c440004080055704448480080801505144764807e0804b59004c88804c0805e850062a080420800d876f1f44808c5412bc0004069b1c00142dfd6400100e95d4003e3a1b580460032fe8008008036d100741880760812deb000bdc804208085d5008928801e8473a40018a8102c00325c1008006617a5fc00d60800af12cf40080302bfce000c008000b509b76080080955900016082409700015c80561835a80120080de9700042880644235d0005c0354f8003a2a069c00320811593000f208016080006d020b5c8012029370003808016070026e0800a08002d7005b8c80721227d8004208002830800955006dd5007408014e700321483ae083e951000220804e037d0c003ac2d93002fc0800be900170880e4080229100f7308070,
  0x8005170402e480060802cdb0136808012080121d000ccc802a0b9598002c976810001e3c24ec0294311e540066595d80028c94e588029a9de51c001464c1bc002408161210004dc80100806f790036248050b56e7c004822b41c0012676d300058080746b000f60801a019a2c00940804bbb004c1480a2031800000608002d7014ab480e6080010102be588048080377f020138801c026160001253aec40006080b11d003450809013839000c003129001700ce050002208d43b300002480b0080130d004b7c8060492694007840a59401541c536c00860b5b48f00000880dc0800611002bb080660800607002db4815e08197770000c8801e080199700256c802202e6c80008193bb8005208009f500b5d481eeac9d780160080f017000708806c3ede400020080267b01b080803c629e18000a08003133fecc4800c,
  0x24000003808267c70001d0808804f3800030604f2001322608d401ee162220002e1189a4003c080035b0800599006bf5004208329bd000078806c02ef50001433bba8007e0800949004954801c0800ddb0171b4800805466400b20aa9a0002c42557800280a97880024258030009c023e680014080235101ce1080420285dc00360a55e0018008203810001a081420806a8d0005dc8014080664d01762480547a41f4003008551c001c08010af1f3d1c838c0870f310000c482ca080049300654880760808f15004254800c0808861002d6c80240235bc001e022c80000c0801b55027ee880480803481001c388096080206507a25c807803e154001e08004cf4036808008080031300c2b0801e0973507000014804e0801d0901fdc8807227e7ac00300802fb3002954802a08150e900010082c23ce1e400140800b5d0019c4802e08006790b33b88036,
  0x7796c40014080047f1589fc8562090b29500001882e808001f30e2fc8806e03f4f4008e08012790334208038047bd00018080067f51ab40801e080ba7d000ff4806c18386c00a606852000246a0c08002408011a5032550802a1e64740002092751100003880120802395005774800c05a964009c08001d301246c8018080011508001c9036e2d001021e1840048080139d0c708c802608002770297e8805e0322a400d2080245f019338804a0dbd9c00de0199d802be088abc012c080079d01d824808408040f90005548028081429f003864805608029c3000eb0805a098d8f1000014830c019ce400120801ddb0027208010080327500e3408018080010d261f30802a0801af301bc24801e08025f7001e00803604f65c002645ed580024080002f080008910330100045ffc28003008000a708004810173b90078080002908af488048080012508004d5022669000c0812efb00030080300800301011be081461a2f64000a,
  0x822aa700045483b208002ab00bc2880180800199036eb8809c08104090007508024080e609001bd88032080030506600480780210f400f682dcc801f85321c8009a080b663002ab480540849d5d0003248032af391800ba08007bb0085dc803458652400260ffad0003c24c658000a08104e700075c804208005a72e5a80801208004cd00795c803c07f20c003c05bd3400060800bcf002e2080200800049080014b1f9961000c0a0aaeb000008808209e035500000c801e09a72805763bab64023002a18400fa0800335007ff8812632807400180803215001a1c800e0812bed0004308042080ea5f00088c8022021a0800064afa6c005008005b3007834811a22dd2800041332c0000808001e700d97080421549340024080089f01a20480060800cb3003ea8806613c51c002a0800295417b788004bcee30009201c6f40012d247f800640805c75000a2080c6,
  0x80013900da1c803208013190033c880240810b89003b308022ccbcf400385f9ce40006809f5000d273a764005e080044301641080020800257a22114801c08977cb000054805421e5ec014669bd4001aa0803923009734803c035d8c005e3188e8034a2b3d74001c08017b900ecac800e08dd575000010801c058f9800840918f15000030801e08001c100d7f4802618fb780004099600006222c72c003c189e0c000a0804417000ab0821c080064d070188804808115570000d8838c0804f2501b890806c0ffa78004808011d7441fc88016122acc0006080025f567930802c08051250254f88018c0c898003c0800c891cb1308048cbbba003280802fcf000ab0803208020ff00956c80780800e170c607c8082080328d001b78805c08000c186c2c0800408005d5013008800e0800a6305298480040802bbd009924805a0822ab7000120801a0814dbf0003a4802e080006d2277f081ca,
  0x30c98004201b5cc0022080357d001050800c084353d0001c880063ed564009e203350003c081604b000128809a08047e1001aac804e08006bb00502880440801bd90008e0803c7af3a800540800d3f0012808030081640f0000a083340a1a18004e080118d047c1c818c49cc14003008219e300060c8198080044507fc74811c10155401667ed6b0006601ed2c00140808c9f00640c800614a37000520867c6300006c8024080077300921c80060800c250014e880089c20d800464c2d5c0056080710501633081380436c000125e74f4000c042be4003013f7e4001e02bd0802dc080028d007df081ec0ac4c8008208c910100002480021da730004008019cf08f3d0800c080121d408af8801408000170e7ef080040800de5366a68800608044590187a4808c07894c007c080283d00224480966b0f400036080c119000264822208034af0023d0808a,
  0x54ff40034122604009002184c004401b6040160080059300e5a480ba84891000e6080022d0210ac8004080701f0034a4801a082f4470000c88036032f74001803e4ac0142083177500070880d4080003b05f980803003a1600022080715f004a04806e419800004008118000140802975017398801608011c508b0ec80501444340034244d1c00a20801dd7000ba080140b6769f0000088018087e4800e8080429d00a758814c1585a005500800ac10bd480801e3b29440002080045d008bc0800405c4d80042a6de74000e080353b005dc880820800e6b00c99c80b608001cd0606f880580544f80024080222510ac108030080059f006690807493192800100800e7d377838801e5df3b400380800de50a922c80368b91300024228d78002a08057a9020aac84d88c853c0008533a2c0022036bd0007204e6b4004a,
  0x80162500182c80c6051698011444d710000c081e137000398803c031c40003c0800b3f023f78801602b224002a396f780072080076d1839e4821801c004053ab7f940001608139b500036c808a087518d000180800602f04c00061559880036080097769b76c800208022b7001a68814e1a11bc003007a13c004204b76800020823e2d00049c811a081e8a500184080280800167018ff08038028880001e0800a99001fe4800417327400260336d00004054a68000808008cb004ce8800a0801e9501491c8038554cd400520818d0004a01f4a4003c08000ad02fd4480c408000c1042dec80202533f400760fd6b0000e0819d270001ac80240b68b400ac10391400120800853005190806e083c373000064800a08012b910cb6083720b1984018c080540d006c3c801a061190003a30416400561ddc50001e,
  0x8117d10002d0801808011f50016e080180252f0006808000b5048460808e09cea0100000c84f208012530376e0803c0800c8326fef88008082c4bf000548805491f630001e08018df0161248030080128f003c14800a08004d5013b00809e080109118145c80b844a45c006e080043f05d1b8815a02298c020c02b31c002a7e18680028087c081000048805002f2e8003608058ff0179b48060080def5000a04803a3f148800120a55dc006e08000df035408809001cd78008a2c0a0400280800de56e52b4803c08d3dbd0000848024080005960f4d48002039f8000ea08012bf0013548040080016108004ff01d6f5006e12bd10001608d336100003c856408004c706bcc4814408002bd00d4c480080d105c0006028c48005e0800d2b002a0c80022ea1280006080356f0024f4804008006550116dc804e080727f0003908074080c55f0016d880720808209004acc807804ad7c00280800175030aec8020,
  0x6ba990001408bda9d000028803a364be400ec08020ab075a348012680ba800120800ffb16fa44801e69d4a80004180001d13365080240800bb904cab880d2080044f032fdc80a80804a03001314818008011d10026f481e205aad003580803bf500c6c080140549e80012080a907000d3c80820821b5f00123080360804f87001c1480aa080289f00191080340338e800420804b3103233480120808ad70002a0802c081a281000128801208001bb08002e7020fe501080ede0c001833b7bc003c069e3c00100810a7b002f348008080012585cbc4800a08005d58c74c880560bc3d401180837bb900011482aeb3e330033a091323d00003c819a08019cf00a078810cc9c210002c751178006a080092f00efdc8006125ec800240803be105c490800e0800f4d3a4a5c803642c518001008002cf231df880620800bb9001c5480a6080052f006438802c081435d0000e0800c0805045002f688090ad2df800ac,
  0x813157001df480d4080785900044c801c0813adb000114809c08cf6bf000024804e084cc550000a8807e9ce03403800880cad0000c4800602df50000a080019106237c802a08035a1000d688032081f37b00144480ba080cc2b000310851a204ffc00260811e6f00421080580819937000b40806e044da400460800e9b002e68803208008f90072c4800402577c002c080a6990007cc8064080005305655c812635c70000080800347051770805208089b300da4c804e080006b080007f08421100180804627001f808014047648003001caa800300853cd50002a88048019d18003408015f70077a08026078e2c00be25576800440389f000940802a8300484882360a5ac404c20216e8004264f87c0022081a30900081080080800f31006d60805e0800dcd0043d480420802d490005a0810e080174128ab2c802024cde4006408060bf005e8c803c0800611017dfc804220040000322a011c0016,
  0x8006855c3d78804a40b84400400af4ac00c00809c9d000d4480d2083537b000120800e0804e91000a0480180bb964001e552898003408004630cbaf0826608122ad0001e48024316ad4006027f1b40018d6f3c4001c026d24007a68cc80001203d454005208013ed0036188014091b10007803f5e0005408033410491f8806403fe700002080187115584c80be0800151050af080680800925009160803604a4940004084f9c7000144804e01b5d0003007b5d001940437a8058e0800bc30041d4812c08015b503a49c802e669c48005a08015833300cc80320800923187ea080520800d8d009534802a0803167044238801411d2c000427f38ac00160802263001110801e0eeb3c0066067788004e01cbb4001414596400e4080fb8f001d9c800aac690800080304d800664caf54004008002930cd83c8090,
  0x8055b7001b3c81f408000e9010ec480780409cc001c080c70700012c80184ae6a400680800b470dccac800a080f077000138802408181db00042080f808004cd031fd08058080160710be408018d87290001408001fd007f2880b408006530c6500802205c334001a2e35580004080151f00c180800608023f30008f480e0029ca401c6080064904fff8805c0800b510099b080062c3e7c00820592e0003e08008e109f29c8222080041900526081c8080019100941081000caad001d6804134000a12471000363f3da400123b6ac0001e163c74000208001bb080025f090c81000614a9c4001c08445c00480642e400020822b6d00015880ac0800fef316a10801a725984000a08018c10009d8800214a0ec00280e86a4003008000a301c14c80783d7a84010208002090277208108080029514d7b083b40f36d800f8080337f002c48800608000ad0376c4800a,
  0x180df0005801ef0000540806f650002b88024080aefd005550804a23767c007c03b814005c0882d400a2080062f01b908803408006ad0061208042083437f00012c805422290c000608022a3024888804e10fa34005a080179b27b9588090328ba800b43bc850003ed2748c00222d54f00038094ef09000020804e08525af0000d4806a08082070009f0812c092208008408005810595b0806e081be11000c94802240eb7000680800043039520805a5ff47c00ea04f4f8008427afd002701f8850012c083adc50000b8819601e60c0038080cc61001414801c080112d2924ac8018027684001a0cffa000102de40000560800fd1043f6c806414634c007a08006a300c9c8806c083534d0006408064140f28003e0801a2f00d574802a64d9c800420802db309d1d4805e0801885048c1881f2080008b0caf5c806c19cfbc01b0,
  0x7a3d9c006010a664011c0800565006fd4804205e648003a757464003004806c0020080121d0012dc8058034cec02be08d3de9000018804808057ef0204d8808608008a501208c813666a05001ee080036d0276ac819608b4b800243eeb600012080b03f001a34800c08002c505bbb4801402bf3c00060800a211496f0804608161fb000b04800210c5a0004808000d30e2f1080cc0809cbf0031e880240e0e3000ee031cec001a36ad2000d61183ec002603e2d800169cfaec015e080006108005bf040d01010c080038f003f48802c08018d9004bb0801c2a3a68003e08007bb254e94800408000e30e070c802c46a7ec00520800f0b0150d881caa4852c00760803fbf008c2882420800fa1000f04807e019a38010c080a28b004d40801a94b11c000a0800773004ea8801a0801727001cf480f4a0d5ec002a08001fd063ee8806e09313402be,
  0x8080db003648800e16d0fc00240802e850817ac811a08003cb272f908028816780006e0800fb5000eec805a08013eb02ea9080540803c6b0075c8806008020c3017bd880400b248800120226ec017c43eb0c00340801f9d00b99482307c860400ae15ed28000c08b708f0000508090431f90004008008f50028b0800e3be13c001c0800aed00747c8002080049d4f6f58801cafa28000180801645026730801a085248700006480701dda74004e1138200008080011b08001cd02707100400801b23045c3081be0c8d6490000048390080a3510001cc800a053160008008014cb0583a08036080f9cd0039ac800a080275f0433e0800c080028160aa58800608a44400960813cb50000f0800226db54000a08001cf043c68806c12d8600078080202d0013b080ea080067f3ebf2c806c16347c00b40801c4f0010748078051e940020095e04000a08030b902e098800e083470500073c8064,
  0x828223000300822e080298f008b7480c60f1878001a080cdd900889c801808564bf00002c805e06e86800b00802e010437f880529cf41401ee2fc0f8006a0800223017cdc8122081aba900050080b408361b5000668806408030fb001950803e080306703ceb4808e0824cb30000a880bc0800d8d05b9c08006022a3c000c080fe4100049c80460804789003390802608027b302d46c803c0808c53005624805e0828cbb00057083863c592c00760ec0e8001e0800e7d0782048038080582700f59c802e080033b0800517007a71000e08096fd00e97480220800ed105f970802408015832faa988014114bc000281a82f0021822fcc002fe080bf870001a4801473c97c00220fb5c800126c750c0042550470004a2e87fc001e033160001608792b90000cc800e0803979017d58802a512aac0078080526d0003ac802803bc0400ea0800679004590803c4d50c80096b0547c0252,
  0x83264700036c804208071630007988032b5fa0c00160403f8000225a80c012408009fd0f4a64801408013af00a52c80300850f39000034800a080010d00fcf0808a0625d4003c0800089026a84805408032f90040a48006628770006808003c709368080404ed200006808008c3004b1080822719d4001a08060bf0256b880040801115051e708024b2924800243d9ce0003677ada400420cf4b0000e124a3c001808362c0030080207d05d14c80d66d9668004e1aad44024e08020b1018b2080de0808a3500a3f480ea08066eb00ad90827608016eb0197548004167e4400c608147050000f080021399c4003408001d3007dac801291c140002abd3edc0008270dfc00c401ae44022a02f6000094038658001804bdf8002c20c81000c4b873e8001e02bd34002c080024b00bda4800c448ff4008e,
  0xcfe9ac000e105ed8008204fbfc016208004ff006e40820ab90574005a08024410f5298829408000ad014a90810808004a34574408002082ec130001048012cc64a8000c080290303598080a8036a9000067028b4003c488824000608002570073a0805408091f900a4088064080011901a850803808105e3000dc080a00a66800026105064000401ec0c00260800c83002620805204eccc00380436b400220dbd68029c0800823001f9081060808d71000bdc8026085fe800722deb4c004c032d84010208ae19d000018802408003cb1c71f0800e0204ec00660805c39003f988018727d48005e08043eb0190bc814a080068500b59880320803037001754803688c98800340800f2500381080060800c731d741480020889a0b000080805a5d376c005808008dd013efc800208059030079588430130968036213013c0012080e0050012d08022,
  0x800b93007d70802c0802615084308804c0801b2f046440801e10326c0042b0bf80000c08004c11032d8800c080028308002a5006e7100560800cfb0640b480f01e9a9c0174080050904d08480e27d6fe8000caa0a00003040d2e0002008005d5cd7da0801c22b0d8004a04d8fc006a04adc0005408000490bc1a8805608aae2b0000d48108080f599000ee480de2df56004ce86a374001c02b74c001a080017b066598800c08051d302ff80800408007eb002d48801a080024b06205c80460800509a5d63880360800be10013a4805a08000d308001bb0f7ed9003608079d501707c805401fcec006608e2e1f00001881140801a6b059d30800e0800e75142d74802e0800ad906f978800844e02801541a8f2000360802e79000e1c800608001f30fda28800608099170061a4801e2d7f2000ce18a40c00040417b40026080364f005ad0804e0fc04400400800dc90021b4805602fa580022,
  0xaef4ec001801a1b4002c0800e7100f764810e08001e7063bb08076090002500003c804e020f28005c0804b25016d50809616e464007002118c01b81a008c001e080d16b0031588016080064d002d0c80b00801c0900c74c84a409b45c00061ea64800b808005d5010d2880020801a9300143c80ac045c0c00300802a8300aa6480140800101020d148072083f16700004080280801b31007590801e02544c00560866bc30000c8800a08002b3015aa480180334740012064b60005c080cd9300105880761a5ac40032a8165800780800d6979b3b881660802f11001eb48120c0cbac01ee2769400070080035f022860805008064c90025c0820e061b840018081cf8d000e348006141a6800aa0a28257000014802208000a7207e10806c5db83800622d8b9c004e436888009a080253101635c80aabfb310000cbb4498040e08019810a106c8016,
  0x8007510098e8803c08005cb07f98080080804c8d001310802a09a7840006098994f0000108018c9dca000520804261004c8c840a0434d8004808002410322a8c01e08000e5029414803a080ca37002208803606867c011a0800d0f15cca881ee080125f104bfc808208048ef00235880b00819bb50004b8810209303400060800515020b1880040cf630000808074a700046080180802e250042d080228353bc000c080083343d60480660801edd15d668802656fd4c002a0803991009db8811808000fb0187c8808a08003d12d3444806808254f3000e1482ca275440027c080010101a0a8804c109d70006c277b7800a20801a17003e1c80206984ec001c080114500756c80a402660c002e0800f470db85880aa080238309c25c80280804db10003fc809008000831068fc80180800eb100405c805a9f5610003c080048b005a488060086c8800180801af30020288036080846100042c807e02af000006,
  0xab6d6400180805e27009824805e0279a80090080080f01fde8807e0800047080006d135865000c08d54eb00003c80660d7538004e08003f104f2cc80660800853005fd0800c08061c700ff188006080f11b00030c800c0d347c006ea8287801783831180038108a18006a0362f400b60800e5900128885aa08012cd0e985c800c080010702bbfc802c07a704000a10000674288e080200800209012520801e08025cd00745480285f4dbc003c08040f902a6fc805a1294680002080064108ee64805aa77cb00016080026b1eec4c80360800cbb0be27880060384fc000e08011450044f08078b8f04000baa5f07c01800800ac1278e3481ba08001c11722a88062a21544000a0800c2f01818080180802e19012ab08354264588013282ac1c0158080014b06cc94800608015910c3de8807c0210f001b802e2a0001808044a5022c30802a05738c0046080232f00c5d0800c,
  0x32fd0c002c638c6c00240802b6d00062c8012db0dd80034024360009eb7b3ec0066080010101844880b209b894100000c802a0800577011760803008006df5c5a40802c08010390bfff880420800fad07f5c480460800593004f6882ae080008309a8a4813205a3e801d423ba3000d81235c0010c08001df043db8814610b2bc0070080006708001377f830d005c0bf29c00062bb8980010086926b0000488042118a64002608345b30008a8804016ae080092080a7b1006b2c805e0802b99007cc88012083e5bb00030c805001aedc00280800aa9003f0c801e08001a314d31880c00806607001b7880de3479c4007408370930001f481a417a91c039c0804bdf0009a481aa765b60003008000fb2e6900801e4e93d40040081b383001044803c080003b045cfc80483bb41c002601a8d00136cc77c4001233b760000802791000340800ec300d3688032,
  0x80ec4d0044e8801433a4f000180800eef0031a0800a081091b00077480320226d8001c08e8159000030801a080421900529c8042482bd8004c0391200012034e0c001401c144003408100b1005604800c08002e77343ac805c06851c0088080004f08000c113e6250012392a480098080254b000758803c1e190003ca2000005576e7c80f208fceb7000038838e0815aed002d9c8066081e60b0004e0804408029e9081b3880161c3b84003008001e731416c809c01d8740050080d141007444800608095b900fa588096081089d0001e480240cbe9400220801c4b011d908018080035b0315c0801408028130026c880280867b91000108819a408ff40016083d0eb000348803e9dbdb400c41b2cac003208168dd00188081bc1d23480138080049d016b5880ee08220f7000444825e18b400000e027014001608006078b498880680b46c800e8080620900d9f880c6509f6400c0,
  0x842dd9000164808257e148020437938000021d63ec001e02e1c0003408003b99243a8808a0800edb08af3c804406679c0012133778005a08007e105d4b480608fb36400100859bc900003c80622fb04000600800737011200801c900e580048080017f288288803608046df00f7a4805c080ee21001b1c80b809030c01620da76001e6080d6550016a4801a080125f00212082940800a1f07424883cc0802ba5002ea08024080079f0586a880360808891005a3481a20800101057378802c261a90001c869388000c046980000630447c0008087b3f50000448004080bf5d000ad48002080363700afe880040803ff1016c50800c2efba800023f4f64044808067c1007f8c80020805e0701b3a080040863a9f00010880246ecdf000780806e33001c20801e0803335014fdc80120800db7003000807208008330f6354807e080015b1a0520840a080040f05ffcc80fc080275504bafc802e,
  0x8000f1241b00829408008c300373880fc06bb20009e0800ce301951c8018074d3400487a5c3c00420800943006fe0802a080098f004c94808208057c50319688012080045d026304802601b3f801000875b2d000138802464bf900014080b14d00606881660800c410057cc80b69421900012a4e27c0072046dd800d2210134000a08000b305b4d08012081a99f0012fc805008005930eca04805808061c90002dc80860801159008350819c0800bdd01225880720800ed10022bc813a08021c10051a0827408033a30026e8800e0800a130071748010080004308001d3045ead000808003f500a22c816cc5cdfc02fa080059300f8a080380805539007990802208049ab0421a4801a03fae80070080010104e91880200800565080059f006d490024082170d00023080180846ce70002e0809a4a0ff400500800e2117c50c80460cfcc00032080060d01b3a480640801079003864800273cd50005a019ba40072080032901b6b88276,
  0x800241008acc803e1c4c30000606edd4001619c5d8003c080687100210080b608030bf02c99c801e080217d00d328807c08004cf004020801e080af750003e481284d10bc00540800c953f93c4803608000c7080011501bd41008208136f9001074801a0818b530002d88010080035f07fb78801a0800851019dfc801e0800a9f1eca58842c0800d8b205e2080dea1296c021c0800eed00dffc8004052914002408011ef02720480a208099cb0002e8802408080ad006210806008014590063f0803c0800f4306c2888056083313100017c8004038a0c004a0825009000fb0801e5cad94000408078970096548048170604001e0800b9b0093c080f608004e1004d1c804a24364000100801a2f00cc608018418830001e0e8fa4000e1c23b800060803bcb054dcc801022635c001201f878000e081875d0000ac81b40edf9c000c081f33f00102c802c08008f92f98e4804c18054c00660329d002b8,
  0x80092f00d2c480d208a633f00007080dc0801cb70279d880207a34f8010c08027350058e080a8319110004e01989c00202227fc005e20c1d800d208002a523b65c80aa08000710b24008078080187106fdf08262025e0c01a41fde2c0060081f139000bf4801e02e8d8000c1432b00002411ca400120f53d80084032740005a3d5f44003601bd60000c1b7768009408002936d33e080200800191084b20811808005d506ccf08122080161906735480300811a5f00029c807008002e313e1ec8036080002f08001e71878010018091929700003080a20d1484003e08003ad04b6b0800c08139310018288010083b10b00007880140598300012082caef00059c8220080098903ad64835a0800493017b3880cc06690000f0030ba000260217ac00100800a13981594801e08023b10b03e8806e08038350021f4802841c25c001e080019108003f5025c51000257fe540070,
  0x802c930b6084805803995401205467ec0006080045d1bf61881d0080a5df00120882b8080036d6d1878835a02a7dc000608005770e2f2880240805a8500a360801e04959400460801933000d388008033b180052083fbc500014480149e6e4c000a7bd818010a08027e303c1f48028080017515345c805a080004908000c5054ab100e0cd2a1000224a703c0038430aec0010080017b0508d4800c080015d08002d70434ad000804287400160800f59004ab880201847f800040800a750052e0807e0800bf500879c818c23f67c002a080975b000df884da03e8a400c20802bf902b1c082e608001910a1cac80140367040004080029311370c801472edd4002e0800d01002940803c080022301baf88030080155f001818808608001eb8de38c8010082b35100033c801e08005290652808002033694004e0806901003560806031456000768e7fac003e1478d8000408012b501a010800e,
  0x2fad80014111a000034081111700034880189c8988006808164a1000b78802e0800101020b8c802408183cd0004ec803e08795ad000098802408004cd1ad8b08022036d2c0006032520006802b1500052080043f013194803208004c700b46880120800419006e5c803c718a44001c080139101719c800e080cde5002c98812c0f59c00010080009704b96080440577b800040800d6908a0f080c606eb2c019e08000a70800427021c4903c61977240002085f197000068802a0803a67005ee480ae09d22970000088034080c4330090608102c48a1400320825fb1000268810808015670c9808802408009eb002c208022068034001208002d700ddb8806c2183a0001a1b149c001808099ad00455c8022604bd80032080481300e624808208007eb323eb08012080134f0149c4804801c224014607ad700004080159b0045188012082a7550001a48036080771b00d878805605c0bc000c,
  0x8ef3c000a0696a800440800209080021d0216b1001c048df8005c0830cad0000a0805808039a102217081ec080097700598882760811da1004a4c80da4fc61800a2080321d00959c807c082595d0009e48008025004013608000e306cf00813e0800cf106804c8018081302b00015c8038074e64000c08260b900077c80240b47ac0006036b98001808092c50009688028080010f0800139053179000608003cb07845c80384529b400340234b4008a132900008c6310280016080122900393c81b8080010703421c80526918a8000808022db004f28811a080058f62a13c82560f013802a03f2fb800500803c4f0006e882940800d21027e508072080118100e764802a0804577000d48800a038bbc001e055ed8003c0800347015f9080480a572000200800089080017508e82100540802ce3004c288064080064d0311d0808403487800960821ce50001a4804405b69c0040025df40006,
  0x9812d4016c080006b029c64800c0a5377d00000c84c40802ce9000524802e04fb780008027aa800160800133047a548062485138000406e34000740881e5d00003880060800ae51649bc801c08006790037a4804e080005308003fd05e21900506cbe480040b9dfd8001e25a6f400e0272444006a080ef270001f8804208023ad0110948008085dfcd000044807e08247090000688132080b33f00053c806c081c74500022c817e08003a901c5c0808646b8b4000408004d507457484da86aa380018ad37180078082bb2b0005e88038080016f080051b009e99003a08052ff00ba3c80200800e7d005564801808158710001e480b80800449167ab4808686b7c800060802027002a64805208004fd00886880260835533000044802a1c7e88003a08030df00b184805a086a25f00003082d2080017b00a03c8030080a91300101c801876b20c000a6a94b800200804eb30003f88012085129900003480300ab824000c,
  0x800c5b00dde880ce653c84001c019c74003c0800ed1008ab4803097c32c001225fba8005a0eb77c001a080477d0004c0805a0840ab90001ac801e06b810001c08978e90001088020080178d001c28801053ae5800140807673006ef0802a73cd8401020805d0b00bab8800c080803f009220805a08032f900806c801208003f11e368880ca08c4d93000024804e080010f052c38804e089f04000603b850005a087c069000144801e0800d8d00b700806c0c4968000c0801607016fb080300800713494d9080b4a854d8001e080036d01ecfc832cd7131c01aa08029f30d08e080b208062ff0003548098040eac010c0805527001cbc800c0802f7d00576c8048080351d04c5fc802022a8c400047b330c000c0804e05022efc800210aff8004208006ad072a648022088cf6b000060807a0801369015cbc80400b03ac00ba0802a9d0300d8800e080022303581c806606d3d0017a,
  0x62cb80174080011900e97080e4a0fc9800600800b8902215882302de9a801620803fe901dc448070080028781ce64800208024f70007608030084bb0b0001408366ad7e7400c02e634c001c0800083080029501bf6d000203a078009408022b70f4fb08008083e8d300038080100826261000120804e1204d4002413a2d400020805df10006b8800c328ba0004c4308d8001e2ba48400320800cf70032388022a35f3c019808108f50001a482c6080002f080006b054ad900b808099f1000678802c0808a850025a080fa0939e2f00000c80560800acf005240801e08052bb0106c4822ccc66cc004ebed3700020971e90012a4da2dc00420800b99297348803004057800382ca9080048dc0c58001603fe340008080074b27c16c8036080327b000f10802408000e91f2188803a0d4ba4033e37bff802d0aee78800ac47784000ae081a3530010748036,
  0x80951700a8f88064042d80003c2878f800081d59e800220816f6100090c804a08485b90000e080d62e9c14001e0800cc71d14f8803c0864dc90000c0804e03b7cc0050080023300b0a48004082f7af00009c8056080bd1d00901080160a77cc006c0802da1002094801208006adc7fc08807eaa967c00c20fab58035e08046d503159c803e0801a6b01c6d080486b132000581e8df00026d0e544002808113ad00030c804801992c0030086d16300003c801204b3000042066474001a090f86b000028807608057ef01176c80b08230c400880800049080042d0407f50014081f2fb00026c80e407b10400b80d85dc00920800071080015d03ec99010608004190a358481100800565003f1480a02e527c02ea080319f0010a88024c8cb60009c06c688003c840850001c57ee68001e4a721c000c083dd8900003c80724bf5400026080051708006f1002d2d002e,
  0x8f9c1c00066de58800060801ba701bad480361048b000240808dcb001ea880560bdc04005ac33a480012085950f0000ac800a0801d35026f10800c08459a30001688026397b040036593780007608cefff00003c80260806ff100062880160803533003ffc80300e115c0122088d083000068842408008e90060f08356080eb07006ae480a03174e4000201dfc00040036cc0002c0d9108009408016450558c0802a19d3ac001e080029506a8308024093c5a700001880500800d81334798803627eddc0006099e50000c1e3e0800460801979000dd4804e080ac37006150803e080085d1da43480a005d5ac00aa08005cb003200803aab11dc001a0b2628000601d25400460800097080013704bb41000ebdf01c02f4080edfb005adc806489bd04017608001377d2688802e0800a8b5caa4480cc05f96400bc0602a400de08000470800581044aa1024c,
  0xa3556800b40809275001ee081f60869c4017c08002dd005c8480d0031d4c03687b88cc00280802197003504801a080095586e1388058ccffa8000e0800edb038ec4804202475800f4aa967000083fc280003a03dddc000608196ab00030080263aea7c003a01eb4000080800259015a70802ad797a4000408041ab00078c8006073ed80020d403f8002a08b59400e2080d73f002670815208016ed002fcc82a401e3e4007e0fc828000808018770a0658803674047c005a098db802c8c1f1e80014080229d069520806008005ab0d57a0801e02b1ec000408042910057248072080115f088e48801403ddf0014e08006a1c397bc800c080055700b424801e05706000240806493000618805426175000380805cbd001540800a0519b4004e086c07700015080c01b855002961ecc1400d80801ddb05c5cc8040,
  0x8005a70f64c0801e1192dc00ba0b17100048022c0000100803dc100ba6080c20b86e2500000480582316e400e0613dcc002862b1f40116080059316f2708012080112722e5d480042365ec000e0e65d8002e498b04002c071f6c0004215cac00266dfe20002209ad31300000c8024b7ef1c000e1c5c38002e3f393c0080072f8c004c0f5cf4001e0800c9d21edd8803608568130001d4838608001195513b0808207ba5c05d0c2e6bc000e7a28b0000610d4ec001808079d50017b4800c0890fcd00002c800608cf3d1000050800a01c2b4000808001a502ec1c807c238eb400600800e4b001c74800e2499580034216e10005a080c293000bc4800e0801273005480807208132d9001c048078080290501926480644169f400080664f40022081dc5f0000908008080b53f004480801008020ab012d20802c,
  0x8000d31cd79481fe0802a25000880824a080022d033ec4806c08096c10015fc800c08025d900ca2c802408009e3002364802a080591b027ae0802408000e50262f880660d839c00721a0c88001a08cea79000014802208003df2ef6508014754c1800d2080030101cdec807208193db0011c0807208030ef01bbb4800a080011901cfc88044c2a74004ce080008914161c809a8cfd90000e0bb9dc002a080b8750084808046080aec500029480020d39d00088080277f004320809208087590006c481205928d4001049f6a400ae22c500001e0806785008bbc80264fe9580066cddbf4003c0800ce3005024803001e4c4001e093c8800180800b515e1ff8800408000bf110160807208000b308003c701d8ed015c031fec01443df16400420800409039648800808002a5136d08802e2fd894000e03d390002a080137b0078dc813008008e1b81a0c806c080319f00d47c84342660cc007e,
  0x89f68f00002480aa0a052000160203dc005c234ebc006c080035f083a7c823a820910012011e330005e1b38dc0026080eb8500048880045009a00012081857b000774805a035f2800a20800bdd5e0bfc827e0800af30c2048818408002f90173408018082188f000390804e01be94000608000a308000df0b70a9005408101110048c0802008004072d9980805a643b2c00360549a00048080002b08000e908f4d1000a08010af007f448054080095f002d8480b491b6fc002c090bd401cc082c09b0000cc80020507080016081aa71000144809227dbb800ac0820d250000f080e0026cb0006c08070ff004ca8810c080002b08001df0e4de1006808e5ccf000010819e46daa402b87ac3a400400801433000f0c8018080001f7227cc800c0557dc000810097c00281218b400b4080266501941c80120826f330000f0801241cd84003c3e86ec0068080778100056c8024,
  0x172e6800420800c1100229c80c60e9e28000a052be4000e08055fd0008d8800a0801459299bbc803c080442300801c8096048ff0035c0abfef1000008802408fb861000010805e0800e8f009084801e080037702431880b60c086b300000481ae08324a90003f080e0b25130006077b0900252027124002a08002cf04bb18800a14b194001e0800a1f008a48800c080443b011f7080200801391002e708064080112d140568800602108400720800e4b05ede88090080422f0023b8802a080009d8aadf4801808001c900915c80ae093c70f0000188006080074570f344804402d6dc001e08012fd000c28802842acf8035c080166d0707808100080835d003780822a0787f4004856a6a400281a39c4000608064090003c0802608033f10030c4800a080003d08001fd0d93e1003c73c3f8002c08000610ac81082460806c7d0038148006080743f0002a880be13c3740036080040905dff080741e0a28003a,
  0x80020b65079083a29f81540026d3d9c0004e0802a9709295480185bd384002408205090001fc801e08000252ae9908066229714001c0806c65003fb4803c08268ff00063c809c289734001e081f8b9000180802c080299b0d985880600815edb00240881da08006df003f1480fc0a13479000014801ebda88001300b3520003ccef5f80024080015108001a30187e10012029d6c002a0801e890063d880de744144021e807e300112080161900f9cc800c08028ed000c6c803c08004256ebdc4800e12fee00006225efc003a08044290007e0811c8aba98013c0800223080028100d0510014052bf8000c0803ec90039d08082088554000e06ab1000e4080486d000328801208006fd0047a481a808726a10001bc812808044ad047b9480a008033ad00990c80c2080a105003440800408002a100b5c880060806fd3002034806e08004c70128b080108b4070003e029b0c00160805aa9000b588050,
  0x801ef70ac7d0817609473cb00001c845c080070903317c80e408024cb0153d48030080010f07e9648016d0d2c800060adb2c00d201dc880054080060d007fe080120802a6b00d32c801e100001da947008002db6dcc00120c0508003408021e90042f0807438e83800521c7c1c002c08097b100d9ac823808000590830dc8062543508008e08036bb06da7c80200809ab7000ddc80fa08001b7067d588042092cac00a808000df08001f70849e5008609c9e8012c09d3603000010823208058730029ac80aa1f5c08010e0808a79002114802816161c00060376e0000808087c50008b080ae0803b03013ce4804c080077978e1e48020080f65b0001cc801c080058102963480c008000c5025b848026081abcd001438802208075fb00066c803218be30003c087429f00008882c8080008909e328819849dcb8000207dfd400fa06cd80001208092c500177c803209732800e20800d0f0038948072,
  0xade16c00100800cb90038c480420801c8b000cf0800808028df007d808006080170f0525c480047f8eac008a4eb4480450080009598a6d881229306f4000a0847909000060800814bf100006080d60f0001248018080157d00212c802e5efcf8006608001c120763c800e08015f7005cf0851c08017ff001118803005ac580018464be8000408002cf021600801808001e708002bd0099910012bc13e4002601f1e0002808007c305e230803608034690007d4806cafbdec02600801bbf001a6c80520920b80134446c0000ac05db880066042594001408012791ad7c480be080570100691880380855687000058800a080142f015c24803e07b0e800341f14f00008080006115dc4080760dfa9400026af9f00016080247d00354c800608000b3108468801e6b2e54009813219400161f74000008080007154f29080ee0802cff001bcc80d818aadc005a,
  0x805435000bb4802a4672d800a0080109104e13880c018000112ee0a8802a08014cb0187d48056080e035002be88016195cfc008408039cd001b0c80bc0806c5f0003bc801002e974003c080055d0052a4801a0800089080047f01a7810208080199702e7d08116c5c444007608aa46100007880fc080690d00072080b025b500022808001e70b0270828cba1c68002a0800827cdeedc80145eb0ec00060d0f700022080011b05c034805008007792194fc8012446ca80006a59d8400167b0930001829166000c89163f000400e5890000c080b8f7000e88808c08001f700b0e081b60803e0f0008a482c201cb9000b402d79800080807dfb000218800c0270e0000442d518003608002e704cf8c801202140800a40800095080051103740100ae66420400c00800377106f1c82aa080097701a370800203d30c011e0800e2106d47080e6080f2570020e4803a08000430abd50800e,
  0x7f162801320808bd9001e3c806e8e5d2800722f6234002418840400160803f59005ac080260a00db5000014800c566384002e08000df014d00802c0809e3b0002488006d8ef5c0006d4539000648515f800300800cb304d9e88008c60688006c08056e7002780814e0802a6d00efdc821e555ba80270b1c84801ce171a9c001c0800bc3011c94802c2a22c4000a0800b51173628801208006cd1f0dc48078030e94008a1cf9e000aa,
]

theorem S0 : RSFrame.seg 52065239000000 52065239998000 0x410400000110500114000114100000414410014410104104000000110004010004104000504014410004514414404504014514004114510411515505144501151104504154514154551455544555155514555554155555545455555555555515555555155555555155454545545555555555555555515555555555155555555555155555555155555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555515555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555155555555555155554555555545555555555555555555555545555555555555555555555555155555155555555555555555555555155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065238991808 0x0 D0 7573 = true := by decide +kernel

theorem F : RSFrame.finOK 52065239000000 52065240000000 52065239998000 0x410400000110500114000114100000414410014410104104000000110004010004104000504014410004514414404504014514004114510411515505144501151104504154514154551455544555155514555554155555545455555555555515555555155555555155454545545555555555555555515555555555155555555555155555555155555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555515555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555155555555555155554555555545555555555555555555555545555555555555555555555555155555155555555555555555555555155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065239 * 1000000 ≤ n → n < 52065240 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065239000000 52065238991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065239 <= b) (hhi : b < 52065240) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065239 52065240 RSData.cov b hb hlo hhi
