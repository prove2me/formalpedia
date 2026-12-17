-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065310
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:53:58.07462+00:00
-- url     : https://prove2.me/submissions/56c89b0c-6cab-4186-af47-b4b0f0149cee

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065310. Every even n in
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
  0xd6de74001401fe2c001008000711338548032080156b02a65880280805999013d88817c0822505000070809608036cd00a79c802e081a8b7001998803602b71c000208018d1001298805208007c306876c80784da48c00260804efb0059d880f0080a1290006b88072034c64057c02b8ec0240718b8c0010080f5f900189c80120839bad000048802c7e8320004c08000d33a17788084081dd59000b40802604e014007c095eb010000248078080013927302480060800337018c0080482000003d60f10800c080018500ad58804e0800a1f0031ec80181ecaa400080802f45000aac801c08b597b00003c801208013eb16626080545576b80006831fb4003201aa580018082cb1b0000b880122db8c4003a080364f0093c0800e081413d000304809408001a3080095f0094d500860d41500054481d480022080016f0c044480420816211000180801a5cad6c001c080012501efe4806c0591b41622,
  0x8617000e408e82ef000038803a2639dc003c084f42100021c801808000ad19d814803c080cb170006b4808a08020c50d29c08062044a34001668d69000080800241007940805e0ae5ac0056080607900bba88174080450501e0708550026cd0001294a82c00540801c19002c34801a080060d245f90800408106750003188006080eccf00495c802c0904e9f00001c805408008bf003a4c8004080204d0082d480021a07b0004c29aa6800149e13d0000c085ac8000c080472f0139408022082ccb1000714802a0800611023d48803008008e1277a5880360800805042e1c80e4080673700ac4481c40801229002ec4809c0809d270030dc800c1c2c4400d208041e700cff8807c08005178299e0802c153ef8000608090e9000fec802e02d1e0032c08006c5014c4882440860a6f0001808104020cc8001008014d502713880240800d1f7a7390802c08012cd0012c8806a01bb940026168248000a,
  0x949ea000a0080025900732080c0080179f088fe0802c0889983000098800a0801df9006f0c802c08036e30005cc805a564158015405f4000006080094d023b5c822e0802263000dc880208a83a8005a0750ec00100834f4f0005dc806e08006833d4ac8801e1f8e5c001e08010fd001c70801e037654005e90e388004404fcd0002a0e1dcc001008009c7028794802ca7e06400720800f0b001600803608265330006ac8006080002b0ae27880060805cc90014cc801201b5680070342ac800325b5f1c016c1637c404d408078ad00063c815e197ae8001809c8c0b00000880045ff7600044080062b555b68803a08dd7bf00005480180fba24004e42574800e608463c100017c810e080cc2b000230800c101098001c08004fd0e42a080080800e75045590805e0801aab0c3774800c2dc45c0054080006708000fb088075009221ee7000961d9ecc014a,
  0x8001370603e480020e5b68006a080005308000e5192fe50002080016100b2008024104728000c091d200064080064724c408800c0800fa3002040804e1bb3040098083d3750004f4801214ab90004608667a90001a4800ea29398001c080014b08003a10163b1007408021fb00b9f8824a081d42900015c8326080100300de588112bc418c033c05b1640006348180002408052bb001a28802608002e39756dc802a1023980004080228700081080c2080141b0d28cc800a97f0980002086af2100004c803611bfa8008e080003d080015b450ead004e21acb0001e08039dd004824808cb7ab44003c0c1d0c00520801acf06b7608098080f1d500079080602920d0026e0801b3708387480f20925a7700001080a81000029d6f7e080220cc744001e080010144286080ec080044908006fb006dd9008408176b300170082740800139108678813e0437ac004a08051250017f88064080076d00b1c0802a17f7240086,
  0x890d0001213e7740006081b3fb0008408014a644580010105108004a080013d039b24804608085630012a8801a14d944007c877a7c003c080b81900195c804208000e5080023b0726f1012281356c00ae0f67d00012080c7fd00057485080800d130070bc80120800359004938806608000712b15ec806e35eb7000160800b7b007074804ed2f61801020922e0f00002481800800b930093b4804404e64c00721b8018005a107284000a080077900f81080fe0b1d94005e01e19800123d6e540036080224f103578800e024d6c00360800265005e40805a0800d3f00236c80460800035080028d0cf90100444c17380004080148d00105080320222c4000408002b3b6384481140885e97000054830641d9f0010a0811bc3000194820e08016bd06e820824c088c621000048802004a7680036080eaeb0001dc80ae08222df000100801802a01000d007deb0002a,
  0x804a8700c4b8824c698450000c08040b700de0880040f03f0001e09f97ab00000c8030027e0400600803bff0056dc802008002dd249884803a080094f15ff00800c080008908001373a2d99003608025970c5a3c801a080031d01ce58801808005270144c8803c02252000540807f3d0009e880e80b74f8021ebc523401c028e18c003008029d50011ac80240ef58c00120810a330011a0801e08002e325b18c802408001bb08004eb00b035001e080294700eca081f40760a8000c08011d7040f60807208df9401183170ac004e0de870000603099c0002042fe00052624c0c018e08013c305d520812008004c114e3a0804613758c000c08004933f6eac8026080033701f61080962d962c00660883a0500002883b4080028d04b5b0820e0807dcb0003cc803c0cd77c00122d92e80080031808002228ebf4006e08037a301a0f8801c0800133068340809608005d500e2ec8012,
  0xe57340062080654d01dcf0800a0801a3518a2fc80600800f7f15fabc807a081be29000de880706bce0800600e9118000c080062b017430802a5f6c640032080059f019c4880ba08001019e72ec801e0801cf3144e0881da04a3b4047a08769c30000408006361cfc00220820b000240805a13006df8803005f958008014b748001c08000e563e55080d4080422f04913880460800ae7033fcc801e08048a10023a08002081ea570000a4802828c9d4004e0800dc7004dd0806c01d478000c0800061080006508214100cc0812c8f0039d88060080669b00a668800208097b70004ac808e08003474d7dc8800e14d57400460800e3500126080360800133169314803e088a5090000f881800800d812e3298808e887f34004808073930012b4804207d928002c0800859004d90816008005c9067ef082ac080090703ac9880380814bb700045881da080132d0281bc80a208004431d33f0801c0804f2d004fc8804208005d1006bf48056,
  0x3be60000a6f722400120838017000168801e08004fd7b474c80180bc76c002c104d8c000a0f6d5001e608028db023c3480e6a7e718001c1dd7800012061314005a24b6e800480815bb1001458801a01fbec00a008017b9159ef4803608005cf0204d8807a080222b000844812a080165500c9f0801208000b308001f3075775005a2966e8000207174c0042080078d1455b080a0080240b004710800c0800be106100880140801ad70019f0801c08221e30000d880200800239163528806623cc6c000a0802db500d7b880b60800aa90040cc809604d5a0027c0871c6b00002883fc08008ef05447080a0c56bb0008a0821f650002f4807e0802e930181e080680804723009ef0803c239638000608006f700b1c48010080564d00a44c80627ee2180022083e44001229f0400026081bb2d0000d4803c01e0ec00484338d4003408af24000c0801951109c74812c,
  0x64f6f800021e215c015c0806ccb00022480d808003f535cd8c80580f36840050021c04002e08405950001508002086a77b0001cc80581c8dbc000cd886640036080821f014538801e080074b002a0c80620b10e8003031d8280054080016f00a270807e03c97400700800067279c9c8030080680900eb14806e08002c502ca3880ca08004b10b27f480301594ec048c022b8403a8090c52b00003c802003fca4001e087b99700002080422662240028a6b00c000c080007f01c7648008099dc400280802cad00c984810a08017230120408058050df00030080043f06bfd0800852d7e0000a774b04003c080179f0068f4803e0802029000d488030080558500fea8803608050c9003ab480a2049738009008030850028e880dc2ac1b0015e0800b939fa54481141ec91c00f61ead2001089c4b7001fc0683e801522c5574002a,
  0xad1e0002a08035bd00091c8006080013d5fb90080720b797400220876acb00010880c208476830001ac802a081ad4f000400803c32e9d8003608027c50113d4801e0381200024080025105457880580801c2b0178c8800208012290019f4801c1c1994012e08000950202f081720a91f4013493c9c400d81b7dec01240806ca9000654804809ee5c0092887828000c08003df00c440809008168c5000260800a7ed73400180d9944005421ad34005a57888000bcc15818029804b8b8007206384c00140b2a5400400c8c6400240822fe50000cc807e08059b1000df880082b82a80012080315d019384801e71a54800540425b0002813d8e0000e033e6c00be08194210004c883b60802e3f01a1dc806a11a618004a0c4c24003c08072110025fc80fa08004fd007f68806e081ad770012ec8022c134580060,
  0x61950001e036c8400020800e1d04c270800a08193e100047481021153080050080130d003dd88028080bbdb0022f8808408002c5011940803c08001c93df60880c8083931f000398835e0813843000204821008010f10f594c8228326e7401921348080038080189d02b4a8801e08a9bc00361e6af00058085f8eb00006080080b49b0000a05ae4c00022fdab8001c05514000626b5654000c04919c0018080018d08003df00b0b500120237b00076447c6c002a080085d7f1970801208004cf00792c80ea92a70800540800eb9001170800e0417dc000c1b986c001202acf8004cac08c000b0080446f0008e0801808001a3214af0803c089db3100006884d20ceea400e40a475400c6086ceb10000c082400800e1722ecc0805601f4140012541250001608025d90f6cfc80020800371004040804213ec2c0024810b0c008a,
  0x800035080006b111ffd001208952000c2080314b00091c80a2082da0900021880280800cfb1911d88132026a0c03ba10953003240807897012e288066080020b24a6bc800e08001df025f40803605d3d400720800b233cc190800c037fd8002208000ad038f1c806811221c00660843865000038804201f8ec001c08034d3005fac80841f43ac006e12d1f8003607490c0024080268102885c8034080253d00c30c800c16e54c009e0529a800d20800c9d031abc800a26a990009e080042d073f6485f21e58b0000c0808ef70010f8805629c96c007c081044500444c80e612cef8001e01cd8c002408073df00094c8052081c8710008a0804e05e95c00203a1e1c004c08091f100023480200800061080013709ebc5000c5f11f4006c0803d2d001324804882f84c00c002859400460801d21020be0806805fef0003610835c00420925600028,
  0x614d74002208005d1003bd0802408ba37700007880081474580016080165500120c81b2042448003a0b34b4002428755c000203e288001e0800517080079d003b9d004618000055f2800804a082179d00023c809a08000a32a115880860801391000bbc802e0800f950387f080422adf44002c7f643c014e3a7ad8001e080957500c72c803808d014000ab7e74800720804c4b00168c8128080098f8d6f6485822a1d20011421a768013208041b7004204802a080c72d009080801e0805cd700b954803c0800ce51c0d448042081ef17000098800a080f21b00315c800cc5a33c001e0800eef082aa0802008019cf1fe860802e031ecc001e081a02f000a08803608119990009e480200846dab0000c48010081d4170015cc804e0800d0f0a7a60802409d5480006084e04008c080538100256c804608000e90512e880180262380030080fa97000468802a0800e1d00816c8030085f4c70001148030,
  0x801273171eb880140820dc50001f08078085000000a080715f007a4c8002080286706ce38804c08000ef16f8f0800c0802e0101273880c808032e900e72882b8080062b020c188336bed0d4003a0844cef0000a8803e29fc5c000a08007270138a8808a0fa76400ba6e13c0001807e1500006080006d080018502a29500145bac2c001e08005e7013160800a0801381042c6c80240909a2700003c800808377e70002a4804c0810763000b1c807e08004cd00ae6080a208005cb016824800654aef0006008045bb001bf0802c3c62f8007c08003554b5040818608000970e13248014080bf0b002aec800c0a0ea4002408016ed01ab948036217f40002e080060d002c4c8048080035f080062f00528d00c008006c5012c6c8014042254008808001c10994bc80365fce5000060800ac18b716c805a080268f018e7082d8080014b0a8a408366080046903e3d4819e080160900c2c8803408002955d3210807e080a4c3008304804e08012df0593288002,
  0x283ea0006a080150532acb4803c08004fd35f9348018080955f0003cc80440b269c0018080119b000d04807e526ed0004830dbe000a806cc50032e4a1594001e08000e908001d306e929009002b008002004f8080034082cf93000090800201ca74007c0802b9901cd6480860a5fe01000008800a40c3d4009cca4de400780800b5708df6c834e2076300086080136900dd8c80041d460c00380807a69000364804c08328a50002c48038911c8400160800665007d5880440667100090088e6630000d0801e174bcc00c608007f7003f08807e04474c00a6038fa000861a3654007c0308c40210080062300821480200815b3300043c804808110d70027bc8064343584006c02a0cc00b6095fe0005808035710094508038c38c8000181ae6f0005808005bf80f16080180801421105e1081b2022624026e43fad0000c,
  0x800595090f0c804208018d716f2608002589cac00420801e07039308806001b4480030080236b00185880b2080028d2712e4801e0800fad15d5d8803c027f600044206a8800ae08243730004fc804c167d54000e4bcf68006608000a3053f2c802e0800611a979a08008080b5d5000610811a11a92c001641ed7000200800509a2af7080421dfb6401c208001bb9ddbb88136080010f3e259c814c30ae4c00120827a3700014080300801df5007ea0802a146d4c002a01f048006c760de0002a04f804000683920000161dd6fc0012080048b095c108066080007f08002d7099e95019a0804f19001a9080be080078d31db5c80e46ed0cc018c16f434000808000b50800287047e850028080c9790078cc8024315c2400740800c2f001744805aacbf50007c0802159002fe881446723f002540801279002588803406e28000440801337002e78805a3b08540072,
  0x8000830800151494d5100400800b9b27f7b0804e0799ec001a114700015405911801469d25b401f803106c033002f614001c08c75400060803d21003df8803e089fe400160800aab82b6908030cb0bb0003c0d84c80062a37d94004808015d7012f34805a0801e4d09c31080581125000006167784002408017b30ec5a48072080071f0056e880560812cc01f6080d945007a7080080804c99030ca0800405f4780038080031300c5f8808a0801edd02935c80ba80c360000a0801fb501ee94801e0592b00006184c8c003013d37c003208006d905350080400800101011b80800205696c0010080059900470480aa08005c9092f1881c61cebf400600802ce1057d8c803c0801d53000834804a0800e570bbe50801c0b278800240816fd9000ab0855e08196d500078c810a07f5e0002e09be6b300000c806203b840005208001eb02f55c803c,
  0x71c70003033897004da0803dbb019404823a0801843008838800208033a3001b04809c05da0c00520801073003918807401a480000607241c0006080a22f0001b880b808143d70001988050510848000a0ba7bc0006080036d04d5f88008031d98003c0814a13000310805402e7f800ca080ee810001bc8038080009d096514802808008f5292b9c80180800061080011947e0ed002c08000e50237f4809c032824005eb56a280066062ebc002c03f0ec004e080252700305882140828b97000e7080f82a9620021a0301ec021c11108400201b175c006c1087cc0016185eb00038080052f05a440800603de34007208002830c7b7080042a5a78009808002f5004ef88004041bb000c208fa8cd000044803c16946c00280d0c440002080195100374080960800c6d009af480ba08029650722e080580800727007e3081040800bdd79fb88800c,
  0x81cbdf000540838a21c45c028408021c1006214804e080014b080065501bb99002208045a301f3a4803208006bb05012080360a640c0016080085f26c6b8801e080025703573c80689939bc00460c6e7000780eafc0001e0816471001b3c802c0cde2c000a3549a8003c080004f08000c706e9a1001e093ff4900000c800e0800943002578800a82b1ec003e9846e8005808002ef1d0598803e9c2c0c0040081f7f3000ef48056bb6d6001440436a800520800e2f00a88481265b12c80032ad2874008208037f70786008068c84bb000a213dcec00a208007bb003f88821a080017527dbfc8086145e6800c4032fa0001408008590370288004028470005a09f1a4000801bbbc000c0800dab08972c80540801bf700366480a6080b3cb00066080aa08000890800209258a0d00825190d8005608004cf003f5c8046080c6a1008610802a5886b4005c3432f4003a,
  0x80321d091818803c0805ced02a0f080680800c95216fe0801801e4f0008a080b6630099d480460b71b0001408000c505d86882584f8a580202080132702a3cc800808469190003a480ee0800d1f002b98804e0802cef020ed48056761c800058143790004208002c500b8bc802a08003a900589880260806e770002ec80880803eef000a5c80541d1f6c00421e3c9002120430dc001808e14401c24d895800100802b4b0008888044080099b543650802823d4e0003c180000b93b9b8801e08017770010d4809c08399230001bc8036609318008a080040f66b99480262b227800400d63380038ac464800220b4f6c001208009590ccab0802a08000b50a19f4800608016451ce2708018080915100210080561be2dc001843082c004266c3e00024108988003ab3168400240800fd3022794813808005ab01bbac80980810e4d0003f4809c08001f30937048202,
  0x200b14005c0261c4006601e0200028410070006208002650e73c4810c0800f4d00150c800c080c76300021c800c08036af021b1c8002080021d0eabc080a60800017080005311f9f5028208078790046b0806608008ef0de384804a02b8b002c20808eab00054c810a01d498019c044dc000020ba27d9000004800409a5fc00020800e9b03971080ac080076d09c28880080802b4f0189e8800402a5400018568890003e9e023c00480b540c000a08005cb1328d0801a01f1b400d808211a5000a0480880802485009204802601d2100022122d3c00560d9b4000dc08000c58bbcd88194027f2002082d123000f8081a80900082080120801a110f38b480ac0aef24000e0408c800280800e59008988803c071280012008007c9182340818c0458b801b80bb948001eba850c001e03c440000a0806f1100087c80020e04e80040,
  0x80116f001db880320800ec30115ac800a08004d594db5080200808699002270801c042be8001208004cf94afac80480810e6500018c810207422000b6080027702a87483b2628a70002088d830004e0505cc007804b82c000a01f170001e39c3fc0168098d540060087de7500008481dc08cbb3f0000148018080110509d9e480d219e0f800600800dab292e58802201ca9400060d2bb800201208a8000c08001c9080033d01d931002211426400240800e75003a74808c01f55c013c0800cfb009024801407a4f4002a080743900d828800a0811ff90002f48026085ddb500002880643e98b0003022e9f0005026203000a62b0794026629c258039c18faa0019808081890023f0801c080009503a128807408137e700049080940800d69038868801208070ff001554800208011d100ba8080100804e8501dee08006022044001425c9240004,
  0x42f84008408910c002a1b7a7000a2281124005a07d83800b008005090bf248801c08009ef02214080142657a8005208005cf04fe0c802608414af00009881620818841002824808808056d5000aec80500803c010015ac8088131b74008a080ba7f001e30808008228c50003708046a8f804019222c320033c0801a690372a880480e24e80038674df8002aa69474002a0803761011a40804810c15000a0033d50001808008e10027c0800c08086b70002588014906500002a0803f6500e2ac802e080078bb94870801a0374a4004c3b4d2c00c2080011908004eb015a010136020f3400560ba928014808048cd00136880c80b32a8002808000a70159d8804a10f7ec006c080033d01769c81c6080011508003590748810086420724016e18591800e40800de500ac70802808011a70064808096251d8400b608030df004a9880b8080244d0049688018,
  0x805789013f74817014e7bc04aa0801edd0189b081fc01c188000c07e960009c1ff038000c0803a4b0269d08068080b63900254080b2080325900063c8006080010707e210800608000d3014034804408006b901f3648012cd0168001805bcd8001eb63714001002a594006cab948c004295dc900032b36fa4005808090df00e7e4800808008dd05e84480480801b730185b4811a385118015a0800761019adc805408001cd068afc803c0c49d4001a0800239017840804819489004b009e410002808032ad01b7808020080e6950001c0802e21c924006c08001df00bc04803608002cf282060804808003fd1ef630800e023ad400040800067024d1481d60802831000f40800608a9b4d0000a48084080e243001144800a080051108009a3003049002601d384006425bec4002c1c4adc0024080174102c9e4805e08095e30057d880260800277455aec8040516ec40018,
  0x827c5b00021c800c0803bb90122c4800c0ba6fc001208009e30061b080320c57ac000691c2e00018080546d000a1080522f856c001410001c1035bac803609ced21000008800c0804f75000460802a0800f3100182c802a0942745000038802e0826939000dd48096147b70001808000e3080014b03e701000e08217f100077c8004080753b000ad480aa4ed588005208003f50476dc80aa0803e7704b35081de08005ad0089f4827c0821d5b0001bc819e2c4120039001ea80000808001df3c9170801c0800097763d88801e0801b9d005fdc8026080041b01b5b0801e02014c000c1619e4003008055b100ba8c800a08004c101eb88806008087a1004668809c08002c500be50800e79ac240060a4fb3c001233b9b00010080048ba407f080380800e2f0055a0802a08054370004548048125f540088088dc400180803db501545c80384032c4005a1a8a38006c08018f501f64080369c82e40058,
  0x5e74c0068664c1c01f8080e417005e0c8034080004708000bf6097d5060e080025908ab68801008000b52f15e880020815fa10005cc80100800b47036c0c801a080385f03eb3080820803e05004ecc80060800949005640803c080018d185718801205837400360270a8000208036d1000b5c80103b2464001881cd1400860800a85006458800a62421c000c08011ab005ab48018080147100b37c80d20800aed047bc88042039d8c003208004bd003d90807808108a7000280800c08015c10019a8802412b4a0003408145c700034880360800655012c248072080004f0b8b18800608003cb0f8c0480180803161004be4802402c73c004a08008cb00a090802205268c00069a6800001a0d496c001e0800af1003ad0801e0800853020dc4801208013d5004a90801c08002dd09d00881f40800f532c7e50875a4d235c00ec3bc95c0018035a7c000a1bc6c0003e2135bc000a08014b100a3508006,
  0x802e9d054d7480de0803b5f000780812606f1d40014a6e05c00300800cb902fcbc8042265f1800220411e4002a0802abb035730805608001cd080026508230d000ab05ef00296044c6c00820800b6f2ca3608044080316d00a7088054026ff0002e08012df01caac806205b2d00046080019100a73481a00802d4d000a048036080260b0879c880220d02fc01220801b6b00925082620808ec0170080025702d49c801e281ef00072080edd70028fc800a08027ef004cc8807e52d85c000c78438c0012080003b043080801e08254e900047480260a0cb800100809635000858806008007db088c98811a01aa6c0074080c93d00172480ba17f15800cc0802fdb00be708034080f3d70003488050cd8818003c4c9690005a0a3b74005e08eb0000c6080cd670002dc800c06d38c00180800b1b088a1c806e0817e970001d0802e08097250002f480120416d000a2,
  0x8009ef065ad8803e080074f04a39c80401553ac00aa04aa68000c17c14000220961ec01640811173001d2480a808016d900176c802e1d7d9800ea01dcdc001e4e6a08010e055a34004208003df004a2880fe0803623002dbc80280800be101f65c802c080013d080028309c7dd003a4aa240001808002bd2643308006085a0950000b480260805aa3000458800c08016eb001ea0806408020ef0a86d8803c03c960003c0ca96800c8361c580064080159100177082a2080002f08000b3391c35409a6f9288017c0805395009860823405a87800f65f82d4002208040610050588020080069d2cdc28803a1bc14400240801105205524805405642400120800029132cc0806201cc940034080142f044e4480200806ca90133ac807656641800120801bd7002ed48068080e2870001948046080803f005868806e0804f4900a8c480de4d9410001e0806e15003074810c08314770008c48060,
  0x805c47000478805a0b54cc004e065338009ac9501c00feb0b568010607b78c01160565a0000c04fbc8003a0802b7b00579c802008022090055b4801c0822c5b00036c8006081806700153080141b33c8007c01a010003c07de9800020671740046ad7258003608024dd000b6480260a60f0003c0720e802100cf9b80442080acd9004a4c8078028794002a0c7b300020081ecc70008b0800410dec80042075ccc0018085afef000084800e080035f0ce0a8801606423c002c080023b16efbc81a84a44d4001208008cb3309008018090dc71000030804a16b544002488d57c004286eed00058081e5210000c080d2080032908004bd0064d5003601ff50009808009e30096808004025cc800787002a8006808001cd99ee288076081c4a500099c83fe05c9b001200441b000284acf40000c,
  0x800d1300cfb4801e61194000120900e400240802a97007fa4800c0800a7f00db24801e080000721c000803c08006b914917880861f16b4021c092dc3100003484140ff3bc002211fd1800420801ba704e924801808015bb005034804e03c07800360800089080008b38b8cd000649b8d000180802149036de080380806c8f0081b08004290238002c0493d0002208124b50006fc8026080800f007a80800a080046901d4fc80a8080020908003a9017425001804b2ac000808000a308000ef80a9bd000a3442980030084168004a08003353b5c4c8148080335f0008ac808c2939fc00ee0800ed502ab10800208273f100008c800403c68400300801b37000bc4802a0800e1d00acb08096080119b00d80c8012080567100cb40805c0d97c8009645407c001cc16284000c7f95fc009c1bb124004803be8c01ec08004cf01233c819802945401ce0275a00032032c540012,
  0x35bc5c001e0d5d08044a10e1a400b4080096b00317480140910dc001231f340002a080002f08005db07e91500480ef6540010081d5630008048056082126b0000b0806c081618300017880700a6de80042b9ff64006208022910067108084af764800306e754800b808000b508000fb09b2390056ada9c400460800097060780800e0810bd7001d6c8030080a76f0007948028082d33100012c80bc39512c004c08002f5005b1482a803dffc01aa0800e5700dc0080fc055e58000c0800a6f021fd0845002f6f00016101904004e0d0ba800a40801aad00be4080160800c5b06621c805a080478702d420801895e9b00024080013919a1d8804408005cb009aa080240801f39009898800c0343000034081fbfb0000a880067994dc005c15d9fc001c08008c300510c801e08002a101ce60802a11f10c00200ab4c400880800a85734274802a0666480036,
  0x85880000102f1960009c08012730df27881340de8c0047408071fb008008800401bc300044c36b08002203bff40036080830b001278800c080002508000d306ae01000269c1f400be08048b900fa80808a0802e79017fac802a100000d08000618f2b79002608005b3017b9c80280800107080015d21195d003608008bf04bd508012080243d00849c80320803b23057218817a080025f5e87c481fc08177d300018c800e080031d4b8d808030b2a2a00070080059901ee408006080037158aa24802a080fe8f0001e080b405ef38009608012af03a76480c8080338302975c82260d06b000020801acf00377c80be03957000bc08001c90099e8804008033f10011b881763d090c001e01c33000220a4ca0100000c809802bfb40094080060d0028a4803e0800dd50db148816608c8d3b000084801201c818000e6435940004220e3c002408009d956e5cc80620598d80016080763d00de5481ac6287bc0028,
  0x80031d011ed880a6080103f007284806c0800737133d948008082b6df00006480761edd58001e04b5f4002a2f0aa8000c080094f231390809c059238000e0810fb50001248016098af000b403724800b0085b8cd0000c8818a03c5040062080012513c730815408009a30035b8814a080c091004b54801e080002b080008309e5c9001202d924000c080384b00275480c8080d4e3000614808a0802821002378801c1434c000ce0810ac003c0323a400761b00c000300745e00008080222b0019708034080129706d8a88098083f8a700006881980e9ae802c44b7f000018080358f006af0802406084800e80801231001ab8800c197d60001215d8e40084080010d08001c901c105001208260990002d080480800e270114c0805624524c038a0802f0907ab00804e08e7569000034804c080e2d30004d480022375a800540449e00004081762f0012a8802a4b96b40062,
  0x8010a51ef2c080344c52880042080002f08000e504bce5007842264c051e08002e72e6d7882e6080240b0027fc801e08002390800509006ba1001479c018006a082c75b00063c800e08025cf0006c8800a02b044008408001af0ba2dc802c0819963001d8c80b409286c003470ad3c0032082b20b0000a0800c0819025001138800a08044f9000594806e18fd18001c05dde000482cddb00074082166b0006f88006080048b1c7dec804c02a954008aa8abf000c033f0900050081dc3500019080280802e0700b400805c081a501000ad88052291744010408000c708001f701d11d005e0800a9f03ae6082cc0834b310001a8841802a5e8001a6628b4001001aae4000634dc580008083aa8700018880661475bc000c05d40c006a01f290002c0801279035698803a08009891e4b3c800e08180cb002258801828e3980222092923500002c801c042f9c006208076b50005c88030,
  0x8195a100037c809c537e5c00405641d40012021318019408009d925e5b0803a080509f00330c831204015800600be098002c0808951002ba080de08006d900fadc8018080665b00c064802808023dd00294c805a08000e9080044f01353100ae080083f2f1f3c80062516e80044235cc001840801b2f0021488018206ec8001a2ddf3400280801da5008fac80da08015b5001b10808403bdf800120812a370036a48034080103d08f64c81220805b1f00d68881b624f55c034c08bb240098080cd6300236c805a536770000415c19800360800b230094148032029b48005801d26800300801ab90e57e8802a080d5c7003f0c80200800b990015bc800c08015430cad5c8010940df4003e14fda00052729eac0012080d41500217880380904fbd000038807e0817333001084812a080023301189880321a5844000608414a700033880160801c27000d5c8032523bb8000c,
  0x806fcd00b11880fc3892500030c52950011a023574004a089cc4900005880f09fe94802be08103210010f481da08011fb002fd8807e0800047041d34803c0ad624015c08000ef093efc818608001e71839808006086a145000074800608004cf055b68801c0800175016fb0800601dbd400420803745001860803608004cd25815c80548bfd4c00746b01f400100800f2502547c8048080017f080024b00a37500300800e7510acac8048082e76900060c8198080008b14cbd48020080079f9a72cc84d80807a930049148006a365a8011a080187100855c8012076080000e08b8a6b00004c801208006fdabe3c0807c08006d90492d8803608085e1002784801e08007c9015c60801a0809f0500a45c806ac8b158004808000fb072fa8801408001752ecd20809c0805fc5027478800a080096b098ab4805615a61800ae0801693001274807808463c90000348118035e74018807f6840016102150003e08079ff00f1248030,
  0x801d2300080c80be0801cb501a1a880200eaff800304f5b7800582f6e3800860c1a4401002a017400a20800095019ed8801408098f50028f0804e354e14000c080bb4b0020bc80701d47d4014c02ac1c05b808063c10009bc80f0983314000a0848167000240806008068390235808006080227f0103ec800c0f61d4003caeb3dc00500800859236f3c8034ac03bc00144da97400a66fc1380002081444100268c8058080149f07a1848014080107b002ef480820d3f68004a5ad7cc0042047bd0008e02d39c00600801619002b44800c47dc54001e0803b53000b4080e0080119b007180814a6161d4011208003733ecf5880f0065e080014080c905000f40800408074b9019bd88002081f9bd001514802808137cf0002648062080116f1830e0802ed28274000c080af8b0035ac802a0800e3b001128802a0aac04004208000110fff00800c,
  0x8024b505772c801208039e5004878808013db4800480804cf100c2988648079ce80040545d4800747eac70003a0255cc0002356588002a92a9bc012a0807f330002d080e60801ec5002bac806c06cddc004608026dd023ac0801408153fd000238800a3980ac00360374b800240815113002430807408046d3000458800402bce000143f42f800701c630800449b4af0000608018e502159c80540816069000df48040080f599005bec800808005ab02fecc801c0803983000ffc800e04de48000608008ad00214c801004ef2402b80805e75004a4c8528080004f0bf004803016d8ec0014080405d040a148022080315d006600801401a998000c029e40001e0800cf700791c8024064b2c00540414bc001c28c11c008025cfc4003a23902800020800337008c1480ee01f6c8003208019ab05d95c80220220200026,
  0x8000d30db3488044080116309d2b08040080368b002310802c08adc83000058811207e63c00504cdd34051a06ee80001a075784036408691c005c619804003c080179f000d94813c09c39c004407c73c00522a6cf000021105c4001001e63c001e080253d007c50805013d11000040274f80014082307500068080160826b490003cc8024042c0c006221ab68002e08010bb00a02c8018080252710f56c8002080332b001b0880d208075890099d480527eb3d0036208005032034d4814208005516678a8821215ae14012044329400b83d9e6c01aa0800053080042d0306010006080b8bd00090c800808004bd2c35c4800c975c14000a0800565655c68801a1c8b6c000c416bac0042080102b05e1f880160800dc90b070c80a202c2c800060800125d8cd8c80746b1e74001203bfe00034a70f880014973df0000a,
  0xca5f1800420800419003b94801e0801f39004e18801a0218cc00120800425047f508024080ff8b000158801809ef080040080030100a4b8801a0abc74003c08005990e7df481080800e59007e1c80660279d0009a93465c00500800d1f0033bc804805b2d4003c08001e7061b348066085a7e7000088801c081045300177081049eb62800840801a21010460807e099b0c00820cfde0000e11af5c00460800eb7019788800c08254f500006080060800139084ef482fc080170916a00c83303e2ed400040814ea500141c809608364730001c8801a08005ad216434806632de78009c0832387000890803408004b100fe88806c080036d0044108072080489b002cf4800c053a9c007201a7f0003808023ad084ac080762819c40012080037700c7b080300801e950010b0802c08073df018ce880700d282800080802615001678803a176fc400aa0804193000640800a25d85c002a,
  0x80009d01d4c08138080014b01af1082ae5d6e1400720805c6f001d3080700807991000390806e03f934010c080789700108c80bc080055d002a44800408003b301f8fc806e0803109001120812016816000060800eb7074104802408007db028964801c96b9ac018808030bf07c23480905f04f4003481f90c002001ff3c000a0c90a80012071afc003c08000df12b844801e080020925a0d080da0c37c403100801115004fd480b00800ae50237a480521c83d8010e0bf34c000e052640001c080d247000378803037606800320805a9501ae3c809a08d3f0001a04818402ec152b1400420808ba900120080500ef620005e080052f4f701c802448147c000887463400580804a1d0031ec802c080c07f002464802408000b3085214801e0800a6f09bb4080640eedb800080f68080090801f08044e023afc00600806b2d000e4c8102,
  0x800943004e848026bda0d0000614f9b4005a0811b31000430800408004cf00b868804808008a500ac0880800800c2f88af9880240801e1707a75080047ea038000288c96c000a289470002a08034810315cc801a0daac8011204655402300800b93313ce48012046a00003008024170197e080240802bf90c49188022080031d008064802a36d440000c0a015800500818eab0012b8810c0808ec7000ff081ec0801e8f009cd8801a0847f690000bc80602801d4000608029a7000a28806c0804945000940801008054130002a0803c082b4950000d880da03c58400460804a57001758806e1686bc0064080188f001c748084210c2400c646a2b0008a37c74c0014101864002209544db00003080b4080013d08001610fa7b9004a2951d40006080109d007748800a163254006e9304880054396670000c1821f8007c080085900bd0080063410ac005a,
  0x29eb78002408022f7019530802c080d9a5002b1880520800e8f0042fc801e080095f6ad7d8801208004a30a9a7c803e08009890036f8809c2acc4001543414a8002c0807c73004840805e0885c75000054802001aa7c00dc0b1b3400140801b41000e7480ca08004090acdd08020080393d005a70808a09ccd5100001c82b80a172c0084080134501c714802808029750177b4808a08000df080022303966101a60867f4008e0800aab04ddd8800c08242b30002a0801808005ab0032708048080005308001b7399ae1007208220030006e480aa7fe5380028080265305eb4881226aec7c007e96e76801c60801f91004794802c504404007c08de94002a96bd48001a0800107080014b2d84450034080039702c724802a1131a8012c0813e91000360806c02c238000c087fedd000030805037f990002e08007ed0ce8ec804a08010392411e080ba1258cc002846bdec004a96ed3804f2bd2be40154,
  0x947e74003208004c107be088028080068308af4881da1b37ec0486081199b0014b880080e3ff800220800503017b448068b8c62400065d3f980018080023900b46880c424b34000241522c8002c080003b07e5208040080363b0357608192080ac09002bd4802608040bd004d5080c0160030014a0a4ac4000c08b5bc001010e36c000e502fe8000ad2441c001a037580000a07671c00a208003ad01e078812c435d500050080032922d7b080ac0afae8002608006fd05f4ec83c0081de8100132480e4da5f0400183bff6c000608001af996bd88004081096300030080329645bc0010080399b000804806608003c75efbf080cc080026b11eae880420800377236874802a0771c0007e01d58c0122080188f09460081f8080444500193085800807cf701473080540376380030025e4800020830a790000f48072080035f01af608004,
  0x3f7190005e17cc4c0030080b8270001ec8014077804003008030fd004cf4802808000c176a994803208128050001b8800a0800043b6cc7c803c095de4004e0b0910001a0383a4000a080271900c1088012438dbc00020917c000460807f6d000234808c080bf93000fbc806c01fc7c0030082021b00026c801201c6c00048abac70005a082155d0001cc805a080059f08919880221ecd44001830f03c005a3248a000380bef30004c0800053080013d03b35900480800b1b52f51880ba055ca402722fc27003b2084309300003c800e03a790002e087bbf900012c8066080005313a0e8803808484a3000268802a06acfc005a08002ab01b49080360800827013c3c8022048720001e09e6ac0032047ec001da080394100352c80f05cc60c0046945120002a559adc004e766d70000608005d5004cd4807402a68c0010,
  0x8022ed0064f4801008004c1005d0c80a250617801560801fff083214804a0a3827100000880f40800b7b7fd6a0813834d4f005a68d642c0066080050900493880560803b230008248054304ffc001001cfa4006808000975fd70c8016083c1e70001f8800e08001390ef1d4800c1092940064038e8c003e08005152c5910800c08627a300012880f01e6cb8003608003d10225f480160830b870001e0802001af200016080021d008904801e0299e80038080c739001658803a55245c003e07ded8000c0801d5d08d7408084080050b10afc8809674605c0012080005308000e503033900e208075fb0175ec80fe081ce73000ff887a40e752000240852380096559ea400040513e4001e0805093001758803c601dd0002a0818daf000294807849758c001e08000fb0170708032080025104e4e4803c656d8c001ea38f68002208038d503b184807e0673680014,
  0x47aa4009a08041f901254084320823327000534824e1c1fc000160d5b4c002c16e77c000a0801f0d005da8801e0805aef00ab3c80140658e400460800f4d003f78802603f1dc005808068ff000b048008032204006015218c001219df18001c4e5d9000120804955000da480321094f8004c0825b290001b08042080001f2a993c80a48594440012080169f034480802eb9e76403e494854c035c080085f705b4480228c772000380943c9f00001080280800977038160808073bbe000420800e3500ccdc8004025644001a08109790002e080a6080ce21000a2c805a838fe0000808044db00245080ee080020b012c3c805008003970933dc801c17b464004808003711ccc44800808016690106b4806005c3e4001e080451100418080180db310001608000610862a480141bef2c00660e41f000600802b7b01e890800a0801645004e6c8038,
  0x26e914027c080204d0f6ec48002082e9210002a880220284ac000e0800dab1055388024c480d0003008018b30dfe10801e0802a830034f4801e8821b8000a0872d1f00006c80d808039af0024b480200802db500053c80be0800e59303b58804a08b9a7f000044805a0802cad056050800a08008830139bc8044026b6c0006080031d01d608802208012c1047a848104080139d29fc8c80584d798400621d87c804c0080071304bcd880060800bcb021ad4806208002830198c88156080ec69001aa481c2080035b0c2d58803a080265900bd54804810000252ea1e480d229ec80001e11547c006874693c000679f1f800180688d8004e08294dd000dc4804c080110b18da7c80926571a000100809f53004740805a2944ec0014080009d19eac4800a08000bf0ca350803c9799380030ae4e1800060806ceb00081c80120853c800a8080188f19cff880a81cbcd800d2080085904efcc8188,
  0x800af10019b4803602ea50001202dca4008a08000673ea5a88046080b2bd0001a480b601e2200048026270002401b968003c08007f70073f080c01971b0002e080157d01862480840d9b84007a1f99a8006608002ab030b0c80a68233e00078080266500195080120817b930028a480c00800a1f0e3904803204a128001c14f01000200800e0923bdb080b20811603004d0481f80806631000354812e10bdc0006c0b3ed8004c0806df7004cb0800e3d678c00c0084f00f0000ec82340801e25013e8c8240082fd490001848030026e7c003c032c8c004c081da61000b94806602c0100048086ca19000180801a08000a30af714803c20a734000c0803edb038a0480282e188c004e080035f0efa3080b478c528000c3d4af0000c080615b009348800c5a1da00008177470004ea7600c00460800eef1440d8846286cc940168,
  0x3f2cc0008808022670dde50802007dad00010112c5000060802cdb0080048006080554f02eab8813e080517100cf0c802a080010f2c071880e0089467500003880fa3282cc004e082309900097880062477ac008c0800be9379c3c80cc0aa6e4002e08021af003d8085b408000f10393e8800405a090003801a26000466a050c016a083a8e300064080043942d800bc08008e900b240803a08004a36afe3c800e0b0ff0009c08054410138f8800408004c108004c700d3b1003808006cd00fc80801c080134310c578803c080028304275080860803037000764801c2fa59401b0097755900000c802608006830bcde08016a5ab8400080800089080028701cf35001828b8fc002e0801c3d001068805408001fd06993080a8081a6050002a085a608148e700011480060801675003378804a03791c00360b7f080012028e4c001e0204b800160ca3ec003802dbec0010080018d061a348038,
  0x6b23500006080042701269c8066232518008c1434e00066089840500001c802808015cd125acc81b208008e103cfe083ae080e0450007e4800c0e8324006001cf3c008e08000c7038310803e08094690060d480940803b7b0008348030118b6c001a0801625001b28807635f13c0050080076100ae1c8024080067f002b6c8088048ec4004e38686801ec0800119080058f01410100860845fbb0000c4800649b33800040805a670089a0804a080762d000674802e080033d08004a30082b1014c0802e850033688004175f5000060a5f3c0030c1c86c005682211801140802ccf006b3080dc26d888031a0858be900002c801c0565ec017008017f5010cfc801e0c2290021608025bd00a3f4809c02e52c00402babd4000e34fc3000460800445029664805608003a9080055100dda9001c4177200048a2c690001a5fdfac002a0800dc9006988807640b1a4000e,
  0x80103f0a4fd08044080016f0915e880820690540152080227500d48080c0080160704030080a0045cc000480863ce3000030806216899400580802d9d0169a480304c1cac0056850a30004c35293802f60a77a40232080535d000348804a0800c075bc634806008285c0016453408001e08055b101662c804e080073700537080200800b4730cbb0800a08023dd0be674802054a60c005a3dee080100513ee8002a0806a75000c3c8096029aa800262afbd400280800305074bbc822a0801241000e488132080a37b001d9c800a08007ed0972c0828a080044f00814c8040135f3c002c16965400220533700008080191504c900809a080033d229284803c0a15d2f00000c80cc080d033001a64800c5eb83400260800c7308f6a88006080080f65a614807208016bd01278880060d097c000408001bb0c642c8006080041b00673880324adc0400782b79d40352,
  0x80125313aeb08026080358d0006a480be052ff800b60c5590500000480b4b2b8a4068409854a10000148046080bf390010e080304ddc00000e0800c6d0020fc8030080289700125c80342feadc003c0e2b9c001a9946100046080cf6500078c803c047a3c00360800053092d00803c07ccc8008a894f54006208102370003b0801e080c76300335c8004080795d001ee480bc35b89400d60802fa501e5e8800e9d02a400ba0a0d775000008804c03ab60001e08065f301a16c80486668ac00da100004f0717a081242df2b803e450f850000e1000049b98a2c801091cfec01285095dc004c0802d3b08f82c80320818181000b688018080089b0213c8801e0805c0f003c94809a0800557016e7881f4080055d005980802e0b166c003603cfd8004a080165504a6ec803a8ccc10004a0801f390014cc80061a2f70010c15b2f8001a080b92f003c74800a,
  0x800e7d3a6f8c800c081c045001b8480069e90d0003e44984c002408018f5000a0480420811fe30002d8825e05ef2400160abfc0006608024f500755480180800e17258324802a0800f4d0177f0800c080aca90031c880140801d3f0017b0804e1ff8c4001c0801feb039f2480180811a4f0000cc8024aeb274000c04455c0020080098f1177fc80340800f950018cc80060800c6d018588802a0c6f6c007e041d78001a046cf4000408000df2c718c8036080f38b000a2082a808001af0688f0814208012df05e97482a6080051504cf8080b00c63a0000c0801ca514ebc88106236f1c001a0801b55000a58800a0800a1f00b18480d208015f701b51080c81c98800006084043b00043481006ae3fc003e080102b029168802e080a421007e8480661aa27000b60523e400ca080d42f0008d080140800fef00d9488004080769f002520809c098eb67000018802c74f650003c59ece80004,
  0x9ba54004a0853b0f000040801084b3a00050080002b080031d164201009a0800aab01655480443b8a440052081d03b001b6080141cd18800340802b000060ba57c001e16c8a8004a080101f000e0c804e0800b7bb38d18806408f7fbb0000308300082d1010002d0808603f70404c80804d2f00361c80180e890c003008005e702989c800408026290007ec804e080024b00750080140587a8000608008210025fc804808004070058ac80c008026ef02e8bc801e08000fb026180800c088e5800040804ab1012f60804808088ed0011d080a20ecb8c002608000470cd3c0804e3552d40018080135d06b584801c01faf4002c068744006a0800a67003ed0802a2f490c002a02b1e80032080ff71001e5c804208002e7061580807603299400240888c730000fc80360859ea5000120805c019f7801d4035c800282080aa6b00076c810e0645a002ca0800d3d001394801c,
  0x27721c0010080285b00252c80180804177018e64803808036af03913c804608005ab053718802a1960a4002a08031c7002e5080560804ed700f22480960812af90010d88028080f2b9000ee8803e081e71b000104801e083b8c700037080540800f43006898802808a0789000048801a0a0b14d000014801208575c5000040800c080138701e20880480800133012b48800a080022d00c714808008f8f40046080614b021138804407f250003c022e680090374c08001e08512b70000a4804c03a464002c1c222c0066080137b2a34a0843c080116f1fa058806e0800c5b1bc5448034080041903726c801208000c10800115039181000215ff040046376770000c0d0e4800060821b4500060c80d22776980018061c9800b00800f47002b5882fe08005f3080078d00422501f2444c7800140800d8b1d4370800c08001392b8b68804e084e0590001848006382330001609dc74006808002ab8bfb748024081ac950000dc801c,
  0xbf4d5001e008252b90010508188026200000c0808ef7004258802ad72d9c001c347e14003804daf4004603216000ce05f4ac01002800003c63eb4806e136028003408002dd03a380803c0807d59010b1880c808013ff0072c8811408008a55ff99080d2c0418c005201a478000c187b900006080035908c87480020800295065c2080a809c8ebd000010800a5450640006085b05d000030801a0801acf0d57dc82742ca87c0192043530002001b7300258974240004670ffd4000c01a2bc004e08000a708001af038d01007a08034010064ac800486b9d4003808e36c0058089cdfd000024802a0812f310032708074080590300822881c61eed0c001406851c001c080568d00051c8056314c9000060249bc00360800f170107c880646893d0000e080366b00793c821a0801a03115080867208006fb008124804e02e200000e,
  0x80078d3832608004080f241003bb8803608011d700cf84802a0d9368003c103e6000ce0803d9d00ccc482ac080269f000e5c8072b30938030401d880000e380e5400761201980006402a5c00d8142bcc0042080010d40b07880fe143bb4003608003f101b190802210c89c00f2779a88002208035650004d480600d9fa4000e0807f3300ac2880180800f4f405848802a09bc24000a1048b0003c33310800f608002930f396c818e0803cdf00991081120800b15589374811608016550040608106080405d02f9ac80660b56c8003c080004908001f71280110032080061700437c802807386c0056080013305f4b080640800595014c5880de080033501fee4805a0800d1f0032e8803e01f3e400240827c0d0001548102023890003c03e7280004080a6030005d08228080040fb1d7a0802c02b7680054080074b002920806c243808005e0cd614019e,
  0x163910002808003df025440804a6315ec000a7dbe18003c0835e790007e080420811d8300012c801208013c30b6658800c042ae0000c907a58006208bbbad0000148004080fe2f000444808c080a56d001864815a570d500018a0e900004e08008053496a480025a886000a608009490d6d1c80bc10a90c0142082364d00016880a408003a91563708060082a7a90002308022080124107127480440e93bc001602d9a8004e53529c000c093b1c006008015f700209480fc0805921011124844c3d64b4000608026b300107880100804bcb017ec8801a08046cf001fcc803c08005db139da480040800ffd005004802c8e840c00360803b450073d080d808022870121408016080015bc062dc80720d1490008008007510162d08028080206900c1e0804803ba3000440805fcf005f6880160ff06c004e0824ff1000a80809e080006508000ef02e66d019804120c0066065c480054,
  0x80026501f950802c7c311800180800581002938809a080183700ec64801a08086090108a080241a13e8000a01b21c0062d16600003a08028d506d43480f2080343702198880943e8c800354075d0804bc27afe0000808038050182508012080075701453c8040085003b00006c804e0902c35000030800c091f645000048809c0800097080076d01d4c1400e0c9968b00000480126f0580000608003a113940c806a080647500a1a080381f2bb0003a05ce8c000e0b34e0000c2f59d8002408000df01f7c0804e0800301280b1c80660804bbb002af8800a08001c1080038f00bbbd002c05011c006001c4bc00661885a0000c01f6e8012c8eafb00126080df5b0004fc81bc0810d3f0008bc810c1b966c002a08004b116af408014080036d00c818802e0800d3f008244805408052c300dcd4808a66d500003208000bf08003cb038b6d004e08094a5001c00803601db8401e00a861402e2,
  0x1c1a0c008c0800fb50a8d64804008beacb00006c80320801b65001df8803c080023300c050801809fda0000a08008db14031c803e08030b9058a50800409bce21000018800608013df0024b48060083a939000474804a1751080010080069d00c468809808062ad015d588030080099b028118801859f2d80042381364000c0802b6f00298480100800511004a648002cea3380036080e92d001484801e080157d0010a0803c0891f8b0000588040080ea890023888068084ccff000098801c080004304db2080020438940084082454005a0803c1f001060807e08021fb0006f480b43411c400163ee5f0006608474d900005481fa080065b00497085f20809145003e4c806603252000800800e5d114260800a08002dd00ebec800208018492823f880240801b05007d00805e08057070033b480b008049b5004114806c068b0c000a5bc6c800380a5f86d00000880280805197002b38805453ab70002c0e89e80094,
  0x2ad0400420807057004d90802216a07c000e38285000240834e490000e88172081039900048c8066080d6ed000708804e08000ad01785c8042081d8910000d8804aa3b9440036155d98014808007d30027d8802a08013af00dfa4807a12aa6000722c3b4c024a08000a702e398820412426000ae58286400060853eeb000168802c13d7200024060ab800780e59e8009002813800420dafd400284a0b8c009e0dc32800885f3358009208005510cfbd4800a080017b08001cf02ffd10062855a3c000c08006fb03e5e480940802ec30080c4805a08cb38002c0284e0011e04bf54012608040430024488062080a765000bcc80040800c07007c448018a895ac00181f410c002008038c90004f480126360580006082b9bd000484800c08049df01bdb4802a305950007e0801a891904e482c208011a5049590828807f98002be,
  0x24a7c00180b198c004201e280003cab9b180004081604f00030081580825a650005b0802e080151f14e7ac800e0a06e800186145d8008205019c0030c89c0400865dbc98009c0800283006e00828c02eb78017c060e9000420815d250010e480400800a39beddfc803202120803940801039004860803c68a798002002e47800ca080a247001f5c809ec8106800ac08001fd08e680803e0801bd700c04c80044c67f4002a1ef528000208058b500befc802815a05c000817b9ac00220802b6900510080ba08007510160bc801e04fa1000082e33c000842227480046080056500e664843a076aa8021a088c33500003c8108d4ffac00ce08003fd0b94388040c891a8001e095da270000248036084191d0003f080061f029c00680803ca701b02c80640800047092e5c80502862c400240810f1b0018048018,
  0x809b8d0009c48016064470004e0800595032c1c806808514570002d48042074a4000480821b0f0000b080ca08026270c5cdc80187dfc7c001a09ecdd5000008801c3f6780002a08228070007148008a9ac14005865ed34022a029e4801c80803517004b288084080349700278084c211146c000a080023b17f3b8800809d678001008093a70002e88024080032900eb50803c239178000c08025cf02322080200800a31002860800a36b54400240802ba500416480a2d0ef000110080004708000d307d361002e08c31f700003c804a080035508004250065f1000402d3a8006e08032b703667480040809a57002d84804e09b3e8002a080db3100636c8002083530002e0c105c004e0248b800360472a4001a0803b0300c938803408003a90275108332080795700068c822008028df02043c81d40800067032eec801207e120007e4dcfac000603d8d800080dc358002a,
  0x148d7c0062080531d006dd0800c08036d1003bd88030a346a800520c9a2c011608052eb003de88004080008b048360804807abb00006c8274c00b6082701300006880a8082ae11000398805a0801b7f08bb8c808408007bb1337e4801c0d64ac004a1a4700001c0816bfb000888800c49ad30004407dab80066080045501181c8402080044964a9388018dab4d8002e08056d5003534804e103950001e08009f5005ae4800e08000a30c86a88010080f86f00028880200fe7680058da55d8007808000e50528d8800c06e64000320a2f44005808025b1008c1c821e08019a90041f0818a0800e35001044800e024c40001604b654008a080016f0192008036ab1494001208006fb004fb0803c080074514cb9880502f3a2800460804553005244806e0344900028168d20002c04c9b800280815b890003a8808044fff8001c1217400032,
  0x8010030052ec804201d8b0006c080020b02afd88098b8a5e8021a01ac04004ea413480162080260b05d6cc80d823849400fc01bb040066080899b00126083f223b3dc008808002cf73dd54801e0801021002df0805008119cb0025d08012089a2850000c4803608001f7850580801206e08c002a07b158000a498abc000c08002f500561c8008081707b0000a4804e01b71001ce08006bb22ddbc803004ad94004e0a1048b000008800608005570030dc80103f7e9c0054083753d00006c80a408018b30009648280c7aa6c0072080538f0005e8802a59bd0400427d6040000e2293c400060583180018137c68008a023614003a08003fd0c2a60808008001a300d2e080220811c3b001134819a08002230077f8815acf26c40296c5ba9800041a9e80001e0800a49015a14800e0800b897f982880ea13396c018c54b50c0124,
  0x817fdd000248802e2b1c7c00260802c350029f080040805a850042488006080010701260c80320cbc08001008005ad0976c880c2080089b08d0bc807e080005306b3a8802e080001d75b034804808007c900687c800c29b164004415f47c00280800409003b648012228a08001e035fac005408036bb007ac48006043b48005408003292ecc20801e01d0f400a43cc574002201ca88000c14b1400042080033508005f300594d0012086e4610001f8800c0810439000780803008007ed0238e0800e081fc330004fc8034080020b03d17c823004c72401a810000430cfe948096080051bd5eac0806e03575c0204080df850001b4816e080013918b500802808032990422708054089f0070000488042080032b0e95d4804408007d300de7c803604c690004601abd4000c080017f00df7480ce0800043036970803c08001850800329027da9001208169a5000854801e07c41800222e9bfc00565de248000a,
  0x812eed000160806001f160000a01ac4c001208007bb8e2dc8800808000c5016058801e0803ee1010e1480362b0db0005e08001fd0329dc80ea4b02a00192080010d042bdc80120800e354054c8801a06f5d40066080098500179880160800b6f016e24870844bd7c007e080006bd7eda0807a43ae7c0034954d8c000808014b712901c8022082f31500021080085bb9a0000c084de990000f8801e46e28c001201cd98003a080ea4d00012c804a0720e0001e0800b9900473c801e0762b8002e02e4dc000212f14800780388e800060800dd5004f04807808002950225bc805a0263f8019e3cee94012405ee6c00600811bfd0015cc808a08000bf086730802c08da491000058810c0800301143ca0802c080b6a50031588046080ae6b0085ec800e0817a0b000f20807010000134e69c080980217900264081e121000f88809605df4400cc1270240006,
  0xe7a9800069892a40024021ad40032080018d051c20805208182c90008c48006272bb0002a0f38f40014d87d5400543286640078486134015a08079670009d88084bdea60003e1ffdd4047a08006fd5b9730834c0800a81001c388018385d28001e0812805000a5c800608034370008a080060ed42c00200884a9700001c803a080004f0800101035ca1000c08004690127f88014080594d0003a08046028b0c000663cd9800060800f0d0021b4800e0800ae746a4208070080019903ad408026a05ee4005e08035bf00fa6881980800c5b010e78802c08002392794f08012080326f095c5c80480800137064dbc800a080c7750012a8801a01a48c007608016e5074778801a6dae9400ee08003ad04d89883b610454c024a0808663005358807a78e6b4012a08000610800185029eb100060e4f2400120800115080018d133d41001208008ef003ffc80180800b5d00216c80260f4ae00060,
  0x801387061174802a08121af001810801808010f30463a080103eb20000026cc22c00100c587400500b15cc01f61f41900198080370301836080200804a1d000be0809008084f7000a40804e08008cb002f5c801208022e103700080360814f950001fc803658f0280036535724006408004550767948114080d1b1000174819a08020770049b880c40815ba5000e7080a40800557035618802208d60d9000084806208d2c00034080adc3000fd880124fcc5c0062080277701d41080280808ad1002220803801a0f000b4059228010209e93c04a40219bc015c15e054002208023d5060300802a08008bd1111d4807808133630008dc808a0405480020d603d8001c37ec30001208004bd005ab4804e03fe70000c08000e9080047f044a49001208670c900014480020258500016080448300363c80086d25a400120586900016129bac00440804f070014448082,
  0x30dc8002419c7a00018080b7a90006308006072ad400025f7260001e080526100472c80649254dc00180c8c040026081e2e30002e082b029dd80011608003379ee99c82467dacf801240801b9d0022808024080706300442880b008016390050a8800a080acf700900c826002ab9c000c093494006a0d2258002008017a50012f8807e095f62f00002c807801b0c4001608016e1007440802a0444840042080330705c928809608004cf005a6c803208005510a9b888046055bfc007e0800ec300a0b0804408001f7080047f00a6d9004e0801c090a4bb480ca080f1370003a8801208005294c494c8050080090700af3c814408004c1bed92c80a6080055759f88081da08216170002f48290d922540016180001158c680802008072fd00afc0805e08cda5300008481260bb818018c0800cf146bf60805a080033d0072e481b00198840002080035906516880700c661800560827cf50009ec806c,
  0x800281012c5c83120800b931e5ed08030037790006c02d93800040ac950003c3802c8003844c39800ee0801b65017dfc82be08001510211b081f81e1980002c080fceb000268803613f744000c02165c001008024f7008f34801e0800a990016f880480801cf301d028801e154b9c0032081003f000478800608004271f6a2480a2023f7801c004b3780218082ae0f000088801c0800e7d001b608044080069d02636880040818ce30004508026080058f003464809608005cb21b918801208005f3718f548052082c14300021080c801f280003a082746d0003fc800208090c1000598800601e21400460835e0100051080020bc6ec000c027fd400460420480030099408000e08ae8150000ac80b20800035080007f05545900f009069070000188138080137b00259881b808017d50088888072081a3710006ac8228a198ac002a4b43a000960800ae701ad94803c3f359c000a,
  0x806dc3000f38801e08423fd0001c48012080e8800660dbafc0028080014b01722c802c08259d30008a4804c0801e890016ec801893ca44000c1c20b4001e130128002a08001bb00f8c48080616c6400223f4fe0001e0807a650195cc81aa180ab000501556300124062fb8008c3291d000e2080569b00a704818008058a901a154808a0803df3000e8880300b36b8014a0802da901536c82529ddee000f0064800003893bef0001e5f938400060800d2b00720880360e1f74000601c370000602fb8400360805381003de8805408022db0f29f080484993a0000a0886d1900012c806e08018df235cd08076361d04002417c00400320c02c800d008efc8005c080227f01c6408064a48248000e0800133177a4c806002350c009c78b1bc0012080043f005e4080540801c2700aaa8801e07ef4c0024,
  0x800be1157070803c08002ef032d98800a080046305abf4806208002930077008060073e4002ca0806b050002b481aa081631b00047880240800329a4abf080e802154000440805f990002f8807c0805fcf001ec0804208000c102475c800c0594e40042148e60005008196f300040080420c7a2ab00000480ee0822799000ea0809c080003b0800115063b5902b4028f000052c45b04000608001c1427830803215c254001e080d23b00059080160801fd30a1e8c800e20a248005a12f97c001c08021c700315c809811b064000a3084d8001208040a30077f4804e4892e801380800b7b0550388398114788011e5bc43400560d6310005e01e32400200800d3d0071d48004080305901958480680814347000224804202099800ba080059503320c83d20804a5d000380803c08000c12e4cd880160f5ba4001e0389a000d408336230006888016081ae8d0004a480068c3340002c,
  0x3a5410000c16c078001c08013d90019e0803e10256c000a08001916f87f08032080036d006a94803c08158690027a48244080294702baf4809e7febb00030080016f0800449026931008e08002e300767480de30e1a8003602c37c003808007b5013d3c809a084fbb50002b88032248264008408717b30000dc805808062a500039c80200eb38400406ea684002c0d319c00660800d8b0ffc5881a40800c250056e080ae0800107080011503319d000408012230d779c80360801549009f9080b408bb4800420800119989274847a3b1570015e08104bf002dec80220800f670f873080380575c0004c0ba2e800ea03723c00624093f00010080095f0235b0800e080037793eefc80760800a2101f8d8800c416f1001f20830f400020a8428001c039d50006e095b1a3000014804e0800455035e2880180807bef00120880a2054c34004c7c3b0c002ac53f880044,
  0x1fe7dc01de08018f500142883ec08004b100e11081e6080007f0ccefc805208002a502cb80802a0fe0ac003c032acc000608000130800137235939004414bc6000220813dbf00011480301bfe04000c080050901c3d48116080091d003f9880280c4d8800121cbedc007e4c6a280018092a78002408089fb000ab08068080a7fb004580805a080b4c700095c80fa08321190000a880c0080008308004070208c9003c080010d04f920802c0800551017bb88004080070900e280803e093f7a500001480482185e4000602367800f60678ec0076941df003180b15a000120a9d7c0032081fdb3000158800c0807fc900a1c080221c575c000e58ee20006002ab60000a0807ced0001ec80740809ef900151c803a1df91004c208010a544e38c807a08018b915dce8801625a46c000808000c53d1f1480061c0ff0000c2518b8003423f9d00122080340f00a31c801e,
  0x156b20001c0878b1700004880740800133281c00809c08024bb00098881f2030e14002208002870ea660804208020b100231c805a0805083001de882e4080585d00a16080340386580012080004f0b78c480060d7fe800060320dc001e0800083080082901dc410062081d6510000948006b4dd300042080064d03297481380807d402440800a2100a47c80420867337000210801e260a6c00540814b0f00024c8030257ed400140800139080017502adb500220802bf90027c080441757480052084b3a9000054828403ded400fc08177e90002bc8066080238f0c09088030080010d08001150e571902c401e7a0001008006a10b154080080e62700084819d58000a17448c001808000c108000f1052b9d001a080164524a85080100801b230121b0805ace8fec001e10d2e0006c081494b0016688066080007f0b4b7c805408bb8f100006c80240284c40170082b82f000934800c080293f0297d4804615de480002,
  0x187668008c0a9160007e08075eb00797c82920801229001800822808006b902eb308018081023b000180801a0811cdb0003ac8022080079d435348805608034c9009f74802a073c480046080079f005e5c803008cf64019208006df002b0880206c62c8004ebe70fc017407b8d4001c08127a3003894809e0800f250049c080120804bbb012e0c8036080059300abb08106428fdc011608085fd0025e880a032cd4801ac0800ef90915a080a22f548401ce0800e590140808004054168001e83e05c000208008271fbb48800a080051b031f7480321b2ec0002808054490002d0801808000df144540802408080650142f880cc080009d08000b5153c6101f408002e308006f1005b5900d63e2fa4000c08002ab007c7480bc11e2a400c00801e25127f64800a12ff4802deb05e04010c080c455001d9480260815dff002f08801c080010135f0d080362df4d4001e08136850007388006d4b4f4003e,
  0x8017b3001098807a03b7f4001c259a6400024f283800ca08005addb0384804801d0dc001e08010a508f6e8802611d28c004c0840c390004bc800c080037103c65480020fbc7800460aa094000c080041903e3348042178a40000264b7e40028081c14b00014480c6080085f0f0d20806e09f226b00001481063cc888014a8c0bec012c7c69d400a20accc800360800b5d0fa50c80b00db334004e0800049100008b0d92a1001208b3c7d00001480400802aeb01f05c80bc080866300ff5c8016080048b0349c880364a03f4015808005113322cc83583f06b4008c08006bb9e6c0c805a08001910164008024080285b00a53880d808065ff00ae3880583f7098000e3efda400a20810d210000f880ba0800515118c94800a08000e302eef080486ea42000380802225000c10800405191801e00800b9b22e948810a3a3da40004080d891000fe4800608071510019808024,
  0x3378c007808005cb0036fc819447ef04001e08001d3080077300cae900280801e8901fb78803008000fb02c8f8803c080028d0ce4f0800c7b7a88009c67fec0001e080d169000cfc80026347000016047afc000642faf8001a081c0fd0004e480601b88ac012c2a065c00160804fd9000930802a0200dc02e49741dc00ba08040db004c40802a080fe5f0014ec80ac0800e5d001aac803004b66c006008015f70027fc80547e3594002608000a71b2600803c0815ce50002f8805e1c03140044582a6c020806c36c0182080088320209080fa524634005a08006f1002bc880500a2ed80010032f58001a08000f108004c702236d00840f412c001c08011c3004524800e080524b00311880c408000970cbbb080b452d7a80002369a7c02ce0714a8003208001b108001f701778d008a080037108007ed0054d10042071fbc002208051b900a008841c0804c33001a90801c,
  0x800be9093d5880280800a8b05d58880080471980028084e61700031880240f4320001e080029300a9a4805a4b0990003c5d817800540800c77859a108026080022304784c82c802cd24000640a688004808006fb0335b880a2080085f28299c80b6d541680030080254303d64880640599400080080089f1ea3c0809608f621d0000648040080664d00c1a48042ca5d500018271fe0026601d14c011802dbdc01bc08513110000cc80141f3e8c003a08007d300f2d080200805a170003b0801e082277b0000a48508080266f0239c480260802a25002c98800c0294a0003620d724006408019db026b2c803c0801183029fdc8032380c90003c9b1098000a08030b900273c8032080038f029f608040085a9f70002a080aa169094000c080004308000c125394d001e03ab38005810a14800140825ef70003e0800c080005957870880a00b047800366dc05c0108,
  0x2a774002c08c6a2d00004c801017f99400ae080032b9ac4588038080186700bd8880121aa814006408ed1c000e9bac2001f005e680040816fe90028483075800540b49400022060474001208007cf16f8788008c516f800280800a990492d8805c08000c708002a110bbc10094d42de800780800eb7002ef880360803d3f005dcc802608001df080024b04e6b10030cdb0d00004080cc890027a8806c029a900008151fa0002e080bd17002b7480921bc6a000120844abf00004480061acf3000400800d8704eb7080140801b3106bc4880240833aff00008080ae7beaf4002208004a300bee082301f8e800088080015b08dab080c2081c8af00050c80c62243e000460800bb7ab840c8026423e0800be080ece90001ec801808003adc45d14807e080002b080006509efa100fe0fbbdc00161c22e80122a7ddb401140437ec006c080026b049754816e,
  0x406f800b6404804010e08047a50192d080c008009ef0348708196080003b0abd5c801808020c3008d3c8006752ce80020080cd6300273880120800eed012b4480c0080061f002c2480ac656964012e0802cb70008f0831e275fa4004e080158f00714880040829e150002108036080015d00dadc8072278820004208007130026048032084319f0000b880280803d370044b88036080244d0b2b848074082adf100020c81422ea4f000bc1746b8001e113bdc007eb1b42000060806a4b003994807008006b90066fc800808023f30019b4802808006df1cb18c80900807af50028a480180802e3300b7e4805a255390005c0804bcb001bf8804e4d6ef400400e20ec00fc0585e400f83a77ac011e0800c31208c9882764ed614020011383401ba773628005609d5a400400801f4b000c24803e031f9000ea6d7aec005e28e0c0006e0802221003644801c,
  0x2c03280042701f3400022e715000a8035020014a0801655081a2483d20888861000098805a2f03cc004c087b0fd000144806e661f40002e1d7a2c00300824ecf00009c80240800fd92ddd948018080438b00525c8068080529301747c801c08517c9000384800c0801c8d00932480480759e4006c02487c00b462628c008a10e07800a209345c002608120170005c8800a080265900210c809e0944d801d80801bd900a1b8803c080028100a500802a0bba4c000201e508000a080058f252954804208008dd079770809e0813139000754828e083861100069881e0080137b016538810002f7a801100ac378000a074e14000819e404008e0af2a8004a52cd7400b237986000120805147005c1c8050020abc0040080577d02526c8078095953500000c801e02bdd0002408000530c1638800c8a297000084702c00094,
  0x80d7270002ac802a080022306261080900333f000260802afb000f94800655b5f8000c9ec5a0000c01e5680034080b15b00642080bc0803bf5002ee881fc07035000180802063002ac082ee0800a6300372c803007b2f4009608000711770d880142a95f0001e08011d1001eac804c0a4d60100000c81820800f950dd3c881840883e8d0000308008080436900104080940803cc70350b8805cb33260000c3b1908000a06dee4003c6f52ec0002081610b001708801e03e3a400220802d3b000fa880c018a4e800660806b9f0025d4801a0c9bc800fcb53c4002440805a7f002238802a08061b500ab24802408001510b5974808608002835fee5081181f326000381c72900066100acc01ec02a44c01360841d0b000060800808042f1009fb0803a0def3c001e0acf20006e0802b99006fec802e063eb8004e08000e90676148020686aa4000a,
  0x80008b1e363c80ba080a469005880805457f018005608012b9002e84800c08025bd00ea74803440ebdc003c6c2874008408860e90000248006025da0001808000fb017eb0805a01d1cc008076156c00de0800607016e8080180820a1100007080040832b3f000138803073822800da080aed10011248048062944032208016c3001320800609a65f900000c8048086fc4006c1acf64002a08053e9001068829408004c1243ab082be02f1cc002a0804d6502d060803812ecb00016080132d00126c80021ea700007c08000470fe4d8804a5339a40016269628000823e3180048082315f000568801c0804bad0003308024085491d0000a88002080013d0d8d24802ad97d500060921430009012adb0019808006df00424080224e699c0008536b7c002e0800377041f108020491e7000300802f4d01b01081b0080728f0063b0810219fc040064,
  0x1506880012080150b0053fc804e08011fb002fc88078080d393000f0880522f20ec009e0800cb30b109880ac02d3c00032080183700a30c800408003370696fc802608011450082888006080160f000f94804808016db0097cc800c1bc304001e575c78000c14da00004e0800ed50bde74813c02ad5c003c08057e5000dec811c0802b31002b6c84ce0804be900fda080280800a99010bf0806206dc5400040541a400146cc1b4006a0b6b98017027a0b8000a045954000c080064d434a54800c080017517dd44807e08000c517da08810a087f8ad000034813002d8dc003c048a1400b0080445900083c803a0775c800260802b6d00ec5480340a7cfbb00000c80120830f0d0000f0800201bebc00282b3434003c4db0bc00b0082e3370002148036080c4d3003718854601beec001e0b8e50001c08028bd000ca8806c08004b15534a08020080002b0bbb208016,
  0x88d51b00006c803c080033503ed24803e2c5af0000a24c684001a080006b7fcad880120800bdd00e054800c08006bb02deec8030053344002a0800c610247e880ee08123dd002dcc8002080e8e5006928800c080501b002420800a03147c00060802135102180803208010c900a0e48018080036d0bccfc80f0350cd4005a9654c80084080094d00673080dc08315eb0009a882e2da408400080816ac3001c3480e415ed04001e0973c0001e0c3761500000480420800dbd00e00080b4228578002408000b308000e501a59101d808000e308000e9090d2101b008005771062c080aa366b3c0036080107b048680800a81d3d4000e0839a370000b080060800bfb0018148034080386f0003fc804e08070bb0002408006185cc40062080023b080025f02f3b10030a2f85000280461400002080005908001a5452d7d01742360b400540800c3124ae74800c080539f00454c800a08000df039300823a0844e810000b480cc0306cc0026,
  0x4bb8dc001c080013902018480360271e0000808053b900079080880818f59000e40807e0803c1100392480440bec54004608039af0279f0802608eacc500001480828c87a004ce075d8c03000801df906bf6480180800e9508cae4805008012d108450c80247ba454003c0987bf100001c80060800e7147c93880360c8204000c0264bc002a080032b4f5fd08010035b500036080103d05af6c803c0818c0100057c80080809e40084080076d08a34c80121b2330006603bcec0010081468d0006fc8054a1d0e4003c01a7e400380805c1d00040480ca0824ee9000f00801e0aa514000208006fd0073c080240810817001a48803c1d26000550080193300bb208018360c3003d2080170f023e7480020800a1f005b5880160805471000abc80f6ba7e30000e0802eb7099f7480184cffb40004080496d00039c804483c174007c0806db700273c8032094178003a,
  0x80038f006834801208001f314331080260800a5701b6d4801c08105bb00027c802008000b3053c3c8480080079f52f574801c08033a100a26c8398aa9e84006404ba8c0014081f7e9000d0c800a263f40005a0801b6b0158c4805408156a9001bb4801208166bd0006c08084080142f000fa8801a90b5dc00040825f9300006c801e29c7c0003c2346180008020438000c02d3e00028080015d01a7f0804a2fde2c00a0080187d083c7c803e03ef80000c08007453bbc28800a0809b77000e7c8014080298f02575480f60856d7100004080045c56c8006054886802341e0ab002d8080002b14456080040802a6d003a088060083a9a9000528814a08003fb66a1ac824e0314980106bae5ec007408018850022e4802e4f7418001e08e355b0000248026080d9a9007a908066080048101f2bc805e08025bd03a608801a0803f8b02d464801232b210002a0816ecd0003f48054604f240018,
  0x80224b00d0d480180947f7700000c803c0ebd94002c0934fc0046080010f05f85080541799280014080040f00a9008084080510d0003588010080420700886880362792c400f0080134300bb1480120800409008448801e080044956b734801a08003c744dfc88004273330004e2fbd040048080121f006684803c080576d008cf480601507bc003608006d92980e080500f2d800028337e900042080030108005c900906d00143c46fc00062ab1580010080181313d238800c080026901f5c080383aff3000242fdea800400800d8503814881b0080079f02dd9880d40800137205000851008785b30000e080fc0cbea800ae0c6724000a05fb38006c01c860000603b994002a0800bf5370140806c0818c7f000498803654bf1c002a01bb280032080083300694c807c08036e300c26480029e16280018080d9f7007f28803608003df00595c803c0837bf500007c8010,
  0x22478806048efb6000420473c40020080adcb00025c80a8080eac50002e480a00800283061c74804e079170019a080061f401b64806608004a307ba70805a080159b1734dc800a48ece8004e080001308001671c85c5001a1e5ab8003613655c000a080062f0039d8801816507801220835671000094808e255258003008007d3015fa8801208001f70122dc8104080321500049c801c09de8f700000c801a4b6af003000801529003e90812401d3b800eca744f00126080296f08443c80a00a8ec2500000c801808199ff0003b4800e0216980058097d88003c0874ff50000f0804e0c081c001a081c393000ce0801e08018d915808480462b75680026243ebc013c087cad50000e480aa080118d3f74c0805202c93400622ea2d8026e3875340188d7f254020a0807e610006c8816e0800c1100544c81380812a870025fc800689aa000040080fc010004808012,
  0x8033f1020604804e08001191fafe8809608000e910c64480080800853094cb4806c0801c2b008864809a2e8ed0003008000a3150090807a0802029036b2c801c08000b3080023b03645d001801989c000608004a90443b880c2082d9eb0000f4800408001155a1884802a0800c070390a8802a0800f6b0840b4804e0807e79002aa8801403e3f0000a08003c70800493007ecd004a0802dc70a76688030080d16b000e7880a801f0b800ca8772b400d4af8f440088d42e84012e08001bb00afd085340413080102080032b00f124805a0800ab50074f0801c080069d00a2a880029081140024979da400400817d4d00039c80481da69c0012125478003208ab7c700001c80520401d0000e25b3ec002425bfdc00a008009710574ec8024093c1f900003c802a080015d06a5f080381e3dc0000a06e7b4007208f89bd00001880260f3df4007008012cd00d98c800608409000540800f7f0b17c88020,
  0x800305029520800e080b6b300028c80100800f4d067ca48056402818008a01d4040058082df0b00029480441f49bc00460800e57310320800c254fb80080075e78002808025310305b8800608003550af41c800e08033d30094308060080060d06e1b0817a08010a300244c808403f194013608007eb118f38801a0801e130395e4835a08000470800269038a81003c100378022c0800f530a5c908042402c84003e0800949319970801c08058a9000438800808008dd09e3388004080cf9d001260806608000b308000bf7778950036080074f114a388054080541900048080b4080003b080004f06e5f9001a0835bed0003dc8004080030137b27c800c05295c0060ae801c00c2d6438000b20703440012080e383003a9880120250ec0056153ea801000c15480098083bc7d000068802409f8f0009c08064c10031a88046080892300660c86800854dbb00010c809a0802bbd00e8c88002228fac0018080cd9f00064c8088,
  0x800035208758803e9decc400c605dbb002ac0808ba300c7e8805a0ab904036c022cf40016c8e2c0000c08003f108dd98808608002a59c547c8006024070000a05162400140e927c00100801ead013e0c805a088e00000281d1ec002a2500880018080143b05d4e8802e0800337006d448090080120d00138c805008047fb008d34804c08008210430ec807808001cf38108480060801fbb007878802a08035d50014f4800c08020ff0dfa648032080314b011ac880040804bcb016a10803616f464006c08e11df00003c806690726000d8080067f007a70805a0809991001d04803c034f2c002c0876c2b00002c8192923ca8002205220c005c1199b4000a85423800200800e95005978801c568b00000c0a1628000238b5ac012a0462f0027608010bb000ef48372081ccdb0000c0809c080064d03649880620ad70400fc07cf240076,
  0x804025002164834803cc4c016e01eb0000840c870800580703f8000c0689700018080ecc3000300801208004c1097f1481166e4dd0008ab1460c00160801df9000a5080f007e6300018088620003202077c000408006df0038c4806e93c95800480800c8901709880dc388fb000d208000b5080047f014c1d006c02cdb40018080064d00267c801a08020ef057950800408029d50bfc5880300800427007d28804808005a7382ff88002080976f00200c801c080098507d09480600887eb300006c83860800101441650813003dc50035c0800f4d080bb8800408014b703aad080141f05e80016083cdfd00003c8002042da8001c0807dcb00d5c08030becce0000202d42400120490b80078081aa73000c3880e215216c001a080004908000a7bed391007c0800b23002538804208012711a01e480144203c4002a27759801848281b0002608011d706181c8016,
  0x2cf3b0000601c004002a0800029af9f1080ea05078c01c008016b5018b7c82b4080059f3d326480c457d9740048080ef6b0000fc807e0a3e6000420809bb10034a4801e035be0003c02b758002608d848100004480466ef07000060be734000e0804ce102beb8809648114400ee0800cc7012de0805a081eedb000294804a839ea8007e08002950146a4804008115430004a480f80804eb50271f480300801931253924806ca65d6400a608003e5037e78833808004fd01767881725ca1bc024e0d9df800ac08000fb0800355015ae1000808088f3014630800c974bb8001808003fd09b6088004344dc0001e04b804000e080ed65000e18801c0824100002087d7c002a9ff568006a08002f900747c80b4080e1010013ec800e296500004608038dd041c0480d8080f7b100038481e20ecf0000dc054ac8002008003010198c88030332248001e,
  0x8151c30001b080500800a1300199080a88af16000c62616f40016533a18005c07c8b0073c08fd4b1000048801e080371b002334803201d1f800540800815389030806007c21001089510e0003c080746b0007e8800a080047f007c2c800c080003d0800049b713bd000eb1dc6000040e4108001a355904002e080013d01876880121db5e40068302d44000a173ac00002533b3c00180df2f401560af96000040808d4100b89880420800059080038b02e91500c208013f304e65080ee08008ef0036cc809c481974002c0a336c000a0800b8d02a150803e87ca3c023e08231d70003d8820a08011150041dc80da0801b59031bb08078081843f0009e0800415eec8006661e4ec00060c51c000300802fd10674a080360802dd3010ddc80a2080cee30014d080081237a00078080101f167e108046087bc13000024816a080051b00ec50803c080215b000ea880e4,
  0x8007e10d6834809c1d256400cc0800ffd0ad7448058080010f080016700d0d50050411f2c0156080095508009a90019b901f2085fe130000648004080002b08001194f5c250024045984012e08005cb0d443880f00361b8000a0270cc000808037c90259f4801e08587bd0000288072080071f0089b48004080092303720c80421e31f80006bd9174000e200c50004c080b1f1007b48800e45ea64003a0294d8002a08000676d52c4806c08006d9116f0480120809bdd003138822808e252500001882540800f670160a0829e89534401e20800f53004e2080ea080048b00476c80220800409008208800c024db00048144720001a117e14000a0800aa90207188002098e0400ee0801a69024e888018080062b7da498802004fc48001e08001a5057d7c80180805b0f000284800ad61f88003802b898002e0800a57bcb434800208115ff000248800a04c07400327abf40007608002510caa1c80a2,
  0x8003133b03b0808a080016708001b70930bd0022021fa800260807fed00416c8016080089b094ce0801e080037118ea9c802602013800de02bd3c02940a177c03a8568c7c01ce08007cd00201880f606b20c000c0808e15001bbc80340ff0cc0006080040f50d510801a101efc000408a4ff3000024800c0800a63001d4c801e24270000b429ca480048103338007808003d12df738801a0809053003de480060d2e68002208006bb07a84480020dc7300082047d9c002a05239800c6080020b00a71c84a00800b03033b0c821c0260a400820fcb10012661e63c014c37a30c0004080005308001330361bd001e0800b5100388880060d20b40048074d6c00260362e00028080610006e080025f01facc8048052dbc002a35c0b0001808d1f0900002080341aeb18001808124b5000eb8801a085477b00008c803a01b960000e,
  0x9dcfc0046080061f00369080241031e800500800f31001148800c9fa3d000a0080047f4a745080020800043080004710693d009608026ef000bc0801e080efe9000344801e26faf800d208f093b00005c80ee0343c8000e082501500007c8024069a640004080008908000c106ad1d004408018fd033efc802e51e388006655d0340008080051b01eb5c80960bc7b0005208002e30816b480a20803383038d4881dc08047290435b0869408bf35d000048804802713800360802b1301aebc801808002cf080045500ee4500080800d2b040a2480120be67800220801a2d179fc480122b52a0008c084f901000118807c08119e90014108044c6116800060800161028c3c802a0801ebb0007588012080ee67004b2c80040800d3d08409c800602ee30000222dddc0084088ccc006a080009502a0f0802408002590cf978809c100002b218e50803609694ab00000c8060082c63500099c804a2b7fb0000a72c4740026,
  0x1ff54010c0df4dc01e638000038405f0805a0a71b40056061b70000408998ed000048807408000e3125f2080dc08198eb000ac88126080004f49341c82420800335080033b010809005219b26400da15a28000120800b3f107ee4803001da34004608005d100f630806e6027d4004c088290f00015c810422a554000608019510faca880160803d0d012114800c08001c946e864819a8d8cf000f0080c83f000350808821d68000800f2c800280081da0700018080aa796e74010e70c93000842d20f8000a0800eef0065f4806808018d107a4dc803a37f0b00014516368002867aec8000602606400c008003cb075e048012b52e2800205de788000a1e2ae4002c27e1ac0046028530004e91f5fc01ce080147500484882120c22fc015a0800cb300b7c0815e390f9401d8080024b19f25480320f8530005a,
  0x800449004120801c0cce28000c080041900795080aa0eeed400040a2264005408028c102e014803c0804ce7003b7c830e123e98023a08003df00587c803a08104990008d0804825d700000638d984002c0800f17003cac8102480178000c080065b00fe80802805511000180800ae7015c0080320800a9363d72c801e08008bd010c60805a08af4110000ac804608016ed034860802408e93800600800161080017f00b9290014188f3001600b30d0008c080160f007d3883e809c5d3300001882a8245cf801380b52f8000a01d3dc0006080d3fd0008e88008080004f0f39c880280800b15010b788032080470f0007f4803408012bf017e4480b40806ef3001af480440d231c0042021488000a08019ed00777c801a1d3080001212ccdc001608018b900933080fe084147d0000c4802e08001e7093be8800e0808369000274806a0804fcf0007f8800e073bdc00400d41b4005c,
  0x8000652bd508810a080012500e05c8046080089b0023e880660907a4008a0801609001cf881320800d8101c92c81520b26000030080141b064d20808408423b900033881020802e1900240481f20802333073070800450968800440280a0001e080007f1c8be48058093b04003808146290000bc80221dec8000140801d3502e918838a08f371b00005c802e46093800124e77c40020080079d021d548064b57a84007802b6ec002a08128e30002e881160800b1b0068ec802a0800be900e66880480805d41003a888022080477d007adc80540868f5d00002480b45507c4003c080101f000f6c80480b2bfc00aa5c928800dc5e4100031a08007d3003b8c8042080074500422880a608161690000b4803008030b9007f5c80e60375d0003c8b1f48007008001f743ef18801808003d11532e880500803373004eb8804608001a31442dc80b0080010f027cf480840915a1b000034802479988c0006,
  0x800c5f004284813e09bf28002a0815767000c3c800648c4c8000e500dc4001e033d0000060841f5700013c801e0805a95002338800c0849b9b0000a0804608001d30ec0f48008ac0534005a0d8bb0001e02b5c4007204b9500052afafc4002c0800dcd01067c80340802f1105d264800208004259f5d88800c082c2df0001308024054ad8005406dac000282c3910005603569c035e606e2801140805d65000ba08032080749b00074c8028080119b4d886c801a08016f901dd8880120800ce50012148006082f78b00005880040802e9d00054080062224bc00200801dd70114f4806c08074390019cc804c01d4cc016409a31c022e080c575002ce0807008001cf080027705eb01000c08bd4e10000a880842ae82000080803fad039110802e4a625c00ce080015108b778805a0259fc018613031800400801b65001398805a0e5f5c0068c49f540046,
  0xb9a8e0003c08001b1034e5880b408012df03904080400800f071277408036080c59b008f9480481ce504003217b9600046020d5400d814e59c00320f8d4000180a26739000010804c0800751198408813e0800373444c3c8218d90ed4006006ee9c000a49ecd8002608006530024ec8006084ed210003a0806408000ad02827880500800d21012aa8810e1ed544000656275003de08ad50d000064803a0da820000e02250400100800989022cbc80740305540024080222b002e54801808056b1003314802e080144500e178800c827f70004408008ad0167d8802a0c2f0c0058080007f10db1480840810e5300483c80300800133aad9e48036080033501b510808a08008a50052a480660ae93000120807f6d0123e4802a08001a506e508804a080ce15007ff480060818757001af8807c080bc8f001f8081140801b41005c28818c0802737001a40802c2fc48805c208109330020048018,
  0x800359007564805a0800283240818813c080328d0005d0802c080029500e698805408003cb0baeb0800c0800281006ef88030082b64f000058807815bee8003a08061ff007cec803013f89c000c03a0d4008c0813f0700067c822608000b301c278803601f6ec001808002091e60e48018080041b0089f480b6ad6f00015a084b32300003c806e080403f033a9080300bbe70001808003c718c2e080a20803979000bec8004afc5cc001a1180600130080158f118b00824e646e0400fa0800a49c3bcd080de125124008c0800a7b007e04809a15c708007201a6c400147cfa2c009a03af68006e69c28400125174f8004e08008711217b480c008006ad05d7dc80220816d77000d68802c19931000340809b1d000348801447d1a0009a094024b00000c8236080da0b000dc081b003b26001de08005cf056e8c8002799ba0004c080058f9ea10880060801999032364806e,
  0x801cf900101c8018380efc00b408026c905bb74805208004c1a20120807a7866c4001679c140001203452400261e307001600802ea50024f081dc085648023e32883c008a13d418032c08ddce90000708010080092522bbd0800c080f5fb001068800203289400480831e4900004c804e535dd800be081870700071480060804b85027780803808000fb0178f0803c080e95f0001588042193a84001c12d2e4006e253900019608000bf0800137013195017608018df01dbb88016080a0750004ec81da536ec800360ca854005014122400060803635001870806008000c70815b08022080269b00eebc801225dd18003008047bf00c91880143c3ac00018071ff0012c080c72d000128808808013bb015c4883840802f0500456080320800335004e348096049930005408000a703f808800a21377400960800bf50343f8802c08005a70066b0802ad60bdc0030,
  0xf0568004c08001190a66808120cf7a40005606bfd400120800209143990802a0fa8c4019ec45da0002a807f1400340800199080025f0198e500302d51cc002a030ab0002602c45c00b8022644003001b81c002008011a10028ac80760800d8b001e1880560802dc500095c804206bb8805140803c890089708068053600000608020c50f1aec800a0801633000f6080420800bdd030bc4800803206c00400199a4004ecf32d0000c01a7d8026c08007e106f74081f008013870e8860800e37d1ac000a089ba17000030805614704c00162a6a98000c08001c108003770230410030764b200026b99a7c002205b6b00030570990003208079910002e480188b7c6c002e070800000816e110012403b9e800080f6698000c570080002859bf50001e1158b4000c0803325058dc48020,
  0x814dcb0000c0800e094265d000034802e0814687000a6880c00800da301a298819408001b101b6a08136080071f0227c4805413017c005c9f1dfc001c0e8f2c001e0806da50008a080240800943552f18801408004c701fcf08028039ea00060080001308000251847a1021c080017f01c0988422080004708009a303680d00520800293289ec0800e266d2c0012080b3e3003500801616809c00080884673000034801e020e48002e080003d08001a5185e45001e0c5eb000b608001c9080060d012e450052080c18b0074a08020889ea0005801a6700042c9b60400aa081656500024880cc080033b36ec80811a0ad8dc01cc09762a500000c80c80803d8500293c801c08011593d3b8480480d0b8400721441980458080007f158ee8801e08062830003ac805a0803c85001b0880c0080010d1567e8804c167040003609b46c00060802329101118811a0527c400680d1374002808008c300884480080814c9b000acc8066,
  0x8dffc040408784b1000064800a0800b9b0058988002080625f0096ac80580802da1003bc4815e080035b0061a8800a080352d00146480c014b9d40066172c980050166708003c72215003b20801db7006c84803e0800c11024530801e080008908000e90d052d0060080bcb7000574800a080006708001b704950100020803e1d008c8c801809142f500002c800402b0bc004214ae40013e082da8100011480926c9160007e08027e302f2b4814a1fb9700058080052924b0a08056081b0e500050c8082222390001e080a83b0032f4801808009ef020ab4803808000adc0d53480fc01dc540142188a480006be910400060807f19005f40800e13e24400062151e8013c0800a57007da080d2080ed79000a8c819a0801f67000848835e080094f001aac80060806b5f00750080180805c050154b0801a0b6f2c007218c488000c080411501bfa080100804159018d80800808337ff0001308036080009508003550229cd00e2,
  0x8088670008648054080ae400622da91001080808357000da0811e0db114003cd51614000e080058f175c7080be0800089200244802c080485b007e4480040802141026c34803e36c6e802341ab61000de080061f16af4481fc0801efd022b24801813272c003804215400540800c6d5cd394800a72a200009c4ea5d8006608000c58d660c802008015830306bc8070080f821000324832608013490036b08160dbbdf000120800737004ca48068080982f0019ac802808002ef01de4480803dfc7c00840803161001564804c080017f08002bd016c7500860801b050d0820832e080156b168bdc8036080042d05605880440800833004d30801808016a902b9a08004080082903d96880021175ec006c049154004c95403c003208002e305048080544926880064354a50003808010bb00eda08118b62f50001215c2f40092080166d01698880061d1f5c004c8d11ac0048,
  0xad99200022080005302b95c80383fb194003c2c51cc000a0864a71000120803c09dc98002c145df001140a8fb800060800aed3472f4801c0801f0d00258c805608000c502781880120801645000fc4804608010c9000eb880d82e6c680020080159101e208802212ccb4003c0687fc01ee0803805000440817e09897c00500803b2101688c807c094319100000c800e08009e3006fb0801608023ef001824805441ae34003608005170071d08020081bb2d000230803408000ad1e145882f00804067005918821c0800ab51ada70804c080030508003d70085990036080b1d300b394802608000df080011b0112c10010cd21e0002a286f2c00440584cc006608009f5003fe88016080565f00080480441bb714005e1c4d48001248f8c4006208005a700afa0802208034d3000aa4801808002571066bc80240a4126d00000c80e003258401a8688d340008080028108005bf01113500400802db30055bc8054,
  0x3e87700006080092500639c80680856cf300022c801284e390001e05d79c00a208004e1003cb081f8080016f08001fd00c6e102a004402000a833f110000a03a344003c54012c002c0801d9f0017e48076080058f09aec0800e08000c593c584800a08019b50279f080120887c05000024804e081aa070000f0804808a24000020669ac00a60800ed5649dd080180f00c0004208000a7021264803008000590bcf1c803603ab30005001b25001e61000065218104801608094b5000438808401bb1001e6174d5c003c0805a5b0157ec80aa08063430005f8811808014b100f2e8800e0802a2f00137c802439997400100cb01c0006080040703c52880860d7dbc001c0808ef70038c4804402d0dc0028080052701424480840800b230048b481c20436500014278c18002a5e172c00820800095080018d19209141c20b2fbc014608031db000640843008112390002a08020,
  0x8fa15800ca086541100018c80c60907080060080038b0047588074080fcc50056c0805a03e57c037e28fb50001633fa2c046e0803ca7002da8805401ea200018080061715c630804404a6c80004080299b0553e08018080335f0718508038080025101240080220a1064000c0801e6d0021fc8050080a10b0038cc801208016eb00a7e080182266d0001208013af001f04803a11fef80002080013d080033500f5b5000c12bcbc003a082089f000ac88012affa04002c080100f22fcac801004203c00ea0800b65010ed88042081abe500042c804a062600019c9a87080032080387d00052c803a0800397d97370800c0801ea100adb8805a0456540060080057708a534802002cd0400c431f80c00380800347479a3482d60800d8d64bb808300080acf90003808088080ac8b006ff08012262ddc000608004cd2805c0803c080e071000468801808011450408788066098bc3300000c801e,
  0x8009f70021848062146e5800640800f1700549080984d1f20000cd2333800580803d430091c880080803bd70328b8800c08006a10038908036239f6c00120813cc90000e080640802ab9000be880120800047036f248032068510001208039e500d09c807202bf7800a208074dd000d04804208001cf08a3408016080135d02ff34820076840c00c6080016708002bd04a399037239299c000a08006f1092790803c08002e700f8b8805070acf800042499f0001e08018ad0f264c802a08003a94c1ee08018084d4e9000030801e0811d31001ddc803c08499150000e4802408008db007a1c800e080099b0082e880300802beb006e48801c080242901338080020d9b7400821000011cc877880241546b001f808002f5434c4080f608077d5000354802a080015132a000803008036ad000420800208004e147d1dc802a0800acf0e0eb88024180000783fb0080c0080034776ef80803408103ed0006d88032132df40058080a4b90030fc803e,
  0x278d54003008019db0012fc80300802d9d00ed54800c0559ec00300870b7d00006c807453865400b808056230002c48036062ec805ba08023f30af22c8036080024168e88880280998e41000018809e08012fd0c4004800a09d5a8000c083597d00015080303a2690004e08000c508003b902dcb500201b53b40034876eac009e0207100072063f1c0046080002b0d5e4080141d7088002201ee040038358f34012060893c001020c3dc003608001b7046278801208007e101755c800e09e4007000008807c08000b302442080140ceff8000c080794b0003208040086160006e0801d3f007f7c802e0902b8002a080019940b4148038da4b14001ebb5f380112419bd4001e08002d700e988834e035d6c039c084e9a90003cc80600396cc004829d4d400de0884b770001088098037628000613aca400160897c00012,
  0x808687003ca4806c0540c4002a090398002a103c24004c08007570070448018613524003607c0800002080003b08000616a16d500040805dfd0004d480441f2ff4003a080010d02bcc8804a080040700f41c800425dfc40092d7f12800f4d39890005616e044013008002cf00ce9483a43a0bec03f001eb9c003408016932ec05c802008158ad00011c800a08000950a6da080120800c73002544805c0c377a30000048058080e17f0033548002080229d000b50801c08001cf0198488050080013308001b113e3690018030928001c0f68d0003008000c708004b101fef100180800653009480807e166d040044170684001808002830074148042358e3800100b30e800a80584b8000c08004c1031d40809e0dcd3c000a2493f000240800841006348807e08002e30a6ee4805a24cb5800787237c8002c53641001504201f0003a08014990055a4803c,
  0x840bb50000b8803a0800455048954807206e0d000545084b800c00d063800180803701000be8800829ba78001208e8a7d000014800408001a302c5bc80183f2844007a0642f800300b3378002e13a7e4002408058ab02529c80120800175009c3080541c4b0800560801d7d18145c8096082ef750001308066080411100440c82560800b1b18097883120946a4004a08e059f000040800608015251690648018080c07d000a8480420800655032800803608012710a5574808489b00c005208002e700fd6880a2080cb3500018c821678079800180807d9f004968800869ea8800be05d624004a4ae478006008002d708004ff00822900489564e8000c0802fdd0047c0801809dd3000780310a0001008005930823808042386e2c03900368ac02ba70e0b8009a26d8340008080061f028964802a098c03d000010802e36467400020d1230001e,
  0xb3d48000c08035a1000ab080562f85dc00221605c00054095a02d000018800c080049313dd00804803d7d00084029718001808006d900bda8800e080052f047a5c8010080b4170012cc8066090ab000300803833000450802c0800e1703f57880283c9888003008016390128b880800a218e10000088034848fa0001e08007b51fc6ec805c3f8074003a080002f96769880660800dd3001d04806e080012500cd1081b4080095500a6c880ea081dc210006e481e801b5440072023b60001e08161b30007cc814e0800067080013775d1e900900800175009d6880f808000e509c9c8817e08005ad002844801e0821b5d0009c08062080095fae284c801208163c9001738803c080281b035c208004294678005602710c00460801d99046ce080060392dc008603468800280accf8000e01ec7c003a0802881003408809601f374005004f6dc00ae9d208003d0080007f08003f103be21041c,
  0xbf2fc900000480540802a8900091c8016088410009c0800463af58e880120803b9b00203480ba080fbc500030081d0080138b0021a083120801931003bd4803c0802b3302e2c483e40801a211d49448058080280d0013a480241e6f6c0018080023b039da4800c0803cdf024a2c800c53c454005a080110505d0f0800c080014b2c23f8802608014e32ea0b4800a0801505001218803e0801db705edec801c0aa394001a080615500fd908010115650000808006070663208028080f743000210802a05f46c004e0530a000120658ec0008bcea84000a045fa8005a3915e4000655324800140802f6f02be10804c0a1dd802c00801e3d154928825224fbfc006608009f7002198801c080003b0800167054451002408023d5001c6880087d9828004610000c5188f64800802fe0400160cf1b000420a0af4003608059db0002a0802a0802e790010bc80a404bc7400160a3ae80048,
  0xdda4000040800d8b3388c880300491b8005c047da000baaf4d1c03d2085cb21000148807e08d667900002c801028440c000c2bcb6c00660800269007b78806c0800b99a6c530801208079070015cc80260802c090025408016080433301bd8c80180768240042080481303d4a080aa0802f410166348030080fbb10051bc800c07a38c002a083ac7b00004080c40e767800247d3af0000808dee0002a22109c01000800dbd025c7480a208000b503f6a887ec04407000482174a000060800e170050ac806608002f9080040f006c490012080122b029244800e01b358000c0800aed545f308018028b80001608017e902835c800e08125c9000ae8806c7e332000b4aaec5800120800dff00544c801e080003b75ff08801608003135a5c7c801a0228e80054081a81b0000b0801e811b44004804b72400280802b1303132c801a0800815072740801c2951b80032,
  0x8021730f219c808079a02c003008082bd0005e4800a0800a97039768804a10861c01ea08f02410000308452062b04002a05efd8004e03076c002a0672c8003cd579100016088301100009c80061cf1280002080026b15340c804e29ead800280804043012b2882e80965043000018805c08009e30573e080040804d65000948804a0800d69004b5c800c02f96c001217ee2800780814e13000368802406acd000345838d800186eb90800b00800d870078c8810808001b10741c8802e02342401ac096934005a08029a10340a080880801aa7014b50806e080c93d000c5c8022080045d007b30803808001390800373041c01038479afc80184098f1000300801951000c30805a0515f4000e0806c7d000340801e0806c31000e4480403cb1b4000c080b32700102c80d2080035b00958880080813a17001058802209710ef0000248008060734007608005f30070c8805c,
  0x726ab800060901b7900005c804c080071f152f34800216d710001e0800223bb7d2c800c0809c7f0003bc8088080025f013fec80a850385c0020080017f023474801e1d6aa00054023a3800c408012c12a5670833208009550981c480360bc560001e08048f700fcd480480229c4002e080024b006f18806c080003b512e20805008161a100098080a08cf94000020802b8d00ef24800c147d9c000a550890004e4cbc9c001408001a51a7e6c800c080028300692c8526080095f01dcb88084087fd930000608032051584006008065c501847c802408001af00d6cc8028557d6c0018080123100431480480837c070004ec8002073a60003c08000df6c26d880060a658c014e0800233a2d2c0815e14f0e400640f71c40038323dd4004610a4c000067fdc34003809a949100001480b408016ed035bc48058212db4001408021410012648010080043f1b74c4806c,
  0x80643900c1448012310cc800a8411b5800542ef980009c08014b7000ca88486bebb040072768be80038021388000c3a36d0007c45bfe80056080015d080037301df75001c58ad6c002a080001f08000490cdaa1010e080042dbc1f248084039cb40032086f439000148807e082395d0000ac8006080acd9000490801e1fbf8c0012197750000c0800949038cf8809c131aa0023227da4c000c0800425031b5480320801c19005380802801fdd0006c08001cf08003fb02797900ce08245e1000f2c82da36d8a803cc08017cb033630800811eb20000c0800883009218802a08052eb0026bc800c19505c0046080107b032490801201ff5c004e08003cb013fb0801405ce18004817a668001208015410032b480460806fa3018c188012080021d56dd5c805003313c00fc4ac05400ca8093b8001a7a7a34008895b50c034804cc140086,
  0x37ced4001c0801d4b0010a480f80d23a4002a08018430200a880640800db72cc22080aa0800ceb00493480d008000a702bbe481460c5de0013e080136900182c80700378e401b80801349002c0c81da35e66000b46d9588015408065f300b85080787c49a0000208044ab02e43c8052080decd0001f8800c08077ef000de08030080804700390080380319f0006a0ec9f4001ec4c080004a0388940016080010d113dc0802c080013309bf4880100800281077358801808023e30e803882ae0805873007c9c801c0804c0d002bec847008010a51a788c806c0ca8940046080421f00084080060800061d2329480020802911046ff0805a01e49c00220807d45002838802c044aa00070080000d080002b1e000101520864dc00f6080c9890044b0807e0800409380fa480340998ffb00002480300800923001914800c081490f0029ac801292bcb0003e0806ebd0004548076080329f00b928801eb025840018,
  0x5eb30c003c52ac4c00180522840024080ada10004748018080244101407c803c13a73c000682d2c80044b4a090005e8f3c04000c0a25f6b00000c80507e262c007e0701c002e80800709009d7080d608a3b5f00002480b61184380172030e1c013a01f300003a08001af00ed5480329342b80030080078d007cd8806c08009852f38d080666dfa24000a0800ec30a9a10802a080042d028074801e08000c5042a80800851d1f0000408000a3080013710d7a9002c21adf000720805111000694804e0810c81000230800a08000a7080011b09a165006c08000df119dcc803e080b40b002e1881c008172670002b880de080121d002544865c01a09c00f40804c550003cc80600803457008d8480020800e21006298800418000131bdf808008751550000a4a5d7c004808038ff02544c8032ae4748000a0e6fc400360916c800560a30f4004e86d7a0001e,
  0x3257c001008031c3000bdc803ebcd8600004041ce800ba02d744002a065eb0000c03b478015cafd100004e33af2c001425169c00dc0d893c007205d0600062084cdb70000c48048186ac40088080130d01c41c8014080510b001d74800a0800ae526f7008072080006b08000a707565500ea1df0e801401654e8002a0733fc0166081a0fb0000d880fc0764d000d40806da500ada880460806253005c048008067cdc00d208012b5042838802a03457c006c080076d03262c80460804dcf0386d08050c5f7100388080403f002ca0802c08151bd000178800c0800493033d10800c08030cb00c2f8801008002a50f469880360c31d4003c080d50d00471c8038028ea400fc080062b4fa114811a045e6801cc0887e0f00012080b601991c003a08000c708000e50483c1007e0814be1000204803208054df018b20800c0ed0f8010c0802593007b90802a,
  0x8000650680108002ce9c8c00300894ff1000064805a08001cf0120e880fc0bc62000280801537056af080022914fc001c08070ff00687c8008080bfcf00404c80120806efb00022080840806ae7002ff88028031d580018080c997000df8805408319000020f001400ae038c3001d4422f3801f2080065b09545c804808078850004048448080247d00b91c804a080020954ecb0803474a198001e08042d302ed64807402d94c0054695894003a080fa7b001db880382dfe18000ca843a0000a0801dd7000e4c80120800755002658805444394000a20807f8700672c803c080fa4300078c803008337d500009c803c08550a3000084803e080526d0003b080a80432a000e80800455011a9081d008291830004f080d208efd6d000034809c08008cb009afc810c0800eed00b04c8012061e180014080b58d000190801208034c9003c2c80640800727007a34802a125f70005c1d433801fe,
  0x80010d2373dc80be846b100002278d2c002a080188502ae38802e0800061376554807a4389c8006631bd4c0348430a2c001c58ad24061a080027713b100802e081e4a300021c802008013930191e4804608021e5037ff8800808007cd002cd88034080050900e220801e03bf0400120800061395d00802a0803f7d002b2c801a71c73800460800fd10bc094800c1904c4000208012b3015850802e080060700c36c8006041838001e41bfec0038a8e4a400640801d230125ac8030080085105b92c800c031074001e080265902e2c0800808000650561b0802a0800095080018503963500340803f3d02811c8050080592100101c808ab0f5400094080175d000a3880021b6e6c002808016d9003b4c802008001252a4c9c800a0801ea101a0d0885e0812b35001adc80905b547400c80814b0f000194800c0a34bc001c01f2540006080006d08001a509b239002c0800ceb067db0801004c0b00060,
  0x800a8100447c8018030fe4000c08010fd00102c80300801e8903d7dc80569f2a1001080800c310032e0814a05fe54002a04256800a20824f2b00029c807008010af3c5d248024278c4c006802df94004652fa7000083af4e0000a0803e1d0037bc803239e2b80010080121d004d28800c1bdf5000840800c2f4f4388809c080ca07001a708024b4c1380018063648006e0801f4907381c80280420fc0036080041907aca0801208001c1021bc4805a1217b8000856aa48003402c79000f0080021d0069f081a60808c99000de486b8076314010a01fbe0002408002f503b468806a080c2ff002274800e08c8189000038802213d76c0098080032950c4a4801e056c480004396090000808024d90007a0800a08023ef0286bc802a1f90680014601c7000188f8960000a080040700471c8020080e16d00526c8016080034702112080da,
  0x30f98001e083839f000424801c0bb6ec000e0810339000d888006c9f8cc00160804c670004b0804a0305cc0046166ad0001808014991dd360805c074018001c080e44900111083920fc374005a258448001c103ce0001402e1a8003a2b056c001a0e07d0005e5f87f40002100003508000e30617b1007c080472300fcd880381d30a803d60800e57014094826a08001f70800821007789000e1d729c002e080006b031dd08012080137b00861c8002080c6cb00354880169b7cb40024080647500a3148038080050303e21c80ba035b100274080289f0b3e08800e3694b4002e728310000c01b828000e2490740042088a68001808585800540800ec30e0a408024080204702bbf8800a080031308e8cc801a1658f00064080011502a73880bc5499b00066083b97b0000dc811a0809929001f708514080b65f000c1880960801645015714800c,
  0x80040900bfb8806608006c501b6b4801e08021f503ba90800208058ab002df480460800c5b06e7608036084cbf50002ac818809b3b830000148064087204900003c805050369c003608083a70002908022080e9b90001bc8042080e653004e1880380800c6d0883d8801817e9280010347268007208a9cc005619007800661df38c00be08008e12d8af0800c06a728003c080d37b000ea080fe6fdc0c011402b58c021a08006cd03bb0880ba0800fd30221948018d2c2040030080258d0502bc80fe0800a6100600881025a334400a203c9800244080591b029e9880120800aed00d7ac801e08002a500970880060804c9900a76480140800e7d01ecc4801004ed1400328217e000cc0801537001df880de08000c122e05c805a08188ab0022d88028080036dbbe1f880d40809bcb00022082aadaec14006e6ae470004609f9b4009c057774008a021c48010e08015f70d6b0c8002,
  0x35a60009209ebd230000148028080079d0f6dec801e080122b002490802a080410b00087c81160800c11015b3080de27f644002e080495500b238800e08fb3c00ee08019fd000960800c0f62b8018e1587a4010c08020770183548036c168d800d80803b390035888024093e100062080146b0a189481fc0806d2700e754801408eef2700001481800b2ea400e40801499019ed4809c019de402460800c0b1a2fc08030084aa610001a0806408012b500b62880544b23d000c008159e30019b080080806157002ba0808e34b0540024085676500021c807aa055080192083dd59000074801008001f30c4914802a01eed000480d39e00090080020b0392408038080529d0065b08196080006d08005090314350140154d8400300a94b400040858c6300005480f0080580d00caa4804211f44800481cda180030bbc698000c08000e50667b080ea0800829a6c35c801e6d05c00024,
  0x80616f0012f480ba08000ef0ff1b883fc080018508003710092e1001608000a709db6c80600208ec009008038570644dc800201fff000b408007e10048688010080fc41000d98831a0528f4016c02fff4004a08000a7111d48806618965c000408002f504f0a4802a08002bdbd6000801e080149f008d54803c087a29100003c8020169174000a08028db0d3878801e09dbb4000208157970002188004080ad650002108042050cac0050080fc6100085480540805ba30004348064080993b001d6480320a10d800ca09e82c02fc05a92c0396028d00000c0800443037838802497216000e42c1fe8002853e518009008000df067338800261276c004008000b3080044f061795000c082702b0006cc8008080048102a124802e2ac8a000540800985016188805408024b5001f50800608015cd00b394801e08022a3000a9880025f3c8c0046a16b980018080119b20710880800800a7b00f9b88034,
  0x8032b708d25c83ea02ccf0004c080009727d668800e0802429054a7c8034080139308682c801e0800d0111aa9880320800c6d013f3480782329dc019e152e780156082248300053c800c080144d0b2c94807807f334007006e31c006c08003df0cb85c80120a0cf8002a44ecd400480800125089124800608ea58004e08618df000084804a1c1eb80034080017500cab08006097a04001408039a700049c80041ba89c0060219e7c0020a856fc012a8fd360000c0809a7f002a488042080011b58dde4801480fc44002808000e30c1a04814408086b3000954834e08005cf002778807e0ae3cc0158361874004c84bdfc004a08006f700293080180a23e0000c08041cb002bb880220803a2b00093c8086058208005808002e7007ff880148214a0001280f03c00160ca71000180800017080015d50e4a10026080068500803c801c0801afb03528c8068,
  0x800bfb3b757c81520811b370001108082087e48100008480981c8acc00040806ffd0002ac80f0080f8dd0015248030362fac00200805aa1008d64804ea00bf8004812408800fa080058f00fd8c831402b784000a08030d10034688074d656d0001e03e00c002e04dd1800080800abd01c7a8800615149c00340e5e8400de48388800e6080062f00979c820a080260503684880580802d070082988114080642b02640080e0080149f1e40c080341057f80086151394004c896c04003c33e2a40024080721100387c802a0800281020be0801a1f7bfc000c080064700a6cc803c20bfac0022081bceb000318804a080142f26e414805e020a78000808002695f2468803a084995b0002ac803e033158005408077e90003a08036447eb4003c0800d4f00e8dc802208000e3080022d0cdcc9002a26bb84004e36abd80056080027701336480be08005f31958a0812e,
  0x80032b078f00802611201c0048080016f097504800c0c2bcb3000004800c025ab400720a6330000c08b26850000288058d061e8003e0803cc700535c805a080d867006298849c08001d3015ae0804a6e75d4002811b734005608001b11ee6f080047d88d800120801acf00ce64800628b7f8001417873000d6080309100057c8024a526c400200800905002b34801e01bf8001b06a11e000de1ec34c010e9482c801f2c413e40030080319f00346c8016080891b001de8800608403250000cc806608000e51ee100803008008ad07dca0806ece800c0228080118d0280b4828c080143305a57c802a080357d0004f8801e08000a70bb20c800e071b3000160801e3d0b1ef4802a08f1799000030803027e430008008010c104fed08052242c64004e080b4c1003c30811012a610000c08708a9000128802402aa9000280800d0f01344080020801ebb02d67c8244,
  0x80025f14b1bc80760a77c00032216ee4004c83c2bc00268a687800480804423003e788094080288100174080060805e9f00108c80500803a150308b480241babf4002811112c00780800071027474800608019b5006180804e0804e530007ec80360803e6502cf58804813168801fa1a0c0c021a0ab3c000b001eca0004c080013308001a50354a900180800925001b48800e080490d000b8c806472255c0024080634100c7bc80240800e57005d0c8018080122b020214814a13c56003ba93c75c002c0801b5501031c801c30d0a400265a35900048488c80006408068c50016f8805408009e39293108006080155f03e10c800e029128004e0802581000bec800c080033700fa6c80ae4c40f800340801a3f0013b0828208004432bf95c8006080b791000ea0800c08160f1000258806202faa4008e7d07a8000e02d0f4006008002570454fc8028080019123094c801e,
  0x8001370dc80080200800925001cc0800c081d1800de0442cc000a0833d390007c8806c0801f01104d00800c019ff800a4080050300e62080340800469069bb880180c97c8008608691750001dc8132080f49900569884f20332d4012608001a500bc388010026d180012080b31d001cbc8014337f9c001e0632c000400878b330000c0801a080d68700083c800401e7ec00120800b2d00366080fec3991c01a26a4760013e08018ad18cedc800e08006830087688010c6d338000c1db8900006d01c34003c080014b08817c80745999cc007ec17ca8006c097ee790000108004394938004803d0c8003201de24001c105084003208017d50616b8806c080014b016b2081c09e15a0002a1e4164006666498003202e7bc002f4080077903449880240566f00018080b747000520805e0800a8b00203480320c41c0008a,
  0x8003f5004218808c1bf76000361265d4006007e00400400800551056034800858982c000c0800f3101433c801e080107308251080305d01d0004e165c4c000a08000950189c080a407ec28014408007cd00535081864fa50c00a2255620037e0800bf5036fbc81860801f67008b5880c6972ecc001013cc440050080038f217694800446e48c00240810dd1004d04800c080cc230003fc802c4a02e4004604b480005608001c11bf7248004080062f00507c805433da7c000c0ef754003608030670007e080300804de10081c080245df978001e08016b5015d5c8048080214f14b02c80b60807f8d0013c081a40f96f804360838f2300074480320800e3b01f7988046747e1c02d00800a7b1201ec8018080802100b0dc803c0dac04002c080179f02855c800a0801f7500be68800e0808d9b00fd54804e0800095080010f030d91001e0d474c001c27a71c001e,
  0x1a52c0012080021d080031d006859001e08004450186fc806e08012970bbe8080460805d130005948050080179b0029ec80340b000400a23800003576ac88092028004002401bc64001004cc5c0012080010100f3d8803808a7180006051d9c00120806bdb004078803c01cf600016080001f080003d083f7d00660bb3f80024413be0002a0877fef0000b480660802051016680800ca7257800d841cc8800620800a7500f7b4801608074e700bb08849e080136921290484680d596c0020080505300097c802a0800ffd025ca8800608001f304892c8012080329f009bf8800402e290002a8791ec0038080789500024480340849a87000054801a3045b0004008000bf0c88b0805a080125f3e586c80020ae8c8001e0e86f4002e1908c0009e08005a701b40c801e085af80048037b68000a08005931e740480182d5e140044085237900010c80346abbf40006,
  0x8002770092f480540303840056080018d0599c0800a3d4a3c009893dc9c01d2c725280038039c68000a15a8fc00385ff74400360800f250b3af8807808085db00a648805e080f5b700018c802426295c0042080033b00618080180800935001dd0801e07a6f400680801fff050f9c800a080ca5b0097508038080141b0371c080302618e004b60281b40162080bcd500089080eeae3e7c002c083d12300007481904738ec001a080161508c938802844e6980012054f6c00425bbc30004e35eb5400aa08098b10023c0805a0800653067a8c8048080092500fbe4803a0826e570001088026d5b02400400319a400300806b2d000d14801a080033b05f1c8800a061f8c003c02e47c014608018b30c1670827c0816d530000c8830cb9f7800192080dd35001cdc80160804a0f00f3308006080010702a9548044cf3c7c005e080d481004da08012,
  0x13463000480229c000120801357004534800411f4b4003c080033713977c801e08035ef03e6a0805008030fb00b840802e080976f00c90c803810ae6c0100080179f000c6c802c080c3c7009e14805a0800bb70ef978809c08024050027b0803cd26b0800f4080161b00399082480da9c001500800607003d60817808005990258f0800295cb7c001008000351a35d4801a35943800d80800f2903072880fc08002dd077ff0803a080114500236481860802afb089a30808c09511f5000028803a760be40018081756d00075c803208037f700061080781bb7e00094080079d0036d88012275214003820ac94001c08004d51ad39c802402bc5c004a08005570172908066023554000a6005d0000e08000950800161037e5d00a6080796900bb9880ae0803e2300171c80aa0802f6f06f21881da2efdbc01328b33c0032e080025708002e7015cb50002080011500dea08040019c20001e30810c0048,
  0x82fad100066080201f676000127db1ec004202e418002e08000d30800259108d4500e421558c001408005cba3402c80de024ef0002208027d10006b4805ac89688001808003055de388803c0800c070014d08018706c20003c08033b9003d388008081c73b00048880ac0564c0004208000e5080015b01e96d002008004453816348036080176300c770804eb309e4003c0835e25000374805808001a505e0748050a9381400460802c81005fa0801e01f5cc001214d54000020805afb002e54805204c038015c08dea0013a0802173092bfc80120a919470000088046081193f00018c86cc049d94003c080031d00dbcc80240df20c000e06fcf8000c080949f000e508006080539900107c8018082405b000f4c8004080008b080055d023ea500863c58a0002a080085900202c8006be8e80007231a74c008a0810f73001498802e0816af900018c80063c16e0001abd662c004e,
  0x80b8af00019882c40808dcb004b00804e515a6c02b20807a57008d0080f00800bb70026a0802a08001cf5c4c8480080818c3500040c804208107fb000da880240805c0b0230508018080009d0800133695241001c0808c9f0001f880b6019f840030d073a401fc0d78d40002080080f900ac0808a02a56c000a055fc8003208008270b296c803c0740cc001c080017f17ca0c8002081cfe500028080ac080013300d128810a0d4d040226080041b0b14f8821601b294020a069e58001408166c1000ce0807e0a7a440072080628d004280801c891a38001208c6dc900003c801e0800d1f00ccd8802a5390ac005004574c00121ec8500052082fd7f000174800808035510008fc8016080080501e030809e02876c00180800a610052ac803608019450090688064471570005c1f8d58005e77ca0c0092b7a1d800a80a5ac2d00000885aa08010b10596c4801814235c0042,
  0x80055789e5908048036ae0003e0cc7e4001e03543800127528cc0042080011b07ba40807e0801723001cf4802e080e0b9000168807a154a2400780b3bcc000a0802897000ab080080814f53000aa0801e2f9f2c00340364a4006213dc380070080064102971880743cd730000408000bf016db8801e256b3c004408041ef00292c81ae0a77d801c4036500004608454b70000cc8014081057f0007348088737c34003e0801d8902b8408166770f94003208188b900061080223f576c003c08144770030248096234fa8001e0809cc1007dac801e0af950003808000f172ddc0802e0807ebb0038ac8086080305901efe8807e08020e700182c803c03173c001c080130d0084b481a6219c20008a081e9cb0001fc800a2336e8000c42cc6000120820a8900105c802402c82c00560803b2d0027c8808204d61c00f83f130c0046,
  0x805341026c648032080131900638880220801fbb0059dc803c080b051005d9c800608009e300ee20810408024fb01ff188016083d0ab0001ec803829b6dc00184e4484004c90a65c00420d49d000c6090c0c005c080266f000e44807608001a308003b3012181025a0802dc7000f4481e60c2b00028808002b303ca3080286535e0000c1e0168000e2d55ac0018080428900569c804265a688006c0800da30012a0800c0263d8002eafb5f4004809bd60f00000c80c0490dc4003808019ab03d34c802808004630c28448180081a77d001c448014081e71f000b14802e02c53800260e34ec0036a545e0010c0800935003a98802a0804b5902ad4480c62e1aa8015c089d381000030806008023c5003510819e08007e11c9a64801402a57400ca1ce918018616a45402e808003b33f699c800e039b00002408078e5000358807e0db40c0030082b0bd0005fc8016,
  0x3dc690000a0355a400ea01d418005a0382ec0002023d500012080013d0201448064080006d65dc9c83120800097aaa2a08060474de004e6da7bc4001a0b1b6000ccafba48002e080015b33641480b008d399d0000148012095108002222fc8c005006116c00d2041860000c0815c7d000818801888c82800105e78f80024021ed0001210aa240024080011b08005a7010e250024080002f0990fc804a6cf06800121b106c00240821bff000364800608248f5000bb080460800c9d098154808a08014e7000cf080621e92a400fc080015b0596a480f0085fe40102492410004008f22d9000030800608142a90000b4808008002bd27d2148186176398047a080090700697c804c088a64900003c803c080f72d005514803c0bff7c00660836a610003f0804429cbd80004080128f1a21408042080bafd0042548012572b080066,
  0x3a1e8007a0803d3f0058ac80941091c400b007355c008208006830169c8839e0828fd300026c82c81084ec00f20401a800c40800029176c4080c217035c00542a67040034140064001208038b702a16880428f42dc000e0800191080022d0bff090034080017f00a500800821e750000a05ee3c0074567b14001008001df080047f00d50d00140300d40058248d9c000e2a2aa000280800e750242d0801ad2aa9c002a085b1dd000028809a52aafc0044088ed400ee04443001cad3eb2404bc0db0ec00480712cc001c40e1740026080183500991080e208619c00c20803ba500deb880520800233014514802006a82c002e0ce8f8002c0915a3300001080520bf10c00261c6580004608017c92876948014080510d00271c800ad4ec0800203336e8002403115000283082200008,
  0x53bb001383a6da0016a1c4764003608003a10116608018276c700076089acdf00003c809608000b5127ed8800218d54c001608021c100b6b8801808065a5001e48803c08000df023940800608006651b270c805612eff8006c0804a890012d080720804789008a64800c09c634b00001c800a080026905e86080080800f430045508024074878004c08001cd2ce3b0806c0813ea100130880ec0800b6f014a8082be08006831a6d6483ba08008050053f0801e0289dc0010088ef4b0000b4807818e91c003e084e1990000588078080026905ad28801008008e9001d5880721d3a8400780402840002104ce00012080065b00290c801c01e21c005a056c70005008031d500451080d0080d157000270802a03f4bc00020b6338012c08019ed000da0801e3c3574005a46efd0000a080015102e7f48042029bc8000c0801a1701fa40801ec10494004808a680d000054807e,
  0x835c38002a07bc3c04ee080be8d004e0881420800593003c848218081ba7f00044c8012802c90002e0800185387c248018080b6330004a4803e08021af000a2880366acc240004c1bbac007a080065bc503008072080b819004b448058080008901a58c8006c6d6e00006a0716c00500802ba900b7a48058c00654002605bf1800ca080061700531c81320d314000681042900480080388f00173082520801625000b2480040803fbf01e23480b001d2c4001e5b6a68002e5713bc00140804f2d03bb94803a01bff000143a1d9800060b795c0010081fbfb0002dc800e08051970002c080240800761086de8801c080179505124080aa0800a3d068e2480ac2658e4001a044b60000a0805f3b00b4b48090080025f04d994800804a00c003c08089b300f4ac801c08005a700ea9c81a40800e7d0973ec802a172dd00050080ab010009d0812a2b785c0366,
  0x8023b1000b1c804e08001991c0f3880c861af680066080013917d5bc804008018d1000984800c0804d2f0003fc80e60e12a801800807f7900317880a0080e35f000468800808003b9024e38804294f24c0016045ee8008408000f1028fe0818e059d94009002ed6c023e305238004a08013df00c8bc8070080243d00068480120801ec505e7d0804208000e30fc0b4805c08005cf02b4e4801c08301a9000054802a080438d01f60880900887f8b0000488042041ba400260818ceb000c6880189841480196080009d078f548356082c189000790802a95276c0060080094d00a514804e019e20012408006cd181fc880260800b6500154c819e08c0ecb000070813606d4c4001a0a441000040802dd3006498804808005cf085d888006309ef4000208003c70063f8804c0851ba700009080740520d8000608021f500134c801810c63c0006080013d0800257011f8100fa664e3c001e044610006c,
  0x8013f900d2b0801e715ec4002a0800095028be08022083b740038020c9c000c08001c100a87c80420892edf000070805e090b1c005c082407f0003dc804608005651604d080ec080d5f50023c8800a107124000e080042702ada880720e2dd4000a02c730001e16625400720800af308109080a8c800a002de0854ded00002c84ae7188a8001e04a0f4008cafc6b4001c081297300378c802a08014b1007b18807408000e5038c80802e0800dcd036834802c0801a0503582480660389000028047c70000c0810f07001d2880d408019ab0060b08022080095500f174803e082eebb00073080220800b1b0274448062132038002a085e6400240a445c002208468df0004c8800e201d0c021c08001eb0e387c802808001fd016af4807a080204d002350827a2fa71400140802ee7003adc80040982d1300000c800c0814d79001fa4816808000b30284c480025e63a0008e,
  0x80146b021f48804e08003ad014fac802ca0fe140052022b30002607911400ca73779002a204c1cc00420801c55052898803c1fb550039c0831f7b0000588034080100f4c8510802c0801bd9002b7880641e46b0002638303c00420805d5b0008e080240800a6f001898800a4b96840042080011543c38080cc0801afb06a69880b408000f10c22808018317010001e0804369003774802c0804faf0035a4808808fa54002008000fb0174948052032fb8001208000d320fae4803006c3fc007e080c029002928803c034410002c6e25b8000418ae300030080004308000e306081100a2080233502c0f48026328e800078080093502d73080221bb094006c0801537015d5c834e08005bf02cb6880863c3694000cb1c55c000601b96800160b57dc003e02470000460979bfd00000c81ca0806dcf01c720811e09de0c012606f5580254,
  0x8004a31978a4814a024f48000e081fd6900016c800c080151700658480280d21ec000808000670800083235f95003408018b9034af4801808023c904887c80aa1edd98002209653dd000024801408000b50b545c80f60800b5d003620827c0819c37000328814408026ad0046608010080002b08001190c7d4100421fb4a40054082523b0009cc80726e88f000020800cf117848c802808013190c231c805a08021fb0617888072080065315dd34818eb61e480198151a080186211484005a151fa8001687072c001e080016718e19080066c20c400840810d93001af480660ae5700038080009508006a3031f0100a60838a430000548006,
]

theorem S0 : RSFrame.seg 52065310000000 52065310997866 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000014514104504415115515545545151555515544555555555555555154555115555554555555155555144555555555554545554555555545555555555515555555554555555555544551555515555555155555155555555555555555515555554555555555555514545555555555155555515555555555555555555514555555555115555555555554555555555555555555555555555555455544555555555554514155555155555545555555555555555555545555555555555555555555555555555115545555555550555555555555555555555555555555555555555555555555555555555555155555555155555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065309991808 0x0 D0 7629 = true := by decide +kernel

theorem F : RSFrame.finOK 52065310000000 52065311000000 52065310997866 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000014514104504415115515545545151555515544555555555555555154555115555554555555155555144555555555554545554555555545555555555515555555554555555555544551555515555555155555155555555555555555515555554555555555555514545555555555155555515555555555555555555514555555555115555555555554555555555555555555555555555555455544555555555554514155555155555545555555555555555555545555555555555555555555555555555115545555555550555555555555555555555555555555555555555555555555555555555555155555555155555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065310 * 1000000 ≤ n → n < 52065311 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065310000000 52065309991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065310 <= b) (hhi : b < 52065311) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065310 52065311 RSData.cov b hb hlo hhi
