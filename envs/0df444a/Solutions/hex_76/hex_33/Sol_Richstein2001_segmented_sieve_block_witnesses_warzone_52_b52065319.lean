-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065319
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:55:33.859744+00:00
-- url     : https://prove2.me/submissions/7de82dc5-e9a1-43be-b96d-1ca38d31dbae

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065319. Every even n in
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
  0x4e804000808000834a053c800c081198d0000dc8030208f3400060800ceb2ea240803a0800463129414801a0800b51097af8806a3525840038027efc00640802b6d00524480141d11cc001c06470400de08002c5757fb0802608022030016b4804c0806c9100e76c80445186ec007808038b701335480ac080a49300d4f4824e08000e3015aa0804e083501700004c8016080575f01960880366ed66c05884eb4cc009c0804ec10015cc80120800371508680802c1c1cd8001c08005a7027e708008080bac1000520800c08114bb0003e8803401d0a0007e08020510378e480020814927000be0800c0800fbb001a78805a0803e23001a74800608016f90017f880360801aff0deafc802a0270c8002408001370d4f8080940829875000be8805c06a36000283e913000300807f8d0045f0807808423f7000300802c0a14e80024ab2ce0000a2666c4002c0801795001c4c8012039fd0162c,
  0x710a64005885694400240806bbd00090c80741056d4000a0803fe90006a88072083091d00020480d46d1cbc000a08012df00c648802c15e810002808021af002a608042080010f01fd4c80a80801327099d8c8020080110b033ff4801609b6a00008080009d3cbb30801e080006b087ba4803601d0a802082c72b800681ec208002e0800029507ccc802c03466c005a0812373000160803408004cd433a28814408219b5000330806c2818080060082d32b000198820cc1414001a24276ec01b8080358f002bfc80f408006f100ce94801a08007570034d0801c08003fd033618801e0a12b3d00000c800e108020001e08008e92d5a7c80961bcd28004608042f100087c805a022ba8001a0800fa100d0cc802e080029508002ab025de900a83c20b8003e933f34005a2773b8007c080b387000bd081be04c37c037608005bfd3024882062c7704000a335c58002a,
  0x8052a5002db0801e1b8b6c000608096a10001b88004080001308005291a20810038295090001e08ce615000014817a0802209035aa0801e9543ac006402093402ae04f7800108038a700342080033b05afbc800c08049df00358c800408001fd084dec80b44118940006080273501ce1880782d5e6800b408023f30d0800801208005cf2a0ccc800cc64adc00ba0817d47001b30801808000b36cb76080300345c000b40801ebb016e48803c03fea00038081c0d50004f08004059b980042080188f008d9c800632c808002c080021d051980801812ec9001ba0866a0f0001ec800e080029303284080280803f37000390805c09081b5000028812a022b8400aa08001cd074a1080721b70cc005a329798000a03578400128e5e40001e080d48d0008ac8066082017100028880201ed08801e40802a6b01737080c8b5c8a001f8052c90026e06b0c4017c,
  0x8008f51ec1408028481a10003e0dc9940030080025904de6c81e602d4a8000408064750060c08012080003b0800053082bcd0014894e3c001602cd48001e080b65900258c80800801f0f0051a4809a080044f003cd8802c08000490e548080040801d7d013818809c08004fd1ffbc081f8080041901af70807e0802b3f0032c48048080111501361480140818bcb0002e480300802a8b00352c802e0807b1d0004e080440807721000658803c0806403006a60804e31efd4000408d5ac0036080008303a530802c0f8ab8000a080092b011bec805a0800a99010350800217300c00761cf2c001c207977c04da081ce19000408804e082cbdb00026480144bf02c003c206984002a0d1d980018a1e05800720803509007d2c803c08019790017ec802e01ef3000060805e1b0002dc80780809d27001c74807408006a302ca4c8004b04c9c004a2923d0003402587800200800469d34888800c,
  0x800047057f008006080099b146a9c8018080e8e50008f480b60800a670a8c2880b2082c2c000608018d7007d8880d808052e5004038800207596400160801dd7008d78801208006fd002d24800207b9a000b408005ad10557880420803481022bdc807c08450d1000084806008001c1013bb480fe080026b03e2c0802208084770010748006031b9000360809215000a2c801404468c00a2085a4800c008007cd00203883a008005b30065b8824808008e1005d3880e408026690bf30080641cea9800242320500104080215b005a38802208195a3000abc8006297108007e080ba7f00053480180800529003954808608001a308002ef018d61003008034bb007d00803a1750ec001408c7ac000c0742ac004e08010e701d1d080a0650670007220025c0014081f7cb001034802802517c0080a372e4009a12dda00320bce6a0039408001a5ab5748803021cd38002a1109040002,
  0x804253024e1c81100800b112f67dc824408001611193c480080cbe8400240820a3b000464805410fc4c003625d3f00010d1ab10001a08008f50461bc8072030cf80016080032b08003e501da2500e40aadf3100000c8018080013731adcc80ba22f440001a0e633c00880802c9f0009248002780fe801140800251b3249080ae080e681000584819605479800f615feac007807b6cc00240800dc7001464803250744004300f4f200056080066523842480541792ac009c08044ab000c2c804608d5bf5000018800c08020ed040dd08062080f2bf000404803610000611764808082080151f0046ec8014136c040016152b6800180333a800de080429d00056480de0800035080028705ad8100b608080db002014805e080091d01264880840806e29000ff0802c268f8800b40d42f000c60820a19000b0c81980dba24040e082eb41000128800c08578bf0000a080460805e9f007f44808a,
  0x1b5f0004c01a6580030080251301d4d8802c080101f18d240808e0808e510078e4800846acfc001e619d78001c1ddc600030080085f011340800c08006850056b8802c4f3630004c080489700967880c80800c31001298803c080c917003c5080c008010bb0358308300053570014e080016101d72480060daa4800261b4244001016b954001e059760001e08047230035dc801808e434008c16cd3c0018955c0c004608002a113776082d801d15000c00802e8507403080a008030fd00153080140808d37008cf8801c08089d100195080780c44a0000c080124106d45880080782f8002a08fd4c0010080415900651c800608111fb0001c8808c02b3a0002e0844bb700003c80de0800e6b02b6f882780807ef10002c8809020d728004c8bfda000f00c2400000e0826f8d000b44800c0801bd7000e9c8030080b69f00337480280800dfd190ee4803c,
  0x5bad5c003cce2e8c005e08000c74b58808006028674003087a554003e08484c10000f88010263fb8005a080080f7989fc800203d2400058082347f000e10800c082496b0001988008085cce300002881ea080180702a77483661a38f8006e08000c11bbf0c80400800095555da4800e0800fbb0d1050800638fffc00640809ebd00033c81020817891000108801a6c580c002a080078d201f70800c67736800a67fc41c01460830ebd00058080d6044634008401b9cc014a0801369001428806c0802573038a60801a0801655011a4c803a02692800080802ce3000cf8807802a87800841337f0001208004090e5844803c0800fa3292994804e09ebc9500000880cc080b015007ea081ce046cf4012c023cec01d2082abbf000ca8802a088b523000114800c082ae2f0002f480540802e03085bb4800e08021af00ec08801208002771406cc805218a350001e080094d0609fc83c2,
  0x16ffa400420800ab5cf40508006080e13100099c802008002ab02a82480340800cb300159c80d80800f310282e480c010000fb01bbf480020225c8016208023e312c19c801618e0e8000c0800425009960802017102000d002958000022b558c00361727b000d608000ad01c734816a08004190a633080d2027bfc00640803821002d548092080b28b0064008190b9a1e000a20ebd4c003c84f1a4004203bbe0003c08000610391c88066084f5d700012c800c0800c730a4994805c083229700007480300857ce9000034801e254890002a0bf9b51000004800608005db00f7d08012a0a0ec007c08005574c08b4807e080037104a9b8816e08265cd000084802c0854ef300002c8046b36b3800e6080aa35000b5c808408006b9072d94801208041ab0124c0802201e42c00141c0a4401140a0414009008002571aa9ac817a1e3cc80052080013d00b3048008080a6b50006a483d8,
  0x81195f000204808006a8740022080591b0088c88078080ff2b000288801a6ed5d40040080b00500153c801480bc0c00300808f83003a64802a0ae94750000088012ad042c006c544f34001c2376cc000ebff4880010080106928b31880020804b31003dcc801c43cd7c0060080076d064d94805a020dd800960803c17020a0c82a2155878003caeb660003c08010a301b86880221a7b040026451c58019e02b92400245367a40058024aec00480b6bd400b6083ee800300824e0b000b688036080521300a45c838a18bfc800a8080630d000f6880060800d2b30036480240820f0900044c804008005c902f8ec80120813bc1000900802a080016fae6d448006083ec990001e0801808062dd00129080127864a400240266ac00ae08173d50006a880260807b8b00148c812c0803d4300b4648396080074f02e5288022cf17040014cc0374004c,
  0xd62bf4006605575800aa0850341000064802a0800a3d0d0d00800c0800af10016488012081f36900040c803c0802c410072d480a008059bd01a37c8026022240016678b28c00660cedd8004408001bb14e96080280803c29053c108054200000bd04ce880260802fdd00c3dc82521724c802700801223002cc8814a04c8dc000637ede8003c080107b01714080960d858c0004021fb4000c3c729c0084b76f6c005c080098f0408ac80600800095017fd4805e082cafd00013880d80806803022d5880121d652c005409739cf0000248048ae942c000603d4a0001e212d0c005a06bc10008003f130002208013870025d480080800301908f6c800c0806ef300022c805a3a7a70002a31994c001c08019b10d3b84800629ad08001a0800c77006d0c80460800611029238812c080013304cce0866603d4f40044080004708000a712abed00540ec164001c,
  0x3e2df00022080003b080015107edbd000eb3bd500030033b30007054c5d0010e35c4cc03d20f3930003e08204890000d4803008003a900afb4801e08010b1016be8803a0801fd3029de4800e08001bb08003fb02e46900a03b9748005650258c007e080003b07b440c058023fd0003808057890005608006192674004c6ea47400260352d0002e08015370237248038080bacb0065cc800a0811e930000f0800c08010f3128778813e080064db6a7ec821c02dd5c00020800a7b00538080a6080134509c3fc8068083b11f00005c800c0800649007f7c8006080044300c1c08040081972f0015c080260919ad700001c8066080136d2ab58881ea08237c50006b48396b83d8800383c951800242c45300030080017f04f9d0802a03295c001011808c00260800c83008150803c89e53800460800a39001c8c8014060bcc0036d11328003401b510007e040e840030,
  0x80e9a10009b4800ea75960003408006f10070f88030080046900baa8801497a5f0003c2cb3780070080de4d0009d8808c0701c000767adfe402dc08000a303aaac8086196510004c03bbc8003c144d80006815b8d000d0080018500e250810a01b73400700810b83000dd48002080771d017b788082b1dfd4000608062ad002f8880a295570400320800071080017f038ea1004608db24100003c8014084553500006480480c38fe300000480242e9ef401da080033501cbe08016080a2070085a4815e77f0780298080ec2900091880027c324c001608000bf019b78801208366670000b4807a43aec0003a911c3400120383280038019bc80238083119f0004988294082a289000060801a08012b30707fc80100814c23002dcc801802904c003808062530002b4802e9867f0007a0d95d400580803ec502b3a4808ca0850c0066022978000c,
  0x800ed115798081760800463026234801c0806e890012b4802052f3f400be08004430786608116080f7690019c485380801147002a0c810408013d901432c802229cbc8000c08002330407a0805a08b4c4d00006c8092023fc800302360d8005474fe4000240936f8001634a544003c05c814005424c84c0080152d1c00580800083088284804a244a68007e080087111c7f4804e08008270071508004074c280056108be40004080dfab003a74803c0800ddb004f1480b608003fb10951080765cd8f40122295d8002be0e87cc005a080f5290023b0818c08001bb0bb82882341819f0016c6097c8000c08045bb0009608036167124000e0805dfd002f78807e0818215000134802e080051b016800803e01b424005a01e77000162082b40006ae6708004e0b001c006608005934bc030806c0852c7f00004881dc08006ad1924608172,
  0x3a5a080152080050917e204817458792c015c080266f009bfc807608008272dcfa8802c0806ee30003b0805a740e6c00220783a8000e08016bd065a8c800a08001a527b808807a0b0e3400043bf2440006080040f01c5008030080025716ef608042080052f0126fc8096025950008408016a900d0988008435b38002a0800a61006e8c8040035e14001e0908e80122224d4c01960b7138002a083c09700008480440802e3307f51c80c0454ff404746282bc01d80804b13007194800e04c3e8000c978d30001e080074f0042f480a201c0f000d008023ad0121b08048080023901a28080060800815001f7480020ba130008401b758003c0800ce50db4f0801c0d969800140214d0000a080048108ae1c807208001f75c1a688042368094000e0fbf48002408454d500005080343f3d080030081a101000618804e0807f63008cc48066,
  0x80d397000210805a08648ad0000cc822a76e80800100d81c8002c082204f000fd0804208012cd1537c48010080061f003f54807272988800cc0803445005bb0827e2c1eec001c08004eb1d36948054374214001a08001eb009e0080240800647030c0880240814da30012708070d93350008a08002693c41dc80662394f000200d7090011e0bbd6400666a5048003808114a700141881ce08013df01b38c8078032d34017a080040f00375880841c0cf0009a365c34002408013f90108248012080e2570006f0804808003a100b040801808002d7016b30809c01b0a8001805b96800c20807c67000b3c802208031090136e08032080323500142c8214086542f00011480cc08007370078cc8084301e84002a080010f08002a500daa1009cb9b0c80006671a3c004208006fb017b388048099648001a080096b874ba480960802735005e188024080061105f3e0803008151190001008124,
  0x784864003415efdc000c080a65100b2a4802005713c02a408005cb07641c802a0361e002b802be90017608082330002cc811a08067ab002450804608013d9004e6c80f812fbb4004807c7e4015c0801dc50c767c801c080159b00173480320817d29000410803a8c106c003e08233b3000500801cad6e68004808002d7005898802629998c00466506a000d4750d280028080006d17ca78804a23e6ac00d0081a6b90010d4803c0803e6300516c803c08002650081e480084ab924017e27aba8031208003731a850c80680807bd300078480be8398f8002608012bf000f64813e08000a7080038b08bc0101800803d75001100801c0801a2f0183a8800c6cb2b0023c662288002208028030079ec800c0317f400021cdc68001c08011c300c12080cc0820a5b0000a88030089309d000018801a506e54000c0806781002ef48066031a50006008001fd021df08190,
  0x426e4003c08000df0251ac801e080003b08001cf18ee81004e084cb2f00027c82e8099fe402be6d606802b8080011901f6f880140803775005f0080180976700010095f10004a080019919beec802e083f40004a0cdbdc000a267798002c058f40002e3b8164000ec1085800160567fc008c182edc00480412cc002408006d3134e3c806002a64c00600801433103f24803c082192f000c1c801c0801b2f0dcb24803e92428000540812e69000518806008000670dc9d882bc08043e100db60803c3d9cf800680816ba9000178803c1020a0005e625d1c008c7dbffc03340800337c35934803608001f32464f880440800a310037f08168080040f2c57e0800c0808a6d0036b8801c0800805013dd08014100000b080003b7458390058080003d08005bf0a111900600548e800249795f00068023a200006080097752b994807208006a3004f9080960466fc0144,
  0x8020ab02b2a8804e080448f00fda4813408073030003d4825c4f8e340038080002f592a2c80523102d801a4020e50003e0ea964016c1cb8dc00b04acb84005406d99c00ae083a080100083724f000108803e081cc3300053c800408930400420800c83254310806c9f1908003e080df550011bc804e047ec0007003372000bc08322802ee08080ff00f5448162080025f0346588142082551300027c801a08002dd017ed0808206c0fc004818c96c000606d23000240800b470d0c388014080064101a3808036080986f0009048330288cac00102a8a3c004e080b0bf0022988066b2140c0020150d0c011a0800c41001c18804c262320004a084fea90002b4800417ca84004a08043bd012dd0800a09d4ac002002968c00f408007f700b3f4802408004bd182f34804e05c01000260801b5502ba5c801e08001df073d48800a,
  0x8019cf02874c80d230610801b008000c77e238880b40acec0026a0476040146096cc030000208118080af8b005c7080a208013d5002904802c400ef40028025ac4001a08002cf04b5f0803608000ad0bd4cc80d808003fd01b10c801e0801b2f005708800a080005302d384802008001f7016114801e0ac61b90000088028068118006e08b9935000034809608001370799d080100fa470001a081ae990007b4804e1118600186020d7402e067c0ec0002080038b0bda10805e1d5b8400720834f4f0000908036089d7e30000248002080019108001b100f401000601aaf400220800295006e70801e0803e5700165c803c028734003c2b91040014080733d00023c80be8e8420008a04e75c00f8080127d03d8ec80ea0354980064080020905fac0810810b150004a080025715a7e48006080048b1b5b908016180000b63bd0c8044082bd750000d4801e03c5200010080a8a9000480803c,
  0x801aa71da780803008000c70857a081100a180001b003c3a002d408003290b992881d608028bb038e54804c080214900081c804a08024170f566080240801ac9004738809c08003c70bc3e080581cf770001408005ad01ccb8802a08120df00233c801834e32c00224a4f00008409dc380080041c180064080018d1dd570808c685e580010080024b0428b8803c080d925000180801a0800985bf5e648046ba5f4000f00802135002b20804a0b818401ea080d7a700556880f808090e9001868855808046450132b880820f20940014085ed830000dc801e080062f006b30801208004a9054b54802a080013708f9a8801c08003df007d4080860824fdd0001248028080064d03c7148008080c2e300562c8030080688700f7248022096b70002a0800b3f016a4c800e0801a2f02a7c080280800359014970803c080955d0002e8803e0800065080008b0e504d008e0804fb7004b60801e35100c001a0ccef000104381b00012,
  0x8029750a29c4822c082ab53000054801a01afb000220f1404005608b5a000a0080c293001aa0802c0800071032c38836008007bb394dc880644866c0000c132e8800420fd14c00360803f0b00067880242d8430012c080222101678881222634dc001c027f84006ed30b40005408001cd008758801c080b45b006720819e1cc9a4010808006ad005f4c813217cc10000e085964002e5236f8006c0802047000de08020067060003608042b501de6c800c0802335001bbc83ea7ea8f8010209039970000148130080079f07c32c802c03f914002a08004a9863828804809539800460803b39004be48002a18d68009a027cb400c20314e000ba3e746c002201ee5800026ad7bc003c080031d0138a4803a08002a5c459d8805c025a00004c08000e901bfa880549e79c000060803d6f00909c80780801fbb01485c80a2,
  0x688a400ec02275c041e08d13803f60801e3d070464803e08002f5a1f800803a080836f000e048014082be6500007c800a1d4e10002008002bd1540d080540b76e8000494e060007a083594b00039480301512140058d35e64003208010fd2f744880640802c69008bb0804416e418001e080336701693c80166a0a40001813c6b0004e08000ef022ecc80fc0785c40038ac678c006c081efcb0004ac8078080116f0243dc800a0811f63003330804a08000a7080012503f07d00f603f83004140800655055bf881480800035080006d141f19000e0803d0301423c805808023ad032c4c804817d7ec002c080047f00ecbc807001cd7c000808018b30b61a4800a080023908005290150c1008c0b148d5000008802408016b5081320821609901400ea0592a0001608037f707b5648074158c54000a05a9d8002c0803ebd0186e080040909780036062d3c00bc0e5484000c,
  0x800233080024b07460d006a080092f0100c8806208004eb00b01480820802795003420803c0800b1b00de78801a34e92c001608000b581fdf88066082a60500027c80080803d7b0307b48064080391d013c2c80180800257026334803203ccb0006a040efc00a20800fad01a9b88200080399b000c6882c41b0ef00498080629f006740800c0862df70000288016026754000608145d9000330800e0800a7b1ce994802418a1bc006a711918003c0801525028740801808000ad178470801e080033d0ce46c801e022d88000608002cf1286348008080007f02334480160802d89012db0805408003d1010278803c08c638f00003080423bd504003009b0040006080d8550057c0800201a8c4005403a63c00460358c80036bd7b840038073964000a05c2c800128f508c006608000fb08004c1010db900747b8cc000a00bbf80003025d520002a0af26c000e0800199014830809a,
  0x90994004208000490800593047f81002208009a30506648044052b34002208040210026d080140801a2101635880280804d2f0161b880540803ffd0003f080a402aba8007808019a91b76e8800604dd940024080035b4fc45c803a0800eef0e1e70807e02262c001444b75c034e080520902375083f60f2a64000608032e90082d88024080009501d330802208045af00060c80321a2118003a080059347d99c80e608002ab014198811e03b61c002a08019ab01204880121b891c00060802383000978804aa5383c002208003010326d0806c02c448005a0801b47003f0c802a080023942e7f08014375178006c0ff91001060246b402180815dbd0021a48424080019900c0848036781800001408232c900012880c408001f77124d080200818bad00203080121a03bc0018082126b0001e4801c0808bf70003fc803e8d36580024081297d0004c0802e05703c010a08f6b0008a,
  0x8058d300150c80300807c19002544803e081280b0001d080060803b11014f5480460800b15267d68801a08181990012ec80360201b8001609a0ec000c3d0b84000c080031d0725dc80600801ad5002c4c804a0a79bbd0000088018080157d0d5c9880b45ee73001e005969006f00800a6f0080308054089d0e700003880341e7da0004a087892300013480602b67a4001601aca000121c7ab40020046bec00301703cc0016031230000c080f7730009a880062343e400184349940038082b55500008c8004080634f00483c808c08006bb014bc4802208461800060811bc900081c800e0754a000400847f7d0000608030080033723cd00800c233ad801220801f9708a524814819b0cc01b20654b000e2549ffc0486080ddcb0002a08192080107900f38480140807901003afc800a43b480001208029050084cc801a08060bb000658801008000c11694288002,
  0x829221000a9c81a2835338025a0f34ac0372080c55f000fe0806a01e384000e080004f1a04b0802807326000500849ded0001c0801e0804c5500b04480280800043037b84802c080026b080044900bef5000a21ec5800603848b80012080201107c56c803801c01c0004080071f05ccac802402ac3c00360929047000018803e02c66c00961a66900094105918016a080047f02a844806c09ad40100001c801208020470008988028080165503cd98806609612bb00000c801a0810519000d7880700804369000438802a08019db033f9c80020800eb93809b0805e080002508000a310e17505e294b1b001e001a55000127e4314001a08003fd01e308800a080006706a884802a23f1900008080653f003c8080c04000002d5e5d0c03c081737d0002088030040aa8000c0900f0f00005080be4e9b3400780c15fc000e090098000609fa4c00940805c8900129c802a0801f0d002d00802a,
  0x800b9b16b2648030169254001405ce3c01bc1ba7a4018c057adc00822ba628000e083756100004c8012165c88000436fde000c60801349004b6c801218cf900068b05a6000640823f1b000738801808077b3002ef8801808000670bff28800c0ceee0001813725000a4c7106800ac080017b013710809e029bcc007608004450048a881ee04bf7c001e021b3002b252d624027401f4f400960801a5104117880200a5b9a700000880603bde1800b805d738008a100028300825c8012080d90008a08022030b17bc804808009710b976c80080f9ea4002808038dd0076bc80380800a8128b2a480060879100052040d04000808f63e500001480901a26f4007e0801efd0038e0803c0800463587ac880460800d6900adac8018b6d75c000608000df01b8a0804e080011906f8ac80de01b19800f20a38dc00b4,
  0x846ec006c080011b06f944808802f5d40024129b6400c808011a70f745c8094080528100363c8020cfc56c01b64ea5c8048002a448000604d6fc000a17bb78005a0edef400a81357ec0006db4a5800080805d3d0165b880420801723003a4c8066081180d0002f8802208008e1039b1c80cc08032e900192c805420e9bc00c608004b1022f388030022728000c080fd550040b0806c01ed08003209db64002208099bf002070800604a154001e080041900f768805a215f7c002a08044c900384080a2143cc4002608001f32235d08094080380b0004f880380804c0f00ab388022080259300630c81d608046cf0017f880ea080e24300016c804606cfa8000c0801a2f1408508012823a1c000c08002f904ad548012166290001e080025702073c80f208024f700e7b0805808007cf54d200816a02143400b40803cdd0278fc814a087a100196,
  0x800313080033d00db4d001e0235a0000c080151700597880481596c80060077038012c68a560012c0877b1f00002883d20b848c002e080010104eca8804a027c34002408060650003a480460803f8b0199e08012105f3c00440ea0740052080016f22dd308014d3b0880088172a8800366dc6d4006232fcf8001608006fb02a0b4804e080099b017ca0805008001070feec08202082059f00011480ba080373f000438802c080a1ed000170803a08009f5183204801a03e848016cbb85d00434a872e8005e0381cc000808002e300de94805408039830007fc804201973000480800d21009400802e3bddd4005408000e302bbb4804208001af119b98800208003ad295f5480040803ba700233480da080033b076258801608012fd003e34806c024354007e969ac8000e080eac7003394800c5c3684006c0808e51000b14804808077c5000464806a0be7580086,
  0x8244000a808000130f825080180800dd3507240803201f174001815df3c0054080041900d2c48012080421f000fa0802a6ad7ac005a0816b170001d880240800f530262d0802aa2dab4001848bb04001808005b30162bc8022085d42500004880480ea16800300366a800500297280016137b2c0558186e34013808000a7025cbc804a01b0380078080144d04a138800608b5f4007e0d5e30001808021e5016180805e655ee400425ea640000e09a874000608002ef273d88812a36300c001a080157f00b830801808297290001a0809c025c18004808006bb009e98805e080164f2a783c80d808126a7001eb480320896b35000028800a41afb4000cc8289c009208017270059a880340817fd1001b30805c2784f80010091428300001880740340f00154080c1030007c880da08072d7000f4c80300800bb95342ec801c0a113c0020,
  0x164ae0001c0802a1301e91881321b933c0012184e60003812b210002406d478009a08002a50c2cdc804a5f7aa0026408000ad080038f04cd990378cea6680016811134006c0800617003bac80240acedab00000c8032033de80052080008308000b52ce23d003e080cc61000298800c0802467010300804c0804d0f000708802a73a694000808001b724c674801c398dcc0042080035f01ef4880787a8f080038024568009a080006d1f5024801802efbc003e081c6d50006b8806625b644003408325670005f4803c0bc0f400060806f830103b080484188c0007a1472cc000603e6c00040578c4000904cd460000c37c3c8067208015c502b9448026081b27d001e98804205450c00060807aa5000208807208019990afc24801208dee4b000040800a89aaec0044b73d9c003698cc78004c08000c508001c9027421010e0801297006edc80a2,
  0xa40ef8001a08a061b000064804808014b717b3dc804e08644e90000c880400800463647b3880ea05c67c018809ed5310000148280080894500021c8014021214001e0800dc70029e0800c08c5ae500005880160802e5b01cc748032088a0800a60804c01005dfc800c587b44009c094959900002480420839ef50000a8804a06c344002a08c447b00005083c0050b9000160800cbb277ca48042081e33b000180804a05e0f40052082a8fb0004c88080022cd8000a08002e7009a5c801a08135a900310080101849e0000ea20a240064d9d4cc004208003b34dae5880c27692dc04667ae6c800a401f3a0000408117df000768804ecc34a4003208025f7001bf8800c080016f080017f09b84100304028600048080134f029e7080a208057890040ac8058080ce8f000f9c805abffa7801500811b550001088048af3818002c01aaa0000408018430028f88020051248003c,
  0x8009fd01527c802a030e8800140800449043f70800a1b6684007803c9fc004a080078b01d278827c199cc00292080159106801c81c4082d7630005a480d00802485002754815e025b6800160b457c00324abd78001c08021af0009f0805008108cd0012b08012080c9cb00062c80400800071023a9c8018a95c9c002008006110a5dfc806608019fd000ef0802402a8a8000c080017f2e2d9080480800133643600801038bc2000b4080009d0991988006080bc5d002a9c8006063f60005acf3bf4004e080011b0165f0802c0803f80430080f7630009a8813a6c395c00520803d43031740802a5247cc01b6110580004a0805b1900acf480fa50e188001a08003fb0083cc805e08002e70220c88068080307901ceb880fa201204003e0201e8006c59f5f0000409b49c900001880140800c6d0a8f4080d82e0070000a080368b0041f4801a0a0d7800a0,
  0x808bd50001b08078080026b0903c08068058fd0006608004c1003a348036080d60f00021881de0246fc015608004bd0050d0811c0804f250007d882ac056bc001ce0827b290000c4801c08011a70015fc800c08003350107c4807278aef000020800a1f04bd34806c080358d000cec800c08003d14c6f6c80460728d000147d0168006c080063d002b10801001c230003884dfa0001208030df03038c800a273a98001e080ea710032948048080c3130022ec80a20801d4b150c18801a082076b00162480660804cf100494880520803c4f0116f4802a08b620014a0291b400ae0802011008b508150081c1cf000270808005407001540bb4e8030e055bdc009c04179401cc3000005d9c074c00812b29c006408013f9020eec8072080001108001a5115ec1003008000c108001fd01e961001425bcc800220801f5100158480b00800af1060cd4803a026e20001404a518003605026400a0,
  0x831591000240801e02040c000c080474b0083f4802a0234a8004e42255c004e0826c93000060800e08084f1012dac8048028f7c000a0802cb7039f60802450386800360d506c0008675f94001c0802983021da4801e0805ebb004c68805c08005ab04cb1080841d13b801b6089a8c000a0800c0b04a988806605e29c004a091d1801740807bef001ea0807c0812e8000808080db004f78801c0800469003de0805c01be78000a080042703a53c8012080006d2b1790805408008e900c9788096084f0c00300319ec02b808fbee7000024811c5e5c640292082a5230000f0804abf5b8c0018080edf500194c807c15f27c005a05d9c000205c5e8000be039234002c27b1c4005e088bde7000030804e080007f08000e902619d0020081150100016c80b4857624008e09e670006e08001c90091548036084ef5b0001a8803c2cf1d00010,
  0x6f93fc005a08012af03d608805c080003b080004704fa31001608006070491048086080257300fe1880040865cfb0000308062080071307b9bc815408181c00262671e8003c180002b10c060800a06fbc402be27ef70000c42e688003e0795dc004208055b101f29880782a5d280022080246b041cc4815c23e2b401ec080109d103404807e044d18000808072cb000c88803c04e010001e126e440064068874002c03de34001204add00018080016700ad8080400800d810fa200800201f48c000c2f8444007808001b7088f24803008038dd0012ac802a185e4000100788a00060277320009621122400244c0374008a0801aff1b0b88802c0800fad065480847a08058c1005af48498080038f00ec9c801c0800049050ebc8078216d1400326cd8d0001c25a508002c08002bd025fc080041c5ee800360801de1000abc8006,
  0x8326d70004b480660800cf1019d208034081bef300049882e208006559b058c82c42daee4002c042f4c000609d480f000008806a95b05c00ce6066980048067f780060080d76b00074882ac0800fb504bc50804c03b2c8000c0800b6506540080180e1570001a080cc1d000bcc801c08032cf03237c802c080006508002cf07897d00a00e7ce400422c3c28000e102004001289ad780036082f07d00085481da536d98029a7c9bdc00060216880028219198000c03bac00024080de1900010880c008029bf0b83f8801e080037300891c8014080031d0c3fdc812608046790079e88076028f2c026c080c9eb00074c820e08075d1001ae8800cd63170000202aa64000c0800cb500c7348012080202903c2508058054ba000122f0994003255c3d80022080028139a104825e3b04d801ee080079f00211c800c08177010003f481a8080078b004c5c800c,
  0x4c338c001e028e3000303174f000720805bf10010bc809008098e300045c81080800061080007f082a35030c080026513d4fc815c120cb403660b09a0006227956c004c08256e700075c801401c8ec001e085ba00064080392f001c38800e0803cdf000524802e080f60b00012080c24d5e4400543a546400120800139028870801622e9cc0002283960000a0804b6500444c801e08149c5000bd08006068ed400440805bd5007b2c80244c838c003008003350698548106c07d280134081c94f0010a0801c0801693001d8880b4046500017c0800d810395a8832e25656c02fc0802bf905266c802e714078009202786c000c080fee90005ec801c0e6fdc008408b840f0000248006132d50000c08000290f08e8802c2a136000780245b0003c5a6b78001808001eb1dcf98809a080166d01d3ac801401b8fc002e01c3b00032,
  0x800295006c48802c07979000b20355a400927d2e08008e08006f700d8cc812e1956d000e20800d69007164802427561c000e0846bdf000068808e01fa7c00e402c7fc01e6080b9b700a2488014081b3b30001d0800a01f9a40006080235903fcf0800805cce000d808045f7009130808864b36000321a2cb4001e0801d21000dc080122cc80c00de4cd1a003004f12a00004080157d033c1880603eb338003e080020902bbec807c11c8a40018621b04003e080268301ad8882dc08045c7012bc081503738a0004c12733800260801f910012c480d8267f1c0016080006b02b3e0800c0a88280024080c685001800803808005d13400108006040844001208480a10000e0802ad9fef400460800b93116e808002080aefd0003a480882636dc00a23fdba80050080008906b828800a04dbd400301b94d40054,
  0x312200001e080dfa3005ffc816608000a308002c50276a90006d8af44002a08073df00070880440224f001ce080040f0e1974805e0800115108198801408e70dd000010804c0a2af8000e080364d003284804602f61000609eead0001e08002330bca0c82ca6911400032080e42b00142480a608008297cab50818e205c3c010e080220301f6e880ae4a999c008801e24c0018080081520076c80d831acdc001808001bb025eb4808c0800df3002744801208000e35fb5e0805a080094d005bcc80180855bc01540802bbd04728c80080801db700658c808e1e6228003208000e908001370bb4fd00580806f7d0006b4808c0800419040ae4806459076c013813c7c400bc844ef4005208009494d5ba880360837c4500014481380800c5b09dbfc805c0801223007e4c85320852c7b00003080080801e4902b660807808002ef69d5708004080958f000228803203f1f4000605a48800160800065097cbc8012,
  0x1a477000ac9d91e80038080064904c978800a08020ab00954c801e37d68800b4080224b00d89080e406c61801920800185641c348012814860000608037a906f1d480140804177021464801808036b9001d14801e08000c7013cc0806008016930d1500801cc1e1680008081c231000488801806c6580012081247500065c80de03e5d80076080258d00651c80620801b4108eaf881d408010790025f082b809490ad0000208238080283d004ef080262d4114001eb1b638008a080214909461c801008035bf00b73c801821e7e400600882e40012080229f01d22080320ac0f4000a0816897000a68801a0800e4b19b0c481780d4a9c00424e4f8000f01ff0e000f00800853cac740802a0f804c00b02465cc0384080078d0e5c3481f00823d950003b4813e08cf47b0000488026081906300107c801e08001a501c2a0805e0f1cbc0008083346300005c80060800337033a488024,
  0x4d3028001e0804409049df480320802b3d00d6888054bc8a20002808090e9002430800e186fd4000a0800bdd18e2e0800613eb94004204e39001d608007cd67816c8004080c5ef00039c80060813b8b0000f0800e53ae7400220805d6500c150802006a9f00028185a60005a080038b00a62c80186b1f3c015c0800ad91111a48380080112d24ff8c80280807edf00069c800c03422400143a18e4001c08171430006b480180813a990000e480240b78dc00c805407c034208001a3080033701a6f100a21aa13400120802da9001da8801c1e51900036080763d00f8648050081453900362c8018081adc10001ac8028130bfc0072080049d00b760800608004bd00348c800c080025112339c802008019a301e7b480460802ab90018f0801208001d318eebc800e3d86d0006c6e4a4800881ddb8800240800fb5063000801a080c56f0027c481080442cc002e0800dd50036608638,
  0xaf81c0024a09bdc003a05f2e0005a08016ed0012cc806610e5a0012008028210262e0818008059e3001b608008080a4c5003d90805e080c0d30004a4803008009f70056dc8066080eb01003168806e080402500bfbc804c0a5bf400a468cdf402b60801297003e4080420804e3d00084c808c080510b00066480120aae0000340804625001818801a080004303c35c80de082badd000238808808013690067388066080015147ed34829c01df44002a0862400048114250002a0332e40054c830a4004608014a104ab0880060357e40074a4da9400961bf5a800461ba65c004e3b12a0009008000ef00ffc0803e080033b0089148120080038b375a0c802808019fd018b4c80a8080016f0129e48018080f1ed0059f4803008028d9000d8c8042d63590017c08009070052888072bf5814039635568802c4080044305fbc0806008189b300010080360710ec0016,
  0x8092c3007b6c802a556ab8000e0802a6b00068c801c08247f9000c84803808044ad006f5c80be0800827002da8803e4a2054001c082387b0000cc800c081d86f000e4c801209a70290000188020047608020a4dd724004608001c91a0058808a08007b50a161c81520800d6901cc40800c01ee3800400800ec301f6688122712e1c00820800b0303b46083c0c30a200026080f36700011c80be0800551a0f638800c53b80000ba080042512ebd4805c22fe9400640271740026083fb570001408058c374d000ce080063d003de48072083bf09000070801008001df0105f0809e02bdd4005a55328000d0c5742000660d4a54004402f5e4001659802001100807e9d008ec0801e080153701ee0c80300802e7900068c80240802c8100ac0c8010161fdc00aa97389802621afe7400fe0801a8702cb18800c0a04b00174041428003c1f4930002a,
  0x86dab100014880c608250b100008c805e0807663006f308042080013708001a301da9d004e082092900093080ec5cb34800c4080205f0285f080b460ff18002c02a550005808013eb3960608012091545f00003c800c04a64c0014084bb710000a4804e0806727010360805a08004437db0cc805e08004277d32b08078080004304e18080a80804e850003f0814c080d15d000608842408015110c519080b008002ab336a30802a149f6c01d20802e37019998809808289730008988072084155d000224804e08017c9006c588016080179b00f45c8024080080f16a79c803c080067f0130748002108ab800120800f5b0043e4800a080483101ed2080260801763059584800a0ed9c000487fafd000180803c6b02f700807e0803e630008ac803208244450006e08070056640003e08abe090000448004080768501842c803e08007db1417c0802808003df1c719080680a21a0038a5c6584007808cd20500008c8292020ef8005408c07000ba,
  0x5307d8003e577b8c009408001cf0110c480020800a85c78800801e0849ae100008c803a8d11d0001e01faac0014081f8b900030480540800955031f1c801c47c73c00622c7de800d80b9b7800dc0801db3010620805a0491dc002408000c10320dc808a0800e4b15d4d0800e415b44003c613ef401ec0e23040382080025908007b50071a1024c080035900430880140800d87056fe080fc080dbb900213880422884fc002a08008bd3ebd90800c1bc20800063ac804000408000ad08004c103df45006e0382a8001e080056515763c8042080238300c6888010080006507561880360920dc0050019f9c00160cff30000c0800067039f18801a0ab164009608028d9079cb8800609f4dc0028080b82d00057c8054080da51000864801e097ae2d00001880240805c4b0005d08054bc1c78019a08be1c020e11cf5800500805a670046a880ae283f7c0252,
  0x803dcf000924800833583c0004080027700b67c80320373a800486231e80022124fa4005c392c2c00be08006ad06b0d0822e08019310077f480b60ba928012008008dd0aed18800408006cd099420803c08004fd9759a8804208156d7001c148038081f921000d9c800410fca40002262168004808001a50d638880dc0922e0004248b69402701bbbd401404d198c00480800d8102cb24806408005d5380274801a0842ef3000050801e85b8e4004651e7a80012019854003e0a6ce8001608005d1003dec80ce08000ad026000800404dfe80050080248502de6880a80372f8000c0800b89039970819c0835f770003d8800e035dbc0088080010d0b2d34806008001f705be3c80f808ec2a500001c801e08261d7000160814e080008b0800581052a0503b4080028d2e818c801e08000bf0574e080121353b4001a04e1b8003601fd3c002a080263f005b1880d0,
  0x80089b3f8a58809c03dcc0002a04058c00100801e8f0021e481740802a55007cec81620ea1e0027208021f50028dc808208087a100034881a40a7c1003980811b2d00244080044464180056cce4bc005e08000530a395080080801fff0013c080240213c800360801ee301e82c803c0cf104000a08067ab000300800c08031390004c8802c08236d5000610802e080017586eb54800e0362d8001808000470555088012080224f11353c812a791af00272031f3c01660802ac5065340810409d7ecf00000880ca415ecc00ce147148001616356c0066162630005a1dfc3401b6080d4e7000150810e093900300000c80081ef244000c106114007e083021b0000b08042a4ea2c0030041ca4003008002f559fac4806c080040f093efc807008016750084e480aa083363b0000a08198150f70019c0801a4d047ce8805a079f2c012e09fe4a3000008803a,
  0x3cbb8401000201b40014080ffa70001ac800608000a305baf8803a080a2b3001674807e0801391007f3881da080161906000c80b4044634001a05d488002a01d27c00180df42c003a2133900060080666101df7080fe036c8c000c0804bdd0103ac803c0800e1d1c1cfc80360802afb001738805208003df00623480c808004d5008fd4817203084000ae080acf90002dc801a0800a9f0061d0800a080132d0f864c806e08018d9001f40803636a4a4002808008830345b48092081f2790000a080221a76e4008002c4dc01f61852500356080013904f8d480ba081489f0002508046080468d0326ac804208002a50133808012099ec6100000c802a3370980012285aa4003c08298c00180800c0b001c2c80080817e7f000dac80302d3394000a38d79800c80493e8002a0801ec1008854800a92a5400002063a3400520810a7500010880240800161bff8b0802c,
  0x146730000680b3bc0086051cf800360801fa50090ac82ca437c78020408002cfd0397080060800fa30b164c801c41ae3400248363c4003c10329c000e14b3d0001007665000c008007513af4d0804a0801bd900286c808802592c004808000ef01314c83c208001b709fc8880d2088e76300001c8028080158330ed6c802408001d313a04c80080906c8100001c804608013df06ee80811008882dd0000a080a80aa95001300800b9928ab508224055168005a08027170e13d4806c080015123239c800a0800257a6d1d8801e3ec21400060835f5d000480800e3a2b0c00dc02dfe4001808002c5144e94803c44b83c00440800bc367f084800a08000c5080051101a749007a0aa68c002a1558a00082d49e5c0072080356f0058f8816808cba970000188138080013708004b100e539000808254c9000ae880ba08006a10a86ac801208003fdcfdb70807e0801d9905645c80f42ef9a401b8,
  0x2395bc007e0807705000348801808004c7004d88804a0800337088fc4800637a248003c0801393001f7080400a27500014030e3800220810c5b001bb48050080040f01297c804e04724801b60f3f4c018a5db9b80020066068000a0800737058b6c80548169fc00020802ddf036e48804601f11c0014080092b7fa9a48004022c8c000e0802fb300347080c008007cd00dbb0800426f44800181125480122c9f904007008000e90f4e0c80d405cccc006006497c011403341c026a0800283080033b00b831004c09cea01000018800e0a7384004c0ac95c300000c82ac3a6a640066080003b0c144080180800a13116f10807210506c000c82c854004e080009d3e8f388006080096b04602c800227ef98007802799801d80803d1f00292881161bfecc0054080082943d524800a0800239080028d02baa10038080c07d000190802a080010703e2b48016,
  0x800bc3001de0803a0800c3100b4248048080052f003f6c801e22a52000380802a2f003610800a05f424000c08180d7000fe4801e080032900ece880260800d0162cc4481486f726c00420801c7300235880c806c8f8001e0803d9100cb4482f2080dcdf00019880e0d5f748002e083fe090001748018080c2530009cc80660800cbb059b208036096a0d700000c805010f2940118051d8c017c170c54015a08966a7000018805685d0cc0066251500003a0800f1720f9f4803e1a8c700028063fc0003c0800071259698806e08000c1161aa4802408028ed00259c801608001070ab3d8809e0800f5b00423481fe0800ce313bbc080f402b758000c0806e77000fc0801a081400b0010cc8046080003d14a00081160b698c00340345e4002003b00c001e0202300064080032b0800347014a190084080040f0272a08414080189d041568805608038210057a4804609084000560800e6b098c748130,
  0x8007c901af8c8070080157d05243480b4245a3c002c04653405520800f4d397b28803008004fd004f488024098720001207502c00104b0444004a20153800128b0d4400340800de5200f7c80440802d4d01f96480dc7480ec000208002a500f838801e080594d000584804608003736c117080c65be474004e080026b080036d020c59002053cf78001808dd18001203ac1c01781706340072028c20005a05b704003e082abdb0008f08018105f8000ca0800b8901c1c4800201d668002808001b100a128804e3dfaf4003c0807f3100a35c807208018e50b41208062046d5400940801733030da4811c789974011470a8b400fc080043f00bec482ec08001e702c0c4800c08015f7065b748038317b5400a20ceba8017408119330001708198080146f03e8a0803415379800e408002593a8090800e2142dc004608108df001a888014,
  0x83068900011480a408169d30026cc80820800059030990800829da60007c0802291011fb880561daed4005a08bc1800a808013d5041918815408016c3006ff080026ce74c0004080fd970002348008038a34000a080017f1e7920800c081b9fb0011288006c1e4a400180921fc00ae0800b03002730817486968801b8080006b022d08802a080521500377c808e028908006e04c49c00ee0fb5500056080161500147484a80807bd3000d5c800e080071300c298800a9c4fa4004406bdf40010080199300096c800c08001990ede7c805c08045e30008e4806c080356f01723c807006650400427f2a50002c0804c9300b308802806ea48003801af080078039e3801180800557006dc880a406151000880800f531b330080068d09fc001a08010af0166c080ee08005a77e510c80c008000b510f2fc80a20800503004da08026080681700e63c802a080006b158180805a,
  0x8142190001c4834208003cb005e4882a0080a0f3001148803a15c474006008005ab00a65c800608000b508001b704ab390018080425b006f48801e01a9040038080dbeb00091c803a07fd58005c0843aa5000070809a08001e7036fb4800c08019cf03159c802a75789000840800b99009be8802c6e173000041e2fb800bc0801ee3183cb080280800335042720800208008f500592c80ba0803437001f78801608000b513941c807a0804ac30008d88070201a080308081480100291881b6080855d0002d481ce99df9002340839cc10003f880184f76d8002808004eb008898800c07ac100018080025f54cc60801e080017504a0dc801a0671b00016080374f00057c801a08001b10087b0803408083ed002aa88066025c4400060803c650006f080860c93a40024527a0400700800a6f010914802a378918018608034c900543c805607ed3000a6080277f01a604812208235c700044081f814e45001ea,
  0x800aab00dbbc80a0080281f001c74802a0803037000ca8804e2117dc001a0802bbd0318c8801cbbe2a000f2405f5c0024080b947000b5480ac03990c001a087ea51000158817208007ed0292bc810a0be7f0003a04307400de0c4d400072cb22b4006e0800ac100b380801008004d5016020807819c0b0001a08c9197000064801e0801079038e0080040800059028068804408013df3347b0806a60a47c002008068b1006f0480c697cbd001545ae95801bc080008b0777f080c008001cf00b0d0800e08003c701c774801002802c0026080809500a5b8813808001f712ff0880100829543000078802604963c002208002770087188032080100f5573d4801e201f08001e0800167038684808a08137c50012988156080030508005d1008ead02580802ecd029bac80a8080078b013f4c800a048cd8000c141840004e18180c003c193a34006281462800160902040080,
  0xd0cdbc005a1b53f8003c18af70008a34219c006c1bcefc0078403e040280038e8c003e08006d916656880b45bff30031e080022326878480160801e3d00be68802a08a7ec004a09706e900002080424061b40060080b4e500017c80160800e35039bd0805008030d70019d0803a9d51d4002a0812ed7001788801e057ccc0120035dcc0002080015d3115a8803a0803f3d00128480c003615c000208a3253000070801e0806157000af480fa08000e508000f150322101be08041bd0012ac850a2000007632bd081020804e790006c4806008085a9013d7480460d3c8000180802b27008730803c2afe88002405ddb0000608003fb96c1d4804402446c002808006a1005f7c80060805aef00c7e0806e0daf44001008017b90141cc8020080089f2d6574800a08018d90cf6f0801a080290304eba4800a0883a530000a8800c08004450044708032459fac045a0802fc30005e8800e,
  0x3bec800f0081a945000108809668610c00240814e0d00012c80200801c1900646c803c3a6774000c0f1e4400060805f35010c4880b87fe91800a4080b7d30076608142081a44f00021c804408001d3022aa4804608000650a91b8800c080050301e870805c3f7358000c0801247003be08006080d0130001cc802a08003b91c1680801006f5a000060591840024101d3c010203ef88001ecb90f400ce02d3d000582cb080010e0801d5d00f6fc856a1f0ad0000230ffd4002807989c00140b32f4002a08003df080087100494100241449f800106c6468002408006650040b080083800002a41524c0885b6770019ea8554400480824c400c8107674003c955664005e01ec600008354830001685fe9c0060461e8c003208000e50131008046082cfc300012c8018191274000e08004e100a3d88006,
  0x8011e70a59248008080e2c9000f34800c0f420400a2297e680024082decb00007080ca082dbd50000b4807a043a18008804186800f608035dd056a6c808c01aa5c016c08002f9033c2481ee7da20000b23b3ea400440806241004cdc81ec0800397026b2482560803631000c90800c08006550065b8800c08bfe0005a06da94005608004a332f600802e2dfdec0050080b91b000724803cc8b28c012c6029740018cb3b240004080b04b000b34806c03f084003c080193100d5fc8080642394004802626400582fa3e4002c03daec007e08014d5003028809a0253ec0006080035500fcd88042080f0bb000d7480e42521ec002a08035b70475f880a84c1958008c02249000c030931003d808020a1074d20804c362e98005a080052708088c802406f57c0048084aff30001148024080332b06d6bc8006080d09f003f1880f0,
  0x9dc8df00000c800608000bf66fc6080180800035080018d07ee71002c0833a57000388802808011ef1f85e88014080c5d7001520800c06baf800220a4acc001e75bbf8005a1f8324004208016f90575d0806eb7c85c010c6864cc014c080035906e974801217efa0000409fc78007825426800320800a931366dc80a8080085f00fcbc80160801ee3000b28808408003010057c080362a012c003802064400c608002e3200e4883d20800779065c5c80160801a87001a58831817e09800380800fe9003688804e1021e40006086e40002e080e125001e3c801e290ec8001e080103919bb1c800e0800fef01ff7080122062c400520801dc500a78880900d22b80006080042709de0c8006080006b30ea3080c6549c24005a0801a7b00a59080de3452c40054396c0c001e2b509000120803c35000f0c803808084250004fc8018080201d061a74805a047d58003a,
  0x2e67c000a749e80006007fd40003808d8a99000050802a04eb840034096c0c000e1534b8003c3f26000024229e2800b40756d0004e08006830064ac831608543830001388174080038f004e608008084b7570001d0808e50e4f4004408093dd000a4c805201a988033204e0a4000a0238b000080a58c0005a08329e3000244806666e3c0001c080052fa924c8813408004490043a0806008014e322b3e0809a08013ff09a134801e08583000780800407023b80800628c614002408000890800191027ead002c080016f0988248072063b9000280828dad00006080fe08009d901906c8060167c2400240c3b1070000048022080083f08fe6880367b7ecc003c0818e59000ad4801a0d04c000240818f490000b88022080b440038559e7401360802b9900dfc88072080341b000f54810a050c20033a0816d8d00012c81160803c5300b0c0824a,
  0x800a3909369c8078177c3c0012095280005c0808a35001ac8805802c32800444248700052213dbc016e080067908d03080ce0802527010ae4801c12de9c00066abab0006e05d4340070327e7c011a080261500954083b4262398007808034570181c8804a7652bc002408519c00960843a51000460813e0ca4fc0070080139318711c811a08057c5000c908074c9f12800100801723002448809c05e830004408009c7005c7880065d8384001208075fb00065881020800755006f7c80160883e6d0000a880e60816f930003bc8028080091d0228b48026390bc0016c08007c304c938820408007d3015ae08062a3f4840028080187f0153e4800233ec08003c609050006c2a846800160800c8300585c80e408004270601d480b63354c8021a1e258c00aa0325300114080033b01f28880882aea18005a080228700e6dc8008,
  0x3cf3f400826c186000080800abd0c58f0803003c6b0004c08051cb0002b880121b0bdc007a0802921008e00801c080033b258fa8801e0800b990017f4805a0807cdb000228801208000fb34c2cc8014080100f056e3c804008016cf001d9480ce0802fcf000cd08396080399b00b264809c080035b023a1c801008003b30140dc81b20804d8d000a18807674e0a4006c101364000c0c62c4000c1a067c00120802947000db0800614cb8c0036837ee8024c08001330ef2e08012a4645400186ce85c009e6185f0005808008e1211e6080980800dd5050c30801205c98c003608000ef1829e0803a080031d05c5448026101ea0000c633c8801ae08d1d0100003c811c080300103824c82ca0810e650010a081c2080164501e50c8064095715300000c805c088019d0000648048080150b0ddbcc80ba0810d93001fe8803408002cf0cd7d080260808509013e1480542d8a1c001608004c700cc30801e,
  0x81448500126c808c080801d001c948144080648d00086c80fc08299c0076ac08d8000c08005d511be3080e627dd8c02460a2f35b00000882bc0800e71009360800608058d500132c802cc9e5c4005a01e818000a08028bb07a934802a0800a8b004c20809c48dc0800181184e8005608006a306fbbc801c086a9f90000fc8002081436f000190802a08022670008e480a6080a5c50028b08144080357d0014e880d4d577c001dadb292c00b4080012502cd2c81b0080980b000334800413530c003608047990107d08014b455480016080ac27007e54800e01cd20005a080637d00209c809a080277f04e3a8802a0c0f6c000c080ef9f00020480140804df9001124801608010e7021c48804208003d706c2dc8026080c7bb0008a8800489b860008a081b27d000c6c803c0bd02401e0080115f002d3c82522f9790009e08020b9035e4c8052a48f5000920801acf006c3482520b5db470000088012,
  0x802209011d4080040beea800720809b630063e4803831cf94008208003fd02a5a081bc08008213084a882a646079402e808006850a41fc80ae0801ec1002010803808005d11d2a80803c080011900cc68801e0806ebf00d8d4804c08005ad0a4b8c807a08136bd0001c080100796e0006002886000260802ce109f2e48030087c0bb0001548036021748001c0802527000e7081e802f6c001020c923950000048010080038b158bbc803608024b5003c30802a1910f400780f67d4005cc5fca400d2dbeff0030008000c7080028303539100de080195b144764800a0800acf07aac0804e2e1a6c0078d2675c0044076b3401aa0807441000928808808000470b29f880020226cc001008044bf000c9c805a01a19000420db0cc00a408153c003408000e301f6bc803c27f81c002a08004438ee150806008001153343b080061daa8c00d2080019982ba80801a34a2240040,
  0x153a30000c09971800060800a491d895480161b546000920805bf100a964802a1e6ce80022080fa13000d4480320801951002f00802401b6e8005819ff3800602ffc5800a440540003f60806779004804822608000d3098b08817a0922d40020080021d0505fc8066080071f00df5880d64596540060085b8e90002ac80a40e42bc0006087238001c08000a7019a108044081fbb30002f8800a0800ae500e4fc8080a25914000c4c840c000405f7b4001a08003a90bc660801205a57400460806e3b004cb0823608021b303feb48196bc8f6803a4442cf00006080145900181480161d5128007a0801faf0faed480c60800049076b38c0700800053080058103eb39005025121800307361f8000a037e24005008015650f3e6c806c080952100ac3c8018082a23f000b84801008008ef0055bc8024080287500129c802408004a90800527008dcd005c67391c002a,
  0x80683b005b80804e7138740078080010f87b2d4858403c74c002e0800265040110800e05f68c000c77fb6c005a0801a690069b8801e0f065c002808005950044dc80080827ebd00029c80c408003d700423c80720800b570b93a080020800515008b0c80120800be9016e08801c08068710021c08008087af9b00007080228e17cc001a080095f4f23c8800c0802b99003b608036095e01700001c803a080187f055740800c0801655009258806808006c5004b6880cc08008ad2c044080d20943ec700001c810c08000c11884cc80c60800f7f07cd288098080325d061dc8801c151f50001a08029110bfe7c802226e8d8008623b5ac0010080011b01a6ac8056080100f03fa408088080359b0013b0812208045af00049c81d408008330586e4825e08a308000408071e1004c8080c01284000066aa4ec4004e0f91c800e608003d702cf9c8208080366b01b24c8086080bb090066b080dc0811bc70000d88024080bdcd000e108020,
  0x8001670123b4802c0b9265100000480100802029026c94805608147410000c88004080e6ad000630803008000f100fcf08002080718700095c8064081112b0001ec8024026a840014082e6910004c48066726e080058080002945ca688050080014b014ac88048080051b02e77880485b0a4805504598e8003c08149050000c0838c0837f5d00005880240800ad90027a0803c0ec498000c0810811000230805e55d7e4003003bbbc006221fd90004691d5d4000e061fe80010080a91b00ab18800e1c5704000a080bc1d0011b880600801d690053e8802c071ea00022bf11a4009015dc44001438432c00120370f00028122be00048087086b000090802a0801eef0365948050080067904e284800408010af118a04802a080032b0800517007f81001808b514d00003080080a5c4000300801bef090ce0808208049d300fdd480080801849000bb48010080205f093b1c8276080d9450023408120,
  0x8021f500a6ec8002395188001e02f12c001203d268002e080264b00351c809c0815aab00197483b6dab108011e0800a97155e8c80fe08000b31f30c0805e90d674001808477e9000114804208004bd00c690800c0a912800320517ac00042f1c0c0038080032b08003d10082dd00164b6750002647368c000c1fa9cc001008053870027e4801a0c1b6800940801a17001fb0800801aa40002a08f36c005a0800a4908ba08801608094e100561c80062f6e8000620814ee50007b48082db892800420301140092080075706b5d0804008009258d9bd0808008000c51b80b081aa34de1c01b0080064726a5fc84f6080010701761080020801051026f9c800c088096f00001c80100e39f4006c0dc344001e77fb200066080374900648c809608016bd093dc8800238351c0052099900001e56409c003c0809df100612c80260b3e000052,
  0x463dc002408ccf2f00001c8004082570f0001d4801e110a60075801c5d00048091f1050000208010027600002a02451c0020080385700205c8010080102107dfdc805c080051500476c800a0801f1b1138808002080a9df00726480640801855006c9c8012069990002608002d7115184801c052fec002c0803b1b0024d4801039921c001e021a0800380800fa1014d888082100002f1005b4804e2b7868004808029e30006a88024080293f000690800c08016690687d8801e029e5c004409948550000148046d4d9d8002c64e5900030094c900046080963d0004d48030162a74005a0800fef0f11d0808a086fbbd00002480600ade2c005a08265f90010388038080050b005a28801810cc5800280804aef007428801a0197e40004080201d034ca48036080362300abf0800e08003b30681ac800a0edde000a8083ff590000f0802a080026b05513480d2027d68001e,
  0x8002cf2a42e4824808194890000bc82c408003378dc28c80340a389c0066082439d000d68801201b78c00240804297012f24803e080035f010720809408016090011888050125008003408072f5000a50801217fae4006020cf1c003009bfc4004e080011527de90806e08307450004c4803c0386e4002208a65bf000018803c6fd14000122000007663c3cc0aac50fd80024024a000018080d2f10001108006085588f0002cc82340800b1b00a0cc80582d2db400660802e3904a8e0807e0800fad009e6480140800de5001a9c80100801f0f003dd4815e583b2003fc08002f53970e880105f0b68002608020ef12bb548070080039700d3a4802008bb2c028c031044001228b060000803a250000a08001a5080028d03b8bd0018083e36b00048c801808065e3013a34801a218a88000608007510fd78c800a080fc7300016880140800067034b20807c080263f101ec88042080004f080009519a85d005c,
  0x120c60003808006832590d0804c08000b308001250598c900c60804a89018264800c01c46402100800dd300170481e60800335316cc881260abfb400240800a750024e4800e08000b5033d28802a08046df00852480120276e0002a0800fb30025f480d23787e8000a0a94c400260599f80024080018511c440800c036ad8001260b14c00e2080496d033fc080420a772401f805ae94001e0830e9500009080261d485c002a080307d0013f080600808d3700163080400800eb90194d08014088551300009880061ba06c003608018ad0011f0801e081165f000944815a0800125080021d06afe101700811a230022408078037a90016207c10c0012080028100cd2881b00e9fd8007e032074001620000056fe8e0c0120802615009dd4803e01f54000d20879fc100017c80160800035080004705f3d1000c0805761004d28803008007f700370880a827bd4800180802e6f001998803c1486800036,
  0x9276a3000024800808000b30687d480f04ce8ec001c0800a1f001f2c8072094bc0004e08007b50df5b480a2091560003008019fd008a00803c01de68002a08009050b10b48012087f07500003080260d1254009a5bd6d000bc08087cb00311880e80800463160728809222219400fc080364f001424800a08005d50288d8801208286c10000b480140d307c011a08000610efc38804c0800337015600803603228c00a8091a6401080801c3300a8e480e40803ae10010448044a96834001e2f86b80036c5cf3c01bc0432d4007005849400960835d7f000078813844cbc8017c08020e70b8630805218e52c006c08004a9005544811408420f7000234806e35071000600810cff0020908064080cfb3001a5880260806929011854802a23607800283b0928004408147c7000c1080581739a0041ca6cd98001208c6a4004e08000a35cd6888004,
  0x797ec0004080016fd48d048006081429f000270802a05cf9400680810349000bbc810c08002dd01d64c80320c60100010080009d544d708060c8a4500060080017b00fc30804e085016500006c81a4260454005a03a0c800c80824019000ab880a008102fd000468823a08041e7015aec8060080010d02c70c819a0255e0004ecab63400a612e11800024cd5c400480c0704001e080033b3d9d08801e08082b1000314802408077b30043f4800401c2cc002008021f1000e6c804e0a934000b2080098f00bf7c812c0800e8f007f448356080064700347880a80800fb5001e58800a4f9bb400780835a730003cc800808003df9f44448012519c50002808000e30f90008048080004708e710801808000290cbc40805a02e58401580663ec00d898bdfc002808066610012548060044e44006e554740009608012c100251c811a083c8bd0001a0808219e69c0048,
  0x801639000b5c812c081708d0001c4807608030c7004fe0801e289d7c001a0800e6b0033b080c00800233011170801c08003fd04bd68812c6466e0037208003011c81bc83cc036c8400b40801777002154801e4ea8000020053140009c04dd28005a08002cf25d0b480400fd8fc0032b65870002e08007bb683ae4800e08043250004a8801e08047dd0011cc8018037874005408000e30196fc801e080016f06a958803c080652f00d2d0808404fa6801020796f40028057e3400209a123c0022078330002a0804bbb00369c800c09411c009c0809c4d000504813813d97c002a01acb800aa080894501225480480800293009bcc863c08251a100026c80220802bfd005bc8801a08035bf001b44809a0801bc50008a0800e080090707351c8018089b3c00520811ce90001b0801a020c24008e1b3ae0001458d0080046187b9c00502bb2d40024,
  0x4504840016a359900038056e6000100800f0b3ecf4080120ff69c004e080001308001a563ab01008c08032b30005788004081e50b0001208356165d8400c008003591fab6c820808002834770fc802a81ccf000320c785c023808006df00f21c809608000f1acf530802c081f5850001488004932eb0003808025d9000680801808019ab00191080240a1558005e080410900bfc480540811953000d1480660800a490028f880323293cc0018021844004c0805eaf01ddb48038080015b010b1c804608018550b5ef08044c8c2e8000c01d0b0003a0800f0d00b6348036080d43b00363083c6ab746402043052a400141a0b3c004203ddb000a80800b998bfc608018081a8f70010d0808a08f3f35000014803c0802c87027d1c80121792c000240804e790004e880464ed0ec001a0801a050131788004082b1770003f0803c049938006e08ab1a500007c8004085667d00009c8038,
  0x399a7400060863857000030808c22d3d8024a04605c003c12f4a4045e080089b0437308058022380000c3f44e8001e0aa687500000c8024080c99d0006fc807a0803dab001630806c042b9800820801de1011c04805c089a44003c08001a5009efc807609d5180104073270000ac9e3f4003e080074b047ae080280800d556897f08014082f5e1000938806c0801139001750802e08133bb000774800621a188003225d53c0226080655f002aa8802608009fd063bbc8006048aa000244e9c380022080303b000da480c608005cf0669a8801e0805dd701c314803801e52c0016ba0810004a080cd1f008e64807e99c32000a2080a93900131c85a008085d3000d2480460801a35005610801e0802987001c2c803c2a6984001a0896a8000a737a9c0024080001f09e484804e0874131000030806208005f301462c800c07dbac006401d5440008,
  0x79b810005069fcb000241000e800280cf8e8009614595c00140804d6b000a84809408005950089f480de0816d53001740800ec1649c010004782c00ba352050002609569eb00001c8208281094021c2b93bc0014081ed3100014c801e0af64d30000088048080c383004df880360803173000f5c801c0803d6f03fdec803e39ae28003a083390d00011480d8190eb40380077654003a036ed0001408036af04ef2880280800a850f1818805c08076b7000d408006d33484005808036e900f3cc8014078764000c150c3400160800139a647d880320cd40c000a080015d10db20808a09773400200817627000854813e10847003a6023c6400d2d7f8e000122df39c001e02208000ba080042d03d0bc800e49dcf000240a88f800de08021af003cdc801e0c6610001808010c900c880801e028cac0094,
  0x80f257000120803c08003df05509880560b1acc003608004250c90b08048b60f0000100800ae50097e0803208272390006048004080166d00d6bc8026026d08004608000c1ad9f7c801a4a691800a20353cc00700818053000114807e3a8fd8007401c060009c03d01800a00803cd100499882480800c5b01224880b2084429300014480381b804401ce04922800b208004e117139c800e080b213000688800a0294cc000c100005926ed7c803c028314005009ade9b00001c801e0b0bb93000008808a080fc410001348034c12ad400d20800d8b01dc88802c03cf10005a08004d5108c8c8208086f1c0006080d50b000120810a0ca01c015c0802e33016414823408001c901253c803a0734880018027c78000e081ed8d000094802208012472d3c4880f8058ef8018605529400640808be10001a48054082326900063c808c08197cf00047c802208001910a74608078,
  0x800493003bb08048080102b001e40804602e50c0014077b940042743798007c1bbeb0000608072cb0009cc80240842f0b000174801a0801ad7001bf880581df028003e080121d083c84800c06f9040066080062f489238805e0800581018a5c80060800a21004530809c084223300007882ca084b7f9000204813a0c3b50004209d354004e08002ab02aaf080640801ec103904883fe080619d0018048010081a23d00102c806c08533ad0000fc80ce058648003c081f657000700807217ae84002e080366b049a4080240272b8001408000c7051a908018097c95d00002080240801e8f04adf88004020e50001a1e6f7c008e080269b004980802a6627e400ae01a61000de08000c50131dc80f8080709100086c801889e56401c011f724003c0800a57b8a40c808a080219506d1b881641a7620002207bbf4038020976400d6080ab89008f10803608051f50228fc80d2,
  0x2c358000c08000e908001251efdb1006e055b4c005808003774c1b5c800808016af00bb24802896f774000e7dc668004e0800b1b0020bc801c183f540036080bb4b005d18807a072e4400b8174ce40050080f40d00025c80d20db0a001b0080534500ba4081ba0800de70101ac81821757180268a41b88002c08009e3008960803408003730143e8808c08000df08001cd0ebbe100220807b3b0008c4804208012712ed448806801e3f800060800ffb2ea194808264e2b8000c01dbe000120299dc00260800515080058f008091001e0801933001394803608005cb0091d88012080cd3d001e8c803a080004f080023311511101b20ab434008e08001bb1da03081ca085fc4500007482da08001910a9788800608496eb00009c801e0c5160005c4ebfd8000a21483c00aa080303b02e400800c0259e8001c435f300062253bd4000c0806cc700517c806408000530800061cc171d00e40e53d4007a,
  0xac6740026080023b0d4cd88012119b0c000a080397901cf50801a49e7fc000408036cd05682c800c08001c901f4648048347d3c00080802eb10008d480f06b362c0076080813b000ab08084080042713aad883360831ac500014481d40800bcf8b877480bc54c2740178080038b00672c813e08003373336308002080044f080074b006795004c6ae03c0026952b28000c08000b346f2d0801e0b9924009a0801091017b808008080085f046b708076084fb4300003c800208a31b900008080465ef314003e04b088001c0803481085a4080b602c1c40022082170002002a350001830cda0007c058248002c08006df192ef082dc0801edd07a5b88150d903780112080577701cc5c817c0800e750554d483c4039c54000c4fa6dc000c09d37c500000c804e0800b510243d8803008000fb0ac068802c080033b005750800604d254001e0801d950021b880340802e97053ca0803c,
  0x8017f30017c4802a08030fb011b2080aa08001379c9e24804808005c900358c80121dc6f8007c08042d3014a6084680a66b0003e87cb14006a080003d0d14c0803208024c500062c803014494c00520c316803a409a390001008002c5080550800c080258109ea4880b608686a100005c806c14c9a4000c05c81c003a08009f71c1bc8801808009492681e8800806f1b8004e79697c00a868b1b400040224c4003208008f9043090801e083f4690005a4802e3d40e80002375424004e080295d002f18802a9726740012425bc00036032da40084089013100011c80ae046f30002254b8ec001a2c7c38007c081028f001500810207e144006e0801ba70f69a0845ada4c84022a0800493a0a27880ac08046330003c080900800a7b00fea08042080026900c2c480a41d3f540006559d08002a081343500296c808208137e10014d0801e,
  0x800af125786c80a00804c7f0003fc803008063d90154bc805c08021c104b3d480406b352c00240dbeac000c0930b4000601f440003c08020a1076d8882a86f1a1800d80801115391ee8804e08124bd001f9c8010080179500624c807808289810000cc806608000a3147b70806c080029300d1288032081f7db000124800c0803541000e9c807c08005db0a71e4804208227b9000780804808002f506a53080020cc4e4000a47578800080806871002318801c08012732c5470806c1cad7800cea21874000a9d0f3800545160600212088eec063a030a0800380800b23006ef8807e2b72dc001c080a2950001bc800c2ae6ac00361ac6a000f203fe44001e14578000280a4d30000c08005ab0035288014080023300c3d0804cd1ed28004806fc48000e16eafc0006d292e000127b50b400060800a1f003df080100802e9d000c30804e,
  0x100017f029280805648faac009a080432500e46080140800647009f28801808004e137ffe880241a890000460801ce10570cc80ba58ad000012080032b00b99480321be5a8001608004690034ec80140800257072914818a5f1c3001fe1d144401560800a1f002e68803e033fc4001e08000ef08007c300ef31003c10f4180084035db000460365ac003c8f71d40014081b67900179c8046099948009e01c14401e634925000ca08006170b1d8c800c080521b000cb480124a68200032081fd99000604810606f8d0010a0800af3010f0c81d208023290108788006063ccc004a080285d008798801ecf1c0c0064224c4c00560811cbd0003e8803608037a900d48481fe03fec000600801529215200803632ef64002837191c000608001390235c88036aaec14000623dfc0004a091526100001c814808771d100006c8092068f0802fa,
  0x348040007c0800185022f9881a42f8b00012001af400008080dd9b0006b0858c042d98002c0d0cc0002e080143b120dec800e080062f2b4518800c0236b0007c080048100910880f00897f0f000108801e08407c500015c80240807eb90008c4800869dc3400341011cc002c3598cc00360821713000518802a080f3410029bc80180800469006ddc802408508a30000ec80423eae1800401255c80056247214001c0800137080024b0172ed00a2080019901e1e080500805c05005c80802a099c4400240800a1f01b86c808e6e5fc800c208ad9dd0000a480c40c3d5c02840803a2b001204806c14eb4404cc080d8230008ac80483c72540006080036d006b28800ea83fd400162a49e0005608007730080d480a248a070005a383c74000a08066970006d88008840aa8001802f4f8004248bdf400040809133002dfc805008002e702bd9c805e,
  0x152ab4005a14ab70000801ba40001c0800d4f0071e8800c0807163007950804eb20c14004406f76c02e805d44c021008006d30fb98c80d20800a130c695882820803145044a4c80520801247016a708030080004766cdb080086e2c600048080067f0053308046080038b7fe60c80120800e870014a0802a26c3dc003c080f595000534804e08000ad0800445014b69001808003b90e9dd88092080025100c9a4802808009a908b59c80680811ff9000f5c81000800d8500210c800e081048d000158800408002e32c63a0803608005ad00408c80e608001fd1956f883b2081ae030004bc817c1337cc00ea083f9c70000e8801613d7e4003208006cd006ae8803a08069e3000e1c80b647c96801020b9d10b000004801c080006508000a70e0ed500908cb2cc001426ccfc004008c2a40018b2cb3c002a080092b495f0080180800c730021f0800209037fb000014800c08006410a6bac8010286884001802f1b40092,
  0x802ce90057b880060800241080038f01525d0004205b3c005a057f60009c0d8e28002c082766b0000b0807c020bf80126a60fbc01020800d01221208803238ff54002810000830ea1148036d2424800b408009c70321c083d8117b100138080014b05ad20801803d8f0004a73e1fc00060b59d000580d6e6000020e05640030035c9c000606979000721ba3f4003093d604018008009f5015dfc800a08005930c3798803208009ad04151c8036080275f007678801008297590003a88008a4690800c0d307080012080087121d35480fa6e07c000f2028664001c080264b00080480aa0d9250004608572ef0001bc82600814477000104806608002bd080055d005f99001e080c8930009d4808a0860281000118809008000f1018d18800a080010705ddd480b44497e4001e299850006808062fb001e40803c08000972a5c78804c01a9700096,
  0x80049d00bcd0800c08c7a8003e0800c83040774807603f570001e080004f0f0dd4803008014e7031f44800c49fc8c0018046e540026cf428000c02a1900000a08009fd026d6c803c0801505012ef4806c029de4000c081181b0045e480620818e030001c08088080654d00063080ba080094d372a2c833c06c7a400980804d3300509c83281b0cb4007a0292d001120800dc72f6f94805a0809f8f0001c8803208002a50153648006029758000a0cc5040012167490003c080017b0705d8801e0c474c0002091978004c1759800008080051101267080180800ad900ae40802408007c3002978801608000c503bd6c80c8211a9c00f004561400480807c0700167c80a804978c0180080008b0354ec802e52896000180da2b000ae05c52c014c0805d1300b504811a08045bb0375388150080059926afc880344f95c0000208000ef07bcac802a,
  0x8092c3001b44801e5db330001e0271dc00ac08022030052d4818c080064d026d24800208001eb055d20801c071a1800208e85c800961c5034014a08009f5bf44d88072056e5403ba65b3300034c78648006608685af0000fc8012082502d00016880de08005154dfbbc80563b7b90005a080201d0ca06480d21b72f800400803b3901627880020af9dc004e04673800ac080004908000673a6c81000607065c002cd04f2c004e080316103998080520801393003dbc801801d0f4001810bce400060509d00168080076100a0e080b008000f10cf740819e080e5a500040c80280a265400a2080003b09c9f080448c7488003408002efb78b80803c080993d005e3880a405374001c2095d14014a080015b739c48826a708464002a0800d8b001a80801e1fcb5c001c5f838c00440803d37000dfc802808026150444e480b6309088004c,
  0x7a47780186081b979001334827c3a295c011a086b8bb000140807c0809257000a08800603447c003c0b087400300474840048080018554c144802a65250000380e2df0004c0801b31095ce88008080062bb0e178803a0800d210061bc801e081d15b00061880260822fe10012448004083704900006c80420814c6f0002a080601ff1a00024048af800c0b9362800a2080031d026eec803c1bd9d4001a083be450000c880040800f2924906080c20804aed003f8c803450dad4004a0b6d2000061255fc005404a3740004080033502223c802a08001510da7f0826a04fdac00560800d3d4b5d5081f808121a5000620818008001610a59e0825033624000383e71f00022093153300000c800e0800175186070800408002ab562068807808003b931c3c8810a04bbfc00520800047070bc0801201e18c0002080074f0041c88016677fac0098080fc9b0033dc80d8,
  0x32b6b0004a0a415c003c1126cc02b837e0a400ba025120006609506f100001c8028039054009c080289700f1d4804a080b105000148801c0801ce101950080080800065108bb0806008018e5000ef0804008001b1080042d01599103a8081b40700192080f67f29fc000802177c0028d97f9400020801c45006e5080340800581008e68809e0804c0d0197bc802a91edd8002402c030006609112c0016119778011a07d034018c02789402ca08009ad001758800e073c9c001681d35000080800097080013d035ea10024545098001c0800335630a20800203155c00d202e948007607fb5400620cdc5800540eaee0008ac6e07401fe09d3e3700001080f601c8ec008808268c001e08000ef24139880120803bf50011f480600800fd300360c802a083a4590005a0804e1a2ac400380808ab5004bac802e0802b690120488020,
  0x13cf70001e08016db01ca2c80420832567000170808808003fb0316e080780800f59016b90807267524c002a0801faf009fd880e0355588038202e2e403da080033703f7408048020350008208001d3011904802c5a467c000a080eb3f000540801a591dac0036080052752f8208054080037701d2a8803c6f190000040a54f8000c08004430068a080260801723083d1c8070209424003608031c3061f9880aa0802f7d000ca4807eb20c5800300d859800780432f8001c0802c8701bb70800208009ef0179748046080137b0031e080660800e5734311c813408011ef0a9cdc82b00850abb00003c807a08053ff00032880160800175080023308dec5009e0801af30c5b9080c01ddd9000880803ff100366084a008a035d0000e08028b9b470001a08003b304298c808e0800115018780800602204400020801169046910800a0801b4f05b464804e0237c00024ba2178002c0815aed0024208088,
  0x80b08d0006188032080856f00139c80940821dbb00050481f8083350b00009c807423ed5c005e087c18012213048c02b8080035f0b915c800c08001af009ed4805461a02400420804ccd002e408004104e08002c01b32000640baa980050083cda90000688010080042708005570038e9007205d0b4002a080374f002760801408046cf004448801608630d7000054807e0800a3922eb70801e6c918c007e080109d003ac88012080013301e1ec800808030a30083cc80b4080051b030d048288c0ccc4008219ae68028e08033a10005c481040227b400ee146388001e0801ba7012a5c80202cad640078080538f01f27480240800fe903dccc80a2c935b0001e08006fd0a067c801c080092336b0c4809c0ef76c00120803413000660800c068f28001e0837f3300006c8006081b0dd0003c0805a40bdd4002c35d1fc008808076c300030c8066090708000808000d30800137055a79000c,
  0x50a264001a0804067011b3080300568700046080045502bf748030080009706de848044152dd402520661b801740800653008ab0805408027a7048808801012b3b8004e021f5400b6aa6d2000d8080006706f1308028080017b080035500df21000e0803e8700406c800a0800e7d152cd080420805683000474804e0800419013ef0800c0800047b2270880847aceb00014081500d00051880122d3f5c0076081e637000588809001b97800ba17076c000e08001f71a7ad8802e04a724012c088895b00002484285d544c009c080bd17001b64805408005ab016c0c801c08001851fa1e480d40807859001394809697e12800ee0827cf700030c803001c4ac00722aaab800301e241800500831d8d0000c8801c0800e5d0028808014080065b010ef88004d9005000021de81c0006084fbb500014080541a2b5800240fc1700028563100000c0eeab80288,
  0x81bd7b0005ec807008005a70336fc804e080035900fdf88080080037708003df0185d900783a2de80082c464f40116080477d035cd88180a27f4802be31817c002208369df0002e88036a3d18400300e3904001e08006fb08cfa0800e0325ac00360800737002bb8802a080ea5f001504802a084364f0000d080520877d7d0000fc804204f4e8005a02c1b40012093810001801cf8000240801633001368803813c50800be080431f004464801e03855000080803ae1000e00803430a39800620861bcb000044830c0800fa1005e3c80a6083dc79000450800c2d19c8004e0806a7b000a74803e0813bb3000140801608063c1001794805c2b9d0c02680976bc000c56166c000c0800c070047dc805608000591d47f0821c04f678013e058cc401e4315f0c005a33d08000083aa4d0000460fc7800320843d8900014c80240802d71011d8c801c,
  0x1df2dc020a080c45500947082ee082142d0001f4812c08012b9004dbc82d008001eb05e31c80160800f53080af08002132ddc001830c4f400160c021000300dfad0000c0d64e80048080149f00d9c88002020b3c001e6fcaa80040081a11f000b2880187c342800020808ce9000fc4801c080682d0017dc801201e3480012080160902d5ac801809500400620806c55009a608052023de402dc0801517017064805608084cd00f398804e139e2c003c08004c700fed480520804813000960802a081c091000414803c0556d401d408001070800295014605034a083463d000818803c0803445006760815a0800167010434800608000c50a03e0806c080065b0034988020ac80680006081fc4900053c80360a3620f0000108022086880f0000248086025400002e5bf94400362238a8008003d748023a08003d10dcbf48018150d8400961170f800100800b290021488002,
  0x270750002012c73001923bccb40012080f58300075883ea080011508003350130dd026a09010000123a3544007c0b9694000c0818613002874800608001f302a6c08018d7cf100006080009508000c5088285003608003fd003e8880385faa780052032bd4002408000ef0205ec8024080083f00330c80c63286f8002a0d4cdc000618f3a8003620c25c0038080263500c634800408000b3018cb4801208010794b768080240874533000048800e033014002851cb7c003c3251dc0020080958f0002248010081c91f0000b4805a08024c5000b408012081437b000894801e0894909000060800c080007f026fe8803c1800005a6b2d08026082c09300059c807230e7e0009c04560800881b2868004208001e704644c800c08009550027e480e408001390973ec80122cc67000020800d8504c9dc8036080065b003d60801012e940001808030fd006d50807208007571512cc81f4,
  0x2ba5c00220805f630013c8803cdc077000140800f07012b68801808029870009c88046267d74007e021a5000440c516800060803d210009a4800c080056505aadc85680800cf1003294820c081657900096481a426abcc000a080263b0031e08018080448f0014d080a208002872cbf74800603282000142b2898000a080008b0219e4802c8425cc00306716bc003c0800b111dda7c801244b5b0000a08000b30c0c9c804e0801aff005ee08014080018d08001cd018299002284f2ac011a0c504001d008e1eef00002080f41b2f28028808004bd07dd4881da08008cb0d8f3c8030cbac6c002645c068004e097864002a0806c9b00516880300801073148f28802442dc70013017f8b00036080116f14e08c807a0256100096c547b4002201ec0000420834d8300015c804415a55c007008052b10015248026081e0cb0000b8802497ef800028,
  0x14475c001808007c300a50c801ebdf720004e2de6dc000e080026b0800301011589004082a958017408314b7000780808c08002230c21c8814e080486d000b648134080016f080059500e4dd01560802d49000e9880040800c1105dff08018081fe1300108080320212e4004c5baab400363f8a7801be08002772fe60c8208083222d000444811a08062d700f07880081114e8004c094c0b1000030803c0911dc9000048801a09e75f5000014803a0284d000380304600024345e1800640800c4100861081040801eef01880880c608038d5002f1480163fdd10005c0800859050288815a0adea4002c2730f400820804f63013e1880120800a9900254480c2080436901e620806402cdd806de0800239006f3c8006150510001408008bd031c88800604f99c00408cf96400fe080dc93001b20801c2991180014080280d00884080120800281010e1c80dc20649c00360c53b80026,
  0xc3658004c34f800000c42c8e8000207699c00e2263220003cbfb1e800ae08019c700422480300804603001b9c80782197a4006607d6d00302578f6c00e403640400061408b80018080b111000518801c08005fb07887080188199c0001a0801807007d3c8034080017b4f88f4805a467370007ad5fd1c00f4080046303507c801e0800dbd299aa8801408010af4e9a108004ac34b800a82dd098002a0809af30001d4806c0864a1d0000b480c80c35b4005eb437e0004a0725440010192e3400380800f43145fb482460e4d10022e0804d8300d9e4801e0672c800040d4c70004208f47e700003c808c1ab97c01f612ee3801220801b3700c7e481c8a362dc00060bc2e8000a08033ad001efc807e45d3c8002a08017ff002f048024080085908fcf4804a19e7d8001e2139a40010,
  0xa5c52001c204e74c005a3b34080028040638001a89276c00280806bbd0027b4801e88b858003258571c001c2a9bf40120083431f00029480320823b490004d880de736f24002e08102230024c0803c5e2e8800180800653013908806c08005c933cfc0822a089e0bf00005c80b82b5f9c005a0807e2b012ca88002084db40022080006b03be8080b0140320023a0814d7100010481d808004c11b4efc80084392340064081518d001dc4804e0800053346a28804a48f3040028080972b00cf8480668a7bd80024080001d09489080260812337000484805408049b502822c8058080080f009eac813808005d100c7d4806e0802665003920812c0804903015848801601e984003211d9f8001c6f67800084784488008602572c0066033c2000221f5ad40018575e44003e08018eb003bb0817a080003d82488482fe080002b0ef3408014,
  0x8122350026fc8220080b31100071480081450c400a8080f06b0003ac80540b82823000004804237f9d8002a0800115029e9c800a08018130099308042079ca4000e0823a1d0002f0803a0800aed00189c800c080b9a700195c80a81137e4000280f630003408005a700823880ae0f705c001808260f50002ac801e080016f276540800618f2c4003808003370343cc8040080051716b36c804a080922f009670806405fe08003008004c10055c8800c089f10001208028c101a8ec803c080089f5f9f4c8078080010f08002bd061e55003e433c28005a01a1140102132b3003d808001b708006cd010a8100a008005b3013d40815e0801931014df483c60800cfb1658c8800c080cac3000fe0801004f5c0000208002f900698c8004441f0c0036089021b0000d8803c746730003c0bb21800181ae308002a097ded100000c8012080fff10002708012331bfc00120804d9b037f98801a0800137028f0480ea,
  0x70004013805058401da0800397068120801008af79b0000c08042bb191c001eccdf800012029124003608001cd163ad0802a08a16ef00009c804e08000bf08001fd0ad10100320f1f4c004e08001af08005ab015401003a8d9f840036080c037000360801e950cac003e06e008001c08a5d0062c08415c70003c880100834357000408808c0805eb70099a0803408000ef015018801208001190800251059e75000e0802203003748800a081f58f000114806c03dcd40044021464000a5be030003e08915c008e0808b21000dc8818c534fc0013208036e9002cdc8042080534b000528801e080af330001a4800e1c1f8000101da420002c0827bbd000278801808005b300662880060c4e19f00000480222a9228000c07e810007a080ca8d007174800c084d23f00005c80b233ed00002a01e5f4001408003a9104dc482c2b62b00006e08025cf0d73d48054082b07300019c836c,
  0x16dfb400c00801ea100bbb4803a0801537101a30801e0e7edc0008829c0c007007f0bc0002b0f960001008000f108ce80801808004bd123750804208020c3001104803216b03800407cfed801b6140ba4006608002d7050c7080140a386e1000008800608003fb009cac81c20a4ea8022808007d307cdf8811a082248100091480422a18500064023808001e080017f12119480182c5224006c080c95f0006cc81e80d1fd40126c1ee08001640000038105ac804408003b30207d480160800565004f98808a6be77c00b6080042d00d528811408045f70080c08004080012508003b904d179002408012b9029c708066080bed90012b480121e690000c2091f9b900002c822204fc1802ac080384700196080060800f25013d44804008379c00500c8b6c00581f03a400660800e3569ce58804208006fb014d0c8012157b3000060800c315c8c14803c03a9740044,
  0xb7032d000008810608004c100aa9480564ef9800070080017b009a20807808008150068d0800c08bbb5500001880180801a890068b880500818c890001e88070080002f0800611088f690002c268f40006080c49100509880ac0e8f8000ae2ebe34003208002a10108408136080089b017c1c801a1558600756063e44007c0809e8700e6ac800c0804d27001254805a050f10000808005f34b6e208006080e4d300022c80180802a4f00fddc8010080150b00af448020023fb4005a080022d2665108030027ef00034080047f00868880180818c230000d88038084cf850000c880a208137f5000b74803a054c9000500815dbd0007d0801c703ff8008601deb4001003acd4002a080006d0cc2b880080233080028137628000c081de9f0001e0810409606bd0000288004d131f0001208002ef415cd4807e21b9d000427889dc02cc3b7d2400de186dd800de080021d0d39e4836c,
  0x86110006c0900921000028805a9884740028081012d00120c8030082154b0003b4807a080102506d42080640801e8907087881ca081e08900052480886afddc019820235c02ea0800ac11740b0842408c2c800060802e9301995c80260804135000a1080060805aef0007cc804c59cd0c00aa0f4468001c134ee0003e081a27300025c8022080008b08000fb01986100360657cc00ba79fb0000200846147000140800a1b72cc00181255ec001402db6c0018083cb830001fc804c0800713060864801e08008f50019b080261a612c0028080031300d2548042a43cd000189cfc00011608003a11456f4818a08000df019bc08272080250703979c802857e1e4000e081ffff000070803004ab900016080002907c4c480120789c000980dc6d0007808183b90003a08294081873700009880284240f8004a48b5c4002a019b400046083fed70004ec803e,
  0x80f137000204804208003d700da88800608000e30a0d64801209ee19d000018805c07cc60013602ed3401048cc614036608007ed0021a081a208005f306ac8c8062080156717dec880345d2bb00020080008323563080040813c5d0010088002080017501192c805a08026dd001130801c08001a508003c700ab790066080187f07407c803208001af060ce880405758f80024132540000cd530a800aa080062f0a9804800602d2c8024402f340002cb6e048009c0742f000460809bb10017f48048080033da8da7c81740803f67045c2483b402e284019208c6a0001a0800c5f00277c80280647ac004a214a180100080141b001488800c3725d000020a7ad40016080052f05f7c0801408b92070000588078080474b00b168800a08004071456bc80120886b0002012c4900018635e00002a0800f4d0b74e48054417ff400300859447000034807808023d50273ec80d2,
  0x8028030083ac803809a85c000422dbec000e01d90800600801e4f03c4e8802a0802d1d058c3c80180800f47002a74804636f378002cb4826000240800c3100303880b4081e67f0000b080420800dd300422c801e058250001608010a3006fb480024800002c5e100c0240802975000b188004080089f006b708096084a2210001bc807408bd05f00001480345209bc00200802351003ecc801804aeb4000a0d0a1000740821329000aa88046082431300015c82ae0802a5f0204e083fc080181d0061a8806408003970bf9a08014080629b00575880ee12ed54001e227be0000c080004f08000710f5f29003e3b14f4000650d040004008161a5000240800208015c5130bec8012080099bba5fd88070ad80c8012008005d12556a8816a0808077000254803a071e500002082452f000d7c8004087ae3f00006c8002080602f000aa0802808021f1000c308012080467f006c9c801e080071300c690801e559fd40054,
  0x8019cf029a4880780800b8904342880d808006c5009c7880a40801349025a90803c19559800340801f910cfab080182a2ac0000c080a85f0009d8800c08029f300255080121991dc00780800abd00c1d4802a08006836c85c8821c35aff001d402497800260800aed23f2848108caa7640016080187100504081c8032cd000a805fca00024259bd800260800be901689481140cc713b00000480280325ec00ce0adcf8002217bd7c00b008ec5df00001c807e3ac6b8000a08008db00c3b48066083d8ef0000a8801439ce30003c0825aa7000088804208039fb02283480220811ddd000270806e2f160400068f8b68000c73b9500036019e2c003c02ff2c00180809e6f002914800609b2bdf0000108046022b6c004233d560005008133c700398080ac08565d30001f88456037a1c03c60b8590001802124000de90921c0054,
  0x8002ab08003fb007bcd0266088abad00002080120802b1305f88480d0080039708003e5014e8d0060b1351c00781422e4000eb19470007c8dd188007ad2a01c007697717800988f427800540884fbb00002080f0080005908002f5032e01043803d490000608017630a7944802e150108004e08009590488ac802a133b48001e0800029080006106cd2d00a822d91c00020800035080010f0a62e90046080038f547fa4812c077e5c000e0e4f880012081172f001ab4801e0806bbd00041880460811ec00480800a67004dc480120bb8a8002a109fd4011410944c024c08088d3001b3c801a0801b9d01bdc0802808000e90234308006368634000808008832594d4804c31eb9400780800779061f5c82c00719b4032a3af6e800cc0d0ba00084052268002e080078d61fbfc802c08022db000e3c80181248ec002a0800aa9001ea0802808006ad005910800208002bd1c1ef4800a,
  0x806f11000e30801220e814003c08012bf0177d4804e0819871000c08810808000d3080033d02714900360fafcc00ac080005919a0dc80bc01ab8400a0545904002408004a9033b7c8074080083f03bfec8012631ad80130080078d006288803802bc58055e08017770c6e8481503778ac004071bd34000608271f30000c080021763bc003008874bb0000d480168df09000c0326b50006698f76c005008009eb0ea634803c15cb8c0088080b2c3000e4c802c0801d3f000e14809c0801f1b0183bc801c0631d400180a0dc4002408053fb0002c4802a3eb8180084080070900fae0801408002f901a378801c0800f530030c08098080013d4435f081ea08de181000054801ea58400002645284c001c09c024000608002e300ea90801e08097390003b4803c0803a4b00f7ec8062080ded1002ee8801e4f0ec400700816c6700095480e4080006d200a3c800808006a3099584810c,
  0x8027b307a2608018082b963000070807e6f7f0c000c7ae5ac00780bcfbc001c08003fb0038f4800e080024b03d9888004080013706c2d0803c08007c30ab7c8801808058f10017b8805c08001cd0099d0804c081006f000438822806d27803bc08124130001308124080b2ff00124881269c656400240800f430c4af4800e0aa374b000008800407ed50000e089ad8700004480a60888a8000e08017f507517c807e0a4170000c022c1800940802345058a1080180800083080015b02d8a10074055ec80088089e38001a084576f0003d4800c06887c001208036f700d408809061a6a8005e080061f003a44801e2ddc20000296f794006c02e64c00900cbce23000004804c0802d610155c482dc08001b1080025100e93504f80800e3b054b7c800612f67800200801f0f027e98804e8e24b4001012882c002406f75c002a08004c7019440803c08329890000d880502a9728000c,
  0x7c2a000f4080b9a1000e2880e00800ad900ac48801c12d2c001b80802333011f3081c0095a3000fc0801c450361c8815608053ef012aa480b4103c5c008c05b24c00f0080065b00370c803a08000290bac4880480800265078e28805008001cd020c68801c0c34b000260c51d99000004800c0c277c004e080dca90037308046574bb400a408021b309fa04810020bc2c000c08032a700486c80261f9c78002a08070ed001f54802a0800ae70242f080061857640046080259d008e988188080092500953881f8abf93800d00800a210193c8800c386ac000060800cc7002d3c800e081e99b0014188090b99ac802fe06b9dc01b8113fe4011eac2ab0014c091f543000038801c289b00002a0640ec001e05b5f00020b82050003cd44238007208033f1000cc48078029eac012408108eb00030c8096050cd0001208003a900950480b6,
  0x8000d308000fb5fd9f100060800923021ccc80420a9860001a08002dd00579480cc878204003a08001e70466208020022c60000a08be240074081045d0002e4803008016db000acc80420812a4f001580802e08457cf0003fc8050084f9a9000064800c408a04006a2729e8000e1883fc00104ac3dc009c08003a90e6ea4801208001bb01b000800c0c03180086dbfe8c0186080f60b00493080b80801945022aa085a8024590000a080007f2d15cc80180811a3d0016d480e4080808d0002f480620804d9b03ee40800a1e111c00320a7968004009ef713000018803611049c0006080006708002ef0268b1007804ffe0004a13168c000c080010f027bb4805213bd5000022b090c004e080078b073cf0803c08008db015d7880346eaab0000678e0c4000e6eb288003a3df29c00660801e3d1921f88018080032b004788805a7d0364000e0801c8b1653e88084,
  0x36a24001e08001e7052a80805824249000960801efd00870c81642894b4007c0251dc011c049fc4008e08014750018908032081889f000644801c19c4dc000208062210116f0806006b710005808001b10a4b8080600800ad901a64081b61bb6f4001e0803c010008588030080006b201c78803ec0b12c00e408001bb0122b480840806593000b3c81ce01c630010e484abc02940809319003e2480b20801d4116867880308386c8003212cadc007608005ab0822188032080080f011234801e02fa8800160800dab0206ac804808013eb0012cc801e0811bc30002a0801a04884400ac01a34c0002080019905b55080702c49f0000608001cd4384ec8014080089b00521c801e0800d0f00370080a2080392900059c82e627dfb0018caaee4803e60c04d350000048024080023304d444803c1bc79c003008014e30139548088078bc4000e08060bf0039408028,
  0x3a1c2002dc0800b5100359880c00380d8017a0800d8144b13c804608001df033b5880540800bfb903000803c0ec4a800361a10fc001e08001eb14b92080060832fed0000848036ad5428000c0802fed00339080de6d2cb4000c080f9370002c480060539d0001eb1fd8c005a080075512c78080021c04ec0012b678a8003a099dd40018080066576ef24801e080823f00cf1880026d960c00400805083000c24801e08008dd228c7880785cad38000602b3bc003608086b30003f0803e0800e95025f1c819c08290870001748006081352b0003908018294060001a080008308000f102b52d002408000e508000e902c4f5401c08015b51bc08480200dcfcc002e08001bb06f270803686190c003208ab3e9000040807e1a005400040800d0f2ae28c803c0601ec016808005f30034ec847c1d56fc004c082058b00009c8038028f4c00403678b4005608037f300fda88006,
  0x8238c100006c804208021e90099c0801408004a302a148812408002335b947083e41445b801a42834400150080100f029760809c08052130009d8801808000ef080010707fde900380806f83001b08801234fb7c003c3361f4000a08cce8006605f3ac00781b0594003210000533ff188802a081f2dd0000748094120da4000e4ddd600042b95dd4001801cdec006c08026810014cc8096080006b0800871022749009c080004f3668b0801008d541900003080421fbfe400fe080142f00157083605570b000f60800859002014805e0801f9d0406f880e00f4c480030091acc500002880340832c330006608050080033708fa40801218c2fc00040800529cdfecc804e080564b001ae8801a0adf2c003c0804f67000f2c80700801d7100c3b4801e08021a1002fd0804e360a5c00840d44540014080648502362c803a0801c3d029070800c080048b01fd88800e0e92f4019827f4cc02d6,
  0x801d690a8a3080c40d9b48004408002690097c08088081cf0001a0367f4002a0806c7d0048388012081068d00411480dc0800cf70374c4803c142e5400a4080137b008f44812c6102ac001e87de68012603664400be0e2830007e0545dc018008002e7302ed4800c0828c9f00021c801e199ce000027fc5a4006c25db04005e0806f9d001098801e04fb6c0056c94be000b20800a815b491c83ba08040f9001c38826c08056f300557080600801091046fd08036080065509799c8012080247f0006e080480802ce103a9f080580907e000260db05c002a080017b08001df013d81004008000c508002411371010006080031301451480502833f400a208e25000340802c57015d688078035da800b4124d70000e1eb4f400660436e8000a080468b0005648008080119b0011748006147178005803c7c8000c850a1000600d37700036,
  0x2414e8005001a4f8001ebe9184000415753c002a08526000800800bcb82f4208070080176307b3c0801408714d100006882a66550fc023a01a7b8016808005f3014798804c0800305004e90802a080ab890048e4800c0705240002082477b000580804008000593795008002080006b266efc81c008004bd004f2c801408616370000ac80164f3c38000c03c27000300615300008d0f5e0000a01d064008c0800ab5c818e48028145c74001808001cf0179048056083a5af000058807c086a1450001508012080f40d004a4c801e081c4bf0004b082d80801c5506574080d642384c018e023e88003408001b7272d9080840922747000048801413fc600030028b8000fc2492d800c64603e4022c080058100aee481aa0804445002bb08014031a08002e0804dcf001cd4801208004e107fa28802a080006508002d70e8d650014026c8c001c080540d00450c8092,
  0x1e8d803e40d23700004089d627000018801808220670003a88024080002914cf70801208029230248048014081a5af0002cc800a9fd2f0004e080078b01674c802a080fe7b000a8080920800259009644819608005770049b08038080d26100014080ee0a2d2c014c080b213005474814e3185700038080048100fdc080120cc884001608010a30588908020930c50000a067164010e0826677000480803c080747b000fd881b80801ac906bc48807608000354c631480fc0a1423b00000c83020816e170011b080300802c9301b170803c080098532ba18806cc80200003c080006103093880283bf5f8000201b1ac00042045940060080015d03096c803c03195c0032080041bafcfd081ae0804a0300e574804a0555e000b20800239041e2c806602f7f000268247dc002a080254300aa90825e77437c01303bb9bc000e6c53c800040801139309690801e048aa4007e,
  0x98cc8025e0870ac004008069e500ba8480cc08c72400085b0b1c00780803cf10243ec800a0800239010a4080360800d2b0058ec80060800095293e9880180800b030289f88008c9fa58001e6c961c00600829c2d00029c808208001b7015b2880067364ac0036053fd00006027a8c0072080260f002fa0808408000e515817880260800ec3001864800a026538001e09e730d00000c803c0a2fad700000c80540801c4f0781bc808008081c700125c807c79338c006224896006220801a6b1d64b480780801c2b175be4809c19f6d40042082d3910001b080cc083b3e30003788006c9cd5c000e0f49f0001e66ef6c00060800d8b016c58803608699310001ac807e2234c0000a0802f5100096c801a0801b23039878801e73b5a40030038cb4005e0800025080002b12bbe1000c080127d0015d8802c1b5330000c08005ad51b918801608015c102715c80a8129ef400c2,
  0xa72e4006608020c503e12080ea04ef4c02da041f880060039198000208016b50010fc809c08005d502aefc801008002c5009ad480500570a400220807a690002e880f69948fc009c52344c032c0800e2f00334c808806c5dc008c080411500c68c804cb8634400500ca51d1000004805a211f780018080244d02a11880e210000971b672c82580800c0b89082c801a1f2070004e0aa32c000408002653aa3948006080092f005040802ca58858004c050c10001e0823fbf0011f480200800151016fe4800401982400ea9251e800323c54dc000a080005308000c119f2010074080060d117ec880900282e8008e088530f00003c805c08010a5001b7c818ca55d7c03900801ca5008ffc802a0802fa500c2f880580800de502e4288012080b30300015c800201b1c000521212fc00060324300050a4b21000460802807028a348068081de6d00162480f6,
  0x7ce91c00ca080a49b0019b0801a42356c001e095cc0003608726a7000124801e08080f5002f68805208158c30005c48050023b24000414439c0050025eac001e0807589006890805a08006110488ec80dc2fcf94001a0809b2f0026f080600421300040080f93b001bf08044125a3800480800503004598805e08006070035f480368e00500096055d640048054c8400900804be3000f84843e3604c8009010000652b59d8800627aa04001a021a48001808020510231f8804208004c19e9e7c80f06e1b4402500813d8100138c818c4887fc005094d41c0034080184d0abe64800208010930f0bc08028080146f0ca230800c03a5a8007e080089f037a64800808072fd00064c8018080042502c69c804c0e41d400b6080548f032b1880180be868001c08014cb003f30801a080032b006db480720a7ac790000088042d3eecc00a208001910151308012,
  0x80008b04a538803208022e1000d84800c1e6e2c000c396014000406377400380800b5100412480405ab88c003601b72000060cc75c007245b8500092021784004280a0c8009054af48009a01bcfc0002082ce3f0002f080040818775000558800e074b9c002e48fc300018080042551378080246a84c8003884bc48026a0801aad00156482880847e4300015483c4080080fb118b4805a080064d1657f880140491800022080026b2d734480140815767002344802a08014b712f5c0803097f8e000ba03e3e4002244d6d800540800409273000801e0397bc0038bc0a040018b9f044001c080130700111c804e0800737014bb080720b4e340026080028300f6e0803a08024cb06003c80fc080115900ec7c802a0265e0026a084d5b500021c8018080038f08ec8c803c08e284000e08001cd0a81b8834002d8e80302,
  0x1b8240042052fa0000608049d30013c480120800241055250802e08002bd0055448014025edc00720801cc90e80d8808408016930f17c081840801549002718814c0817e39000aa0807008240650000c084340801cf30667e8815617f69c00e408001e708002090819ed002e080c4d3000fd88018080397d0029e8803608005bfaa05d4802ab84718009608001611274ac80140800af1001e34804e0801a2d002c68801c282b700014081805500020880be0ed60c001e08007ed0035708012025adc001a87a1980028080020b079ff880aa08000830800233069d550072a76cb0001608000e315cf0c804a08024cd068230801c0c14b800e60800c6101a2e48048089a9db00003481d40802ab903770c811a086a183000080801c270a68003c081370b0005d0802a0800449029634802408003a9059574805a100004f061080804e080077300fe3485d20803a670064c080f414b998005002b738003a6fbf940072081fcff000ba08024,
  0x557008002868aee800360800e2f004a648060080b3450001a4835408011a1003a74807408006d90049dc845a08005b350e428802610426c000c081d1cb000554800a080520902ddb080600261f000b60521d4005808081bb0008f4801808068ef0097bc8048080e2ab0010bc801e855378004e0805347006b04801208003df5bb558800208001fd080027701c5c5006c54568c003c09f29a10000148048b0f7ec00166ad4a80006035214002c08019a90046348006468a48001c0800017134580801a08011ef00ae7c80180583e4005208001b75d469880300803cf1059418805c087182b0000a0800c082b9c300029880960810e6500030480b4080120d40e9c483820806ebf005af0803c384ac8005c0f838002a6091e61500001482f8080402b057d1480180802bfd04f1c4801208000ef0a3dd08042257f1c009008003f112990c80260800097080038f021701001603a86c0012080000d08000a311c3d100121988ac0014,
  0x780b8000608028310037f4802e080001f08003f52b8181001408084f7008098806408000ef70deb0803c0800469073668800277d0340058119bbc006608003fd03421880066e190c0078080340100231c8042080017b0204d88018047da8008c0805eaf00d0f0805e1b2634000808042610347ec801e05f078000408006556f5940800e318d24002866143400aa0800115043900801608007cd463b2482a80d3e8c00222115c0006208017b911fb04806a080009d08000e515e929002a0803e4101e03c8096080014b16ac8880440ab1a0000612bad4002821ee5c01046a940c046e3630e000a201a11c000a08001990dc758803c080163303813080300df1d000200387700070085a30b000150801a06eeac0022082daf3000288804802bc9800a408013370407c080cc0805a1101d87881060801c8d025344806e08414a9000040802408209290001b880702912280008,
  0x8a138003e080042715ba8c807e1621d0007008006fb03b1f0801202f13c0018080069d9baabc80423a7a48002a0800745006fcc8002080080f048a00801e06fdcc0010080e423000204803e60c958001809ed08000695151400124e7a08000c113c300030080062b15ca30804608003730d57a480f208002390614e080ac0addd801ce080095f5198c481e6080024b01a9a0846a0803a6d002fe4801201ed78002a019bf4001824ea4c006a021390000e080017b0153d4805403a274002808001510305f4800e08e451d000020801c080015d00f34880140801c730049c0803405680800380801efd017258803c2e03f000be08023a700161480cc08005090464348008063e84002a08003710e1c388012080193300904c802a08000ad3fc8008006080015d0bc3ec805e08020c3000798804e0803ae1001f2c803c080f7ff0006cc819e08011390c4218854ed8f55c0132,
  0xc74fc0582080008b08002b305f5010046080307108d7d48026098f6800180800821001b68800c3abf20001008006bb0828c0804e167184001a080166f000d3080780804be3002600801e6e42bc002e0897d80044080082308b360800408008690048188026080cfd100085c80460528000018080157d2f57d0803c09afc8000e08000e30e780c802a06c6880052080e4f5004b24800c0800f7f4370dc80360801b310009c0802c08886b10000b8800c080d99f0067108018373d20000608004eb002d3480b8080017f055e848020080010f0a1374805e08007b5052f98800608021490008ac8086390610000a092ab40008080065300700c806a0800b1500187880b0ae7a9800220800dd50013a480200b85ec00dc08003d1080062b0053350216059a9002c00800959269fb0828666c594004e080152b03fb28801a08007510139f480060cfc08001e08075a10002a480120800bf50337b8819604fbfc002a,
  0x812275000160806a1436640056083570700046081cc0800647013f3882060800071080017f09631d00a00801a9300501c800e08898d50000208136080c2770002dc804208096350005d08024096fdf900001880380806b2d0036888018126dd80024080004708001cf0cda0100b802dcf0003808004433404e0800a1320cc00e00802d4302320c801008008db0d7064800e0800b03142bd0865e12e73c000605f7a80014080198103106080ca080026904d6c48020080397d000b0c8072092d08001e08004c10165a4800c081cc0d000974800a08014a101c200800c032358001e34bedc001e0801dd70965d08006080026b08002ab016fa5000601b6a8001455fbd00064080b1f500a158809099ab78005408008e10073e0809608019b104011c8026038f68000a0800dbd0d1394804a08506290000808090073ee000782eb470000c082e4450001b880300831e0b0002788010080570b000678804421c290028cb87e98001a,
  0x436e2c00880801499001584800292c098000a0c24fc0018238974005649e4180012080295d007234800a09a5300036080016f08001a5111c6d000808e8dc00ae3ad198004c080015d03cf00804e36c78c00a46af1a400d8082609900030480700800a49003b4c80484884fc00a808002810a323c80141000035b7b63c8030080293f010304802401f02400120a0cd800100800ed101426880d808071d1001de880e012f268008808011e7003678835ac990840050080085f86c86c808a08013df164bd0807044a6f000328d2c0c00ba08007eb0262e8826808058a900fa6881b6064d640020440f9c00540a834400160800fa7014988804e08005db0037d4805c0804e17000604801804fe1c00121b1900002eb6ab9400540866bcb0000e4803e080429103cf808010080095f0032a08020c03b200058020c10009e0253e4014a,
  0x801343044dcc804808003d7010f4481040801c3d00091c8060090a0400dc0802f4d03aa64811c2134fc00d80d6cdc046e08227a50009e08042083b099000184801008009071d42c4803c08032cb011e8c80140a780c0004080035b00a854802a0809b4500b7c0805a080298300111c8012080004f032568809c0808411001170803c843c480054089fb5300009080501bc230002e6eb9a4006e08008e926d4a8801c080036d03870080660cc39c00420800239014eb0811a0801df9018d748066104a90007808072fd000fc0802694e14c00060800869007528800c0803f410130108070081242d0001508014081a77100015880a008181f1000d68808c0812fe900095082080800071080018d2d01210168080d6d9000f30800608002c500b55c80c203218000d812dc10000a08739bd00015c80c002709c004a08013191ffa788024100010d2a2560801e0802c35006a54803051cf7c0048d2125c01061f1e98033e,
  0x17ab60005e021bf4004e0802fd1005928802608000b3080010701a145001c9c117c0036081066d002d1880840420f0004e0800e2f1a883c80b60801b31062a688112082239f0001bc804a0814a3500025080a26c3b0c04b0080023913302480ea086d9e10000b880040805eb700bbb0802a08056ff00cbc4801208930cd000048800808139690003e88004080729b00a080804e08001d33777e480060807a0f015678800cd2b7c00126080064902f25c80260800823003f8880462db28c007aa9d858004601f94400320800083028dd8802808031190146888150080066516d20881100803d0d00d67880a808192b30001b880280847b2d000258806e0802d8908193481fe8b795002d0080003d2907708304030ee8001433ef60005a0821f4700041c803a08004e10b92f8809e081746b0000f4804cb85f3c001e080df5b00013880129b0844000854fbb400040313d400180274a400140806c770009448070,
  0x8190d300088c803a0532c80050091a7801f80801f91000f988184343bf0003c080195b0f3d3880c60800191041424803e080ab73000dd0809c1000059048d88805208005810803f480200b35e4007608001b708005f300afc9001429612002506c02400210083537d0001e0800c081d25d000a688020091f8130000388012080259d005efc8034080015d03c1148050080b01b0019fc802e16a940001808005cb007fb0801e2a27e4003608172a9000228805c080009701fe5080221723bc00da0800f5900348880760808f8d0021fc80262da480005e0802c8100363c805608000c708002570b2c5903420800c6d00f36480640800871012aec801209dff8005a087a5c700003c80a829c0640032082335f0007c0810801bd30006c03e0f80046080051709234c803e081b7ed001070833c080b501000208808402cd500138cb91e00028080cee70001508006051aa4000c080049d10effc801e0800eed02a2708008,
  0x80049d186fb4802603a2e801e434d1f0015e666314015a01b660001a080151101384c800401c374000c0801d7506d344802a1c87680030080b54b0001688020080013700e828803008002930bb46881ea08020b900111c802c080980b008684800608001af31934080ea080655300bcb480b20800ae5006dc8809897ccb8000a01b63c007e413c28006c0827ba7000c9080c8080055d00c52080ea085ff7100025480bebfc8b000ce0802e3700085482b6080283d00094881b045e058004408008db68c02080060805a7700065c804008002a5006804801403a8c4005a081a48001008508330000a880420800dcd0044dc8030080010d2e4ff4801a067780005a0568fc00ae0804d410008f080160800551318ce4804408021fb00073c80be9f4a4003502b05200168050050001e0d073c003a61fb6000240800761006ee8806c080f755000c0080140d8578001e,
  0x80cbdd0051a4812008178ed0016cc844408013c30038cc817e0801aff0040c88278080047f0eea68804c0800e1d0011d0803c0805147006c4880120fa404002408062e90002ac8012080222b015fd8800c0802635006cf0801a0a6fcc0004281a24007e4a530800480800e9b009eb88006080008302382c800608001eb00ecd0800e0800c5f00a0248016048af8000808071c9005e5880640800943048bd080244115880026080179f002be48078050824001e08003f50196f080280819a270008a081640a6d07100000880887cc1e80032080fc4f002194802e08014990080e880720d610400900800d550b90c481d00800d21002624807808c907d00007480e80800a490055a48116083a853000178821c0800b1b1f3d0080d09899a0013408017ff016d388006533e7c004c080337904c20c802a08000df1a280080120803bad0227f4802601d870000c0807e5500057880ac038fa0002436ebc8003608005f303f68480e4,
  0x80871f00076c809005b99c00d8b04c1c008e08011f500a9f8802a08000494d07fc809e08006cd0035188030080002f3b2ec8816608014cb06fccc8024a9eef4006e028ee800302b37a8000c08004a32f11a0801008000b508000bf047401003626e98c0012080004f0396f080380804639003500802a0800e0900413c80a00804bd90038f480126f0eb800b6085814b00008c801c080055d7a3d9c801a03a010002e01fbe400080807685000d6c85fe08001a508001e702d9a9000608010b100759c8002080374f004f8880280800d210700f882ee4d9d24006808539d100013c8024129b0c001e2075d800a80800821028798804c080157f1d58908032251894003051fa0c00160812c470004e080600801c550014a080e00807a270015a0802413a3a8000408017f500a2f08018039a20002c08001394974688010aeb1480050061b58002adb13340070080d4ab00033c801a080085f06e3e080a2,
  0x13cd080024701e3000e408011a51022f88036080233300245c8070418dc400080800d790013048012080b6d7000c08800408006f10028e0801a0687f400940800e3b05772c80682bcbc4010635773801024a7354012e080358f006cc8832e061a34007201d388003c0801e4d0008d0807a0800f5b0a1c3c801e08001d360c560809435d6480170bd9188002808000fb097f68801252b2ac000e080074f09fbd881d408009772d92e0801c08001bb89ab58802c0884b410000d08046080061f01041c8024080257301fecc805008006f119f88c806008634c90000c48114062c8c016c08001df1a4e64816417348c005412ec2c00c40d23fc00d208004d559b140801240ec9c0132080689f002718810a054d1c0124080142f1fdea4802427f654002c0800683012e74805a080018d080031d017eb900760805989010914807a083639b000608801ca7bc5002881d81a0003e,
  0x80a0fd0001a08010112a40003c53a52800241fc680001aa8b614005a08004c10385b881f802f06801505ff1b800640804f09026ac080180ec550001808504850000608032080b983004fdc804003a5e4000208002dd0057b880464f7c04006007ecfc007808000ef0123cc80120b941800aa0800a937e09ec80a20800125824600805a0800fa10256ac839008093430051ec80c0031dec0046cbd7e000240800089080009d052c39000e01abdc017801a61c00121d5cc8000e08014710024148046080082946bc0081640800925987d4881e40800067025410814608013ff003b5c80220839ee70000608008bbad50000a086c57100003c803c0802dd300c42c80720c3060003808408b300005080b402d89800400800959094f08822e0800a978352cc801208016eb02b548802603be7c00180804f4900095c8064075534009808fcfc01b4237594013a,
  0x84b7bc00a20801ec50022108162080191b0040b4813e080163301501080bac226b4023e0800cfb00390080c0ba3a8001340cb828002e04b27c005a080033718eb08800c08002590d8270801e0240cc000c0810b610000fc8002bde2a8002e19aba4031abd55a800240800b9b003ac0801c0a06c8000608031430011ac801a08013570246f8800a02a2c4003c081522d000ec4807202521800ce6ff7fc014aa819e8002208001070fe73c803091f2fc003e080049d0334e88042080026b4d84ec80180800425160aec80420329b000d2080013708003ad05515500ae08047e1046a30806a69a2e4022402c4a400ca080238300c8a0800c0804ffd002748800611c34c00780800c25001efc803608b8d75000060816a74b1b4032849d67c00ce0807d3f004b2080522e78a4002a0810345000138802a0801a691231a48068080748d00902c804201b4c00030,
  0x100001d90a16480c80804a4500076c850e0801e8f008cd080d8080033d0279c0804e2c71a4002006f7ac000c08036af0022ac80c6206d40004e08004b101d05c802e0477d8013e0800125081d8c8014080009d199f94801edba228002a08002230083e48054d837fc00480801fe700588480181bed94005e1de71000060ad634001e080010d2598a880080802e3f0008f88060106d6801380801b05001dd88072035e540088080268103224481260806785002e98817c0dc9d00258080484700cb008064085d8c300019880ec0e4520007608011a7015bc480540802f6f00ce1c8012afa89800da78b34400be88daa8002c08000a302ab608034080055d1c20a88018082782700028880540cefa0000808002090073f080223d54a4008615a480000a9d85c4001808033eb00336c8024080017b4830fc8006080634f01bf4880d21d799c003806e7940030,
  0x2c35c00460800329025e0080300802c1706d32080da4cf39c0208080094312dc5c8276043ad000e401cf68001e065e5c003608162a9000180803008028bd008160800e082c8250001e480300eb36c0016d97ef80026573554003c08022db022edc80060803d790004e8802e08005d56c0894804408016550056e4800607d45800c008004c700327880229691a404880800de50334ac80d215db4000c4081473d00061880500802635003b388102080002f05e50481800807721012004808a15a900000a08001cf0314348008b7ffec0004bdfedc005a080003508000651328a1006eb6365c00460800b0302a498806608005090030b4802408003a9041fdc80300803995001df480182bbc9c0128081aaad00169c800a6a233000060803e0f0009548036091678b00001880200b925800340efaf0000c08001fd0b9ad8801a0d846400046f6a2c0096080b04700099080ba,
  0x80997d00317880280800269050838800c080005332ad8084d60800c730011fc804e09fbc80004075c9000120a1dfc0008080030501b4f480486246dc00640800ad9001ee480c0080025765496c802c080219702f32c8028032cc40060090c8400d80800acf00bbbc820c080220f03a2d480d6080317303547880480800071080017f0b95c940980803e77005f98800c0ac31000240805261001f1880a803407800400800175080059f00b719002617d6bc0048080074b06e1bc810e080290300b320822683dd8c029cb227e4001e0800b510a3a20801e30c51400460828907000ca88032347c2c0004c19974003208001150176c8800404da00000c0804e91003e58802a080004908001af2dc8f500301b7d1c008412a02c000608000974fd9a080fe0801c2b0036ac80880800449005ea481f4157e7c00241c6ff40004c736ec00560741b000223270fc000c07e7d400a4,
  0x8000251ccb18801e08001ebd82f3480140c844c004e1856a8000c02f80000e8080064d08ca30803c0af248001e081636d0009e48008076354005217ddf8000c080033d00aa70803c08009d9002748808a080016f08001cf05ff7d0102128d6000fe14a23c001c32ca0c05a60800b2310ef60803208f864004249a0f8002e0221640012b013d800360805c75000c0c80120802ce9000bb88066a56d140024019c74004208038c500bf708030080e8eb0042308182b7536c003c0b21fc00180803833000bbc803a104370001e03816c001e0804ea10063d8801e02b58400260cf05000660800df35336e4818606a658023e0800eb7004f2c811413572c005a080015d080040701536100d4081603d000808800604c0ac0022162048004212b10c002c08055a90002d4804e0808eb100055080640c0828000e08021f50ec0448012,
  0x806fcd0003b080a0118c5000560474040036111aa8004c080ded1000180802c080254f001da8803c0bd350004e0807b170056cc8046080021dcbb03881400800d0f2c337881a40800167080017b01bbc101ea08007cd015aa481d0085d13700007483280816cc00020801003017ff8801c08008dd4d8ec08020a5c98000060a9e3400402e4394007e080037308af4880c80344680004080002f1d75a0802c0800e9b012968806a0ab819f00000c804aaeda6000ae080715f00065c8030109a3c00040a57a7f00000c802402f364001e0edeb800360993b250000248012080061f009b888026080007f080009d1212f50022031338003608004b1bae39481100859c2f00015482caa16d68030c019c00026a080131905ba2480780417ac007e08004ff00734080a208320e70002e480222d1a28000613482c004e08fe7070000308066080c66500012c80180800c2f007bcc801ecf2d780060,
  0x800db72ca9408016496e3c001808025070015e4801a0802a25014b3080280804a7d001020808008025d90cd220803c519b98000608003f1a206c480b80800be9005a0c808c65725c0046077298003c098130001a16d944002aa8504800341327e0009e08d081900008c800408003290065ac8042052a580360080010d0909a880060800ef90026ac802c46ca54006a0800557037aa080a2049e9c02d6150c9002a008019cf02571081560800c070024fc803e26610800040800acf00abc0801a0e6b94000614c08000160808a23003294802602c3a80052068b74000255c460004241026c00400801df50567cc800e08004a308006bb003c41000639b074004e1a95b8001e09667ef00002c80340800ab501f2e4806e08042190289788010080181d1b8e3880080814855000e98803c08038b701fcd08028080014b042420801a080143b000b6c80d21a6428006c,
  0x80e125000758800c080067f06acd0807808062d5002240801e0800295007bec812402d9540014080156b0011cc80ee080360701d95880440aaff0028e0244540040080020943f8fc802001ebcc001c08008dd1a490c80320815127001f7883ea08042dd001c0c808e0800043080006bd980d900380800359047ca880040eb11000060806da50033e480d4033fa4007c080669b00228c802c080012501082c803c2d601400780802a83001664803c080c9170020ec800a05f388001e0801d87026244800235f098002a45c5ec010208010851f784080280801d350177f08030080079f4d211080060800f59041184802408040df00a1f480f0080134f0031ec81020dce1800500805d7902ba7880063841dc00a68b01a0036e0803899001da4800c08dd083000014824c083cec0024080152b0023bc80580800407004ecc80200fe8cc001c08019db031dac80f2061a0000c4080044303acc880480800d2d025f388014,
  0x8d7ae900006c804e080b6ef00ae90807a2ada5c000608013ed005690804808005b32544e0808435b3b8027c08133810033e081260733c4020408013ff03b3bc825202216801d4190580005a080310900055480300800bf503604c8004080ed3d00285c80120805a2f0006c08078cf5d30001a03922c00180559e4000a2a5688002401f53000141e7df8001608f266300003c8012701fb8004808000e9080046903b9e9001204d52c0006bf07d8007e0800bb92180f480b4081ba0f00029483a214e0b001442ce3380108080187f2724a8801a0869ec0018085196100037c804c080096b0024b480267a0770001e0804ccd00365c8042857ab00004080dc31000738803e08e9e19000044801ccc537c00080800c5f063b3c80045b236c00320a92f80082019e3c002c0e0f2c00060a3110700001080120896c6b00001c800a0800f25001f0880f8,
  0x80008303c8d8801c0800107080016f07cc510060da09100060080013301d310815e0802ea5005cfc851adb8940001e01bf6c002a04deb0009601a0ac008c08000e5020aa4812a49801800622400d40034080035b00c06c803211ae1800ae080c5950015ac80240800e8700c9f4800403a7ac009007aa84006816684c001208010a536a718801e0800b3f0046b481020808fad007988800a0801a23096e0480720790b0001e082dff70001bc802a08032a701368080260804bd900e834848608000c104fbc8801e080018d07eeb4803a08000ef08002e701cff9001a01b0d4001c0800a21003f3c80120d96980048096afed00001880501bd6a8003a08001a307fbfc801e080006b0226c8803655b18c03f8080c22100085c8004080476f01fa4c803c08496c000608197750005a0800e122f6c00040800ad91185cc800e548960003a0801273004ca4800c08001190b6b448030080120d002cc48054,
  0x805cbd0050a8803450c670005a08009a30c141c800e70b10000a0081093d002340802c081d51b0003b8801008031c7000d0880544bbbe001380d7910004a35f02c000ab6a4080024c4284001447b5e3800a408002570cc550804606eb440338080c109007bbc80a289f83002f2257bd400483488ac002608027b303ecf0803410b73800302d226800869ab86c0048114434005a15fb780022080013905cb2c805c080783d000334800c23bd3c006408005776337bc8026080035f12589081360345e4000208004d507d6c0803a783cb4000813574c001008007cf0083ac801e0801a35002e2080621fcb4400460802fe70005d082240801e2506227880220800d2d00243c804a08009f79443908028080067f1f296080685d46d00024080c1030002d880720801127000d948010080011908001910df9a5005008338d10006ac8034119d9c004a,
  0x2d87e400e60803b71000bc0806625a33c0018081c5850014cc806a1000017358ef0802c0800e7d450fe8804608aad31000084802c0c5164002a0b31a000185a179000760803b2d00089480aa02ce90000c087fabf000088801808012fd00f8c8807008000c108002ef029569004e31c62c000c080067f0159b480180801aa7000ad4806e0800ceb48cf28802408129d3001cc0807c08003d71d38f883b408000ad08000e507fce1002608024a10165bc81a80acdc4004a81007000240802b55065a28801c5e9cb000745a99c800ac08176b30002d08044ce0f9800240806df7000a608058044790004e080005304aed4804a51ab40023408009d90259e880280801c810089e8804211d15c0044058b7c000a20800800668bfb6c00c67ee67000027aefac001068a114006e40a470017a0cc01400360807bef00b030820e080a765000a74802008088910002e4804e,
  0xee14c012e0801d35009d48800a08145f9000174800205bf000076832cbc01ce97c308000603177c03f0,
]

theorem S0 : RSFrame.seg 52065319000000 52065319997374 0x410400000110500114000114100000414410014410104104000000110004010004104000504104514504554154545555055155144105515515515555545555010154155015415555555555545515105545554514515505154555545154004514554551545514154154555115155154515555554555555544554515515155550514514515515545555554104554545515515154154545555515555555110514514554554514554554455555515515415455545154515515515555555515515515515514514115545154541555415515555554514500515515555555554114554545555515515414555555555115514514554555555555154515515554554555515515555155554555545514514554155555555555544555554555555515515515555555555545555555554555555555555555555555555515555545555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065318991808 0x0 D0 7505 = true := by decide +kernel

theorem F : RSFrame.finOK 52065319000000 52065320000000 52065319997374 0x410400000110500114000114100000414410014410104104000000110004010004104000504104514504554154545555055155144105515515515555545555010154155015415555555555545515105545554514515505154555545154004514554551545514154154555115155154515555554555555544554515515155550514514515515545555554104554545515515154154545555515555555110514514554554514554554455555515515415455545154515515515555555515515515515514514115545154541555415515555554514500515515555555554114554545555515515414555555555115514514554555555555154515515554554555515515555155554555545514514554155555555555544555554555555515515515555555555545555555554555555555555555555555555515555545555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065319 * 1000000 ≤ n → n < 52065320 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065319000000 52065318991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065319 <= b) (hhi : b < 52065320) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065319 52065320 RSData.cov b hb hlo hhi
