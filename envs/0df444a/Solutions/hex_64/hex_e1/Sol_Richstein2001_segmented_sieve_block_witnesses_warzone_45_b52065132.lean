-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065132
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:31:16.944667+00:00
-- url     : https://prove2.me/submissions/9be1b80f-49a2-45ec-ad64-3e5ee3dc40f4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065132. Every even n in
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
  0x80310304449c803c942e7c017c0836b39000764817a20735800040801079008a608036080035f04d55c800e54b8d8000a0830d5700054c80300816b400b43763ec002001b2d4008404fb1c0022090e1000b4306558003808004e12d63c880100596280050040d0800700b7798027e1128bc01da22de2803b236699c0012080002508000ad9543c1000c0805b1f0016f880200d1dc8001e0800c0b00d7a4803008c27af000014801c08021dd10e35480680806421001c9c804c0800f4f00314480720800025080007113be290002493274001e0802cb300090880240801567071d4080040be308003c29dcc0004431db5800fa08014d5225624800c576ec4004ab72218002a1619e4000c97a114000a1aaeb800120801f97020ea480900283ec00080801ead000a7c8010027a44001805c55c004803c69c15f6,
  0xaaae8400760813c930002d0802a080840500071480020574480018052cb8000a080be7f0024848098080005908d7ac8016057108007ed22484003808ba8110000348046080f293000120801e0804dc900063c815e5dd91801aa08005fb0058fc83e2c973b001700801b3b000fb08070080025102031080cc1ecdf8004802c8f8003614c4e400420800025080008921c619003c081c5a3000b4080080825c7b0001108016420c84004a0b189000a82c3ba0001208052150002bc8012061688005ec7f9bc0026037910000a08000ef08001511704e500c00803d790272dc820a080013d016cf8800e086cd0700002c800a20dfd8004a08596400660209a800cc0e3c80004c080ca73006d0880268eb374002e0800b470018c080182e2f9000140802e0706b458803008031c700b6f8826a0ea3c404020801feb0008b08076080055100bfac80386638540004,
  0xc92ac005c19addc024008000f12b80ac80520ac87804bc080843b0007b0801a082a34d0000ac80c0080064708314480040ae0e40026080440b001bc88010080033b05ad68807482e2c0004e0800f4f26426c800a034a100050080010d026d7080965175dc001608033b9004698803808148130002a880407455a800067f3f14002c0808ddf0060bc805806d62c00200a8cbc002e08008f5034008806201c724002a0871d430000a0801c08007e131cde880380800db71131888004080f8a1002610805408000c70148c88096080fcc50005f480a208006ad07e07880c219e5d4005208000e9054150823a1d892c025208015cd0011e880fe03f84403a60218d000260801079000e9c801c080370700177c802c0821e930002a480120801b370016d08012080022da1726c800627b720003016bf800052102324006e126700001c0804613002fe880ba0802cdb000774802c,
  0x90113500002c80c40803e870009b480c608014e31e49c881400b1cb800100478c800026344bc002a2aa25000300c4f900034080314b00c9d8802a301cec00807f447c0076080074b221208800e083a97f0000a480783406f400362be050001030957000547451b80018080dd530015a88020119218002208000f103de8480ba6d9aa005a60800ac1c072cc82642696dc001a2b3c78005408000594cd770801608018490153cc804a0570700018083e2490005c0804e048904003c071c3c00221c8048001e789fcc006e080011b08001e700d45100040359b8005a0809ce9009c24808c8028c4000a08093f7000af8800c08e530000e082308100016c80360884a1b000098804c0800cbb002e50802c08009710039e8807c04eae0005c058ca8007e084eb7100033481080801ca50013b4800608001b748b1b080b40300e80082,
  0xe18a00024027078004a08c6f19000074804208005e7276740802e080621d003174801e080097701b198805a080130d01e29480ae0801e9506985882ae08000a70800683019515006c080014b0355f480ae056228001c080cc8b008250805a4671fc0008082739700037480240800e1d01337c8072084e0590000e080222f34e400060247b0002a0800ec30324248014032bcc002801e1a4005c043a2c05f203ad88001423e30000040800ce3008ce8800208006bb002e0480940823f09000e0480020807be9000c08801e08003970b6e7c800a08626800620804d83003cc480280815aab0004bc805608322cf0005d8806a0800125080016709548500443c60d400160800b2d2200b0801e085bcab0001a4803c080001750c1fc8032271c5800840568900160057c3000d2085437d0000e4804e53fc10008c24002800882ae0e8005c080035b07a210806c48158801d8080009508000c704c4290206,
  0x54b6ec000a0802b3d000fc08036811fbc019a0801bef00c460808e08005d107c16485940d69a4001a057118001e080468b0083e4808a083d0850000b880945e4610015601c10400f605e7880002080013308d874803a0800a7b1d50e080060ffd1400260888d5d0000888028080344502fb388014019a3000125015a4005e081f2c1000cf0800e1fdfa4006a0807a230126008122033724002e080e4cd000d20802c1f99e800b408016930033a0801e4049cc01ea0800c9d00273081a0080efc30028f081020b335c000a10b4c8002a080017b032c1c805a0834b970002d0804475eb7800882386f8028a08001c108009c70085b500300803afd00142c8046080075730d1e8803e0800ddb00148480407cd7fc00240804e0b00498c8006196158003c685dd0005c01c9b800342cb59000126bbd4c00300801ead16d4248098d66de4002e,
  0x11267c0010028a340068080236b04d26481d2414ff0024808002777110a081e08abd2000840805c5101812880360802b2705fcfc801e08007791d8c70802e08002d712c7448072086e70b00003080620802a8300bbfc802e0801471023c70801e045cfc0078080cf190007a480e60813b110000f880163464940002083d33100018880280237d80066082e3450002c480a80801bd9000c3c802a0800b4718f8e880360dc7ac006808005652aa48c806acba2880236086cb9b00002c82561d334002ee0548c400120800da300b7c080960f1824004a0800dcd005b0080100800fd90014a0800205318c003a12d608000808017cb000ce8808408c4cf9000050802808005db002d008002085ec4900002c804204226800160800779018a74800808010bb15e54c80360800f29002570806ca8b3f8013608027530e24dc804a01a318001c022140000808003df36d3f080580802a4f01c5008056,
  0x801871002c64803217985800ba151bc400de7802a80012081c44500056c8040080085f244a3480f8083c68f0000dc81e0084780f00008c8004086cf7300018c806c080b3c50086dc803013752c004470b7cc00060803b9f00971080040800059035c58804a36e60c006c1cfebc002a08000f102e328800c080018d075790815c51ba9800e2080201b0031a480d41233ec044409371b300001c801c08022ed017afc80180800b1500f15c80060801afb007710802a04a5d4001e0800d79007e6080420801b25015444800c08b4c130000b480ae08023bf00178880381f0ec80028095ad8004a0803d0d000664801c10a844005079c42c004639b4f0015c0e5e48001eb01a44004a0892a7d000088800a03009c0026530a0800fc02a59001b401cea8000c080022d01daf080200800b6f0025f08088cd50000044163a9800425d428c0018,
  0x5a7640002208002090668c4801a07292800a097b2b800980804f9101ed48801e085bc9f0001f4801236ee1800040800b51002070800615ea0c00201d96ec001620650800140803775063fd0805808019b104ea2080140806db1018bc88046adea1c00a80d5834000e08044f9001480806c0919d80054080022300710082a60801c13001e0480520fc3900024080a529007c38804e08136130005c480726d7c5800a20800f7f03b0ac83a808114b9000744808a358560003e0802ba90013c4805e080181301b76880561361cc0058080de9d0007a480142507d400180803bcb005a4480840e221c003608041e7006ec080a09b2e0000180810f610002108030100059f01059081920806b3901b36c801a07cc7800540838d9d000170801e088e84900001c80060817245000fb880b4882c4000c0abd2400028034cb0000c08001010e7a98c03808057a1004598805e,
  0x8008a502c2748072377fe8000808000590d6ad8801601a28c003011d1a4001e080014b0202b080200803581010f30802e08005c9009a5c803601a328005a536d3c0048080fc9b0001ec80440801e2f0785a480305487c40028add2ac0066080019900a98080a22cfe140038081dd3d000e24802a08cae803e4086464b00007084b6080063d10b0048024080003d08000e5102fd5001208030010308c8800410287000fc01ea68004e04c1f4001e0800b23067b008030103920001243a67c002a0805980018081345d0000d880422800005a732a480120806b0f00423080540800c250cbfb88014087d14d000080801e08347410006ac800c08d82f900007c80a608047c30005a080502df14000f408002a501ae08804a019c64000a080078d0021908098410c800160080a4ad00114084347419f8028c08295c10003c0801808002d702f7f0802c029cc8002a025d3c0012,
  0x52600002a08034e100508c846c080122b00174c80066abf1800a259f574003c660774002608080ab0001c0802808030fb02b5f0801e0e243400021aa310005e0230040014084158100019c8036080d7bd00022080401ac2e0003269eaa4005a019ee8001c01c110031a032ffc015c3a93ac0088080030100c48c800e080042d00f30880ee080021d02e0a48036080263f0006f080b0092950001808006cd0050e0801008048ef00c300802ad06c5c00060829099000060801408001610800233033a4900100e1198001a0802add0ac3dc802808007570a97f4806e080094f01dd58804005cf280012026eec004208c250001808004bd0057608278080904f00515086e403d8e800060809bb10093ac802e0fca8000300885a1d000060801a080035f008edc802408001df08003130293250016080ecc9000318801409a9083000010801008008ef00237080960212c4003c,
  0x8325df0001d08190039bd000749dc1c800a25c450c003c0800557a92a0c813208006c51dbd6881540804e8b0147c081c20805aef01ed148290080dee30003ec801c09930c000c080094902d18c8012259788004409722000280beb90001e08010af0151bc80480803e0900051c808c2e02dc0028d60cbc006e08085e100b4408030080144500e560801c0da8c8001808001df0140b8807806dd8800380800f53026858805411e5500012080263b01c0fc800a01a298005c8ae90001420800c830038dc8396186270000c081199b0000d88056080785300a3fc800cb4ad54000a080026b0068a08192ad8dac003208001cd03afb882882da10801d40810691000320800a0801855002cc480080bf3875000004802a081d1850006688064080009519e7e080120805e0700153c801e08028f7077b8080142522c800041eb730008c812ed800880800509009a988014,
  0x800955121e3080204fa2100006035e1c000408717a30000cc80ba080021db3f8f8802c0800ec300331081208d5cf00184080062300fbb880080800dcd0023088046080156b31f46480320e060800160806d39001a7c803008021af004824800e237fe00042158f2c002a080137b0b3948813645917405c6084050002e021d140014b7697400a008005bf577b9c801417b364003a1508d0003243ab9400c0059f840064080016708002c501056d00080800853009494805203729000263ff7f40006080040f176be8805e0800cbb3d6d34801e02fdc0000c08002ef0079c880440800a610093e0805208003d1003a2c808a241ab802b240aae4009c08018370a46ac80f6a390e0000602a51c003c13c4dc0014080129743231c80220868e4b000030813a080006b0d8b5c804608000df08001671eddd100020800281080046901d98500040800683090bf480320800377017f808078,
  0x522a300004080016f0e21e88044080015b080055101ae01003605868400240867e1d000064807808005290052e480782303840004080041b0b21f4800805a2a40238d2f99c00d467b9f40376080132d33cff0806801fa80010208006fb002684803a08006b9004968805c080077300c8f080160800649029184803ed2e2a8002208132410041c4821619e978001207af94003c08002d700747c801e060ea0001808002e30462f0802c080041942e7e8801e21d484000c170f84001e0801a230052a880e808001150206588042030ec4005c0804831034bd480843c454400300800257ce926c81da03ae2001840808ebd00316880260800ed5009efc8016080229f0025208008081466500055080a008c37000024d41040076080010701572080983217f004481529a0005c1652d80004080121f000f6080060800f4d212d0c809e40c73800e208032c90501248012,
  0x8308ad000068809c08005150038e0805e0800853a342d480140803379001334805e046b000054080247d000a98808014877801b031e71802b20801795016924811a080094f1defa081322e302400120ad59a700000880340800dff002670800c0800107020da8802a08028210a16ac80060800269006a688030250518002a082ad5d00029480480a18a4001a080ae6b000b8080641e6d08005a0871c390001bc82e40800377278cb48040080de29000234800201ee98000408056d5001c5080024f1974003c08868970001048040317304002408082d5000fb4804a0800665053b188130172728043a08000290e24b480b808032a70407c48008026adc000608091d9009fb8804602fa8400240801f39000eac8024023244001208002a5027978803813ffa801ae080045d1825d4800608081c7001c2080080390700016080006b108a7481520806113000580803c0806ccb00080880160800cb5473b8c8026,
  0x23ba400720813d0b001500801208005db6bcc3480060803659002a9080200c1750010203af9c00a003d584005c77b8ac00ae0440a8004008001c10dc7b88078080067f0e32f884aa0215f400322ec5b0002a756134000613d3500018080041b798e8080060f2e7c00046ce934009c44b4ac00a208013ed0605d082c409db48001408005ad00cbc080940801ee307d8c8800c080002f08002a105dc0100620518e400360800f0d00445080e40800337005ac8800c0250f000d808006fb030f4080880801b2f0035d080a8a51920013e1e10a4001e08001a300c46880322ab944004008893e30000548038032e4c006c1146ec0082581bf8000e080146b000de48010080057711ae348018c4878c003209632800241b89e00126081b8db00086c803c08020ef0ff844804207c898000c29888000460800c4100cfe4800e,
  0x2fa844007c080004f1a11bc802608009e368db48809008000890800107123329007616071c00120800f59085728808c08040b70085c0803a0800223080047f01f9ed003e01f9f000a208033250128b481f20d4fa8010208086e9001f1c80360801d890b62b88088666108006e08082810004e4805208002a5008868800c199950004203bdfc005c080f305005ec4803402fc3401400800c9100d12c80c60800269069460822e06a0fc013c0808f690017048008918cac00100800f31389874800e0528400058303630003608049550184ec804208016c3012de08020188e60001c0800bfb010068800c15573000780800bdd051c6080200800c77287aa080040885ff3000048806e70c8340208080f9cd000144803608004813c1080814c08098810003088208081e1bb000c78800e08048ef0301e4802205b87800080800b893b2fb8803c080049d0081b0800c081374b003248813c080003508cb20822a0b71340094,
  0x80101f003124804e0803e29002e00806608000531ff7fc803a08002f502a3c0800e081761d001bf4806409a4dc00560817fd1000b3080a60377ac0042100c2001a408001c92becd8823a2fd5dc00cc080038f01d5bc80e0080033d00bc6c807e13e770000608029bf006af48046080fbc5000618802006e90800300801bd1007d7880581121e800b60809c2f000334803a08014b707eb88802c0801bd9033530803022d5d00018080521b001ca0809c08d8380156080db91003acc808e08002e700efa0800e08070f900ba34804608003730058f8802a2a72cc00480800397029c64807e08001e702caa880ba040bcc002c0817dfd0000ec803608011812bd060806a08001fd035ed48158080890900e324804e2941400052080735b0002dc818c4325ac010408017b900a96480cc054e2c005239aa40001e3154140050100005931e94c8022052c2003da0bb0b4004603fae0004a,
  0x8030cb000aa48038080020902b204806a18ee0800ae3fab540068240d34002a08585f500002880360800355005f6c8064934764022a06bfe00448128d90005625b28c0022c2e9e000260d86ec008233213000324da0140046085efe1000060800808128150016308094081d95d0011b8802a08003ad4dae04801e08001f7007d28808c092180003c3b486800042cd6000008089a500024c0e3a800060800577057fdc804c08523c00263a4408000a1135ec001a0800053080028104145100120801f990ea97c811ea826d000b007973004601f053000300486300062080565d0212b4817e081564f0001508368b68d00001008013f9008160800c0825e850010c880021d7f4c001c1512fc00080801fb5002044801209ab8800160805a7700864c803208007b501934880460803623000c6c803c080006b08005290220ed0014,
  0x800b47003bf4801e2bedb0000802f2c0000c3f384800760800527018714803842da5c00a2083877d0001b880dc08006110dd130808c080006b07c35880c008331cf0002388138080015b02675880e4080dd17000100816808069710004d0810e08296330002b4802803885c0012059a60001408004fd0076e880d0080264b00784880181000059820098804e08004c10077c4801203d998001a08167cb00061c800a76d3a003960802e07002ab4804408018ad009f4c801836d46c00fa0800337012648806014af7800080ee0d80034080006108d810802a08a134b0000548026084337b000050801c154548011072e188001e07d97400be0800d4f006720809e1b2ecc003c8b7f6c000c08015650fc4048076080018d4fd95880a2080feb3005e74808401bb1c0182088b91f0000988036065794007002679c001a01d768000c5d1fc0005a69fac40010,
  0x80032908285480060801f99009b70804208c778f00003c814a0802d3b001068815608002870c1e8480e60802f0b044060801eb4367c00c63caf28005e85bbac00740408bc02e608000ef00fcd880020803001000afc80ae02f84800640800a6f0384c0807208001cf00fa5c80500814d850028e4806608000b3022cf080221279bc000608001a300a9e08008082644d0001f0807605373c0144080736100ef34804212a7280026048a240060100006d0f9e2480060813969002800804808a1f3f0000b08016081f867000084805a0ddaf0000808006ad54ba80813cabf0a801ce285e4c04e208016b50c15988030019a480090c195280028080040700f138801281cd7400441512440004082e4990002348044080010f08375c800c0fad14000c083254900059c80400800a8500375c8092080155f05e1f8801008005db0ec0b8802a0309fc001a03b0e00112082629f0001148138,
  0x8004076e02808264080a76f0089e883a40800305005a108024414538003c131410003a0802fcf05e32c80207f74ac001e0800dc74955c080041ced6800120db51c004404009c001808008cb0121f48036080b63900a2b080e83eec20015e2d04240084080e56d004084802e080164f013980800e08017090161a4800a9e91f000081f66c000122fbabc00880fd38c0024080001d08000539b364d007a153710009408004550a3368804e08000710800175352b6d006869741400b20800dcd05584880f808e155d0000588226080085d2c82cc81a0573e8c01b40d30a4027e0b2568008251cdd400029de4f0002208003715634cc800e0c48d0004608690bb000024802a080074b027510800e08b85e5000034801e1fbe980004648a5000185797e0005008209dd000080806a08524510002c480320800c95004258802408008f501b700801208056f301ada48010,
  0x8006790023a0800c080006b353958801e09442ad0000248062080031d06d358804e299434001808007ed0053bc801c08001c108002c500c3b500500804c0f01160c80760ef3b8012201be240006080348b005cd881a203a92c01a6027368038a08020270213f480a805975c019e0805035013148800a4d172c002a08674ab0000308006091553100003c808408550390001d4801e084a2490000c0807e3927b400681db73c001609748e300001880300801d53000cd8804808077e100049880380806a7b002878800c3d9c700076084406f00012c8036097046b000018800e09e74c000c29df4c00d608008330027a880720800f070cdfa4808608004a908004c100837900d002cf88003c16fcb0001208000650bb6a480600612e400320ae5f290000088010080064d3283688048080204d0011e8804e3b829c00540484bc000e0800e750014088042080012505a214808a0d8ca000b20864f6f0001a4801e,
  0x12281c002eac4ca000020806283002ddc8040399114009208013df054b7880520800c2500149480081e92cc0082568ec000487dd0f000083348200012080741b0001fc80161fd97000c88e9040001c2364d8002c853ab0001e5d970400160388c8002c0801ba7004910813809e20000f0b2282000cc0800607004408807c10000136b9f10800c080006508000950360d9003e08009fda46ee4800a040908005c08059b3000290814e085253d00008484920394b0015e0800ed1002e348006023f38001c0819993000510807810000b30da2808012080134900774c806c0803ca7001b0c8006215cb8005010adc8001eb9ff5400106ce79c000208071cb0027688052080030508003e501ffed001a0a6ae00054080028d0800907005af9002e1936ec000e0803143001a8080120800fb5018adc80dc080072736885c806c2543c400081068f4008e,
  0x800ceb0019f8801e0a020c001808004ff00465c802c0801aad000f5c8048080047f030cec806a0800043080015d2e31a1001e080009705652c800e0404f800b80800bcf0732488006080254300ea3c801274d9d80098418798022e33c1ac001c08002870eb79480080801f1b001534801e080130d00a4a88016080059506faa4811a0919f801ac0805a7f0013608138080959f000310827c6d2178000c87c26000c00762e0001208368690001cc801c048c3c002408000b3080017b09d62d002408000a308000c501d7cd0026055aa800040f972000302a7ec000a801df700084508db80036ad6a8400628c0878003c08d140001c0800b7b023f28800808004a300677880880ccfa8000686013c00200805e8b0146748006080103916a270802211526c01920800641007ab880c604cfd402f4302acc0488376c3c001e080032b016bf8801e25feac0018,
  0x800aab002f98805402ca5000160800151080023301245d0026047398004e08b6e25000014807c08001390215c48012080116900de6080660803991005484801e2d8f5800240800fad01941080e608016d303ed14803a0a28100038080595d01642080b4cb5bc802d6d4bf0c003a088b780036080042700696c80620771c8009a08b2b4025e0800709467b98810811a348003008023c5000fd8806208006a300332c801e0808cdd002738812622c37c004c08003590832d4805c080139103490c80a208001f3136fe8804c0ad070004e90cbf4006808087c500c22c800a0a11f000420287ac000e031d50001008009f50911d080b408007eb3cbb688014294e0000fc2e19680076630da4001408016f9006e2c8246080bd9b000208812618bef40030094e2a100002c802abfd028005e0697ec046485a93c00160800c2f05e6f88068080014b0a3dc88010,
  0x8075b900038880700800cf778ad88803208095b7001b64806071c99c001c03fe040006080a60001e083125b000504802c081a1e30000d4800c080860f00404c8022081d393000f9080323ac66c00062e3100003c908648005e080078b0b388c8024080334700102c800e08005c902e778805a080a2bb00b1d4803c310604015a080236b02dd9882a8080122b00926880e80800e27007f68808c080038f07f97082460a181c0310080e7df00573c802a0815fe9002fd080080800593031540802e0800a6103738c8006080016f0800185081b29000eab27ec001202bdf8002e080a47500384c80060709b000427a0364000e20653000122af2d4001e0808c3b000bb0804c080667300dff8801a118b7403ee024b5800a408063b30007c0801c03967800c008007570b94a88024080065502c4c0803e03e3ec00520801d75000c6080080811b150001708208080006b08000a30651010030080508300d0208134,
  0x2d4d98001e4c6cb4001203a438000a08538f100006c804e468228001e0fd854003c080044500cd8c80300b0364002c024c8c006ca7d7e4004003420c00060800115080031d048be90020080d62d0006c8803a080144d03663c803c06b79c003c08001fdb22f3c802a1ff560003808f69000a002949004ca080023303137c80ae080ecc300020082be0802b7b00e2048142080156710ce008050021320000a08010c11602b4805c08070ff01730c805ec1c158005a081719500036c80140800cf10081bc80160244500012052eb400860800a6f0120e0801c08004cf75a0f8804e0804483024774800c41c10c005c0800b570ae004803a28318800da080a301000364800a080029300b4c080060800fd100177c803808095bd002a94800c08001a52f161c802a08100c1000188804c080083f00fb4086ea08003134ce8ac813808036cd002394805608001390696d0800a08001fd0800295023755004a,
  0x1d60400601a3364003608010e70a05d88020080405d03009881f23a321405400800e35127c54813e08016330029188016176c1c000c080524300048c806c0e0c4c00300800a490b0c3480083018d4003615485000a01ce2700012bb13040036080041b00d1a0806008001cd02166080a208006490e01cc802608012373deb90807808125650038e0800a08004a9003f8480260800b937205c08016080a4f30001a4802a01e840002608005cf063f7480220803b45004e30809e08003b3026e64800c02bbf40010c8eca4006c080018d7dca54802008001c101561c801612dff8000602586c005c080010dc3d6c480520800f43003ab0803005433000c60827b9500006c8092080017b08001c9063c81007c0801639001a28805c074f90003a03165c016208043bd028698826c4fb340057a16b0b4003c0801979000aa4801a08664030000a0800c1d6468001208004eb00d69c8036,
  0x829971000834800c10aeec005c021cd40030286d0c020808005db0f5364801a379cd0000c08003cb080052f005ca90064087359d0000f0803c08086b70061f880325baa2c004e36e2d8002a080d98b00062c826e0800b03026bc8802a30f4a4001e08006fb032ce88132273864003008000df08000e325f44d002a08004b1d33ce08026080dcdf0021dc8048080006702e61c801e4f6c580048b7bca800420801b6501229c80960800d1351f9e8826e080a0ab0007bc82f6080002b12940080060346b4001e16a708001cd62a80003210b3f401780801ec5006f6c8024080357d0028d480ba73aaf000fe699bfc004e08006079686a8803c0806be100cfe080ac40537800060811083000b048044082d73300014c803416d7e4003c0800b29028f1480140805e69023c6c80fc080427300142c800a98b260002a0801b9d0c4fbc804a160cb800160800ac1001c5c800e0801381001150805e,
  0x7d6f4000808801c0082080083f00217880981dada8003a080049d4e4c2c806604f4e800cc0a94a000c80a51f0003c17a6b804cc08000f119f9808134080025f0c70d881a4dafa7000587d86e0000e084e1400348a9b64009c19bb9400480800e3b016e0c801a0672e00018b93c3000a80806647004a608022080042d0db30c800808112690015c480e4035c8c0022c540c0003c0802a6501cff8804208048e5001a0480c00800a2103e31c8024ce0724012c0817d4700015c806801e41c007e42aee800280806661008ad88128083cb0b0000f880c6080069d26561c80663e55e000ee08017f507ba1480240815dd900048c816e080009d0eac6083aa4b0a4c01d8081bd0d001044801208001b1027558803008cb68003c0e0e20002c08002ab00ba58802408000532e66c080222cc574000e252160002a033fa40064,
  0x80ddcf00014080be080161300477c8086080002908003471355a9005e0800bcb617b2c81ce080194500186086a2080001d08001d30c7e3d00b6080112d00ee70800a0800295006504805a029b080008945dd8003c08001f3018fe0801ebefa44000c08afa5100008c80120802c770012b880240921e00010080001f0e5b008036105d8c001408009eb0a377480220800fb5008cb8807e180001d07a19c8030a0da6c00260800101080011b050c810084080049308004c700dc5900300805f3500b2e880220814c6f0013bc80903c5d3c0050ca3a74001808029050cca0c804c0a4483b00000c85f40805ba30077ac8032080a88f001600801e08019fd00f2748028080108700264c8030080230b0471e48020078f4400120800fd9071c50803c0825c8003616a99c0012b3e468017e01bcfc00e42f9fdc0024080170f0b5674803e18e02000780834d8300041080360802d490031dc801e06eea80024080026b03cdc0801e0610940064,
  0x8010211dd0808640080012502fd00802a14ae04002608000c10316a0801c3d2c4800c208012372d8c5c8064080df5b00011480085e5c2c00160806d0f0166e0802408002f90084788092085a82300014c801801fc7c000c0803e29000cbc808a09989800180800fa3088828806a080052905f2d4802a08000e9537780803c1611d800b4080266501ed20805c0777f800244b06a0000a0806cf50097ec8002080023b0bcae88046080009d08001a302529d001208002e700f0a881460531a4009408240730002dc82b808018d10021248384045ce4012c0800b7b001d648002268270004808333c10001c0801c27d968001808001a300bc2880140806f17001870801008000670800175046d7100800804135008710802409063800280d0a88003208016930638548004081421f0005f4807a08013af00e76880282cc298006e0803c71001d9c801212bd88003c08188830000b08016080076100837c800e080075104bb988024,
  0x802b4b08020080940803b710090488188049d18003007683800289f7f3800aa12ac6c001608000a309d5a8809e0253fc001e08014b7029da0826217a29400a22cdbe8000c080055d171c00800c133bd800ec083833b00005080160800d21006d1480f227f80000040811be10005e880680725a800600805e1b0004e8800c8ddb5000460882ae900003c801e6af9c8003e083fed700041c81c0093b29b00003c80d405c0ec0024081e185000fbc80de01e460001856c99001de08002ab063054807808005cbaa6ab480c00800dbd0456cc80ea0800cb923265082ea17858c006a0d85b8000c080259d00c9f080320800409016bdc80062b8980003c17e9280036080134f00124480421755c8006a081400b000a44807e0800bdd4cadd8801408000b308000df10ee6100160803e5701977c8002080038f0117d08040085a10002a08008bf057e04823c0576f40012,
  0x800d01048828802c13cc40007c080b6b10012a880206bf198003c5f1e5000360803dc101533480400800e7d0131048002081193f001720808208b68c0026080009703d5b08070080bdeb000a50811a072e7c03440bcbb4008e03b718005c0802077002320809409580800260d19e4001008000b508003b904529500065597400002b9624c0012080c9eb000488806c0301c0003c081aff50018e880900802063002db8803c1947d000d211280401cc0a95e4006608006856cd69880060823bcd0010a4800808007f70cd174802208016b5004b48802a08870e900002480c6080001f08001250eb24900568803ac001864f484004c04d49c002a061da0003056f1c000f208005cb01ecbc805208009070317588038030a7803a8080040900468880dc0802755005f40801a01c91c000a66d578000205957c00520fe8b000300807ced00dbf080f8,
  0xaca64008c0388f401665b6ba8003c082863d0005d0814a084665d00009c811661bbb0017e0e06c4003e056588001e019f84006409b3dc002c0802e03005b2480de0804df900b2c08004081000100376880688c23d800400800b230bd138806201ca5c002808004eb013344800203f050002e01ceb400ba080080f434e80801e03b10c001e145818003613efe4003c0cb33400c0080203300585c8002023420004805a9d0000a08042d3004824804442b50c004c09906c02580ecd5401c80814b39002a8483f8080f8d1004c5480b20800035080060d071e39000e5ae6cc002408135cd000ebc8064021aa4002c01bd7c000a8f3d90001e812904000c08012c100405c800e080122b00be40808208028ed00cf0c80ce0417a00018080024b080038b01e6510004077e08002405e9e0005c10af680028,
  0x103d98002412a360001e470804001e08110e3000248805a0800f1700da8c80cca45d5c006a0414a80002080426103c53c81860aead806c03f62f8001008008a5022ed880120760740032074e900006aa0c8c00544c7e0c00163ba750007e080028319a67c80180603e4001808008dd06dee4805615389800e2080095f00189c8002080013d1ce6a0801c0801f39003228805c32b15000640cd0f80012cfd1040020708c04001c08001071668548012080018501711880380801615001d98805808000c1141d9880120801433002094803002829c003e29f018000a080310909b334807208005a705c1f08036d5822c002416113c027e0800883011fe080c408000e5283698805008003d1005a98800a08009057f446c8078703074005008003cb009adc803c08011a500667c80222c416800b4523fb0004e085abab0002948054,
  0x80a387003514804c8064b40162080002b05a1c880140816c0f000220800605f33c004847712400300b63fc027c081b9c1001334829a5af75802463c0b3c00126251d800dc04be10001408006c5089ff8800c08019c7002d7080484743800046080599f004f44803810313c001c08739eb00018c808408016690409d480020800cb9048f40803408001a5022098802c0800c9148638080403a5000008a085a34006e666f70004608041bd0079a4806c0b0ab4000c080064100fd5c802a5d39c00030080015100d3e080aa70ca9c005e2fd6f00276480114048c03af2c0042280a5800cc02bd70000c080152906b9b880320801edd05e7a4802a08009a31d1ce080100800061080006b446f41001e4b8b8c001e0806037012678803803a7080028022cc800620ccf561000004800a0801fff00153080aa14c57c003a0801bef002e688020,
  0x14e4f4008601aab00006094f6c000604701800820812b870001a480022c5b700066080d7b3007fac80423abc4001a21ac04c02368f1190000a3491ac002418782400663c9288001a08004450052fc801e082b06d000818800c0808c53002da0813608237970001a48110d5040c008a082ef5b00014080c00817c57001dc080a008004b1003a80801a502d2c002a08006fb002af8800a91e18c002c0a72cc000a0ad5380036081ab430010ec800e080346d00ba5081ec080067f0023d880366436f4002e08024cb00c8d0809c0800805007698803c082216b0010e0852208001af4f2e1c80b40800f5b1a022c80120e7ed000200b06f000ba04b3ac006c0797a4002a0800f4300127080160d592400980800fa706f1348054037bec005420dd7c000ad9a8b000484679a000540b8098001a1b7e940030,
  0x25f9c00fa08019b50cd83080080800b1b0048e0802e09b4e400600847c050000cc800608018551a35388026080071308bdec805230301800bcc2f8f0005a03887c04847c57d40018080635f0154ec800e0a3648003008c01870000288070080c9bf0078d88042414c84000208000a34991c080222e9b0c001208021590019988044022f1000fa01f4dc03422c7e58009c08004fd00c8a0804a08033a100248c8078080faab0016ac802408c4e710000648016080055701cde880060f3894002ca4aeb400121efaa0008a11428c0060080022d01b13c807608001a345336080440800c4100e0d8802202a41400e408000fb01173c80e60800a490abc808024080a3fd00b638802a259aa4008a0c83b0014e069d2c00382bf3b40004080e6cb000ad4801a0804801003ce88028080376106cfd880b60c826c0034080dc7b0033fc83480806d0d0028d4800c,
  0x80079f19f05c80b63b90980172d6545c00da0b8f9000045a03d800120854b3b0001a4803ec25e28003c5b1d70000609fc4c007008049b503cd5c80123e88000254080535d004a98804202d104001e0a56b80054080258d01fb50800608006d3644f2480b427b5b4017e080018d00b5808008159370003a08004fd01466480540a2252f00000c8098088d62900001c805e0887280122080652100bec481a8240fe4001215c390002c2b8fc80088080026502f058807208004ebbc9de4804403c314001c0a6734001e080099b0016f8808a0800511035a3c825a08398570006e080160800d2d2d26c480120800eb100b310808c080009d080013901c0e900be08000b30928ec8030080074b08982c802c080c6cd0003f48076080103d17cc58807a0800b2300e1a481d4086b86f0000648028080f9b90002948104080035b01f5f4801e061af800de0800bb9002d0480580802221001cd4802c,
  0x82393b0002c88010080201d07a208800e081dc4b001724804220ebe801bc0ec99001da085923300002c810210b3c800580811aa10010f8800e08011050905848042080e73d004b5880420800dfd75b97480820800125084d80801e02819400440800a750b2e3480640805dad000bc480442d8c3c000c090c97300001c805808030c70087b4801e024e28006608035a100225c80060889b0001a0674fc002e08007f759c40080780800047080042d06ecd101440804c93000498800e0800161080016709c5bd0052080050b0061f8801e61991400d208001cd08005c9011d7900480801d2101cf38807a08009710174ac8030023a04009403d464024c08079f700d77c82f4342ffc004e080008303bac0814001cf40006008001bb2d8d80800cb7725800186742e800040800013080003d1fa371000208000e90800151022a7500041878cc001a678d10004607a454008029774c002a0800427b4e51080286444c000c6,
  0x52adf80142080202700bafc81320801c27035e8080da080d43b00013c8112080079f0c940881ca080038b2528e480f06add94003a0806fd3000240800e0802e9d094c34803008039af00a294800408000f104d8a4806208041bd00551880340804d5902fd90801208000c126943c800608001d30112208014080204d0c042880be2f6394001446d4ec00d808039cd002c6c82fe02a0a8006608031c3006bac800c081116700026480e00a32bc00660b8c1800581186380038031438008808408a100007880628290dc02aa04c770013838ebc000a80800c2f069870806c8375580038080a74d00cd18805e0f1efc00540800d690d10dc8044096c1cb000014801c08007c3939e4c802408017270011048014080013308001a50128fd000a0858a3b000300801499de680060088c6e30000c8801e08028d905891c8270b557dc00184cbefc000a13b64800b48b2b7000d803e8e0002c,
  0x80586d011964800e085f33b000058801c08004498e4400800e032eac001c080c7190012e4800c080195b0cbc948044080b7050025ac85b20ebc5801da0803037000c7c801008000ef08001194d1085003c302d0c01040f4dbc003c080083f0169f480b20802cb70020b8802005f618005e0801b310053dc803c7f3efc000e0823a1d00009880280800e2f0ff3d8803c08001cf0083a080ce080093500f944801c080000d08002412a56f5000601d0400036ccd0a4004e08b7cc100007880085ad378002ed4843400420801615008a48804e080a5c5004c74832c08021dd01e85c8066030e4800480800a8b015688806a45ae8400121f5000000607ff8c005a56f64000240802acd0007f8803c07ff8000201ac3c00088080064d003db0809c0831d1b00004880806350c80030070c8800160807b4f00813c80840801b37004d4c800659a588009e8a93bc00a208006f702c5d88138,
  0x8000ad080046301ca7100120801607008acc800c080018d0258b48032135fb0000408018d91a62988024080832100078080182c0910005670aecc0052145800000c08000fb01ff08808a081ee1b00011480122a459000260801dd7001bf48018182c9c000a0332a0000c080e1ad001ae8801e08115ff0001d48086082ffbd000a408016034bfc00780802fcf0a3ee480e008048130008b4873008000a310bb4c806c10998c00481102bc001a080486d000578804808073ab000328800c22fe40002e0800e3b20eb6c803e101498002e0801625002ba4802a080094d001d88802a080963500039c809238a9400118038fd0005a04ac94002a080cbe9002f58800c0800d1305a75080424279ec0042059418001a9fc20c00120800dd5711cb0801804c660001e08050ed000f9480280800c95061644817c019864004e0cf1c000480801b251c8ad0802a0809931003c748004,
  0x815a430013b8800c08001b71f20d0811e080177700e574802c01a4ec03162a4bf0006008008bda8ac50800208093010005748060032a2c0070080060d760d7c806608001fd00a5c0802408036bb065598802c3f2c20001008000a308001b101bf01000c0f82c80020080377f0009e880584ac1a8005c0800119080017b01ec41009c01dd980040023a48002606bfe4000a08008f501696880620811e93004abc803c04dc14001808070ab000a84809493303c007a080040f0d256085101502800022080fed70002ac832c0803bd1003c0480100804e91002db4806e085a781000028801209414c700001c802808072ef001254801a080051105c14080220a76dc002408002a108003f1005ebd00060800089080008b0a8d6900540815e0b00060080089b80f0006408091bd0046f8800c080010144a4b0802c0807d63001ef880169d2114000808003f50232848004080ab5b000e9480060800be90016c8804808000ef0117d8808408010391315b08030,
  0x8011ef000e8c803c0803d7300068c8034080049d4bda1c80060801271046c8080620800e3b06a4bc80a2080166900287880ea062314004208001b108002510506e100040802b3f098c588012021a74002008009a9005c848024080061101e8fc801e08000fb10b8f0805208169a5001f14807e08008230119d08036bdf29400120800017227400803c100006d8c5488804831d3e8005c08006fd05dbc083e810000250712b080320802d3b02ed8c800a3f8f88003008001b11677d8806608a1bc001808adc83000024809c095d83100000c8024027bdc004e0469800020080462700ba4080b208005cf00282c81b808004e101611480d60802ce305cf40805c08024dd014e488042246ae40016080154900bef880f80805cc90048f88016080108500a6ec803807200400e213eaf800301733e8004808000834d7dc880064d6d540014080496d04324c803003017c000609bea6b00000881d20801b470587dc808a080004f0465c082fc,
  0x80a41d006a1c802e5c4af8006e05117c00e27a245800e6d521ac002e0567c0001e080a62500558c8030081810100048c800edbe428003a0800bdd001a7c8020082c7df000274803c0801e490009f480460800397299070801a09daa400220802303010d58801a0802c390067648070080045502493c800208078e500644080941855380224080008908000ef0441d103ba16513c011a08010690016b8801008005ab424a288050080e915000b1880e8080cdc1008a18804e08009a301089c804809f39c003008000a308000c101755d000804f80400dc0800dc7002c348090266cc4007e089b5c1000018803c0800b930025b0800610223400500801f0f000afc801e0245380004d6d7c00078d83270010e04b24c0020080040905d6c4806694a1f801920802f7501b50c8082080dc4900018080420ae98400322681f803cc08002f9080062b00a7010100080001f09cf008024080011912ceb88026,
  0x32cd2c01c80800bf5008164801808005270e3aec803a20a5d0009808064f10023c0810208002598715f4801e0800175033e0080a2080153730555480305e0a9c001c080059502e7c4800608291130004f8804e0979b7b00000c8024b7cffc002a0800dd50010e0801e08003b3003cb480ea08010a50623d08050080911300bb9080600800e1d716e7084d20814615001d1c81209728c4012208001330133e8806408007cd020b808006354b94003847030c0036cbab08006a0800b0300749480240802c9300119480c673aa9000140a3bf070000088054081f8ef00026080060800107bda184805408fa6400421072b800185ba468002a034514002e32c508004a0800727003194819608000c14945088324080009d041400842c0956b800140808ff9000680802e089cf730000248002080635f001ae080300803f67003440802808a0793000090800207e9dc00345b98cc002619f9d8002a,
  0x8000b5c5a330802008000c1080013d300131000a0825c7b0003b48054022b0c003208012bf0029f08010080509300b550802c08e652b000038800638a59c000a08002330800355014329001a152f5c00660809efb00080880428a8bcc00220800335707fd080080800fef001ea0802a32aca4002a0813ae3001f48805408001bb01657080fc0800cb50042b880d008034c90016c8801416801000362fdc7c0106139b18001a08078ad013c7c805a2d1c7000c008174bb0000b080a812f0200138083e88500017080e80197a00276080762d007b3c8008020b7c032808002ab13f68c8072074c1000602fb4d0003e0802dd3069004801c0800c3103e544802012dffc007e0cf140004008000f104a9408008080046904939080660801ab11c243c80660802db3020f18801c08001852aace080260801cf3030cdc8012081000700025080461250dc00360801a17023088805a08002b3080049d00582d00080239740048,
  0x80002908000490f960101a499b17800960804879004bb4807a0cffb800305e2428005409a2d21000010800608017ff11c4ac80767035180014081dab30000d08024c9a0d800ae0853db900004c801808715b7000034802e89934000248c34d800ce0800833002d8c832208005b30a86188032178d2c000c0b466400606747c4005e0822e7d00012080127283ac001a501c880064307b00002c3e3288004e08001b7a7176480ee0801145165db0811abd06b40002167f78008e08024d70cb2ec80901d1bac00f612081000a442cb680034374a600062020ffc0040080016f08ffc4805a3a9b78009208008c3a295bc81d2149be000328fd6ec04cc0341f4001408012cd0034c4804c75606c0036ca1658001a992d04005a080880300b2908018d79c2000c003c3e0003c0801d5d0e8ef8801c,
  0x458f3000960827440028080058f00846c83d20ff7b000b60801147006694809635fcc801121d05d402300e1d7c003608001b708001df00adf9000a080120d1e8064800e02e9b8002a28a4bc000a080410b034c50801e08048a10287c480440807edf00a28c80060800aab0e716080ac1523b8000c13fe3000145b1818003a080010f2ed2a4803c0800df3211074805408001255387c4806e080010703d5f8845c080003d054e20823e76e894018e01caa80016080055734c23c80ea18433800740344600010080004705cd008020080092f0019408094086e98002605cccc003408003b900b7848036080434f00703880180800e5921cc78801408306850003e0801e0809eb3000a4c803408004a90053ac802c128264001c080105101ef6c804e53bdd0005a080398300099c8116080a2890021b08018025240002e080134901299c80f20800ae50019008112080321500144c816e,
  0x82382b00035c802201a2500024090858000e021ac40076080016101218080da081bdc1000e9c801e071cf0003c080020901b968802a05c3e400060800ad904bce880041410f0001401bc580148080008935c028804e023a240056074050019804c88000ac0800ae500b8f8804409b478700002080b4567b18006a080159b29e50c859a0e77b000260a6edc0082318c60002c8a5fc8001008002ab080076d008959003c13083000681a72e0000a03bb44001e080015d07803080120e9b2c001447aa94003c46135c000a02056800da0803ba700eca4811a0c559001541488a80048062b0800aa08088cf01480480821ae080005013b620004c0800fa72bdbf880260805761023ef480280800599036144801e0815e9f00021080c00bef5000da080adf5007c048046318330000c08028030042188014,
  0x80005308000614d6ca10008080585501087080a06ccdb0001a03aa2c007210e14800b808001c93050588006080211303255c807a0802c41003ef880480ffe1801a24b8b740276653358001208036f703588c8038087460900007480061e7c880036080efc5004c9c805a0819f330000888024080022d0800595011bc1009a48c2c4003c0801e3d1949948030080076107e21c817a080198105514082840802a0101f3a88012b44afc003008181ab00175c80160daad80062608a4c00340800a390e8cbc802608009070534d08004354c78002408003712fe2c0804407cd18000601e1c40006c0d460001e79c1ec00ca687d5003aa02df1400280839faf0000b4801808031d500cdec80080861fbd0000448132082218f00008880a65fa69c0044030b84004c08ae04d000024812c04925403ba08000d309801080024a9f3c0090377f2c000608032f300cd608006,
  0x40b6b0001808000f1029c808012080051b0058fc805e08002e3157620809c08001cf00f9d8803c0824ca9000a50802a080025f0603fc814c01cd2401a81dea04015e08003132273788118024708000c08000e901eff0800e080010da881f48042080041903b33080300c5510002802022000b608001df11cdbc83880ddb140056080119b04427880f0023f78000415edf0000608005b30187a4805c0235e40028254b8c0006085ef00048082277b0001e0802001fd20006008006550540e080180bafb0003c0802c0f000818800a08052190036b480aa30865000a00800a7f16c950806c08017630016f881e202fedc00ee0473880068042da8002e0804b31000474800e019df0004688ebdc004e0abeb8006c1e591000320858abf00008c803c082148d00017c84f60316c8002c0800bcb001d30801c613a88003c0c18c00030,
  0x521340036081f787000660807e080161b30d6bc8002080028d5fd4a0807008004a3018300803808042230127f081ce080155f143e24832a066fe001145adf18007c08009050082808002085004000408031a90054b480022ed83000580800fbb003e40801e08186530009b480022b2c80005208105cd004854802a08024b501186880180802287000b2880600800a6f006438802408032d101c6b08008080040900e54083ca0814e6100096c81b0080217d00efc4800e0809b770035b0805808006b994a580805a2b5a140002080011900ec788042080028d38110c8076080024b03d0c881a6387854005e087e03d00015080802a1eb0006c02ebf8001c0588c0005403f438001208005e700d7dc805007015c018aaa274000546cf738003e080060d011d6480124da668005a084fba300005c80ea083322900079080ca0801b550b9c34819805b68c018c2a35ac0020084d9a100008c8012,
  0x103cd400306c9d5c001a0800c61003b1880464466ac001e080549d01fc80800e8bce2c001001d184005c0800cbb10bcc4800a7ed6c8002a0dc41c003208003d703bfc081ea08011150a8ce481860801655212d6080de0805bc9000a2c802c61348c001e0800e75001070800a080015108001c901a1b500200803173004984804868065c00ee0bc250008c08011e7005488807c0800067058740831205cd3c003e080134f00512080c408338f9000288807808097330007c8801801f698005c35af400006080031d22a0ec800c2220c400d20800959d0bb98803c08183250015808156080036d65440c81482a591c0044081000100445c801e03ae800108a4d4700010084c6f90000f0803ca4dcd8002a02850c00320802d8900826080c4080137b003fa8818808005ad518a38810207be9c00165e7a18001e0924a3300003c808a08018351da6d880c203cd9c001c,
  0x8008a50085c4817e7afaa800140801c8b0033e0800408000c501684880301000815001d2880080820e4b0001188004c83be00038579770001808001f3065d408028084b713000090842e04852401480b444400301902e4025a32fa1001b6083d2fb0000648052080095500c5a0803814ec300022080023b093024803c0808d5b00656480300c98c4008408000e5d991348002270d8800280804ccd0002e8806825d648001008018e500cb5880060802abb012ffc802c08000a708001b10156050004080539f01e8f4801e08015170bcfa0800608022ed004f2c805a08006df04ef6080560802cad0008d481bc33ace402e806ad3c0034080151111736c8036168588004e080b8c700197480421f6d5800482260c8002625156c004c5b473c001812f81c000c02fae4006208318f70003b88052080041b0b6db48030080ce510012cc80983429d40108d12b7c01cc,
  0x4e3b8005a01f39c0034037c7400140805f95003a9c802408099e50010fc80160800233076200803608013af02a1bc801408001bb156a4c80a0081249700060c8030513e6400120800c41001ba8804e08001b7034f8c800e3dc1f0004c08116a50027188090080166d000a6880aa1cf45c010c080032b00a8fc824c08000e94047cc823a071f4002220806faf00057c80800821973000164803002c63c000c0800b1515dffc800a08001f33addf08008080020b00b72080901fc1c000180829b63000250804c0803bf5000ee880120800dd5002a0c80a808005813834fc808a08005b3127110805001e95000a2080018d06877c80cc082f513000124810c0800b9903acbc809e0800593004420800c080091d00a1f8806608046d3001f0c805a05a2680028084a111000288800e0b45e40106080066502ba70829c087d80d000068814402c3900048080217d04e44080f402752800480805345006c4880500805fe700c0588012,
  0x23675c002808003f10489548072080006102ddb080060801c4507b00c800c080181300093c803808238190001ac800a294798002008001c101d3a881ce28c9ac0184080f29300120c803c08ed68f00003c820608004cd13fe8080c42583780054080645d01b75080aa08003d702e7248018024d1c00c408034d3027cfc8002022240008e136a04008408378f100006c800e12350000041469e800e4b4f690006808078970031a0801c08097d9004b18801257a83c008607b968006a0c1764000208003b30057e080a603eb8c00d46774ec05ac83fad4000a0800c950978c0801e42a97400440818e7100017c8022030be8007e0800071029b44801e08000e3b19180802007aa40001ca934b8000e0bbfac00400801807006dbc8068080253d0d0f24803a0801ae3034c38803601f9740090080041bce385c804808058730004748018080008b080036d0dd9f50092,
  0x76d7400660800af3866c088046aed04400301ee52c003e08039230032f080f00bd0b0009408058d3007c08800e0800be9011ee480709e3a0c0014d5f59c00821b09c0010228d25c006208002f5005d98870880cac8001c08592ed000030802a0800727bb0fbc801405debc003c1692ac0028088cfb700012c803e312730006a0800e2f01f47c801e7801200068cd41b0007e08087cb0004e4802845b34c00380817aeb001a8480060800815002698802a0832a5300061c800a0810b13000ea08048080179b00b9108042bcaf0c003e25eb5000420800c25023f5c810e4bbdd0013c0806b0f000408805408000bf1414b081b201b78401186f2bbc00380807baf00b94482ca0a5c38016608155d70003fc8050084b84001c08000b3080052f029db5007e0d0e4800060800a31002454803e2e9930007e082390f0000d4802a080e92d001400801e,
  0x80022304832c8012080eadf005720806a0b748c003e08063d900235080160808ab50001d48092080052f00ae808202080030500be74801408080e1000584808a08d7c0001614b7dc0084080045500398480120874795000048803808affcf00005883f61fbf040232080285b04dce8800615ba6c0030080065302322c800c08002ab33f57c801201ed80001a7ae264001028000052e06a4800c03ec1c005a062be0001409c5a8000a04c5e400664b9348002608072c70184e480426866480004080cd63003d80809e07687c00a80804bb5000bd4817e096bb8000e01bf7401ea0d7358011c8086f001cc6cf768017c0800b1b02efc0823e08f2bc015613f4880018080d42f0055688024055ce00006083819500021c800e161eb80006080015d05800c804e080312704eeb0800a0800293006e1c804a080c8ed002158802a080134f0021148018,
  0x80624100050080780805fbd0009b0804608001f7016ecc804a357130001c08035bd009bb8806208083cb0083a480580571a40110080010f08c0b481b0a443dc01740800cf704a0fc8010083e81300030c8012313e4800540228f000145cbd38024c67f07002880b8fa0002a080094d0cf9a480361e67a0001c2cb2d8000c0f50d0008c20786800c63ac534000a080080f259bd8808a08014b101f37480120801b3700b82080ce01e6bc002808015d701d814801ea8a00800060800a8b00486c8072354138006c11a81000c808027a7013d6080940237a8020a08164c30000cc8032052a0000e403608801de08013bb00e4e482a84c37d40016080010703ed0081203971400050131fe0000a18ee2c001808214e100096c801a0fa748000c08021e500e2908022080006517165480722e0cc8008c0801ddb0017f08006,
  0x80b657003a28802a083409300026c80ac08001a508002c504262500120801b730047b8800c0800e2f6f5190800808006b90053c080400805f470027c0801808027ef0cf750800608047b1002e1480bc0827c7900082c80480b479c00040b16cc001808e62c005a1423b00008029900000c0801ebb000ad8803a0802969004d1c80120802a6d02a9f0800c080028706d038803c08007d3051cc08012083ff590001748002080006b080007f160c89003a5aa4ac0018080107b01c254801405f24c0028541a94001204b078011a0e1114004e080143b0dad18813804f93802b4080361101a4b0822608007bb4470e48216b862d8000208005b3036d6c800a47b9e0002601ae240016080026541f3e881740802d710123c0809e08011590b86dc802a08ffc95000010800a08003d1007fd48032080b6b3000628804e08000d31cd2fc804611eb300002105f14000ad14bb8003e0802a4f08dadc8078080269f0f8bf48006,
  0x8001332929f4809a080006b2767e0800e080028d032f2c802aa56cb0007c06451800060800fd1009a5c805408345250004a4807808005c9023ae4801a0812f91000560806a08013ff006e64817c08009a9006f7c843606feb8003808044290092d8802402e13000040804b77041b38801e07440c001460fe24005804aa54001e080187720d9788026081449d0002bc801e02a670000a06999c022a0a58a802341a14c00070260520000e085ea4005e43432800142e24a00028bddc50005a16afc4007a080028d4a9048800403546000b008072fd00050080340801fa5000b588098019c4800b40815911001a00825e087f17b00017c80f4085d8ab00006c801e0800a7f03ae60800608001990c6da48018081541f000b9480240801003199bb48012080060d01e1088018027618009c080051b0396f0813a0598c401aa080ce2f002df880c00800949082ca88288,
  0x806c2b01ab6c800c419714000a08001cf08002f5012211000652cecc002439f3840068080c38300796c8036080b49d002a20800a080aaab000a2c80300800eef084abc8026080eae5003a608064080028318ab4880181c8df802820656dc02880363fc013807f58400260819c130000b8800a0806557015e34801e6919980020081d9b7000c98801829903800ba085876b000274801e0800a31020b88800608004a96ea58c80300804f91006ebc8052071778005c08011c30298a080480c1970015c0800a9913275880460a15d1700000c80320801357003f5880d0080003b2b2ac882d80801a170151b8808e23a74400d20683580068080bdeb0087e8801208012970d4204802a08097eb00085080220d5dec000c0803e410151bc802a08035d50163e0822e01e564021c030e1c00540a68d9900000c802c0c18871000004800c08003d706502c8012081c1ad0004d08004035dd8006e08505cf00010c800c,
  0x8ba0c1000030800808016ed0253a0812026a62004f20eb66c000608005e784a7b080402df090001808003fb10a700800601b4ec0038088c1f50000dc804602bdb8003c08150c100258080620803571000a6c802e08128a1003c608006080035b0caf44806c571d3401d608005811294d081c2960434002208017b31373e8800808004930043a880660810229001d0c8034080144d012c6c8006021a980032080142f12477480221e4950000604da6c0002571400002803843000e42242c8008ad37934002a911b8000e610a2fc000c4abfc4001008344c500048c803801e1e400221581d800ae095364002a04285800560fe18c0294080095f0238ac837c08006c55c8bb482c405b824002008006d916309c800603d058007003040800268e8784003c23b0e400340804c0101b7ec809859ce840030,
  0x495d4002be0e023c0156080060d014f08821c1792a0016c1b769800a40d48400034079ff80012080024b00ad9480060809ba1001488800634e24c009208009555effd8800c0800923062c60801c054678005c082d9f700065080300e7e5000b81dfee0004401e158003401c530003609ef1c001408021b5071dec806408010f3057dd4800208039a70084d0802808001cf5c9b8082006c118000fa032c7c01ec0800d3f009a448068623b24001e571c48002a09462400a00800aa9697ecc82000838bf7000044811e08016550024d8800c0803cf10288c0800e08005cf02b77480908b813c003408005ad01b9cc804a80dde80150d507780022080031d22bf8480060234d8002a054924001a01e130001e377bf400167d18880036041784002639ec3000ca0800c895bcfbc801438d46c01a2,
  0x8001af0822008290081e1430001a0801e5e987400460802581000858800c08000970800265096001003c08020c30e3f58819a08016f906aedc817e0d9c080048090825100001880080808fc90008c8802a03b51c0024080008903c2448018a68bcc0006086aa870000a080180921700082093ce6b00000c8032a813e800120803cdf002b948010031b540092037760007608c14ed00002481b00923ebd000024816e0801933163938800cb5aa6001160800a85154654821408001cd080033501c1dd01fa08063e900f058802a0800133180bb4801c08078ad0002648054080f8d7000cb4801a029a50006606395c0096ad91980018144d78002e080029308fa84815259c9d800340ae7e0008601d4dc004e0800aa9084a88808e2a753c00900bc9dc003e156800007c0803db5064038806c084bc0b0000308066492954001e08ac027000048802470f620003e5fcb7c0012,
  0x2c82c00420b8de800d4080003b080010106d6010028080095f3c5370804e2196540054521de400d20807baf00c6a880120800af10aaf64801e418098000e0800cb31079fc8010080078b033fcc805a084e065000168802a0800607056b14804e0802fc3001068817611fcbc002408009350076fc805e0a5a9800440805a1f001910824669d09c01ae608d78004a1b6f2c021c01b794013808005150122b4801e089227b00005080464b48e40018080baa30051fc8024395b5c004a0dd398001c08008efb5bae0813e080048b008e4480c00815e99001fec8026020008003a0800fd31f8c0c80140885d8300011c8034082625d00012c8068080321d005914804059d84c0020080146f005b048040081260500045c8030bec20c000808038c5004f2480180800fbb00182c82d40802c8100066c805c08009250c8cbc800a0ff870000c08650ab000048800690b7b400b08facd40076,
  0x8016e103c3fc8044091d74024408001d30fe19c82c0080018d010c64802e0800d8706ef58803ea6b274000408026690118a4800605cc88000e47e2a4001e4000002b3fdd4c01008006cd196c20806206f9a40034092c03d00003c800e10eb4800222693ac000c08001df080021d014ba500362a81f00012085a1c000c080032918bcf480ec68340400fc0cc784021a0806073000ff081f85ac5a00036081c763000114800c0846f430000b48078075d8c0086085e20004c08001a508007eb00b1a900a418e8c000be08005c928a3dc805402022c01fa08051a701a6c8801801f808000c1677e000180ef2100006c187ac001c08009770e63f4802a0803001004e48803208009c70cb62480520821eb900027080e6080327700a9e480101195ec005c08008a583174c800c0a89ac0016080064d0222d880080800e3b00374882a6207a9c022808a76a500002c8028,
  0x800fb30e50bc805c080010d0144a480a007077c0012080037700d7e880740341f000700c14d0002c4ffc78001c08006111e94808024080401b030468802a0800cb35c29d4802008013910534ec801e08084950006f88082081d8f9000d2c805012bfd40012086c48d0000a080720801faf003f4c807808025f904fbac812007db84038a080055706633884d208334d300066c801e0800281078a0880147ed910001c080009d08000ef38fdd9007a05ed84002a0b2450001c080c97d0001c880380803d7b0008088010045558006e49a0140012080d9f1005218800c081c97f0000b0806a081a55b000e4c805a020aa8003608041f90004d480082a625c001c1b527400120e7690000c11e9c80008080142f114958804208031a9001a7480940807079005fac815e08000890800167020ae100e433fdd80202081e9670001d4813457f124005849d8ec000e08055fd001b20802201b7440084,
  0x8000e5014270802808003371716c0800801e6b0001208017230024f480481f862c001e08002cf080033b005241002e08027d1006d2c80360805689000648802644fbc400480800ce303f36480dc08004071f053c82dc7fd0f4032a041598028a156b6c00180800511138d1c8072aa85d0001005fb50003e080050308008db00319d001208000fb019130804208009ad17dd64804e08000bf01d9b080100470100014084492f000098802812e2f800560daa4c0010080064700641480803e66e4000401eedc008408008bd02499c8006077f10006c081293100130880140804f3f003df08006089246700004480220801efd0d2600801a0807d8f0053ec803a08d123d000018803216fe1401bac3a98002c0073c00007e080f403005e7c8018080259d00695c807c11c10c0078688884033c08013eb052224800c0800c3102dbc480300894cfd00003c80260807d5300f3b0802a4dbd540034,
  0x1290c0015c03a218005a082af430001448062080026901f8b0806c080b46b00131880be080039704e3fc80ae3591600030070f80003e02dfbc001293922000464d5bfc0012080a52b00549080142c6968002e0807a5f00039c833208003fb003ff880c0080877f0069588078173b48001e08023c5004634801e082a8390000e080040800985002b68801824ffa8006e080003b080035b050eb5000c08080ff00cebc804c080009d08000d3680b15003282c3780078080658d0006b8809a0860871000144803008005f30d028480c8081f1ab000bb4812c6527e40006714a4001f6080069d29967c81920ae570006608000e91673ac80120a7ac000a8bd42f001c4080d3930005d880fc1007f00072081375100160480f60cf52000c6080abc50008748058068b8c000c0807e2900027c80080800373017fd481120800e7d00a45880361e8f0400480a5dd4000808038e3004c3c807e,
  0x230e8026c0800251070bd0801eb5f99c00280806e030008dc809e080030577ca98804c097a1003861b2b3c003c0804025000884804e080011b08004810359f1004c28f03800620b5ce400b208004250388b08026080319100469c80e801b42c002a1da36000440285c8004e0835c8d0007648010080014b08001a502e68d004408027530096f4804608248d1000d688030080006d033c48806c08086a500333080ae030c240480080040f00537c81e00800da309f53480aaa535e00054080524301fc78800a08094090009fc803e08000599231c8806c08010f3036ef0805408011fb3c61188160093db210000188074180000bcd5c80800a08001377849d4800e080c07d00017080040802dd3002a18803e11d85c0090b37d64007879cdec00180fabdc002208000d3061c08800219ff24006c0392cc000a2091d8005a05765400440ce39c00a008019ab013ac480660650100228,
  0x83555b00037080720800e350963f4800a3e7a6800e612ab640072a725c8004203346c0004080da770003cc80140364dc005a0338c0000c0800ac100cc88803a080007f02fb74803826800c0018081e25700019c806408000d332234480fe075310013c01af5801ec080009d0a5f0080020890a400a61a93d001be21a844027c0800059080026504e46d015c042a4c005e080016102428880740800851003560800a08001190428648018080ccd100534c802a0801b37000eb8802405be0000500f47e0003c541a78000467f9e00018080026915d350802008058c700e330802a0807bef000ed4801c89a4a400540887f40024084d89900012c808c02740c0046081acb7000870803e0809d9f00041c80a24409f0032e080031309546c800c08006df27414c80620802dc500518880460bc7e400780800abd00789c800c08001dfb276f4802a5c3bb00084,
  0x8001cf042f4880083f35d801aa5a4e2c03c60827afd000ae88004080028d30e700804808130b7000e10804408032f30058a8800cce185000728fa844006c080033b139f0480f65df7a800180817e8b000298801c08011c3005dc080620bf5e1b000004802808020c30051b4800208002c5006bf8801c0e0490002408005a70028988026705d0c006c0a4c5400d00832297000054803608002950136f8801203492c00500811975001874804808103e1000134800a0845599000330803c53c058005ace655c0096081f373000288808c1a0ce0006a0801e4f02dedc80865f4f4000160801cb5000d4480360630a8009008000830259c8810e0805c75021edc82e20800a2103c7f881ee0c331c90000048054065534007e0800edb000ef880360f50740052307cf80084443550007a03fb84004006a14c000608058a3005df0800e08018b302bf6c800a1fb6600188,
  0x8062270006248008080013316b3748076716a60000c08000b595851880420833f4000208022db0015408058084d8130000908002279124002a01dc98011e0f564c00ea01b76801880caa4801661dbc2c0020080025102a6a4801e3e47f0016204fad400f4083326f00008481d60807b5f011128809408428210002d0800807e740004606744c001a01af00000a063a140024080056503258c8002080035b61c520806c08000f108001070311c9001e304f94004603b1000030087268f00006080f2cf0e5402b2080004908000ad10af19004608566d10001a4801408026ef000dfc800403273c00185d7bfc00a2119298004a02432c00946ef63400a21937b80044081180d0038208024b056e8006ab25ec4011408052e500c3b482b21800d800bc02278000100800049c97560802cc9d298000a0801511044514807e,
  0x802777003f1880121a720400260802b7b00cf58801c2e6fe0003c0d7418000c46bdb000ae20fb2c02c6176fc8047a0801da7019294828ed04038000a4e42cc00060800be900d45880080c7c88005e022b2400122ee70800120800355009d2c800608002cfd4ac1880b09578d8005a0802ac50012d480702ff46c000c03b6f400083f8fe400580802267000d5c80020a6e86b00000880342140e00060080b08d0001e0804808005db328410801e1d6a0c0078297aa400b653b9b80004080770500c0f0805a096a3b1000024805008bb44000c04cbbc000a08a00270000f084fe08000430d128c813a080109d03ca408346084fef100003c8044150c64000a080210d005658804a08aa8190000d4802e0803b21002118804202130c00128c5f80003818fef000424f45b4009c080c09b0069dc801808090370039a48064,
  0x8007cd079c30807608019db003aec803011a954000208336430001c084663a380c003e080e16d000b1880460ed33c022a084a6cf0000f882880802627018188802a0823ecf00052c8004080955f0002f4803c08049970296dc802a080044f05b8608008084dce30000d0804808000f100fdc0803408004fdd6dbc8806605ac9c0012083a68b000468800c19f77000080812dcf0004c08010112aa0001e1ab1dc00060caab80008080049d0068c8802a0801c2b0074b4804208003dfb15710801608122c90009cc800805722400940800dc7057b4c80ea08085a50013f8848e0800de52e6b7483f4080062f84786c8144080100302175c803808001cd062aac801608089b90002108032080a1870017bc80120889da3000028800cb15b90003c09e0f2f0000088024b378f00006080121d043e5c80580801d390061a48002026dd000220800a31012c54806e18e810002a1b78bc003408051470050ac8030080050900a44c8036,
  0x140cb000c016fd30003c24ff080040080144d00b9b8804a0fce5c00c0db332c00b2080064900552080d20800da300da1c801e08001d313be4080080805a1102d7d080522e03a4002a9f8d180038066c88001660eacc003201a2a800120817ae90000dc800a025800003008068090028208002020a44005e08008dd1162e08018080395b003e70802408002330148c8804421b02003be080011503591c81d6215408011208010210f25148068080004708001f703a055001608001cf11965880305f80c8008602f81c0228081a9f9001e3480fa080059f01a8688092afe844004601e528000c08009c7034560801a0803ba70028fc80240804e8b000fec8018080abc00101d8e8400320800f3102a790801275c8cc000a272178000608000c512c27c801e0805227000330806e0801a6b0188d4800c1a737c000a0812dcd0028c880020800dd510be14802a,
  0x2c0b8000182ba1f00006080076d004284800208003e501c340801292a314005a080037100501880040802cad006060803008001b72f1c00809808003f102fd708034080032902aa688074080049dbb3280807008005fb10c620801e08093ef001e24801e080019945bfe88002038f3c008808000592637fc802a08008ad002c40810418a92800c00437c802d40822573000f9080b012fe5000121e5c0c000604340000d208003350d7e8482ca0803f0d0052b88106183c54000e0ca3600036062e8400120800529d3a630802299d65c0042080474b0025f8801212579c000c0e363400360494a000ea065064006609ba00001e02100c00c208000df080010101d8c102160bbe85500000480161a0a18001ed3cd0400140800053133b34804602e9c800320800397014f3c828228f6f002ec080f5d100025880500dd018002208011152bd0348062,
  0x8011a70018ec802808002651dfa9c808a080af27006168802c043ab0006c0801345000c08803a18822c007a023ff000520804ded01cfbc809c08001eb018b7c801a09566000180807e290036d0807e03fcc4001c0803a6300c83480a85c54f400d244c02800fc0819d6500033080b6080234501e5fc8238080011b2422d4827204e0d0019c10000b365d3a880480868e6d000048800c033b10001a0804ac3000fdc8072027a5800540803983018e30804808971690000a0800cbf5ac8006c8fedf0001e0807dad01686480b801b93c00240804b77000474802c02273c0046080001d1edf688006082376b00012c808a080010108005270100c9019407961003a80800565dbb200802a29c08400783e047c003c0800683bf20848034989f34004408008293e5c24800a3000003784740801e029d9c00540804e9101bf84803c080146f203f94818208bba00280080bd0d0001e08030,
  0x8007eb4f2bb080340239b80006080024100a35c801e08063e9013920802a080078b002ebc8066080136700138080fe582f74019e0b0924b0000088058081c1ef001c98804824f8b800e40800083b994c080ea8583e402ae0801bd100f7d0804608001af22fa4c800e080017508003f1026889002e04d814000258a5a8002808b514d000018803c0273c00062080317f0128a4801c0b391c00660829c99000528808627db4c01c608181ab000f608050080221b0239c0802a52943c01a2031db8001e08040b701679480060beda000300828d5d000900801403726800420800139028f0480345c59a4000e08091d9002050808a08005654da11c84366797100212080611300d5ac8036020840000a080103f00180c80260800035042f2080100801a871bb640808c086798002a0803e8700157c807c031f2c006e02ae0000a00b15400026564fac002e02b24800b6,
  0x800013aa061c80420893e71000018806608008710032dc825a1914f801ea080033d04203c82120813987000160802e4445dc00500d88cc004c0806f0d000aa4803008421f10000cc804e082afb50000f0800c08097b700d6c8809608001b724b16c806e08551000160803611027a5c807808010f100aac48072080007f31c9b08002080855d0085348054043cdc00726093e000a20a10b27000014807c0800515006abc80420800449046e608026080154900ebc48162096670001615c5dc000e083fdc90000388082177ccc000e080438b00ab888060109288036c048af002e208178c900245c80a6091bc0000c08081430091c8806c080129704c0508006036c0c002c0941e7500002c8016c9e6400036080026500d46480300802b8d06654c804202c6100050080080f06ba5080463800003910b0cc01e080279d000c488066d16334002c08068d10007dc80300821f6500010c80240863f610000348036,
  0x800373d8fb84803c0842abb0000a4803a23f910003211a0440046081638b00276080542a8298004208008053650c4803004b2c40302095312500001080fc077df800dc3b42a0003c031c6800120825d810008f4800608000c1080017b016ab9004e1c296c0020ca818400581f6fec001a7b698802f808d272d000018803c080020901a250802483b81800140800de701e6a0808a06b53401c20b6c98003c08004193b4dd080c0080161b001af08004129f1800020800a93117a9c801c080150b2061548006080091d04854081b8044d1001c8080279b012ac0802208071ef0006b4803208017d50013b880644ab650000608001bbb90fdc80120802bcd0193e08054080564d017fb8803c080694300090080380831b850000b0808408001910220d8807c08003c70460b080780808acb0029a0808c0a07d37000008800608009070074a4809a08d03df00001880140800b5d0a3ba08196080033509351c800c,
  0x5517e4000c0800c250330fc800e08003370148a0804804853000e40a7c18008e05f6f400a27de3c80084081bf9100036081b20806fd300dab4805e0adb80006c0801079035688801408019fd00a2808022081d891000f84801408236710006348064080044f080052f003edd00260800f0d004d00813e75b8f400b8a3539c03ce08805670000e8803c019900007008006d3006ea0807808070bb010770804e086c39d000114804808375670001a4800e01e9c800540200c00018080335b000bf0801e4c93cc009440455c0020064ed40046080245f006420805c0801c99002d5880dc08002e731c71081261408ec016a04c8b0004e1e505400b40872e3300011c82d409c894003e206e88003001ec380048088cf77000038804208044ab003f5c8198080058192f7a4803629543800be080051124ccfc80145f2d74000a069420000c08bddc70000188026,
  0x8006ad06f780806008d6c000c6080042d0397a480ec0bcf7400360800a49056210800611126c000a5f1c30003c225798003608009073a42d4800801fb1c0018081b00b0002b4802e08039e50004b08002080cc9b00034480b41495fc000a275e50000c126f480024086c6df0000f0806e0997dc019008000ef23cd3c820008599ab00010c835408020290014cc80a008001cf080061f00c805000e09e50470000108040080045d0150f0804e36cdec000c2e3dac00440807cdb00724c806c080025f01d0d480881e7aac005a0f9828003212aa2c011208004b10153f080c8080021d24700080c00800c11167d80801e080d199002ef48016080004706f378801e08005030477e480066db3f0000c0c316800080211a800ca0800a8b00d9bc814ad48c80021e3a15ac03be080003b10033880e40808369000c00800e08b19c001c0ef5ec0002072278000a,
  0x16c4d0001202bc14002608008f505908080100801e3d18e6a08024604b18000808062fb00044880160348b4003008078400188322cc000201f858002808001c90126a88018080352d05e8d8801ed04694000604c38000a4080d9330034b880540808d01005c50802e0814fef002de48014080050301538c800a0808c8001808001a508004bd013939009e0800815a58b24809408068ff00fda484280203ec00d0ad9bd402f608003fb8455288004065280003208002e3080059f00bfed014a13ca98001c08001f7053d90800e08018a718241c800429d59400020800d810033b880280802b6d000618803008236e10000d8802a421224002c080051b029fd480180f265400045cf604006209d2b0007202e1d4007c08002816d9e24805c080357d047b6c807208199910004288010b0fce8084608002950800595005afd00540794f400144984340016131c100018,
  0x801cc90d339480ac0812ea70005dc81762943e00030598c00002e080d8bf0001bc800608088a500af9880180427f80020080d7b30006688034536340002008118ed0009808058080669b0144f081ce0801d3500234c8456080067f6e0fb88032080074b0d1b94800a080006b08001cf05acf1002c080089b00275880460801d210007ec80b60800df3001040801c080003b471a3880b6080594b0012d4803c04199c002801d9ac006c080f6610060248014080a9a30007dc80161a6aa8002c42b15000a80801499008a80803c03e438003008022f7005f788012040354000c080015b0b831c80182f39a4021c065d6400400a7d9c000c0877c5f0000b4829c432c8c03720257b00102422f6c001608096fb0001e080080807f33001f10800c100b58001e080130702c54c803a0802149008058802a08013f90543e48036080492b004cc8809c0800089080073701f3b101080270c000444714e80064,
  0x892345000020807804a410007c01cb7801cea26c24001a14e718004e0805a0d0085e480f60800a810094a0803629f12c000c020fbc00180828ac900005c804e3e2430000c1c6e8800b807fcc8003206bb64003609dd68000a082455100006c809608000891b24a8802a155364001808007eb637d04800e0800b110134688094080016f1369b0809802a7400094087e7a9000078814008000f10a15b88604080001d086790800208e57c001e0ae6d000700800e2f0671d080300a24b0009e08506ab0001f4801808000df0b54e480400801615079584800e034e58002e1cb234002a0800151430e1880720802dc702c1e480240d076400440800dc728a20480f4080010d3a6a1c80560800cf7003850800a08025f701afdc801a0fee2801080805a95000cc8812c026120029a1fdaa4001008022a300120c80ea08130cf0014e8801808068c50005588032,
  0x802ce9034d8880f80800bfb452d38803680536c00941b9e040044080064735b2a4801c080909b00570c802408000670f84cc803c08004810b838c826608009e30132f88004080017b1f0800800cbfdbb8001408174eb000340802410001df011fa880300800d87001d78805208001b708001f302bd7d003e0801a7b01791880060800abd02d904821c01cba4007827451c01bc080066500847481c0080006107cfec81100300ec004c1c5aec000608012b50018a880360801faf00237c800e080657100058080ba04b784002a229d680034375030003c0800577534ee880b4080023b5b5570805c080ede3004ac88208080477101de68802c080fa430001308042080246b000cf480c40f6c0c004808001070372fc8050091f2400101ccefc000e3284d8009c0800cb523dd6082040803df3063c5881b40800cfb031a10801807470000123662040080093fa8100001480b208000711ddee8807802fbc80014,
  0x8001fd021f7880680807357009a188064080c75700363081f8040620048608166db0000b4800c758a0c006e0801163007ae0800c4a5e88001c0b45100002084a92100003480240810c1f000d0c8018080100f04e3148010a009ec003208000f1059290803c08032cb000b1880363da4f4005a080cd250001588060080a469001ce8801608cafc012808013af00dbf480280d93a4003812b624014e0801c4b0025e080383b1e30000a08057070077ac80b00800685019ab4805e080a8a90041408170080092b0025a0822e08034910013c480b4080146b1adfec805e08265c700006081b208005090054d4806608006f7013c908004c9fbe8000608008ef01f98c8036039690003008508ab00003080207083b00028aeec40001208000c5080033d04c58501b08adc14007408131dd0015a48034080076d0082ec809c043c2c00540804c5500da7c81f208008334e1038800e3f9014003c0804f190273ec81de,
  0x8001c1011534820205965800840800e8f001080801e21c084002c021cd4001008116b90014348008080655f006424804e0805bf301bee0800408009c7002b68801408001750429b080642c13a8001e08000a30514ec80120739c8003e327ca400600801ad502cbdc8018080881b000f74806404af7c0006083b891000438807808091c10018d880087859a80006080127d025e8c807e0808dd3000280807c0810e2b0020b8810a080008b01c35482160283a801de080363b00c5348152080017b08008bd00b3390012be376c002208009eb00288080020800edb012d1c80040ff2ac000c59379c001e0807b710001e08026080080f30b7ec80640800da3001d948020081141f00010480300805d790024ec800408001cf01c734802aaf86900074742b38000a0322bc004a95af8000120ce494009402493c00480223ec004222d4600078041d9001ee08004a306a71481f6,
  0x80294700068c839c08a4ae900004c806c08004270c2ca4802808002c51549ec8030080405d02015480840801ebb0079a48012080438b002f40801a250a3c007608001370127e08044bfc9f8000a0806b57001dc4803008027af0230ac80060800557006b8880500814f95000bd8800a0800d8b48407480080805ced02c83c801208014e7007850803a0801e8900555c801a08000a708001510325a9003a083248b00015c802a0805f7700774080ce08003011fed3480ca01c470009c0ac27801a0931cb80064037170003206a30400f408006c51abac48200080089f338f7481240a84d4021e15710000e4ae0d28000a07b5c400087ff88c002808003a900837c80020806e170104c0802e0a0dc400aa08042890003d08028080013908001d3083dc10060026a0000080800b5703ac70803408000471c8198804e0801d4100116480125e79280032c44cbc002808ff340008080041b0060bc81d808012d11f208485e4,
  0x3dc74001a0805e69000350801007dfd0001436fd8800f408006df01a700802003a84000344f14480014080052f005170801c08d2e5900007880320335cc005483b2d4009c0800827008ad480645258640002096128001c080026b1079d080200800427468cb0808807d16000e008ee1990000208708a210d000700237f00014088768003a08000972a39b480bc094200100001480468726700032080046909a20480221b9e58000e0831ddb0000bc8004083a2130000fc805a5cd7500074081d4050009f880042bb1200006053544007e080033706ba188012081db7900018c80127282b00054080075722e2e8803c080131904bb10802c0223480006083061d0001fc805a05d1a800944a3d30001a62cbb40066080094d0122f080661eef8c000a088049b00015080268d34340022081c0ab00138080380815da900073085b2,
  0x8003011b563480b6080ebfd001160826aa41c4402b20896bd50000c882a64c3cdc0004093cb4005a0800f5900162080bc08c668001608002f900a68c80f0080adcb00024c80060805135000510803c0808bff002e38802a08011a7005dfc8020080003b0f0274801204fba000161a6154003cbef47c002047d134004001a4fc000608034d304fb9080600800d790386d080020e6cfc000c3b2f1c001008062fb0017ac80900800a6700c9e480260805053000d888066080993d0020cc806a389118008401f62000080800cb300749080a805878000d80802dc5004eb0801008001a30aa9108054080035500a008807e0801c33031ca4807223eea800d8169e7805520846ab700006c818e3f2bb80004039c90009208018d7000ba480360c2e600004206b9800969b9e1400a4081e8b9000944800a08015490b00d0803832f2600034080c221005d48802a,
  0x3cc8f401e00801ad50082d482c00806a7b000ed4805408006496b7d64800608003fd007400801632d69c00021390900010080059900bbb080fc08028610c514880120a2d36500000c8050043504000a5b6aa000840800089100ba8800e08010f1066a9c806c899bcc0012080015d03674080520800af301862480bc0801fbb04ff9c80280242ac003259e570003c0800a93001bf880460cc7a400186d6b9c0164044c8c00ea08540bb0000e0809c08023bf0068d880705aabd8007ebbb7a4025a1b000802ac5dfb0000302cc0200076086def500003c808413650c005a080055d0a96688012080173300bff48026080a105000218801e08045130049b4802408002d702f84c80240d51c400b8c2940c002408012c1006a2c806610357800563bf0a400160801f9d0050a080181021500042080b417004a4c800c080e40b0034d48038081b89300016c80ac,
  0x839cb300054c802a125a000006080094d01190480480801e9500170480380bfb4c002a0a0be00094081e2050011b8809208000ad0800679022dfd0040080013d010044801a0e9320003008b9611000040801c03ee68002608020e700b8f4801809c574004ca6ce54002c083136900011c804608003d703597080300855b0d0002d082482e11e003241f2ff8005206df740014080bdd100044c8016080139f00882081880802f05008170818408020fb12e1a8813408780110000a08066080e2570025b4801008002f500764480243966e4002408001a31e47f48066080003b0ab1c8804203132c001a080926b0045a080d0106140003c0802b6902c418809c033570000c08000431eb928802602262400241c9c3c00c408001fd1f926c80300806c5b00c2f4800e08a0637000020802e020cac002c081584018602966002fa0808465000e6c800a0801763003378808a080010f0bf1248048,
  0x80014b030b4c821645b340001a08abf6500008c80c00800a4900955c80300802ec1000b5480ea03f358033401df7001320804a230069b480c00806c2b01193480200864a350000948006040c400034039c4800120bf004005402337c000e027a70007e08044a10085cc805a08005990ab4c0801806e0b0005a080028d057b54800c12f8a4007008119e1000a44802a09616cb000030804a031f6400280838a400b4081e33500008480200803259003aac807824cbec003402229c002a08002812b714880260275b4014808012fd0017ac8014abc3040076080312703ae18812608008bf001e2480a8080009d084c2485be08003fd046b90800809e140002408057d1001178803c080023b011900804e0801b31000be4802e080037300f4c88002082922b00033480484e5824004e0ade5800301873280006055d5400120382d8003a0804135000bf480c0,
  0x2bdadc00182e342c0010080008b4f7c1c800608005d5031a88800221b95400820999f0011a0ced540134080b393001cf4831e8083880198080465d0079788004080417b000720801208003970afdac800c1ae7f400080801fe105eb8c80040658bc001e03e07000240800301009fd8801208423e500009c80380810127001fac820208022e100c690819a04c6040022081ae03001728800875f878001e4c7f5c0012042f2800160d63bc001e09fba0004a9b3f3c001005ba7c00de21e910022491002800fc0800125123530800a226d1c0042080468b00196880ba080006102d96c804408091bb005b94814a080025f007b88802e7dcebc003e080337905cb7080340ac3f800080800a13046258805a77e8f400160803b810008588030036858006208b089f00005c807c19485c01aa054d68004a319eac0094,
  0x80040f005da88078082f7310000a8805608006d304131480104f80e400960654f0001e08007c9001dc4801e0807dfb0004388102092fd0700000c8050031ea400240404e400100792fc004408001b110102c800c0801ead000d8480288bc4dc0054080397902786480f61b85c8015690b88c003208008bd001be8800c0800d0f016840813c0ed288001e69fdd40320251f0c004608001cf6c2dc08014080de410029188018080109d0016d88058080653f015408801a080045d715f1c8046080a0db00058880180848533000498807a030064012a150a8002f4080d823002958800e0cbc2400420803ae5012e3880469feb140020080038b006bbc800c080047f5a262c803c086edc0010080715d000804800e0805999001120800c084481f0000e880240ca30000fca1d458007608004cf00b7848008034394006a0804c1b010758801ad7632401447c5d040294,
  0x800d01001ce0805a6c944400060215a000360801c2718776480f6061c6800020c803c00340802e8503006c800c080002b0800191bbac65000e0740f800520a869c00200800e2f0fe3d480880801d75005d5480867048e8004e03aafc000c080671f00455c803a0802c0f001a4080620806aa3000754802ea2af20006c138018002051282800cc1197d001180801b7307a7c080b40800ce53077e880b0529a480010082004d0000788032512ee400522bcc50005a080107b00398480260800e570dbfb0802813920000086254f0003647f4340034080080f01ce5480500802e19000904801e08016092e55c080580801f67055b3080320379f4004e22d7100112080700f00bae480b028227403dc0801b05185b5c8048080239501f2fc804a3c99b00054039b18002401cc40002e080092f5c50bc80540810999000114802608001f7642eb0804c,
  0x2faaac002810b4ec004e080a2070002d08014080013902eec880640800e2f021fc0805cd52d88008a0bd0740016083fe4b0001c8805c22d2f00012333bfc0088081561f0030e4804203106800240801a5109105080140971a800185a341800368424940016080634100b5e0810296d4f401f4a42b0401c2082b01f000590839a08000250800115082bcd0084c70c44006008047ed01950c80420805ae500111080380809953002bc0800c7c76180010080025f0101e88020080078d00ac58800a0801a69028b54800c088be29000024805c01b7b40006040ee800580804d330006a880240e21a000ce189a34002208001855a1800804a0804d65019d3c80a2091fc4d00002880dc0f8bb0004a0802ba50372ec811e0ccf60008c54cc9806f4085d9410001e08008080141b03113080247a751800180801d0903e90880400801f910b1e8880260802bf301d45c8016,
  0x4ff38000c07a310001e0800c0b002a9c80c0080042505bb0c81940320a40178080cf19002154802608071950006508006435c9400a208110b1000aa0830c0804ab10015b8801609381c0024080592100da648050087d9c00460804625030ee8802c0d9730000c080040f10a818802208045d902988c808402d564002c080011501c83480220c8d900020082b0db0005f081ea04617c000801eb7400e80828ac500030c840a0800dcd2033188010ae6258006e029b94003405855400240800e8f00488480360800ceb024e70818813a2600028080373f0021f080683a5d00000a08006d30b9cf480020801ddb00845880300803e2f001cd8800c507670006413873800780810f750003488062028844002e9024a800240800a67127050800208065b90022e480460800f0735ff40802a0800c6d5a5fc4809e16e07002ec080295d01f15881b6083dfab00024c8068,
  0x805e130095708362080015108002090492a501360805639000d80829008036bb01252082dc0400e8004608007610048fc8024080269f01b5c4803c417f0c00020d9c88003a0c945c00060803c35017ad8801e08003130062c4800e080b9ef0003808046080178d06684c803c080316100093c802cc1bf94002408003050265b4804208017c90050d88046080086900618c8006165e4000180803103001410801432555800d20802fe7064544800a080aa57000150800e080327b00962c80340800abd7c45d4804e08003d14c2f30801e08151c30000e48018200cdc0074035efc007c08048cd00980480ce08001250f1138837603d8fc001a0802e01001748802801dbc8003c080018d030fc08036080c0b50076a4803608021a1001458807208024a100f954804401d90c008e18c960011a08001850164dc80a8ad493c0014aed46c00121235900066183adc0010080900d00444c80920825579000080804c,
  0x3bc44800b00206a800420814ea300010480787027cc002a0804b6d0140e081a20801625003ad4825a08000830505188318080a4590004b88312a3e7c4002208000e3011970807e0929c3b00003c800c1273a4001a03038800220b2194009804597400060ed6e80004080014b66264080142a94a8005e15d40400200934cc001619f290003808001bb123d008004080148d001d58801e1cbdec002a0818569000a98803c080023300699080bc5642d8001c0803daf00fb4080202d7400012008002a50a7e4085f2043944004208005cb00517880063bf09400782c2fec0212080e159002548807208002a139afac802801f7f400140414640016080019108001b701bf31005090b9b000de080010d14075c801cc45d74000c0803659020dcc805a08001bb261b708012082e4350000b480201e2f8c002e080550d006cf080560c0b14009a,
  0x45d74c003c08017a5002274808a08938804d408000b308004cd03168100f005fee0002c12dd0800540692e00042dbab7400400812c53000e34807a080062b395588802408000c55226a0808a0805b490004ac81180800133b8f44c806e080023b14cec08004080395b000c788006131304003e0803e65026a70805a1818ac0078080221b0120ac801c08075fb00023480060813d1500064880cc15e8b0003827994000060b2714002221ed30002608013d905474c800601f58800ae121084007608073930002d08260080004f04d09083844692f8005408004430562a0800a080cee7008b14801e848d3000080802fc301310081980646f0002e0800e2f00240c80140803b5900859c802202cb980048464ad8000c080399b047160803c37e7080078207a08001208000df21cbf480320800083045d308052085314900036c802a0801145150bb88006080011b01647c8012,
  0xd265240030080016714550480acbb113c00900800ffb00af2c805c153754011a08211250002188174043e50037808037f101b160822e0811f7d001d2480280800dab01002c8018080326b004aac801e0347580012dab46400068daae80018080ac390033a880ba08bcbc004834c2cc002a02d7500008994e400022467cf40072080224b03c018803e0800463adaafc800a0408a800624b90a40078080246b0a3f64827c4790fc012a08cd1f5000018803c44c13000080800089070d00807883b210031e0675ec00603f920c000a87b70000540800f53004338800c0805e450012c08054096c95500001881f208001eb020b448060047ea4000e354cb80034080004708415080360802285001344801408013690169e48084028bf40036080010f08002f501be79006c370ab0006c08006bb0b61e880400806e930015a8800e01a33c0034,
  0x877b2500002881c208046c9026da48052081143d000810800c08003fb004e78800808bc54b0000688006194744000a08062ff00085880d40800071a425e080281549b000120f660c00180aefcc0006b77ef0001408022870cd748806a0800823007a7c8050081e24100190c80640800dcd145e8480180ac44c0002cae748001208019490021dc805e080112706faf8801a0802047002c3c803608002870ff90880dc080125f0049e0832c85f328051a0801ad714b914801808113db00027c800819df6c000a08011ab11bb008032080238f00d31c813e080004706e320800c46b3e80010080024b00d008804a0808ba90002b4801e04ddb8004e01c78c003a08004cf1dbba8801a082aa2d000bb48012080015107b730800608014a1059b9480160800419032d48804e08028db021dd480d802a5ac001a2bdc480040082bd870000d880244b5550000e08006f18bf3848072059d7000400858fe1000150807a,
  0x56bfac0016081b1630000f080de08015b50209dc801a082a0fb0000e08034086cd4900007880a4039cd000a60975cc050a020fd0002608006fd00658c804808039e5001144804e14dcf8002271904c001a7ee0600018072d90001c080042d01231880c60f8004019202c2680032081ad43000eec804e0800419a4fae880ae08003010cda6c800a08021410061c8803e8e70d400120838083000178801e5d64c4004608085090005d080d4255338001e07b04c001208002a1022a68802e08137e700027c800ecdcdb000343606d800e671143c00060df390009a0800709005b4480aa08000ef2518d8804c0803bc305b590802026bc70001608020ff004584803817ed14000408002e7197b7480380803feb0054c4803c0e56dc00760802f7500727880320808ef700686c805a085e3af000080805a024fec004212b4080370080003b08000432739d903f8,
  0x8011f517728c809c0800337080040700a31d00360802831000e4880b4080340f000b608034080007f0800097025b49005a0835f9b0000b480320a87a0000a081679300099c803e3abef001d418332802800800049080034705377900c208001cf07013c804608002330e01a882600828fb70000988042023c5c020a0805d3d00b680801e0831e5900006480160ee038002025c4c800540aa1d0000a0806e81000f6c805402a63c002a08010f3019c20801208003fd08573480240806a9100195c802410c6bc00302f7e4c000603e100000c080033500c64880082dae68002e080016161f8e480aad817a80568082db8d0000a8804208007374b638480f0080300d003144819e273798003208006d9002744802a080032979ae008046080006b92511cc03ed3e7d8000a6377dc005c0809851000b74801e0b8f300040b76b7000740801723005be88022077fac002c1cfec4004208000a30a29288096,
  0x80ae5900822880300256580052080111500dd048002171a30006643a1440024386a9401981062bc0024030b14002e080247f0ae588801808089110004988080508da80070080164501e5b8810404e910000a062ba400420802ecd0146b881620227c4034e03cac800c8080050900d5e8804808005bf01ed18801002ef98010a07d074005a29b970001e08036ad003f8c800a080062b0dffe080120800b1101428c803c0802ccf0083dc8116085fbb100002880280623b8002c6a5f10004ea920d4003a080003d08002230781e101080241b0003808014b7028fa0801e081756d00044c80364c02b8002408051710050508018080017b080026906db4100960808861004b74801207b3d000fa080095500485485e2080041b00e5c880e00cb008002a5849fc0082080097102cee080b0080025100ba40803a080042700504c80180716f400240800dc70e33ac8014,
  0x22a2c02a401cac4002c0833e4d00007c806a035aa800f6080e6750005dc80f802b2ac004602ceb00038080a8e5003a60802e172c4400b6041068000a08006fb00456c806201b080001608006c500ac7480120800035233f7080f001c8900212080020b158c5480366fc1400022080024100fc248002569168005408002e3082a90805808000e94b07e0810e087643b00005480800803109000974800a08000f171ddb0802a08093110021b481ce08026d50c150081c208a4e13000054806e08027e30025608006290644001803775c003008052130059fc8078080116300886480ac575f6400c6080025f11e470802002f93000120800c9500365c800c1df44c015c0805e1300190482fe457500003e03208c00227328400032204b9c001c08117d1004284800208170ab0000e080220806f1f0018548090080010700de54806208000c1079888810c08096fd001aa080d4,
  0x3a1b4c032e4912980006080188f00153c800608005d500a9b08008709240009a08020e30015b480320800c6d00c80880100800aed002298803803f69800606ba9b8005e0800029080003d5db7850014080521b000454800a0803eef056a60801802f070002c52b2680010073ff8000e03a4b4000a6a525800120808f6500558c803c02de4c0018081a6ab000c3c804e042d2000500800829340000800601bc9400100800cb90a5aec803c080644f0251f482d6080059f00591082a008006fd0133b08008a375a0005808000a303e970802c02cd3800480edda801361bd434003208002dd006008801c0800119037740802608002e30a7c2482b6209e98003808001b1016af880160800971006da4801a08006830119d8808e0800c898b338c8008076424008407e8240046080106903c25880087ebf98000608659c900005c802e080001f0800295230a01005008000493f8360817a,
  0x801ae3002de4801a05ced800185cdc98002201a37c0012081d9c30005a0803609588af000024801e0803f5f023688801425a650003c683678001208001af42ace48016080079d01c4288012035fc400a80517d402de0800337005b88851c4654a0006a08000bf12eb44805013429c00be08000fb026a3080680800265030620802e0e0154001e0800b2d4835b8801e192ffc00846b41bc000e3955d8005408009ef007f408022080a0df00c71480140806c5b008c44801004233c000c02349c000e0800301007c008060115940005209a6740006046c5000b40264d80036094a0a3000024800c0800829002514800ed30d480028d093380054146d30000808005bf3f9080801c10a5f8005402892000fc08029a7091b48804e08005ad0030e4803e021dd00004080416b0005588042080a075000a5c82de4153d80402,
  0x81e34f0000d88002080008b08001390249650058089aa3900002480420eb53000920607ac000c0e73f400880d6be4002a4456b0001e0c52ec003c080033b00576c80fe080107b162040806008000bf080015b22330100b80825c2b00009080500806629001070809a20b92c00380332440010108f24003e02ce3000ee080010706f054805a034260001e08a322900003c8026080015d588728816c087840002a6f3b04006808035bf0738bc83ea605b58000408165470000c083c850d050000cace118003a08000670b2bfc804e080018d017958808a0808c5300a0a4800208020b101f090803601a47c00060800dd30032c8801808005030218988004080033d0554408006080061101479c804e01a7d8003e08002650099dc80960800493029930805a08f3b4007c08015c5003ef4803c0800199068c64806612c000001808003350117908030080b705000210803c0800095080033b06dea90006,
  0x800a3d00165480120801f4b001bc8802808002ef0717a8800208001010563fc8054391c7c007c080f67900084c80a2080bfe10029a080080265d0000c0807063001048802204c35c00c20806f11000c108034039d68003285c45c002401c0fc0022108b8800ce08034630029a482c405c7a4005e0481c8051e080161901682c800a282ee800620800679032884800a0800407049890800e080150509f9dc80047b50dc000e080016700ead0806a080514700626480360800db70ef370800c080022d0264488014080096b006f10815408007ed0bad68802c08008e117a470803c08076c30022b8804808001cf080045501ec59002808003a11621c880d20809aff000744801e036768001808029d5014a18808c048d1002ca080112d0170ec802208082430068e88050080359b02570880104a7bb80006107e5c00064abaa0002c08088430114f88144080089f01bb80843e0803afd001da480040803c5b0122f4805a,
  0x15e9b80026080726700031c802a7d5c4800a808004fd17019881aa1c21dc00520800b470a5a50805c08002e70181e880460809ebd00276c800808008233e02c480224930f8000e0801d3f0086e4827c085fbcf000044843e08005ab119a68800408001c90088808050081b29f000160803a9bd6e4007e0a6890002a3bec8c003002b3bc001e0800dab010c8080602886c0006c0806b87020da8801e0835dfb000204808c0c48a390000048012080a56d0007308066108b6c0058080007104c98c805a0802ea3000b40800c098652f000018800608003fb0f58ec8024080017f080019900c30d004e080122b001b188002080977f000284802236f450003641b5e4006e0803b9b002cc8801008036f7004a5880500908341000038802808000bf0800647017f5900240800d130015f0806c2ca9a8006e471b2c00d001abbc004408c63cd000034838e080047f0062b881ec08002c5688f80803c08323270000788020080560b01bf988066,
  0x800f0d01b510806c0800907005a48800831841800a06394f800e4080075700ccc080387a5bb0004c08027e30007f88020dadfc800e806328803f612a86c009206c84800240803d33014c30801810ca6000300397c0003041e6a0001e084184004005520c008a081d9f500009082c42f9568000c080189b1e99f081160800c9500346c802a185cf00094083e6a100016880120733bc007408028d90233bc801e080021d0800373009701001840b1f000d63cc8340012080156b039300853402d1c800080eee58003c0801ec5010bd0802208025e100096c803202090800180af3780016080ca9d0056f480800290fc002a1ce3c80078034c8800c001d1f8002408017d518cd0080060800b9b02db44802201bb100002242f84000c163d9c003a080009701e5a0808c0811545001fb88082c92fac0036,
  0x3eb2c002449203c0224080062b0a0804801008002830072cc803c0589ec00120bedd00048082c071000480807401c95800d608054fd00dcbc828e08e093f000030848003ea300036085fc930001ec800808012fd000d4c801c26c2bc00080889e870000448016080008b04aa60804a01d654000608000ef01e8c0803a08006df1741ec800e40cc10002402d26800600800c41003c08800608002ef006c348054081d651000274800a02ade0001a08020ab001504805234fb18005c019ab000245f5208001e04f27c005a420fb80094091e9db00003081465b6574014a5c8f1001c0655a700122082e84f00021480061add0000400800095080015b121681003808001b71264d0c1180800ec30118e080ce32c05c0018084dcdb0000f4802ab19a400034142cc8002608001c90e59fc801630c8a0003808054c501933081060819e8900012c81da,
  0x800283006d4480ea0801acf024a2082a643920c00b40819a270001a48482038cf80088080049d8d0a68800c0808233000fc0801a08075d900e21c80104197240050080022d01117480b20b1768008a02ebe400140800f470024048012081ce05000ab880540800089145e208034086fd2b000048803c080001f080013d0ca20100142189a80054080047f00e9f0803c1623b800343d27500008080009708000a3088641007c080def50031f8805a01fecc007a08000710267208114b007e800b86974e800bc61d8f007440818d73000b488016083386900072c8030031ecc001e08009f7005ac080b01191a0000408000bf080034701c849001a03c494007e5510c8001c081ab2d0009308044080020b111f98800430bbe000080801c3301519080760804dfb0017ac802626dc280028080059501f938805408030bf026d60802a09aee4000e0807bfd00eef0800a08012d100d6bc803c087fabf00009c8024,
  0x8003ad1caa0c803c08480230001a48018034efc00183271ec005c324f7401600800779043c5c80de080075513af5880ce08ea84500001480040807ced0045e48122080016f035300833c080199900347880e4080026b00e240817a08010513c813480167e68a000120800aab05c784807408018b3002fa48006084c20d000208801c0805e0d0005d080180226e0009808005c90c3310801c08060850224888048080045d25c4b88074080244d00064082ce08001d3055b3c809061b12c016a080264b003f5080180800d13005f808016080c6f100030c80180817015001ecc80180802983001aac8036080259d017988805c043d9001785182e0000c083727f0001f8800664a8ec00f608153e5000bd081d038f7d0000c0800419025cd8802a0802ec10089ec8010ae1e6c00500ecbf40004081499900147c800c115494002c080891b0032fc80780b080400540d83ac005808000d3086394804a08007450058f0805e,
  0x22f3401ce02e0900232080079f17fea4809e1199f0007c2824380012080c0bb00015c809601b708002606c4e4009a085d8800780803923036258804208000ad05abf4800215c67000824862f400380804c99010154804208015c12697988058080008907bdf8802610b09401060802fcf06ee5080ba080f1750003cc8054080035b608e2c803208008bf01c0d0800a2735f4000c02511c006e088693f00008880100801d750008e8803208029ab000794803c080998500035c821c093ed7300001483060801237072418812c34cfd000280801c8d000de0805428ed980054a36e30018209746c003c0800bfb0022dc802e0d3b78000e02d8cc0106578370000c6efda800380800dc968c7c8802e08000e507ae1480a4081f9ed00047c802252ce60001a080121f000d548024087a940060ac9cfc0022080146b003ae080782cb470007e,
  0x83b465000108802608047a500b57c80040800287008c4c808c0809c2b000404815a080d1770005288288d28ec801b8067798009008121430005d8804c080f463000c00801a080310309b464804210000294935b8800a0802185000924802a080ae6b00042080960971f0700000c804408005cf8debf480b8082918b00051c8012080052f8c6b98801a22f5d4009a0800c6d117a50801e4f80fc000c082aa810000fc80a40803b1b009e2480f6080230300a7388046080332b00162c8030024bdc00020816949000128809a08101ed002b74812e08018c110448880e40802851004c60809a0801b4100720c815606e880013203186c000c080156b12566480020800dfd15ee0080d2d6fa8c00060800d4f0023f080281e3c0000a2084a2c000c081ab4f0009cc801240c380012808001990132508046080010f0ed1ec8230080102b001ce4801e08003e509d0d881aa08006d9031774801027cc840014085ffc500006480226353e8000e,
  0x808735011fa880ac0802a010029d0802a027d2c010a2000005c22b088028042888002c0801163047f00802805ac90001208005651b363c800604728000020808c3b0002bc800c08045610007b48064039da4040e3d15800020080031300b9c080ba3ad494002e0800b650305108038032500000c0809d5b003268808a6998e400221e795000260224740058080425300837c8018080015100cb04825808086b7011e8c81c20808bd900c93080080801b23001c608094446e98003e0800cf100d3b4802e0805cdd009660805c080ea710001b8802a0c05133000004805a0216e000122a4504000a080103f05890880f20307cc000a1ffb9000020fa93c003a01b1c8001208076df000f3c803e081160300389880240291700046260004001a0800e21030130804008000c7042e708110383c9000cc0fe4b8016e0800fd900319c8046297750000c,
  0xc4388400181e24b4001e0800df300982880260813c93003b9c80b878b9ac01340f46940048080010f00dc54801070ddfc00200806191000a6c800ab2ccb000500800265010eb081ccd048f8007e0801a3f08720484ec080016704d2bc80542bc28400020db27800183c8d280004080031d01dac0806c0800dfd0090d8800e93373400cc08003b301e314803408012cd0762b480f8503f2c0046080317f020b50800e08005fb005c5c801608009ef102798800664d19c0068085d4401780802e3707d0dc81525ba0a8000c043a80000a0c579c001408474d9000064805a0da6b000ae1c1914004210513000fa99f9e4002a080025708003b302d97900240805c3900042080b008001bb00a7c0805a046a5c01aea2aef0006810b320000a03b78400d4080116900466480ae0800d210020c8827a3383ac0038081c7d1000364807e,
  0x80bd71000258804408941210000d080a22f2de4001e08008dd3cf370805e080187700f594814a04de2002e40811237000248807c080009506e160800208002cf0b0c84803a0df03800f00830bb100046880600801f4b01fc6882840ed380004c0800773003438805602fc740030a7a40c0180529864004e0849ba7000140801e080a673006e1480a0679fbc00303f3e4c0018080a9fd00453c802a0813c750002a0800e276de40036081d59f000238802429b4f000060687dc0058080f20f00150c804e0800edb003408813a0ad1ac0064080ab9d00b4fc806c08406a30002f4801a06647003ea03990401d8ae03cc0042d04c28000e71236c0016080275300306080180805afd001d708056080da5f003e5c80a80800f6b00b9ec804c01ef9c011aacfd28007806dc68001407e8b000c6083b2df0001348060d1d244002408002f501bfbc801c,
  0xb7185c00847c72fc00cc3308cc02d006634c000410df1c001808009eb01952480242ce6d40036080804b0002888024045540000209e1823000014804047f66400420e17f8000c08030550007e08030080a6e70030c080323b2cfc000408021dd07f05c804409ee54013e286a90001c17cc88002408077e900057080361a96dc0078080004908000df711955007218735000921d3ffc03ea042ec8003a080100f3f59ac801808058c1000fe4805a23574000240b9fe80024082c635000750801a01b7c4007002a3e40002080db4300789880c408000b50800101039f31003e1f9b9402d6080629f024908804c0800d87002550803c08002390186a88012c285fc002ad13fa0001204893c00060802e570092108018618180001e08d4bc007e0800443165d08800c172410002c8e5ef8000a080410b000d748006,
  0x80020908007cf008fa5003a0800e95014bb080de0a257c017001e124003002024c006c11539400100800337010524801408512bd00019c802e08005810ad4a880849be5f0001a08017ff00511c8006080dbad0001108082081f1590016a480e00801d39001e4c83227fd7a802e405c800002807d19000260814ced0004cc80960809f6d000c98800a1e1ddc006608002a50eb1b8800c04d0400008080001d1dc5908064080035f0237a8800e080035900adcc812a02e1b80014080112d00fe90804c11b1e80020087fdef000028801603b69400660800de74b600080060d4454000e09f1fed0000088072080018508003f10164fd002808011150ca5b4805c08000d302bc64800a7db9c8007a06a2a400a09b0f3400120acf80005008003350800821006861005e08a35a3000084804408004c1018e1480ee0844c890003c080f810e850042012bed000100800167d2f2d0804a0800f95002fec8054,
  0x803afd002aa0800a07e62400360800871003ea0807454c9e80084050c3000040809031002268800608002ab00a10480200fc59c00be080f2b1003c60830c080064101843880200800fa7016bc88064043c80002c080637f0055b8801808011150099c880ca0803a510424748038516a6c00be0bc778004a080093500454480400800e75002a3c805416266c0056080003d080030504e8f100043293e8015611f0f4001808017a50031bc80060802aeb03b1608086080006102ab7480d208006bb10a9b0818601d48c0088031c5c001a080157f002c6080760217ec005c0801c3d0037dc803609161cb00001080cc03a46802c2080a301001c14802c0820f4d0000ac827a0801159002b388002081f0e700010c80780801a6b005a5c801094a304005450943c00440fd7e4002808d2c40096021c48000809b61800221e94440050080e4c70044ec80404445340038,
  0x808f990006d4800a0800b8d0071a0800604a06400fc0800f3102c7cc801e3fbe200084080decd000198803e2ba89c0024022b640082080002b080016f0b42d1001208000ef01f08c800608005d55bc4a0801a080018d08004a9010d25001e0804a810050508012163da40052080001d197e68800c08017b900bd30800c294e580038080e1310001b8800408006b9066b40802c0bfdc800be0819bdd0003b480327f94a800220a0314002608012d102ae1880761151c4000c027eac001808005090df5b480500891b2b00002c800a069b70002c01ad6800100571f8003c0b78a000140819ecb0001a8807c08016b5007200803c0287b800ba0808e1500117c814a080033502f280821205f4dc047808198bf00009c803604d400003202b81c002a0add8a7000008812c0801079018890801c0e1048003008006f701ee88806c08008dd07fc80801408001df007cb8802402fdd00018,
  0x8002bd056da8806608011630dd37c80360503d0013202c94c000e0826f000046cc558002683d394008e86cbe00008080058f0075d08078080e2bb001ea080ae09154c03e808d1657000024804e064ff8007419e4f000e840542003a40800fef001da880100800a8503a4888020346778002a08006531deb8c802a08006d9275f5080283b43c000366e3b1400b408362ff00014480480d8414000225a7c80010080637100109880500800aed0023a8801e082b591000a94801608012bf068b50800e13e814004e01a578000a85e4ec006c080033b005ab4800e0374500018080004908003ad04334100c4080112d2019d880603599b800023c7c04005a3842c0003c01c8e800580800b5107b31880501963d8004e0e6b24034e08003fb06ed4083ba1eb7ec01cc3e652c000e032c7800520823b79000f6c8080,
  0x30bf4c007208000710274088068080160900329880c4b370c0006208091f900667480b40827d390000a48136057d3801aa0213b4005c080038f015be4803c0b2084001e080122300278880a847b1a800a6080d489000d2c80ba02587800c608000252ca74482000800557406b7c80040801f990095f48038080011500f8d4803408001b700cfcc80020b5aa8000608d35d300001480b20487980056044f54002827d71c00380835e3100008c80180802683000b9c802408d02a1000014802a113d400010c2166000068517e4003c04137c002408013af005604807a593020003014ac80059a03205c022c08004e10507e481380ec6dc0050080592100197c800a31f1d000200eb9f0000a08002830cc0e4805608001a32951308030080115919ed9080062d0dcc0010080179b00b5a4805a08026ad0d35908044080bd4f006968800a311c4c0036,
  0x8002dd0313c0802e0802a8b0528b4816a08013af03cfd080700849c6f0000308014064be8007c080006d3422108024656d1800300804f87002988805c026ff0001001bb7000020805411006f74806428293c00b42d4314001a08077b30003c880ac080011b0800241017071045008016d904011081d057b23000040ddd480014098b7f5000020800c080021d008f18805e080011b02118c80320806e7b000ab88018a97e4800a00814e61000138811606e924002808001011ca64c8032b630780022082411f00054c810e08036ad0006d8803c08008f51f5780800811da90001e0803ebd05abec81420d56f000c8c075200166080060d002e4480c6080037743d5c88350080615500897880060c5318b000004803c083316f00054480d00800c9d0039fc801a0ed5b0005402f1f800109db2b800020823f6f000c44807808016d3000c9480fa080004308001391bed61004e080aa95009cb4807463355c0010,
  0xe57800010083220005008011a1001040800c08019cf0026a8803c080332f000a108010164fd000020800c6103b27c801e0807939000d7080340800067080032b0257e900080802d1f00a6b880180800959001e388042050924004608033d303f6d8800201af74000608010e70363888072080ef6b00025c82a608007db303ba8826a082a21100010c80a2183bc0017a08037df03c68c803608e31e5000020800c0a4f08004029eea800020803b2d029824801602c95800300806f11009b28803c062340007211ac0c00d8080008b0685ec81921ed608007e0801f4b00786c80060e640000140800e5d001f288040080c9190005b88018600c78002008080c9013a6880580a0368009c549f0000f61795ec0500037cac0036080c83f0007d8803408006cd02454080320800935004f4c805e0800dc70732608026b5b0ac006c08015cd0a28148096ab437000660803b9f00187c80a2,
  0x800ac10dffd880400a03f800140e626000060386cc004008008a55653d4800818390400040801e8f00080480aa08006b9201c9880d608066b501893c8056832eb000a608039a100b00480f8080017b08002230180a50324058c54012008001f301129c80340838ce90003e48002080016f080026b031521002208019b10da9dc8006391d100024080189d03bda8827808069bb00bde880060820a4f000b5c8022a5208801884584f800105e25b8002a0800b3f00c9b48006151fc8003202e304002e0e4768000ec67d6c005e0800f5b05b9e0809c45322803b60455e40286083dde9000150806008010930015908014080152500b3388040082eb6d000108805a0261b4001a08334d30000a08016cc7314001410000495e2574803c19570c01c00800409007cec80a208017330c9b70805a028d04000808005bf06787c808a080016f1e1f48803c080045501154080340ff348002c,
  0x8032e904957080b408688870000288012082694100068c800a065bb0000c0f99480030912a68000608003291e1104801a886f5800160801db709bed480c008013eb0152f480d208657130000a8808c081fddb001730801c0dd868059405271002d0080035f7fd910800c081196b00022880020800107080049d00f8ed0024080046900cae480120802ccf033848800c08017b30122508012080546d0006348082080056500ac38800201a46400ac6718d4001a0809b8d00c1288010080652f016fc88008080025108003ad00c81900121302a40034080026500b2bc804e080071f003fc080140801a2301ec088034080016104e2108014083a58f000068800614ef1c000601e7f0010c080227f00445880b4100006539d6b080c85645e0019264e3dc023e08000ef2f31c08278035cf00166080103f095a3c803c0800eb901b1bc802a0800d0f082de8803e6ea9d4001c046884000c09137400060800c9d6e8da0808c,
  0x1659d400165327a00072080017532fa6c81b008031c701dc04804e08001c90c804081fe0801dd700c99c83180802af1000ce480480818833001d348020083310700007c802439790c0028344bbc002a08055f30184f880aa03430c0006032918004816dc080054080c1090079c0805a5e222c002e855cf00008780b60001e1cd1dc009a4830300056872174000407c554012205eec800fa08114c500015c809c080022304074c8042082225f000288808608d85c00280a91ac000208013bb154258803004df78016e283a2c019867781c0526081ddeb0017708008357760000608000b507228c8042225650001c027c48000e8a8314001608008152a3d508038080142f0254e0800a02513400cc093fcd300000c803008009c7002244804e0816375000ac8804e043ee400140800d1300183480821bcdb00020,
  0x6e9c7c01700cbd4c059808000d308001190689ad01b20690b8002e080020b1c2294805a0802b69010d8880485569680008082a7a9000848801e08013d506836c800408006c5177bac806205de50000c08003f101e038805e0800d210330e480240800fb53a2ffc804e04474800120804b0d01df4c800c08456d900006c810e100000d080007fafd7c1003c21616800b00a0e1ff000008802401c820003c0f33f8005e38720400141dd53c009a080136d025f508014080006518587882885bc0480160082c11100028883a80866c370001f881100895117000028801208000f10f2474803408016cf008a84805c080016708001990242b500580800257052a94800e080017f0100a88018080560f0004288018065948005a46e904007e07cd98003c07d090002208014210dcbfc8032126488000a081ad5f00057c8096221dd8001e0800581015b7c801a0aa01800286910f8000608062a50233c48008,
  0x73fb80078080032b0176488046034464002a080103f002178806c08000c72707208056021fa4001008038c5000a2c80ba08000d308000fb4e55210030080ae59000180805a44fcc40024025b9c005a085c4e9000030807e08006a30066e4807a0726e000280742b000026ae22c001201e6f800100c6d08002a080139f064c448014036cf40070164dfc0078080127d0187ec8116080235300677081a80825b9b000d8080909298e0045268b25c012608053fb00f8b080780800959161f80802809322cb0000308018080064963750080620800fa302344c801c5f5674000cb5d40c0032080366b00219880ae0a89a4002460c854009a0830a79000450800e77614c0010c7ea8c0012068490002008005cb00961080300800377181c90804c0854805000288803e092242300001480160800dd5004e9080840800bf5005f58806c080009d0d6d70801208263b90000b48078,
  0x4b79ac001c094614005c080047f0120dc802207ae98000e36a604006a0800e3b2332f880060907d400360834ad7000060814a082344300015c819e080243d0058b08026080016701a39c8040019e84002c0807ce5005c2480be10000b30333308036082589d000954807a082640b000070802810fc80001a24b9a400a808b7973000074802a080155f001f188136080115f0a0e9c8044080052f004a148112abe6700110772150014a0ba40400460415b000ce0805bb1019ab480ee08000c12bf218800e080156b000c5c81140237ac0066080742d01a5188034080446f0244e08050082a9470002c080a0090180006008039eb03d7408006080c5090020dc801e08002a16c9a68801e0801d71000fcc80a40804a6b00061c8052c8d93000e6080083f907edc817402f144044403fa64012a080b1d30072c0812e080033b0137fc801c0802ae300081c8002080082100b788802208024d90025a4800e,
  0xb614800020bc004f00000480ca08077b9003d20800e082a4510000a48052288a2000540806a0700037880066154a4005c08002e704627c80060198c800240800dff0093a08058108b70001a08cbfa100002c801e08054610003808060080051b3211408060cd5500002a0ac19c01365007c00002083e1ef0001dc82168f6ed0028c0800427027b2882482feb980178035e08001808016eb26f8f8801e08bb86b0000248054080004f080006b05dcfd00aa03a2b0005e0800101016c8c80121ede30006208016391b51f4804604aca00050020b40002a080033b06ca84800a080020908002cf02c8f900300800fef008568809c6315c000303e92e0008c50ced80010680c2800200800eef0011a8801608014bd19ce9c80260800373007a30809002ccb000060809145000b2c81ea0807c6700267080da18c524016203ff88044a177b2c000a0a6b30004a,
  0x80dd890006348048080181d0009bc80041c062c001a080283f007978806a0800ad90014648018080b61b000a5c801817c55c001e1c4ad8001a08049df00905c80104ce74403020590b0043608000ad080014b029575001a0807d3f004b1080b80800059031c80801e820e6c0014083c40900013c80360816145001750801e0801127001484801c08000d304cdc4802c21bfa4004c08229810010a48116089bc8100002080100750000092080108700616c8090316a2c001034c3bc005c083fd3f0000448052037a40005408ba49f000018802c1beec00010a417e00002311dd4007091554c000c04e66c00c20801f750015a0800c0800133075f588034080671f01bea080c8081556b002c5080480800377258e0080f40800a577c9d2882580801c8b1719d88464025fa000ee083ae4d00003c804a08003cb1195d080220803401001d7c8054080fda90005ac801a08c4d0000408064a301c7e880a8,
  0x26f3280024191340008a0bff4c00aa042e4800d230f6040166932178004803a398059c0800a1f445ba0804608179b900171c802008001af03f32c801884d4d4000a08c2d6b000090803208008e103423480220800281027828805a83fc7c002c080b2b7003314802a06aa08001e080214100f914805e0802afb017eb0801e51ad1c001402b7fc00ba04bea8003c866a40003a08038e300138c80560804b1300b0208064080135726cf88800c0c86400062052c940022047e38007aa9d71c005a0804a03030f508010080207d01c4d081c4080a897000178824c903530044e8f4cb4001408009710131d48102036c68001c0801d7b053010800c0802f4d002d788014080010d0163f08004080141b18bce8806e080012511c5b4805e08001eb08002f50124b1001a04b2d4001e2d8a80000a218e5c00120305b801fa0409940018,
  0x70f38005c12f680032e0585240272084eb2f00004081120802b8d00447c81be0812fa3000220801002f580002a0806b570055ec8062d984880028080031d0061f8801e11e7340032080214f053bd8805a08009e30cf2ec80220827c9d000d8080088248f00042080046940713480a6080ee1900516080a87829100014372758000a0866bc300009c80500800bcb0713d48024031cb40004080db4300543c80420202e000060800971049224804a5ddd00002a03c94c000a0803277028578803e26505400480811327001924807608008270064208030080ac5b0003c08260080037300c280865808bcb000200876f13000070809c08021b3071b88802a0805437005644806c6bf2c400de40d630004c07d5080042080c00500015c80240800edb000f3c803608005f301422080060803a150007bc800804bbd4002408003a105093c80240801159006964802209a8900054,
  0x80904f009f80803c08060f50046488138080005908000e5049679001c33ea60001a0821f470000ac806008000ef08002ab01d5e5002404a8e400284eda7c000208000e908001d319efd100100800d69784f5080840800cb30c253880724a47d40030226194002a1b62d000249faa88000ca35210000c60b538000608011471a2d7c80960800305104fa0803c080606b000258807203f84c005608000df08001af01c139002232fbec004e080b2d300031881e80f98f8057010e33801560778cc000a080030106d518800e08005fb1d28dc8004080d0ab000534804e080080f007008802008280d300018880a808002930070a880e4086350007007c0b0007808006830054608002b3b8ec000a8f6bf80012bb5ef4001203e6400002080066503cd0c804e0800b8d02912080040493080042080007f080008980cd9d0056081e04900015880043f13200032080265300d954800606a250001c,
  0x2eea000520803ad50073bc82100804735029d2480c60800fa705493081fe04acc4002a0bdd80002038d1c0001c0802eb1021b88801287cfcc000c081d80f0007bc80080220b4000608003b9058870803c2a6c580024080009708000c5cb1831003008000c1080038f032391003c08134ff0011c8800c31ba00002a583bdc002808046b100c00c80ba080834100b62880a4100020903752085ec0c4a5801be084063900050c804e4787b001480800ab50d0f2080f008008ad04bb40802617b7fc00340800af136e8a4804a03e2e80012080025900a28c803408029470006fc80120807051000468800c714db000080b98a000160800ddb55b3548032301430000a0804cf3006f24802c094d50300003480100807835000e1c806c08009a3011b8c804e0800dff009510806c0801ac9084078801a15c4b40012080e1cb0002e0806404d0b8009208021b50161e4807208138950004f084980810f75004ee08270,
  0xa4765c004c08003591dae1c807e0800a8114b938803808002952e84e88034aab260000cc30b58000608096fd000a8c803e0d0640000607dffc0070056b440002081bcf5000110801619cd34007408001c114468c800c1d70440006080019109876880280800283142ae88024042600005408509f300013880240800139080033700bcd10008080240b0007008378057490002825b0c000bc492788016ecab754031e080124100199080d8b0ac80005a08075890027a4802e080006d0551108042086393500021c80180a293b700000c801208b1f61000018804206ed24004a35668000480800779126eb080101412700030b1d8f000140803d8503aca8802e08051f502111480386a1404003a33c6a8004808360d900007880181085b80074080139f3aa7a080d0898ec0001e0acd41900000c822a080276b00697080ba082afb300005c81ba08003d70697088014,
  0x8009851c1b50817c2eb418005227bafc004208136bd00027080060ef364003008005e7002bec802a4746f00014a6dbb80018033d7800ae099b8c001e05c180002a438f5c00a60800fef003a2080a20d593c000808627c001208022e5000ba88022080d2a30006fc8012234600011a052d7c0396081bd310001e0800208176e300208c800c0411ec004e2948d800480a73d21000008802408060e900299080660fd01c008408001072e549c813638679000a8b0b68000600801c2716d940805c0801bd1002c3880528924dc00ec090884002208012790b1df8804e080015b633d14804a2b63b8006c08101bf001340804804c690015c080263f00fbc8801c4b294000d416ee380052080f787000444807e080006b03e8c88020061088009c117d0000164d0d3c0014080e90b0011e4829e6f6b7002d2,
  0x802c7708baa08050080290306dc00801005bfe00002080159b11b52c802e08000c7041e80807414c218000408005990133b08018080004708004a903cde1006208124970031c480660316d001740202e805e230e0bc0070080c65900084c801a3f617000064f021c000608016070041c881362c33dc00260800a81005240804c2b0f680044080abc1000160801c0835cad0001688018112ed8003c081d9450000c080180806421011f70805408013d5003288802609ae5c00220800527080bc880540800de50044d0806008001990543f08006080abaf0038f480300d42a4009c4160ac007e08007c3042090807a0822a87000464803a01ee8806b00800c110022a880460867c01000234800208000ef08002f505238900300316880016080ab010003b480860812f79003820801008021590039c0804a7d078c00060803325086c60804c0d969800080803e1d001e0880540800dcd12767080340801e490028f8818c,
  0x7b0dc000608004ff012a108006069adc001223f4e000100800409006f0080562a2614005e09a9c8017a080dd150008f48330576c0c000e50c6f80066026914019003c9fc009c07650c0020080e2d3000574802409194a300002c803608082cf001c1080c699122c0016089e9800d80800c2f0cb448805611cb8400120810d1b000aa8801209c70c00ee089556d0000a881c202fa24002c303e74004e41c9e0001202423c00040808cab001d048102154410004a019c7c001e2029a00046080bd670055448062abba100348027680031e03956c002a03d5b000101ce3300084028c08003209ae34004e06e2e800a047293800c00800089038298801e0849cc008c06d3e400520800a3d034c5080440261380004080002b067c80806008006d313f7408090,
  0x230f3c0016080071303cc90800c081fe3d000d08804445b3300012080e70d000c9480520804ea103c588801288647c0008080185508bba480060c738800643cdc80003808007090516d0805e080ce2100024c8038071c8c0084297b2c0096a939d00280085d700368d14da0013235942c008403d7ec01b60820d010003e88082080006b080011909e0350014080049d0bb2ec80162a5a9000021eb8b400100802d4900abcc801e0801525001b30805c583558000c0832909000080804608001cd08003370267cd00060802077001e788036071f9400122bbb88003e0801d690008b480be080560f01dca080cc03bd78027805eee800ea08008e901e82c802e08089f5000e8880320800b290036c480e831c3a400c6080a2c5008e088138079d28004ed7f15403600808639005cdc80186bc7e400323271a80028080026b3ba4c88038082543f0003688036,
  0x80002b0800137275b01028e03982c00a018fa14008a0803acd0027308062080021d00b28480285e2c84002608b26bb0000b0806601ef1401bc18d75c00060b99600022083fb0900006c8018080062311742c80060800a31004620806880acd00006170a9400102d3e1c001e080014b0800265048cd9002a1eb8d4003c0800a9305eb848006081882700021080240298f8002c6c1db0002e1889ac004e19399800085978d8001c0851ba100003080600819787000cf0803008a2d0006608008cb05d18c80ea0233d00018080004708000970f5e8106ec4e00680094080a075000a80800c081034f0002888006080025fd5aaac80020801393002f1880dcb200e0001e024594002a1d48d0001e0800665004374800e487958006a080351700c1ec800e01cf8800180aa0d8004e080045510221480544b48ec001c095ef6f00000c80422ca738003e,
  0x800935007c18837808001b1010a1880360804d8d001244802803cb4c00120800493014ef8804e080003517d14480960574e001580800a1f031bd080040800eb9010a58801e024b4c0014089bb1f0000bc80060b2dbcb000008800a3c9a1400b40a5f16f00000c801a080025f01d1c8801e08042e302ee64802814fc94000e1ce8600046080252700183c807808076db00a0a4803808000fb6520ac811a08001cf0083008300,
]

theorem S0 : RSFrame.seg 52065132000000 52065132998432 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100514410414114510514010515555055554555515554515555455511555555551455555454514405555555555551510415554551554515554455455555555451411515554155555555455554554515554551555555555555545451551551555555555555545555555555555555555555555555555555455555551555514555555555555555555555555555555555555555555555551555555555555455555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065131991808 0x0 D0 7569 = true := by decide +kernel

theorem F : RSFrame.finOK 52065132000000 52065133000000 52065132998432 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100514410414114510514010515555055554555515554515555455511555555551455555454514405555555555551510415554551554515554455455555555451411515554155555555455554554515554551555555555555545451551551555555555555545555555555555555555555555555555555455555551555514555555555555555555555555555555555555555555555551555555555555455555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065132 * 1000000 ≤ n → n < 52065133 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065132000000 52065131991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065132 <= b) (hhi : b < 52065133) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065132 52065133 RSData.cov b hb hlo hhi
