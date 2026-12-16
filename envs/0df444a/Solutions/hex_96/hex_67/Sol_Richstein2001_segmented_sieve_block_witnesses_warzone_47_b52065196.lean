-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065196
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:38:04.406648+00:00
-- url     : https://prove2.me/submissions/fcbcd029-7772-4933-9d1a-1291f32d8e66

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065196. Every even n in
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
  0x355f800ba0810b9b0001a4802608043390003c88034080002b0800133281b810008a2ccb0002e080137b2248ec810a08002f9016d00801e0801b8301390c800a1a40f000080808209000ce080880804bdd0009f0806208001b108005990085b5000605aec000040802753011898802608006650033a480300c53e400b408016c30547dc80360801c7300b7f8804808021951124a88042831404008e0839e0b0001f8805008e974d00006880480419f8024c080251300acc08642ad053c005ea93b00000208325ab00017c80044481ac00060808995000438801421fd40004e08008050176cc80526c8b80002008002e301e4c0800a250ee4002a080066501cb18814405e71000063c1a34001a082ef79000050800a0837d8100038480080803517017af48004cfa5240020026d5c004c080f7bb000474804a0f3b18001ca9824000480c5610000e01e4e400ac080166d0232449622,
  0x79d680012080048b9429bc80460804f85000b588042080009551a0bc800ec53a8800a81f4cf8004e083b8750006ac802e0804f63000750802c7db8c8002a5d6de4002208512bd000300801e08052810069fc801e0800e170067c880240800be10210c080260800ed500259c8004080114503252c803e080079f0040d082e0080771d00609080e00fc95000460808dd9000534818c08008a5265b2480020d9b68027416eae0014008000615b9d208054080121f00306880b408141b9000c1080040390d800060800eef0b7594804408000470800083139b4500289f7d34003208013f9008380801002682000c8080017f03b930802e080772d018654804417477c002446f87400b4080120d034d84801008002810094ec803c11a4ec003204c34001e4019e48012c0800fd3007e6084b00800295007d40808c08034690007d8800608f0a43000044801e20000073ae1a080a8080025900c7f0802a161774000a,
  0x75774008648a4c80012081dcad0000a4801c0bf61c00a80800b230035c480a408002f9664b2c86f0080259d00212c803c0802cef01a9cc80180b3a1c001e0800fbb00614080120803925001fcc805410018c008849965c0002080029571b120803408000d3019b48804208038c90056048068080059300608c801008001eb53271c805a080d711005cd08068084605d000400801008000e9012de0803008003fba234808024080151108b15880d2171924001e095c32300001880c603c4a4007e0c81f000a208029ed01cb9c80142e8fc400c002497c005808016b50a3e6c802a0841baf000060800c0c1158008a0801e0b00f32480067cf698007a611ffc02da080055d00c30081ca15a49c000a080107306cb2880544759b0007e08011c500672c809608004812ca46880961383fc004201b7c8002c080004f051280813620f58c00de0800a634e3978804408e9300024,
  0x80020b0091c880540dfa1000560803ff10075bc807cc6129c004e08001eb1c10d0800602165400500729ec01e40804be30006fc801a0813b0b001a48825c15a710010e080006703af1480060631680020080229d01b50880040800239080036d008941002c08029830016b88010086d18004a080d2f10014cc80720c88d0017208073850005ac81280474ac01080800d81023e848048080264b0046c4803a083fb39000408800c08018f5179eb080360810f1b0002c480060425e800b008001c901d6c8800408a4ae9000030801a0800bdd0fc47c80820800445005a78808a0800e350059dc812e02cd0800ae0812e6900031483dc080619302211c824008000ef01da84800c08000c51d928c800e22a5a0003a1217340062879ad800160800e6b0090cc802608030230070308028080001108000832738a1002093e7a000060633c400160802ce100bce880320735dc004008151970001bc803208103370000e0802e,
  0x80327b00299885a0080368f000ef880060c03d4001008000c1024654801e92283000180816e05000240804a3bdba4002a08012370046d880280802a89001ff880060800a3902f3dc8030080040f05f13c802053cfb400220800d2d0047e88072aec42c009c112494006001d04c0018cbba94002406dfec0008734edc007208011270065f0804c08001cd5ba628803608000a708000b505358d408433abcc00380994863000014801ca033bc0014072e8c002a080038b3a6a608004282df80068702a18021c057bb002f2087718b0000e4800c0963f01000024806c0f01740032023f98002e05afcc002aa69b180012080683f001014800208069b3003e80801802ffb000100800ae5003b108018167d0001b80809a25000df0807e772f04014a08017d511260080ee13f3d4004a08084cd0003108046080c37f000444809e06ca480028,
  0x8000d308002a1089659003606771c00061502400038248c300004039d9801640801ad5008c8080400802a970147008036058fec000c080b57900b19c8008150fc400160805c0f000e408038081c3c90007d0800c08045af00b1c8802e08018770072e4800c6aa1e400480801a6b0104c4808a019e600014080164500345880220abedfd00000c8018ad33f4007e0825771000198805427f1e0000601a94c007e0800fa3415c088104080187121a390841406a9b800f60800c77013a7481da08007bb00c02881aa01f7840022080c4f7002bb08008080f4250001a0801008003d7004a40803608062090057548024039c0c002c7a0c2c003a15e640000cb869f8005a1f14e40026509c18009038f1e800d6304c5c0068080159b018fdc803c023af4001208018d100d570815619c37c000a08007f774ac308048285420003c1232880008,
  0x8d0f810000208006080afcf0009a4806408013bb035eec80380812c1f003644805e080425b0046e0805080788000c0acdf00017e02a93c00420800db70b4d8080389acb50016850b940000a097550100000c80560abb80002a08000a708000c1044a750012d39ca8003a080042d0df914804a08001a3797800802e08363a100078c8002080024101a360c07c0804e85000498805441ca0000540b500801ca08101bd000244847808008c30041ac804208000e305c670800c080032b73be5880fc1fc440008c080074b2a8768801c01f170007e0801bef00564c800c0809e2d0030fc802c08000bf080010d11672d001e02f8e8001202cf8c001c0a9c2c005c121a8c000c083cb9300007c8004d28664002001cc640030080dca90040cc825208003590117d080960800de700186484d40b2de400ea0848caf00003881180201d800021812340010084f8770000b48014080121f2817ac803a,
  0x8d1a07000018803c073e90000c0801bc509490880a808003d11c7ec8800c08001850555f0804808005c900d560800608012b30024b4800c0800dff00128480dabf1338004c0cb4f0004a093258700002c80340a57440176080184d00578881ea0801d3f01f6748086242348003c0826f0b0006b0809008006a321d1b0800a08011a5005f04801e0801549001b0080e40800a6100679883740802359000dd081840200880020108c980064080002f9df1408018080004f08001517540b10024487db8004a0806f4d00274480fa02424000e013d18000a6098c15700000c803e080197924cfe880dc376e0000aa082f0ed0002bc800c03e9ec00120800419008a7080b87b870000ec065e7800520800ac15e6a04804802d7a4002408001eb00dd04803208000ad02b4088018080207d0032188046080008902582480a40363640088080eae50004a4828ebfa9a801620cb67c017a08017cb041be08020,
  0x35b540046092e80001e0835a6500008480e0a688d4005a4f4f5000580801efd00096080264d59340024b20c4c00a006d0440086080157d01afc08082083a1ff00011480200800641147bfc81cc08009d900f5dc806217956001f008389b30000c081aa05ec2c002c69bbfc0076113cb800300ce7480096bd04d400867d33b000420802d4900a12c80340804f910020dc8078080461304926c80c02eb2dc00743f127c001e0803dcf000eb0801eabd04c010c08172e7002064806608003b91b7a10806202c23400f60818ead00124084e6044d7400cc0800335006e5480840802b3100064c80ba21ade000e40800a7b0049d880160804e1d000834802a08019970c9eb880143cdcd00028080d29d0028e080420800115080021d08eeb5001e31bea00078021ab0001e080016f08001eb0133d50054083866b00017480b608000a72a6ee08076be5fe40006,
  0x80040f0157b8801c08011810203a0802a0dadb400067e4200000202ddfc0028a63ac4003e12797000060503a4004073e57c0014080bf870020d480281039bc006608000b307fc20805684d6cc004e0800a670084c8804c4afb8000240800017080009d0adb39015c19878003bc080004f083c6881a20800f43052fec81980802f2900b874800c0807ead010584814c48dcfc004609ef68f000018800e51ec24002e08036230046e0803c5d7a5800260fc3d4003a08172b7000ac8802c031cf000e201ce6c003202c5d80052b412240008080587b00cdb4802826073c00323d6940009061d9e0007e7fa1ac00be08156770001688032080d17d00026c802a0800527013f70808802496001ce091b5403200b77dc010608e2c5b0000188078080007108001f303049901ac080018d01f09080045c1cd8000808004fd4f1d888006,
  0x8001d302239c8004081466900045c80b60904a8003c0800355025f0080d21dc17400ee080010d080015b034681010a0bcce150000048214080067f03b7cc800e08060df0012c88042080033711b03480220b9d60001e080020900d4f4829008c1f7300001482e8c465d400760598680014080118d015320806a5c0f34000c451a64002c08026b30017cc806a080ded1005898806604aebc001419d2fc0030080249b000d0c800c02313400ac09c1dd100000c801a086212b0000508012080767301987c802e0801609042c90806c08005d1002a188006089a1830000248036080055177dfc08048a0ca10008608043ed000cac80160800035080004919d3b9015e080413f051dc484b06fc6740216080065300ba508004081b18d000408803c07f290006003669000422e8204005a080003d0c9b5880960800a81805ee4801267b798001869e7d8001a113e7c00220800ad9001d40800802d410000c,
  0x17f908000408003130054c08014113a6800040816da1002b50800208042890006a48090031e640006116b60001210b8fc0016080092302b89080c8080122b08c000805a1b443c005854389400200801b59000dac805808030e500294c80242c5674003c0800b030050c4800e0a2a70001009981000266bd50c02040813d050031cc848001adec0028080055759fc04801208067ab0014e8800c01b990005c08037c905eb98800a0805e27003c2480620c9a4000d267eddc0022080e455000d688054864210005accd6bc002a0802cad0145c88014552080003c0800f59006a18803408003590995a08006397d4c002a08111730029408044080011b039bc88004080008308000e30e67f100240801ad7001218805a080051123a7148072240f30005a0803f91000a44801e080069d09f4e0814603911c001608001df0128b88012080a6cf000f54805c092391d0000148030,
  0x800d0100537c803c1ad6cc003c080085f0f255c80d404fffc001c08010690179f4802008d7c4700004c806c2388dc001002856c003c087aa4009c08001bb080044901ee650006be1130000e0803581001dcc80f408000e308008410164c5001ab6e64800101a20980050019c58007c3f15c005881d67300378020f4000360804e2b001fbc80fcc6003c0030080158f000a5c802613c270004e2dbf8c002a1f2340001803fef00004055998002aa104b400020804ce102eed080a8080c6cd0006e0801808006850062b0801208a2540012080035f37f168800c0803109001990801e67196c002408000a3080014b09634d000c09e5e0700001480160800acf0016c880146e7820001c0801b4f06de4880020801aad01c054803a4bf870030c08016e501d358827e31727c02fe020be0002405b6f80008080094d016268804008033ad04b2288080,
  0x80102107b9e4814a08021e500ccd8800208037d50336c4807605c05800140d0cf0003008003b3127f3080480803ee70080c0801e08010250959d4807c081593b0001148006100001108000292184010002a4492c00640807525000594804802c87401a003c80c02a60803899004198800cdaa20003f00925a000164bfbf4000207447000520803dcf00489c80420ba2e80036b4b1240056c269b0000c8961e80006a3e3340066080003d224840804608001850228e4802a08009778675a08060149ca000022bc94c006c0800cb901622c802e3e257800300c67680024053040007e34550400260224c8002a08003ad0a0394803a080aa15001ad08030023550001823e0e000d2081f7ab0000fc836e0800a7b1265e081ce069f2c0022080004305ebc080420800de533c45c80b003bdbc000c080281f0084148006068b580022,
  0x801bef00e254838e24e2f8013a080092b612be4802e080056500b56881d60be474001c0805c7d000a2c804808a9ff900003c801802b6d400080895f4b0000ac802e08018eb093b5880e63ad78c00100a7c040026080005314b6f0804c08094970003a8802008002b30be2f880543fa910000a02cbec0024039864003603e08800560bd40c001c080179b00212480f21f022001d80b367001b8060f80002808c21cb00003080380820d470005c082162f48e401b0082a72b00005c80060804b7704215880be51561c011a080161b0aa8f880140ef09000101051b000480806371013560802a0808d79001884802a2ad2780074080120d01dfb0801808323270008608010080025f5229c080140830aeb0002a8800a7a47d40126081e0f7000228804e0801ff306684c8410032d8c000c372b2400102fcb14003008001e703f81c80780811f750000e4800c,
  0x3c0bc026208051a3000978814608024190cff4c812ac5800802d80800aa9013cb880cc0800e350279a0801c1e4878004e38b044001805700c002408025cd0f0f3c8026c05db800600352a800640802795074940801240e42c0026092db000128bf0fc000606f76000d008000bf43ec00803e18feb4003008027c100173c80a80b70ac015c08129e30011cc80ac080006704f77c810808003130cbc1c803201fed0005e08cf39d000024801e082a23500037880020800da346e22c802a465e00026808018a70d323082b208003b304029c814601da40001cc90fa8000c080085d005df0804a088a43300002c8072080775f003e98801604d3340030080042500507c808c0801b9110d80c806447207401020800043080013316c7b9008c02d9b0000c6179a8003c7b2c60002802edd0005c0818e030004e88036083b7a70001c4805a0800335014e28802a,
  0x8866d100008c81f602425802f40800065024de0801a086da3500003480125017a8002a080023b03bffc801c578d3c003ca754ac001a08039dd012c10804075f0f0002608007f70778e4800405577c008ca45174015a08000df0e8ad0808c0801ec700a61881e427d4d0000608030a900e9ac800e3edc980046036e940008c055040042080635f01c9188024080006508001150415c100280800e9b0045f0802c0f29a8007208008e900d7e480c4096034300000c8036124d40000608009590033b481dc0804dfb001ce481660800ed102649080920b473c006a08815950000488164080618700b270826a08008bd005a1c801e0801aa7000b60800c3c6ba800460f7134005a42e8980030023d7800961b3414000c08004a900594c80c228be20002e0800cc70cb73c800e0800859002ba880287e253800240807be900a230802008005170165b080160801337009d8c820c,
  0x80284900063c808408009fd2ff3648014080079fd2d2648066487b8800dc26c400026008002f500514080700800bc3087de0800214274400066ffc70005815e16000960800d1f39e424800c080397d002f1c8048080005313169480201cf85c00ba091be29000028800c08001cf01460080306559a000700805f650009c0801440d13800c00800dd301179880360800d8d0014fc80960801c450158808006081e93b0000ac8298097d0400b40819bdd00234c802c10798400341bccb40080080c697009724825819311401a208009350063d8808c0d83b0003a0802e010006e480a408080d700031c802a01ee0000941c2f18002408000b302db70800608001a50800277020e5d000808017770c882480ac08001fdb31594801a080c0d90042b8805a081133300123480a008000431fd0c4806e08284ad0000c880161527fc001408002f500d01c804e08011fb0011a8801c42c8d0017408012df011f5880aa,
  0x90e10100003c804e08004632292188024080da9f00075080bc0885087000058801208006bb0071d4806402c844027e0820e8500061080840807b55016d7881c2249e24005a0800f29145e10800c07a318006405a1b000060a8c55900000c80140801db700fdc48070086ef8f00012c80721619e8001e9456e4004208009f500688880500801c09031e9880e878c5e80006080024b00d2848066049e30002040a9b0013206d2ac00b808004c15cb4f481aa9fc258007e08012cd08eaf480500819961000d24809c0833ecb0001548300080247d094f948090080263f0651d48186052d38003a0800047a674e4804408013f31d50b4801e09a5bd1000010811408aef25000088800a08061790009548030ac2924000808c12c0028081a353000e4c802a080141b01290080302d582000780801b05001590816208002cf0161648276080001f0e4600805008001010321a08004080015b4cdef880720522fc0060,
  0x801223000d24800c0801b7f000b14806a081d0b700052880fc5858a0006608040f9001d348056080042d009218806642211400700800a81004c1481342e9ccc01b6032d98003a01adfc008613bae8001209072ed000014804019b03c01be08002d711a9b88090bcff6801860801d1b0043c4801e080017b0800209012fe1007c0197280006046b9c006c080bc9900026480080510a400280800347b09c94803c0800b291faff48032080011900cff8c03a0911b17000024800c2eb594009e080008b080013d15af010022632f9400ba0954d802b2080019106d92c81d008059ff01cf3c808a913cf0001c20ffe8000c08012af0857a0801408008c3004628802a080d4810001c4806008567c029a080862100e81080940809841007f388006080281f000e3480241c995c005646c0a800340809d010004e0802605143c0040135b4c0018196fd4002a0812605000870801e,
  0x860ae100004880680e559800221915d400500801acf0c756480460801c4b155aa8805c080549d0116808012081ede1000f4c803403d68c0086082087900065880fc080010108002e702855100a00803d7500c5d0807a1f1714004804cb040130080022d0080f48194d8bce400f60302f8004c0b1360004407c83800c023a998018404a73000200ab9b0000405a918005414a8a0001468534800e8080098900c25880d20773f400720801a230058e08036080152b0230f4802a3235e0004e080796700066c801e0822cd9000378803e0807a230007648006185d80006c0817ce70002d8808408002812ce660805408006659b5fa8802e04851c0096080727f01ca70803e7efb0c00d208250810001f08010080005304e810801a4dac8c009c0804a5d0083cc8036080159b008f6881320800d3f003c8c82aa01c560000859939000280801997014dc0803e,
  0x200000b3f0f10804c10d95800f60c70ec018604380000481c73d000020486640004aef9cc001a080c98f0005308400080276d003c9081c208be96900009c80066bcb20000e08003d701ba3c804604cc68009808002bd051fb8802a080135d0141ec806608000a3667e6880100800f5b14db888080081302b000878802a08010b14506dc8084027a84003a08001b700ead880da080264b000c04804602ebd8001a0800a3d6e296c804c4a0de40062083dfab0000888018170648005a2cf03c003c082973d0000a4804e08052a5001630800a08009495948048044154acc00220801e17075810805608111ad000164808e080007f05935884860378cc038a0af7e800260ca304003408312790000e4803808d141300001480700800df30020348006799cc8001a08142e10005bc80422df820005a080d91b0002e48054080059f52f07c801e08111bf00015880120d07e40016,
  0x15de2c001668925000020828ccf000acc801001cc5c000684984000240337980012080045d01d7b480061df3b800f62aae54000e03014000060847c3500044c80b85b64c4000603f4f8005c3a5500004c02f088004245d7dc004208012c10d782080120805a0102fcdc802a080028d03865880200801279000f088088329328000608010bb2d2034806008004d51ffdc4810408004cd08573c814408e5fff00001c834608003b9004350804e0700bc003602329800540800fbb102000809883fbd000b808005651f46a082d6080079d002184801e0ddec8002a035b2c000204126000180850411000130800402b03800320800ed113770480a6b33928000e09120400060800c070021508174037d480004022620001a7ee3d4001e08046f900037081184a2680003209829c00a802393c001e,
  0x8012b90195a48016078648001808003cb009258802a0826677000b7c807a034150006a03221400ea0800617002fe8801e03588c02a829e02400e202fb68001a0801fd3001b3480120800851005080803a0803f7d0023dc80440826eed000d0480060acc9b10000088022083437f00006c805a01fc80001a024dfc00720815cad00030880240648a000a61e21fc0096058368022e0825367000084802c080018dbff7048088080341b00c4d480202b33c4000a1b61b000440382d8002a090d1c001802248c0058084d6870000fc802a04e18000540800a4924b0e88072080a44d0002dc80020806c59000250805e08000e308001370495b5002a0803a6d002760802a08010a504b33c8002081a07d000bd8802408006d31778c0801603e3ac001408137990000bc84da0800b93068f4881322444ec0046020aa800621ea82c0046080062b00e0b880320acd24003c,
  0x80001308005271337e9003608016db07a874803e10de300024530548014eba3bac0024080017b01944c88600801763001d14802e98dac800020ae02c003c08007d301f994800a0804bf1009468800c080017b04a9408014081f127000dd8800a02388c002477496c000e7523e0000608002e7c32bfc803a08002a1073fe0803c08024af001b78800e08030a90395748030068344004866a0c400480804c33021ca4801e0801993024bf08058047460002a08006d90dd94c80260800265c58c00803a0804ea10008ac802a8e8cd8016a0800cc777431c8186080bd35003608803008fdc800700b2cf800060552e4018e37c07000b40842c6d0000588318063cb8014a080031d02e75c801809980bf00001c801804fa2c001009059400060810c87000168803e08005b3348fec800aca9a280024080227f0007e08050080033d00b5c080a20800c4100e6b480402225640044,
  0x752764007e0802ec30005788066084019900007480a2304478003a0800c4100b37c805a080165500e8b080604fe2700096080110b00207c81b20800a218f6780828608039a700072c80240b53440006080035f3bdc608062218aac001e08107ef00022080dc080041b0126a880ea06ea84007a020ea0003c5d7738004c0800c610c567080480f2700004e0804111004ac480aa876950008260cc3c00b4080017f00c86480a4080222b0037348036045d10000a2df7d4005a080082300310880f20800f4f0846ac8280083a86100012c80c808015cd023e9c81f2081180d0029b0820808000e9160740800650d06c005608023ad000cf8803008077f9005dc8801e081473100119c8004036c3c0024380cf40002033bf80022092442f0000248006740388000e0815f85002d7c80123393b800ac311850008a08010030097d480060800ae5001ad08006d93bfc0036,
  0x80177b00fad480242b1064002401985400442d860c000a203e08007e0804b3b0006b482661b88d001a2080009d0846848126080302903d8c08080080022305b24081f2ce2f340022a98f4800687996e800103735d8004401c5e0001208016a900d174808e2ccbe0004408000b301c5e88030036b1800060803f790006ec800405e6d400360ba7f801c443fd900024080cabb000d48803008000f1080062f0147290016080199302790c80a80800455015c3c802c59cf9c002836480c006e260d580136082649700009c833c08264130001a4821e08001bb07437880ca5114ac008c080279d0084dc8004080013d165f8480780800175027c3c80020806493005000800a0806e89002364803c080efe90045248008080121d0031648096080018d045728803c08680d10000408114080021d0094a8801208ecd43000044800ad31fa0000607dd9c00143c31940114,
  0x8b6f83000020800a031be4000209fba8002e0841425000384800c0805fbd00048c804201c0b0000c0836eff000168806208000fb27d9dc8040085790d0002ac80ce653098001002ac180038080ca690069c8802a080e6e300109c80c60cef68062e3ac20c00da0801051004448801208001dfccece48082473610002a14c094000cb123c40024c3a32c006e0381e0000a0801cb7004adc8054080629b004d0480960803b110289c880500804b59005e18800612b4f40010080038f082ac4800631b5a000200803dbb0009e0801046f2c0002a08018df02801480c608018f507d220801a05399c00362d8bc0002e08003fd0052ec800608000df0e49a880b610e5bc00240bb70c0046025a28006e080556302782480409b694c003c0801bf7002f64801a08007eb021fd080ea075ebc001e08010e700fd0081de080100f001554804a04ca300076,
  0x80032913dd8c804e0cb30800ae137444000a0805aef007c68804e08041f3001f2c800e1f73c0005e081a50100009c8344080018d08005fb014375020e080baf1000d20808a0804f67032004818008016e5082a348174080415900447c800e04ecb8001008009f51aef38803873c9b8002208003011f09d4801a080017f009c40804808019970099d08030019a5000540827aa90005f8802e08000470808a480020801ad7006b38802a08293d1000b74803608052150381b880360805bc900124480520a44d8001e02427c00140801ecb003424800a08000490c00008044080922f004d38803c080015b03eb00801c0803b89000708803232125c004008011a7004b9c8026336638006c08000b303d04080047f5e5800f601bef400a8080021d00879c83fe08000ad08002410200810082080285b000b7c820c01e81400240806d990026d482560903f0001808010910471c0800c08027c507e28880260801e6d11783c8006553c300018,
  0x663fcc038639cec0001208031ed07cf34800608008838b65d0804c062d18000237e1e4000a08007b5003420802a15b9c40008093f96f00002c806608202570000708010080021d604410801e0819e2300030c8014080202900454c812c08000fb219f1c81ba08003f5bd46208012080002f4666448048083f9430004d4806c09171c700003c817008002c501bc148174082b2710000dc81060801697008a008020083140003c0802345004168807c089a9030000308068054f80000a5e140c002a0800f6b039b58800608001e702b9bc8008080221b0bdf34807e420200005e2922fc02fa0805ddd00753083fc08017f50009d8800e080079f004cac805a2cc2a800180807b710109e8807208003f10044bc801c0619a4006e33cb6000348f20f8001e082e82b00005480623ce998003c081f13b000280801c08000c5080018503c3d901080308280044080001108001fd1e8c51006c158578001e081198d003eec800c,
  0x800955c4226480320803d73065c988004a06f2000182de6d0001422b128005208034130148d48026779108004c28d8800014082bbe5000458805a082e93f00007480761ccdb8018202ec24009c1d4574007e0800607049e80800a50fd0c002a2d8808002008314d10000e88004080062357f870804872aec00144080094f284b98828808b4d33000018836c3f9e10001a0801c4f001a6c8042080312d000938803615fadc007208aff80004081458b0000c0805c061c780072080087102ab6c800a087f3cf00003080180831679000120808008016e5123c20802a2a517c009c08046270007648004c1f80c00120800c952a514880500a7968004e16cb4400542035040070082bf010000fc80b40800a9f00203480562ce750007c080b1e5003558859a2dd71c0024080014b0707f4803808008c30038a480367270000078080050b00b7108022,
  0x4b3e4006c080096b03deb4803208a6ec10000288054106420008a0820c8f0012bc801677c520001401bda8006a44eddc00202928dc000c7c855c00040800ae763ffcc80480801bbf0079a4805a18000050800061433c8100686d3270007c08041cb002e98800208006d30800745002fbd006408002ab08005f3005b2d004408057af000f2c8034080004f19f80c80080bb0117000004803c026794001808058270119bc80d808042190008e480643a722c000c087b5bf00003c801e080123100313880b45ff190000806e800000c0804f2500dd18802a0536e400247448240066080013300de80877a08001391372cc801e08063d900a250802808002f903630080060846a1d00003c8018080004f0533dc8036080018d0a6b18800608056330059f4800808027c5001564803a0630d8005a529eb40018426cfc003c080085101be64800608026d5001c20803c10d8080054080003d104040803c5d55c8007e,
  0x8002691145f0802208034f1025fec801402063c0006593e88000a08000e94fea8c803e1211c8002808780d3000078800e1e15bc014e0801993005e8080140800a1f0024c880160800d4f1e1a04800e08029e901de30809a0e8f2c011a082b1d700007880c601b71406421a4ca800183fe3580032062dac002e08000890ef80880029e7b84016825f414003c0800977006164802e0800017080004718c0010068080094f002e70800a08003f10259448044084a10100006480309ca424003c08008f500677c802e5491e0002608016390466fc804208034810008f08018057fa00030080319102e400800a080124131331480a418ec440030080009503b9548042086f17900004080100ae660005608003730075bc801e080055d0058488124072a50000808001bb08003a903e4e1003c084c38700011886b202bb0c00608afcb4005a0800dfd0069f0803e04550c001e703fd8000a,
  0x203e800ceca79cc00361f7d2001fe08004639aeb3c8010084a32d000144803e01d7b8003a080009d08003c703369d003c100001f6b45ac8036961c5000383dccc0001e0818e59001924808e08011ef000d9881760800ffb00a87c802405da0c00a80655dc0004080374507d72480022b65280058080109d120168807e2bbb940084080e3510033cc805a080137b0b031080540872880006080063d01ae1480bc0804255000704802e08018b3000e28809608005ab0042b4800ead1460000c08018350042b8801808080f500b5d8800a04a9c4008a08031270136b081520df4e4004e086d50003408029110080e880180bd438004408007e101165081ba08001df0ad60488a2ac985800100d0ea8000c020be0000808003a1006310800a080030100e40c802acbed58001e0a706d100000c800808011d1001504801221633800460288b4002c0898f570000748042,
  0x11298c00500cd25ad0000048028400cd4001a4903f00048080074f02e040801608007ed01cbcc81a660eb4801a20801c81000b1c808003a7b400b80800959003a4480360fa90800380679e8006c08002590562a0804e76daf400be1a92f80090080392500568880780809a4b0023b8804a08be60f00001c801008001153ff7ec802c02389c000a614aa800060800a6f0027e4800842fbb4002eb77f20023c0815adf000a78815c0c94700114081e97f0001e88042080077300503c8016072798000c40c08000300803acd03ada080140801ab9001948806a0a9374007837f524011029a64402ec10eabc012e23afa0003a08085cd007c1480060800853003420800608003291ec3b48008080224f00742480520800e3500b9a08002080051b005a34802408007cf005ef480a208003770145f080ea080a83700074c8286248d30003c4934280048,
  0x8bdcd700003480720802a83006c2880341a9a0001625c0e5c001a0800eef0190288048080158303177883ea02bc1c001002862c00322aa4e002ee08000e30b6c74813e17691800280803091004cf880140abdf0000a0431f400020800f0d0197a8805216e3540066082f6dd0003d8808a08004eb2091cc81460809cd7001cb8801608004810f1e3c804803e034000c29940c0044035524001004719c001490463c004c2ee11400304b2d240044080de7d0063ec803a0800b8d00c270802c10e3b8001c080009705dc00801808006417d32b0828408012cd1afff882080812db7000a3882042e93b000500800dab0126d08028080022d0096c0804208069d3011db48044090244000c045ac4002a275ed800be080026523d51c801e080a86d004b3081200800251077970804a08001bb00c7848190080047f1762d48042366f78003e0804c790096a48154,
  0x800a632ccdf0800e0198bc0028094794000e7c55680064080045d9d5600807e0b1d2c003c12824400360891db9000060802a08076850017c4801218e20800060d4e74003c0720cc001e08ddd7d000018800e09385c001608001c1080069d012d21006004b1e00048bfee90003e0801a9300565c813e3da07800280800199080048102e099001449fc6000282ce3b0000c08000673c50e8803602cebc001a65fed8002e08001af2b3d4c818e08036e901e9e08060080061f892760818405839800b4081ad4300063081743f01080344082e3df00014080640800463010518802a0eefbc0060085557f000234801e08005950035b880ae080071f78efac80421ab638004235eac40024d967dc0012080011b0c8b08800c080001d28c4408062080bf0b00101c800c080188500bfa480120219400006023a4c0024082514b0002bc80485f9dec0048,
  0x45279800226e0ed4001a035de0000c08005f32e38c8801c2c3df000aa08007cfc435ec809a10bdf80074080075145dc608034080185508d378801408045ef00f0b0800a0801f7500315c8174080025708002dd03237d000e08021fb03021885e23a1104001808043bd00f634809008009e3005fbc81fe547288015091cb8800f6080d745000164800a08003d120f17880065c0d3c003632b0500008abf4c000162be4d400240800167aa3bec800c080043f01431c8012080139d04b4b0802a28cdf400120d58b800126b8e0c002c0807e43008c24802e080b1dd006840802a08014e7000bf480a2084a9800020800d870185cc802e0ef9e80036080011506722480380f862400ca23b458001a080753b000e0c8018080be6f0005cc800a080172322c3208012080052902e3ec8020da0954006a0802db3001f3880ec081cd150000b080101af8b00620080169700f8308010,
  0x4f638000c804f99000102f2bf0009898ee2000fa07a22c024608057af0003608210080122900180080327e32d400242cbb14000a1acdc0002c6f9278004208132cb00098c8006080028d45e1e880060cc77c00be080b1b90002d0805a159ce4001230c3d80038097948008a080012501d03c8010081972700044480147c53ec000c080927d01115c8054080085f05926480be082702f00057081024166ac000609df20000e59d5ec0012080026503b56080300806e9500784080540800d2d08a8a8800c03cf80005e0803e1100aaf4802c12f884008e081568b0007b08018a03ce0006841ebd001e008851410000b082920800f4d032514803008137cf000a5c82ae0cb810007c3dacb80168080038b009ac88014080064701e040800c02d75800721ba36c0046080059934a598804201eb04001e080013da075f88050,
  0x799410000e03f29c001c1edb6c005a08009fd00d66880240800bfb0025e0801a0380e400d00b90ac000c01e06c00540e00ac016e080bc5d000150804a0800419013fcc82fe080074f2054a080140852b6700006880b28b06a4001a080d2b30014208066030034001808192d3000bb4804608020c30007388042080002511cb8c83c81a2f4c009c031e1c0010080047f00bf7c808a042138000e080089b2fd66480100800119080043f014cad000e45590000341f3818000808394ed0000e880661057c4001caad7a400f00800823002e1480480722ac01aa08004eb3c3fc0830208011c5002134809608000c108000ef62b33100160800e17091ac480260800ac1012bd88018080405d001898801e069f04006a080050b7827d8800e08001f33aed0480be09b040007e08000df4f536c803008006c5003ef4804a7932b0001e08008ad008e7c80060f0608007e0800557009c948046,
  0x800043080009d076891402008011c30fffd080b2042234006c0800281006f8481580e7d64009c032314000c0800a8b00161c801808007c912f1cc805a0800ab5005cb0802808000a301830080f0082072f0006608230080274d044b408078080003d080006d072d1100220800aa9006204808408001af080040702dce5009066decc03ba08221330007b080060800c9d00324c8038080652100bdec80ae01cb580040c0b9b80050c404d8009625e8b4002a162c6800707086d8004e483f3c0014580034003410f9a40006080474b004fe08032194aa4000c08043e1003cdc806603984800a87618580022294ad400d80846d230003fc828a02ecc00246232fb4002e0800af30743b8802c097780008a090575500001480040806bef015f8481349f9f4c02286064fc00122113880088091fe3900004880060800cb9563cac801a06dee8000c08002330702a08058,
  0x4d4d80072080034710d334800e5f2bc8005801c5480026081bae700087480ccc90f4400e8080199900f51c81e66b4c4800ae08002ef05135483660800c25007f208008084b937000290801208029a10107d4800a0800115034ff88030080250700409880680844280012210dcc001c04c1ac00ae08048b9002f108024080060700d158804a08016cf001dcc801e08077a7000338805a080f6ad006304802a0800e8f056cf0802408004ff073f78800c08024f50006d08006080ca7f0005e48024113b0c005e0800ec3006660800208000e908002830216c5003ace8cc8007a0800409080051b00dc65010617c9280476080055d00d57c8054080031300fa6c80240c7aa7300000480046f4c2c000c080d3430060cc8020024704009608006f100214080a88be7f001e02d5e10001c0800b2d035e38805008010f30183688048080164f14a4d8800408079af00b64080600801feb00078080182c1b700146240694000a,
  0x802fc3016620814c0802abb03d6e8821008014e300282881241bdc2001a6af44ec001223515002820800be100ea04803008028bd005554800a03fca8005c0806c19001340802832d99000120810cd3001aac801a01a6d8000a205a04001e080044f0e4e2880780800265012738803c080084106792080d828851000540984df5000018802a100004705562c800208007eb036950806c0aea88000c100dc0008e255bdc014408068e10015b48002083b06b00066880480442880024185b40002a4a6b7c01926856b805942d47e0000a0549fc000c18573c000cacb504000e0802f5109f34080960288bc002a77b3c000e406342800e21dd63c002c0801d53000d4c800cd6f36c00160914e8001e0413c40060080006b0c342c801e0a146000ae094dc4001426d2e4003a080cad90003488018,
  0x1633d40008080179504576c80060ed248006a080004313ef84800208000ad080010f147401006637d47c000a080c42d0080a080300801181004d4080420814da300347480181b816c00c6080026b01068080120d95b400ae23e50000020ee324001012c8ac00687c9424001209a138006a0806d5d000bc4808467c4c400bc898c640004083e740026080011905014081de0809c970001bc814a08001af01e810816e08005770f4cd48320080156b005cd4806408004550426b4801415f7dc002e033e280020080105101616880280805dfd001038802009fe191000008802e08006fb74f25c80843bacb4008c1e883c002e08063eb000ba0800c080a21300304880020800611055304803c438ea400060800e3514f440804005f940003e04ba5400609def0400d6080a105002538802c12508000cc080011904037880600801253055178800c08058030032f08118,
  0xa5566800780fcb4800de080348106fa24802a0255280024080008b420e008232cb9484006c090eac000208039cd004340823a0804bf70009f4847a04fd380016080749b0005dc804e08000952571308006024ec40006080175d007878802a080261502ecec8006080352d01c248803e080152b00125c8040047e740024037974004a09fbc00036c3343c002808350f50006248074026e0c002e08006df030fc0802a022f2c00200804ed70290b480be0805b25000630808c01b86800d8080010f080014b0294290022020c7c00780800161080017f0501e5001202a690001206e8d40002d757480046167b7400840809c67000204805a08044090040e0806e16fe64001c080d50d001fbc8032168aa8001c37cad0002c0c416800a00801d4100bf88812808004490185d886360800407115d8c811a035c980016080059f003b1c8014080098500383c8010,
  0x800aa90017ac806c4e984c000208002570f8728800408000b504b180801871829000020805bb10004c48148080156502430c803208004550047988028d6d928007e080f72d0001bc809ebb81f00006387bfc002408b468900005c806a080015b0172c880441c8e60011a08002e7009434801e0327d00058080478900840080ec0800c9d0533a8801c080098f001ad0802608001eb0076ac800c085705b00031c812a08cc580306080076107f43483c0080020900c1ec80ea080048b00f1088054085b3fd00003080260800fa10a24548078080033d00c454800a0718e00002040eec004c0614c4000e08036e30024e880104d1f780020080138b12284880662976f400d208001750e86888076080035b080050b008a0d000e1aa55000540800b51945aa8800408000b302b5608012023c94005008005cb0036c480340e6ed40024083e4c500005480e00807e55002cbc8006504b200004095a180008,
  0x804633027bf48084084a44100003c800e1313e000c60802eeb00052482fe0860bab0000d880b008009053305a8806c0801a170009a0804c05842800380630580040080aa8001a08a4640010081c7c90004ec802c10486c00540f4ab4001608000a303cd98804808005152862a8808c0901347000010802e03153c001e08093b500583880420800a1f0bc724806808009ef02cdac80341675ec00d435bc3c0142080044501ab5081201304d00006080568d0010ec82d0ce49fc005608004ff0738c8804e1bb0e40076080024165b710800e082affb00009480a639edd802c608025cd0055648012311338005a14f624003408000970337d4801e08002bd0547e0806c081fcff00010880027f1da4001e93168800b408048ef00032080ac0800f17038598805008284e1000278800626e154004c02dcfc0050080010701a5e4809a081c9c9000ed083480826d2f00006080de,
  0x3636000140ab95800100dbac8000e080004f08000ad102d1d0016080e1cb0003f0801408004cf01aed8801c06a830007a08002957275ec804e0800ce3001a60802408002a10d9fb8806a080146b09a56c800608000e5033c48806c02bce001a05d62200088028050003203cf14010c080b4bf00087c837a082e4e7000220801e1c5d24002e083ca7f00004880180fc52800201d30f80034988170002008076690020b0800a05343c000608613df0000f080aa19911403d20b4598001003c6d80060039fa800861507dc004c0806e950141cc812e0a96e8002a17945c001092267400440802ed3002a048022080108723ed28800208001d309ab04804c0802353007a1c800c08000e5229f2c801e080729b001d288434879be0006a02b62c0026081572d000380800a12d044002a0800f950121c8802c4da7c0007808118bb0000d08046,
  0x804ab1011b0880420800e1d0016a4803c080078b63389480ced64e1000dc144558004202001c002008072a3013d0c801208085ff0036b08058066f60007808062ad0049b0800208016f9023a64800a080207d045d0880720800fd10e655c810e08054490043c880907b82f80450061ab8000236babc003009292ed000034800c080189d06211c8076080801d0046b080240808c99008808804a08bec5500001c8064080b1bf0003cc8044bdd3dc000c0800b5d003efc80660801237002f60804208019a90125d48058080003d080060d04325500200238840090028724021a081d951000468800c08005093a4340807216820400860801541006b90803008020ed01c390801e029e3c002a089cb630000208070080021d00a38080060818d750007bc801e34ef1800da055aec0022080079f0081c08044310cb80384020ad0015408003771b3bb880780802653002328807801984800201ad6380064,
  0x801c2706816c803e4dc768000a0801fbb00c6fc801814459400621992d000240805e9f0048e8805408002cf007280800a26199c0006082aee3000060800c0800e95040f3880120800e7d02340c801437004c00960558d0007808002bd006320803c0802d430018b8811402b940013c0838893000258812e08004930a042c802e0cd770010e02b59c001a08008290034c080641c9bd8004e0811be10000fc80200800a9705fe84800618187000045aedd8005a1156bc00a8080089f002fc481be08033b904a13884260911c59000014804616fad0003608001a5189c54804a08008c3195f7080244e6b48007208071ad00595c807c080a6b500dc44800220f8e8009c098f3000d6080026b08002e30134dd00143919fc00061ba7b0007005af30004e080504501f0a4800207e5b000a008013f3006e70800608001a3048b94801e0801ac9002bf8803608030b900519c805a,
  0x1364a4004808d1c4001c081b1cd0001ec8044080026b41fb5480280800fd316c344800e0805a2f008e4880a810fe5800a008036af005e0880b60f21a400220815b15000108803c05aba00018080016f0d743080140804541000f38801c0802c5904a1f08080080001f080008319789100f0100001708000895758d1007e268e4c039c08f3d400781b523402a0080353b019dfc802202d2e80006aea1dc0090080619300087c801288f488005a33b0dc001a097ff0000a7b210c008c01ce740070080159b01a34c80140303f4003ca7303c003a03dcb00032080622100089c80280809203000d8c80240800f7f009a14808a08001bb00c72080080800265008b108016230d9c000c081806b0005ac800e080eb010051108052cff15c00a808012370be2b480980838f890001f4814808001370216fc80d808003f510c3ec809608012bf0250e08014053d880010031d580012,
  0x8039e500375c801a0800665002e288030079be80030197f080028080bbc90008e8801e08093d7001fa4800808213af000df4803406afa4003c3898d40012080775900a06880843456c000aa08039bf01d54c82a604b3e0001e080253d005074809cbe2884003a542d78002a03822c007208dd80004808314510000f080141c2e38002808100c1000258802a124af40012080050b09d800801408006550025a88040192e58008c08030850587c0803a100007123241c80243c4914002c298b0400e20800d2123f298801e081424b00095486b008005f30918ac80220800f590358c8802c08009eb00a250803c084871b000068807c180000b655d40801e080ba25000234800807c9840052080078b3b7e10805c72c9680006341494004608002694a1780804e263e5c0036151668003c08000a303300080e4080074b00b0b8806c0851c7300006080500801f7b0145c08036,
  0x711240186107bb00072087f0c004a08149ef0024088066183b0c005a0802beb03c1b8808ed49b2c02060809ac30005f0800a08004e138951485a008032b302b32c800c08000fb0981548020ac3ea4002208dc8eb00006080900800061aac700804801a07000560800e21532ec4805e0800293141fd8800606fb94000c0801dd700bb5c8050068e9c0024080587b00d54c805408001c108003df0245e5009c080035f02b6f48034076b24001e08001150c352880a8088e6eb0000d880ecb3435000720d4ccc008e08001c1b32b3080c8080fc290006408046080e19700030c805a080008b08000f1111481003252cccc002a0800ae703ea388214080035f1caee080564986bc001e0804111010bf880040d8d50003612425400200981b5b000014805e0805cd7000d6881d038e0880394019f800128ca03f000cc080c203009e18801208001330299a48034157cd4000601b3000012,
  0xf059400060804ac3003960801403cea80046080008301f5e48050a870c4006003b254002a081008000629515c00486cb2f4000401f01401fe08006f105626882e808082cf0028f8807e0818d6d00015c802608005fb0ccf80801c08000119d762880200800bfb04434880e2080424300a20c80a20802ac5006900801408039ef00fc08801604ca3400380f9ea4000c0814e0900017c80700800e9500390c804e0e81e8003e0800dfd67739c802a9509f8003c0800d55001ba081e6a210340198045db40360b6ed84001008007bba3c0d4800208000292d98808096080835700841c805e2f92c8004208001b7011454809ed1e768005e0806a3d00138c80c808251c3000094821008006072c365c80340800f25000fcc80023fa1000010031560000c08678530001f8801e1be034000c0918b40006080cf550007f8804a080103f01169c801c081dae90000cc8030,
  0x800035073a00808208003b303503480e60da1b00034080002f0800043086989004e08019ab014c1c802c0810753000db480100800f590191f4804408109e7002fa480224bf138004208001016adacc8002121e20004e5139c4004808031ff0004c4804808021f10456ec8214080007f0355748006080004f08002870843f1003ca5d63800a81490b80032034bbc02680bae1c008c9c26d4018a08005990640388024050100001a43e52c003a080055101891880020805dad022844801e08016a906b3c88016039e640006319aa0001e08228bb000354805c026b9c001e08c7d0006c1d45380022408dd4036608ce54900001880b00800abd0034b8804203e2b4001008714d100003c805a08023ad117c908104080474d01dc18802809c978000e0801c3d1d1fa4803c03fdac00a608047e1001c988086097abc010001f89c01c40ec09c001295ea20003a,
  0x80071f0068a4800c082e48f00008c800a8fbd5800146b03f0002808001cd13bd2080204edca0001e0803d43016afc8058162204003e42cb18000c081731b0000e0804608023030034d480140a9fe4006aa5d188011609f9f4027c2041340328082606300044483080800d1300f9ac800c080804b0008848016080085904d9d0802a08005650049ec807e0807e55007440802a09330c0024080121f00876c800c0649ec003e7c5670004e080041b006c34804072ec4c001a080d21100244080840800b03008f688064080059512549080061011cc0054080055d00c054800202766800c602180c0060080566b00050c806608004eb03b1a0801e0f0e9c003008001f3080078b0078ed041451338c028608010f315477080140842f5f0004e8802208025f901a8148006080051705ffe880480800259009c18801e08001a51641e482060804115003b8080600886b490000408006080337f00a0b4805a,
  0x8118a9000264808c08013ed03bcd4804625fe60001801a79000201c0430000a0800b9b9030e4805a080258d02b72886920805b19000a348210085ceeb000064800a0801115033f90800c0807f4b001038803008004bd009ee8800c0800943030e4080383db77000040801b9d0ac7e880320800265006c04802a0b6b90003a27a92c00604639740036081d405000db08066081181300116480560800aed004358803650f594001801ab24009c0801d530011b4807c0800db721f27c804808000ad04da6c802c11ae440036084effd0000688054037ab000100826b3f0003f087980801ab91408e0818c08013f900496880720b0184001a227e30000c083a9d9000578800a05832c002011d64c00ac08059db008544808608000c506d3a080360814cff000acc8010023e44000c08000b30236f4800e0924ea100002080100808249002d008002088e08d00001c803008023e30007e4802aca79f80042,
  0x80074b003378802608f09cb00001482b603f9f0003208005db28af74801c2cdcb4009c04221c000c0800c2f03da048002a7c6e0002a160c04001e11cb7000640801d7d0100388012080be5b001bb480200804a890007fc80300804ed1000e0c8300080177b0d8694803607125800281b973800424098cc002608001f3007898804008018b3042288813403b330039a08027190889bc804408001c9182d4c80640800107010af4804e5e40100066080019908002dd05337d004a08002c502e21080180804b0b0035e080160805c050015cc807208005810801f0803008529ab000090800208015050104a4800a0804561008bf8807817a8e80060a3c578005c09ceb001ce080e3570005a4800a08038470069c0806229879c0016615330005a080650b000e94807e073320003208000e5068f74803a067a28000e0792c4003a8e64580026080e9e7000b0c808408e42890000148130,
  0x8000b517f01081280800d3d224500803a029dfc0014080722500290c802e0801421040d8880382b88a801300aace80312087df6f00015c803808002cf0056cc801204778000900800c2f0fe0e080420b07c4002808c1123000054800e0800199085e70805a08006ad01e1fc80069c9a1000040802cff001e1880c83c48880034080021d1a0910808a1ac0f40012080e14f0018d88026080023900adcc803608000711120408006080205f00229480409b073c009e08025730032788036080610f008014844808004190182f4800c080100f008f94801a0801a6918f7708052080009561182c82420804a0300140880f095154800780c080800e2b7f0e400ce107db800042ccb500054080033d00c6d8802008002336821088018559e8800d008000111e961880202f80a8009a080011952e30c805405ea9402b8080024108002930106a500d4080877f00ae74803003dfdc004c080ba530002ac8012,
  0x1929cc000e080616f006508808aa8bcd4003a08000c19d90e080121eb904001e0800053584880802c146188008a08004ff005a64802a080008b177340806c402f6804260827a9900041c802a6113d8000408092b9003b40800e0813ef10017cc80600c55c40010084ce830000848060027114008a08064150191d0800cd12e7800140789100166057e340014041e6c000a6d9b78003c08000d302685080ba18b4fc000809ff44002a1180a80012080059f0f617c800a1c452000487bae9000260808293007ba482d608d44d300006881f80803f3d0083f880248096e00040063360001405cc08001608589310002dc80060800199d8ae00801808004550033308006080114706ee74801408010fd0137cc80be02a8a0016808000df33d29081d00e2070004e0811be70025fc804c080a2af000234800c0800233c1df7c80441c277c0046,
  0x52eac0022080118103be5080b00844d4d0001d0802808089cf000cc082722b201400120800191080023b05c72900180800df3024ea88046080224b008d248020080f24100010c80be08009e30153c0810a0807039000c448198080034700745c817208009550076f8800c58098000180e2830008c0ca768001e080bb610001dc80042e6d1c00181085dc00660893a3d000018800608004690ecd248008082f4050000f480600d5814009a0b9358002cd83c50002a0bf804001e080003d048400803c1478a8003a0578ac008c031b34002a09f2d8002e080dff3000384800208009a9076b98803a747e1c00b465f25c06c608002f964c860801208162d100032480081800007080002ba8109d402a584438000c08004c70088c082e0b254800026032c84001610000591fe7f880720ae054004429265400880800151045cfc805a080006b056f588020071cc8000a,
  0x802f57003b8080100800047080017b05d121003608d864004208011f518f0908032033d3c00225b67b802240801e2b004880804e0805cd1003ff4802a0800115019af0817e0801159006bc4825a030fa002b608016eb01fb0c807209549670000308098082fca70001608030081da9d001a00803a1495ec001e080762d00f2d08012d961dc000613a5e0003c359ad8002c080094904c5b0802a2ab854000c01cfdc001003ee1400560a464800d8081de790002a88022080009708000bf06f1d5006e08005b301278880040b64c000320806f3d01432480e208000b5080015d28c45900bc080876b000220802a023b9c00580800641003dd480080328ac019208025cf001ca88490057be8000e0802e19005aec801c24c894001208000d3016e908090080160f0aadf080a801f02000f008001f30800337028f810048086fc8f000030800e089ada70000ec80ea0801bbf04b400800c08081af00767880548176c00006,
  0x41d10000a52c1f4003808013df08884c800a08000d3080019901bfa9000e0803983003fa48004080089b0df704801e08016250012d881dc08071f500892083d808021f100143080c01d605001d40808fad003a8881bc47d730003a0801b4701cd7c801802bf8c00301f2c240026543800001c209c280018273d08006c080008b19e9c080b4089aa8001e0800c5f00452480200803445000cf4802e39ca80000e0801a9300e0fc803cd5ae1400460801b7f07ef60805a08000e5049d4c807808007370e48dc80920b67f800dc0801d23076fe080ec08056230009e8810c03477000ce117784000a0801307015b408002033b6c001e181f0001380802063005890830c08000c108003050128f902568c2b0c006808078d90026cc800602adf000040804d1b0004988018080103f004f08802408000c102019080245f7fa800327beb0c0040aec81c003808101110019b4802a,
  0x80031d28a8908004c4cb78001808001eb9e63b880060433d4000c082266100012c8036098dd8f000018800808015250155a880100800829031d88803c0e8860011a080872f0031748122798358005a08006df03fd7c86ba30b2c0004e080010f08001191e3215002a088c68f000070801008019a30771308002080092b2dcecc80940ad7fc000c080078b0558fc800e058c10003a080088337728c80243972fc00362b9188006c08000494a8530802a46d874003808002e308e69c80a61143c0004408011a12760988048080015d080024b00d6e900a0081aeab00037880600bd1c8033c0800ffb0080108498088f80003207798c0006042130004808016190120808006080382102bd8c806a541c200018086e0ef0000308032324c4c0046081ccb1000180801402ced8002408038cf000470804e13cd8c001c02a1d400500801b650ba2d480ea0800dbd0539c8803a0801271002c048002,
  0x80015d1e2b4c803008011fb003a648274148584000804f684005aaa73080022098ab400144df95c00701e42e4000e29de800016081075d00038480543a3c2c001802e80c071408015170147e4804808020650019ec800606c1f80068080078d0f404880120c4cfc00721240a000180802a73005710803c01b728003408005a70055508020d1e7900016094c07700000c80680801e1301b934801612a188004a18cc64006c080146f08e6cc8076082c72b0004b0803e13905400c608097b1004358807808012710081388012080867500c69480044cf104003008378401580800b8d106c7c85ee0800595097300800a0ab56400240800fd148044480020800fa100f320800408003b9046068801805bfc8000c08002a508007370087f1006654120c00142d4784012c080136d00121480941a5b6c000e029bc0004202b0ac0036,
  0x8033ad002104804208007b501c858805a083ae6500009480040800977001f8c8104040694000a08ff10003808022bd02bae0800a08294bf000114801204a928006008001eb0074588014080006d065080806608029f30c16c480280676ec0048080ea2f00039c80d815056401100801f0f00123480040f195c002c0aac74000a08003c763de308050080465d00daf0801608009a9049aac802c864b4401540800cc705787c81fa179cb004bca9faf801381a1bc8002e03f44400360804dd7000ae0801498c4880054080098907ae30800a080184304ab5c800c08016e1001eb4800c81e84400240385440048080040f85b63c80182efd04009c0804a23000654809608dea0000c08004fd6c47b8803e084a9c00189c86bc00840864567000064808a08004c10056c080340800617061008808c0800053080005984db41007c249d080086080038b265b1480041e2c1c0020,
  0x801025018e28801e08005035f90ac800e08019a901c7e0803617824c017a14c30000640801039083748802608052eb001334808212841803983e199800040829fe9000bd083e40824db70004f88038bd0a58004eba7594000608002f90111d08004d15788007e0266dc00201c609c009008aaf4d0000c480a60815fa3002b2080805e7ba0000a080963500ff848006080034700de00805622f2a4003008019c70029bc810e08017b9009b18806614a67c001608057a90004e0803208056d5023e9480420513b8004808313c90002a8800c08000490f62908012080122900e114808408014d5004fb480282ae31c0078092979900002480481bdd7c0006080521f002f58801e05a21c003e08fc439000010807008007f700315081160828d2d000074858c09668400f0081ce0500009c80f6080102b00d2608110080008b3aef80802808098c9008bb0803008285530001b0800e3ec93c0024,
  0xe0cf400126750f0004208a8bff00002480360515a000b0080aa150008808088080002b08001f705aa510048083ffdf000060801e0800a3d2a54b4801e08000bf08003970405790042080df01006a4480241e7d7c001e0800239007ce080680825d89000ef0823a0813c0100158c80c01e620c017208097a500895880020805083028ad4806c08000df0d6c04807008563710002f480120805f570052f8804808003b96069a8800c080011bb5695081e601b954002a080006d121a70803c1c5df800028f89c4001c11eefc000808009eb01700c80120800907042cc8800c083d057000050801608002410339cc80620803a1500082080ca080013d1aeeb484702320fc00f4080085101b3e4802008004a900c0d480960ddae8000408000d301ccb0809c080df87000138800828ba8800943a2d20017413375801284ce4a8000c0e3ad0000c08010c90622e8803a0822f8b0000b48086080756b000478807c0633000024,
  0x800119096d40810e62deec00a00e2d9400bc080fc6d001744810e0814e430008f081ba102dec0242230128007604d5bc005a0801ab9005a7880320810d93003b74803ad03aa00002080138b011e04808a080046301b518801e08021f502917480280800a852fe10480ba05b788003608004932084348084080072703ec4c804e08007cf0178088002080095506889480040800aab0057248086080915100e0e0804608022bd01b0cc80381cb884001c08000ad080017b02822500c808011ab0032e4804e080003d080006514c6c1008208aba930000b4802c11587400600800eb701bfbc801602fc2800c80d5058022e080067f033af483960ee5a000fc08028310005c88192afcfc4001c19332c007208017410174d8807e6995c400180800e2101317c803008001e75b452c804208001c102dc188078101988003809d7f800180804db10004b880240846c2d0001c08028092ca13000030807418cc98000a,
  0x8031ed06e3dc8002080405d0004608022080ad0500018c806e022b800030054da0005808046450496b0810e08233b300099c80f80801da50120a482ca023150018c080ed1f00044880de0803f3701a05480f0070e04008a0a516cf0000088004083c0dd000300801208f3b4b00003c804a19c4d8007c36b0d0000cbed77800200803f0d0003b88028119028001263432c003c06ab6c001430b704003a080b309000bd0805a058b54010e4af520034e01b96c006208032b700ff40800c6c65f8002e0800d010c240c81ce080077900da1083b408015cd00f618801823da68006c1560c000082c7e50001808c37250000808024087a4050000c88084060190001657b4240006080009d059628801e0801085006504802cc7cab40006080003d0715e8800c08022e10202c0803008004c70109a080040800cb50bf178802c066e80002a38b9540036,
  0xd684dc012a7396c803fe04daac0034077bec00ba032be000080230b0000c0691b800122a5a040042d8f2f0004c0801709095088803609a08c000e08052270004d080de0804e1d002224804e10d82800041b75f00048080029300684080326145dc0114091adfd0000148028080c1cd001be4816217af60001a08363b90000dc80040800823002e8c8038977354004e0253a8002808017e9000cd8801402a5e002ca0924d0b00004483ea080285b01dab88054080006102f8708004084433900031880120801079013e84805402be9c000608511000481b97e0003e080aa95000a7c81860801ad501f358800a08000890399b48006080538f00124880e6040f2400761d0b800098080074f00f5f0802a0805dc10299bc801c0750e4003614c2f80006080003b080007f76ee05000c01a3f40038049454004c080008b03e76c8144,
  0x8071f5001584800e080010f059de88028062c5800504b7b88002a08003cb019d3c807e08ed7800520801619005b148056080049d008218808e19d21400a844e854002c3b0e64001608013d502359880740802287002990806c080dbb9000aa880180887a80012c6b09c00580859acb000054807419c124002408025f700512c835e0801a050e64a88398456bd8002408069e5001f30809642dab4002e0361680026080a5610091f480280803701045b34800c0800d0300215480c60800f4d575dd8802608006ad023dac800a080adff007e1880080803c89003128801e08001b708002dd0192f5001821bcbc00240801517268684805a0ae4f0000c0800acf045cb8807cb8aa00000608005a77c7bbc80440254fc006008014cb011c44801c080286103297c803e08002a508002ef01f1d90004073dd002be5357dc000c080a29b0082a48012080008908005770530e9001e080029515e244800e02ae60008a,
  0x86c19d00015480640800ef9015234800c039894004e3d31a0016a852964001017040c00682cb8bc013808099bf00127c8004080161b00324c800e62a4d800520802735007f2c805404b4d4026401b0e402602bcdec005e080003d0edc48816e08008bd0187bc802c080365300362c80a201dbc00028065670001e080277700536480140803a13003bcc806ad3b64800301eac6800143eb73000540802ddf001178800603da24001e08c61b100004080d2045154002405c3fc00300688cc00dc069c24005008028670d6e948190291cb4001a085c55100014880040e25c000fc3a74480012081afe300108c80560808af500d25882c20800905067a9482e80fadc4001ab8c7b0006008001cf45547080120801279002be4802a080075702db68804008000ad4eefe8809c0801613078f00800e0805e2700178c80544300040064,
  0x840dc0010080047fa36cec800608037ab0004208018089291100003080b4c32e38022278dbe404f20800d0f3e382081ee01e9d4000453546400180750cc00500559ac00160617400068080843b000b3080828fc9940006080188500bca0804a19bc4c00183bee8c002e080245f003240803651cdd40038a9c9240022080004708006070854a1009e08c2d2300008c80483102d4004803bdf400b410b53c004e080587b00074081d84b3c30001a0800dc92c0ac4801e080013901df60801c03a518005015e4f804ce080078b020654804608016970017a0801e08d594001a828530005a08046df01ab64808a0ac2283000008800a0f57540060a6d3dc00020802593100130800408008ad06a03880300657d80048734a78001e022adc0092080065bbbe9c8801c54210000200800161010cc080be02286c0014,
  0x80009565afcc800e08000c708000fb0282b10004084a7f700004880fc20000030800053513e71003245ca040208022f74005002635401660801025003c3080140807a650016e8805a2005b4000ad1e2c000660805e690002948002080a5a900a210807e0808cb1001bf480a6094f3e7000018802cc332b0002a0ae164005222f638006235672c005203567000028315540058080129707665c80120805855001248826c0800035080071f0701c1405208000714a1324803e7853e0034e081c3df000adc80b803326401dc0802fb30006a48030036b84000609e8ae90000108046080002b0acfec8018080906d0006b4802a0804e79005820804e58a2d400920948e130000208058080c9af0026d080562d6d3c00160800251ae913880a8080028103bb3880500da978003c080059f0528b0804008002b300ce10803c08065fb0103088026185114000c4008dc000c080ecf300013c815ac899e8003e,
  0x800493031bd48016026160001408027350068d880400e0868002c2118a000280860700006080015d08001f707167d000e0802d6100051880420809241008ef480300804393000634804e08166af00011880340f2c4000ba10f17c00020727b8012a080a6d50001ec800c0f4d1c0008083c79f000194802e7054b0008a05367c00260803701000550810608042d3000c0c803c04a4e4051c08010b11d00c4801208346c3000270808c30d3480084080074556c6b0802201a04c00182fbbb40006080085f036870801a080047f0bb6ac808a080224f0109a880968b04ec01800d420c01688e8ed4004208002937e5fa880100a73b800a808006b90d8918801208007bb00990c80200277ac007650a7f8006e0c722c00ae080044f071e90849c361158004e08002dd011dcc804802d6b4001a103268002808343f300025880141246c0000a,
  0x15f28001c808029e3014b7080060804a230003bc808220cd60001801ee7000420806ac10032ac801208000fb028998807a1642b401c0080993d006c54808a080008302328083e01349c000280c7e90008408058d50047e8805408002b335904080240fa3c800380c87f8000c0811c23001750819608211b700011480860800fef012c38801602355c0038080067906787c80524f1d18001e080262703d2248012080205f001e78800808471d70001d880ac080014b0464108050080029300f7d08054086a0190000f8807c290730003808007093d660080180804ffd000430804208099af00109480780805671000a1c800a08006c50068e880367ee28c001a103d18009409bb80017a03852c00180800e5700114c80140895a6b000074801c08007b50366fc80a258cf98004208000bf04248c811c072c5c05a60803daf004d30805e08075b9012c0c812cb4824400360801ad71fe2108032,
  0x4788c00181790dc003c5dfb34001e09ce6e9000018801a085382b00002c800a080048100cdb08038d379e0000608008ef0038a4803a08000250800065080761001801c7d0002403f7f800aa1621e4000a08001d302bb00800c02ce98003c058890002a185124002608000bf046690817e08017270269c4801a0801b47000860809c080124105e5e880cc080e5370001d081fe06234404f8b0bc24002802817c000c0805413000ffc801e0800029090b4080c808254b1000970800a080146b038bec801408000c1023d7c802a043ae000042023c80084020fd0000202c7bc0016080000d188220805a0820d40006080005908001c10866a10012268b0c000608c5b490000308060080033b2e3dd080363e74a40050080b2490005a480d0282b7c0020ad5cc400ea06f790004c68c1780012082ef5b000144802a08038b70197a08068019ab00108,
  0x8001b108ccd0804a080871d0096ac8012080098905db988024a72bd0005a08074b9000fbc80040800a574af2ec801e080052f00e6e88002063f6400c6115108016e080f8810046cc80ae0803001000790807605f85c03180800a93823bb48002080050b1be570801008002870647d080028ff924003a08001eb019c0880540500700036125f64010a080223901aa50809c2b9b9801f622e9fc002608030e500848080e8a67e5000300813ba30000f0800e0a987c00288206d400721521000020080ce0b006f408052082577d00044480301926840062093de800422f8ffc00100810d1b000384800e13a39800600800295245518810e5f4cf400c01ba9dc0372080253d01ead880a6032244025a08000ada3ad58804c499320001408005f302594880c401cd7000a80f3c60002408000fb06d878807808013eb001ae880600800e4b0216188036,
  0xab50c000a086fd0009208005db058afc801608001a30408c0800808953000224b7e0c00740800aa903e954801c6ae354019402459c02c4080058f0dd75c83b408001850738dc81320826fb7000070802808003771b3600804a2c0a94007c09065400380800d2d00197c804608110e3003528800c027f60002a0805ad300057c80300804bb5003f848096080004f0800053044e8100020804859002f9c803c080444b007fc48060080136700868c80420817321002840805478c188002e08002f56bf70c80300804897009834804e08031a90371408078080036d0150908002089b9400881bc59400680a033c00120809a9d0001b883e80801a4d0e93b880481a73d804b018e5f8001208006550084e4802c080c36500347c8028080092f001ddc805403bf1c00204e8dec00ee0811ca700010880aa35f4d4002e0832cb9000918802c08008e9159bb0800408005cb011fb880441716a00028,
  0x2ce478008408002ef0464b0800412b6e8006298d6dc001c0f102c009e08051e30098b0822601b69c02a24d5700002402174800220bd1740062083990700005080280448e0001404deb8001c08007bb234f0080500769a000060801ff3000c8c8010080748d000834802a08083330002a0806204039400c608002e365b61080540f2cf8007e0bb0340016080011502ae408012029094000e08007eb04be8080120212b400c608001251782d0800614474c00640fd404001407e1b4005e08005e703b02881bc08011390011a08170029cc001cc22c60803c20807e730007f4803408052db00060c801a96057800400800bcf00bc28800808073f3005f488082081c6ed00150c80245b08fc005604bb80007810d6b0005844eb60000609dbb40066080066545f1c8800217272c0028080aefd00039c8188,
  0x30dbc001e01bcc0000e080396b01177c80060803749000bd8805a040c9c001806da44000a08005950064e0805ace6afc00f204506801840f9a80024c0c7a8801b0080080f038e38801a080074b00ac24836a7c63800024080ac1b0036a8802c0800e871ede20802a08000c708002cf0276c5002e08127a300339080140830ae70006b8800403f000004a08026cb0156f48040080142f0058a48060961ddc002c080da15000464802e080259f0008b8800c080035b897420803e08006fd043304805a059210003a0800c070128f4804a053498002408dc200012638c8400181e92440006034280009c080157d000e68803008008db20fcc8801e080094d09730c800608005570bd260803408787a9000078800c10001d30503a0802008000710800097346721004008004c7489de0808408007c3cfdcf88002080229f0030f4804e0c0d780012044ecc000c08006f7029c0c8070080015b043a648362,
  0x56d00001a083013700006480b20804bd9002838802003a9a800ee0800b5700e7e4823008197690002cc808e080015d02e9508018a7946000380801549002530803a08001c10106ec82c6080004708002a506e59100105351700014019fa800180818df700024880be08006233b39c480020800067080017f1c95f9005a7b1984000c083c44002e08009eb00c1b080420a83fc001808001c9009504801e08000b533966080361da954010e7e082801320341c400c00802b3d011ea48086080f0350015c8800602605c0004080271703a4dc80141596ec000a080010d08fb0882220808c99001a7c845e06d6a8000c08001bb08002cf008d410022133e6c006208f4c80034164c100044080003d0416c8802e7ffe9c000e041c900016314cf4004a0800ab5009610800c757c1800b8080002fd13fb8813e080891100b7b480143b96e4001e071288016e0801a7d0492ec8028,
  0x1810c002b2080143b04e704801208007c91b2c68803408005ab15aad080500804b650376f082686268e0000c0801ca5002418801e0804d51000384801208010910186a8800e0807efb0004ac80a0080214900206480060803b5900090080c00ade8000301814a0000c08078d3003f4880a4080006d08000df04424102800800233086ac080ae036b7c000239b7a0005a02cf740078080384b00f8fc81a208054df00208880600830aaf0000a88056080107917078c8028080016103744c80440cad197000004801008008ad007c5c800e029d2800346d1550024ea9531c003c04031c0018209b5400d608006a10026a0801831a0d00098099940012a0802b6f05f61c803003f8f40068080a87d000fec8198298fac035202d4c800320803d7900b864806a0396300014080047f009748802209a00a700000c802637d048001c080058f5f2ec0803208018130025f48010080453100e82c801e,
  0x19d15c0012080134f0124d080d204faec00d20802d4d002e18806c0800371038a50813c067c08033e08006fd00293c801008043c70017ac80da2ca29801c608709c0008026f0c002a1369e800ca083dc990000e48056561e68005e08007c900473480180bfd6c00200800623017f5c80660802ea5000da0801e08b7fc00341b9024002c0800293083ddc80102228ac000608005cb01ccc88020937b58002e0801273283a1c80241ff71c005a06fde001a00800a2100a5a0801c0800d8b0cb238800c08002e305ded08014080c24b000208804e0838f4d00016c848a08016b500106880120800ae7017dfc802433afec00360841e9d000060803e0802b97000e24805802ba4c007a09f380004808009ad050650800608029d70318c48004019a7c001a30a52801083df62800160803c0100081c800e07cf9000720803dc100041c806a1309f8002c,
  0x20b5b0019009cc9001f40c72380004080ba55001020822808026270ecc70807214946c007807fd1c000608002bd281a90805c23df08002a0801087006eec8004080a5c1000f9c80b40807fed005f7c809c4f530c001e307bc0002409de18000e071d94007e12f520001c0800a7f00a458800e0805a130003f4802417795c00a00202a4002c048c1400424963180070054c1800082702780078040ac8004602084401c206b958000c3638a0000e028ffc003a023d900098080a5f7000260831c08000650b1a0880080800e270036f8800613142c00309d6544000a082fd850000d88074080247900b330802e0800f6b00330c8086080035b326378814ea8ce3401884d1644003a4a3868002a08181f9001ddc801802157c0006080269b0f8148801e053a3c0024080002b075c9c8020,
  0x8002ab011334804808020e7003e04805408008cb005c34807e0800e750057f080c65e317c00321f23a0004808021fb0415d0801c0805e13000a68801208003a104d9048008afca5400040aaafc001403cc2c004608008a5001db88170c46e68003c08013df06fb30802a05b24c005a08091270001e881b60831b2b00076c816202cdb80162216424004c3036b4001456e9840042080024b080025f009f11004601d2a4003201982000ee08084f7002c1c80ae1b4cc802ae08a330100004480ba086c41b000148800a080060d1fb30c80060800e1d0018d8800c0817d29000120801202c6dc007808000e31913c480686fcae4007e080017f1d36c082a6083ba1700038c8028080031d004c8c806808004e10dcf4c80340800137080018d05f485000e0800049108370802e18092400cca7313c000e080804b002ec081d8080082101c4708008157000002ea17ce400181d0eec0002,
  0x800c41037c8080c8024ef0002a043694001008011a70046a480320800cbb1a075880a6b4cec400924560c8001e073654001c354054001a08008510a9000804602ec140006d17a6808a06efd780018080306702b51880500880d8001c0800b9903d4a0808603bbf4002208103ed000510809c08000e5080012532b549000e8d0e0c0022c82188001402d0b00030080011b85fcf08016a9e1a4001402ff14000603c2500090080c17b000a108060069290003608001150373cc801007d40c003e4a8fa8000a08003f116c86c80fe02ab68003c2a3ce000dc08b99ed000018824891a40800660c934c00120801349005c388004080017f00c0608026080319f02446480a80804e170016ac814a080215902f0f0804c10d118038469b9d0000808000f101fc40800602a4fc002a080229d000aa0805e09915c0030,
  0x800eed127b1080940208f8001420fa4001020e3e540046080010d080025704e391004e0802c69009f6c82eeceda08040a08002f90aa9fc810608005c9017148803004633801201f8fd8003e14ce4c00121225780004080aa8d009a5080320800287258df4803c080016108004c700ff45009603f6c8007e080497300071c8034081a8f7000e04801439f80c000ccc0f94004c083d90300003c8026080011b018dc0801e01cc3400362abc1800160a3fef700000c802c23e84c006a080002908002f90582c100083fca90003408ed68f00001880680c86f8008e082c6710000b480143deadc007208011ef185c5080a808006c500980082dab4b75402900bb73c00220800511ac5348821e08002332df52480282f06c4001e70e7e000440eb92800160370ec00060805a01006ae080480917100020b5db900006080017f0800209019a3d006c0800e3b0024148016,
  0x800b9b9e8df4812e33abd0000c0800b9313d45880ca350424015e080d7a100024882ac03941001b07a495000360805a110007ac80407c1a6c002a0801ebb000c308030080031dc5901080b4100006b0f8928803c02abd0000602fafc00960800761551328818c080068511f94080140826b75000c58804e07720c006015b5240088236874000c417e9400de035658002408453a10000f0800e4dd6d400240512840364081ca030001bc8230080532301156480840c66ec00700809f2300018c8006150ff0005a0801387333d8c807a08006473180f8802a089d9c30000bc808403556c008a0472b8003a080512300344482060361180078552ab800a208002231f23a480341bafa4000c0800259080047f016c8d00120810ed900192080300800599021840808408004fd0191288002083a0a900019c801c08006df05220c806c0800c9d088af48002083cbd50002608048,
  0x800527684e48807e080177b00ff94805ed750200056081045d00057484386c1c6c010269644000120ce89c016008001df03549c803ea3aae0001008009f50099c080800800ddb0437c0801005a4200026019864024a080005308002dd0705c100680802635105b9080160800161027bc480080b4efc001c021cb4001e617c40000e021cc40024080476f000dac80460802f05015bd0803058e5100050080a5df003490801008000df0d4d30803608003051f1004801e080b69b001fc880507698f80310085e6a30001f8847008008cb9374688016080986b00030c80320802a6d0012e88016296acc001208048e500f708800e08011451680d48096080152b22d3c080b4b5dd680024055e10012c0800265006ce8800a0801337190dac81086258240018080277f000984801808187070001d480204741ac004c0801fd30696cc803002e6d4000c080dea1001c5c8008081dc6b00007c8064,
  0x20c16c004e0800907001c2080500800f29229ac0806c10c2680078088f88001608141370001a4832c1c72f40006024ef8001608000c50e0de480441af534002402170400ae11321000240800607006278802401ea000030294c2000288172f0001e0809d9700080480185dc2f4004e087338d00007881b81f7728031008022a304c4b8804e085e10b000144800808002ab00959c807008d8ac000c0808243000aec80385524540072080036d004cc0804e080321501f82c805a549650000a0807807004e6c8060080e653000264803208001990976d88190088f38016208010f30033b48026080051119a168803401f1a0003e08002f502b3fc8012288a00000cbf490800b820f0b8000e0859f9300029c803c098b04003a0800b23243ab0800202b86400340800595039f54801404bfbc003a080554f0002b8809c0805539007890808c,
  0x8090b900061c80540827fa9000c4c801e09aa0f7000010801608021e906a554800c05196c002a773808001e0c336c003c084d2c005608020270977488138080e8af003d58800608143450000bc80340800acf0c5c4c802c0800b934d97ec8072030968000a0736440006031d2800240800a1f00663080cc080ca690002288006080092b15b63480548845a400c80c960990000048046080022d08003b3007d8900e408002e301ec0080c0080385300558080080800a9700cd1080c408162a3000138803e080b3e3007b3483a660b8e0027c078ac8002c09b66d1000010802e08004eb036b648032283d900064080018d080020b0d72f9003c080012500d110808c080985100c4188058080fc2900049880185cd468003006b9b8000e81ed8c003608019fd002fb0802a0802069000a64801208023330018e88036080c8e70092bc800c08016550029e480ba081f75900028080520823e9100072c839812d3f400ac0800f070b44bc806c,
  0x739584005a084aecd000108800e0252d400600801541008f2c804c0801a7b00b9c4807ea4cfb8012208022e100f71c809a023a900050084a5070000b084060804c6100048c813e08001376fa18881280805975006e38801813c8b80006080080f0132ac8052080049300b7488014501e50003c080155f2818d8800c080050322382081240924480014080033b7f0f90806a08007bb06ad4c802a0800e7531c99880ba08012410130d4804242765003ba0804751006e4c815e01e2600006127de4000a0800e570024c0800e30239c001e544b28001608028ed0006cc8014080003b080007f09ff4d00ac0455ac006e0798a0003a169554003c0811881000c6c805c080033d00c73c8060080051729925480720800943004138805ac365d40076238bd8004810dfb80008081fda5001568810c0acec003020801c0901b44c82d406b55c01b8081a26f000cd4801e08021a1082358802a,
  0x8007ed003920801608020c5067b54803601d50800540802753001e608698080440b005ff08082044124004a5051d8004608028bd00e16c801207f3680014080006b0800125024201000a0872c4000602b860003e0811be100314c801c0800083038664802c3c43240082b8a190011408045410324a8801a01a54c0006a99a48003c08006c50631f080640205f8002c3bdd7000220c344400328519a800f00802beb001c5881562afb5c0004080546d01d88c8044023ad4002a0eccf802108c204802be1251f40046096bd0003c0803f590003a88056091f1fd000014801808216f7000bec800421621c0048080100301cb9c8008089fe8f00001c8034a2a47c0072570228009c08011a11ddd5080360803b530020ac8036021498003c165540002a08021dd00f7bc80f208025730089c8801604b93c0036080184301b2d080d2,
  0x510c400280806c2901434c8018041ebc004e3af7280066696cb400022e6a38003a0bb02c00c629f4780050081a5cd0002a880044ee070006e19c75c005a080014b6d1b00804c0800133019578801e080ef630056f480a80807e2b000984800208005091eb108802808009051cb9488110897a4806f60849eef00004c8004083b33300005480d8080119b45705c800606b058001408020510306b0803008099950046d080048f689800800303b80012480d8400e808006830025bc80120c93f00048080489b000780801208172e5000c0c805a08304c70001c8801e2a8a9c00060801c090a9e60801808001cd22d550800608116dd000f84800e7aa9e8005423f4e0003a0eab64000c08a8ca3000084800208006bb5ceed0801e0802c7704339480460805eaf0002b8804469d580004604bdbc005a01a4c0003c033d9800d408038990028608120,
  0x800acf8b240080121ec22c0022062568000808016f7003868805e0816c9900060c803c0804a6b001aac8014021604003608009f71103c0805e08ca8400381be524001002241c00a8080037700ff84800227f2200006080006d0445fc80764642c800849a0920000201a98400dc08045d90007d4806e0858f8010c08527050000f08428080556f01e56082760b7e0c0210b9e9dc00245969fc000a0800e17010b488042081ded300171c8038024cd4000401f44c00120c43c800260800035080006732549d003a080019905830880320801645000fec801608000e901aa1880180e5428001a100002b37e614809a45ea9000180802905006d808156048f6c002017818c0012c2ebb0009408023bf003348805001dd8800660800ae700922c823276e7f8025452baf0028e0807385001904817a0295400030080685d000220801e,
  0x8002835637ac8016550488002a080156b00101480d2080004f09acb0801408107770001588024080467b00134080102f9b20001e97c074000808040a300063480580831e0d0000b480f202da40003401b13800740ec81001b003335000f00801db3004810822808002f904af2082f408048a1003ae881441d68f0000408007270b0898805c08030850820f0805a080011900d69c803a071e98003601adcc00420800a1f00c6d8803c080aee30037e080060800ffb0011ac801208001e7007f50803c187728009c809dc0001808025cd01bab080121d88b4002a0800119080032b030a6900300ba97800081644f8003447a540000c0800ac103af08807e080015108002690637bd001422a9e4004008350fb00005480d4080896300025c80c408029d701962c806e08021950021e8808a08125050015948078019cb400700800ffd08b16485e405b774000a6103f8002408d0b910000308038,
  0x800239034fa4800608133d30000d8800e11189c0024080fceb0007048018080100f00c1b480480800f0b007abc807208127010002b0801c080028708003d701aaa900020727c400582e2fe4035008004690373fc807c0800aed008fdc803c082a3fd000624807e0803941000e8880e0019dc8036c05ee2000040801867018b8880385097b8000a0866f5f0001a4800c059d9c000c08000c541b92c80422fd9600044a8ae9800461c04dc001e3327300036d97b74009208021410028c080640806a2b005bc8801a0826b85000e3c801008c847d00003c803e08053fb014608808e04a6f4001408087cb00ded4813208059b3003700832e139fbc00c80801279001a1480ee080045500907883a4080ef710010d080241bbc7800b8030948002408000c52e455080124dd0fc00789dc6d4000c2475fc000e080501b000c28807e080694f012674803a0800eef009d38801e0800e5d0e63dc8014,
  0x80013db27eb0801803dec000a808145c9000c90802a23b8b40086080021d7dfdb0800a080018504df34805a08007b50086288024080069d003f0081bc035e6801d0309fe8001205c38c001e4acd880070188d4800060a3f3db00000c80200805b19003b9c805e08006833bf160801408037df007cb880540801e4910beb0811a2a36a403c448d524015e7174b8001c0397e000261e9fec0016080285d015408801a0821b9b0014ec8016526368001e0800cb335e74c804a09e55930000088010111b8801020800a6f003144802c067a3c00d208030370104188346080594d0008ac803c70911c000846226c0048080778100053c802229283000cc08daf801ce5d0e9403b008019ed037bec8046053a9000445459f80016036f3c000e084481f000080802e081b5ef000984801a080089b3c7df08016080555b00816c802408e7611000054803c,
  0x21d9c0022080112d16137080240803cf10248288026181ebc001c800b74009e16385800187a606800840809f0500233080104a0f10005408043cf03cd3880362133fc000c08007d3017a0c8086080eae5001cb88036080026506c61c806a081008d0014e880302b465800ce0804be3018fdc801e080388f02bea088c4029878001c085445d0001e0800e3709fc00423477400076186d8c000e0c69e8002808037ab001f08800c08015d701cad0803c115ba800782a50b8000e0294bc00280800d8b62895c8006080187d0206d08006142ddc003c0838ec002ac165780012080094d0086c480440800a93036e748010080612d0006fc8006080005908000890792c1002008023b10031008088247230000e080a729000314800a084036f0000c0803208049970135348010160a4c038025e2a4001c082fa11000354801a080025102bd508042080570500236c802e,
  0x80725500030c802008005d5002bdc80280801d63095bec8038080015d0d165c801e0800d13031310803608164a70000a4804e0801faf0011a8808208002ab080033d01be7d00260802ee7000e18801608004fd2e74e480540800059386bbc802c080036d008734800c080038f024be4857608012df11f8b882dc99c050000a4e1c2c000208669f5000038801e06fa1c001c0a3d7c00200806ceb000e1480e883e11c002c08bfbc30000948016081aad30000f0800e080009705c0cc80040800565063864804208032e9000858800e08328a50007ac8022941208000c08001af489a50808aca4334001ab2fc8801f80800f670456e8800aaaa51c00260f7f58004e0805957017f74806aa3fb780096083c9490002f4801857d68c012208008711017088450080094905fe4880e20801edd001bcc803609ec551000018802a73832400c6205818003c080001d082fe080200565a0001c080025701048880300808231000438804a,
  0x1fd34400049827dc001e082efaf0000c080420802cef0008348002080103f0010e8803c01a8c000b4180000d5b2a5880160805beb00192c811c083ccc004602fda8002408000bf033960803c08030230111a880e608086d7000d9c80f6080122319f37083fc02352802ac6f4160001001ab8000624ce5d4000c0a54c40022080c6f1000a20808065a320001c0800bcf02fd78806c080008308005d1021e110038080076d021860806cc969e8000a8ab4e400060823099000a38803619a934002a08011a1001008805a080033b03abcc8042617790000808009a31efb2080965916440046093f9c9000018800c08000c70775b0806c0806fbb008d7887ac0801433168fe08058033db0001808000e508005a701ce01001a16fcc4005a0800dbd001888807008941b90000d8806e08012fd005c74803a0802c09000528801408016b50067c08076080d86700192c807a08004812e7de0801c08006a301252880de,
  0x794a00068097b4470000108046024a74009e080074b012b08804c913e90000e0800d8500164c8028522d8c00420424800006080576100090c801208035e700cab080920a09dc00480800b7b0a391c80c02af78400640817995000e7c80b60a4563300000880e2095b14031a085fe3f00007081cc080028d013c9881d06f3c380018852d18001681f87c00540802d1f0009cc804239b1900036081023b00185480360800409081018800808824050000c8807808008c3ad12688004675630001e080144d297d4480560808777001018805a0807dbd00035c802208001f3007d108032a5ac7c00760815bbd00012080bc09a948003a0803551001254805a1df58000360638ac00020818ce3001bb0807e08024f500490c810c048f3c01b804d72c012408009d91184c481ee1e5e280088080247d004e48800e0fef5400220802429001098805c080811d0017c0801e,
  0x8032d100f810805004bcb000040808e91009648807a1cd48c005808003df1c5c6c80500ec7c4009c0800f6702516c803077065400280800ffb0015e4800c08291590000fc8042080becf002580800e08035dd034804801008004c7034bfc801e08050e3001d88800c027b700062131dac005a6cf2c8012608018e52302fc832a8e863800a60801df90cc27c82c00814b3900065c80600801feb008d7c8034054e0400de080002f0738d88018081013b000198800c08008050e466080260201f400040800a610091a48024c0feac0036019c68003008137fb0008e880502ffd2800ac080107319ab80801e080387d00c54c8042080666100f6c0801a080139d045b2480a80861bc001246ad980034081ab9f0005d080487069e0006e0803a79000fac8150082ff7d00044c844a10427002a00800065038db0808e08abdc000c04467c00420801e95043e18800c0800035080071306d5010030,
  0x815703000190803c020558003a0802681001b0c80a20800025080007f0a5001005c080b4c1001b8883ee08001cd0249e480ec22ccb40018080094f9c7b2c805a0229f0007c08013ed00925880261e1a54008403498400d014a4740020856a2c0046080de9d000c48801e08002ab080040f00bae5000c03fcfc00240cecac010407432400220800f53003c30808a02280c016e08002652c80e0803258b55c00de612100006c37b4180022059bec000c08059b301d87480080814d3700020c806a08a228700004880740800b8d00a40080761f134c06020800e270401f0800a591744000e7f9060000a0811eff00015c801a026408000c3c0e8000940803c850192a8802c01c900003c080023b05286880400800bb726e128803e0801d35000eec800a04cba8002c08041cb000ee0802813a7300056080085300445c8046080004f48e478800e28711c0046,
  0xcdb38c0022080101f32a3608110080026510b94082327b6c6c00b6172bd002ac080028d2cebc8804603e4fc0006080017f026a00809e07270c01fe08069430003c8801619acac004a1762e800225d6dec002a040d100012060d14001e080010d08004a901e8d1000808000a7030700803a0800a9703de84816a08799f7000028801208061b500047c8034c7086c0008080059301c3dc801006cdec008608001071bb45081420806f0d0177b480483a34f4001e080094f005220800208049d3003bb4804c0803cd1002b5c81ce0802047010e48822291a4cc00fc0801b651769ac8302085e06900002880761b19ec000e058460002a0800c4100313c8042081b6350001188082d42b3c005aa5de30000208003291164ec801001b5640002daed78000c08f1700030080dfb70009b080220805c4b0004a4800e900670002429f5e800280823c80164,
  0x5aa224004a1cd0b0005a3045dc00062425f0002a01d45c0030080124104f0cc804205bdc80054a04c30002e08017a5000e64808608100e1001f288040082d76300037880f8080a39f0002f8824cc77060001824a3d00046080099b315054806e14cee803f4080042d005160803608009c7917f04805a080201d01038080f00802e9d0004e0806001a3a000260746fc002a08000fb2497c080180802bcd07bfb0800a085d84b00015c8054726984004e08023dd00106880301a36e800060803b23015bdc80440acec4002e3cf79800c22dc7e40304565d64000e082ffbf0001c0802805fd300002080087100e98480180802ea3033a8480781360fc001e1558900018080f077003620802a080067900222480be0800fd30011d0802c08021b5008888802202a7bc000c0fa79400960810a030000f0804e088be6700002480180800277014c348020,
  0x80360500d3bc80248cfc94003e0815e51000248809c1c93600022533124059c0aa25400060b51cad000008804c2ad140008608003d103435480063dcfe80028080009569ade880260285d40066743ec000820803bb700b25c812004c17c00fc59b26c000207070000c608010912e53ec801e080121d01ee388030082f441000088802a02a5e4002a0197f0001c1d9e08005c0800655022cc08028cb0fd0001a080254f004a4480640477e400aa087028500002080100824fbb000480803c376ed8003208009a900fd54807c08002e70340a4800e31343001200800329035ed082440803afd00043884a0080011903a898801c0dd5b000960af4ac0012a43d00002a0805afd001a4c80206f4a540004435a74005a080137b018ed080f608e98c0026122138002808001f701162880d208008f503156c80086df8bc0058,
  0x8002ef01a1e8801808aed8004e08006070056cc8106086580032c17619801482559a800ec02074000220800871646e9c80662ecad000124b9abc00260800745018c408130080002b08004cd0b7d21003c285f1800183ee9f800020820db50010cc80180808edb003154804c0802c690220ec817003b8840082030c48010a1e340c00040812f2b0000e4807e080028d4aead0802c081052f00285880a20800a995927d480660246c80064668940005a0819d21000e64816e08165b30001508284080017f027398826a3824bc0118065e14002a080c5a7000b70804e0801bd10079a4801408004a9132eb4800a3eafa8003e081656b0000ac806008c23400f008001b163da8c801e080166d00c8208004106cc800800c82a800780807211008908804002bed800300a9ba80164080008901d78080660802f0500959c80340802cb3003aec8006080f18d000e408132,
  0xabe9100048215b200098c133900060a0cc10001608477b900008480a2135fc0012c082644d00094880d808001250800161072b2903980801ab90ac5f8803c26f3900090082b021000070804601d82c001a0802e850046f0800482e6a8003608020ef01a4548060080458f001bcc80600807faf003da4804a0801de10f717880720800aed002734804006567c00060801ca5000e588038129d58000a01b54c0068091450b000044810826fc6c049c080023b011e44831e6c85e000180a503000440801cb506cf38801c08009712166f080120802c870264cc80860800a49001940803c08011050026a8803a08049630004748030080253d00062480740a58bc0006080100f00a28080520ab2a9700000c800208000e908007f7010e59005808000bf080010f1e10c9005669b8cc000c08003b312486481f80fa2f400180c08ad3000004817807cc44005008101bf0013cc8004068f340078082550b00009c8032,
  0x8046010020d0807208078d3007344801a0809cf10039f880046357f0003029fdf0005a086d973000024800208009eb04fdd880220811f5100057c8006cae528004203ecc4004e16a3e8005c080374f0066d08594cd8208004cbba4f001be0870d770000dc80cc0801f010078ac8010080152b1483a48018073f7400080ea3dc000a070ab800200996580006080326f0008d4806408009f7075bac80120bc55000246310980018094ff8005a0802359000b4c80360803b590023e881b80210f80094080001718a740813402336802d08ef52801da1c70fc002a038e700058422400007e0814ddd0001ec80146f5a7400c408069010011c480180636e400380801795000fec8022160ef0004a080007f294c74802e49b780000e141d340096032978004e02209c00820806f85005208806c0806c5b0149408048,
  0x8933fb000030814a08003fd00aaf48230092c34100001c80180800b6f010394801608000b3080035b025801006c080a3af001c3880200800cc723fc0880342b6f8001fe6ca68c02880da0ac00084cc0dc0028150bc4000e041eb80024080028d007870801009da700092080023301994c809a04eac801080801efd029c8880ce02b6e400780800e210ddd0480040829ca100011480200832c3b00071c801c0810a1100024c803608007db0155d0800c186ee8005008085ff003e38805a031a5c056a88b71002520800b2902442480282fc604001e080a0b500e0408008080011b080046302e7b1005a0806b05002df4800a02143800126dc82400020473c000a00800da30ff30080124d3334000c065e740030080269b003d2c80321c70000054083da4100026880061781bc000a074838000c40e060006c08010730e1f7880268eab24000a080c119004cf8800c,
  0x1644880106041e7401b80802329007c9c80160bde1000243800003546418800e080a7590057f4807e08001b700b8f08024080043f009aa88042080229f001edc803c0c574c008415bcfc00d2080035f005900801608005cf3b7564801a080115f06176080124f30f40040097134009c0800b1b016cbc80360802c5900097880322159cc0030080328d008f0c823e024af8001253526c00140806e4500e734801608119cb0002a0801e08001b101623c80360800089080008b1b99d90014081138100011081c6080022d00bd3c807e01c93800380804b0d001ad880d008009550032e8819a05571400100805e8b003dec80c20800d0300d2e080d20bccd400d805bffc015a0807a650174488008080305b00cfb8804c020070000212549400640804c15002b5c80089cb7140070023c94011008003f50188b480c00914ffb00002c801c1570ec000c4eabfc000e080006d042b48804c,
  0x8029870056a48082080120d0722b8800808000e502aea88042567d0c004282c490000c08645dd000128808e25f5cc0006bbef90003601a0c4003008ad5c1000084801e08006c5389ec8808a08b4e5700003c801803ce1c00e408005ad7bd4348042189948002c08004e1068200803a3d89840066089ef650000c08246080010102cd9c8518082f3bd0004dc805e0800aa901eb28800808005d14b1c48800a98cc04007a98cbd0005a0801459000c2c8064c310ec002003952c0046082e48f000108800e0800f4301540480060316c0005e03471c001a08004450aea30800a08022e50175a4801408d334003c080044300b63c803c1b5fcc001c080c5d700521480080807f6300977c80840197ec002808088430092c4805a036690001e3efe74001a08024df038f2082fe08013ff001d1c803842b7c4000a08001df080022d0126610012083d7a10003548054041a2400ce,
  0x80174101cc7083520808f71005ea48036068e800066080022d1266e480260819649000808802401cc6000363bc36c00120ebaf0001c068e68003c08000e3080016101146100cc0a0818001e08036af00225c80600800089057e1c809c08059990010d48038080a8c7000154807c02258400e654e4a00018080701f0010f080062b445c00247d4f74002a19d528003c059f9000580800509231ea080ae3db5dc000e080409100d378805e0800c07002754802008169fd0000ac81bc1f5fd40306736fd803960b138c00461da8d00030036c30003c08006110600a880320800d8d197914800608111df000bf8800a08023a700cb0480da2475a0003a14aa1400180800dff022d0480144ae5940006a199d800581a61780084086c6d10000f0806e084137d000064802260bf1000120813c1b003d5c801e761d900056081d8cf0000a4800c,
  0x5cb680050d21bb80090587c780016c1158c003608212b300012080aa08100b10002b480420803941000ff8807608005a78e9fec801205be78002004451800420808ad70047fc807e08ee35500005880cc9177e00168d81a50008408025f703c48881a2080245f019d4c80b4019a3400180800eb900168c801213c42800660806c7d00bcdc80ec51dc6c006a07e87000723cd47c000208018ad067408803692e534001c57bc7c006e0802fab03b4388154080759d0053408254030328016e080345503fb3c80120837de90005f8802a1a0f3c005801e06c008a080048100d980800c6e37d8007408002950080808028065190000604bb34005002a28c00760800c6d60eef8801408006170548b0801623d33c02362dbe780018080350906a68880b80bad080048080135701bfa88018080179f0761588054083f4330001508320,
  0x80041b0c32a080560801de10017d480040ac7f400720ab76800a408000e50800755016181006408065800f208023c5038f8c816840fcdc00e4029c6c005208084f70133688014045370002e080cf9d0001a48018070d7c00560800779031a388004085a5f90001b0801808001df397e0080540815b77000288801407cb10022c08000b508001250a3c69034411f6b0000608000e904f45c80ac080017523b56c80080800923006cd4800402607c006e082fe550001e8802e0209f40014d34cbc00040809e470063fc803641b500006608003cb50661c819206a8f003660800107080014b344c65000808211a900076c801e086ed8f000028801208034d30058e4802e0224b8000802c9c8000603689c000a08262430006d8802cb8bf70007608026150503ac8014080a4d500100480cc08444d10001e481c808018130072c482e2d08bb000604ad6d00010c03c3000540806b5701c2d88018,
  0x1efe200058080004f0a23f0812e08001c108003fb01d9250012080134500b590800408041bd03c588800608013c3015144800202d3c800be082fd1d0002ac80440800f7f170944803a02c3a0003208007c90db824800c06a6e400a80dcc9c0010080068510d1fc80540802267017c4c802055ab0400a213e698003c0801145002230807e0d5c4c0054bbae6400de08022a3003e9084fc08074ab011b98804408103e1000d90801801a480000a78fa44004408099d70003ac804608002e300700880c60a0c08100000c817608010a30049a08046080074b052af48122477a90000c0803ebd00ddd8806a08115d900021c80266c4ad800180b5d7c1000008801202b714001ed97a380034416760004808000fb0800301039571001808007b500c42080965a372c002022ea0c0072a2a970006a08006b9003e1c80de0807e79009fc0841608022030d4cbc809a056ca00098080766f0010d08028,
  0x5660340062080136901c858810601d3ac00320825e11000ea8806408646d30000c0804208001a32ed2a481d00e442406900802e0d0072f48076080037100aef0805c0a1ea800124b955c0052100001d5357d08026035324003c98de54001c0807f430008ac802a08157990018c0803c24e5f800303500e80008080ca01004aa88016080072700468c801e468cf0004e0812805000234800e146d08001c08001eb080042701ab81002a04bd44003ccac65c002a08207170007e0804a091ac4900002c80280851f4d000354803226bf18001e5b0c1c000c941ac4000a9fdcb000121688dc006611f1c0001e080c02900030c80541157ac00120800593043728817a08062ad00567c800c08b13403480802c9f00066c84980800bb7005b74801808001b73dc0148014234b54001263fb5000180801d95005ec08012081d47900070c8012021b38000c,
  0x8019fd0011b8802c02d2b0002a0800a311ed264803a0db7f800143323000048080062331e6108028082390f0001e0806c18e1a8002a080d6d9005ba4807a08009a300da008034d1e338012c0813c0001a0800eed0348dc80360302e00030622fc0001238a3740012087e431000038800c08027ef0b2de08076031b9c007205b8f000060801d7d01acc4814a080191b005130812201dcec01ce080574d018010800408000e908002410ac609006208003130c36dc8082080040700e34081b81695d0001008005770036f080020831fbd0000dc803608000c1080037303644102b8023f5001b6080047f08005e70060c5004208000d3076820802e07434c000c0801fd305e9bc80024463c8000a080279b04d754801a08899570000a0801c0800de7002dd8800c080038f9a5c9080269de844006a02943000368e7244009008141d90012e4809e099f98007033c07800201bcf280046,
  0xf7350005c080f1b70045c880100805dc1001548805c08011a1018920801607931402300815db1000d5482aa0800bb790168080540838cd70000a8803c0800a610139e0803e0a2b8400040800d4f503a54801a257c68001e08024a100411480760800aab001c808090080262704bc6080020800c31187d2c8004056ae40024816ef400300802a8b002e14801a080131911ce1880420cd50400d808001fd008b2480ea0800083044e90822e053c24053447f87c0004040e54000208043e100d16080160801d53035ba480560801df9000f8880060802947000b3c8028689a54000e22f130001808002390069e080b2087b52900003c802a301a2800da0800aed0020bc802a080cb0500026080240a275390000088022080c3ad00018c804216ba500006080826100158480600240cc001e04c60800081cc5f800d6080c34f00023481aa2b6ea803263198bc028608015cd2d2ee080cc,
  0x6d2b10004408002e31f1648804608039dd0198fc801e080001108001375a7081000e082b9bd0004b4800a34be70004e25931400320907f0001608168ef0002dc80bc19075c0136029ac002b410001150390e88022039c6c003e0214580184217e900014080881b00996880060966c4001e4ca420003c550d0802a60800a4905f4148016082a26900009080600276f0000e1b80d4002e080079d2427788020080153d1f4768800a07cbe401040807b0100104c8034ad7f9c00f6080177b0417a8811064d79802da081ad40002082f36b00007080123dfa6c006c066c7400b29f51900018023a60002008e193b000020801e0812d55000be4802e08052610082c8803c080037706f09080ae5b09ec004e08009ad101568800808167cb0014c880580836f55000228800e0822ca500095c8010d8c99c00741dc954028e23c5780214,
  0xc25a4007e0800595041760820c080029308ca388082dc0c7400cc023e4401d40817fb30005dc800e0906b5300005880b20800be11ad65480986426c4006a0800ce51c0d40800e417c7c001e08041210003b8803a0a1e44007a08001991616008082137fdc0018080dfb7003e6480aa0821215000a48801e01ecac0028080007f0800083948775005608005cb03e2c080e40841fbf00006880660801a51005f548046080017b934aa0809c08055f3003228800858616800220800017212de480c63919f800026041ec000c0803199016e14805408272990007c48052114ae0006ea2b9e400cc8e23f4004e02fbd003dc0807bf10018d8847c11e4e000700800cc7139200806c0ce208000c0acad0001e08000b509b2bc801839c14400440803af3000494800a080025708002bd01012900080356380018933b9800041a1b40008c0842821000038814230e10c002a,
  0x800cbb04d3c4805a08789950001808024080003b080010106efb9001a6574fc0018022e040022077c70005c0815cd70004a880040f6ed0001e0806011006e1c80380895d2900002c803a08002f90057f0803c6d144800600802b33004b1881ec080e90b000960801831e3f0008a2925e4001e080021d09c0608050080004f02ee8080065cfc14002a080ae05001720801c0403c8001804ad480020821168001e080644900345482e81a2f1c00180802c17000db480580ff5dc0044080ed9500163c805e0334f80080080031d0800425004ad9003408006830022e080ec0806079000688828e08005db0037c48046062fa00014081c277000b3882fa3a793c002808014e3018b948012afd730001208116e7001fa4805c0801d7100635c8046081ee1b000798800c0208b000080800f4f0196c0801c083813d000078802c08013df02fb10804c08001612d241880b40800713016cb08032097b1c0058,
  0x800335010c2080c6080006508000ad042ef5003e042e7800300800151073228803c08013912657c0801e02f284002808001a501b21c801a080188f21cd008010252ba0006e0800bcf01eadc801e0800449010568800406354000921f71c40160080150b0070ec82be080315d0085e081da22b9cc006001e80400a408670d500018480187fd11c000c338a0400180805e4901fd44804021dd7c002608001eb00bc2080123ba674000c2d7f1c0078a3dedc001c08001b720a12c80a2080259d0062e8815840e608005a08018c7022cfc802208001758116b0800602a20400620802ecd001940806c036088003c036bf00192071a440016080011b01c1a080309c6fc0005c6f4e580036083e98900004c80fc0c85b40292080015b01350080060cd05c036e086f9890000f8800604f30c00100c3b4c005a9831d80078080091d009e28808a,
  0x248b08033c8dba30004e3c55d400144032d40006080001f0872e08060043b20002a03fd940084083677b00025c802808000a3080011b1068fd00120a7130000808003ad0067c0803604074400040c49bc00185cc634003e08039b30021e0806c0e2d78007812447800120801f010009748012080025931f57080280600c0001a08752d1000094802e080211301275080543685c800a8080ba410001f8804409c4f00058080025708004c7012781000c061008000e1b73ac007208001eba37eb880665e49e40036268f100036085266700028c80340800340020389864007810a8e4017e0801633000e70817c0fbc38006a0800097018c5480a803f924020a08029e904ec0082e807bbd00056080013d04d774802834bda4002c0800859001d0c800a6cf888001408001c100c52080120ae1f400ac1dbc2c0042,
  0x805c7700703c805a040b9800540800c5f59bc108016214c8c007e08310df000438811a1add5c014006586401f628c09802ae022dbc004808256ff0003ec811e08b12e9000060803c08001390800557023a49002a178374005a08006d9003de0803e0206ec003a08000610368d0800e08000f1080016102abed00180813a59001184800a0802c0f0007b080c0080319900087080500800049047f90808a08040b70017b4804608a9be500009081563c936c021e08009251a5858824004497800b8080035f007d88801207ecfc00623e1b9000461b99cc0032181ee000425ee3d400d80803fd300472c80580800175475ac480682963740028daf85c013e08008f55726a080141da628005a01adc40016784f68003008000e30b4e88804e08013f909dca4801426fce4001818121400340804b1f01ebac815808660a100010c800a4e9e88007a0800125046244835e,
  0x801655007b98809a22ae14019812cc84021e775ec80076081cd930001bc8014c7a474005a2b27f00010082270b000270800c080107936850880660802683002e74807408017e100a784801803d484000a6d6ec00074158558007e0822df900007c81fc591abc009e0803c89022cb880ee080041b004494820c08008ef03817c80a208003df0070708090082803d0002f080340807e350037c8803c0802f090008708032080107b4bbaf4801c0801f9705eeb4800c07506c005408116b90016d481b608000a70800527024ca9000c0801ba701a3708014041278004e1966c400760f63600008037c70001e050cb4004608003c708f44881a64492c402d431332c01b2080118d00c610809c03015800c41288b0006c0c667800021f91cc005a08038530046a080700802c2f000c00803008004cd749be0800e080204d036bbc803a037a70004e0807d530004748044,
  0x80c9790037d4830c08000c7080017f014995028e093f8ef0000188054080025f080051700f63100200800dfd0038b0801c2707980032043edc00480871a8f000034808203ec40004e02730c0062080009d09ede0802808003013e4630803208106d90014b4809608001b113ad808016080538f000f5480420800aa90044d0801a0872af900013c802865f13c002c36a42c007208001bbbe157082ee0dbcbc00520e45d000360800ec30014c4800208074a7005aa080127d4ddc005e08006f100fcc0811608003cb080040f0099d5020a0800d5555f100819208053e900223480720802f570371a880a0080082700973880240800de502e8f0800e08009f53ff074800408006d907acdc80080801bd9001c8480766e24d00032665a8c0004080010f0546e4803808003132d805480ca04fce0001808047b100033080360800a7b0038c480063ac518001808005d50029e8800c08001cf00a410800c08176b30007c880240817fdd000390805008001af1446d0800c,
  0x1b91c004614e080010e082494d000c0c821c3bc40c002c659e84000c0804f870132c48030080033501a3d48046080138701aa3080060801cc90889d4803808005110221bc8006024838000a0802627000744801e1000007d60128801e78a794004a141178002408044090064a0800a085f69900012c80c80804ac30292fc806402178c024208014d50083f0843e53c11c001e452bb8000a0800fa700185480300246b40008cc29b400280800d81046adc808008012970018a48162080006b11db20c06608000b501c25c80120809bdd000d3080100af290006005abd0004e08008e921926480841b188400307bb19c00b401dacc001a08007cd006e908004080028d02efc8806c080044302bc50808c5323e8002204062c00a808003130cd83c801408c763f000034806a0800b9308611882ae24ca2400061417c0000403a488001a080121d095ccc807c,
  0x131494000616121000061ce61c0012080047f8b1de0804608006a3008574802a07e780006e080e1d1001b74830008002ef00895481b6080055105cf0881ced2284c00100800cf10056c480061feab0006c086a7bd000138804e021534001e08060650003c080620c5228d000004804008029ab006f0c80aa0804a45000d78808408001370112a081320801d8906e08c8190080008b46ddcc800208011ab008be8804690e42400488aae24001a08006a30706e880b808008f500c2e8806808385800040201000012080116f0053ac804860ea540002080263b001678802461d0000022080280d025a0480180217d400420800df304bb588024080001d1f6bc0c1d62671f4037808ec94014e041e68006e08006fd033904802808006b904a094800208005d50d52f8801cb78e20002a047f64000608001a5080044f0198c10020037180001e217a44003a0800175080017f06f2710062,
  0x3fd5c00f60827ad5000420800202e48c00b408000fb08866c803a08000891871408020080139f019f0080706a79a0005c10f558000408001a30dc5608002080063d007a44800c0238dc000c080a49b000c8c807808088d3006e6c804e361a6000b4080c7a50001a88012081e029001aa480581000035602ea48024128e4400060f8bb0005c0800923007ce8802a0802c41057004815a0800167080018d090331010286115c0182080016108001a301a309028008007d30cd03881500800f1702f5088176080003b056f9c80240d21040030228a9c0004080ad4500015c805008006470f16348012080f35b0004d880a208085e10135a480280801f5102661c80081e871400280731f4002c033f1c00ae080089f006aa0801008076c3000a8080ce0809e2d0014b4802208000830274e08078080bb27001530806c20566800ec6893000034080002b517458813e08018c1002bec80b002eb2c006a080d02100151881a6,
  0x24fe5c003a6c75f0012c0d7b68007a1b6254000c3cf12400220801615098b08803e080455502ebbc804e080f863001cf0806008004bd14b070805e080217d0eee548018080594b01e36c80020a01c000060969609000014804e3fc878004852f9b8003a08013911ada44802001de0c0108043eec0010087a1400a20800049080008b04cf2101fe10f38c04262af13800260805f33004184803a08000d3034f0880260802c9f00055480160203a000ae047f1c0008057bec002408001b1015dac805ad95028004008001b7117c48830008001eb030408801401bfd00036086e84f000034803c0800833571454803008fd14001e406f10000a25b5dc0008080013313162c80180625940006d245b0006603b20c002e029e0800aa407fb400420a37d07000010801e3b951c009a1e6480031208008e10b9e4480a8,
  0x800d1f005624810e08fa880010080004f080007f1c6ff90056263a5c001803482c00040808f690059f483026cfd10004e13c9b4000c0d74f4000c0803b2d001c24806a4ba9b000c202995c01ea080016100ba78801a01f8c400180801367051934809a0363000318039b70004e024204001e908028000608063c5000d4480860800089100520801e0800ef95f02cc809c08ca919000034804608046cf0040e080142d0728002235fb2c0002133670004808046010114a0805208b8f03000024814412c42c04440800049d3a52c802013c94c002e2fba1000480249000002c329fc0070080658f00048c802608004b100e2308006080033b0458b480240801e4f0b8ba4800aa2aed800320800161080020900a87d001e080107902034880400800fb5046188807a080025f00797c804e06fc88062e08000670506f48036080401b00a3508008914660001e,
  0x800269005ce48018040b5c00243b3b8400ae08009eb005840804027e64000060801d1b03cdec80ec080064d013f24807204b718005a08005b30134e4805e0803ab703c948802c56de5000660801147471f3481620800b3f13532080642b4ad80002045e5c007c0804a2301c3148056080f4df002530800a0800c950ea2f4807a0b9ae8016608001a308007e100bcad012605079004c2146d5400422ebf18001e087afc900018c802c08000d308001c9027a0d003007493c003c3de94c005a096ed800580800a7f006e58804235375400260c01b8001008001cf026448800e08085630076e4802a4c7ba8003ac2d44400020890ef3000020807208001af4e8254800608025e1003b50807e17cadc001e733fe8003410002651871108002085430b00004c80a60800083772e00803e080006702747c80246dfe2c00c00dda2c00041e5364000e0800239a09b088072,
  0x8010a30168788246080010f0de93c8030783c3c0020389a74001608002dd0ebad080261296dc0048082ba0900028c801e0842cdd000188805808000ad032a4880ce550d9c0010082955b000aec80c29a5a5800065bea34000604957000760ce0c4000c08042290254f4806e54bd70009a8d8e740470426b0c0018080051b00f52c801c4477d40030043b0c00980d98c4006413c47c0002404d88004008007450050b8809808000f108001cf05fd9900d0080541100abd88284080041b081e0080340800bcf00466880180800d030014888048080de5b003f48805c08013c300562080061813c4000a080007f14ac00800e125fe4001c08007c9815c04800e0265d0003613ae6c00640821c5300063c80021377e802da080050303519c83720351c00078080110b0dea50800c0802f6f01be8880240800c5f013a10800e632eac00100b976c0050,
  0x8004090540a880f8080035f08a2a8806c4a86c0015412eb98003e0800bcb00185c800a08002510f85f88020022f78000408002090204c0800c08005db00ebc8806c080094d099a5080ae080afd5005e1480260802665058b8880700882a8031408007cd0a31608036019c0c006c20e90c003a080567500a3988018082839f000e28815e0811881000c2c8220085f740056080150b000e5080460be6ec004a5292d000a6083735100039c80500800641411de48100080010da6bf6c8002080147500560080160801dd700186c80c6290f58003c263a30005608006f704f12c80726f854000ba0917f67000034801608004550050a080d4080064d5779b882620f9b94048802b42c001c0800a31bafc0c800edaabf0000608050e300265c801808001011742448082080078b105c90806e6ff14c0004080098900d554807408026ad00092c8076083b747000048802a03129c0054080147106c8dc802a,
  0x5ebb04011c0800b2912fba481960801b65001d8880f2080d82b0065fc80520350d0008c2299b800420835ff500006481da0807e0100040080d60800c2f03d4c4801401e6ec00660801c550026208076080156b008fdc801e0800167ae2c5880140a19ca300001080040219780012080215f0c9edc802608000a7080025102ff99007c0501600006080cee7002c1c811008011591ed9e4803002c1ac0096080044f126e08802e080026903680481760412a001c85d9f5000280804c79008f40801893d0b0002a08004d5453bac801827948c017608001a5080059501ae610480080591b00122080a0193f200018090b6eb000030803c069a680008080d3c9000b78802409a679d000020800c080ebc10068d880480805bc9008798807e080f8350001e4800a02c568000e08001b70ebb5c801014c334000c73709400189a82dc001e0801ea1035928805408027770132c080360b5d9400329829300034,
  0x80009d5a22e0803e080127311f5e48054080457700179c8006298f10003c0800a814f0718803a08031030019bc800c01bc9c00120802273079ff880780c6768005a058bfc003e0817077000cf8801c08004bd00d23080f20864ac0186058c0002921db5fc01e23de5c800fa080688700e13c80260801529015ef8802e0800e7d001434800e0800a850223608060080179504f5a0801008007bb01c980806c082a6ad00076880020802c93023dac800a0800a9707f710800e0ba4b9f000004805a08003cb00554080289e11b000441b3598009c080061701259080660330f4003a080148d0045f081da01d454001e080016f014b8080144793a8001201d18c00349a88f4005a08018c700e4d880144781b0002a080183714ec0c804c40f164002c0800761009fd48042084c66f0001188046080197901c9bc80ae01efc000b00820903000460807c06604800c80846dab0000e8820e,
  0x2486c00fc08041ab0006bc83a008018f50022bc8012517110000e0801c4b0174dc801816304c001608005930043088036080017f02334c801e0801d7100ce708054520998006e081c38500154480be08023a7001fb0801e0af3a4001e6ae64800180800eef01e138801408006df066c808034080f79d0003a8810e0802acd00ec1c8036280950000c0800be906f798804a08008210c84448054184f2401420800a2101ff6880500807957001478804808115d9000818804208039b302d13486a608002511d8698804815d66800b0041b880054273c2000060828115000544801608042dd001d8880140800e5d043e408034119cb8000c31b0c0001208003a1017934802421c44400c80ba934001e037228000a08008ef054b7c8020082f64003a261e400098029bd0002825cec001585b2b3000103fea30000e0801ce1007234807260f6700028,
  0x7651c001c0801b9d0017ac803e195f68000a08391f100005480020800f5b0030e080240802905003728805a080064932af8c8004151794003018d284008408036af000b1c80861b00980022568ecc0038080011508004bd0104bd00520800035080029306c1b10008080664101750080a030d5c0000e080068500e51c8016080012500f67880ae080013d04c70480a410042c004c0855a53000324810a01a528009c0800ffd3afcf0803c085a9710000c8859e080004f93483c80b40811da10001d4802425b33c0056080507700046080fa08055e700738c80140d8dc4004e03c418001e0800b8d0d29f4802a038f1800ee080003508001510561cd0006080061101335080420ae2f4002619ce200024047218002e12ce4c000e0604600006c154e4006c081646b00124c802e082523b000060801e2b787400e057e56c011e112938013e080136d0081e480b60800407763640817a,
  0x6f36600020080002f080010f051c21001c080059500bda880d80833b1d0004f8800e064e8c006608008a50131f0800a097cd4000c08003cbd8d2848060080006b0b8a34800ed20d2800dc083c8e9000210800682fa4c000c08030fd05510480f20449d805100801b470136d880ca01e474004e0802c5700088880201cd888008e08038c501ee9480087c1bcc005e08010690105f0804208003fb0800851004075001891281c001e080d91b0008a080545e76b8003e07fdb4005a4954580004b3ae40001208025cd004b54807402497c00102ca6240036080025f030d9880fc18000076eaff080720857cc50001bc807808005810081cc804a080279b025e98800608001910095e4806c026e9c012a08061910002d0871a080162516788c801a082a0800040801aff016c20800e02813c003008001f713f98480521d160000265c2f9c000408012711aabc4806808013370298fc8018,
  0x811a3d004474804ca4f22c004a08002f50d433880041b94b00042024da40044169f0c0046a32228004e9c974400360247500006080048b096bf4801e30b268002cb8c0d0004650496c001e0801025000ee8860008010f3029478811ca577900112097964700000c811c124a7400307a3b7c007014e38c008a08778000ea377304001840e0cc0002039d28000c08023f9053ce0802e080eb0100024c800e08001cf1156a8800609f214000a080636d000b88803c061d10000e080017f360d0c800a08026b30011a080382364b000a2083fa6900017c801e0262f0003a08a6eef000054805008031c7000b2484f0080ba2900024c80800811aef00015480d6170c70001a02dfdc0018673fac007c081e5b1000e7c81880804e3500053c80fc08b7d40010080004306e1b480060800b3f2f37008044084733f000088804c,
  0x8097d3005a248042080009d0800115018ee9027807fc4800104097b8005c08004070050f0802a08006495a928484126d8df8017009c055f000008801e09469400302fbffc00162317b00080080004f08000616f6ad1000a06d59c0066080074b187350803e01a6d400240800a21146edc80180fccd4001c080de2900405c80120c68400012080759d000234801e02a720005c7b6038003a0e38d400240800e5700534c801e080008308001074385d102361cdb1c00345e8d74068c1e5c8c003c080654d003af4801e080010d09dab08024080089b014638803a3d7c4c0044096e9c003408028030031bc80060ec68800480800d4f0c0918800e08009551ce21480760402c00096060c54005008051f700052c8046080015b0492d88020cb5b68009c080006d068150803a0806b950004d4800c08007f7096a8c80300805827000d14803808024bb00ac84805e08001cf042318801a,
  0x8001331cf96880420817711002ba48026080653f0012688042081a6d70010c4802406b0ec00300813b2f0001648034095d3c0012080033d080051b008a6100c02299e000a8080030500b01082780997cd70000208196080cf19004d9483ec0801b830dd30c803c0878a5700002c808a5e3c900012089da3b0000648022a48638001a1744f4003a080085306294080480813429003b10803608000df08757c800e0811ca5000dd88072080097700e834803c0800ffd04e344804e06c61000120800c11002e24800408024850db474801a0801bf716ef70800a0476dc002a08075f5004b788072080195b027fe4802613e158004608f2740098034eec04d4080002908000354050c50072083ab00072028784000a08018671a4738800e09e3b4000a26dfd8007e0810229005cc4801e0804b1f000630808c376a0800280800e0925792880060802ac50bcc1c8036b9169000ae080139d00f87c8044072fc400b8,
  0x1bac340172081e2f5000b58811c0a63cbd00001080c004451000b2598aac004e08005d1252ab0803c75f8280084829b3000741c49d800241660a000b2696f6c00080802d430141f480fa08047350046c8835408002953cbfd0802608008ad00364c8022082b2f7000180801e26076c016e38998801fe042d74002c0800e21002434806c0c92335000004801c080531500486c800208128dd003400802402aad8007c9f00c00032362a6400241ffb8c000c69d8a4005208157c3000d388182087e5230000a4806608023a70c8a28807208227c900065c8040080079d01446c803808005ab0e8d2c82a408000fb04ccd483020800329005ac8819c8840d000300800c250051908030a4a2d00002057a1c0018351064001e08302f90004008040080157d0f9480805a46b69c00480806c91000c6c803e080085d01ab40801c080c3170008e88002713d14002e,
  0x8281f5000270800808008bd16f4c0802e08003b3007d1c8002060220000c497b8800240800151112a00802e70311c00aa0805dfd002ef0806c080326f002f48811a081f13b00104c842008005950140b48082102c00002c0804a8f000598801e02cfcc004202ac3800ac0800821373650801426a478015c08202a50014f0801c0e7318000e0542e400340d11e4001e4ce3a8000e08014e300f7548046080864100621081eea4903c000a08017090026a0803c0804b590023e8808408000ad016920801e080a27d000444801208002e301b5408024080a9d9001548819ab73adc00820814a010011408290082bac900016080c67d82d4005808002579f9cb4801208069c1006e40800c08fd180032081c6d500067c8034ce439c002617d8b0003c0cee7801180800377005118806c084a3ff0003308054b367d8001408006fb03bcc080b253d84c003c080051b02a77480bc,
  0x80e5a5001458803c5a81f0002401a5980066080015d00d85481380f7d340014080244103bb1c80280bf994004e048a08000e03d1cc001e0805d19023da080241338c8003c0803b2d0158608040080021d95d2a0803609268b10000248014081e70100023c805e168930002a080fc6d000cb480cc2bb8c401c43c8ad401c60804e790004508222ab84fc002011f7f4000c60472c001e17cab800460804bbf000bdc811c085717b00025c8162080014b163d3081cc0800ac12bdc28801a6bb4d4007006705c0002080048b006100802a07badc00222cfe680002a0099c003402636400d4080a31f001ba482ec08001eb045cfc81ca0bed98000408001f7741660806c555948007e671244001a0800c114f5dd880a60807e710003fc8018ab8784009ea66d200064080059500283883b408001f300f2d08044080074506ea88804c,
  0x8666c7000050802208079250006fc80ea0800f25011b0880ba0cc74406cc080229d06c8c4802c0817e33001484800404362c00080802db302806480280806b27004c2c800208045f70018b8803a0db27c004a088b2e3000100807e08003290100f480782c313400120800c5b0029b0803608002090073c48078a02ca4002a08068ef0016408004080119b0011b8803808000a308000bf6eb50900220807f6100096c8078082bf2700024c8074031bbc005e719910000e08021d70016dc808a4946c0001e0854440034034a040020236c9c0042086830b000028813e08ab8401f0080114709eb44801208024f70035b880380ac80ab000008802829cad8001a01ba2400248d9e9c037e0801dd7016820806004e52001740807655000808809cc9e5400040080008b114240800c01f548001808009554c9d58802a0666fc002a95307000448fcf7800ee08408fb00009c8072,
  0x80519700eeec803008006a1158ba48062943d60001c22117800200677780012b43314002a01f45000180800493007640801e08001df04429c800a080006708003fb044fd1002c04ce6801a408006b937463084d40800d8d001258808283c7cc003c0852a29000054801a07bea80004080a6ff0066f0801e622c2c004208002e70b5b30802a08028db0840248014081c6f700046c8046080531d00361880080800f470a697880760807267001d94814606ef200054080061f08bfa8806408039bb0092d0803e08014a10021ac80d208013eb2d16d0807808000fb376ea0808e44646c002008063ef001b2c804003f21c00360805975000678801e2fe0d400440352b4000422f1ac001808001c901389c807e0816cc10029a0807408090fd00b01880120c5e1c00160f01680030080812f0023e8800e4dddcc01aa0817fd10007188040188c28001480b1b000c451e838005c,
  0x8000290f00608012b47a1c005c030bcc001e0800679003de88066285e540028065c94001a08004d5042ec8807008000c50849a8803c0233a0001a72e524000a08038c900ce28803608001a50213b480c01d7fe4004a080060d0118d880480ba748000c06cfd0001c064cf8005c080df2b00760080dc0800c250098e882f4080161b2506e08048080044f779d9080781e41a000140831a570000c8801e2825e4016009688d700000c80300851c4009e020ea0012406e208002c043d8000600800083080026b02d64141ae02f18400540802027006bc48062d79ff8007e0ecd44009a0c88f80024080298700d08080500803ebf013be08028080064974001082701259100062080025f04478c8094210e040360080c25300015c80020763000010080028d0268e08002080038f038cb4801e286be0004e0801337000d0c803024cf140010,
  0x110328002c08002a545901080822c64b4004e08017b901c170801e0803d430012cc803e5db9c8009c283ca0000c951718002a167414007801add400280806bbf00123c801e270438001e0808ef70002f4801208471dd000048805c08003fd015f208010080002507134080020811557000bbc80480855955000094808a08008ad09485880242e3d900022897a2c009608064430166e0805a05430c005c080040f0210c4804605db58032408000ad11316082d01dc880017c0812480004b62980000c15ab480006862c5c001419706c001e0800565009808803608276f100005c80641ce4440026080025905285880340802cb70761d08050080021d0676d080ee08051e3001074801a080051b20bf60801ebfe9940028080ad0500063c803623bc080020080413b0159b883309e54a8014819243801b8080d0ff001948824a0801a0500b9ac808a,
  0x802141015944807629bc38002a0805afb00543c80080ba52c000a0801777002490801281c564001408189ef0011cc803c478d0c0034080269f001dc4804eb78d18000e08006ad2331bc80100952bc002086fc2c003a069b88003e38cb4c009401ba8c02460800cc7022998840a80557c004008084f100150c802a51ebe00002092c1fd000044800630eb10001e03331c002a0800e6b003d4080ae080460900d70c8012080087102fb40801c72319800301ced08006e08026830014e480520570a8010e100001308000619add3d00080384bc005489bf9c002e248838002c21902000240805c0b00ec38803408293a50000f08332392c84001e0808eab006dd0805e0e9acc00e63400b8001e08061b50002cc837008053db0011c480600800dcd051d8c800601d9a000ce030e44001811458c0028d25de4007e,
  0x1afd0000c07423800380680d8001e08007550355ac8018687d54002201bd380090080015d080068500a7e9000c080095f08cb8080080388f0001019d31000ec1e797800b40804bb301ea90808208033c1002ba48080074804001008605f300011480320a7488007208cccc003402997c001e55da0000b00f0320007c08032cb00f1f880086f723800121174ac001c79ddfc01c4080008b080085f01e1550610080011b5069ac801a0680e0000a080039705c1e48078080013711364c804a080167500b038803a08002e700891c800c0800407019c14801408067bd01227480a608005810820f880685cc608003c08000c7128780801e0aa72c004e08009d9001dd880160800a61025c1480020803ba50006e8805e63e574000208017e9221fc8801203b83400460f2e38006e7afdec00be08922b700003080020800a3d01c5d4800408005b33382148008,
  0x8019db003ad8801808063050029d880244f58600060086b2990000a0804608055c9010c5c803608008ad0026b88050120ba800460a12ec0062075928004202b654004214b49000fa080004708002e7060535029c080111509a3dc801208021971569e0800a080f4630014dc804e18447000020e78740034080d78300015c801a62b91000541d60d8002ea645d400060e88c000620c11b4001645459000a453b2c800880800f31088a2880300806079000408800c080247d069a8080140f909801d40b7dd0012008031c7004e7080408c42100054080594b0013088006b95944004a0809f4300cb7880a244af5c002a081173100011080c00807415003790803c080048b017978800a080004f1edf8c80120806571002e20801ec5b26c00120802d6101428080f2080b8af00016c81d8031ecc04020801d7109c10880300800773020e38800605946c00c6,
  0x80099b066ac8837e08000d3040c1480f2,
]

theorem S0 : RSFrame.seg 52065196000000 52065196998016 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100114410414114414404510414504010410510400514414104114000104510504514104105115105155405155515155154505545505545155155555555455151445555555544545555555555555555554555555555554555545155555155515155515155555555545555555555555545545545555555555555155554555545555555555555555555555555555155555555555555155555555555555555555455115555555555545555555555555555555555555555555554545555555555555555545555545555555555555555545555555555555155555555555555555555555155555555555555555555155555555555555555555155555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065195991808 0x0 D0 7647 = true := by decide +kernel

theorem F : RSFrame.finOK 52065196000000 52065197000000 52065196998016 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100114410414114414404510414504010410510400514414104114000104510504514104105115105155405155515155154505545505545155155555555455151445555555544545555555555555555554555555555554555545155555155515155515155555555545555555555555545545545555555555555155554555545555555555555555555555555555155555555555555155555555555555555555455115555555555545555555555555555555555555555555554545555555555555555545555545555555555555555545555555555555155555555555555555555555155555555555555555555155555555555555555555155555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065196 * 1000000 ≤ n → n < 52065197 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065196000000 52065195991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065196 <= b) (hhi : b < 52065197) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065196 52065197 RSData.cov b hb hlo hhi
