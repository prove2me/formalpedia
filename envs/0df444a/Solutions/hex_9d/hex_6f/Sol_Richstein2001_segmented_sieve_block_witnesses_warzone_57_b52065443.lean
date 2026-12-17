-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065443
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:08:19.50076+00:00
-- url     : https://prove2.me/submissions/a55d573a-5891-4738-8f33-37833185105c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065443. Every even n in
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
  0x833ddf000204800610dc88001808006d90c013880060264cc002a08011ab0035e8803c080007f09e6108018080021d1fa700800602e4dc00c20e5cf00030084342300011083ea080016f080038b00b9cd034e0614e0000a087fb400141813fc00222c27a000bc01a138001608000c70d4484801e08034bb00e04080300205e000a808004930087f08014a0f0280018202568004003dcf80006080e755004a1c803c08002d7080059300c26500120c4f500038d76060001e03f4fc001008020e300ac8c8036080058100496880480801475046398802c082b0c70001d0802e102444000202eab0004c23e0f800420a920c00060813c7f003318800c08011a74b675080080800679043e4080040418f80024081ef29000c3080a208018130026c4806c08008270177b48050093c4c004603a188008008507910001d880220801d21003d748026080018d86d5a89550,
  0xc042600080080f4090038e0800c080058f00cf388094080003508005c90c7ce1023c86dbd8017408679e700008081c80809ce90014508228053e6000600800c0b00a22080d2080055d6efc84800a0c2838007a108b3c00040830bb100090c80240805d13000b7c80120804a89003240805a080759700753c8006080096bda01008078080188f016ef080120800f310097448048093495900000c801808025730b42f4802a2243b800200808425001c1880a817216802da0818fad000384800c0cb0f400780ba96c001e08002330438908038080013d080020900b621002a08039eb016b3480120801b5501287880462f310c00ec08002e7018e3c81c235a08000965a494c0022080317f004ef08050058e50007c08000c75a3258808408c19ed000030806cb10018004408b8ed100005080ee1683540014080bee5000194801633d920000876b2b0001608002a1080043f01746d009e63ae280106c2de7c000c,
  0x801fe1006810803e065d1400767fb8b8001208005099cb04c80380800a4904d86c803c085432900020c80220f3d0800660804325003ffc80540800373031d0480260f600800d20812b6b001afc809c1449bc001e0230e0004c080d957000d3880740c18e0015410e7f8000e0800af10023fc806402a0b400501b8e34003a080485b000a80801412e8580028080a3a50002e880060809809004674831a2c8f8801ce08016bd01edb480040803c8900d16480240800c6d008fdc80600800ad9073a64822e0270c000380d3f100036068edc000404a4e400440804ab10410b4803c0800329011b34803a4eca68003621ab0c004208017770081488018034c0800140800cfb0be2a080422c899c00160801d5d03f1b0805a1f2ffc007208163750022c88074080146f019370806c0800e3b004b0880040800971037a70803008005bf0301b08018080035f02ef808030,
  0x802669001dac80127e09000066201dd4003852d38c006408010f300848480de080009708006530396c100303b5620008608cc2400120800af3baa6d0803008000ad020390801809d5e000a608003e50c3324800608082b5000fa8802628c1540034439b54000807db3c0042066e800060081d15b000440802807b6f0039e04ab6401d83455040192306c600014130868001222213c003c08003730bc0bc802a083abcd000068803a08024dd00acd480b00813f190008bc80dc08024cb0214d480a40970ac0028604b840026081c7cf000848802a08a643b00007c804c0815dc00480802501000ec4803602fc70000e4c5b3c00600800e353080fc8078080041b007b4c80f0080082718b20c800a08022e5068fd080c60800a3d126864827208694310001c080fa0804e3500390c80fcd2012c002008025430010e4802405660c0042080031d008248804c,
  0x63f834000e0272980022080183b04a3ac8024269c04001430c3040004080120d00933c80500810d270026bc804e082f695000aa0804608000a70197948008c22f6c0078081542b0013b48082080006708000b502a81100742810a8001220ca1c004e080015d00b79880460df7dc050008000c503c154832408003c7003f94807826867c000a0802a5f0bc730800601e03c001408000c10237bc800c0800c890fd4b4801e08952330000e8803a081efcb0006cc8018081bcf5000144803c209a24000ed90810000a0800259080039700a8cd003c0800125038f1c810898c6ac0092080063d0023b080101b68d0000e03ac5400160803d9d000528805c080094d1ed330802e0807e910059ac80c00800ceb278c4c802a0800f4327a4408006098e8fd00000c805a0800ce5401e80811a0800bc305328c83860865e1f000040823828aeb0001e0800a3940bfb4800804b5e400a21f8740003001dc20005e,
  0x3428e0010631149c001889489400a408020e3001984801608001df54b370800e0b7064005e0490f80042080017b0800277012e7d004a08001fd31c4c0800412166800b6af5a54006045c6bc0028170214007804ade4001e42c1b000aa08043a500b504805a9e67b80058080094d48af9881880803ff1007148808408006ad0046c0818608010c9112f64807603c8e8010808014991c9e78803008006110025c8802a28abd4008c42181c00640800551080071300536500da0801d7101d630813c082788013a084439b0001fc80de0801a35004d98804cc540900014a41898001c0800a6754b790803212ea7c001e080037717095080060b96ae5000004809a080df690046b0800608004c100327c8024080139f006324803e0801ecb138b60802eac89e40084080095506d0ec81560800f2501d670851021141000c208153a70001ac80be02967000aa08018c100119c8034,
  0x800ffb0035708026080023b0480c4801e1a30480096080330703c034802a081bf37000118800c09f7905000010804e08000a7080012505e72d00360a40613000008801e08018c7000a7c818602834002083042f0003808018e5046640800a080028d00b9dc83fe080349d007a50800a025c5c0170024af40096080335b000910804e0811a91000704805a08002b3080035f0156410028080107b209c10801e645dec003c07212c002a080a6bb002238801eb60ea4003608031a90006c08050080023ba7f7208010551b80003e2c7fdc00ba0800185036170805a388fdc000a1ffcc800a2080217303528c80cc08000b5021684801202c7d800380806209017518803408016930dc410800e04250c006c0453d4034803169400dc5e52c4006648fd38003006b8680026080018d03c26c80280850e9f00012c803008006d9002a0c801eda4c30002a07614c008a09f5580104,
  0x3a9dc400d821c9cc000605f0a0002c01c448003007571800960800bc30028ac801208009770359a8805e0dffec01640809b2f00067c82c804125c035c0808335000ecc800a13cfc8000208021f1002fcc80120803103003290800a080040f0038c4803008000e301719c802a2bb6480012cf176400780800dc70010a480023259d0004e01999c001c0800223080042d006fe5000e08002c500b980803449a238007e08003ad01d934805008e7ba700001480400800b110862ec8042055c0800500800b150457b88012045a1c000a080041b085260802a04eb4c00681e916c005a01d9f800b40800c6d1955608058083064d0008108264194d1800da04d77c007649cb180174080003b2c562082b2080160900cf0c808a0236b800cc7b6b70006c0bd978000c08066470007e080060bb5e4000e0835e80006080364d004eac80be,
  0x8003b900d284801e0926c43000030801e087a1c70000548036db532800780804043033588800c080016708001b100f001004e14fe4400d805466c027206b53000ac080036d02035880606e7ca800de02e734002c01c31c00b80844933000204801a74150003300f122000120800199026c24800408002956cf39c8006578ad800420800223080048b012c0d0008373a9c00760f6a680018080042d00c7f88062077d7c00287a0eec00320801c8d011b4080f6153304002a080055125d50080400b05800042080003b03cbf480501a7e44020a08059b100294881b40800061076aa080d408010a301cef88004c62f700042053a0c008408be11b00008480846098dc00540463a401da08003b90050408062080386502ee6480480800b7b6d9834806a43240800320807d03001594805a0806fbf000200809c0801af30ffb48801208001b1016e64806408008c30101348060,
  0x89e1a30000188044b73e80002e09c624000c0800d2b086664801e0860100002087d5f900005c802e080017f080032901773100060a0b3c003808054c502f404804613774800180888c2d00010880440800623066b30802e08000433ed1bc802c0b419c01b04733740438030b54001e080034782f5d0800a08046a900044480180e1a4400060acce0009e08137cf00383c800a0be59000200458b0002e080026b42c2dc80723fd290009e0d9f24002803297c006e080040f01d7c88030080fc610028288034080011bb9c520806008028df0008a0800c0603d8001e03b394003608005e711d7208006240b1c006661c5a800740490a0004c128328002408002cf043080801e0801de1045a748066081ff0d000b58802a080062300531c80080cb5dc001e128708001c080115903dc2080c8080061fb6783080b208000ef025a64803c08078bf0131948024,
  0x2e7e000240803b39003b48800c4800002cb3ea0c0660800fef06760c806608032d1000a1881080802cff018c38846211c43401f81a8a140028681e64005a0800ad90b26e0801e047574000608008411141f8806c06708000180923bab0000308014080341300c098801e080097701e19c80465aa4a0002a152b5c005a080245f06d9f880260816d290002748006071f000022778824001e080e6ef0001808042080826f0013a4801a080033b0081b8804c1cf890001808008c300210080600800445015540800c0802a4f0244088008129ff80040281da80012080522700228c806e0802bcd00d2b8803c0f6f2000880801093008df082fc01fb28002e0def0c003608232c90005d0800c0800241080033d00e4a9000608009ef9c165c807208006f100eb3881b803d1c800ae192adc01240800683002c4c805a9fdf80005c21d02800a80197f8009a17ff7c001e,
  0x82d63d0000e08154084140d00004880ce08008bd00b5ac828e03c400012c2601b800100800b9900cb888024080097100e64080560800425380fa4801e08000ad08001b7139229001e06d3e40034080003d08003e5131cad000c081d591001584802408001e701442480a401fbec0054080092f003ddc80360939de700003880420800be1003e5c8004d3d0f4001e0565b0000c08002234fed38807202ed0400ba08005652fc640806c080222101d98880120e99940012080606b001da08002404f0c003abdfa080006080025108005cf01080d02c43221f4049a08003c700f320805402e5e8003a0d791c0044a8e83c000a08005f30800751003229000e06fe44001e09c610002e080f87700012c80a2038cd0002469f858003208002d76a5bec80180805bfd026fa4802a08154f1000580808808001370253508066850314004e0803f5f000ac8809601c674000e08013eb00b0c08022080058f81e1b4800e,
  0x336d140002c2ee4000244fd7c8002e9e2b0c00620845c910000888076084344100029481260694e0009208082090013c4807c08006fb002afc810208032f3020e80807a4093ac001008009c7013c2c802c080009d3a1f84804c025f440224080de29000fa483407501d40054080204d004cbc803608016a900e0a081862eaa2400ba3dcda0000808000c7080050b044631000608855c0016b1a96800260805d55004444801e08001a500f8308048080028d18fc40806c080ac8b006c68800a08000b308005c90359ad000e4c8818002a0804799001a0c802e02cf88000e083796d0005ec802e080082120fdf0803c42b5080032082e37b00097480363ea98800b803dcc8000e0800b8928fd448154126714008a0800649020d0080a441f0f80006080d495007c4c807808069e3011e7c801e028280001e47a8ec006c023b2400404fa85c00de04095001e8,
  0x8e170f000068800a081ab55001dac800808017cb1257ec80520806475010230802408001eb16e6a8804a3eed8c003a080406d005ee0801e080b62f0032c481c808010e700510c814c08008ef00292c8066080157f0f5e7080d2080047f0357348330080915100056c807e080a3fd002ff08006240f7c00340efcdc00e608010af00c41080100800805337d70805a08155d5002214806e0800755006d40800c0344180028080029503a098802a080055d0e9cf480a810000476a60bc801e080042500c468804e9d134c00060644700038080006508002c505df21000a45674400360d542000b01dc68002621aebcc002008018e500131c80582a5a6c000e060790013e0803df3003d6c837c6416ac00060211b0002a0804d5100e4cc807a080037346ab48800a01c3bc00788b4d84002408008690a3854800e0801f9904bb8080d0080152b00b8208002023aac002e08000df04d5808008080052f1f21d08016,
  0xabe1000aa0802fc3002e84800a02cce800cc08c4a930000308050080011908003c7024471000a02247c001a0802077037c488022083359300009c812e315278008aa7851c00e208001eb0331b0800233ef3c00f049d2ac0052080152900121880200801dd7017d0880241900a0003c08003fd080045d006ba9005e650c64037e0f129002dc082a63100007880260802b33005a2c80161957800020739fc0001220e3240012080336b000ae88052080824300038480f0080440b006c84800e080235904e7b8801c52e5a00008083853f0005f080540809a5700b8288010081645d000348802c080d3b10002508040042c90002c0be3b801b408002c5080033b007f5100380f04c00004cc9798000e11909c00d2080128f00b8188156080705100796481c00808dd9000f5481b608050ef00aaa0825803f5700014080127d01f568808a06e3cc000c0801f390024a48022021f180050,
  0x19c5001e608107a1000ad481dc08016e5059374801008045f7000a1480089b239c000a05b218007e0988a400324b22e8004c52c0b0033e08002651f9b7c801608033410041b8800608007cf09f9548048991a4c0008dac69c00ba4716f8000ac730d400505effac0054328324004808027350016e480180800083073e04802e23cc1001040802f1104be3880fa080015108001b104ef0d02a608069970002e8803c0800251074730800c080358f005a7880260a1594006401a40c004808010a3039b3480080800773011fa4807e0801e49002368809a0801445011b1481b20800f95001070804e12a96c0012672130002e079e0c00180800f4f372b4c805a0260d000b603271c007c440154009291f4d800a20693640160049fa4006e0825b290002d882101ece7800640804c7900240080a208002b306716480240800161080019908f0ad0012,
  0x80042dd11498805a08090af0001ec83000800007a4dd14803c08008c300b16c81e80805f33005674805e0811827002a60801e0800bb948ffb48062081178b004a6080b40801079002198804601cb9c0030082d8330001748002080b8a50025a88076080137b00435c809204fbe8003008f01800ca08a23e500006c803267ca6000b8080a56d00105080ec08161210015e880e408005db0a751082f41334d80004034f20006c080001108003d10f92b900440801eef0e8f40800608008150292f4803a0805e0d0011408042167d0c007a0803217016468806407cb00001e08066e3000384807208004bd003f608078080119b1abbf080e602b1a401d408976cf0000bc800603f010000c080169f0818a880a04ab1b80032080218501e1cc80960800fbb00d1388004080129726838080360801993001adc803608134ef00271880240801f67000c60805008220210001c08022d0a04c003e080077953b4008010080003d0800125371d61001e08005db0fd8cc811a,
  0x800089d2ca50801e080d591000aa480026a2a7000122f41c4002417fef4000608003b306c098800a2f89ec003e0801d4b02cbe880240812479002f0080e808000ef080025906621100ae0807183004e3c80080a87c40030046b2c001604d65802be070af400d20802acd002da8818c0802bcd07ad00804e0800a1f0043ec800208006d33873e080780802813002ad0809408a25cf0000d882f0080d51f000118803408198cb000c00804e05a7bc001808010bb0167f4802615db38001e4d0af4004e0800827002e9080180815a55000160808a0801675000e8c801e08501110002f0800c0802a1d00168880ba08019b500bc84807208000b5d75ae0803608018c1000af4800c6394e40036081f8c5000770807e2c3f6c014408f2f6500004c802e077970004e0803b71000ccc80200800c3100d534804001e24c001408070ab012cc4802248f8b8003c0800be901737080840800b5d0241f880963cdfd400a2,
  0x80001f0b23e0806c080218506caf8802c0290f0007e083e540022080c03b000270805008023450098508042081dc5f000bd4806a026bf801580800eb1001dc8804208bb92d00001c818426772c010e080921500126084101409c000060911941000034802a0800e5d0078a0801c420168003c0800dbd4761f080140861883000058803c5f0b30003c08052db000818801008022bd014088803609ffb400185bffbc000208083650095a880129d2a6c006a080077306cea0801e2084ac0138100000b08000171819ed003608068630005e8804a0808a85000cd48006082dd800401b6bb80036070d7c005080a2e4006604fff00042080063d015d9c83e808000fb08001f701136503540e058c0008080279b000f648030136144006a0cf390000e0801e95051dcc801899494c002a0821a2b0003b080180800d2d012bc080ba091456b00004c8006080260f067ac0804801ac500010,
  0x27802c0210080009702589483000800e5703cc1c801c02dbac000602368800540800e17391530801a026a64001001b3b400b40806b9f01f9148036073b4800740800283048080808a159f0400160811d250003c080144c93e800700800fe91e2fe8806c0819c370010e0808608001b709771480220ffbd0002c1889d8000a080219700b13c801233e280013e2b90d4004808004c100cf6c808a33102000cc1adf1800020800071029854803608001bb00d73880341cd6d0005a08000bf22e8048036080020b0800617007fb1004203f444011c08202ff001534817802f5bc033e0844cef0000c8806615c1ac00060ea190003608021c7003a4c80340800cb3267e34805406a71c00ba08002f50118e08150022740004a081855f001dcc80b82ddfa40014051bec001e01c50800d60800a1300d2cc80261db820005808098dd00c9f08048,
  0x8001c104782480160803a270012a88006b59764001e080008908001a31ad90100aa2336cc0018082952b00010c8012082b925000118803408fe4790000308024080360703457880240828ad1000060801e93ebec00420801b9d002b20802a080004f080021d0760bd002408f0a6d000024805c080b9ef0012348016084520300006081e608063430020ac800c0801ac901539c803c080279500e8448026587df8000405f490000c0b0f88001e080063d0067a4801a0800ffb0f7508803a1b101400a276a61000120804a390006b4801a080021d0235e880460847f750000fc800e0801efd005b70802e36f4a40050080005302d1fc803a08002e30072c080da5cd3ac00b8084e86f000114826001ef1c003a08024f5007c388018a11ee8006208006530024648028080009d02dc0c808c03346c001e062870001c080023302c538801e080281f005ab480440804d95018d84802a080035fafbb80801e0800035261074800a0811461002df0804a,
  0x800b890344948030089f94001269a020004208059890245ac80080f1eec003a0800139105a688008050c9800520ea72c008607bc98002808031c3002f288042080026b0377948072036d20002c063608004203397400600cfa1c000408004270ae0fc800e2d4be000102ad44000620802ce9000b8c80fc080102b00679c861e1f2cc8004e426fdc00be0623700050080045d08e610804c08ef9e9000048800e08034970300748016080008927c270801407b6880004083b1130001808024080017b080025f061e190036080f2930018b480440e8c5400ac197b44004294d298005039f6980048081567f001c88817e08113e30033e4801204183800ba082695f0005f4800609c55d7000018801808080e100031880e0145af804bc0231d001a4080079f00825880181af4980004080151f071c108030082fcc50000f0801202a72c005c,
  0x803e8100d118801203b81c001817cbb40022c63e4000180c8c70004808001b112d3808072080768b00054c80562e9310001e0cea3400420800347080041b004e71000a080b249003bc4800808014750838f48006080326f007f0080f074512000640bad08004a02ac44019029d6fc006e0800c2f33b6a8802a08000c703bf9c820a0800edb01502082f40800eef001cd8801806a8e8004c080071f00c450800c026e080104085904d0000508048380200001608032090004d4807e090498001208014b723129480200801a6911d3ac801c1c5144002c3a063400520801471034d40806c2e66380066080059908de4c80140800a9f1322a480f60842f2f000118814ebc256c00ae08021b3016230812814d04002ce080128f05bb9c82600800d3f003304801c080025f02d534800e0401900048a26a00002808003a9587d90803608003290092ac805408060e9008f64803c,
  0x801327000da0804202c61400ca080016704447880c60800c771b7b3c80261076500018034dc0004c0554280056045acc00040c90b4002a08000890866a080e03f5e6000f408005fb3446888018080169f00388880805813a8026e7baa0400440800925003764802a080205f000c50802a2972a400640803d43031b548042208f500200080229100bff081a4080062b009d188034080014b05094080120805cbf00543c804809d794003804081c001604893002a8080036d02ff6080060d7324007008002d714fd84800e080cf370011d880284916e8000684c894001e080003d16e9008036a8bc64002c08024f5003524802208073df00460880240803509016d10804a080033500721c816e08036310811408130080020900afe082900800b57b839c0807e08002e3080040700a5f500641c548c01ca03717800dc040ef000e4871c980120080f9310006a88068,
  0xcd37ac00740c203c00240283040006234b00001cc8b0f8003208000df11338c804c08007bb0221f48038cbdcac005e08087850008a080c608126ad002d0c807809ebbc019a024cb004bc02de78002e0801877003624800e0800f5b011f008022024d8c001808005270779c4806c0818749000924800ca7e44c005a0803e650052988032080615b000644802a0ac0100058080074b0328808042080052961c80c8092080184d01449880368be6f4003408005cb1a3ed480201c2124000a153f90001e01e51c00064bbe9800060805077009654804e08007d3056640803008020a111a4e0803c08000e360fd3880685d1738004c081fb6d000780808008001c908002cf00ea81004c1da8880018080260f00082880aa0507dc0034080d8cd0001a4803c080191b05337c80481531d400c8080015d00b31482322aed0001fe08011271ba32c81fa4ddb900018,
  0x88f8ab00006c80320808b0d0004f080e806006000386662f00058080016700ffc0807e1b893401400652dc045c08001a500e3bc800a0800c6100b5688036c4469400b40991a71000024801a0806b2300023081e001c9d000a208001cd01137480240802c870083ec80220804205000360803c080017bac51f8802408006174786e080a486379800ac01a280007ecd0d34000808b0dc0018cf3344007602e428007a157094000a048c9000a80800119c5940080b4080114542655880262a4b1400fa080028d085d2880e608004cf0031f480dc152fc4002a66fa8000187eec1000506235f0034c080094f010b7880565d112c00240825e9b000104801608408a1000048803c0400800084546a0800960801d870dbb7c8036080e72f000a208020080d945005320809a080132d0319bc80360812c5300030080b64290dc009a08013870058e08012,
  0x8003717cec9c8006080025f0e5ec0800e0801c2b000d4c8030109b1c00280851d0900020480200224540006080aefd00296880b8100001d080003b8bd5c90150b98188049e0800b4701d3ac803e0801de1007ca0801e080205100794c80040804ed702d6b4800608175130015f0805008054110011b08018290b40001008000b50800427015121000e041df400e208001c901a4c0803c0800d3d0034c88018b188c800667fc434003e08010c9001af0800a2670fc00320808f1d0003c880240837c6300007080b408004bd117d48801e2a9f94005a0801307001fe880c0d4870801e4080019908001cf00a2f100aa038cec013633147000180e8c80014c0801bc501e2f882c80f43c80050080014b12e228807ea4c3b400ea01f198002e61ccec00140806c770061848016080058f0a85e88018ba4b48007e085b43f0000b4804e0800fa10073b0801408015f700b18880700800b1588a29880260dbf2c0004,
  0x11b3a00030080c9bf007040803c08000f10314088042080335f007dec80460802197039d088032053dec001eaabfe800360800c7730c3bc80dc080022308003f500de8500066739f800362a5cdc003e08005570ab20080302768e0004628d43c00f2084370002e17820c02e2080023378d47082e4084064f000038802216dcac001213ede0007a76f1fc004e080083f169130801e0801ead000ab48040024b4c000eb53018000a04b24c005a02df9000548a73080074071c2000a2080134509f4ac80480e1fec013c2ced64003c080268f00a1648014a5269c0072021dd000fa04d7e40026080265901ef5081b614a25c037208003b30274c0802a081aa55000464801608001fd080020903aec1012208060f50015948024036ed400580967a400182793840006c72fd8002ab7780c00322a68900022,
  0x802c0f000a3c800c0805aef00c374810236001000a2081494b00086c802e7b4050001808000950a2180806208cb7c000a8fc11800185319d800182d8bc800fc0800185bf9cd080360f93b4007431400c0034081b5bd000e1c801e940b48002608083d700f97480041259ac001a0801241001c70800a0455c4004e0863cc5000060800e213a4c005208019310442208024080020b008e088072320cdc0024080152b02eeb480b408010af0047f48008086ef7100004480461273c8009c08009770057f0803008141290015f080060800dc90cd86c80600811e6f002e5c815061f56c003005b41c00b408103390000fc800e08019ed117200803003f7a0007c327948064a080a6d50001e4802809c8f4000e282de800240804a8f0423e0801008000471638c0809008007cd0059a0800808128dd000bf0800a080061f0192cc805a2e6fc800c603d6bc000e,
  0x800761053e648024080071f0084bc801e080830b00d340801e1026ec001e08042f1021598801c0ec0d0003608008ef3cb6f48026760778004e14a6140028acc53c0042081880b000138802c02ca700088080004308000830cca8100a8054c30050c08009d90560988072093033d00002c80e20336900008080037701cc60801205a7e4002a0801d41003938812a0800119039c9c80e008772d900007c80fa30a62000062b389c007a080134f002960806026cf20000a01cb0c005408179e10002f4800211afe0007e94f1ec001e567a48001c0811de500189080367aa11402003180740022080493700c54080740801da700f8a88012080042d01c1fc8034080008308001150a5aa500080800be101dddc801c0801b4700189c813e0c24d800321c0b2c0132080ede300664083de086b8df00016480900b27bc00103bf064005402abdc002a4a5e48006e,
  0xa4ff7300000c810e13a14800cc0801ae3000a8080300800257581e20806c1d11f800321a245c002e02c028002c15f530007e08049e70090bc810c2d6dd4012208787802562f7bdc004aa11068009c55f82000345c7b5800bc080cb99004d8081020809bdd002e9c801e147d400004788c8800620f4574001602d9a8001e6d0d04005c08653030001848078080353306dedc80a60824c2b00016880480d10e80060444168000e3671a40028080067f08169c8008080c6a900015480285987c4003209477800dc08007c3006ae0803c08043e10115f884da0800a4901734c80ce0f8ee801eacfed8400f60800acf00a338806c080009d1b258080840800d03457188801404c9d0001e3194840006080f781000398800c080069d006830806a0809fc700249c801808000f10a64c4805058237400480801ec1000b84803c,
  0x32efa400500d279c0024cd634c0072460a9801986b8888013c0861a510000308252024444000c08082bd000da4803608001074cae6880549346e000ba081d4e900053480d264e70801e6121c140044080142f01fc1c801008003a1316d7c800c0800da3007c74809e08000a7053500802820c6d0000e37d344005808023ef0074f48018ab50dc005008004e150e3ac8024080556f00076c803608017cb0010608024080664d00525880840941043000010802a019984010e0801b47002660822209a9ac004e080546b00f3408034081365b0011588078080003b216ee880320800cfb146f5480280c70ec001246539000140802225003c5880903d22f80174080a4590006a08144084688b000158805a08096cb00a2f48004081f7e90002c4800c0808e75006b4c80260801e2b002ed880580803833005898808c02297000285e8c60005a06b72400481cd2740114,
  0x8004eb00b4e880103b050800120803d3300abfc807e080038b720f18800c0800083034da0803e0fe33c0016080075100c94880780593e800a808000a345052880600800455095c2880a208005574b9bdc85a0060edc00120852f3900003080ba69384c000e100002f78d4008018082455d000610803408406fd0005588008080055101a1e8801e08001f700925c808e08008bf3f7e00801802967000020803f7d019eec80900aa32c00124cfe9800060805fd500ec0c801e080276b01864081427876d4011c034fb40022775d40005c080042d073a788030090838019c0800fa7365790808c4eda18003c1d79a000160802dc50b823c8014d282e400120556b8001c04f9b000500803b7b008d70806608184400220c510000b4046ea8003c025560003626bb540002d716d000ea08431810001348076122d30002408002bd1165f88042,
  0x7e6a801e007807800180a5b2800c2080bb9100041c80e20e4a80006e081c4a50000a48532080017b7ac64080085a5290006043f870006a080beb10001bc80081c44ec004608000df079800802aab6744001808030a90183848056080ff490042708010080092f019f5080aa08138cd0017fc800a3a9f08005408003d10706e08018091c99f000030800201a374000408009a900264c8036080060d054228801a0ae1ac00722ad9a0006408040f702aa98809c080629b000ae080b0080570102cd80800c40fe280024067060003408010f30325c8804a1a22d40006a47518001c080032b080055100ac210048080006d06ff9080b40800f9558da18842e08035a10056a4826e080009d07f8308002096afc00780f99bc0118026e5c006e08003770159d0803a081f3b100066c80b00812ea500032c803c080febd00064c801808201b3000754800a0251a0000808010250032f0806c,
  0x802a1d00867c806208b910d000068800c0acca0007c0804c990076c880480800d87016788810408005a71506d0801c08029d70048188032286b64000a7b3de0006e0800c4100f4f4802a080acaf000730801209620c0028080495500039c800e080238f04c1208012080007108000a799ed8d000c0800b030030a4801003fbdc00d2059d60001804fa700038040dc0007e08137e30000c48036080138100fb98809c05072001b62b09fc04fc080518f001b0c800c0809d3100099c801e0800013080009565b1e9000e09bccc00420823c59000cf880ac138ff0016aa09a54002250422800500816a77000278800c429be0000c090fe80016080259f05d8ac8018085344003e083baaf000190800c02bcd800580f511800020cd4df70000048046080110b012888804408002f9037a5080540dcad800a808069a3009d4880302cd32800040808a190001b08092a45e5c000a,
  0x80006d02f580800e05ab6c000608128e3001d38801c051a200042080050902946c80300800b9b00645c8008080089b008df4802a088736d0000e8803a19d55c003c046c440072080003d08000470cd6f900265de384005808000970369fc803c080088300a71c801e0800259008598800c081693f0000c080120800dc9024cfc803008007370881f48024876d5c0036080b5fd0003d880020800283008da4800a08002a5027e708078080004f452400804808611f3000210805a5128bc0008081bb4002a089a0db00006880d008001f70136c8803604a4b40012039888002a23307c00cc3a31dc000208000e908c258803608596830001dc80dc0800dc76c51b487260751c80006081981f000384804e06daa00032080986f00040c80060cd7b0001c0800151500958800808000b307f14880180804e6700198880246ed6b0002a30a9fc001e081cb8b000f20802a9ad1940012490bb80016,
  0xd92fcc006e0806a7b0125e08016081456f00159c80a40801da700082c801608032290168008020546ac000120e0d94005e08010c106cc60803828da7000041b63a8008a084760b00006c802a7f59000044059f980058246cd800680800f59002168809c080026906d24084f008001f7007c20817c4c3318000a080025700a7ac8050145f4c010e0800119062038801ccc73e0003e0803d1b0032848058081bb95001e9c8198080c1c3000474801e08001250800133017fe900140802089009e20803c081b6230006b880040be260001a08000c70350d4803008021c702509c80360a8320000c08006070109588010080144d0227b880180804f7b00f1f8808a080364f010b3c803e5bd458006a1ac73c00ea0813bc1003300818e088392f00007c85c408080f500308c808449055c00660fac88000a024e1c003c074034001e01f74000f260337400060366500028,
  0x800b3f18b37c807e01a3a0006e3f6584000a080020900ed9080180800aab0a7e80803ea88824004015881400260800acf08cae8800c0807d770003a080640a2c78004e080004910c77c801e78a680001208003a90043bc8020080180700974c803008001c905008c801e0802cb7003e80801c08a21630000d880840800167340440805408000290698588014179630001c080172309b1a88060080024108006df00b3290066080377f00099c8030094b7ff00000c804215b8980008033418000c0800dcd03c3e0801c0d9db8003c068cd000120808d01000654802a0b410800080428380004080051716ed20809c08155f3000d98800c073ad0005a1781dc02b808010af04404c80a2080003d30a4588216080157f001cbc81229318f8007c08104ad000cc08042080b6e3001d94805a08008232b5198801a08e416d00001480161b82c800620801c4b0010cc800a0803d6f00b130802608012fd00464c8004,
  0x80770300089880040800d13037ce080380800115086510801c08006fd00f468805c080594b002800805201e3b4000827a394003a0908c7f0000188038080f17b000358807e10001010574cc8004080281b0020dc802451ed0c00200ddc3c00763750f000120734dc002c024934021c06169c01cc08002e70098048114510a5c0278c68e3c00360860c170000e0801e08072ef00ef8480100802e2500065480182e33ec001207b5100038080109300a90080d8052cf0003c1cade80028080438b0029e8801a0803cdf0350848064080050b0688bc8036081bd0d0003608014af415800280801b5503e0e88018080062b04fbd8805a281c64005008013ed0057c4818c0431e4006a2f4798009e0801763000bec84560801733011a5081bc0800515007498801c24dce0005408008711ce1f88072082fdf10000e480180800fef111f2480060804639036b58800c065f400012,
  0x818a8700021480640803f0d003144805c0811a4d000164816c09f95e300000c86540a279cb00000c800c0800329006d74800e40eaf0006a0807ba9000a8c8014a9d5e4001e080177b0123688004080004303f9908012080004f4bee748002087177f0001a88018d8edf8005a3efd040022080068500cae080260bb1d400660801ad51de1c880700abf480006121ca4001e179b200050080013908001911252010054080028d47a5f8804c08001f30614408014080e61b0002f880900802b27003c58800a026634004a0808cf3001b50802e08008ef0036fc8014080a6cf00235c8006080071f00244080780801181019a5080c6080219501257480540800bcb2e1f5c804808181d50001e480cc0e39240018080016f03109481180823f8300006c808a07878002e4634a98014408001cf100ed081f01cc410001808803f300006080546a750800063b34e4009e0802a1d012d3080120801741013394800c0857e3300002c80c6,
  0x800b9347e4a48034488bd4001208012c111914880483ce6b800082e8248001622cbb400ecd9925c00c003058c0046100001339e238800c0800aed002d3080cc0ea438004208006fd006bf480060807e73008868805a080078d03f80480aa08001190129808028080004f263a908008d62e6000220992ac000cc52bfc000e084ac4700041880ac01ec30000c082dd91000a98808a0800bcf0d4544802c132afc00e20800d790a02a880b408000a7023be082d20802b3100c7e48196081cb25000090818008007eb0059d080ba71e64400de069d20000c0b50c8001a02ed5c000401fa4c00381ab16c005a0597080024080003508000975883e10004cb02080050080f2b30024f880360807655015b2c802808049e5003cfc8014080032b018fdc804e5f9c180048080038f00fea8801c08000c502ed10801408009d9005348804e08005810800655004a8d00520efcb800f2,
  0x6f1100001208000a7020594803c1410f4003c080036d02b82c805408005f302d3bc801c080189b23190c80661314c00024080010108002b306c5e900680bcc18003008000bf06f5c8804c109c50013208000bf08002410646d500620dd78800d20803b8100b29c80a6ae466800563f6d7c000455455c0086175948022e2ce96c01206b5a7401cc080421902b884823c08058150286f4801208138430001a880060802527063064802e02d1e00012080094d01dba480066b68b00074d66e3800220808acd00addc806008000e501d9ac800802bbd400b42aa304001608006df00c120801e080013300c2c48018080021d00c21c8168080004906cb948008a9b29c0030211a9c000c06650c02b22611180282082f5010006c4806411496c0050a2157400040361ec000c01c14c004e0805e4901f230800e080919d00397c803c0806c9700034c803c,
  0x804253000944803a08001010979f8800c080040908d6f080260844cc500041c801e0800c8300a448806c12e21000760820db500008480860803cbf0008a88120035048002218599400242aafbc003e0d0330005a080775d000544805808026ad0e192480300f531c01280813381000b44808a0801e8f001af882fa19a5f400182a5a740010080116f004b6c809c1329b4005c08035e700343480521e039000740806d25002878802a08038cf0525a4800a04d6a00024143ce80036081b0e500060c80960800577005040804e08015172cf394811c0de124004c08007eb03ec4c811c0800d3f0441dc800452bdd4003c0800a9f45048c806008080ad00264c807e0800071091aa0800204fafc002e0814bf100360080a44057a80208080160f017ec880ec020c90000408002930258d88024081c1b300018080920805f350002a4801008014e3003174820a0f5d18000805a848000c,
  0x28a1800765bc1ac000c080045d003c9c833e08007e10228e880060804c670008848004085b1ed0000cc801aa9a8d0003003dc300024080043f0393e880060c43240066082d01f0003d080460c27fc00f2080c95300508082c20802a6b04a48482582cb71c00084f46b400480800a93054a9c801c0d7f7c00360805a2f013818803818852800280800347092c28804a0615d4001e62de1800820c8ed400602fc1fc0006155da800080800301014f08809408358330000f0805aaafab4005008425c300008c815c080032b021efc8124a9af4c004e01c080000208016db0239248036990fb0009c09e22800900a0a48009c0802069118280843c080871f0012a88024080f0cb0003c0801e08000ef37f794800c080630d0164948014080276b000c7c8088080003513a1e4c054084b4c00480800617038f1c8024080d06900021c8168116ebc00a4,
  0xd89a6400960b597800461e4bb4003c1303bc008c08010910026d48138059174015c0862003000104801e08026290bf158805a01dc2c005e09ac3800128b2e34001227f6f0003608001e70a5054801447554c003a3d0cf8002a08003f50e6fc480309e3ebc00a208d4ff900003080260800515002b7c8010096c61f00000c8048080032b00b70c801208002ab10b8d0802c08468cd000298802808060df009a08804e3fdb6c006c082a497000a2c80560804e3d001028806a0800b4700209480140d31e4003a08162d1000978800c08001070169e0800c0801a87003918803c08068450017d080840800a75434d78814a12972c0018087973500005481e008023e3000f0c800608187c90002288024080003d08001512867710008080025700ce60802e08008bf10f08c802608018d103e22880ca1e8fc4008008001c100868c803c04912c00100800107080011b44a4a5000c0800abd03a854805a03228000a4,
  0x185d440052080155f0b6dd8805c0800191031640802808b8f000ba0482c401c47f89940238077f4c00260818b350004288028081624900010880200801cc900bc4880540848eed000080804008348dd000300802a2b0ee400663877e0006208006d9005924803008062270022fc80160a3a70000e05b8340010200814004e0805d950004c880389fa97800428d8254005809d483f00000c810a81a000025c08005cf005d18828a2d3e5401f603df68011c07447000281cd1c000f609540c001e080006508000d38f1b290002080246b0008cc8060061aa4001e0807267006bc880700800059048a08800c080fadf0031e080060800125010ecc80060800923017c888080080caed000188802a2819d4009c08012b31d51b480360282b0002230039c00e6082acbb00088080ca080025900be8c806c0800049033bdc83620800c11278ef0804e02054c0120,
  0x8005270161a0812201fb2c00dc0577a400fe202328018608c7a400be03fae000500800269654b8080b8031e300002080127d00d3ac807c0800d01165bdc804a08004c19c4d80802808026f50008d0800c031e78001a0800029a3dc0c802887ae9c01881b0de4010c1cffd40126080f9cd002ca0800e6506b400520802fcf010860804e089944b0000e48020386f4402dc0818e7100028482580808eff000f5c8024281e840022496890009c080521b000738805408001990580508020027df00010c785d0002a04032c002024c904006c731714002a0800f250051708094028e4800444eeda0009a2c8d1c00682c7454000a08b02a90000a88038080009d028d68801c080025108003b9025e61006c08000c70800191076909001e08023a700317481b20f3de80108080092b00f728800a02ce7401a008018b902b8ec80e20804c070007808032,
  0x80aceb00734c8042080050b06bd80803a080c7bd000414806c080066500864c80e408041cb0238bc83681cb434001608005810131d080300800eb700e3d080180800827133fe08036030fe400563c95c800880802b7b00caf8802a0802a73087f548062080b345000320817e09ce1f900000c826c08021b5100ed48012581498003c08002e78b99308018251500003c152f0800600afca800581381c8002a0800329080058f004fed002a0824d69000090802a01d4cc000e08012410022008060080035924b740809c080321500a168804008065f3007218809c08191710000f083ba0b7324004208043b5049ea880080800161015ed88078052618002408010af00a7b0804008010bb001e30800201b4cc008e0921a2f000030817a03b4fc01160cc67000246c59c800d6032634003808004ff00bb2480100803c430214448140080003518266c8048c1eba4000c0801f9111c29c80726998c00010,
  0x609e40236080007f080016f037c4100ac8fd978000e08122f900158c80760800f2952fe60802608000fb025fe4804025770c002c02028400fa0966fa5000018834a081cb71000b2c8036080d4e3000a5880041bb4c0007401d528004203fbec002a8ec300003a0804c0f000384801e01ce30004408021a10610d880108a9948001885f308002c6acea0002a08012df02d644802e08002d7263e50801805d6c00060b02980000e080357d0674fc80580801ead06531c823c09e9a400129b7298000c07e20000dc08261eb0005e8801208007c3005b448080196e1400d22cf380009422b10801320ae504002c0ed64400541edb2c027408001a509b6f4803c0800529006b1c800e14dec800c60ac0c401c219bb68008a0d4c9c000a08002dd09bdc0801e05bcd4000c08136c7000a2c806608002090800755007321000e,
  0x8075bb000338801e2ced6c001206d73800100eacd800480800655004b78802608e4a3f00002c80ca08010af329bc8800227fc1c00307aa1fc0058066b9400b650d4a800a82e301800f0069c28016e07025c03fca2ded40024034e2c019e08352ab000080801c08015b500b0588008080013d044a9880160804025008e8c80a208005cb00b86880180a78980078080038f125c58806e08483a300011c800402c76c0062687e000028080181d004290805a08004cd004d948030080276b0091ec804808016eb225aec802a08003a1045408810408019490240d080ac0812f4f00076880e0a0dc38019e5aaf4c003a699768001e0800071080011513e625401e0800da30c5a30801808002f50080408056080cc4300071c80b408343c100017c80be08000b517ba108068033e20001008010a51dd6c0800c019d88001435eb80001608001f701542c804e08030910006488186,
  0x80016f3bdf00809c022a880002080025100826c801608027a70ed018801207476c000208020fb002270801810f1c000047fb2e8004e180000b20f36480180801273019e8480187f62fc003608003711bbdf0805a041b14004208000e549ce78800c08000bf2e2480809e080016f03535c80101162d40078080015b07d4848176084f54d0000e8802408009ad2e49008060239ec0003608629f500016c805e08cc79d000018816e0800161080020900aecd0032080c2890026f880240800be1596c3080048ff628007e080035901523480447e4b1c00340800e59538734800c14765400c60c2bc8004407ca500114080259f0ca79883be080074f56819481c80a7244007a0216380016080568d00084c80200e5c6c000608001dfdc0370807c0f46380092030e440018081d12b0019948024214c24005a080d10300282880520800a67011d0c808a01e870000c0a41a80020,
  0x80b46b0087cc8078080042501c10480565b4e480022080e7e900048c8056021988004e0800fbb00190c808817946c00920801ecb000bf88162023a7c007c080078d050f4c80240805a1701dae4806806eedc004c0802983000fe4802008016f903dc3480a0080b6a500ad3480620800b570de068803408003010d1e20800808021c101c810802a08001c1166f348342080085f007318809a08100790002c4808608016e1013d48801c0802c2f003fc080c80807bc7010a9080ac0833175000378802408003471903b082d61143540132080109107f0808078091d70004e8676b400142cdc3400100805ae50049ec80080800e5d09f02c802a02d59800060800fa12772d4802201d388006802921800220800a570f7df48006080496d0427388018917a48003c10569000ce1615dc00f608322b500012880600800191009358824c9ac5b001b0082735b00041081e008960d300005082645054c80034,
  0x7e758001260269ec0004080645d001014803e091496d00001080040802db30004f88014373b8000ac081f9db000f78801202dda4001e08021d70a7f88803c30abf0002cc231b8005a031724004803fb3c0036080bd610001e88024029800011e08029bf00e93481d0b7599c007e06ac48004e08ab7490000348046080002f08000ad060001000615252c00060800a81261858804808144ad000828800c08004cf0e42408080cc5840002a087bb4100002c80f402e134004a485870003a01ded4002676ff90000a0800c6d09a1c4804a05d80800100803d79039438806e0833ba50001dc804c1f82ac0044080006109d7a480c623d02002100801ddb01dfc0827a3b6d6c024608002a1362940808a4f49c4000854b0b40022d394b800680805aef002978804208003970293a4802e027588003e0800a7f002f9c800642cbe00046,
  0x804511007e6880360800053250dbcc25e0803c170015e081a2345a7400980922ccf00001480040800a7f006f3c801208002b3309f008080228800000408e101d00001880380800b8d00a7a8803408012970232e080c831c330003a086989500003c804a08028810061d8803c2c04d0002809834000540801c4b05ec38800c080017f080028301b3010036081cded00135c809c0846d470003fc802c14590c02ec080285101617c80500c3baf3000004810e0808a850003b080761000017d54f44805007eacc00580ed84c00201cd14400300807c190004648054b0f684002808001a300bcdc804e0fb40000ea0835a6d0000548150080077990ad1c80f069e6dc002c080263f000a84800a100003d1d2440812826c5f0009601a28400160821e89000108800808004b103b8a8800c0800233192ef0802e7c93ec00500c7c13100000480660800515017908801893b158006a0800b1b015b1c83541661f4003e,
  0xf7c28001210511c001c0800cf100a37480560872f070000d0800408001cf0467e8804808407e9000078805a05166c00264366e8002a08152ef00079480220810f790029a080740800e5d2b77f8816c0802a8b00102081580801f9102f3308174080c59f0098f8800a0801327013614800c080065502052c800667df1000a208001c199960c804409c33403b20800e9b002fa080140803b89004138802e08454d30004ec803c08116dd0005dc80c20800b030014608010080156b0c9180806c03ea18000c08002f96dd0d0800812568000060801ea10099f4803008003b3050804806c0803079013a74805e03f780000608044c904581c806208030a9003eb0801608000c508007c901719d003e2529f802b808004430f19488162b9aed40016b080680006080285d0030fc8054355bb400ba075a80005008001eb02cce08004080402b04c5a8800e659cec000408001198895cc80ba04c7400068021fb001d4,
  0x4c2100030086d267000050805a3c52e401ba79f938005c8e57f0003008008210d55b0802e08a1dd9000054801a080151100220080300314e00028080013d08001670bec5100260fd28c00400800ae5122e148026082c22500005880100bf1480038080378d0161c88024083c51d000320801c02ad68006608017b3010e3c803691a97001700800a85c7cd50801e3be864013c08001b10e22e481fa0718880064080006d1391a081a0080138b225e2080720bf34400180804b77000c148024080049300efcc801c11ed1c004e0801fe70020d08030039930006014c6d0005008017d50116b0809a09bcc402ea04181800541a6740001ea2ee4c00160800dd30124088018080055d1585688026080314b09efec80ba08008150024e8802208000b302483480aa0bf9b000dc874c38006c01e3c001100800ef902b3a08352051294001217ea580020,
  0x3c5f0001848dc6000120583c4006479b6e4000802f224003ad062f0001e0800e95075ce4801808060bf0008dc805a080089f034fb080780800fd33c6d20802a080299b0088d481a4a88f64003608a1b3700001880020b659400b810146c018c0653c4057c080305b00ca8c8054083603700008480740800c2f00889c805a080064d37171080240b3b780012040b2c000a083fd000148e2cf80018038878000a080199900336c8006019f9800142e325000060802eeb000784800ad0ec90001a02f13400180ab16400300a71f40064080f91100044481ce0818e630000a881da080450500b63480b00800f590420d480301fbd6c003c10aac4000c0800bcf3611bc80100376a4006e01fa68005a080048b7c47dc80a2080011508002d7016571001e3a63240184456c6c00121b3d68002003f278000c,
  0x8002510086dc801a08037610005c880c6022564019c379614004a08005291b79d0855e0210140082927f90000208002cf71497c803a080275f00a338805c080075501252080a80811a95000770800402a4f800080ed968001c071c40005671089400fa080582b005ee0807e080005308002090e6a3d0008081c20b00050c800c080341b01d36c8016080990d00099080b4092058002008005ad08005d1003de900104d0058000808198e50003f880846cdc700034880f08004e0d724400e44c91c4003c889e840048080099b0b9d0c80540802921000714800e080afbb000e088028080024b0122b880d80801639007f3881140801a87001590809e0e5d8c0024045794001c080023b00f714806608054eb01912880540800623046b0080a4080048b05ced882fa080658d01bdfc811408001df08003ad01e35d020a0803607000ae880d20803c4305155c800608004cd004888801067a8c800720801b47000c0c8002,
  0x80f9a90002f880dc08002332429d08026507e3c002e080052f0093d880322dedd400640803bb90007a481f80801c2d000a5c830e08000ef22e25080040d80780006080398b0010a4800e0800f170ddb60803008013ff005a80801008340d90007e0803e23ac940018c2a82400a6c61128002608015cd05b35480427aab38003c137420002e0801b730077c4804808005090044dc82000b0b9c0256080046300442881220800b3f099184804829ce64000a08016af006660801a08001cf25bfac8012087060d0001d880282a5f28001e4ec48c010a08050770009c8816602af8400122cf3580048028c38008a08011a714006480f219b4900042246b3c0010081a46500027c801a3e28f80072080094d00f9a4806409528c000608008292b5de0800e080800f017414800a03a59000743e00a800049df38000268da99c006408041f9004d7c8048,
  0x8007570385d4801e0b39b800504e5c38000a08090950001ec802011504c00420802c59007fd0802a07d55400de512a400018093af0002e08000e5080011b0bf13d006c712c74016e0800161a1f700800c08028bb00e8f883c838f0c8022008756230000a8800610506c00200936f81000014800407df04001222f0e00008041f500058080025719a2e08020afb4a000160839ab100059480380800d1301547c80281edc5c002008007791962ac80ac08016f911ba1c812269b9a8002408016c3029cb080640800b7b007098801409ac20d00002080f00800115080024b01e0410112055e8400265ff69000340807d3900838880140721c0002e08001df02c69480980801709019dfc801c0800107016554800201cb8800cc0806221012320801850b3d0000c080003d0fe0d880400818ebf000678806233af64005208009716351908072b880840066080069d004380826c,
  0x80602f01ff1c80a80808441014cd481de027498002a24f264006008005d10164ac806008004450592ec8056104ed8028e2eb5140010080002f04d79c80120616f8002c082e4dd000220800a40d58c0066033f00001e401e4400601d36ac002a0800301027d50805c064ef80100080ecbf000bb880c808008bf03e73882b220b9e4008e08002b3037038800c24c87000141c3588009c0837793000050802208004e14de35c805007087c0022082bc7500010880069a584c00440800d852cc6b480124215d0000a080016f00b4b48096163050002c0806607000f88801c08010930063c080b604480c003a080bbed003d20803c88d29800a217856c00ec08011590018c4845606a720006439ab4800542cda5000aa0801e1302089c81aa080009506f74880583e66b8000c0801c73001a40801806fc30008608062e90042148040,
  0x803d0d0020848046084b7910002b880360812497001b3c802a08000350a309880300980ea5000018800c0801b2514d390808435bbd800f8710138022808377c30007d8807e0814cf500142c80242f7a3400180c96c40004081c3cf000084800608000d3a507208054080018dd9e828802a0800aab113d3c801e080013716dbc880d808004e1470ec88026968bdc0016060540020008005cf0aafc080100371a000140800e7d019f4880280800d4f803a7880ba0800a570090b4806c08008f5c35c048056080010f08001370717110016080da050012fc802a080497300039080500a26427000010803a2eff2c005013d4a40076366db0005408005810039d880ec06e3f00304080026b0431e8806e0308cc00b40809ded0002448052080002508000356f0a21006228000059e720c80043bc19c0030080045d00633c803e08004930181e8802808008530d1a18806e0b4efc002203aed800542753a00062ba762401bc,
  0x8002ab0537d48028904bfc00aa0840f030000e88010bdf7080024080047f00a500802001a0c000a80802eb7006e5080540801337011db883c48eeb40003608000c701d6f48074714cdc0036080af33003b80802e08004c105844c80240800ceb0293f48008069e2c00a80803d6f018a9c838e080092b006720800e0802777000eb48042080004f0800853037b41000a0922d4001e03c4b0002a08009f504e1d480480802e57000864801a0800151031f888046080045500c6848066080061714a90080481b147000140801727066e48837e08150f100176c809001fa840070080263b0011648030080010705385c802a08214c90001c8800e020ec40016080006108002a515a951001201d64c0024bc98bc004e08006c50f0d0880200806b390023f8802e0c7074001e080017b08002dd00da71001807e6c000741b6ae8001208000e50e61d480221cffb000920804bb300113c827c01f97c00a804a6d40228,
  0x8012c103ad34810408003df03001c834008000bf080015d0c89f501ee0975b0015a080007f07d43c80080800bfb001ccc804e3b597000180804283022e40802e080443b00092480303a06d4003c0b766c001a081a9c900036880283178c8003c080003b0c98d0801801c920003814f8f0006425d958001a24055400121717f0000c098af8005408002b3015eb0802208314450002c4827608001370b03a0800c080003d10f068809e08cbbcf0000948022080fa9d001a2883960800bc300524480143e182c0012bcccb0001804c520000c081a7050000f880225410440032042320001e080a65d000764802808002bd1adf6c803e02a8c8001e080024103cdac8030bf396c004c0800c8906cc9c80a416f31c007c08047b10004d4843a0811cc50003108004080010702bf68800e0958fc001e06ddb0001605da8c001a08ac5f100005080040802047005c28800e,
  0x80319900c2d880180800455226ef880180238a8008208003ad003eac82cccd76cc008a08005770041d8806c08005e71b6b60801e1120c40064080015b08002ef00bcad001e1f9e60003c064de800125850e4003e08046d303b5888018080043f6bfb28804c08004ff1629c08036080007107da2480a40803ae5001fe4807c198e34001e080f6070031c8802401fad000b0083ad3f0000708030082d905000470829e0800f5b016dac857ec5ae9800160227f4003601cf8000500389e000060809829006284801608da1f500004880301e03480008019b880010080363b0005e8807404a51000160979d0100000c8006080215f0224288038035848005e080011505d7ec8084baba6c00260802905001c88802a0d0cb400700800e6b0046a480560800eed0038f88006082be1f0003148040d615ec00243e63c40072059be0006830239000ee0803a6d004e8480c0,
  0x46ba8002a080138102fb2c80540808f2300042c800c080269b00e66480de0808d3700058880560807a2d01297c8040080183b0d53fc8012080872b0025f8804a440c24004006645c000c0800dfd07b0fc80300801a89015a1482160800eb1009de0804e21654c005057bf84005a36371000040708a800600800089059e9880ea09d50c003c0a36a5b00000c8132080025100d27880020789f4008a08011a7143a20809008024b509550081a2080618b01070481a404c65c00560ca808003c091d80b000010807215046c001608021730681c0803215652c006008004cd0d46fc80660809cd7000970803a08df5400320800277072da88064082154b000690804a6afdb4001005dcb4008a080047f0347b8801a08a698500003480be08017e90392b8804a08005bf01e904824ac95c10006204e25c00240d3a8400820800029118800803c55fc98000e8dde140012,
  0x3c69404b60800b9300d6d8801e0804e17004a748016080039703e2e08012080949f00855c8002080391d03183880820dd634005a09d14000120800a4903ba248012138078004a08036af00763c8096021838006a0fec1c001ecf6588000c08ead0000818fe800016ba516c00781c2a8c0030080aa3900027c80060445c8007208007b5139614800e080ee4f000658804616c6740002080157d00fb98806a080106903d6448030080d23b00090c801abbcc0003f004b6a002be138664003a08008f90cb67080060381b40042b27ca0003c0a00680032077e4c00100800da34a748c80a20b4f600014080006103b4688012080045500413c802208019490995d080366da424001a0817a3b0000b0800408009e3020a48803c1f785000200801d950077b080580aa4c0000e080213500086c82a6063ad8003008068710128a88040,
  0xfdbb40326040d08004681e03400e001ad94013c08011ab0563c48014080d2e30029cc80225d4bd80006087bf400020811d250007e880240801237003560800c01b3c8004e0875b4b00007c800c6da164003a3fb76000860dfdb4001e0800665033c38808a3a799c003c080030500678480160820123001020803c08028d5003dc8805608cdcc700002c818620f570019008001a508003e500bc110020080e2d3000230802a01ea540010371c0400244bc144007808001eb00bae482ba08028d900887081000802a2f0c7cb0800c09a5d8002c01f1c000286091b00060080010f01e2d080c2100001f0c34848028598aac004e08006fb009b4080060800607008cf4805c0814e7b000154800429552400680800883051c8c80480802e39001054801c080056502ffac800204e548003c1936600082b9312400e00fd0f4008aa5fb98020a,
  0x80113903f820802e2f940c00e05b646c009cb3d91c00c464d9640014080096b0387a4803a03d9f8001a0dc39c001008005290084548008080f8ff002f2c805a0804e4f002bf081c82ae6000022199584018696891000062c4f54000c0800083080013d08639500e60805d65000640809411b8a8003c08001cf0086a084740ebd88000208037d5005bcc80360ef018008801bcd80014088c9b3000050802808003b91da9c08086a5fbfc001021960c0020216914006408021fb06ef4c8014997b34007e17e1080024080535d006160801008001cd08002ab024181001e080edfb002634801e0800449109848801e080366d008cdc8014080016105fa8c802a0d7cb000060c06640078c42e3c005a055ba000de0802813005f3c8054085582900031480280804ee901601480384715440036080842500047081c00d3170001e230e8c01b0,
  0x805df100035480241c2a2c000e080d5c7007190807808002cf05b880801620724c008a081f26d0000c08134244898012c0e5d800034090db15000018801208000c13397bc80660800ab5ae06d88050773a3801180808d5f000318802a030654005a02d8100060080002b080016f0da9d1003e080244d03ab448016080169f00439880180d1c58007809e5f80092080321d009a0c811409ab1402f20832549000138802c0db34000360801a03001dfc8034080077300771c80a810000292d561cc02633d1f000580b15a0009207f5ec00360a77500016153f9c004a0800371d8895080b40801cb701da08804208000bf12398c8012080047f020ec0803671cbe4001008006ad0ad79c80502bf11400d208004cd15ab5081960800f95011334801e08003b3011da880740800065035020800c08041b703ff8880283a195800060802a73000aec801807c4c4006c85e8640002,
  0x800923029f208066080311900136c8028669bf400720ac7a001a602bbec007c08008e102354481d608011d700cb90851cb43d58002408004eb022bb080460800851001b24801a0806c9b00b3308004028128001e08543bb0000e4802a7d3c28000c0800089080009701fd41001a10cf54006ac9f528002608407c003a074fb8003e0811c710002d480820804e3d001458800608002bd10f92c806808021dd001c6c8010075e6400f20d4a58003001f718004808001bb03a5e8800c436ff0003cbc7128002808009a302e36880020838bd900016c801c0801e130054fc8006080022d388800812c01ed38005a3aed7401be0cc608002e080143300821480140e3b0c03f60802e7905a9e8800a0801343337fbc80d80801d8705f3ac801408086b300049c801608021d70007b08030080008908000b30e8e9100081fda8000220800b1b13691480800816abf0010f4800c080059305b82c8028,
  0x8003df4c22bc8352080b7d3001128803050626800200800c2f3eb6e88178d085b8000c1dd00001b608002ab0058d480f80dff9c01ba0800251007170801408194f5000a28805e08004490482f4807e028f5000300ed7500084080094d3a6b788002101c5c00100c689400140804cf1001f94808409bd2970000148046080ba2b0057a880e40804d510060c08002090e8210000148096c474d000ea0802cb701198c80cc0630ac0018785d74008e147258000e08047510003dc84bc898f3c001c080411500995480b60802b4b0384a0806608153c50000c4800a0806673017c4080560c568c00520e6af0002a0961ca700000c803c02909400140802dc5018eb4801608000d30b87d0801a08000a30447dc803a0800b1511c5c8808c080035908004690100d100520800b9b075abc805404caac001e080038f04a9b8800601cdf4004e083a08b0002a080480377d0002a08002ef5c7b94806e,
  0x94d56300002081e40808d01000f4880180802e330019988114082b9c300018084e608000c102d1d4803808084a9000374800654ced800181cc6a80052088392900003c807808011ef00dc148002071650003a0a7cc400120800eef0adb6880202462d800848e8670000c08001b124bd98802808007ed0020b880300459780042080101f2d1674806804975c00302baffc007c08210490004a4806808f8bf900004480c408000f1016e2480720800a1300a7a0801a0801ab900f7ac806c080a2d1000ee481fe0804c7f001c188312522eec025e038cf800060afbf4001c080017f07d0f480fc01aacc003c080077900ed6c802a0a419000620800107d212ac801608012b5011100803c080e833000eb880840836233000480802604ffb4006c2d6be40004080bee70008c480300801d9f0b295c8006097f9950000188006a9e42c0006080018d08d270806c35ec08001a0800b7b03d6fc803c,
  0x8167cb00273c80080827adb00005c8060161b94002e08005db5c7000805008005cb003ce0801c0803c2903ffa88008080da5d0004888040101448001408002390073908090082d9670000708090819f50001c080082100d458802c050c200006081f49f00010480044fffa4004a3b7b78019e03a4a40282059158045615a87c004208002b3080065b008b890004080398b001380803803c4100004080fa430002288078080007f04eca8803608008cb01e5ac801a045988000a7e6c0c002408000df304a1c808c08a956100008c80125d1d60007cbe55b8004e2c3814001e0802dd3004bf0803c080016f08001bb034e1900322a457c002a180260000a080007108001370260c500380802065088ccc805ea07d60001e03f654001e0307980006b4d8fc001a080050312dcb8802e080a9930004ec801408003e500edbc80701362b400120802be7025620802a080134528c44c80b6,
  0x41c91c00b62faf88001c08000bf1ec4808096082824d0000fc803002612400080800a6303ea34804c0802b4b000fcc80140807ed300043c8040080009d7c29e4808c080166f003ea4802846074c001e30f6000042742efc022a08003050783f8817e08002515de4cc802c071eac00601ee9d400361d8b0800460801e1712386480140ae3d4009c0807d09000f64819e08006f1077a80801801da7000880ab3c0008c080a3af00030880300acb6800b40820545000220805a08046c90051948028080163908ca9c802a01b858000668cbbc00203cdf4c007605bb30001805a2a0008a080051b00426c8006086b8f900018082460804f2d0065f4805c0891b430000ec805a0432f80088080397d0023e8800e0bc2f4003c0b39ec044808dbcd3000054801e081c69300013880200813e010000c8802808000e90a45388084082996500018080080803feb000b908022,
  0x849db1000288800e08113ad0006d4803608224090006508030c5d5f000522c7c3c002608000b308000bf1d074100f038de2002a00800161061160800c0809fc10019d8801208066b5000bb4804608013ff0606d8802a2caa2c01b2080064d0f21a08132080260b000b14809408015c520b8e480060802a6b0105a8800c08001190121b0812008000610f27908036080148d02469c800c080d3eb00039c806008001bb7ff47c81b808341e90006a4801e080963b0010408040080a12f000540800e080446f00293c800a056f100050080138b06b6908016099b4c006c080315d00522c805a08fdd2300001880c2399e6c01b008002690495748078029a640058051774003c081ee1b0019448048ac3e0c00360800f7f00a2c080600802417000c0080547c3c68007208176a70009848044082abd5000064802208ad3ab000018800e10fd8c002203751800129cc9e400485b1d54021208000d3080010d07ca91016008039e503f63080c6,
  0xc0f66c00420800097344ec880260806df70003a4808808000fb1015ec8042590da800022c21840024048b3c003c32786c007c08010bb12918c80020803749017e488004155760009601b4d400660800f1707c21880360484440030a403f4015e317ba000ac080b9990001f880aa09784401da05da0002320265d4024608003550233d0802608008f93fa78c809603d298000a080006d06afa480540800a8574cfc480540800b8d6c236480140c37fc00180824c3700013480127fbdb800160767ac0062096a1b9000028803c08001c100df70801e3933d40016395f280006019a94004208025ab0074288036080052f00795c802a4941480008431558011e051e1c015c0801c8b0bed1c806c0800d810deef4804416b79c009c0838099000614803c01d35400240801e710057bc800a0800161080037700d5490080024cc80088,
  0x805701018418810c62e38000661edd3400060800a13096ac8800217e3cc0028401acc001e0a7718000c08000974f440080ba19a424001e082332d0000f0802608044c902b30c80d2a4726000243ce8e800180aa29ab0000088004080075514a360803c080010f0eef08803c0800f470011108006080a6ff000e94803601972800242304f0003c080003b08000df1af35900fc0802aeb000b4083000800241069fc0809601d5d401380515040002a576a0008817d7b0002408005d1013368800e08008e900478481180804c57010df4803c0a752b700000c802a08003f57d361080140800cb9001ce8805e04ec9c001a1434f8005e37c53c000e1757c00016098454002c0a103c014408087c700398c802a560ea000460a350c00e008045a300cf74807e025fa800a008024cd03af9881a63bdd2401c214789800460805dd70054548138,
  0x93dcc00240807d1d018004805808074e10004d4803e0bc960001008001f300b400806e0801bd700c4048022080062b0091208012080094d630dec80663b0a9000a80808ce300c2a083bc031dc800184aa9c8006c08000611ef8208004081267f00289880140800b3f433b108036081e1af0006ac809608b30f9000068806a0addfc00180800a7527c60c803c1922ac00241f5a5c00a8184f14017caf3eac00102ee234004a0806d990072c880340b77b0001a080386f012b24802a0800139307978806608003b900da9c8022a88868005c137c200022961ecc002c0800ceb00b78c805a08255a9000e3080420952b3100001c802e080041b0078f0801823a480001208001d3121f2c8014080101f07ffc4801c15a98c009610df100044081f145000f6881bc0800ce500da5083c631d98c02280686140040080007f08001af02f25d004401bbcc00120800241080026b039d290018,
  0x80026b413e8080300e35e000320800f4f01f2bc80480800a852e0324808a0affdf100000880160808e79001b6c802608003b3005ce0802820dbd000140805fe700f5488078bb8b78014240c5cc00260a29580142b40ec4002a385f5000b003f1f0028cafd958013a080e80700050c81ea305c1000a40800e1746daf880100871c8d0000d8800e080078b08009490023ed00281000043345654800c2c112c00203fef74001e0801aab007168806c08003051f36f0802a276d04005208021f1034b7880724a12ac002a0800a81005be0801214ad74003808005adb2038480062e8c40003cd52ca8005408001150cd220802e0b223c00b40800e9500d584823009bbda100001481de0800dab03d8c083c60804a03008334802c0323440022080089f002b68803cbb9620003223225c002a08002ab00e4b880120c1cac0012282b2000ae080ac7f0019c48018,
  0x80150b001f1480ec02b57402025a6b4000066de0cc0044080093562a83c806c080008b020d8c8022372ff0003008046d5027270806e0802ba90070f4801282cc100052ba07a40008080a35500107c81c6080009d08000b51fe571004402909800063f74bc003408016d90389dc80320800d0134085080d68b5b7c016e0800d3d00a938808c079270016c0813a03001d2880f601f374003c08000c7013e0c802a080208902d120804208032ad026b14804a080a98b0049d880c608d8e290000148012abf68800180806c65000c68801e0802eeb0014e480065c66200024080026b16821880100a84f800120807f61002c0480ae0800ed100946881700800cf1002558828c5b9d40005608179f500045482222773f0015c080065b162fc88006082ef5500020c802808008f5008c1c800c0800b7b02d7bc80023cd9a000100cba00001a34c034003c081227b000614805e6ea858000c,
  0x800fd901b15c801e0800923004b78807a0805e2d00d864815405b9bc000c080b2b7001e6c803608008bd005958802a08003135b7124801209e3d0000c080166d00e6288008080ff9d005ee8805a295244000c08057e500049c802208012b5009528800e2667bc008e080074f00b040800e08d917b00002c8072021a4000aca92108050a081cf8500128481dada5e600014080e545000c88804ebd01c4002e08008c30bef8080200809133005b408102081947d00031c801808000b517e064801c0813f2500102c80306bfb740020af7a44000c08002c509db2c808e119d0000440800407328a68803008002ef023a288016027d8c000208073e7013a98800418000130d9c20c0320707fc005208dfbe90000788084043dd000cec5ad4c00360806ac101728880ba08002dd00a87c80fa03012000722acf6c007e045180007408070630008c88024080da51000af080b2082cec0168,
  0x81b98f000294809e0267e0010008103bb0002a0806c080283d000fd88138080003d0be5a880440802cb7000bb0807e080d177000b5c8016080022353c6b8800e01cb8c004001d244003c080015d0caac480240804d8d0028d4801e08001b1014c1080c8080007103bf80802208f9c4009606beb0000e0803121001b2c8006080bd1900135880480803ab7000578803a0805afb000bac85a21a9960016801a270001208f489500002c803c08002573f8594804660f8e8002a08002830bc73c805c08000d308002b308854500c6080539f020710807c0801f9d0e7c7880ba080015b18c9b4804e6aa328000c080260f0008708068080055720d020801c080366d02560880125c51ac001409f505300001480641370040036084c3a90000d8802c08105190005b080600802ed30068f0809a04c7c4001e24156000669387e400629238900606da23340036080309101fca880220fae84000608001a528d8988042,
  0x8011590010bc8014420f44002401abfc0010080097776c6a4801e08006f1003fc0802c0dd4580012992c8c001e832628001e08009efcaaa5c802e080a897001dd0805c63d6e8000c0f54e0005a0e65e4006c08008cbcb98b480ac0802027009324800c5b55dc00180255b4001803dc44003808014452077dc823a08008f500412080181012700120030c5003d2085a28d00004481c801b214003a0f565800848355c00030302160000205fe6c008208022b70841088006029e8c001408003cb015a7c8028080285b071ebc80360813c99000cd88006080002f08000b35b485d001e08000c70f2b20802a0813c0f0004a480b40803aa500153c81f208005990096008002080006b407a8c800a080529300dab88014d0dd4000ba52f054000a080095515c3a880380800c9d0d2db880400803fd3000798801808002f9020f8880a2d1d99c00e0080bab5006b84819c,
  0x8004070ecb44802a02cc58005c0803cd100242080d2cea8bc00f6391b10004611457c006202eb40004c080017f0658c8803001acb8003201df54003c08029d50327dc802a080351d086368809a08003710c4adc827208001cf12bf80828e080729b001274802e0a93c8003c08000a708000c10db871007e07083c00840340140024a2d674006825850c004e1e9ad8000a08000df080026505948500ae08006790479b880c801ac68001c088bdc30001208020024820002208002bd026b5c802c081101d001d6c8006c9d83800240800623a0df308018992d4000160802417000a8c801e0801eef001158804e080015b11f604801e2fc400001e086ff400960803acd00088880180801cc9045198805a0802f29000dec802a08000c5146ee0804a4f8d9c01e40803491007284818c085e2370000e4836c080a8fd00543c80140800de503c0448042080001f80a188803c080026b14de3080b2,
  0x80137b05580c804a0646c000f002bba0009c0800d790812688340079c0800060804d95000da4800c2a62640020080035b09a9dc8058080194900201c803e4368e8001ca8be20000c08014330aaaa880b6081e3550014e4803c08008db40128480541208fc000c4564c400120800ef900f0808004c8f0580078184788003808094b500119883400800f4702d1688012144c84007a0800e950e85808040080010d027c0081340c74c8006008031db00528880180a288cb000008831608000d303885c8042080023b007d58800208bd3b900001480a8080015d00d31c806008006ad01d89c804608003370800737008929003c080032b080d60804e080700f000c84800813b2e400220805e27002970806e047ac4005a0802867002d2080541f1068001e0804a8f03d19c8052d5d338000c08003c7010bc080060802e250808d480200b6cec00160808ce90076388024080009d0cea008006080236b0ef0348024,
  0x7aa80001808036e90073d0801008000c52b0a7080201664f0001c09a8a80008080095f003e98803c067af0006a635964000e161a4000245e2e080028080013795b4e88032080030100eda4800604a7b8000a080121d05f7e4803208029f302ecc0800a2d6c0c006e0800ac1a9673080125d4ffc00100805fbd0004d4801a050618002a0809145001c9480161e8928002408001bb0800641014af101106005f000a8080751f0073a080fa028cbc024c97c2cc008408011fb02010c8032080f9710002f8800a08001372d837c804e08009430028088020083972d000398800c094c2990000208042080d2a7002edc80840daad4001807a23400063b30f80012050d8c00540800277080035500b3e5000a08002e706e50880b4080157f12c6f080f05d4b3000b00802911007e70831c08003050078a8810a60002c00b8080a17d0088d4803817497c000402c8a40024,
  0x6e7c4004c080033706ed0c808a080002508004d5068a0100020800e7d01839480042ab10c006e908c68001208052090002ec801e058fb8000cdaf8a00036ca0394000c08007450027ec803692ac1000581bc300016a084265f0001dc818a0792d800de080049302ea7c8036080319f0017d0808608058c7002efc806608112990001b88018036548006008018370108888034458040001a9cec2c000415b5a400806d397c00484af7c4002e045f78000e086a7cb00002c80242c65e4000a027de000380c1f300168080055d0169a0804644895c003c04d8a4022e0801a2d016680804e080043f0dbd44851608008ef00b05880123a6efc0062080044508006f7004431004226b96400180bf2ddf00000480520ef538005a080067f004164806e0800125024b08802a082635f0002d480060803b81004688802a06ad9c002a08003f50046608030,
  0x8063c1003cc48028c22aac000e0804e35014510802808035c3004bc080141d7a5800b408010930014b0803c3f1a68007e6ca864006a08040b1001458801a0801f0f001f048058080189d10251c803c080b30300332480540800e7101824c801a334b10009a0800805016a64821c43b81c03323aeb200252191f3c0004083ee0300024c8042134cd00068081104d0011e080525885f40018080013708001a509756d00320800815241b68804e57082c013c080108500879c8020080152501886c8016080040715889880380804879000aa8804c080044909ed6080260246ac00780ba5e400480801bf707ee74802e080a2b30005288012080413500051c802c04f4b4004c43374c019e080a9bb000558800805b5b8002808001a3091de880020807cd5000d4c802817ced4001a080349702c6c080242d7028001c083ed110002408264082e52f00028883c6080010f035fac80081b99bc00d8,
  0x4fe828002046cda8004630cb340072080575f02e998806809de08006c0800295080065b005e11015c056d5800722429d4002e0800f255fb00880180809ff5000f1880960800b9321bff4800808001f300dcdc8016465de000842ebd98006c08391c3000540801ad7b27c029a080074506062881e616ab84012423277c0056221948001008002f902f68880080f29a80010081a80d0000a88048080022d1b96a8803677f63400bc030a54000c51224c000a3a3968001e080045555787480120804339010fc8801208c4b0700003c807a3d6db0000c080238f000748802208696a100006c802aab2e80002a02be540014aa623c010c08008ef467bd480a40800611004ab485c82178240014a369040028019dc400068e5210006e034954002a6fc9a0002808001a301a19080260815911001a2c807c09e58c0068,
  0x1ba400010051d200018051ab00038470a800070080824f0001e0800c0800e3514dd388006087114003e0800623076c00807c0e62c800ae5d6e4c00480800a13008fac8036080050b006f30808a080111502d57c801a09db94900000880900ba57800e8027a68053c08002a590fe008012881dc4009c76589c0010080227f0119dc80060800d1f829038800c07b720010408014751ba65880100810b61000f18808408021f500087080121590cc001408321c500022c802a2fa670005e08026b30123fc8074474244002a0804f7b000fb8804601a6640008080247900c01c800a05593800260801393007cf480460878779000030804208024d708eefc8012c6e80800200802acd0064488030080220900074880b4080009506dae0802e08001378c0de4850008009590084f4819008030ef000e1c803c1dda14002a080023b08007c300a489001403011000300801f010042b08004,
  0x3b0dc40084068d34004004008c003e08020ef003ac0810c08005170059b885ca08111350017ac800824a54c001e9f09b800481d8288001c0800029181e0080200800251080025f00bcc100180215500022080033dd4fc6480062b7940005457baa8007808008f5055158800c080409101e87080140814491000398804e60bca400280256ec00420809d010002288008080144d001e88800c080097109c730802810ed80005409941df00001880aa2ec3e400060801d21012f58800610339400c0505e5c0024082b66100031c80280802afb004f5c800c0833fb5000474805492d924002658b118006a0802f11001d6480500687dc0060211264006c3801640264085bad7000094858274d370005e4aaf5400143a597c0010080024b0899dc802408019ab000b7c803e01a64800060801f5100a64c8052080038b052f08803e02cef4001e,
  0x8017e119c208822606e304003008c370700003c801217d198012e039f44002a057fc800520822c75000cfc804e0228d800d81f5a3800aa0b279c003408000ef2cc70c803e08006a3008950806a63b724001e08025930235e0805094580000a008005f3248340802c08021490281c880120802ff9004b8c801e08022db000a28807208001df061dec80760a8d38000c04dd60002608052c7005f0c8048080316d01fdbc80ee0806f170024a8804e08065c5002094804e5a26d0003212f25402982638a40380bd796c00a2039b48004e0e65040004859f2c002008002570800751007a9d0012080076107c5d0803008034e1001a908030080035f015010803408001a566f828804e159c24003c0800a3111af0c80cc1ff2540096d267b0008a080122b0d571480fe080258100c5c0800aa48d1c00388a1bdc0066100bb00034087fa80062,
  0x2923a0008e080c0d7002b7480320800b9b015b6080b4762478006002e56800189594c8001c080061700f15080b608001eb04a1a480f6080295d001928803408001bb08002e3041c110006080009d08000c1027e4d00180657540006028ff8001441d6a000420808843002ffc805e18f1e0006602bdf40336088a5ad0000d8833cb92cb000d24ce21c0062080a90700b258800a080132d0073d4800e034678000cb67040001008000a711fee0807203a68c001a08000f108001330ddd3900700eb63800660812a5b0000e4805008a7cd500001c801c080298f000a2c8080a13c2c004e080ee63003968801008004250068e8802c08012310249d0801e081905100018480660801f9d000a7880780239d800040800551002f1080ea080144d01b4bc80025e36e8001e171f4c01564ee8d001380801fff16244080820805da9000f0c8290055b7c000c4e8c44003a083677b0000f0805c,
  0xdb1cc01bc0807a7d00028c83a222d66002f408002591a2288800c0800c3101856080ac08004cd018a088048080092f001e18800e07550c00de08028bb003b60806408021fb00b928800c6cbdc0002401d4a800240802c69008fd0806c05ac780002080d95700460c8060080398303c244803a080014b0f0420800c0801ff302ccb8805008023270006b88004021ea0000e02ab3c001613b528003e13d384003a4a2158006860987800100a2468004808163070026b880065508e4007a08097b7004c1880d00484f8003c080564b000db0800c080008312bda8808a04aff400140802f27060d3c803460cc3c000c08014cb09d26c80fc03f1a401bebb4f68021a134ea4002a0802f5102454080080922351000010805257399c038608001df056380800a635e2c005604ab40001808006d30025f0802a1a696c001e0a07000030,
  0x8027e302df6c80a211cf28008008000a30799b8800a080667d00273c802415f96c0002086a5b50001b8801c0801e3d0dbfc08068080005908000973a9e1100960811731004d5480a803bb6400ee0800493dae338803c0800bfb03666080c00800b1b108f60800e0891bc0036080387d0026c8800602b93c002409a09c00520461a0000802afd000180626200006080006108000d30ed2ed004e08ff49300003881bc6830c000dc08001a505d588825a894b2c001205761000ca0826347000774824c0800653005934801a02bc700004081497d000228808a08000491f24bc803204e61000120800aed0a951c802a0800a7b564a78800c0f47c0001c030b880030b6e48800020800c2508e24c806c080050300ded480040802581047fac8044259e140022212088004a03ddbc0022080001d099c60c07408028810076b8806608004b1218b9480040a6f14002c2498440078,
  0x20abe003962b979c00a80800b9b001574802208043c701ae208012086c5e900012c80ae080013300c060800607b624001808058a3000c2480c608568090001c880ba0800d55010404802a08002e700e79081ee08114710003dc800408103e100303c80420800bc38907a88050081a7d100029880060800047067a8480160806c3500b850800808041bf0008c0801c08010c109c8e88020081143d0020f88030080245f000c38805e02b8fc00b65f2ac000ea04899402ca05051801c2bdf31401600745d4004ebea358000c08000c1080010d013f210024127b18006c026c40008c08e598000c31a330002808063430003c0804e080008926a81c805c3bcb940028080067900a3d48032100006d2168a8802873de0800680801a6902d74880d226a3ec001e28bc2800067d2a44002804d544002c080569b000dcc8592080015d08001c900d3e10018b610f000360800dff0322148054,
  0x7ee380003c04389800280800fad009048800e08006550800883002aed004817575400241b740c00ae0801e891824b8806008014b730c668803a0806a930097bc800c08006cd25335c8018050724002408002815017d4808608005510053c8809a080024104cf74801402cfa4007c0801bf700084c8044080011900d64c80726d2ed8004c0802add0738c0802c5c540800105781180012213dbc002c080044f1c86f481aa0281a80246046bf4023a080b7130002a8809005177802ca5f1a3c00347e758400480523bc0042081518d00199880141c9fa00040081473d0002a080060eecec00060808b5d0016688078080008907c7888012080177b01fa6480081f0b1c00280802b3d00a44c800c02dffc000c083c3b900006c800e08012b3040c28800435d9c0006e0e86dc00c6080188f0049e88052068d0c002a0808cdd0007e0802c084ce2f0002488054,
  0x135538000a02ca9c00320800679003430800a0800cb50b52fc800c20889c001e0800805004788800c0a62f0003c08004634fa988807408001c9065450814a084bd1300008c802a3dca780034080052f0043e0805a0c870c00aa01d97803000803127000d18836c080017f0f6c80812c082a1e50000b8801e08055d9017b1c801808014e3014aa4803c080031d004e8c80520803aa50155a0802608047c3017e4c801c080040f072ccc804e08414bb000180803c08003132b2df88024080db3b000240801a09fa003000014801e0802737000d70802208109d500219c804e0807441000f90800c433698004201ce6c004814fc6400420ec4c00018a3a4f0003c5ba868008c27e90000300801b2305762080b801d4f0003026ebf0022808051d3000480838405b12801c8022a88005a0800139069d5c804a2da4200042080018501354c80180803ab7000e5c801e10dc300018,
  0x4737c004e0830c310000f0803008010a5001830801408003cb139d0880821948ec010e080029501ec188038082906b0003c880063cd64c0018084259900004c80120802d890a29e8807e21f6440022024048004808036ad0048488068080005908006830530f9001e865f7c0046080026900f99080b40ff198024808000df0d25d883360381f40010080011903438c80a4081cb0d00016c802e08009c707c03880260800ec302145480600800dfd0a2cd480040804357014acc801a0a0660003647eff400101fd994006c0800067023c7c8056080c76700029080040800025080024106a8a900500b433f1000008803c0802fb309d7f08012084e1c100006480041f02b4000e0fb378009a9bf55c045c0803109006d14838a965fb800082067f8006608015250da6a48028080076101748480e041f954003647a430006c5d5d68001847ca0800100823d0d00061880269695fc002a,
  0x8007c30d2b7480760803fdd001428803611904c0060155bbc004ac174e8005408008bf00263080962200fc00160800581012b888062087be40070080c8290006cc803609146a700001880300a6e1801040827c17000a4081740802a250013b8817a0800b65001f4c80060ef528005a0802fdd00abdc80cc08001a301a1d4805208000fb080015d02a049003c0801549007fb080e00a6af0002802cbe0020c1dc6480142080a85500020480121a57a000020807beb00b50c80600801e2b001324803a08010b10157c880020801f4b02ce8480524e3b40001e080040f03f114805a2ba370004e0800bcf020a6c81100800c610059e48066080035b62a838803a080142f2833ec803c09204c00de08056830013e082c608003d10be4e480122ad2b0004208000e910512480c4062b44019a1e1f70004cd43898002c039ac0004e126ebc00c4081d9b70000cc806807a5cc00a0,
  0x32c4fc00122d079800080f4c180034080346d044c108038308b40002a14cfe4005a0bff6800586ec658006e0c670c01f60836b290003c080480800a6f001650801a0800d2d023494801e08048a1009140800c0800e9b018bc8802a080022d009914800c777eec000a0800bfb00bc2880182bcc3800249099f0004a080089f016cfc812c08011e702227481780829ec700006c804221b5b0011008002bd01687080300419b0001e080c56f000dac8064083400700012c8050af2b0c007c08026ad00b154801e0802ba5000b58801401dc30000a085e4c900005480180637d4007408207bb00032c80a008030fb0004a4805008084af006c9481bc080007f020aa481e40802329001614818e0803ec5048c8880ee1e27b4000608001d35e3b00803208025cf001b64801e080095f269960800a080018d02a21c807208003fd0c0258804a080bd610005e4801601c848005a0806221003c248008,
  0x8028c10b5dc480aea19340001408092830056a880880802eb7009c18803c06ced00018225de000540994873000018802c081dcab0000e08010031d40009008151750004e08078114b1000020bcb1f50000048036035ec0001008001df013260801a746c2400e4126b54001e17e95800400825f3d0000a880e615a3e400a80983ea7000014821a08074b9003858800e01a42c001c0265d4023c0a09ac012a0830c8300034880367435d40012a522080024080001d0a12e08024080c17b0005b880683bcc38002a8cad0c001221581000060800f4700223480060820e33000fc8809a080696502184c801e20b7b800260a0fc4009ca803c4013c080011b00e33480364fabe0016801afd0006808004fd074c8080b2081391500371480a403733c0448080143b0047f4813e07b078005642067c002238a3a80006,
  0xcf213800060199fc002e32b8c0009e01bb14007008016d9000ad4803c080719500036c809c0800c913a7fdc804a0806f3d00056080be080535d008e8c804e0994c801e20c795b50000048024080040903d414800c0800f07001fdc80e897b66c000e0a43965000008802808008c3007458802008b6b2b0000288228080048b32ad7883b2080221b016764805c3844240048080028d00872c801008001850142ec800c08002c55bb33c80a80804f0900b40c800eb89a680010080cabb000558801a406004002896e52c001a0804fd90241d080220806dc101ba8c806c080eb5b0002f4802a0800907023c408054080026b0e8ae8800e1a8814002a0c69c8000456a1e00024082a7250001c88068080239510271880a0080edf7000af8807a0ce324007801f694000c033b3c007e098fefb00001080f608121250006148028080183b098ebc8006082ad210005288066080052700695485960804997016750803a,
  0x80b694002e080065b02f40080180800251006750802411dbe800020801faf0445fc8012080004708000a703fe2100241e5318002216bef40020a7867c025202ff9000a80802a5f0012e0801c08005c906e7a8808a080bf8900054c800208029650019f0804e08007091ad38c8034335ff40090462dd400c80800611024124803a08039e504e648804408003f15ada208120080c1090049a0812c0807ea700771880b4506de0007808e36bd000010801601a34c00180800d6900a854804208003cb00609080140d9fa8001c08017090dadf0801e0800aed004284800e0801369275d88804208aa6a500001c800a048480001ebb31940048a8915c003c08001d30115bc800c0819fd3000ffc8032080013d044bc0803408086a70002b88012065a6c00060801fe700f5b8804802e158005408063d90006f0803004539004861296fc00de256ab8000808001e7122b18801e08bdbe300008c802a,
  0x15166400ba080079f04f718801e0806845003f5c80364945700010b4fff00014091ea53000028804e08003ad0076b480060800c110025c080100816f610001e080020510340064080045d1191cc8020080042d02b60c806c1d30ec003408048f700624c806208001cd012fb08340084bceb0002108474080109d0d61e88072182f1c002c080194511a0ec8010402eac00660809e87000780800802b730003608002ab864f2c804608004bd005d788014080156b001d308060d46770000c08008bf054d588030087ee750000e8802a08005ad3a285c803020a1540064080003508008f905088d00b40800335010e6c801a0d3d000006734e84001c080026501167c802008033c1004e5c805e0aefc0024c08020c30156d880780ae4c800bc0814a35000140811a0802897024cbc8228c3a98402560802383009d50800c076038007e080009501dc7c805a0243d8004e21bc1c004208036350604388026,
  0x85674002c080cd510001c4804245cd10007221a75c002808033a100534c8068350834001814a554002a08003593647a8801e08c0dcf00004c801208071ef00ef78802e01cf1400e60284c001c20801b411f92ac83c0080393d004474824008000e9080045d01103d008808032cf0768cc800e0807381012b30801e080281b00398c8004c41d9c002a08004eb04cf68800c08002ab219a20c0020bf9b6f00000480b808000970193a48054080149f1f4724801e085b3a5000048806636b4e4002408014b700d584801e0227b800080802c7700248880600800199504118803608089ff0040f4803c0ba6c400480807e9b0001f4807c0789b401b8699bfc00dc08000f10113c4833c0801091039d2c80320803a13002d58804c08000350595e081fe09f234019e0805afb00085880320829d1d0003c4801c08008c30717b4801408011450015f4800c08002ef06e2dc804e24d8d0001e11da64000471c0040050,
  0x8000b3058320800608047fb000b64803605f80800200803bc300654880060e2cfc006c1973440018039284002a08098810002c080460801e6d021edc808601c80800880804c550010f88012080f69b00062480c86ab3c4001e080034777d6c8806627cc4400580800ac10034748012021228002008063b30071f88066080522700128c803a07e25800200804dc9003ed881122a7be407620800115181da0800c0361c8004a080041b006634801208005e70ee870804e08003b30288d4801c01fb2400500800b6f00349c80180801a4d1f09f4803054fd1c003c08d4c2700001480220801c3d034470807e0803d73006cfc80020845521000070801239e2fc006c0803853005ca480340b4bf400120808af100217880200825cf9000cf8800a080a6250001a4801408001613d205c802abd4658000a82955400240801273006ccc8050499c64004c080e7cd001584808a087a01b0000308012,
  0x8164c30018e4800e05f518000c04579000d0080005309c8d0805c08002a1019ac880180801471002ed8800408000b5080020b07f3810014045838000c05b540006c1f4d680024080148d00166080b81edcb002b22d31140006080195b0015c0805617906c000a0800949016f80802c1c7768001c080144d050610806c08077050045d88002080007f072eec80b435d77c00820292f8017a3c963c006e08150b90007a88054080006d27cc10817208163f900042c808a080159b002cb880a209f99c004a2ed360005e693edc00320295c00024080041b006778801e08aa2e7000044800a08da251000018805608005ad02b8d480760800409090930806c08000a302eba880080c24280090b2b36800300801073016cd88054080d9250076008036d851d4001e0807efb001d988016084d01d0001a4863847ea6c00e20800377108f1880240801459007dd0807e08015110041dc802a,
  0xb3400004808004a9009c9080680829083000920803a0800af1013794803c255dec00b60802185000fe8806a1374b4001e0800c5b1117c8804e084db19000054800608002c508004810077d1003601ade40018082973100039c80e408105a1001e3c804808005e7d16ed483260800a7503fcb0801008003f500c81080b008005c9116a70800a08aac4d0000b4804e0801979001ce081ce08072cb00362480181ea68c007408001b708001f3047f2d000c0813369003f74801e69fae8002a0342340036080785900429880fc0a9a60029201a01c000e0800e2f151f6080580c81900026133ff4000c080183514b144800a08010c90066a880905a76f80032b776fc0046081d4af000228802c08001f708002a500ead100a00a11f0003808028d9006e6080220800a570cfccc803608545e30001b0805c034ce800c408002cf7693508104476698025604a184000c08001d30800265038875000c0b148c003c7f7c4c0228,
  0x807d1d000c5880189f37780004080060d027f9080362816f4005c0a589c00060808f6500d34080040809463000198807e08026ef00a794803c0716c40084c936fc00240a9f93300000c80060400f8003603764401da086670d000048800c080102b0033f08042195834000e09c8305000010805408000f10181e880ac0e1c3000140916b8003c0800a930100908028080010101c7a08062080013900ff5cc02a01bb98000c02f6f00042083881300004c8070038f0400120808551002988812243ec2c001608018a70034f88014080040f815e70808201cdf4003c08002591a168480200800841069e448468080590300053c818409213c006608000955e5150800e084989b0001b4804208000f121f2f080760800c07006eac803802c8c40004080801d014a2480b6076e80003c080026500a9888028769d28000201eeb400482ba2c4004203476000d0,
  0x8002e300b1f8801cc7db5000a4082a7df000a58800c402d7000280801e25001e608090080040f01104080c0080018d00b04081620812143002a24801a0801327000c08812402f880006e0811ce300027484840800f17001e548036080023b07bc30800808033a105f96080302c1f4000cc08019cf0054b88010080021d080047f0107b900200800239080025902faf90028083cd2d000348800208012b3001dd480420a26b0007e080248500732480280802fe70046448042080913d0001e080320c3e24008a2318f8001608003b99d740c803608000a70153308038217be00072080fe9b0006dc80360809e95000710800c217618003410001cf038fd080200800581005510806a08030d1007b8480680869a610001b480e406259c0052080166f001c80810a0800223056be4807c081c04900042c80e00801f1b00255480280833d130000fc85067cfce8003a080004f02d0e4801a0800049080029507ad7100060801af300196c801054f11400626a06c0000c,
  0xbacb4800484af3f80022a5f9b4000808001cd024bec8016022ea80060087a9f30001688018080485b005058805a07ece400080800641002464802a482c0000280800c6d0f3c90800608003f529d5c480180801b470394bc809e084919900006880c008016f7001bb8822c0ed8a000200800239128de0801c0262c800440802f41001be08028044790005c08001c9063e488016019c2c0056138b8000ba08010730507a48150080c9df00850c84624ee908001e083345b0001dc80960432400010080016f011a608054a9a688000c75cc6000125aecdc0012027df8001e0807cf7000384806860cfa40004080757700af5c80ea080abf50001b0803c091cdf700001880e408007d353caf08044118a3800e2cbd00c003017c1e4003c26076c0026080003508002a5079b8100c60901f4004214b0100096846a1c004605a2e80038,
  0x8000530e211c80080910b550000448006080729b000368807e0817639000c1c801e0910d25000050805808198f5000e40802408020b90021a88044081b42500035080880e39a000a207290c01680803c350117248050080250704315c810c0800071322e6c81860800dff001ea884800805381010c9880d40c7960004e8b1f8c001e064f7800220a72cff00000c801404d62c001e043360002854c870001418e128001c08014a120db70804e080b053003da4802a08011d7001440800208018d101c604809608000c70fe6b08012080af5700047c802e1d27d000ec60c08800100819dd70007088026b23bdc00425495c8001208015290045ac801208165e5000280804608018b300b8748200080178d009bfc8010080a061001e8480d8080c0d30001d4803205ca400006080b4c007005097c01040581bc00280800c5b1133f4861492144c000619d8d80004080055d1346408014,
  0x80771b000960802c0800a7500744881e40801d63029580837e01bd2c00b42ef614000608000ef0380108018082becd000060803e080078d1306f48010210534009e080206504be7880180803761004d6880060809ea1003ff4805472ca0c0006890ba800520801091008e44800e020c0800ee1857b400de08009230bc0408026080cc590006bc808804d3340066082a5b3000078806808064c1000cb8802e080336b00387c80da332938002a02092c00a008060ad006b9480d23577800014080a6510086d8800c372d40006609173d300001c806412f4ec01b244e74804488a1ea8003656847c00a4088112100001c800c04b4f400c4080201100111c802c08001a3080029301e46d00304d1094006a0802dc5020478803c080109d0077a080b0080036d0058008010080112d13f1a080260412dc00160812f5b000258805405c04000360994a5500000c8036080061f01f0c88012,
  0x81150700018080320804ab10003a4804008001012f043c800e1562800034080006b08003a108fec90036084219d0000cc804a0813c8002810c1e8014008118a30009c880121037a400580836fc7000084805c083e3990002bc80523f6eb800480801dd70a13b880c61aeecc0012080018d50629880080803ea10088488018080077303a05880303d8e980096080bbf70001f48040169a34015e135bb0005808712000aa5dd4bc005a080abb900060880521dca3c011408014cb023d84802c080ab0b0005cc806c0fde2c02aa08000b306bef8822a08003770800737007c95004213613000102f0df0000cc694f80006080043f282d2c800ec81dd0001008cb2d300003080ae08239d700009c80800800d0300ba048030080017b1db814802a33f220005a2fee8c010c0809ded00123c81dc0810f4007608000c50800115084b11002608000bf074504805208000b3017100801a08cefed00005c8016,
  0x8010a300c114818008068990003b4802c080033d05e96c8010080386f001e6c801a3611d800180b00380018080094fd676d8802408005bf0fa40080180800685002c90801c0198480012029fac005660c4b800c60308fc01324bca48011808002f97338a881740800025615e4080080824acd0000b0808408027af04058880e4080016701cee0800c080161909ada880368386ac00060805fcf003e30800c0805d65003448808408008710105d0801c08088190014b8803e05babc009c0cee3c00ac0830fbf00009c82d20803413083138804c081f5cd0000f0801e080a141004a4c801408000fb3f6ca4805a0792e8004e06a1a4006a0806d25000cd8803045a9f800140801697002ba08034080448f004e18803c080166d094440800608008590115bc80020bc8700010080051524975080e00800c610012d080580a302000a812c03001fa0855bb500029c80b2080cedd002a18805606c27400a6,
  0x8007b504c554800c08334210000548012080038b011850803e03b59400060803be30128c8801e06388c00640800481036f84804a0a3f00b00001080ee0803299004e0c80f811cdd40082080132d000d80818caccbd804641d49a0001e52c74400160802b97005f2880ae035454004a045ff8005e180f6c00200cee5400ae330470004209062c00300801d630f3194800a0805c7d0212e8801e08009a904418480566ce09000160800a7b0048e4800c0801cb500ae84805c080655f00e8c4801e080026503ec188054080253d0182f0804208630c006a0810805001ab8801e08001c176fc8c801e0800e8f03be20800207bbbc002a0a1827b000008807e48045401188c706c01041c5f5c00485648a4008e42697801aa080002b0ab324832426b44c0198080010f080071300e6ad00063e829000380414e0001223d58c000608003290aead0802e,
  0x80046308006850041a10234080018d27a9c88348aa29080032080018505197480b8322a7c007a0801cc9000e6080ac0713e8008a035e44000cb4f5f4009206ef18001e08d64c00402da3bc006208051cb0002f8802ad973a40012080c1c30049c080fcabf1d80042047b0c001e0800d2d001ca8802a08000f1010fcc80300ccdac0016836aa8002c094a74f00001080040f2688002408051df000a8080683751f00036080c253001034800c0f1f0c004008116b30007d4803c0800025224664c04a080317f0004a080103a0080005c0800469004718807208002f90800443004bbd003c080143301a7a4806a05c7d800e008005cb005c18803c0802d0702732081c20902d8500003484ce0800061054d4080ae081f9d30002a48010081c41d00069c801a0a4e70000413dfe80036081503d0006fc80740222bc00588e2c6c0024080016110bb04803e081f1d7000140800a,
  0x8003df00d0c88060080010702f5f8803eae6124014a863ac800701c1fb8001202c6940060080172700c00c801a080163d03e7408018080037302e6908070b98e300008085a067000220801804e730004208e99400a20800859ae7ec880345c24400116336c4c008408028d903790c802a5616f80028081ba15001bd8801a08002691c357c808e08010511a332880a83b10780018080c95f0004c880b003441801062a93e4001a08046e500360882f8080461303e7488054025f20006c048cd80002080312d0042bc804808003fb3508fc801008001a302ad14803608017630088c880620802c35004e0482be08090fd001c188088080094d0029b880660802b3d001aac80060240c0000c01b198004a11576c00120c2f50014a88712c00120838305000488806c08000e3013d20802802649000020c180400407c8fcc000e0802501000c1080e8,
  0x80427d00e92480a01e1c8c001229d79800080800fd1006dd8803c2d0820002a09569c001c08c94c0012032bb0002a08009eb3500ac805a2a442800aa08035c303730c81ba0800ffb008be080200800397039220860008001b7026de080280800f07115cb080080801ca300a180800c5d2ca8008204d36400200800bf5001d2c8046432468000808116fb0040d880120a30cc00160505c800080802e930007e88028080022d32ee7880480741a8004408003353c4fc0806a080187f00183c805a0802e3300193880180876d39000048800e08003559c196c8024025874000c08180410000dc807c0801e0b000eac801a0800971be9a60803608068ff011eb4806408024c508b4f4801a3b8828024c08000bf1cfc60802a08933a700010483c405d95400321000035071da0801c08003057f58e8809c0801ecb0014108032080094d005f4480361a30e0007608a21fd00003c802a080052f002e20800c,
  0x92ce7c00a058e89400da1871a80040080042709d158804a08050290027dc80466c7608007a39277c00540789ac00cc0803edb002164801608004a91b8b68802a0801613004dc4827c09893403ea080001f0a09388066080009d026d9c802608059e90036b08054080018d047228805a0919fc0082047cd0000e08840610001648078b4778400a60353880018952458000608009850c521480aa080019123b77880a80805b87003aa88034081520b0003908044050368000a03c24c00264f8d7800305ebbc8000c6d4570000a081b1b700021c805016457c007c52e4d4004208000132bb420802c080a6250008388126080075700232484aa235af802620800c732396ac807408012b3004d8c802e08408830001208026089b03b00001c80120e0470000aa4289c000c15a0bc000272824000048f40480002093a940054,
  0x91ca4002a080024bb1e1d8800e0806ccb0014e4804803f49400520a7778001e080102b0053948032080b2630047d8801e019f04002e08001510348c0807e023274001201b960012008000a30547e0812604f6d4017a08001b774dd20822208025430271bc80205feeac00284fcf2c00440800cf7029804800404e15c0008021d04006605b5a000489cf0b000420800287041a8c807608001b108001f305a06100b0080033d0b0500801c08002c504681880200b448c1000008802408004fd1363c08048080030543f1b0802e080f79d001aac805a0558600122c88fc4007c0801345001704805008059b100032c80420819f970020c08072020ffc014806bcc4037e0324300320059c30000636563c000a080004f21903080b6080009506037c8030080521900080c80040800b6531cb84801208ad98001208003fb00efc480020202300016080011b075b048044,
  0x166d1c002a0800c73010d88802c081304b001ab08666080c031000b0c80960800d69001b8880100854bbf00013880f2080195b006ff4800a0800cf7238f20803c0897d800123da2740060c6459c00260800925001d18801e076a9c002e08001bb080035b01f9e100381fc630000a0941ac0012080004305d018801210000a3358a048086080214101a9a8801c01d250003229aadc00ca0800871064b48806801d2e800245dfbc0004c0804b1302bdb880660801247018e04802606a9f00090080026b09791080b208005cf4eef348012080bea90010688072080dac3000c84801e093be0500001882ae45ba14001c094cc7d00000c8018470514000202c78001c80801e1705cf3082bc0801de1008b3880486b1378001408004cd376c408010080044553772080060ab36c002c209d94001808006cd0052b4815608001191a2220801c09ef7bd00001880f808006a30ca5f880580847ef70001388036,
  0x80c1ff000e54801e0801d6300c8b0800a08015411cbbf4804a080c4cf0055e880460805db902c25c80320805efd0004b8800a080021d1960ec800606a368002c08107e70048a0800c2401a80012080038b0115cc8024b6680c0024db289c00ca27ffc0006c085ae8028208008591e61a480602fdda400987c432c004808ac0f9000034808a08015c1000f508012735bbc0006049f60005a7495840024081ed310000dc803c08116f300457480362e2040003c08009ad1eb918801808030b9006b98804808003a10ff75882ac37f3f001f2057dc4000a050568003c08476290002408014080061f0038c88012dae33c000408025ab002ebc8042d707a8001e15291c004e0226b0000604a6040026080035b007118803403cd5000fe2c152c006a08004a906b88080ce0800fef001b4480a80802b33001574800c08008290326a48082431c28004e,
  0x2fa450000209a692100001481bc367c1c00ee0810c19000978803c080006d09168080141d6108005208013ed00225c802407b69c001e08010b100d4d080ea3d2864000e03e140000c0800761004da8812c79c7f000e408055a9001e0880a0733668000c0800241013470801ea4d0e4007a0800e870521808160080353b000540803c080002f179bc880bc050990003a08359dd00012c80480e43b4016a03735803240800e21096890804c147c480006832f5c00449b82a40004082d5530001d480060446d0002008004d505c8f080300802ee701b3108016650874009e0801855000ef880ea28ab4c006c080554f01537481d402c56401b0080028332f5b48030065e9c00220a7010004e35fa0c000c08002a1005a0c804208000a30287b8800608001af00d80c8036036ae0005c03a868012a02778c04140800a8100234c8020,
  0x52fcc00120800119022da880180808fe1003e38802e0801b3b002e2c80480800af31101cc806e0801aad011150815c08000f108001f303d0b9023410000a70a21d0800a0451740012081410d002f88800808ea9790000288004080a43b0010208060080026985a8e0803c0b83f8006c0816fc900015080020800dab0011e480480800623cb60e480100800c31667f4480900794ac00848cf40c001e0265c800180800283007188800e0800f59003e3c80345f42dc001e08001df09e148803808059210099e88022080033b08006df006c6d0014bf602c006a08023090214f880f895a3b8009c080b9e70010d081c808016e5097ae0811261376400060951f0007a04c38402825e06b8014808000d3080028702d1f900020c8196d00000480e2080599f005be080e0081a551000b60807e2d5bcc000a081270d00159080301c80f0000e8dc77c00468b27f8003c08022a30071d08008080032b3e7b00802808000a3283e308030,
  0x2167b80004080007f0800371030211004e6d1b8c0024b4e1cc00140e5a5c000c2401e40040b5884c00263b120000e808008210be8f080600800d810e5bf0803202a1fc00a20809b9300383880460544ec025a0800b6f031c788006080051794267c803c1c6fc400761b724800541cec30003201ea24002a0800ce3005788800a0820c1b0011ac80ae08002e3054ca880ec080715f000950828e326f0c00180800e2f00d3ac806c08013af006284802201981800240800089023dc0800c08006550041e880208b61d80082082cef900023480081a6dac01c20e3db000a609cead900000c83087fcfe4000a0800fb501722080362bc7ac0014080890b000d54802208002bd053178802a0dafdc00180522e4006801f6640016080187d0342488014a96d60006414f778001a4d45cc00b82000003080010d86cad50006085839d000078803e,
  0x12ec8c003a081fb310008e8800c08324d70003f0806e08afc4f00003480840803a87000d7c801e08046d500115080547ff478007c08082d500dfb080026ae3dc0078083046d00055c818cc7de04002a2533d00024080e683000e488052bcf19c021608009ef10e0d8821607350c003c01c80c002c08127390013848006188450000c1506080022019a94007827a79403bc080102b011e0480b46050cc00f00800119adf7dc800a0801edd002fd0800e080266f01ef7c801c0800a31004f5c800601d8b0003228d26c0046671340010e084584700024c802a08003013309f080020635b4001c2635a400020800f4d010cf08034315ac8009c03db300012080007f055434803208027b3001a78804204ea4c020201b3600110081db090001408058161eb0000c0812961000348814408001915a801081581e7c40014208092c500099c8122,
  0x804db30112ec805008024d9002d8c800408008ef07af6480ae03dd58001e366eac0014085317100025c80420800e9507f090804c58b2b8000e080017f022324800412a2fc002008f263300001480280812ec5000d5c8054080f0a30002dc80620820029000db8835210092c006e080d6850001788028a80e2804f48015600118080023b023730806808004ff525d60801808019db00f710803408011c30c56e88012019bfc002008004075879748004080a2b3002ba48042181fc8003c64a460004406f4e8008408009f7028af0804e080215b0d5ddc80240859d55000044807e080425b057670806c0d78780010080635f00094880241eba90001e080f59900120c801208440bd000450819408008bd0019888370080040705de2880480816a0b001cf88032081a5e70010dc803a08007bb0029a080140822c5b000bc8801608001012a108c803608002cf004f2080fc0800e71002d7880d20801af311a86481bc0800b2d0016748008,
  0x37ee7000b40808dcb0066a880c002da3800084797f80084128c50004e01c444003608008cb0035d88006080017b011224800a080c6b9000348807a22988c000628b9e8003608003a121fd1c800637c13000040845f23000198801409f5e0000c08147dd0032f8802208001a310401c80c208000b507a8c080ca0806e4501650c825211473800740265a000402893200218081040b00161080720692740022688f6800080801051054cb8801224e314005e081f86100019880b60801b9d00d45480120801345004eb880125856ec001c080164f00318c801a0223b8003a08006851fe9548012080065500db608030080a72300504080680811a730004908064080038b01b048801426788000c402abb800c010eac802660804bdf002adc8184049704030e032c18004e04415c0012080f0010020f8802a6f9844001608e1880006,
  0x80002508000490fec0500e002050c04c81194c4001e081d0750019d0800ad6776c009008003d11b4d64805a08005a705c4a88026221f8c001e083cadf0000a080ee0b4624000c068d6c005012500c001608006f70ca0208006c6af2c004a34d480018c024e38004c0803a5b007410806e249a4c000408000a702205c800c418f5c001203f4b000600802273002370804402d1d800123ddf9c0004080051b503fc4809e080009503c200801c0b86c800023a463c0030081a5790005148070247fec001e194fb8002408041cb01f800801812e43000c6080291108f55c80320818341000320805e4ccd1c001e024168001e0834b9100023480a802465400c0351654064408017770014d4802209f1b000120800d3d05ebb4800c04aba400fc89dbc4001e2027a0003808089ef013c90802a061e1c0076,
  0x800e8751bcc8805885add800600800371015138800601f44c004a0807663000658800c080079d005f00804808085510068908184080b45b00985883660800053339c6c800856716c005406266c0132080008355ec80800a0803b030071dc82c6082d2e700056080880800745010410802408007eb008d188012080107906dc5c801e0803079000be8800e1791a400ac098655100000c803808086d1004b648030b179c400049dbbf4005c0969dc003c0800101016ab48064021d5c00120806d6100174080b6c91b7c004208001a501a090805415a9d800281d18b801b808001cd024128824c0808095000650801608856c001a15abd000180ce1400010100002f543c608048080044f02b71080440807c49009e988076069d14003e08018d100ad20803608418030000f4800a880020000e2745ec008808004cf003f6c80601d7fcc00200580c400a6213d080066,
  0x8000ef0216d8803c080002f080003b4d8141003e0ea79c000a080456100033080260685c4006c081391900011c814e080629b000b708006042f9c01940804ffd00349c8052083328003203f1b4003c0800dd3001294805e080014b3c19808038080137b00d7908012081480100316c801c08dd7fb00003c805008001194180fc80122d385000420805f7b00248c80460be0200126080060d002c9480603fdd64027e08139f10002c88208080007f0588d8807a08054d1006b2c805e6f6e28000e0ed0a4000aa84fc800023f2cfc009c19535c00161fde8000120812fb3000384812c08012230b56bc801e0802a130073c8818e670e8c0024100003daa999c80ba0800b6f43c790845401aef800240800b9b38b200801aa321cc00540800bdd0044a4805e029c28002a1d6424002656e56800700800883468048801e3c2f94002c8ecb4c00280270b4006e,
  0x80490d00f4ec80cca2783c00aa0801df5049d78808a0825079000574805a0800d2100383080a80802f11004ba081c004d5e0003e09191fb00001480be080416500bce8801e08004ff080069d005eed00140801b05001c3480160800fb500d758801a0cc49c0028082bbe500006c80180803ae500810c8014c9871c0006043e7000420800d0300f32c804e63179000420406e400d208202c30000b8802208187af00018c80c60800035093eb882e40e17d00282059924008e080d44b0054308008034a20001e5e0e7c03120802047001c008036048b74001c080030503aee48012080051100cd98801a537374008208000a308000a702160100186c8af0003608025e1000e34801e0f81a8000c0800e170047d08008080004f0e0f00801608000bf3ef334801408024f70014ec802e080195b015270800e0fb1c4009641e4a8002808028070226f880300800b2900a3c8829a080082301080c827208067bd01ebc080c4,
  0xa5738003208008330c101c80040802af100e6ac801e0620d000743454d80012080dc750001fc815a082edd10007b080ba03f06c0102052f68013e691a7c0036266a300008135e60002a16879c00c6080010f14714080a8080c20500127083b408016f7053ff880700225d80002080028d042a9c80340226440050080021d00a90c801e08000ef09a8a0809008058d50011c0800a07905c010476bbbc002208000e3311520800c0915feb000018801408487810002e080100c0300007a0800089022bf4800c03f56c01de08005d500439880800864bdf00002880160813a6b0003cc8026143d40011219575c010808000bf0361d4806808367550001c480a208011c3168e08803a0f91bc00129d7a60008a0255240186080050301fd408128080013306f670801c0803b89011fe881929c654c0038080fa7b00152c800c03d354004e080011901d8d08046,
  0x80413302d7ec800e453700018008002dd029800800a0801b2301922480a808002e708004fd0067d500625e7738001609621c004e0802ff9000930802c080051b4f0f28800c3b58a00012089cd990000d4802408003df003efc80060811e73000c6880b4080c917004dc0800a0800fa3029a0c818008040f9004d7c81824cb6f8008a021d3c0082083fa010001508030035f7001043c4588032ad12d9c013808003e501f334802e1b50e8003c080033d06acb080b0119050002408003ad004df880940801639002dc0800c2abfe8000e0bcd3ff00000480a847060c00160800d0f01c0b08012080004f08002930617350038081546f000374808e0814200030040800003c08021dd04bc18800c22fbf000cc08004ebcb31d8804208023a703bb1480780800bf502376c804e0801093478f9880480809bb100331880260803215001f4c82580fedd4000a08018d1000df880b6409dcc001c280fa40006,
  0x271c802100802011005688837e02cf04002601fb800022027ffc0008765c44000642dfa0000a709efc0050d9b80c00460801aab039a20800e08244390000ec802a9219d00024080684b00fe38802a021cec0102080a2f7002b708090081ae8d0000b0806042b1700118080010701be408018080051b116cd0800e02348c002e081157f0025688038080266f01335880820801ec500927c81a408036e90008ac825a08001d315ddc880d00a2cd8005c0802fed00c41080822f2b5400480645cc004e027c60002008020c5000ee080300802e0306118080247765b800c40e1d50004208021fb02a06c8012080120d0133c88020080166f029f68800a080bd950001a480c60285d802161076dc003ea9318000180822a1b00011080160f911400e08ee81400dcc3b9f4027ccbd054006e0800a9312ea0880544dcb70000a,
  0x8002f5004fe080240c7f38001e08005f32e94c4801e08000e352c920801e022ac4004e0369780020743858004609a4ac00cc08115b10002c480060803b9f01a568804ec28c2c002a080018d009d08804826cda80030080058f01e7f8803e02002c009402196c00f80f96bc029408001b701f214804cab9d44028e080025101747880d8416c5800084ab8f8000c080033d00bed0801e08003d10ab86c8024080064702a01c805e67d01000320801369004874807608004e1007aa0809c2c8e78007408000ad04dd808072080254b03058c80105649e400360804531013f5080149f1228009c0800c73027e9080a63f74c402c008035b70359d480542c08f4004208007091b3868800408003d157cf30802a080356f002f94807a0a45e75000008801e0bef15500000480460818cc5000420800802f170003608056b100c96480dc0624b40038080365902cac4800a,
  0xc76764005ab48d48021208002837275ec804c08009f70352ec831e0846bbf0000c0804223649c00360802e8506159081100de8300006080097761d4c4809a080071317b5f0807e080065351fb9480b643b6f800fa8f390400aa0801529186bc0806a080615b001c14802caf1114000c10f67c007604fc5000f2033fec002e080004305d5708032080018d01b10c8078b03f24004877819c0070dac6ac005403ab6c005a1cbb100042080008b8ec014807e080008360d830817a08019b109ed3c807402f82403fc02680c009a08152ff0013c880680201b8003008016090015b88036080023b0263bc809c0c1bec00a29c40900016080004907464c80080800151044f54805a0803f4101b5e0800a346a04002635d2c0000a0805b19018dbc805a0805449001338801208011c500375c800e1e9338008226e35c0024080010f0fdf2c8006,
  0x80005308000970dd22100320824c7900116c804e08031ff053120804c0808bfd00019882520b7fe400a2080247f007da0805c0800fa70016188042157f4c0066080402b021278817e33f54c00ec0899e77000034800a0802add056f7080f00800071080008b228f91001a107cec00060800a490ab3108022215f7c000e0812efb001690802a08000fb00f064802a02d27800a008998b90000d8815c0835d8900069081520803e2900137c807c2f313c01b020172c001a08001b1080085900afa10004528be80038080263f03d978801e0800dff005b0480de08030790008508034080374500edd8801ec1365c017006bf0c00340991a40152080026b039ce0800c0806bbf0003c8803c080229f003310801c08007eb002838801a080f0d900349c800602a33800060800b9300959c802a0801a4d0030088028080337301453880260f8494014a08005d1202678802824d6c80014313210001e06d6dc000c4a015c0088,
  0x1dad40006115c28001c898da000a20e97fc002408000ef07abd4804a08111e900074080d0168ba0001a023ad4014e083790001a080b4e50013b4818c080035500b8f482bc081c93d0006e483d82871e40002042ba800220808939000abc80120800259aed770804e0d8c840020482aa40012083d693000410806408a6aa1000078800c171990008a08d757f00003c801e080d9a90003c0803e0404a4004c0800119080015d011f4d000e145b70003c12cc68001c0800a9f6dc860800c09181a1000018806e08021d70336a48028128c4c006c025ddc0014892394005e0d1760001a0d2cbc00d60800065080024127750101e80801ee3025750806a6d5a2c000e08030a3085640800608053ff01481c8048080170f030a34802801e6cc00aa02bc00005a213acc001c04be7c0050396704028c080035f0183e480120819517000f18800c,
  0x8005c900c074801608010c900169880720c5c1c00f21ad8300052080093500659480b6080085106328080f0086f32f0000208186872f54000a080074b002b80805a08002f5178d64800e9061f0000c05f708000402cc1000e48b6e7800ba01b9fc000c08f5e0f00003c8002080064d034598802808033a3000ee88030080020b0800233019579002c08016ed04d110804c025968007808482050001688036080060d050d5480063f2730001208001fd050004802a08000b3052a5880720801ac91195d4800e0822081000f5880be3bd444011c080017f4cceac813e1597a80366080007108000b34abdfd01802f0f740088080429d008ebc806e080100f02bb10803a0800bf50019ec809c051bf4001202be00002034d440001808017e9001b1080400529b000300836cd90000f0805c9726e800063b7e9c002e47aff00024080063d0061f8805a080033d01368c80f003c1a40008,
  0x154d2800ce08bc66b00008c8070080050311a69c802a080043f01fde8804a080a0e500bf5c80340810c9f000ec480140800443addacc801608001eb370ba8805a081ebc90008f48024080019101317c80420808f1500a098804e0800b7b0040bc8038b8da5c00420800595005f98800404e0000018080035528e09080ce080108500d8348072030410010e08106eb00073c801608008f900316881a40843c0900024084221564240064081672300183c806c2feeb4006c0803bd7007a4c80860800eef0039c88030030b38000c0800ce503578080642f16780080080189b000c08807c080152500a740800e08015051862a4803c08551890002ec801010ee94001a081c5130011088012081de850011fc80840a1c0c008a037948002a08000df41dd5480040801237021b1c800e087d84f0000e0806602928400340800185080023302ae1d00d20c8da8036e08015f7032e2480d226b088006c4151f000040806db70073388032,
  0x80035b0524e480a60803605002070800c5a151800e00804b4900207880420803995074e6480302abdac0060080020908c32480b2da2fb0001a15cf1c005a080062f2ac968801809dccf500000880520e54f40030c3b6040024b6ca8403020802239006ae883ba08002cf005fe4804c1d213400f60800955116910801e0803215063474803c080de7d0011c48026075c5000121684c4000c0c853400640800e3500fd8c80260800233007a808022080368b01ac7c80242c784c0002113ab0004808000610800679054fe1006011aee000ac080010712df08803e08006850036d4800408004fd0120cc803c4c443c00320800115020d38805e2f7c9c009e08026dd00ee70800a080051700380481200a37b0300000c805008088eb0001dc85e617e3b000200e78b0003612169c00423f4300006c08006550035388024080480b002920802e045c5400e632c1e80040,
  0x800d0f0043bc8002630428003a080139303b5ec801416d03c008a08016a9058a7880b80802b4f0481f881160819df30006a480ee080007f075f0081643f46280010080014b08001cd0415c900a80806a3d006828802008d397b000028806c085b55f000110806408019cf099af8811c318d90003017d5900018080044904492080240384280064080006d023cd0814c08253b500027880d0021408006c080010f6222008032080a7e30022e4814e165f00008a08001bb0a20e48072365d780032838a3c007e09260e50000288034080048b0816c080aa080fd6d000434808a08000f108001150c7b29005212548400ba053940002c0800a6f3b2078805a0800f5301415c802a07766000640822ce70000a8803c0566a00194420208031c080004903d5c080d8117c90005032e3300078080026b02968080220d218c0032080a9bb004c8880880800b93001ab8805408011a10a57e0801408b6a8004e,
  0x617594001c08a4be500003c801e080a69100b4f0805a4e3fcc000201c26800761cf6740008035bcc003c0412b4002a08005db0a3bb080400804ab1002550800e0d4a04004c0803e3300501c80562972f0009aaf3b840330080076d00b43c802008a0acb00001c800c3377d4003a5a747000300804223000c3080fc080079f06bda880f20800eb9005174824002d35c00ee503b08005608001254668048012044b580070894bb80030080160900b4d8802a1cacf4003c04f62c0056052c100028056f40006e06d4fc009a0800d2b03537080080810747000b2080241413f80234080044f8fec9082560810a030025bc8002080296504fe40807055f4a0003208032e90360f4800417f25c00020803e0f00faf0800a08280c003608017b90027908090081392700015080960801a6b12ca7480660803b2d002aa880143390500082,
  0x965244013a023350020808001fd04b1808050080025703a0a08130a58b80001a0b8b74001208011a1002e288006080d5ef0069d48016080811d002df0802602418400ca08450250000f0801e080003b080005307649500020807591000250803008000970214d0803a04b09c00c0081a5a5001fa4800e082596100016080c40e896800323a1e34015c0831903000814823e0800043588fc080c804f2d00132c05df4005e08b89000140800a93009cc880428fc90c000c0405c4002a0804e8b0008188046080009508000c7076795008a0800bcb0084a88102080019901500c80a21000029080070804e080062f1116fc8018092782300000c800c08001df0fda9480540801241006e94800e08001bb0102c880120a738c001c765aa4005487a2cc00b6ba5b2800f6b021ec017e020b5002d23c956c0226081bad30002a0801228442400080828b97000064804808015cd01a9cc803c,
  0x1ba3800d2050cf4008408049df0016bc8036080044f0068d080c608071db00321c809c08003cb6416f48050109d54000655dc6000040cfac8002a0808f9f01046480200b5eac003a12def000bc31adc800600800095308f08802416e6d0003a0806faf00159c805a01c068005a08006a1013be480fc224c6400c0022854004460096400d007c65c01c803d6d402c4b9363402240202c40012b32b50000602b9cc001008033c10573b4805c080006708008a50291c5003a08000f108006fb0179590026041a04001858fbf4008a918778001c0808cab00063080020380a400be081a35d00069080a4a4a6980072b0d4cc0082080038f132300804208034c9007b9c801402a14c001c74efbc00500800cbb0117ac803a0800097031e48809e080431f0132ac829e082569f00033082128cd92c000a08017cb009c78802a,
  0x804f63001af480320800a210052d0804608001dfca2114800203a8a0002a0fef6c0024080c7750002bc802a08a2dd300007080660800c91002e3480d2080bc450004008334723a3800b0080094d0583b880a8547558040808011ab15e0c880160803d1b00c4d4802a0802eb7025e48803c080146b0e1ea080180812e0b000450804a080f02b00418480840812cf7000e0c800a08000130c0000801e906954003808daac1000064803409c54c008008005bf0150f480123916b800160801835006dec801e08000251bcba0804408009e300cb38800425d4900038080098f00f560805e082399f000c24800608f9e8002a08012311c43dc81020801565005ac080e00f908000ac840b5803380809acf000508820a01fe640046090c18008a04017c000c985a94003e28c4f0001610f61400540cf30c001408009770a44ec8004019b9c00320a6678000c6322900004,
  0x800af383eb90801808005a72fb50080240ecdd80096082164900012c803e2f849000c009c282d000010847a080510d000b5480c008006a32bf86480a80d9c4c014a08021e910bc3880ac2a76e0003208009ad33f404801c081280b0003fc8044080702701bb54801008000df801b4c80360d23300006080e71700032480782d3e04003245d790003a080e1ad00033c8012194088002c08002e32a90a080b808001a53f5010802a080004f05abf4814412945c03600805c0f001b24805a5a9ea000142a5b18009ad783bc03b41d7e64000ea2ff4000180c60b00010081a94d001530800808001df021fe080761eff3c002c0428a40006194ab000460499bc00020800b9906eb0080300800eb9005aa080363d97ec00180800b5d001c54804c08064c900068480380802abb00cc748022041928005a029ebc001e4d30e800180800b9b06f7c880a2,
  0x8003cb0197b48324080492b02ef64800a0801d890008888062b0539c0102080121d1d3ea08180080009708001a30189a100780800529247690803408b5d6b00001880240800551003c008012080115f00efdc803c0f8de4000652b43800320289ac00d8095bef300001480900801bef001f9c8046080bb69000738800608010fd016cec803c47bbfc002a0800821005f408014211ec8001c097fe0002614e03c00040800c73001f74803c0800e09019be4803c0386c4006606e7f000c20801387016d84801eacc6d0007c0b6ec80632081bfd1000344800a0847bc3000120801a0807d590004cc800409edfc001e08002830685f8807a08005cb19371480a004428c005a2d0b4000a2036384005008106d9001b0480a8080002916b6ec80340a2e98300000c802626a68800281cf728000e080d5770012148040080725500186c80380801ae300194c802e08002cf88e960802c2c4358004c,
  0x84ed55000054801a08026d5005b90804e0489c4000a0800493003ae080240807163002b38800e0802ce103d244804008001991062b48014ae872c001c25fddc004e0801c2b042840810804f890009616aff40098082088500135480224e393000c224046c000c080266500f8e48010081279f0001a480500801e71001aa4802a08051d30075a08030080083f04ee808052083cfb3000054810e08001b100cfc0865a0801ea10e064c801a557278000a56466c001a0da3900036080e0d50042bc800a0a4c70001a18b6a4001c0800fe91601048024080026b00a9bc809c0800257241cec80140405ec0022083a6c10003d8806e08009071bb6a4800a152a1800d2d8a974000e12020800247d95400036083b4c0010080079f0037748018080cef5001224802052b32c00180801871001e34801208004074f0750805808000a708001d3030841008002b3c0002408a304f00003881da,
  0x800a61003c08817e03e6ac00a807ebac004a24744800160721a400a40800d030185b48054080af09000efc803008004192ae194804e08000433172a0801086160000320800de500128c807e01ca2000345eff98003008028c1001c9880d20800dbd59f13c8032080127d1255708022c2ee2400368294a0001e0804e1d005b1481dc0805ca700847c836a08005db0439c8820008593a70000c88064080009d2f8d70805009b23000460803b21004524801e0800151080035f00bec9004804c938001e03da340044080d4a50002bc800a08002511aa540802a3afd340002056be8000408003c7038e20802c16fb880028080352d0044b8803236ccec0034637dac00da08004275625b880e202c91c0020081b91f00107c814a25daa00072215adc005e10830000020816e8300060484cc091170100002481820800c61016ba08076080086900bd6c8074080f1e700013480c4,
  0x68a840092082b40f000220828607e744021208198cb0013d0802408002ef1222a8800aca35b400864c86980108080e35700707881120800cc701628480121a1d5000e60813faf0006a48064080102b07310480480800f3101104c803e0816069000130804608001bb00a32c808a136950002015ca90005a08018c100451c802e0800a75022560800e0821d8d0014cc802e0801a7b007ff8801425c2400016080007f08000bf0ac1f50062080067f4d3870807c080371b0006a880b4849570044a080314502825480800803d0d010b44803620ddd000600800b030e1b9080ae0873a4018c0800d2d01cf8480728d9568001e09eedc0058156e6400b408008bd03e39480a849238400262738f800360ca1a40010080004f08000611152e5003201e4780034081a07d0004b0800c8f317800840801d9f124fb0800608000f188d22c8014c4250c005e551100009c080040f96796882d8,
  0x3b423400800802a4f00bb1c804e2f00180090080102b001bc885ee08001d3027704806c08420f7000254800a0881a630000c0800e03a27c001c0802afb00477c802a6985c8008008109f700011881680800f7f4ae868803c08007c90108b08004d273080018080004708000970f4bd9001a08017b90132ec80b485bba4000a0232c800240800a616820e080b40800335242c28801e080042702af6c801208038c500f5e8800c08001fd0666c0801208013bb359964807e021ba0000e08014e701b554800a0803aa9006f308036080344500270c80ba0800557003690804808080d700ca8081e0080015b00b040804e0802135018f3c83560801127002408804857d108001886a008000a55bef400060812ae700013880860243d4009a0aa68801c20800eb7018a148002080101f0fb7108012080191b01d4a4800c0800aed00151480240404d4009408044db002334802a0801475001ef08014225308000461cda0004e,
  0x3fd6cc006a080005323bf50816e0812eb30018fc835001a87c033c08008a5003304804808005db1aee5c8132080268301463880ea02f71400060531e800180800da302fac8802808003fd0b8278800609aa3f700000c803e080af57000500801c8e5d08000208009e32652dc80220800065717480801808031a908dff0800603dc14000608281d5000e88802c08e060001008018c101e3c0800c0895a670000a8803c0695d00078416c4000480802ff5005d30806c5ff6280170080015b0d7668827aa77864034eab14b8011020e28800120800e9b00eeac8052080050b08006d900318100020496fc007c080005921036c8032080819b001a20803608005ad00467c8010aba29c0020080ace70008d4808a0476c000060803109000614801c3f8a3c0012080043f363eb880026fc8b400062246f80034080004308008bf03f2a100980d32500082233904007808000e30104ac803c,
  0x8002d701bbf4800e080ff2b004ef88028080244d0d0d88803e080770500c2ec800a0802635005898801408002ab06a7c08066341c0c000a080062f9b2920803c0801b830017288006080cb5900126c804808029bf0cf60c80301123d400240800c0707fcbc800e08000df09f1a8800c0cb750000a08005110094d4803c08002870320dc80a4805b7c00461d3e50008c0800a9301fa488004080164f0027f0806e0811ca5002cbc825007edec0176080c437002b8882b81028680162080b11100086c801208f5bb1000010804808023ad001be0804006e16000f008079910006c08072080010d02af24802a0800e7101c4b880080800eb901e128801c370140004407d218001008018eb022cf8806239fb6c00ac0d14cc0018036234001e081ae9d000150800c88b8280032080da8d0075bc801808006b901d93c803a08000ef0800397022951004e04a13c004e65b428001a059cb4001c08006f700849c8014,
  0x14d61400460800cb50043b0817c028568002e08011150065c480180820e2b00015c8038075284004e08001758810e081d408027ef00c87880300800fbb0204c880400819c81000a088024080010705cf1080182843a00012080008308000c10b250d004408000970ad95481ba080004308000891db501003c080050b30bcb880122e9af40092080026500fbc0834e08009490091b4801c08004552fdfe48002081212b0012988052751e540066080c9b50004f880120804e17011cdc8050680d8c001e0807703007d188118080240511137880300800751014e38802627a954016c0810b9500504c80b408007ed005cf4803014e0ec002006374c0030080020b009934800a0800a81008778804e04b2340056133d8000be0815bbd00228c803208002f500976080100800097080011902e6810012080b26d00060c805c08dbe400360804e950357b8803c082484b0007c082d60815a1f0003d4836608004931d60c882a001bc98002e0474540024,
  0x4783b001144f9bd8015201d8c401ae08046df010938800c0469b0001408000a3015bf88058090a6a70000188036062094001a6686080042080619d0006c480303341740030080007f08002410ea40d005404f6ac007803d754003a09aec4f00001880141b4d20002e08004b1043fd4800c0800175080018d00d3a500d209ad58002a271e0c00120801b9d178b3083ce08062e90003bc80c402be6c00aa15c4a801b62a340400480803299002864803408018e500108c8060080031d0c6e7c801401fb14007c434a6c0056204098005e080fd9f000f0c800c080062f0e907c8018080611300072c800e0803541000f5880348d61e000242b5c7800e61dc57c00fc08097d3004094800a04314000560e878c002802b134009807f63402d47c13dc0012609828002009f59d1000008800aaf81d4006808027d1027b2c80b4,
  0x80c325000130800a2436e4003e3c73a0004808034d3001730805a95629c000a026148008008012711385f88028080320906637881044596b00004311148002c10d450000c03fea8005408036e3004e50800a06faec002426bc2c00721767f000a80806db100174084800802ba3078540816808002091316d0803208004b10e174c80a60805b790003c08020471700007e0813c010003bc805e08008bf0019f88044063740005408018d90028488042096adc00180800107080039702b295003a0804b130010b0801e0dcc5c000608006cd0382388002080094f0b72b4801208fc8000b4080793f00308880c0080d6c300048880280800a97007b48801e08001c900b1e4808a08007ed0bc898802c083e37100026080fc0b0ef1d000008837008000d308001d3098089004a04b1b4000608016190158788006344a2c00300da2ac000c080a86d0022c4803608001b703fce8809a080051502933480ba,
  0x8010a305316080a4088fa800a6a8a4940158130e8c00d802c45c002a0804f190004b880300804429018088800a080da090001a4800c0800ed5074a6c807e08007cd0044d08006080032906d6bc80061054c800185bbbb800cc0800059080009d1f869101b075e31003e0080748d000590812008002b300541080189839e0004678dddc0038080222b0010f4803a085503d000030807209fae8b00000c8024bc13b400060224b8001e080804100d71c808608a9bd9000070802a10000432662cc8046cfc510001808005b322eae080242405b80008080b495000aa880664e454400120800427102298806008010b1012448800a08001f32b82dc804408378ef0002cc805808004fd38f7fc80020800e875d0f88802a2c41f4004c088220b0000b4805401e18c004a115520007c08008dd0134b8827e024cd403c4abb70c002402270400b608000c7013030802408a97ad000058803c,
  0x806e890004b8829e0836f370000fc80c2080521300c86880060803745001d3c807c08030590510fc800216f99000523c98f4000c08000b315882c805014080400dc01bad400680d8d3c036c12e0b4012a37a3a0007e080008b01bc8480487fb534001e1371a80014019c30003c9e51d80084080151f0d5f10807808000df02b580800a0800101080014b19239d0006744ae0001a080013da4084c800a08e1805000048803008001ebce57b8806222937c0078080314500148c8028af8534006241edf000100801ddb16c7108038080cf3b007b2080a8093f22f0000108028080ba6100024080a20cb9940194080166d08c87c84d81b2d54002474610c0020033f64001e3ff620006ca180d8000c0834255000110801c08007c900b2988002080023b1f9bac8028080037707ded4807e11e218001408518570000408022080048b00552c802a083d8410001388024,
  0x66e54000c0b4304007608000170800071598cb10050112b5001f208001b70de9d481720ad38802a201e6ac004801bd540040084c097000054800c08016b5002a6c80a23a066800782000003adbc088026244ab40012081a73b002098801808000b5060c38808408000530359c0800a75879c000608000ef80b920800811009000160815dff001c5c8050080826f00058c80520802135049aa080605a08a0010ecafb24023c0800449013ed48034081e7ed0010d4803208004c70213808118080063d03acb0859c0a6da3d000008800642dc4c000a0800161011ec8802606670c000603e720000a27d77c0002080043f5a9268802206deb4003008000a7080010702229d006289ed60001e0cddd400040482dc0044a143740024236e0c001007c05c001a6746980078021ef8004603d20c0008147f6400280c8a240092,
  0xbe4ec008a01c150008e01dfc400de031968005008040610047c8806a0aa7840014079db40084,
]

theorem S0 : RSFrame.seg 52065443000000 52065443997254 0x410400000110500114000114100000414410414410104514004500114504010014514441554404115154511404411514410155545115541110410514504411051501504455514550410454514455555544555455515555554510451555555514555515514551541515555555515554555555554515155555555555555514555555554554555555455455555555555555455454555555515554555555555555515550555554555555555555550514455155555555555555555545555555555555555555555555555555515555554555551555515554551555555555554515554555515555555555554515555555555555555555554555555555555555555555555454555554555555555554555555554555515555555555555555555515515555455555555555515555555555555554555555515554155555555555455555551551555455555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065442991808 0x0 D0 8044 = true := by decide +kernel

theorem F : RSFrame.finOK 52065443000000 52065444000000 52065443997254 0x410400000110500114000114100000414410414410104514004500114504010014514441554404115154511404411514410155545115541110410514504411051501504455514550410454514455555544555455515555554510451555555514555515514551541515555555515554555555554515155555555555555514555555554554555555455455555555555555455454555555515554555555555555515550555554555555555555550514455155555555555555555545555555555555555555555555555555515555554555551555515554551555555555554515554555515555555555554515555555555555555555554555555555555555555555555454555554555555555554555555554555515555555555555555555515515555455555555555515555555555555554555555515554155555555555455555551551555455555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065443 * 1000000 ≤ n → n < 52065444 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065443000000 52065442991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065443 <= b) (hhi : b < 52065444) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065443 52065444 RSData.cov b hb hlo hhi
