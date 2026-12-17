-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065279
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:48:54.241763+00:00
-- url     : https://prove2.me/submissions/5787df27-44d5-4f20-bc30-4087201ce985

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065279. Every even n in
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
  0x6219480014080015d028910807808875cf0000a08004084c78001e07767c001a080067f007aa8804e0807207007474803407eb1c000c080dd870001bc8038401c5c00180800da3008b3c8064080add5001c1480321378400118aa6670006c080010f563178829c0800a131f4680803c2aea3800402d7158000c080018d0830d0801209c51c006208002c50345f8807009a1683000018809e0799b400d20800c610020a880845ec1c000f603133c002e0800cf1101568803c080033b00e70080302134200044940ef800160835b73000204802a6f985800301395a800387752c8002811a8b8002030d978003c080103d051f4080704f3aa000f021ab00007e080194900bfc4803c047b2c00382a34ac001e08021af0070a0802808134050002708018115ce000065363f40026882fb800ac08000df021a50959c,
  0x1e2d4001e08002c508005ab010f010030080044310ca20800c080588d000598802408033470004c08022080c115000b348008048814003a402858003e080959f00d124817208003772fd61881940817f090002f0838e05877c00180800e2f001e24802c04eddc001208001854175088034080017f0b8140803c215238005a080ec1b0033248050085e541000034807e0801f7b00195881da73c03c00769b854800140801c99007f30801c0903da7000018801a20dbb40012024460005a08000df018a0480580594fc0012030948000c08000a308000d314cd01000208074e700a414805a2bb208002e08006fb00771c802c0ea5cc002a0801fd3006dc0806a08083530006cc8176063980002e11513402bea67ce801ec234750005608a16f50000dc82da033bd0003208006850c02248036080387101d1e08012080f77300293c802a08004492eefb88090080085160692880cc0800061050cb0801c,
  0x80ddf500177482220802f4d0112288018080031300ab9880160800f1700f38480141cc0dc00a21e16100010080bd5f000ed080200293b0009a080094d02f94c802c0800e9b00227c80160800f95000e88801208cc9af000084809c080015b0a77e4800e2376e0007ca3b348004208008590226a480020800035080004f154fa1006608058730003bc809408002cf75d1048066085d52100012080f89616d000a00813685000a508200879e5000d808001990c9f808010c32160004e09021d500005480660e395800cc080bf6b0004e0800cac780802600800c95390c58800c08016091a99b080181669400010065220000208c719f00001c80280800511006b0480140836f89000184801c080265300d32c80860800e750027e08094095f1730000188204147b1000360800281034eb4801a0801c330014908004390978004805cda8015e080615700029c80b20c5598020a0933e4001a080ac0900a730802a,
  0xc3bc2f00000482aa0aae38009e498514001608000891295d08020116ab000a60802f8300a29c806e0802159020408807e023ad4005820706c00a2019bd800120a30ec700000c809c0a5624023002b3b401c627e5b0006c159e8800141c2af000041b6eb8001a0800cb94c42e4807c0800db70c92c4804aaa9b480042080062f00c26c805809cc2fb00000c801201c6b000680800a9903940080900802da900502083b208004c70a2ad480325e1588005a08a074002e05ad98009029b308004e0a6c740062081dd050000c884540800cf7091da08018080adf9002910805c054bf800060800509024464803c06f1e4002a0800be900c160800c0800c07001be8804c08024a100a050800803e720000608005110a126c800a43a7c0006208effb700001c80420802ff900a0b8800a08027e3007a7c803c45303c0078c959f40320,
  0x800269080027701f1c1001208169fd00298c80120800a9f197878801208001b105000c8040556b9c001e08007e1004d88808a062c64018008000e3080011b083de50176a050e8000a0cf0240264389ab4023008a6fe700006480d2092f6801ba080020b0f82bc80140816f5100013c802e0800f6b593340806e0836de70004b4802a08008830059b0801c0800ab53664f88050151ef80016080003db0f52c80187b7b3c001e082ff4d000060806e09b96a100001c801e08004bd01aed8800408000971ec000801ad33cfc00d20800a21001648821c09ce300076080191b016524800c0311ac000e080548f01e670800408506290000d88060205c08014a08000c53ce2d481620297900174080008b08000e50d10590146be48e40072089bf89000058815a08001a5032fdc80300820b6f000684801e06a6680068080276d007748802808012b90d9518803e080d0150003c4802808077f900024c801a0805d95005c08800c081cf910001d08042,
  0x800581006478804e090adcd00004482be0803263001360816cafd89800a8080156b1373e880141213f0000a08004a905e8fc80ec8b5b8400400802cad0008c480a808009ef01a0f4800c08006b9055ecc807ead3880002c08aefcb0000b8804e02130400340835aa10002c482880800481006dec803c07b96c000201d4080060080089b0800923001ef90190080040f04c9088006081610500090c80da0bef880028591648003c08039910074d080500807d7700079080482b3d000058039630001e0813c25001ca480443e56fc000c04c024001008859c001e251e680002080139d002a448184080011b021834805c081fb91000794803c0803833036844870608000431d13f080ce0803b9f001d448024080636d003a0c80220846d8000e08001cd020c44808208000c10e3388802a2f538c003cc2b17c00260804031002ef0802841b9e000360803ab70012e48056080135d0bd6888024,
  0x8f7e0d00003c805c1000013473df4c042080326b0519e08004083cebd0000a8802013925800dc08064c901b660801a08040eb003f348012080cd810045f8800a08079c900216c802a068a60002a080152b0035dc805628f36002a408ce6800504633d8048608049e5000ae4802e10fc500020043d50004808001192b5640800a82b62400380899ccb00005c803630ee100048090a7c7000040802e052e54000e08002d7036fc8806a0809d9f003cb4815c0af68c00f0080599901e35480060324300012029fdc002a080280700235880560802a5f0087dc804808008c301ef948066067a50000a080230900525c802c06fbfc001014220c003208019970011608010080002b08001611d6dc1000c0801c27001698805c0839a6f0004308030230e900048080c365000380800607bf5c00820801949006bd081f83859800024081180d002d7880a4080049d011b10805a083ec630001ac8042,
  0x80067906c9c0802a212d8400aa0b8538000a0eda44001e2a0dc800660dbc9c006208128e30005c880b2080f035002afc81f808000d3024474846a08017d512823080ac0800a31047148801a8fd644001ca14da400380e5a14000620fb70000c0842ded000088808e088e0c0032383c3800220803eff0006b4801a18aac000540802a2f013be8802e89f58c003810f16c0052080b71d000648801e050e440032080049318428880c00801537004f48801e5e12fc003c080346d000b3c802401ef64017292a01801a608780770000a4800608382eb000610803408003cb0463988008123b780046080005905a36c84be0800abd7973f08024bfd9c8009608001910b027c8022a60fc8015e080149f00fea4800608002a10129b0802a080051500634c80e86a5f9c00080306ec0022519228003c0800a1316e2a080300800065080013d0f5e810012,
  0x80008b08002690bedfd003a08001bb080026b0342c10050408c20001806a0d00006356abc008e30df6802d806981801f00586f800440811ccf0017b0830024fef0001e0800a930016e4800a080030117f16080481ce4b000e40804c93000ac8803e6c4acc00a066207c00320801a9302c9388048042f38009c082c5870006e0800a08108eb0013748084086d76f0000248038c39044001608000e301597880360a4cc4001e08004cf07374080780800dfd0029d080d2080177b0525fc821808006410057bc821608155110000d080f6a9649c01f20800167080038b014901002801cfb000680800f47001a60800c080817f009a7880102a38e8002c0804ffd001430801c080016f04e3a8801208008512ebabc801402146c003a40f69800600801cb700e29880447659500052044814014608000c7080021d10d421000c08e3fb1000038805a2a64dc000a080060768a900801e09318c0042,
  0x6be920001417fd08004c1217a0000e0800ce500863c801807445c002808005650cdcd4801a0804fa90045d0804802a58000401a610000140815d57000328801c6854a0012e0803dab00781c80540806b930020d4809a0800eb7039d0881ca02d17c0208058aac0078773cc40012033150015e01b854003408000890891fc805c08000b5bd085c8006153ff801c8080017b080020900969900f408000f1cb6af08194032e28000a4aa084003e8d01180022081b0dd000144800e080cee30015288034ce8f5000140800e6b1de14880549ac30000040964c8001208010f300b2d480840800ed10fe7848050647bdc022c08058d3000f2483060942faf00001880080816ba10002a880040d7d3000b4080005303dae880060800049080004f0fc51d000202bf18000620ed5c0022080737f004db8804408010bb0cd0a08034c054d8003808067270246c8802a,
  0x8000670a85708014083624d000488808a0801afb01869480fa0800935278b808036ab66e4005a4fc02000482568f0000803f74000460801147002c7c80300802351006d74806c08001af0bb6bc807201ad48001a2c62dc002a0800043061c10800a080085f036e34800e660d6001c617a654025435935c00221fc7b8007e09b544009c0807dbd00074480d401d2c400280839d430000e4800c051abc000e0800f2900bc78806008012b3042368800a08003b300624c8038081739b0001cc800a0810f030000f080080802d4d0069e08088079cb0003c01d298003808032ad000578810e08006497b8c0c80e808040db000f0c81280800655109484806608003cb0073a08040033960003c08001e70211088044089ae730000e0808443e9080058080391d004848812c080268106beb081a60803a1f00467c83e808014d50013a4800608002690090d8800e0818fb900027480460d92c00090,
  0xb163c0000e050b3c001687619800080844dc500008880301279d8003608f0ce300004480600800b8901309c8066083e6ff000610800cba6f980010080043f02bf988096118dac002c080093519ae0c801cb66ae40012080003d332b38804a0804fff000d9c806c7992dc001c1d5ac4003208013c30145f0801e0af03c0064344ff4002c085eac000608123d300110880129d246c003c04d5dc0024183cbc004208009550713e08130092c40000601c3a4000208360610005b08012a5a9c40094080005908000b344ed35001a08046b1000bf081800b19b000b80807d4d0018c0807808003e59270308030081bc710000f0804e07e714000c0801d71004e8480200804e6702d34c8228080cce50026e480d0080351d0801fc83b6083141d0008608186082162f00040c800cd5391c00100802975057e04801e08003378f05208054033378001a080c5a1001324800a,
  0x3da1c010208009a92b495880320c037c00060632f8000c4800002af0af0c046081a6390001a4803c5c5b84000207470800300f89a800b4149bf0008416cb88001c0cc8d000da0a10bc062e0800773009420800e080066500235c8018080038b012274803c027bec0084080022301bcec802a31ce40008208510a100008480240971f4000608000b51bd06880ba0800139014ba48020080fc6100047c80ba080010d08003c70290c10088081fddb000bd080e623c67400280801237038664801a1ef820003408008e1003df8803c0800c4102f7008080077600001604398c00020802a6d0005b080100800b930a34d080260811291001934802225aa6000620aa7bc001608021b5008fd0805a021e7c006e2e08e0000c01c1f8006c208150005a0800fd3000f4c80ac0802a25047604808a08029d70019b080b008003d100bab080280800e274800608690,
  0x6b0d88016802f348000402b2c0002057e200000a43125c001208002a50094f880561482940016080025708d090804a031d7400a608007c908a930801256090400d40783ac00280800cbb007224804e080269b000ee88020c0df28000415e9d00014080298709e5b88022070ca4001e080052f24ccd8801e08001d303a4ac80180c1104000c08012d101a3ac803009d3a4007e081d9cb000678802a0800089087b7c805c0800199013fb482fea4b08000062b65e4004208002ab022a10800808013af001520800c080051700b2e8803411df6000125db5ec005c02a8ec002e234048001e05400c01f8080094384771c84d0080c6970002ec80420804bb3027da8807208001a501574c804e080094900d378801c080317300e2e080a803dfb00038080321d001ba08006080727f000bcc80cc0800d01001b2c804c080215b0651e48066061f980066,
  0x80014b08002330174ad005a686038004c37aee0002408004ff2f04188030080280d02ede8801e419b74002a0801ec1000ac8806e1dd56c0094080009d1dccc480482a5ae4005a08000475aa3208014080add5000208804008024c5004008803008036050017b880300525a801740fe730012c180000d9b905880b608218ab00023c804c02556c002c080931900041c80780533b4000608001331cbce0802a3269d4002e203250006e08025cd001a5c8022cdbc9000b0180000792d730c0640800a7f021498822a0804945006124817e08002a1033b8880d20800b5102244c808a25da60003c08006c529bfc880e40800edb06ac20800801dd50000c080110b11c1c88036084d19b0001c4806c12f53c006c8bb604005208040a9041808803e08039e50004dc804e08000c708002b30237e1017e080fc290007d48006080004708000950421f9004a080005917209480180800d8b0021bc80161d23380224080011bc2e6a08384,
  0x12291000665299440042082f3d5000420803c08001f3094668800e02d75400100822f990006848056080051b004d0080ee224c4c009808011ab08342c81fe0225e800421fc6c4023e0795d8000e35df3400340800c07103434802008cf9dd00001c801c08009d901818c807228963800120891c910000248032080560f0021b0801208f494033c080e81900022c805e08001af080035b0294a9006c08044450010e08012080374f003e4c800e6228a000be080060702c03480780e92ec00c007d484002c0801c5511857480367c3cf0001008000df05bdd0802c080751f005ab880601192d8035408001cd275dd080520811d650004bc805c09d1a40040080013d1b159c805a545d00006608066b9001194800208311b30001f0802a2897ec00400ca82400900235bc0014ba7894002e0801993009a98803c05f340002a1112dc042803337c0018,
  0x2d48c4009a3aee880218126ae800066997040016338640000208069170002a480cc02adac001e1efe78000411c7600038080cdf7002b308016080015d09dcec80ae0b755800301c3458000c08021410cde90804a4060f401f0080247d00090c82660c539000100c7f5000120804d830012e4806c9a0434000e080023b01a49880181835c8008811c2c8001e12a53c00120800043b5b4c880320dcebc002a1e66a00040081c049000720803601ec2400b4296c7c000c58b5dc00a44b791c00d614f040003c080836900172880023d56ec02a408002a104059c813a0811171002d6880c4080002b08002c507800103e00b1140000c1569c800240b04a00012080d08500038c800a0803307040fc88020031a38003c0831d0002a0801471001474803009bf1ab000014802804c374001e,
  0xccc3080090080245f08012882b80800fef002ae88046039024001837fc7400140872c8500002c803abd6d2000360440940008080096b01c7e4814808011f5027024800e0804fcf011ae880f0027278016208001010608fc80161da0d8004808010a5072d98800c0836869000180803008005810bbf208006709aac004a01a480017208010f301c89c804e071700004408021350ecfc880700801511006018815e1b961c018401a10c001808002cf4a133c803e0816abd002c98803608000ef0b65cc802e08007db0e36a080500d6b400064080856f000df8811c0804f2500dc40820aa0afb400160800ceb609d80800611c94c007e080822500bcb8802c087b200016b64054006c08021590012cc828e053d00008c78ac7801ea4d616c004e10c36800080473080006080831b0078048006082247100073080640dba38003c5c49f0031a,
  0x801229026ea480904497e4003208f7d5700002080161982f400080806caf0082cc80a8080015d072f74800402373c00321bcdd80018060ae8000a081ce61001cbc8410080857b0012a48028080077908dccc801a08006fb24698080180815ba50000b080100816a5f0003f08026261bfc0034053c4c004a080276b032db8803c22d750000c08120f5000cf8807808010850058e8809008023590127e8804e0bf6a4007e0875e6500011081928e187c01021386c8000629b45c00249bbf540070081d06b00027c803008040df0003848036338418007815b68800d208000c110bfb480380803c890003ac807001c74c00600807187000e3480560c27c80060080221b046c5885da1a29ec001e0801115048318806e080bcf30003ec801061c0a4000608001cf77bc80802a62313c003006ac5c00020806c5f009c988046160644000830866c0012,
  0xb0e9800240805567001e3080365bdea4001e6ee368000208087c70125d4800a08018e501d790800203cdc4002e07c89000b0081d1770001f08022082d20500018c80480800c3101890c8014080102b2ddebc802a081a8b70001008024120178006008010c100d898809601a294005e0801763001530810408002652636c8828008207950000a880de0800b51007cec815610e66003f21fe7dc000c0800185117f64800608032e9000758800a206a0c00900800b0313764c80080801f0d0bf9cc8024082eaff00074c80be0d18b00038081267f00022080060802afb009754804e0800d0f00339880ca95973c001e3919f8006c027f9001d60c250e700000480b417cdbc00a68aadd00042090894003c080017f009bdc80a45ac16c0088100001143b0848372897c78015c080681700078080020800d2d1b2fd48012080483d0011f880041885b0002c110678000a,
  0x80026900acec8006132ba0008c06f2f800960caec3d000004808e0807ef1000780801808001d30452708012080122b13da9c805c0809c2b0061dc803c080c1c30003bc877208000df08006c501f9c9013e08003b9026b2c80146385c40036080069d002188800a02355c000c080089f1304f48036080bcab00027080681d37e000666797fc000a08008150dbb4080aa4f9d140022aee568001408020290fe0008004080227f00730880303469f8000c08000474ca2808042292194001a0434c80022080107b06d20c80020801b9108cc8080402b620000181cdf70003208019490054ac8042088e94b0000888004080014b0a2a20815e0c676c00220800d1f00e0a080380804a57004fd080463422c4003c34b474003e841d90019c084b395000048853c08000a30bd1c080ca1247f4008a160428005c042da0003c0ca1a80054653a400064080098f00541880f0,
  0x85553b00007c804c290904005a1701780054080142f002340809e06be7c0034080f01f0001448074080aca9000bb4828208016db00a7308120034c30004008002dd0050108030036c9000ae080018501ebc480080802ab9000bd4836c894b5401420be1b8002a20b56c00060fde7800740800233029a808012085eeb90001348010087da4002c0812e2f000f5c8052badd40003208003370213648004080047f8e7a0c8006080009d08004c1042a09000601feb4003c080058100a1048078080109301368c8008089c6af00002c807008007f70aff8c806808d23c0292080642700219081c40801723009098807e0803c65028fb481b608bb3d900008082a00800509864340802a8d8474006a0efb080072080020931c0d48048381444002424a4640054917c940014341744002e08222d70000f0801405cb48001610f71c00121aecf8002a0f6bc4003c,
  0x24522c002011638c015a08000890a9c6880020801223191a1c81144db594007205712803cc1dd770001c084e2800aa07ccc4034008008290aaf1c8038080e22b00051480040745d4003c080c42d000d14804a1ac060002208032b700582c80120817cdb00016880ea0802c2f00f6848012080005308002b31dd2410012084309f0000b4800e0808687010c0080580800e590b50b080200a7230001c081a5790008b8807a080011b2aa3f48010212154000e148988009a0801145024264802c08370f700020c81f0080015d02e2b48054080c34900017481f404eab4042415996c001a9a0930000c08005274d4dd880160818af700009c800c08007617f143c809c1db2e4000e080392f005480800608000fb1d6384802808016190021fc8030080026904e4d4807a0334f0007c74d4c8008608003730130dc803602cc2000280801c4b00261080066f0ccc0020080009d06520c8048,
  0x87becf000114803036e634015003fd8c0006223e000012d9eb7c005013b34c00120695780070080061f0b13a881dc08491d5000380815a0dc4040120080ea2f000f84801408662400c026905c0030086a12f00020c8012069fa0001811a0100078080690d000440801c101cb80084080015b33e700801a11b5ac0016066a200008ac6ed0000c02ddb8009617d44c013c0f3684004a0fc4c0007608001b708468480e455bd4401a608002691cc3c080280ebd70000c4f0f980008080042702d02880841cd24000e201f26c038005deb40076176910011412472800c0080ef4d0054d8801e106cec002c08bdf7f00002c80120895b6f0000d0800608017c920e4d4802a08057c501adb08004080bdbb00013880c2cf020c0018081c3390002d480460800151018be8800208078250003bc801c,
  0x3680dc017602568800e20802ba301446c84b60800199016068800ea4ebbc02860800c6d0719a0801803d110000c1d36e80014080014b02d730802a057d3400960197b0003c057cb8000c08003cb0686608004080031d03dd58802cb9f60000e408011f52197d8800a906bf4004e08452a70000a88002040484001808006bb071f6c807608087cb004bd88014082af790007c0802a0f0314001204dc0800e2021d5c0128023dbc01f2091b1005a6080028109efe4802e0800d6932b5d88012349dac0006080d7a100082880960369e4005c080fe950029cc800406c09c0012435708002608115390000dc803c080033d6924a480360b13895000008810c261d200012080801d00594c803610c8f00012080fc6d000534806c080280d000bf4819a080002528262080300800407008a80802e3cefac0062a980a000de08008e900672481cc,
  0x5898380066080281b0023748054029c4400240800a3901847c802e080263f011850803601f85400060800d55049f98800c085cddf0000c0809c631e1800f6080e68f00101480bc0d455400ac01dbd4002c08011390d0c94805a0808551000ec0805a0800ab57b92b4807808062a5000274801e084e20010008005bf24a6208038080228507dd70800a08eb2b500003c804a05414800909dcbe800640800dd5053be080329b135c009a0800f4300f948832630cddc016008004694c6ecc80145b74bc001c080275f0007a4803c08021130fa9bc805c03050c008208ba8800ea6f368400a40807b0100070480602c736400100800e213db06c8032030548000ca4f9f00028044b200006041de400020f505000780800fef0812e0801e0800b6f052e2c8004087b227000024802c082faf7000724803c7eba4c00dc08040f9000e7c80240800ddb006f3c8054,
  0x977be8002e2501ac00083ba9140048080059501480c812015847401b008cf88f0000148004080071300243c803685dcb800180804adb007f38802a0803cdf00165c8006080008b1e796880480ea198000c08037f700a7a08018cab090019eaca82c001a0806ffd018f40805a0803e0500c2bc804c082f1a300026480b4ce87c400060802cff0403808026043154009a08001a3029a008044080006b080007f4510790034085105f000030804e080142f0a790480fe081fa030000988042ab593c035a08007c382cfc082583d30d0001e0801b2f0d487c80220856eb70000308014dae538007601c6ec0066080203300c63080260800b471100bc80a0080035505de1c804a08001b10efef0810e3d5e0c0046039a680068080ea890001e88024080472900c910816c080179502cec880240ab7b0000ec23e34000a0800959146d00807e0804285002a5480300fecac004e080a0b500589884d0,
  0x1d2b400540803c2900ddb480041c9dc400240ce4fc0218080156b001db4838e08000c7067f08803808000670f273880162f09640078cc3894008008007db002cec800c0e36ec004e0800b11890738802808003fb0e9c28802c08010870047b08004080003b0420a880c20203ec002808009fd1d9d3c801208082330008708050024950003a080275308ae64840808003a9912bac80720928f800361683b4000e131f60001208004c708ca64800c41f2f4001e080121f260078804c08bc5000065a9fe4002c593644002a080da51004fd8803a0800a67059e7482820813919000d2080502ce3400048080af990070908198080013923f50080f408006df0123d880a8035ad8001a080026b0096a48006080395b0006e8800408000b3462d80800298b73c006408a927300003c800878b78c00224127a00044038d88007019dda8006e08006b904cc6482fa,
  0x801639239ea8802808002592df498800608002510e8cbc80120800fad010a58801e08021c102bc5c801a4f916800421a404c001c08316670001bc809208019ed000f68805239f60c00aa0810fd90028a0809a08020ff0129b4803808009e31ec8b4801e0698c00090d7dce0002207dafc002a13765800020810f3700050c80766aa298007a080004f080014b0b9ffd000a080063d2bfb90802a080035b007944804ab6b0880010081e8870004088078080061100592881046399b0024a0800d81031f748026080073709fad080546e94f802ce08002a109405c82c40814c1d000f54800e129da800a20818ccd00029c801e505b28002407dc8000120999640060027c4c00040800199026814803608028f7004f98806e083f6c700004c801e0800511003370804e09d06c00120800fb300b4d08034080013905f028800c6df35000060800e17012384816e09157c300001882a80a7fff7000008801e,
  0xc7962400dc080149f2bd16c8008137b640054023524000c0b8f7c00400802e3700cc54809208046790069d08022085152d00006c80145397d4005a080e657000e50800c080044f00b01880120802b3300059c804206d130009a0801b5900df74800e0805323008500840808005cbd54d30800a441b3400180565ec002a08004cd05b8d8803209b9740064436c8c0002080033d110fc8801008001bb13ae688036080105119281c805a08063ef000eb880f80337e8004e18466c002a3194a801209d856800460827545000f0c800e080065b0040a0803a08024670080ac800c0634bc00b022934c001608004c7659208806615bc94000808031c70019dc802a0806ef90157d88010bad5a8000e02493400160471f000067a987400781479cc006208009f50098b0801829c7800058080013d15d0b0807a17719c01ae0803d1b01c080868c,
  0x3806d8001203c2bc000a0808777001590805a080e61500029480860801e71000c1080180801b3100b2a08042048ed4001043b53400c2075c0801c6081ebc90006fc80a4081bd99000efc80de080275300639881080f7ee8005a04ad7400041dacfc0024044d8400201c096c00221e94b0003805d8e00316080022d20a51c81ac18585400408f18ac0006080118101b45080c00800dd3436c50800e0807d33015c1c802408050ef001acc808208392800de08002f9030924801e081cdad00075080c008001af009ed082ba0802cff0023d48078080b2490068bc80841116f4002815e66400720228f0003e080009509c5a4803a04b66000200800a1fb5eaa08012080643900461c80ac0801b9d0d63bc80cc61ae440044080ff650001c4800608001af08003cb039cc900481d4368004808391d50000f8800615cacc00f66f412000940bb7b8036e,
  0x18e5e0003c0802063001e18806e0828387000754824001afcc02f25b8228001808028df0070688018080098911371880060bacb4005608002b3239990804c3ad658000c081700b0016e08002080a0d900749c806a5bc278003e08001e70a71dc802806cdbc001408044bd0004dc802e1d668800840802197007710814a0800d4f00155480540bf5bc02420810f5b00017080760816147000924806209d60000060a5c34002408000890800095885195000a082f7050007f8803c05f820001408006df0051b8804808066d1003968820802e93803b608002a509b984800c1924dc000a080279b0009c0801a0800d212417248034340d340012a80c0000660a88dc003001be0400320802bbd04853080822e7034002c080005308004450f98a500820f939001f81b372000d807479002883b23200024041568004a84c17c000c0ad7740012,
  0x1360bc007420b6dc00a002d33c00da08013bb03a088800a022ee4003867e8cc011e3f59880170206e88022e0802543011314819208010bb006c2880a2080ab190018bc80541295fc021c08043b5008c8480a008016e1018b4c801e443088000c245040000c080749b000288802421e9a000660802d4301746c80141169e400660804045002aa0804c3e75280042604254008ccb32cc00300b141c0046344a00000c854bf80050081ca7d000da880e20800d0f006aa481c4080016f08007ed010805030008011d71adc0482c41feafc00f62aa4a800222deab4009c5c1b7c0012066438000c0800d550139b0801ea2daf400240396fc005c2bcc3400165ad488001208010f111ebcc801a0b8ed0000a0803871005b14800e0234a000d20800a8b2f82ac806a080462501252880020f57940022,
  0x809557005bcc8040120ef400500801a110e4a9c80780800c2f0020cc81c802be44008aaaafb8057c080163d051d00801c0807beb0009d8801e080341902a774803c08004434efbc4800c083866b00015c802a08005ad3cd9988018049608003808aa0b7000038803a8ef59c003870eb840048085c91b000064808a0801fff00248080166996b400b6080116303d22880f01174580024081a4a70002c0800a080c7cf000eac803c0802ccb02edac808427b424002ab4bfe800bc5023a00220a65c6000120801f9700132c80ba200a4800d408029d5000aa082d008002c51778c080b802bef0000e080f3410002ec802e080df550003a8801e0804e1900042c8036383190001e45b16c00c808031f70010c480821787a0010412c6280070080a373000348800e08008bd20854c804c080002f080004f0d3eb5002a08008e1027e10803001dd30000808024b50035808034087e880012,
  0xd1544002a6ee920001807c710001e0d4dfc0056080078b02d1b8800cc73070000c048db80036080a1ad000b74802a0827b290000c880220800e9b074244800608005d1091fc880f812d858000c080040928eb00805a0803ec500eb3c802a08006f700b9a8803a289e840014080061f028b048064028adc00080a725400180f7f4c0010080109d31d1cc81040800c110230cc800c08045ad0004c481026b8490004c170238032a08258770008dc8090081534d00018c84c404907c000608029c30015d080a60dc80c002c95071c003004e2e40006080151700ce60804048822000060802e79000d8c8006035238002c0c66500016a32dd40098249bec002a08004fd01c040800408eb180066080157d06b97c801e053d90006208433df000094803c08f468500004c8018092d1c001208002ab017f2080be08016f7238764817c,
  0xeb7340018b766fc008c2d815c0042186d5800849eeee00028080001d080006d08007101c2024d7400681bc47c0088080307d0025bc80662521e000380804831000bb0801e54b9a401c808001b70d64cc8234248b3402020819c3d000b28806609972c000808396310000ac80ac3000003523524c03c02af9c0006080bb5b005640801408000c70800503018c69005e2fd2ac015e1000035048ca0804640337400bc0800c6d0f5ac4800611455000060371bc004008222c100006c8002473b000004080110b0020b8808008131630002c8802e080071f0589a48002642aa800160800bf5009684800655d7600006080018d08002e30306fd00ae05fe08000208000e31772bc804808005ab06d6548058bb1fac010408001bb082294801610578000c84711d001d2080016707d3dc803e0800fd90a7b70861601e84c000e0832c890001788046080062b0797dc8024,
  0xb95fc010808005db004ef480160834b91000438803008028db0013c8800e0804d0f00a9e48082450ca8003c080006508002c5145681001e5a0bdc000206c640007c080033701762880ae0800d030042b4814c01ac6c0012a515b00006085ecb100004c8046080933d000b88800208ef1c001c02d5f4002a080c7d5000438806608001df46d4fc80d40cbf8c0108080312700155c8034080017f26d2ac801e0800b153f6ba0805408708950000a880ae2d5994005a0800329006fa881a60804bdf0341fc803a0800ef932e1b88032080587b0005e4801801d23c0058bc78ac019a080002954803081d807aac000b608a6dc009002474c00700816057000ec4802a080013300c780805601bf7c0010103a7c004220000077f88708036056d6c002c01a5dc003c0cd727b000004801e082ec030000b88040080a00d007188808c0805b4b000620807e102cd4008803f33c0090,
  0x31652400501e0b5c004c084c87f00030c8044080305b01075480a608072fd000fd881d0082d0c500005880340806863002df0806e7329a40136080014b032a78828e08009a906b7fc804e08004192475f080843a51c80014082bc450001a08054080875900023880b40ed890004c080038b00de188030163ab802d8085911d0000288036d42c3c0030da5edc00160800b2d0060f080503aa33000d6083f0a30001d4803829c7ec019e1281880018080016f0241488012090e84001c239a0c00840800ab547a9b483142f519c0052362658004e0b325c00980845ddb0000648076bb2660027c593598001208005096d58c4808a080031300de308030080586f001fb0808c0800eed0414c88022081a797000174801e081d9ef00028880321646fc00120800ddb014b90800cb1d138002801ed68008008009a9008458819202bd7400d808011050031648240,
  0x80dd890035cc801208081af000f28806635a2fc0010080130701aa0c8084080118d010a7c80c22057900036446b6c004208304cd000400807e8a91fc012002fe340172080006d0800287080e2101ec08001b10407b88008280be800040d38900048080263b076320803c972798001208001f7010ecc80620758000036c6d3ac0006081101d000898800a08003cb03573c801402150c0048080d3150006748076080020902607081ee045824009401cd1c0092080003d1b2a988072352e64001c080023b017f34800e2d20f000580800713002dc0803c08044c901bb88825464282000040802ab901d9b882be1b2964000e69c10000cc172af800a8080089b3e91f8809608053450006a4809608000670ec540801c0906fa900004880181aef9800481c9cc8000602e644005a0802fdd0005288026120c0400043128f40012080033d0051908036,
  0xf434c000a08004a901071080320801181002564836a0800e8f4a4fa8800c2e8d80004a080130d00622480304aadac004e0e69b0003408004a3005748809c08005f35412f080180805219037620802a2b8564003005f724009255e4a801b408007cd007c208086087638500014c80040802b6f03d3448056080041b009b608004070d8800aa0ecce4021a079ef000322f1e44003408007790951cc80020800f170895c080240800a970102e8802a01a8cc004e01c318000a62783400300660b40038084e0bf0003ec8076080019108005cb00a5a90138a40dd8010808088030001f884340ee490003008009890c1d50803a01ebf40050091c51b0000148016080025101e27080088c8ca000960255bc001c14397c0048619374006e034a3001cc94f098015c03a500004a0c5014001c0831c0d0001a480140800907008d7c80c0,
  0x8018a7004664804e117340000c03347800903240e8004218a72c000a0800a57060f908050080909b002ad0802a081c9d300059c804e080001717dd608066097e3400600811fed0009a4802e08001bb0d85588062080059f00e00c80a80800071021c8c822e0821067000d58808e08096310096b4802c58da4c001ea5582801320801e95188fbc803a080189b0055808078033990003608098a7009294801e08009f734a56880b6080011b08002cf01846500120242a8001e5a1ed40066a08d100058080064973aca08332081708f002a4480e4067b040034679e54002a08086cf002cb88102ba7764006608006fd085d2880020800b93003ab48064084f72d0002dc801802f46c0060a2ab54000e08000ef2003b080ba05827400a80332bc016808035650250b480a80a760c023e080a5a900999080121d5c44001a0801d21000908805e3ee074004e0b9a00000e,
  0x80035f3b2068800c7e5df0003e3402a4001c6ec2a40050062e54005a04b42800d003040805c618b2f4002808006df005acc801e0801525000ab0801a081832f002654800608014cb2ca01080724d512c014eb74e30014c080079d2e0a68802a080eae50013b4808a1c34500012080680900a93480221961b8004405e4c00016080183b00ba9c803c080031d1afa6c804e08077d5000f0080120399b400200852e0b000104802213a6e800ba8b5b64002a08024df000bd08002088f1490000ec802e08000bf017d908020109310029208038cf01cb2480f80800b6f02f98480be08000c7080076d019c21011a13133400261f9720000c080004f080035906a1a9006c1af69000280800bb70130e080720b8e6c000c4de59c033c080c953004794802a17101800606bf418005c080262900f8608082644f1c0050080157d000d1c800c0803e0f01fc3c8024,
  0x8459a30000548038080023b0b774c801801ddac003408041ab02160c804a08002ab2a3338867e080015b00d7b48004095255100000c80240800f0b0014dc80020800bb91652788042180d9c005e08011e7005ef8801409584bf0000208028080038b29dbd08078080283f000ae08218973e50009a88de2c002a031968008a0800ce301b714800808002231ce97c80360802141006aa8801c11c5e0000208000e50834f4802808003350638dc8008080bb610023748010cb8c8c001e085b55f000120801e08011d10e1edc800e082889b000298801c080ae4f000870804e15a8cc00cc0801a230029648012080f2db0011588138080236b00391883081971c80250042e28002c0590c000240800eb7009d58804e0800cf1013bc48042056cf801ea0820ba5000234803c080177702109c800e02ef300010372ed00050445850005808011d7008b80805012f6a00010080003d080004f0b4cc1000e085c1c700016c80ee,
  0x6a494002408009230815dc8006066288005451c96000180802f2701daf08014080371b001da88046080028d2047ec8036040c50006c088bf9100007880020802c87001b04800a0815f3d000120804e027b6400a807616400680202dc001e2ec568050a0f700c002e084d3f3000228834a0820467000154802808004a9005f6480182894c400140806c5f00023c805e032e80002a08015bb153984802a08002c50cc708800c0800373025140800e09d0ac000a08016150035108048080002f08000470861010066613a4c002610c1d800580802d430023e8801e08832850000248018080003d080007f1221fd0014070784004207946000340800ac19e6da8805a080475d0311648026080425b00987880060b70eeb000004801c080032918453c803c097c8b500000c8042080838008408058a90004b08012080004f285984808c12404c002e0800139027708818c08046a9005dc0805c08233b3000148800a,
  0x800e5700febc800c080029510444c803a0806fe90011b8805a080683f0016ec806847f834002a08004272ec000804c423768001408046330170c080160341dc00a808021c102630480b60ad3f800286998b800600807c67014a188048add5b8005c080b501008e0080a208121b1000dcc8102028e280618080130d08f7088010a567c80006080276d008b5c804a081dacb000b98801008001010e5e78801a0ffc44001c022644002004d5e40036080063d010f7080580800095028c2080080800e351137d080a0108e70006808de29300004080cc0434f8004608019fd00ea6c8036080024b01cb90804202cc4c00c00801df50032648014080055d003f3480040806ff5000b34804e080704f0056a080121895ac003285b268033c5121e0045cc5be68014a080058101cd14800a0807993002a0080140808fb300a888800a0a15bf700000c8026033f88002808086c50013c88006,
  0x8006fb006198802450b770000c08003370277c880240807121000210807408038cf0012c880287807980056080065b41c24c80940664d4004a080172714293081ae10bffc030208000f10800107038f310154771df800f208001af080024b00aafd00f408162df000144800208015411da4e8802a0e302c0012080201d093d0080580567f0000e1823a4000608354790006088064036a2000060e646c003c080050b08187c801e084b053000060803008035510141c0804408190630000c880583222a8004a25750c020a081ef670000e0801c0801cf90c5d1880200801e070035a88010080018d00acf880089e2ec80052080013d08001d30499bd017c038054001e080d48d000be0805807a5b0002a177c6c003c080025fc9de84801208016eb04b24080c808055a90008308430080089b00249081380452a000780fbaf000300627f00008080016f126080806a0801b55000a4480084a35dc009c,
  0x8269ed00022c802e082a3430000f08008038de0004008015912d1da080da0861f4f000064822e2832b001560800ffd0207ec80340fe634000628bf300006080004f08000df06efad004e08033fd055a5880600800511007728805c1759d0000408095270005e8800e358a8c000a5163a8002008121af000118801c0800065856f208060035820002408003fb02b818806c080458f003600801808046010023108066023b5c0036080156b044898800e0802a5f00caac800a2b9bd800020800b9b001bf4803a144c30003008003a1011fd080da54c99404b6080019900a01080180893b1500004080e2ca8b4c003c02abc400a4080047f07732c802e08018b31145a0804ed13cac0092021b2000420d59dc00460801f0d019ad0803008007eb0588f080080800269051c20800c28b3280094080008b21b2e0810808002870083108024036948005c0800b1b003530819601cddc0006,
  0x2992001c60800067073fd48312080944b000270815e0850f1100002c800669728800180800175080056501fc79011408002830bf1d0800a080187700fa8c801433994c000a08012b5291e40800e08005e706152c801e0de71800820800cb9006a7480c2080d4dd00086080d224dbc4005a28aeb800065fcdc4001008c55e500003c80cc080bcf30003cc807e080024b20eba8804e082625100009c806e0801d6900a57080520809ea1000d5c80b606eec00066459adc0118080014b0e684484c2080244302c040815e01dbcc003016781c00040800e57431d8480a4da10440004385efc000202175800ee035ba40024080060d00dca480200810f7500017c80400800083039204803c0800ef952b98480180800463378c6c808c08023f909a06c80180801ae30755ec800ab06be0005c08111eb001828800603889c009a0803dc904c99880aa08006d3238f3c82ac01e00401ce3369e000ea,
  0x8c3e80000854dbb0000c2d7558000c0923c0000a6b80a4000801e42400360640700018033c80001010ce600054080010f03ee0880746225d000300809eb30038f080120801c3300652c807208021350015888514080060d004440806008092b90016808014080036d0713188028080022d01bcd8802c07e8f00046031c44000ed9bbc8001e0c193400160800b470f1fe08030080059501c440802a08011a70218f48062050b58020a149bdc0256080254f000828801408006410336408024232ec8002408000530e0e7080ac081cdc50006d8800217188c005408015d70fccbc802a266678004e0ad09c005e08049e7000300800601a85c00320579b0004c2145d80018351378000c0269d0000e6368540004080018508002950409450306080028d05e080800c0b8ab8009c080096b40a790802606fe5c0042,
  0x801543004a0c805264e450000e06c34400520e583000f20800f29000e8c811a03fa1800460f285c001e8850f0001a08050530287bc8018089aff7000034808208000a308003b3036289008c082ab8d0007f0800a28c614005449eaec006e08033c100333880480800083080009703d92904e00800047080007f29aae901aa080026508004b100700d00820804091009db08018080328d00b4c0807801a7f0008c080071f2cfd68800a08003cbb349b480180842cc1000144802603bdf8005208002811f9404802adbaf50002604340c0016045e2800b40807217000210801a0800c0b511f94803c61e644003409378c0096088e577000030803c88165800c80acbc8008a0800755062bc4807001da3c005c08265af0000bc813c20673c04da20073000120b0ff400540834cc00260800b7b005518804803edb800d6aa789401fe0800599119a6081580801c1300a7508058,
  0x804bcb00a28880101e3228005008000350892888028080ace10026e8802008012970108e8802a02195c001872e77c006408016c300221480360baa200278080b41700227080721f3a8c003c0612ac001808055e7000c5c80d02b3284010208001199aaac081a60802947011bac83e20800065025410800808013192e7ce08006080f5030062ec802e461f8800ae3084cc0032080241900f8a8804608023630063b480060383a0001224d9bc003208227d500042880120806da500772481180807fb500792c802c2239ac0024c59b940186080038fb84f98806608009f500b4a480340825e5f000eac8008080e917000b9c806609ce5ff000008812a0e89ec021008032ed000fb4849208034d3005af0802645901c000c08001853898fc80220805c510006788008031ec801360801f9d04e27c80060802b6f001200800e03fd6c000a447cf000480800e3b0750c0801a438dfc000c,
  0x801a5101b184800a080016102be30802c255668000a088de510000e4809008067e501605c800c08009554ef624800c0800dc70038dc808036d15c0072080edd9001a308064db7ae800600511f8000c0804453049bf0807a0801a890019c480f6080654b00037080401dbbf0056406e14800e423eaa0008008010a5048b20801e0810c8700071c803a08050470036908002080103f00125c80640802a13004e848020080666100f31c809408000e305c79c806e0cf620001208007cdb5f1fc800c080146f0716248018080031301e70c805e080055d02c1a880f2ce8ccc000a08002dd17dcc0805c0800101011408801e58c5f4000c03ce0c0072080004f188d70802a08127630000dc803001cdec002a0e2a6800040800c310f9cc0806203d96c022605a45001e602e3bc00cc299394000208009590088e8804e2936ec004e0f37f00004080524b006fd8803008306f70001388020,
  0xed330001a080704f001964802a60aa48001c25d730008c9d7f3800b2080195b0037d4803c2d237c00c0080005307344c811608002e3b8211080f408007d31f8b88809205ec94007202e48001c00800c5f077100807a5e6f7c03041115dc00180620040092100fd0001c023868000208000b30c50b4806c09206c002804dfdc00022b7698004e038c7400f008010bb03d754802e080464500f9f080c8080127d0030e080ba76fa4400420a47b800ca080403f00180c8012020850002008004cfdc00308034080384b0438a8800e111d6c0040d47e6400780801f990057cc802a47c9280042080023300a5b48068087913b00005c8012607450001208000d32284f48058cb456400725561280584080044f015f1081d4080025103dbe8815a03e8a400200804601024b6c801e216628001208218030004fc8048,
  0x613d7401420800b515640188018167b98003c58380000c291f66c00d0080013d014f64802a0800d8500ac3880564f4024059a126778001c08005810476d080500800b110282d0803c080308505e26881025bbb8c005e0802683033708801a0cc20c1000004801803206c0142d9b7b000603a7370002a0802ed3059f0480426967080002080002f06c3a4800a080001d1e0000802a1bb964008a0800dab4ad918801e08000c7139b9c801e8ec920000e08001cd32b21c8006080085f17f09880b2748af400242da284007227dc98003c08010af1782f0800c0800281bad6c8806cd5f600002c1eaad80060080766f00027880be080a74d002ab480c205e07801840230a0024608013d504308c801a0f7d60011207a1e4022430596c002a08002dd026fe081f008008bd04e780800c080193100331880860887b4003c04237c000a,
  0x80011908001851ce6010030498720009e0800049071dec802a080010f0444d080400891223000030805408009d9095f58802c08013691128508024080141b10dbe880220814f5d002484801228bae000080a22d67000010801808000d3043be080300800685012340801c08005b305f8f880c226954c00120801069003020801c09b92801642456e0010e0803d3f0083fc814a0800b8d703fd083e81b79e0031a043b4c004c0800709d9c83c80062a1db800140841c150000a0800a08004a975afbc80320801f9100a98880040cbbe0004208035dd016ddc8002800a08001208011470058fc805801b624001802280c000c081429f00036c80d24ec4c80030080011b08001f30a04e9003c08009890969c0803818b170000c08002e30181288004046b3000080eeea0000a081434700084c8030080b2d3001284805c080189b03b2ac80fa020880001e080817d0008c48006035898000e080079db728c48078,
  0x8008710030f0800c0802a6500238880d8080133701489880300ee008000c1fc2f000c22b615400580ef1e4000c0800259006bf480380803d75000fdc8048080496d001bd483ca0800b9300495080d2080010d1161848026071200001e08006df0204f48018080335f052b8c8006049778003602dac4019e0811e3d00166083a2082c039000124800613ffd0004208004a300346c80ca0832ca50002e8801208006d300bc34801208012bf0125d0800c13fa88003601ca4c000e193d300034080013d08002690322090020b25c38006a10d7840006100008b02d588c0083686d800940800cf177187080260c233c00ca431070012619df4c0074815dbc00f4088d85900006c801e4546080224080075104abd080780804fcf0397a081ae066fcc02b41461a4000408004cf4103dc804a08003c70097008058080052f00cb70806834e28000a6080bafd001284811a,
  0x342494005e080009db5a070801a14ff74002a0800b2d5896e880840805c0f000f20806a0800b297d3acc800c01e8ac00080803b710043248006080037307f778801c3e98e0002a0802db500156c805608246b50004608028087a3e90000f080140456c80022d177bc00542259e4000223723800280801639014988812c01d79000b40802287125e0880d2080005942e33482b20807a570001e0812c08001fd007a58806c23a7b001040bd50800dc98ee30024808060650159e0800c0802615000878800a065e74005008036cd000f04800608000290e1d48801268600c00a203b560002a124a3c00303aa0840126061be00028750a500006080e071000654804a08036af00697080064a2504007c5099dc0006080008b08004fd03e76100548616a80030084b87b0000488012775bb4021e08285bf000dd880d008030e5047298801208007db0101ac8072,
  0x8082250035a8800a97b36c00323e9bf000540800d6972eeb8801e08021b30a771c803a081251d00034880260833c710001e48018cdb8b4004e080075501f720803408ee48002608008bd001b94800431fbcc00300d94ac001e0822573000198800856ca980012080025f08002b3050115001e0802531001b288060080f21d0026388028080691700d008806e0a3a74009c08016eb0138448126b48be804d423c80002800803f8b020d0080e4080477d004ae8800c080484702ca60804e066f9c0006273258003c08001370240008008029510005a0f00d400165f72d000120801979064b8480300804e530010a4800e0a4cf0003006cb30000c081a08d000428805408098150034f080ea0808ce300046c811806297c021e08002cf00a9d080960605fc03660800463b7f71880ae0ee6dc00224f6878000c0800119080049d025921009608002f9260d84803007c47c0074,
  0x3f9d400006080e681001d248054080544901057480180800a8500915480b8080003d099dec8080b89e4400160820b4b0000c08042080079d0040d480380801247000f4c81b60809d610004a083360800da31499ec83f04f94d40114030dac000a080546b0171488002080082704039480460803055001d88803c0800097080013711e95100300802ab908a450802c0800427011c08804609993c00120803481009858802a0369e400620800e59010310803a08006fd4d1a7480240fa43400120804ffd0009f0800c0802f81000dc8803803ab8800340800ac13bfa00801208009c723bdc4803c08011270207248014080534001e0801aad055f008084083d8ef000058800a191eec000c08006851028dc800e085dee1000110802408005b300e108800408d5ae70000608090080004fbf1240808408003a1032da8801808021a1001e4880720801df510a3dc802a080c25d000f30807808001510a4ee083240f1878004884db1805a008022db0815888080,
  0x1ac1f0015c29bcc8001e19bd14018e08009a901504081e0080003d08002b30c698101fc6c3f78000e08003d10cc4e4802e0e42d0001a0807591000724800a081873900046880780804be900064880503e47b800581a41c8001a0802ff9006e2c80ea0801e7105a580801c08020e301240880680801d9f0098c8800a08004cf03174c80380d5a34009a028740001206be1400da08001612e8178820208067850033fc803c09c89404f20d3ba8003e0846183000034801e0a30d000280825345001080805c082ddf9000928801201beb4005a21b6b0002e0800fbb237dec800e0805afd000538802e080017f0a69a4803c282a7400060804c0d008748803602514c00140805dfd009cac8024080634100216480288a6e9400080ca5963000004806c03253c00280800107080012528fe2500020800f95010eb0801c08000ad049728805a080096b18cfcc80020800a6102fcc0804c080082900a5a88074,
  0x80ac63008aac8046080118301ab8080540802795007998804e08823d300002480082b66dc0054080061f1e58cc801c0be16400e4080075500df5c8338334b94007eaa88b80012080eb850004ac814a0862ef90000e080220802dc50006b4806c08014e7008afc8020d6bbbc025007f1dc002608022090198b8805a02aacc003c08e414008e080103f02a510801a14a334002a2eacf800280800a39345a98802608005bf005744805854a1c4001e08010e70057c080180806faf00675080321b2324001608006d30d9e0080620801fb5012574806c638954008e080150b02e9f8805c04ff30008808002930142808032034094003c9ce99c00300eb01c002e101ef8027e08509e900010c807608002331c3e0080120802aeb010a1c80f072cc3c00560a1d70004e080015b080041b00aad50016044b080032b5b584006c080163d005494804208002f9007598813c,
  0x81bda3000258801e08009d90254f4805c080a723003fc4801c07ea2c001208444e3000198801e080224b1415dc804abd8db8003a01a34c004a0800923012f808028080fa9d0003f086320800a61112934802a0632d8006a0b68bc00480b2ee40066138c480056791444008208053ef000af8803c31f2600014080572301e4b8801808142a9000c98801c0801ad5006bd0804808006b92f3400800608256c70002048006080289f01b438801203e7fc003808002c501060c802215b4f0003208017bf00202c805a0800e09002f9880ee0c1aac00142f68f40034080011509b784800c0226bc00320801ebb06a550803c0800509003cb880460a5e640014029a5c02862bf4580582073f8c0012080179f00d530808c2e7e88004c080124101d400813402bcb800060814bff002494800a0800d013419b88014058ab0001610b60c002c08584690001dc8060,
  0x806253000924803e080263b001240801c080013902f0588048084af59000318800609ae67300000c80e00801d6306ac64803008000f108002c501a3ed00a20800fa701739880b41e7be002dc5426980132051d24000ab09910001808024fb0717c0802c080e675000bc8802206cc9c003208005958d1f40819008036b904ce60800608087c700f024809c0800e5d03764480360723f0003c08018c7019b488042347e140056030bd8002808005d10070f88078080035901d178800e08075b5000c0480040415d4009008000d30ab38481f40802f8100052c809c99dc5403b208004a900a44081a0019f00002a02050c003408015910a938c801208107c3000ae0804e7f146c000e9bab48000608049690007e4807c08001e7307374801e720e58001ea2246c00c2080e8bd0003088046061554002069139c002a037b58004c0800e21058b30800603f6cc00729669c0000c,
  0x2ef848001e080040903987c805a308d78000e0801eef003ed4806ab03ce800380563d8004e0801d750230a48006037fd000282b11c0001a17f1ec000a9ef3b80048d1c68800620800cb9001b4480e8102e4c000606208800060800eb12563d4800e085960001e08cb4eb00005c802e4a6ec8005408001df08003df00bbe10296080046907de2481720d89f0019a083177d000064802208020b100e388809c08175490001e0802c0800581d9bdd88042033964003a0803d9102ecb080cca7c1180056080201103496c82c2080422f0004688026080e58b002b24801e690b800006081174f0002cc805e190d2800144c68d0003a08027a700189c801408048b900391c80ac2ded24002a03bf58019a08051f5009e44847e023e680024215bb00002080b4bf00014c80104b2a3c0050080ed3d00082480220803ebf003be880200846a8f0000f880a6,
  0x816705000be0807008000c52434808020019ac00054087c8fb000098801620f27400120802c35007cf8807e111ef4004208004eb007ff8813808007eb3f5298830e072ebc003a41d9d8007e08008e908e17c801a02f938004008019ab02374880a40bf4d000300804205008930800c0800ec3015a288034202110005a0921b4013a72126803a601f1c4000c08003fb005b148014080dca900155c801808008c312d0c48006ab9e0000060806b41000884806408007791aaaa4805a08001a5015018803008004a9078cd8800c10a400002c570f3800540b1100008e02018400b64efb4801ae025f2c00425ffc8800202c9728000408040df0003f080367fded4003e08007131259f88072041b0c01960802ddf00a848802a08006fb012ef4801479eefc042c160e2c0126080002b08000430c2ab9005810000e3208f98800807b1d800b8,
  0x801a871de88480cc0723240002084af2f000038802e391e6c008c225524000a080042783a90080140800c2f002378800c080139d34a54080b208237d100083480c653e41000c2acdd74001c02187c002c0fc8fc00e208002cfc55d2880c2080127d10f9848060b32c0c005e044568017007941801d40800ffd00131080de0800c830017a4800608064430107a880040816b410002a0806c0800281009d08800e0807b71001564801008010af021804814001d45c00d6080006708000c11398610060080259d002b208032becea400220800ab500187880320807e9d00c2148028080038f212de480ec0f09c4003c35e6ac01080328c4000a0529b00018080029307e1208084080128f2668f880fc0802543083ee080780800283029df081560801f0109992482fc0806f7d0005a4803c01ef94002e08002ab0104e8802408000e908002dd01ce31002c0806c670011488004080045d51c8d0805c0552f8003c,
  0x80021d06d1688006080727f00342480160808ac10089d0800e0d25cc00220800a99004b308036080d63100150c806e4ee158028c0600300006080043f0320648026080217304ab888084080d67b001e50803608036b900988c802408027af07eeb481c60efbb000360800977104cc4801a0801433039c50800404f458001a08b9c4500001c804c08016db000f3c80264fe0b00078080ebdf000100809a15918c00240f8ba400c00fc24c020a2592900174080012508002bd05a8b9023694537c00b20801b7f0094f88092080df99000d24803c1863c400240809c0100510480c60fb668002a0816c03001aa481f208000a3043c9080045dee08000c20d75000184e09c000060eb56c00a8080042503273c800c08001510c6aa480420823d71000708803ed5f92c003a4e9af80050080006b23147881b0080648d0002d8809c810aa000dc0b2308014ab7c3540258,
  0xc25ec00780293c4000c0801529000a748008080071f08c564805a080021d09a100803a0800097099b1c82d0535fa4005c0801e1704ae84802803dc5c000c3d224c001a096c2800ae085b7b9000044822e01b76002c808026dd09eaf080204c8670004e080015d2771d48028080f18d002154804e552a08000e025c7c00040809acf000edc800e708e78002a25df2c001e2bb5c800242774f0007c029418009651cdec000608002830ae9c081040801f9d012868803008064c70008a880c0cd6c48003608002dd08d2b4804c080b9dd007224813809571cb000024807a5bca5000580802d9d03e7c08024081cb43000228801a0801a2f00cbec80100800065916c5c80ea03e430008c07e818005e080a26b0093cc80ea0804d0f00d8d8823c39d79002c407bab80024af43e0005a5e08dc0006bc25e0003a0800e0934e0e48032,
  0x80595d002a348004080023b0800469008f1d003c080221b092394800601d07000667d9c04005010381c0028080444b0077c4811a08005cf1cf08081b0080040f1652a080ea1aba4c003c02451c043899b91c021e05b56800640800dbd00f960800c0800a9f09cbe880329c7234001c02e8240012212538002a081b1450003fc80020802149142ed0808a08011450029cc802a08043c700b698801c0830b630000f0805c3704f8003408004d5008c70802c084ca21000068800a0801a51002574804a350ad000dc080007f08000a301e7c9010a03583c01ea0804bf100c150817c08012b5012c58854a67644c001201b120004a0200140018b53e4c007e1071a0001c080cc610001f880662889540032545be8001e08271e70005cc800aca90f800060800f4d0012fc805c087dc47000034801208131ed0008c080541d60680058098c2c900001880080802db301ee388046,
  0x80408700fa708078040b40000c0805261008db880180820b9f000088803c0a4180001008006fd2549a080028a499c0084064dbc001008009890491c480b60802eb1011e5881b03aa58800e2080035f0049d48126080d745000b28808c081efdf0001c0808a08007ed00fc0483180800241036a84806a08365f9000348801e0805e4900558c808051fe9c000c055384006c08064f10059fc8022081c14b00136880320800a130287fc80a608021350010088078506e6800b00800313004d9880240a55f00022265374001e080c0f10003f0801e2c99dc002c13dc4400f00803eef0233ec829e0803071029640800c0838993000528806608006b9ade6ec82123c4d4801c2048dfc001208005c90252b0808208029a70d0764800c081c70b000d2c80120801159017250829c080e15900071880100800eb9001c38804a5c499400060b03c80006080049300ccec8040080017f24810c805007057c0018,
  0x710acc007e0812e41000168802c0800ed1009760816e02d94c02b60b2ba800a408012370202308042343024003c0813c750022fc80301074ec00282d77dc0066081ac290005e88090045bb8004880b03800120801feb082944801e08008e1002ec88024020b80000e0cfcbc002a08001070176b08016080001f080003d07fe8500d403cde4009c373cdc01063964c8011022437800c408001fd0359d0805c0801d75048e98808201a544004208f790000e3ad03c00ba08001616a6480805410e7e8009401ca70003c427db800f803638803cc08008f5020e9080361242dc00100800049045204803601c998004a0812afd0035bc80220800fbb0071a08084089425b00001880502f79f80256487fd40078081f00d00009c802409b7fc00840818bd500021c80ae2b3bf000540803119005bc8800608efec0086,
  0x44fc78003408000c5080028d017221000203bd8c004e026b40002a08027e300157481540800593db507c80300346bc000608136c9000138802c0802ab901148081360801949022224805c0d5a1c015a08039790302288012080478300131480180800e2107dacc803808939c004202f960003a080268f031ee480b003be4c01ccb95cd400740801837000bec8058080a373000eac803022c02c007a080529302fa2882c40801b83001180810e12774400fc0800d0f05362c801c08002510ee944807a0800c2f11ee40802e06242400060805dad002088807e036f24003e0806ceb007820808808005150360308020d554d000d20f4a74001208005db00263880181cb5680012083eaf500010480220246f0004e226524002a0800abd1076408030080062b0026a08030080060d003c00802c132398006c12451000280800209019980835a08004075b9bcc80c608012d12e52408006,
  0x800841001b80801c080024101ffc8801a9ea98c000ab63d0000f62f93c4006e08003cb00c5088174399610001604184400b008019a9001e14803c080233300141484620805dd30002788006058b2c000406dd340012170070000e02cda400a00805c8701743c801401cdfc0022689aa8002440df4000540fb02800180f14b80006081d75f00009c800c08001b10800493026035004e08e4e800780800709d69a888018019ab8001e08005150d7d9c801a08005f31fe448809a6b9a0c00480bfdfc00420fd110003c0a28280032080c7570018c4827003f58c0132078af0005408032cf022ca8800a1760ac00300800b4725b834800608042e30041e8800266ecfc00042305d400d808000e3aaa03c805c1f4ad400420800eed0154d0827aca7b5c03261dabb000160387840012039f00005c,
  0xeee880046080109d04b60c80c00c687c000e081ecb3000dd08060089c5a5000050801e080091d1267cc803c080204d0c1214800408001f7080069d00d4f500121bb790001a080035505093c804608346a3000090803208003d706ea4c8024122954003a01b09000f808002090097408280082268b0003c081048a38d803b808025f7000fd8804489abc0008e17f3940014082eac500014c80781c18f400160800ed5004c20803019350000e607084c0060081075d000afc809c080abf1003d9c80284df1240030080229d0182ac80420db70800240807f190009c080240a165800202a67a800ca24d3d400da0251500148080010147c160805a03177c00263fbda000a60800c8315a47c8042262410004e0800071080018508769d000608006490057d880440803229007a2080065d5cd4006408208510004a4810806210c00664a2bf000aa089f143000044816e,
  0x8010c105e6608084080055100bc98810c0637800054111a6801ac08001f3080032b03fe8100125887c40006080022d0947908118080039723f3a0801a080082100bdc4801226420800420800c730085c480060807255000c5880760800c5b003b3480f0100003b8f0b14801e0800337a723b080180802fd1007b00803e080028d0247dc80360d1d38018c255b00000ad6cd1c005406c4a4003202dce0014a01d92c005a0239a8002eb7bdb400120ab61800060405cc001e08000c16f8670803e0466cc00d008054d1020e44802a080674500492080200801087003820800a0820d2500023480560804d6503f5e0802803ccf0004a0df5c40364080063d002634812e08000ef08001a30ef45902ec080022d00f780801209f174001e0fdaa0003608000f1080016f040675007808015bb03b3dc8114080ae4d0015fc805408041ab011004806208007db036010801808016eb030d008006080175d1566d4804e,
  0x80ae2b001328802a080144501e7e4800c08064c1003bcc80c4c24a8c0032098a7e3000020802a39a4a4000c032ac4000c08001d30b85bc801e08b97410000208064083ada50000488042080009704464c80120d965000683ac2a001480860100012080acab001aac807e0804e530100b08120080032b30cb10811008032750004f08036080071301d0cc81c80801c990020d480ba08004633e486080fa080234501c67480b408828400cccdfc2c006e01cc70003a0800bc30e9e74801a37e06800704fcd8801e206a30c002e085c3d10001f88038084e2db000038815a080348b005dfc80ae083d6db0000d880080802be7005cc8807808007cd002de880fc08000e5023810800a2c466c000e6c4b80002a108fec005808008f503ed84808408043b5021f8480801c067c00b808000b5066e3480bc080018d1df344827a046a5801c80a381800c008001d308004630129490050b215b80024,
  0x8002871d15a08032080033b080058f004c0500a864810c05280807c73000b8c801608008dd7fb750802a1473cc003e6147e00028080033b009f3080362a434400360800d8b002f8880081f592800302c9108000408013d5049140800806fa900022080708d018e948054080014b01dd84801a09617000280800d03664bc0804e272b74008a080009d4eb1f0800c08039bf0020b883c8093058009612ea940028080003b08005db0be3d50066b6c9a0000808038dd0007d08012bcb274000c5899040090083fa99000044818c0196f400a0080281b0679bc800e0800de5016040805a15d1a4004099d35c002c750a8400ac0806e030002ac8036080118d00f390800c08364ab000348802608012b900101c8018084426700003480b4b366b4000c32bab4008208005d5003d98803c634aa00072085d34002066e1bc00281076c401260800c5f0edba08194,
  0x8011a500904c8036081b11f00051880460cafa4002c03623c002a081449d000730802a0803cbf00de2c8006647150004c02155801ee0804f6d011534809019d20400700801c0901875c80a408002ab005404800a080138716902080b408002f5bbdbf8805a09c2940020080b9390011e4804e1fa168001057c618003c02c310001e04971c004ab13740000a08012df12c09c8020080305500080c807c080fc9b0002f4803c0806b93013d7c801a080079d00534881902b53180018080013734ea0883327dd6a4003a08003558df720803e095dac0106020778001a081b6e900008c802a048d100060086ce650001f08010080008b08000c7a49731006e9b950c00820816f9d0006f0803c038aa80012080269b0005f4812808258a30004ac8082b722e0022a40b224002408024170d434480220800035080064d050701006c080009512b178801408003970afa00818a10000a74539b48006,
  0x9b200002469df780004081f7c9000150800608003591401248086093fb83000038806c08000711bb0c080160806e15000324802419b4ec001e039ab00038080282100ac60809c0eca68000408294dd0000608014081b6c700008880060803bf5031b14808a08003df051f9880c01937780120080184d000fb884a208004a9007b9c803c080064d58d934806008ce8f300003c80680801f4b003ca48078842944004c1feec4003c08005bf080060d0056f500840802db5002d24809e082ac9d0001b880460802fb30013ec800e9573a000060800ae7002b84801c0809d310007ec800c080006509d31480de0801feb000d68807e07068c00020cd8e80138080103f02bce88046080b40d00066c80b00245bc00400800f5330d6d4802605abe001360801f970016bc8084080015b0268bc80d809d94b300000c800e026da0007808024c5085210830a10000431e4fec819808121db00033c81e20238480028080099b0017e88032,
  0x8044db010c9c800478b28c003c089cdfd000084801843893c0012080109302cf108026112244002808006854113b4803c30c72c002a08024fb0008e8809e081675d0004ac801608110bd000d208176082ebd10004dc820e72dc38000c0800fb5010440805c0510c800900800fa125de5883220829a0d0000b4802a080444502253081ac117f8800720800565007c9480220802795066ff0803e08007c37dc04480a20812dd50011b0801c0800d3f03e9b8804a083e6a100016480120800c950448608028055ef0000c08789d9000108805a0b379c00500804d8d00b4bc8060065fcc001cb4b64c007a0800751398668804008003c7066018808a516264001e0800c1166a638811a080023303b514869e0800e3b00ee58803408025cf0019508068080026b054400803a080000d45fd74c03c0800c5f00d4dc80c8085e24700016c8082080007f080010104a58100080800779002f30802208000654909ec801e080835d0133508036084f3910000e480c2,
  0x80019900bcf480a40f372404f604ad90003008240010000f0805008016bd010450800c06b668001e080077900572c8010097733700000c804808042f1010a04802cb12b1c000608054f70024b880460800a13004ca4800e51e6200058a917f0002649b6dc0054bdcb2c001e08007e1004280801c0800cb900280880e4080f1ed0052808014affc5800480800c0b0037a8803008611a1000028812c18137000d6382e0c0074080004708000c7056be500160800fd3004c508002080570b00d6b4805e08003550045f0803c08aeb800c8190fd80156ab3254034804836400fc0c7868b00000480c008002f500c5ec80403efb1400ba097e60001e0310d4004252242000c608030a900fd7480600805dd3027474805408058270006b48024335c1c002605cf180100c700c8006608004c70032dc802608982a5000080802408df3510000588042100000b08001018e538d0018,
  0xb408c00034099d98001e0647f40008cb7ab4001608007b50420608024080491902494880aa8b19fc0010ca8e64000e0800aed0015c88036062d74000c080018d03219480304d5574001c080244d060a2c801808013810db7ec804408095b10001ac80120800ad91798f0808e0fe58c006e371f780012ac33ac017208006ad1dee3081d608127b70014b4801271fec000100800c411c5ae080682775d000460800b0300336c83e424c29402120912c8011e0800db7003084800e0704800012ba2464001e0800b65179020804204c8f4001e08066cd005860805ac8799400160800593be1b808066489f8400b608004c10090c88028dab818004408000f10101b0802e0805273000d448036081a93f0006a880603ddd48009819935800160800a9f04a12481820ead780046080035f052d4c801a879208008a0be1fc0088,
  0x6e0ccc001c08f250900003c8018aba6d400420801a21000f008020081426300284080301956e000460803f0b003534802a0800095287280801208bb3c0002769048003a0801931006aa4802a0b9790001a01c144000655a090004208012231ff4b4802a55a8280006019bd40036d39100008a0840cff0000dc815c080489700e4ec802a0803d9100046085d00801c9904e4c0811408010af01025880100802cb70085988012080073722d52c8066080078b02f6e880f80801369006308805208015912eece4802a32106000ec081b9fb0017a8800a081a1a9000894800e0b3ca8004e08558dd000104801c0ea87c00200807e010109dc80120800dc93146e08022ce88cc000c0c67bc00060808c530067988014678770007004143001dc0807e550074c882f20431f4047a080011908004450344a1002ca10498003a08b1d6700003c801208006a3494f10802008173110020308078,
  0x14ea640032080e1350006a0806608007f70027c4810c070ac400148946d4007823730400165f13d800180800bc302bc08801e0ca5b400a88289fc0120080008b059f4cc03e26a080000c081a45300027880363408ac025c082bb401a01fc90c00360d2e6800820801b5500207c803e0801b7f00413880a0096bd8d00001882ba1c27c400ac0800a7b5d213c808c08032d1016a2480100801f4904149c801e0834ea7000168805c092a121000020800c0800eef001648805a46483c001c029a9c000c0801051001a94800e08006bb0b0618800a044fdc003e08904cd000028800c0802f0b0007008082028494002408005ad0028d4809204a7d000601c1c9000820abcfc003065ca3c029a0800de700553882060800ceb00826c81780a3404039e080017b08005ad00a701004008001990800359033d810014080169300a148800c0800fa3002440800c0805cbd006ed8801e,
  0x80221b05b914800e0385780004b5e36000680800ed100365080f60803e7703a924811ea8673805a808c24802461517e4003a08000e308001390179e90048263418001e0841e81000324800808086c3000274801c01babc002601f808002a0822b1f0000dc803628cd98005e08005cb0da58c808408010b10f9024808a12ff600006080aac500a0d4801440f59400901acce4000c0ed1fc00543a6ec4006c080032b080041900ef6d00b20800cb501fb3080260e37bc0034033edc002001f4e4002808004eb080064d0056ad0078073f5c015008003775d3eac805608586990000708018031520078c0800581007a088012080089f2e34cc802a08001851d0fb080b8080029508003a1008a61001e320a9c0056089e465000028804e0801727001c54800408cafc008a080011b1c6b00802608010390219dc802218f4b0004e0800065080059502ad8d004e0800871002d18803c08197bd0000c0801e,
  0x728da0000a08003e5003da4806221bd38000a7c0d6400680800dcd001b5c802ab786f0002808003290a2000801404bef8003a080310902e5248032302b00009c1e414800180a03280042596f2c005a080038f006da0816c2ca5b803c808017951e61a8805e080077912daac807e0297c0000eac34d400043183cc001808001bbd00e9c802a033be8001e044de400f008008ad0a0ecc80bc5f41e40046080028701def8806e08163610002b4800c1328140036084f9c700003880063e03a4000608001b1056e008016082db57000234803e085e0ed000058807203b65c0072187ed0001e905a5c0030586e3401180e3904004a08340d30004d0800a08071ef00048c8006027150000c08831af0000a8805a0808c8900075c800608009eb239c88803808007db0216b88006d49e64007290e01800220a833c0048,
  0x8009fd00e8b080320801b9d0020b4803a08006fd1b451880d2080c1e10051548012083f6fd000270807a08083e70017fc800c45152c000c03025c00a8082dbc004608f5411000030801a2fbd5c00d22778c800100801b23003588804e2fc37c007808039b30038c4801e02d030004e085b26d00029480780802bfd0008ac808a087b959000090803c08b59610000188060102ac800060b7ffc000e0d0f30001c23239800080caaa8000c0804ded005d50803404c63800680801db3000cb880165308a4010e0802383083c7081bc02f8380134019f9004c002397000380801349015940807606359400080800f17683594800a165d500014052468002808024d9019cf880021f6444000c080acaf00194c800a08026dd002dd8810408000c70800337014901000408ab953000018801ab35964003a024930002608001df04e19c808a412bb00048,
  0x8663800780281f8000408014cb007680801e080980b00096c802608067310007a8800a05409c001e080071f023b68802cca9690004c23b06800180e5548009e080862f0120bc81ea0802ce1002f2880141d10b0001e08009850fd2ec80a80800a6f05e4d4807008568eb000054849e081f03d0002b8807e080729b00df5c8018080101f035f7c80600807d090004ec80480802b3f006444816804ad240008080008997ff54805e0803509009b70801a080bd35005b54801808003df007e3480060e966000549400a8006480df3000420800ae70e946c804408072cb00155c818a551f7000420800f5b31d55c800e0800d0f001750802a08009f7001e04804243cd08000a926bd400084b205c00420808a6d0033b0800a0800a93040bfc802610001014be350800608014e7001c6c80cc0a0da4010c06f75c00d401e37401980813dcf002d14837806debc0022080786d008028803c,
  0x608c18016605d6fc007e0800655050430803208001a307af5c8010068b1400180a7dcc000e080214f0210a0805a0805323000f44804628476001467effac0024080327701d7f4807c07292402d8080062b017a44803012db1c00cca1257401c8080329f01fa2c800a1146a8002a080adff000714806c02709c001e0800065080047f08c46100200807a65008120807ea7fe1c002809881e500002480180e270400080d474c002a0f7ac000a008006a302b080800c09f91800a80894f73000048817a547e3c0080d75e1c008e0e1ca800e008086f50006c8805408004250363208018080044902dad0807605957402340d803c0078317604004a0800683134eb8800a08002e701038c803e08006113ec3a8807c08011ef0826508056cc1b04001c1f09a400c208000b304b80880160801247262f74813a1bd22801b008006fb03b4988198,
  0x8002690ff618807208e185f00002480ea0800b23002f408090081b4f1000120801e0494dc00fc08400570000cc8006080004908000c5081ba100020800aed04a5e4804c080028701500c8038024ba4001209cd70004c0c8f58019a38ab8400061088c8007858830800b218077400b008005d1231cbc8024080315d0035bc827c0425a4002a0e3470001608011e70021e4800e080328d06968882ca036e2400ee080494502212880082e16f80040080dfab0006488060286a580068080566b025d08803408200f5000570802408000bf02c808800c037d10002003c7f000543c2d3800a21c2d84001c080097701311c800608062dd00db0080b008000890fb8608058080017b080026b0a5f31018608004ff008ba4834a100001dcf8c3080520800a97002a848008080362302bd54800c083ce1700007c802a214ab000060817f40016080082703613880c608033cb02969480788cb7340122,
  0x1bf9400400927cc0026c77f30003a72f024001e0b130000020802e01044e84804e08002230195a0800a803964009007fb6c005406729c0020080215f001acc802208d00000140cc388002e046e24000808030fd0490c4807e08001b7020cf080180800cc7045440803408021af0542b8802692116c001608005f37bc5a08044080144501166880460a1a72900000c816e01c3b0035c0802e3f00e8e88450084581d000098801055c458005608001750d8874803c080226701d81c800c0808c4700088c801208005fb2012788004291870002c03cf9800ca0cc81c005a08000e5012ed0807ad0166c002e08000fb02cee0800e0800b6f00f694802e0800fb35c0178809c02c67000180800337008c408036466b54003c0800dc90021cc80d84b5f340020080018d0f588483ea160cb8001698543400600410dc00500800293009efc800a,
  0x800161405d98801e080424302cbbc80922944d8006408000a3216f6080020803533001b0480060aacf000180a5d60000c080348101da08803c4d33f0005a08008bfabdea4811209138af000018802cbfb52001540974a4f00001881560b63c4050a080af2b0002e880302174e800b608064c7006fbc805a16f1d8001010bfa8002651eda4003c040e0400060318e8006a0802e3300936c80480800fd100b3f480440800cf100a064801eb4bfe00022080022d0a2b648036080ece90001b080140f3c58001631b6cc0032083c0170006b8801e082a7f30000dc801808003fd158d14806a0a8d68002c08077b30114208006080026b00c8148072075d90008aad993c003a02c62800fc080101f09f9308008080bcd500046080301bc58000283a50f00266081865900244480583c79a4000e08193970000f880420801933000bcc868e0807883010db8803e,
  0x80266f003cb0814208027b3006d7481a408003970a503c81d036c88400060826a230002a88004080021d168db0802c080229d0022a8800c037820008208552f500003c800e08001a5013a80802203a9ec003e02e540001e0e1b54008e08004c76490688168038c88004208027190e03348006080130d0dd3e88044c80480009452627801b203abd400062911e8003a08005cf008e74805c04a07400720808ad100d4d8804208013af005c44801609106800d4080003d065080805e047e5c01947a06b400660821103000fd0809c08018fd0113c8823427e4b001fc08021e5038508803801a6680010a67b680012080bd95009ffc8012080b1310001e0806c2530f80024080179b021cc082188fa110000c03a97801b4d4a39000240805093034bd8804a0da2f4001026769c00ae080001f5f3f8880185ba41800a8080033d6a06f88018,
  0x2e4274002c08004c1003d94803c0802fd103f1ac80de0801e13001c58801c05e860005c020b18009a080898100552c803c080113900a50c80840800a8b030ffc800e080512501211880880800af35da638800c0800d8717bb908002024884000a08a8bed00001880302b672800780800551025cf880080638f8003c0800c7706d240810e08000950226b48018ca544c00f41c1c6400fc08037a901abbc802612599802dccb5b100072088b1f30000a48094080059304bc0c803208095bd000e208012080067900f5b480b208100fd000108801808001b1061818804e083aeef00047480021371e800a20801145001b2c80be080a10f00e658803808025e10200f8846e0800d7935831c80040803f5900e46c80720516f0000c080624100085880260800d3d002434800a08de0110000488006080f44b00020480180e451c0020080396b0005e4800a08007b508f23880060800053080072702aa45003e080013d08002830419c1006a08056ad0003b4806e,
  0xad5f0400480800ad9003494817e087e1a900009080080803463079d60800a08097370004ec80020803acd00fc68800a08032cb004194801e2a313800381a798800520800ae5023ba480480474e40048080009d080025f04b81d01460821d150002a88738080cb090003088018080346d022a688028c23628005a8b4c34003209fef000600744d000fc0805d1900ab68809002e228001c080042d00b7608002020ccc0022081d2d90000d8803c080b71d0002a0802c0c624800342465a0000ed9186c001008000e5d9028480367d1dc8001e080085d4678a480060800617003990804e082367d0009848020d6e184002808037f100f2ac801e08017230114a88018080b91d000498804801ebb80078037ed8001e080019100b784814408051a1036d14808c6ba21403d00801433003e9482060805ad30015d08072052de40064020424001206b1c00036080f4af0002c48018,
  0x2475180078065f28006604806c00b608004ff5cbae080340815a990004c880b411fd3001b8241a2001b408bc36f000078818e4428f4023e0852e3d000060800208017a5045a1c800a080c14900448880600806c8f001068808c080015102ee50804614cf1c002c048154001201b66800342dc00000540aee58002008007b5044a988078080060d3bfd58805805941800360d584c00620807d8f0003e8800408016b50123c0803008053fb001e60801206d77c00204811e400be08001fd0800377031e0100e407690800980807af90007b880ee08027d10c7ac4814a0dd388000e08b58a70000ac8012021dd80046080c51b0011648026bbaf80000a0806901000744808c122e9c052c62238c00c80c1e18100000480220800ffb000df8808c608e30002e0802383004dc4805610000174b5c08805402bae0000a1000043080008b090fe5003c080ef9500132c802c,
  0x26e80800cc032810008e01ffa400120809c7f001ad080960801d99000fcc823008095750019248504080107906332c8076080007137df708018081e2410007e080063def3c000c2ed42400149ddbb4006408b7ac0008080103d00abf48046080024b62ccd0806854bce000460800a1f2f525480360800ce5004bd88014059fc0007208007cf002bf4800a0b91a8002a0800a210043ec8036082e9b500079880b408008e972b3a080020902e4b0000148016080138714787080420800469050f9480320806c19000db880a008003a101d74880de080003b3e94b4819a0fa1180454080dbeb002bb080060806f2f004644801e01ff38004a621b5c0034085dc970001a48206080011919e7a0801e0e9f3c0028080215900c5dc8014119dac000c6036dc000a08000f10e8f808014031858005e06e124000e27578000100800067028c20c04408013191bd29880461596240042,
  0x3556c40064021b4c0014080c4f70008fc807201ba88006c1b2c60005a0cda4610000048460d1e62c00c00800dc700144c81b8035d3400222bce180126080049d07167c80fc0803623010764800611ce98000e0800b3f425b84802e08002d7060bd0803242610c001e0afcd0003c3a5ef800120800f0b0024ec809c10900c005808003f101ad5480329bbe880088080edc50003d8803e080018d019d5c800408000a30553ec801a01a86000a06f37e0009e34393406f6081b3ad000118801e080005305218480360800f6b003170802e086498500003c805a02e2c000300800029080007f090a210018023bb0002a080028d010ca480121ff2a8000c08007730850e08006080035b0734c4804a100000dcd90008058080022d01a2b08012d0c08c003002ed3400680208ac00880802d43048e648036080095906be80802008019311118c080c60f40640066,
  0x803af3005e188048506e4800760a0200f00000c80b00807e6b00182c803602614000e80eac30005039f910018a080bd8b00071481a0081396f00021482b0080035b08008270058bd000c0801f7500a704801208000ad080014b02d8a1000808029e901da1080301ec1f0004802152000180aba7000240243380018b01e08007e3b9d2c0022309e88003602ff4c0006082dc31000180807208206f300014481a64f08d0000a1041cc002a12b1a803f03ee60800360800c6d01038c808008003df0ae184801e080060d0d7360801e12c3f4001208003a9005500804001d58001c2080149f00401481fe08010c900210080e40800355080072700763900261d4d04004608003a1069960800809f9afb00001080160808a6d000ec4800e0db9580042042dc4007205ae20003c0a63f4b000008803a0801a8900186c80080243740078080004f033af480760800175080020b013879003e,
  0x8006df12e000803a08003b3009ccc804808000b30800137021a2d003e0826aa3000e80800628fd5c001c2ea9c400061c365000e6025ad4002450521c0072080bbb10014f8807c0800c5f002340805408004a908004e10045a9009e0800649a5e27c81e008087cb012c148370080935500585c803c080191b0057e480120800097080009d899fa1001e083f0eb0000cc800e08005e70442b88046093e15500000c80a8020e2c0072080268f00979880180cd63800060830340026081cfdf000080800c23f8d801d407654001b605fec400d20800869002210801c0828f430000d8801808057e502c5c880322fd4e400103fd74c000c04052400661f7d6000420835f9500006c800210b96800521ef8f4000208004d50039b080540801867007b388064080006b080011503e041003c37a9e800e6026e54001622ddf000500c80500046050b2c01b008019330078fc802a0269100134,
  0x8721e7000084819208000c50800167013dd100a231f1340066abb8e0001409ac58003cb2cc400064080568d00373881080800ddb03fb5880d20800e590f546c800e0472b8001601d61c00800800337014374803c614f8c002403d744005e026b8000560800d0301e79c80280801c3d08976c8098aa484400b407b124008208002b303b448807208018d1021dec80860b4d7800d230a70c006608005510300e8850808083ed0001f8801a10007cf002704802808277c0012d4d09000020806f11002bb480183cacc4000c08003df04e3f48012323f6000040800c83014b9880b008064f70002988024699670002e06a3ec001e034d280072128cf400b408243f70000e48072080748900892880060801d390ae354801a080003d0785c8800a41e34400d2080036d07413081764f58540042080166d1754808078054a10002808004eb0594c08020,
  0x813c7f000978800e01ceec001c08085cd0005648030151b9c003c0af374001e027e40002c08084cd000838801208033a301025c8016080050b086b3880bc08553f90000a0806c081a02d0021b882040e42c0028e0964640004080006b5cee6c801405903c00169e8038007203989400420604200032080385700604c803a771f1801740c3a2002a8919550008a0879dd700010c801c4071e4001e047298001e0c08640098449534002e0800a8b06cd80807e0806cc700de9c802c0ac994001808060ad000314818608026590008508096086b06900005c803019ac44005e3b5ae8003008027c101aa48802a12c0fc006c08b3d41000054805a091db800420805fb3006bc4810e0801931004ed881642a9b0000f67197c400220800d2b006e10804e080029500a92c801a4630000040080013d00ee80805a218754009c,
  0x6cfdf000060800c0700c55c8036241e38004c08000a303e880802627f83c001008058a3002514800e0eaec800482692b8034808026d501ed188120072158004602624403980806fbb005ac48034044dfc001e673b7800b008003d7041ac880285502a800720805f270031d480e40801459000bdc801208090e900b928808c0855b050000a0802232a2ac001a25fdc800400f41b8003008004eb146d78805a10c26c0060080033b0fec4c8014025fac002a03b0d80012080264b009d04800401ce54007e08006cd00bbb0802c0800a67441aa880ac08001af08005ab015d81032a08003c701de7480926c59a800043000003690e00c01a48e9b40016158460001a08003df0084f48016083f400008059b1000400c9e1000027c055c002808000470800095156aa500ce08000f1080011503fac100b208013d9000c3c8122080009702967882f20803a13033bdc8006,
  0x2d15c00092045b8c009a08002c508c4a882ba082044d00142c806608007c3042c0880880800a21128fb880504ca9c8000c0477e00010035dc000320288740040052aac0002086f6eb00008880fa080024b2307fc803c2b010400d8080144d0010a481b63b3b5001a65c35b4006c0808fb700bac48016080279d000780800e0bbe14002208001f3b26020800c080b8c7002e6880c8080085100408880900d7a9800be02a8ac008608112b1001870803608029f3008b94806a5e1a30002c080113906fcb880a803eaf8008e08000df0800119015805028208008f5102af8809e0801bc50011ec80100249fc00144b5914002e0801a6b009b58815c08000e90800101046a11001ec61944035a080374500294081860c02c4000c08025ab00eae4800803f7dc0004491b44001a0800ac1500410801c0804d9500bc888078080006128678880200804aed036c6880305863d8003c,
  0x800ceb001648800a0800455027a5c80023b1eb0002a1647bc001c0800dff1bd35c801825482c005a02f7c000420396fc002c72f76c009a080003b0417f0800ec7769c004e080bbdb0052a8804809bb5800fc08061b500563083061541e403cc0800e950098bc811a2e61d800160e403c004e08021f10aadf080023a43840004595b8400d82077d4004408657e900002c808e5ff01000600674d00012080217d003f548048081cf01001644804a08003e500af88800408001a50fdc20801e90e6f400063675d8002c365fc000162ac3e4003c0b0cac01940803a63000494810c03360c025a025a480078080487902d29880a00801697014658800e341af400460800277029cd08054291138008a080096b00f744801208afedf000030800608002e30800481010b25001aa78910004e12ced4005e0854d8d0000a8800c,
  0x73b8f4001209f240001408065c5003a48800a024d7400122b3260000c080141b00aa288014c3fbe0004008007e12200e080080325d000101aded000980827e95000140804008049e502d6c080e408255130001c8810e080d7db00078c80440802a8b006f7c81e4026574004a4c1578013061c90801d4d06dd0001493ef6800180884a6d000038822e25ca5c00a8083be4003608003b919c400811801a49000080217c000300801c8b025c60803a080010f080028101241500660800427004560800864655000040800b03095958802608079b70002448096083ffb5000370801c01cb1800660654b400e608013c321a3408154080029505674880cc083e80044a0801cb507d01c80ba080017508007d300bfe9011408008e906db30805008002dd01ef10801824178000167052c4004e0383b800c024d6c800a20801039001a1c80244353cc0032,
  0x80150b09dbe88016020b2c00b40803dc1000c54801e08002d709a758803088cdb800300801d39004b4880500800e71189538803408001b12e158080cc081683d0000d88018080c5fb000498863c08021af0ae3c083d4019d3800300adff80076115a1c0030080326b0039fc80140808e01000664801001fcbc00060a2eb8000206e15c00661d0698001c89487000020801a0306490c800645088000340800025207ca88006080302908e50c807a0805411000a28800a01b4a4000c081cb8b0000cc8008080010110403c802a08041f3000458808e080082700348c80ec080008904c57c801c05ada4005660b510002808001df0169208042080011900da34800e06254001f86474b004b008000e5015d3082f80800aa9359b8080680801f7b002db0800a1d53a4001e0806c2b000720801e0805a7700033c805c033ba400120a5038008e0802d070063fc800e0803335015e3080d6,
  0x164e680006080059504953c80cc2ba2740012050cd0002a282144005ac3439800f608014212077bc80140554cc061808006ad008984808e07ba98002008041bd0027f880be0800377080050b00b01d0014019ffc00280a2ebb300000c800c080048b09099c800608000a70800223063c9100780808fef000d2080023d76b400f6080180724eb10802aa22b3c001e679ee00016062ed4004e0a6518005a2a3e4c001408018c708cfb480580800f53069234801a0816a9f000268803a08dce400426a60e0009008001b700cf00802008081df004cc0802e080135d0478ec805c0304cc002a0867f33000098887a866c640014080637d0143bc80108273dc000837b1f400060800c890202008010080059f00762080142bb308001208020c500194c808e080062300d9f8804e0a0753b00000c8006080009d2ca090804a0802d9d035f7480de08044ab001180808201dc7c0032,
  0x5740c000c0f44fc004e1d496800646135c00036047c040012080066500e5b0808c079798000a080166d001d4c80120292e00056080107b3466b48028080026908002bd02f845001211e440005c0ab2080030037d18004208032cf005df4801e28fe5800486514b8003a2372ac001808b26f300008480f2080463d040270807e0804a8700544c82d00fe614051c08002bd99937480160800565003ed0808003ce50000c2ce5e8007625076400a2080076d16c7b880140bf4a0004e0805a29001dcc80101a049c00125f9580001e0801aab065a9c8102080110b00a1408030080335b0083a08036023f0400380afc040010080f93100110480069409f8000e0c10f17000004804608068ef008c10801497b118002e08002a50ad21480d2080036d066af8803008008f9005a48802a08000ad0474b480900401f4001813bf840036,
  0x800125080025702db590050080023302c7088082080332f00114c80080812649002b6c80521b5a900006080085f004a4c808ca0303400641582a40012080276d019fe0830201ae04065444332c006a156ba000260801279000d7c800a128dc0004e08001cd0807b480020800f3100eea080342871d80056080036d1628bc8076080011503966080140800f4f05b258807208285f70000c48010080025711eddc800c0801e8f0c38ac8020019de4005a08451800be0e5d3400303523d4004e6411f000246fd668006e72cd1c00180d1f5c003c0a09cc00720805261016ac080580802cb3024630800207a9e4030c0860e83000284800a080ca7500132086c05f08200036049e3c001408bef400540517540016a63a88001868bc98000608014bd00936c800e75f460001286014c001c08005030087b480120d9e600032,
  0x8023e300f228803e0808da700031c80a6080a59d004b008072c2550c0018096e05500000c809017b05c003e0800b3fa6e31080ee080629f003fb485d0081e8d5000b04800898381c000a0800053080010107d4f10036395784005c53dadc003c2489ec00120800737005890802e080411104562480d82b002c0044080022308005cb008b05001e36bda0001e07aa64004c08d484f000024804a08009eb0052e8801e02177c00160800b03005610809208023590579f48036061ac0000608063eb006be480822424300008043220003408000970800175027fd9002040f198004608269b100051c8024080971500048c80c8022234031808001910800209034b3501c2385d6000cc08016af000d1881800504c8001601f5cc00b69d9970000a080183503b8ec80f02299ec0002080052f032368803c04ffc000a0080009d08003ad060301000e281524000454cf3c00126922380018,
  0x800eef02cd08807c080148d00369080c808005cb006da0800602d6f4007257671001c2022ce4034602f6a000060800977002214801a083fe410003a080c41fbeb8002c0804e79000440812008018b900ff80800c0803745003d48805820bfc8001a0814d7100016c8022080006108006410402c1003005a5a0002a080f961001d048024080006518f2ac80360800529c00ca8808c05a7c0014a703d5400e2080000d2ff718801a080675b00397c807e080044f240068805a0803085028564800a080013d08002390beb910096085a10300012c812c080032b02ad8c808a0883df50000a8805071871800cc0714a002a0084f93f0002608088081fae9000690801e44fc64006c080059f003f24800e080aee30004a0804638b59c004e0e6e38000c083283d000420802408006a100a0f8808c08078fb00058080a203ed8c003608052930007f0802208025d90320ac806608002d703624080aa080095500e36c800408010910b8764804e,
  0x8003a1022d048042080065b019458801a0800b2d00365c8022080990d00051080142fbee8001e08035c3003cec80ea08011d70030688058081a07b00034882a00348a8004427d300002a630b44000c624b74002402f0bc008a082f4dd000068800c08001a308002770487610022216c9c001a105c98001639cce400120800e2f243ee880660814e67000b3480500d65a40012080204d000a288030080346905b0e880285b97e80018080040709df98801a080033b0347bc8078080157d004acc82d6083ab8500012880240812deb0018b0800a080019904499480b6081a3000a8080011b023000800a32b46400c6080094f7b0ae081c41e552801de097646500000c801e0800dab0496e080600803eff003120801411e898000608003ad05012c8004081ff1b00156c804e01a9e800301d530800a404ce200010080006708000b31c27810026026234002a08057a900302080280808e15002a308014,
  0x1b2b800024030b8800120800a8b009cfc803c0800b890b4144800e080e749002680801003e6a00072447a740006080220300b550802a080013904d454805425050c01520804ad5000d30837214f74c022008007270e148c8054081a64b00165c803e08091bd00b5a8800a08043f1000414801216a5b000567c13bc0028067b3c000c251cdc0098373334003a07ef18001408343b7000410800a47ac0c000c080030100a50c801e080035900a968806c0800b510fe970802c080c89500026880100800bb90143e880a408003d1014a70809403b148008a8edd8400ea08004fddc2ea0805621ce74000a080064d2effe0802c03f7a80012080065300fa6c806cc5c1dc01a808037c90132b4803005735400aa4e30f800ca0a1af3300000c801853c00405960802467001438801008001a36d6338803092665800800801307004bc8800c0805d67013e40800a,
  0x8bafc1000014800408011590017f4801a0800089066800801c0802ee702b2d880020801ad5002e7c806403519c0012080106900604880a408039cd032710803405d438007242f1a40036be5558001208039e503a4948012046650001409092800063d414c00300800083080011510715d019098c364030008021a1009aec80660819eb30010b08014080056569e0188052080044900abb4804208006f118f9c08086024b7401c008022871289ac81220800aab0107f081c00800a9f001ef0801805c040001408044f901b4e880100272b8000e0801db700d8ac8022080d181001e188020081dae9000398805a080586f003c8c800c08000e3034dcc807602ca600008080363b05baf08060080930b000250812c1204e800f6069e9c01da08015670032a880a8779888006406dbc000120804be901845c8008080445100565c80060800e7100298081445869b800f60801ec700178c802e080cc89001d108018,
  0x8333950001a8806008ade6d00008880160800a850105cc811a0801ac9000be8803008509db00016880320801c33009fec804e0a707800ae0803121006ae480660651b0003c080003b0db2c8800a0cd9d40054080008908004b101cb6d0020361424003002fd2c0658081b9f700062480060e3be00020ba7a20003a0442d4002c771d7c000c08010e70263fc8202080048b00d938801808185530003a880307839a80008080e1d1006e48803c081716d0000e0800c375ed800943e1ea000ea80f7fc00200823f770000ac806c0800f0700356c801208158c3000b908028080032b0af500801808000a708000e9036b71000608047710341348078716394000c083b2c3000114815e089a2a30001008318020c50001808027b30015a084f808000df1635508084041a68000a4e072c002003bd4c002808005f384584480622b30c00042a1e24c001e030380005208166190004ec8050,
  0x8006cd0027e4804208006c5010ab8805a08125d70005dc802a0b68e000064207440042080134918e970805a06e91c00620a2ff2500000880520816f6f00017480680800b03010264804008d72c700002480420470a0002a080295d00c9cc803c080013904446c8336143fb803024924ac002e080183b00b98880020801e01001fcc80180850029000044802408116a5002224802201990800421000067160ddc80d2080036d00d020811607f8bc00421e2ff0000a037e0c006c1a5aac006608009551cf758803808004a300f93880660805fb300d054803008176cb0009c4817e0805ca70298e081740898f80018080024102a4f880140803805004ca080ae080044300ad148052d4202002d60806713021bc4806e08013af003ea88058080077908e2488032080363701cc1c80a0081d93f0000e4800e113608003c0800a6306a790805a08001bb2222cc803a5cd618000207dc7400280801237000ccc806e,
  0x475444001c08ffc4000602a1e001dc081fc630000988112080312d000a2c807202f2e000ce0d55cc025008165f7001af4804a080035b01e970802808241930000c0807808032590032708152080cf6d00032c80c608010a314ea6081180800595080061700339101042b2e38000a0811f39000744804e1abd58001ab08fdc003c31297c002401fdec00662adee8004c157da0000c589a58001e0800a9305600480440800e1700b31481320801069001be0842c080e275005d58800a081b2f3000204806608003730121c8803208031090142c480a6080035b0053e8811602bf3c000a0801a8900154880140800c319c8090807c080206505bf0880740800b11009df080de090ca4007008b3d4005a080002b057ea08002080fcb500016480400803f79000ad4805047f72c00fc0992b0b00001480186345940006080130d00c3288016080a11b00d6a4802a0801a0301d5c8804208000bf080075701557d00cc,
  0x1a0444006c081e4db00118c80dc08001bb01233c802608001250fd160801c214398002a08004190a698c80720800593025d1080500801efd01cd50805808000a31d36a0802008002dd0d7660801c08002f90d9758806e080735b00e684808a02357800580801591000b5880187a395800120800955038a54801e033888002a0805243015b34800c080b66f0036548024080b173000564803208001eb2a7f6080b408031c30044488064080003d08000f17169710230085525b00005083487ffe4001e0174080002a0569cc0024641e6c00160214f8000c08000ef4eb7608048080144d030810800608004a3005c1c80300e29440018080b0e90002ac807e08052c90020e88060022cc800380802aeb0448b88210580538006009e6f80004074b20001e08cb8c00541a0f4c003e08007512492008064080d117003dc8804a0c05b71000004800408014e302e1dc800613a13000240afbd80032,
  0x802d710012b8804802c3f800b40830c830001408046081744f000a14800e0808f15006128806c02474000060800c9d001e448016034c380030097be5b000018802a03ab9c0008082545100043c801608010930e4a988054080014b02a150801a1acd2c01da08003df006278800a40278c005a080010735ed40804408002590a218880820a8b7c01c208872ff00003085b2577a4c008a08063c5012af880900801607039fd8804408001f70e1550800a50867400306a5bf400140830d4300011c808e02bae800800ed478000a0a061400320927d35000020805202798400b60d6df0002417d95800063b6d04001e080467b0004c0804e0800f25012814800a9817b000380809319000ca080540808621007c18800602908c00ba4ed138006008028f70016a880e80a80d8006e0800347006ee4807e0a057cb00001080a054507000aa0809c2300d9ac8420,
  0x802e3900d4c4800e08003fd007010800a034944000e080d559000200803a8f972400140d1f9c005e0800185064e48802611f7bc000c080399b00affc80180802e3308dc7c802e081ff0d0000a8801e08001cd00f09c8186020e5000380800047080074506040100340aa718002a086cc170001d480184d5f8c00842bd5a4001210000493df308866ea6547c013603312000a8080ba410008d080560802bcd00d414801808067ab0130548016080035b342978801801a4a800b608000650771dc807608024dd07f8c08020b09c80008203d374004a98fe2800541ed1c0001070a8200024081c739000348802052a6080030490a4800160800cf10179f48096080004f9f2be0801205661c00a408003550f181c816c026f1c008401a16c003e08008ef00342881d20926dc03ea08002b30299a0802a0800e3500b4e480140805fc500126480120800065118f0080e4,
  0x37b48000c10000253b8da0800e0831cc900013c807eaacdc8000a08017a5012f0c800c080062f03c66c8006159330005a080098f022b54805604d0500010080048b0069f0800e0b0a6400781d777c00dc3947c40242080030505b498801c3772b000b40872185000168809e0804831003eec801808022db08f08c813c02f5ec00500e6f84000a0c23700002080019145860c800a0805db9020238810e0803d3700120c8428027034000a08009c7001e18802c080085f001f60802e020b44001a04ac90005a09c0a400160808945000930801408041bf02c66880065fbcc400520803413005988801208087cb00044480368d6a98002a080015d08003e500c1a500140804483009bd480a60801b4103c3c0806209f5e401b4080042d0051fc80540435b401d0080a49b00133482260801ea100240081c4080a7ed0002d8828e080085d007f3c802e080017f00bd00805476a5380006,
  0x806ae700079c80241412bc002e080079f019050801e150aa4007825b9e402b48548540280080294700062480023d9dd8002808137e70000d8801e081ea6f00063c807e0803fdd00069080022a18c4000c092d74500001c80120966583000010802408e62800f6080134f06740c824483b35c00300801951000e34800c06adac00240800347005c94819868e074002a0804283018e708086206fec000a08296870003908044085424d00003880062b526c0052080121d0c6c78800201eb0c00a21108900018080243d00a4c0803c16d6f800deafb5cc00e808009710052a48030080001f3505d4835c6637e400ea08039a704e490800aa58604000e0800a7f002f20800408023b10007388080087b6b30000c88058a90bd800180492a800564bafcc001e5230d000240802f41003c98806008172bb000938806408003fd027600847c0507c80028,
  0x80011b40e20480c608038a70004b08026080048106bd44821408b8a5f0000b481ce928680000608008e105667c802c085cff5000034803c5aab440012080004308000538f1381000407bb28006004189800500827dff000758803a0803d9701b9fc804a0800623035e10801c080011b4330c8c03e08194e300010c81ea08004ff026bf880421bd50c0434044d74001c080745d0001ec80440800e4b528a64800c0cc74c0010d6c26c001a26e6d000040800257020bc8800208010e715d3e480a81f294c01daca2fe001981667f0000a08006cd286e3c804e0800be100138080487aa7b000de0264b40012080028d04ffb0800c04876800b008020a10018e8802e13e6fc001e0d29000012080026b11a804807e080682d0008a08302098734000c080079d03e1ac805e08011d1026e988030080107306f7688020080fe2f002c98804675978c00080cd4a4007e0800a81004210801e,
  0x8051f70006a8802a08005fb0222848030c03084003e2203e8002e0819fd5000dd480327555a800640805e270133808018087750003203c1fc00762ef50000200803a2b043540832a080023b00b49480640970e3300000c803c10d8d400420803c53017ef8802a0e091c003202b6d0009602db0c008a08000471b93b0804665c5d4011042cfdc019c080015d03c93c81760801367000d60806603ea94000c092b54500001c81ae2962e0001208015d7005a3c801408020c30174948016080b45b0001f880800980e7b00002880040802ce90337e0800650ea4c000208001e708002e3037511005808007c90790e0800c0c3eb800380e6df8007c080092b110820801a353c6c012408133bb002814808c08003970041b480ea4590f8032408010792a32b080040805f630072488012ad3a54007808004bd00bcac8050028d5c005a08002dd00d840801c04e5280036,
  0x80009d9bd990800603902400ae080229f000828801a091092100001c8006084e68002830748800300800d2101a6e8800286a7cc0012825290003c01d278002e08006bb004c8c805a091bf090000188050d0c2e801e00823a59000248812001e7b8025e8786140010133fd4001e15f75000180d8660003c0800c11070c6880380810cb7000388804c0801cb50259e0802a93dee40048081b64f0002348060080014b5d5304803c26828400d20805747009060800e080e171000284801001c0d40012119c40003e08014bd00d444803008034130006c4801808022a3000914806008026ad024a3c80be0b3dd80146062f3c014808000470f3ec4802608006bb012610805a08009496abae482080800abd022ac481ac0242ec016008041e702439c8170137744005218abf0000205ead40012088051f000028806608020ef039944806c0200e40016,
  0x3f738400302856940022034e6000060800fd903fbac803e020a0800340845449000270800202af3400302421d40042080042d0cad38801608083d700119480c8080002b0ab11c800a08028d90512e8803e200f3c00ba7f5b6800420800e57001094800408c22c0014153d34002a01f7c0003008fd25300002081d808007793fa6b0818e05af1c017e0800ab504c8d881a608dc91900002c811a080080f1579d88006103d6c003c0806fbf016a6c805a882b60001e0818e2100035c805a084b65b00005080343eb75800140322a000c6c3efec009a08000950ecbe0808080f6e000be0a0b3c002a163650000ea09d84000abf6ca0001a080741b004a5c800a08392090000a8808a08001f30a7eec803c08007c90049a4803c034b2400fc080038b00894c81d4ac0e9c00e608009a321d7c88094984cc0033e08002f900f1cc803a,
  0x8000c7080033d01515901da02aadc004208001bb13d530800408000590470588030b9b87800127a10fc000c080094f049ddc803c01e864000c080076daa78f4800e08007f7025220800443ff38001e04271400b00800871bb9d84846608003ad0b9fd0806008001fd4744b0802c5a941800889ec7a80002081e2c900023c807e022e5800cc08009f7016a50808e080028daea9ec809e04901800760822895000ce480680368cc008808009431c7514800c2ae1fc01280801aa70efc0c803603f62800060800ab5001d3c8016039e40003c0309a8002a083e05f000054801a0801231032e40801608018c7083e148036045978001a093c64b00001480040802c2f0028d4809208004eb00327882ec08012470141f0819208007270af71c810e108ab0044408005090069d8807e2a8d5400180761ac0020381e8c000606185000160802b310048fc800833f11c0078,
  0x92ed800225b947c0002080549d014410802a0819c3900082c80060809acf001b5080540801a4d0172a8807016da4800e4080029317d6c0821e0e8fcc00be01c0c801202780280132080224f000d44845808001c903131c801817f2cc00549c722c002208029e3000a6880420800bdd0149ac803201c870000408001fd06b9588014080006102c000805208022670c3e04803691089000020809d310009ec800c0837d6300014c80240805579002e848040511494004441f97400fa1d187001380e4ae000de08000e5035b148018c24f5400860a0b7d1000008804e08009a3015fa4808a08005ab0459b880b883545800d208000b309677480440802bf300088480720802a1300ac288064b2b7b0006202b85c007e08000c50249108016080d5970007bc80f8b3fddc005a4e29e001da069eb400d203fe9800f6084718900019c80640802afb009ec480b6,
  0x1d94001b808001a308001c100b531003a080005920cfac8012daaa98004e08043a50013bc80361cc890001408009e31659e8801c08060e90002d080320807e7901264c801c0800aed48e54480060535c8004e09d824000808016b50f887c8072080b5df002ae8804608009a908a9b4802408010c13a2f3c8020082f4d70009d4802a080179b00499080880800955036f60805401c6c800260806c05001534800a080169f0058f8800624386400e01637ec00066ca3c001500351e007cc08047bf0018d8802008005175c42f8804e082349d000514805e1dd450005408171e5000108801808024df0802388008032fc800040800da3040500801e0848c400182a6e64002408001990800301017575003244664800280b76a8004a26017c0052080060d2111a08002080e99500055480460800757049b9080320815aeb00013c800a85a8f800c81de7a800160861aa100008480260800449484030800c,
  0x96cfb80012582b74000a1079a0003e0800d4f00416c8022080015d1871a0800208410ab000154803c08201710006f48016081db090000d880240802395000ab08038080167504a6c0800617a304003a0800071046ec080321a8b5c00d2080d4330004288046100bcc002a0807f4300034880e606566c0238081566100024c802a0800db7006c488048090ec2900004880202799e8006c0814aa9000b2080a62e19ac007e0806fd701cab880260bcf45d00000480121ae988003c085b10009a0801dd7060e1c803249d1680208080186701d14880388ebd18002808002e7a8ee68802a72b2d40024080359b01cc748036080062b06b1008026080f4c300094c80d2080da05004c9081380480e0031808018e51986d082c40800ab502c9a880840af420001c10c1b8000608028070293f48024030b7c00605a2724001e0800301027a388098027928002a07769c000a,
  0x5e11c0001aa0a10400580802e2d004b6c826408083ed00218481020800ab53c00908018080018d9ea360806206e80c005208001a3024288801e04da9c007e080fd6700054080540a6e48001a08039eb012a64802a0800edb011d50805a080e6210022c4806c9c068c0036923c780076085051500003c803008001150a7acc83fe08019c704d710803408064ab0003a8803274e27c000c0800d2d01d0cc80240803401002a94804e624b7800040800257009480801a08018c703719c808808031ff00072c80441f980400420804fcf009fd0806a0b34cc00aa080092f002578809608002b3009914804c0841ca100003c8026ab8c78009c2516c002f404b1180046080001f2aea5480360a1ee00018080bc99005c708006022194003c080636d00528c802439d9ec0084189fe4002408007db0099e4800609281eb00001880600acb4800182bb70800960e57c4046a,
  0x5873400380804717005b1c82f4082174500008c83460d36e0014a081c89100086480740d28ec0004926ff400d87b585c00060801445004ce080021a90d40012081426100075880460800f3143ad3c8018080003508000c51168ed008c027fbc00e401c15c004e080205f160a80802a045a640058042324003c9121d4000e08001150211b8802e080116f1f908c80aa080131902f378801e0810e17001784800a06dc680008410a3800420803941000fa4805e080018dd8241881aa080035b006bdc811402d8ac026615179001f208002410068a48210b4026c000a08029e908905880324ae3f4000c03689c001602aab000780813843000ae0803008083ff00d14080d40b5fd8003ac3b9ac001e08000830aa6e8805005b048001008000c70a18f88048080007f04acb880200800e1d02c00881b60826cef000b54802a1445c8007003bef8003c,
  0x803ec900060c8036080d51f0029e880020801d891bb0d480b8080183b2585348014080094f3b02dc80060801b550046a0801608003ad0063fc818654b7d8012208009230038fc821002ef7c00a208199e500044080160613ec002c41cc8400100804327040374801a0800b57017db8801c080109d01a7f080ba1fe0e400ea080047f08c658802a04eda4001208007b500a1d0800c184ea8000e22456400600641cc004806995c016804ef440204080148d015afc80041b737400f00d78a4000208002f5260128836c0867a6500005080ae0893f550000f480103463a400360801ff3000d0880180813f550015a880600809b510002e880c2527714009608038a702588881000a81c800300810fa30023e8800868e138001608050ef00e82c804829f6340012021f180020080385f02b7d8800a3477e4002459b80c003e08012bf0081a0801059f340001e,
  0x1e8bf800a2080092f00336c83b00802983010ffc806403ad4c00242a2eec00540872e51000054802005af8c00c6080068327e710800a0807d770002348002040808001e08004c119ea9c805a0800d69003b3880660801183002b94804e83a0e00030080df85001f0080400803ba502c58080080819e2f0005f0807c080023303d4b8806c084c507000120800808066470109f0801203ecb4002a14304800120860bc03fc0800971038d148006080d09f0001708010080155f0fdc50803008ba029000030801e0800f0700285c800698ffe800a801ef1800a8072b2801b0030ac800b6080274d046acc8072080009d0ce5d88070080006708000f108a31902300800d3d13e1d8809608c99c001808021f10061c4803a084f6c70000a8800c0815db70023108006a2b64c002641429800705a2b98000e11c5e4002e06ea00002c0804c21024778801c23ba1002180808e79005ec08286,
  0x1619c80046080240b007254802a08000c501d628801408009591f08108072287bb4001008082c002a153f18000c6ed720000828f7b0001c9dee28000208030a3072f5c801c2126f4005a3cc378003008002f90800407008aa9005c7eb350001201eecc00100802c8700b8a480a80b966400c6080006b08000b5055b91008408007c9015b88802069acb8000ac49fbc00ba080090502e4a080900801319002a00808008709b100010080beabcf2400fc081ca47000414801815fb4c025408011a710fae483f00800edb47302c8048081b740018080d45f000ff4804c083935b00026481089e676c00a4054adc001c0800107adb34480021ae598000c08000b3054170804c08023030008e8800c019860005608074dd00025c805e08001e7054c78804408cb24f00005080540825573000218802402b0c0001601debc007ebc1468006e145f6c0022,
  0x966d24000412f51c003c0459240018032f1c001e037c5000140e3c780006080b6830015d48088080006708000978b5f9d0066678a2000442a447800826195540002c895700028080002508000895c7001000c023e9800360802ecd08922c80180959c4001202fc880018863598002408012730017708084083f5803f03117a802c03776d8003c08004a302c5f0800a0816c370000fc803641cf7000600adc1000321e1b5c004008016d9003894806e0608f000100b7a50000648ad640018062d3c0038080003b09784c8012227aa0000c08020b1043f5880480774580016411ccc0078081a0a100096c8042115008003c08113270032a08020091660010008004c73fb52080480800295018150802092eab0000a57254400480ab87c01520802c0f0023988300080048167df188378,
  0x80096b015270803608004bd010df480120cb1c000a898e95000260800d2d001e748004080149f014fac8006080009d05133080ea08080d7003294803c0584c4000cacfcd4000625cce0002601b1dc0022080079f0b98b080a8080006b08001cd06cfc1004808016db0b65b08150084562900015083e0100001183a8b0807619ac4c0050080543701e274802a08004bd02251080225363dc0090080068300239480960805d470062a0805c0809d01000c0880302b7be8003c0201d000720b0a14000c0800dab02b904803c0800101026c4480c4224124008c0800e2102696c80129508e8011e13a304007e2bff200096689afc023c0800e3b608ee481500803acd006d94801e0ec4200022103ecc000208e13c1000038800a0807a2d01401c80740800a991d7194830c08004270f21d48012784820002208007d30329948092086b76b00021880366b72fc003c6a3144015c,
  0x809d15000be0801206e0e40040043464001408035c30020d4803a836ee000309ea9c0002c08000830abd1880ac0616500054080dc270056e880243bd96000120800653007efc80482ddf2c0038042194000a0ad8680080080001f07d468804808019150416688028080289707f5a880120800f2500a22480b00803b9b0113fc80d2080003b09a12081f0080009d07bc00804401f618001e08ed0c000a080179516d538800634c3a40024080250100b964802a269880008a0806b0f00981c802a4abf08040408016d92ac29082c42ea4b8009c08024b504837080300802cb3008470805835f3400018a0af70001208003715b4dcc805017ac0400606925dc0024080230300c86c80b40800c9d02dff48018064414006a08000a3031ff8800608002f90b070c80de0801f85005130805c0b68a7700000880240800cf10117b08012086b6b700014c804c434d0c0042,
  0xdc2fac003a243318000c023520000e0805fbd002374801021c8dc00360803e230163388018035658015e08002cf095fbc85100803dbb0090bc80220808a0b000d088002082b88300055c809006d62400160801241014208804e2c19b4003208000590330288022080e35f00744c8096c03d380066081cf370001d4813a72f36800067a55a4001e0837a000043a7c88002408031b102faf080d20801a21000bdc81522880c800be0810f5b00039c8042080042704ab38800e0b7c3400dc02046c0008080303b00f6a4808e034cf8001e0811e9300051c80020a1d799000008801c4411b000740803e1d0028b880c4080113907686080860c668c500000483600804bb300365c802a0802bf302c14080465ad1f4002c37cc5400880804c6102b9a48078080902300147c80120948dc500001880080e99f80064080002908000e99e412100840800e1703b4a8823c3a2b200240,
  0x97fedc00040ec40c00183d26fc003e02c678000c08047bf04b580801008001f308bc20802408aa48900001880600800bf51a78b8802a08000c1047274838acc13b0006609360c0014080006d18577c801c1e0e9401220800fbb015c80805a08005e70351d4807cd99884021e0809d8013608064c102279481b633aec0008a0486fc0036099e40000603546c000e1daaa800120344fc0024da9b640040080385300c8f48002080095905a6988006080276b0037dc8016080065b49b5d0801a40e6140072086a25f00003880dc0811731000ba0829c304058002aab46c402380800c6d0211ec810e080179f0013388030057168002050b838003c142490005a0a0dfc00120808495000268802a02c77c00123607a0002a08ba24019e01e89001e40800757009ca880900802a9700094880080802b6f0027388036,
  0x800b4700f1008058089384d00003083449c483800540801613011de0803c0565a800160f9834001e080114500a5c0801a080074f004204800a080001d0e71f8805a03933c002a08070ed0053d0800808000432896a080760524ac000e0304e800d20802b4b00218c8012080f48b001090800a08008233c97a4800802ec3c004802f954003a0809df1002bc880500800b65016688803c08045f500679080480821127000dc0802a0be557900000480b208000fb73453880200805999000778800c52be90006a081293100021c801408d9e4100001480dc080017b080073700da35004a85ef9802da019d4c003c0801fb500d1dc802c0800115138754802a08001cf03df908046080014b08001bb040615000208ca8000580bd510003e08006df00b974810208023ef01a9f0819208021970106cc810e080042d0a44b080b440e6b8010c080b345002490801216abbc000606ff6000ba08469e100003c80121410a8003e,
  0x80040f04f47080a80803f7d02ab40800e0800dfd00c13c8076347268002c0270a0001008003cb00ec40872e08009a30b4464800a0802af1021e108054082f90b0000a8803e0813c01003ba4806c086687100022c8010080015d02964c80020253f0001c0ff2b80018081fa350002288032080350904ff6480101d8b54001e0800f5b08b2a880840800f5905af00808c080016789f3c88082711dbc003c0800e1744dc84800c080157f003834808405c1240026080055700d900801e13db7c000c08072cb000284801214ce78007808002590b80b8812408c32c30000908090080020bb24790831a6399ac003a0cd84800320819ff700076c805e08005ad4a0d7882f408008f500bb80801808c7f0001208011c5003144801a05f948007e807c040018071c2c00422464e800d292a92c001897fb8c000c0720ec001204b7d80034022dd0002016adb00048,
  0x4e5f400cc141624000c08019a3000bf480205ad31c00880834fed000684800e0a89c802740801aad0475e081520800a630027f4801e223c400052080172705dffc803608016c3000bd0816e080204707d514804a080074f0b62c08030080538300dae080100d59c0003c054048007808005bfae3f18802a080024b0221dc805408004fd02d894800863a32400060836c000462cc154005608071db0002d8803c048e300028080184903edc08134080ac61000148817408211e10000d0842c05bb98009c08001cf08001d3008f6100f0080c2bd0004008042555bec0010086e3ab00003c8078080243d000e4c801208000b50c2f28800c01e0f0005c0802f2900206880302da98800160800125224e2c802633a72000520806f6100024c801402c7640052080244d07269080180800f29435900805a07e8ac00200368bc000a42a068009616b2dc000cc723cc0012,
  0x58554021e0829ad300014080120282ac00160b3970007202313c019a0801b6b00107880ea2d671c0084374614000c024a1c001e080051b0124b8804808011810072688136708aec0054080436903fc6c800e081b20f0000b8801e0805c4d0002ec80100800c5f004c8c808426352c00328b07e001a208003a10bd96c80c0080313909f72c800c038d54002ac0e61000120801c8b000ffc86925a8bb8000a0808341012edc80540847873000054800c127e2400121e24f0006e08006f116d5c4802a08002e3018100801208004e103053c80060800427003fd08006082bfa90001cc80660800727838078805a0907a79000044803a08004093efc1080260f0a24002a080038f0041f081600801a3f0030f080066d4cc40002080028d1090a0800a1a2674009e260c30002201a28c001e0803091028470801a05596400e80801d5316496480e6080013908001fd11e7c1014e,
  0x93b500015c8c73280390236a2800c40803d1b00b820800606aefc0008087dc4004e12c208007c028950003c08012730dfd28807221108c014630b528016608001fd5a0bc480e408802c00fe0853d7f000098802408016390d10b080342844a80014032620002a0801565001de48012026e88004c08009ef007d108024080101f0034c8804aa884c4000a08dbfc700006080a2080038f00f7bc802a4007280092080095f0597c480fc080127d00314c812c09cec61000014811a0800dc70d04e080c608000e9011d8c81ae056ec80170080026500f518806001ad68008a080af09006d84801c0800d8b030624802a0800b2909f1f8800611f154002a08040450182b8806c08000110800017199801008c08000e901041880228f510400240801ad500231c807e0837cab0002a080120800409017c048096050790014c084a3db0000e880b22717c400b00807d3900147480dc,
  0x80095f058d1c8002218758001e080926b002b04809c6fcdf4008408009770d1854804c2d20ac001e084b580066922fd402301255fc0174575764007e0801c8b041a5880160800e4b06578480020800175082328800a0811905001044805c080af750004cc8072080a4cb000878807008a9fc7000078802a080040728140c803c0221c401980800f17080ebc84100ce1bc0016c148b000240800ceb001a8880068f6f04004a0285f8010665e35c0144080169f004adc80860802b3f07d33880660793240046032eb000f80800edb005060804008000a70d032080120800c110bd024800825645c00060269e0007807b1d0002419d8b8005e06b8a400261fe6a00030047cc0005455b1e800400801d75002fb88006adb83c0006b44b0000a40805c290073e880360800359bab10480400703ec00a208006fb0020e88044,
  0x800e6b00108c802a0953a0001ebd77c4005419368c003808004cf0074b4800618ed4003a008069e50009008006054dd400a4080293f000f5c81c80ba695500000480ba08065a5015c98800a080fb47000f3c803e03eae800f60815cb50017a48108080010701765c800c8994bc00401d28540018095bcb1000024800c087bd010001748060105144000c080138106dc74806c0800665057f6c80782707a4000e080413f001e808064080624b0006488012080619301fcbc80840890cf5000024809e027ef000fa0804be3001f44807a080103d001e688076080733d0041ac803008221c900128480d257db18006e0800a4904a89482020f1788024c1f7a00001a40f85c007008613df00003c807a4352a80010080037707a65880540800bfb220b90806008004fd6cb25080aa1032dc000a0801669038328805603b11c00040836b2f000414803808002ab009adc80b80eceec00cc,
  0x85382b0000fc80500800251895b94836c02251c0190081d5d50000cc805401a4e4007832432400202c7de40004080017f036fb4801a03ea70009037b8f000700800059051450801808006490a650080440aeb48001e08349a300013c806a0800f671d33e88006080473504862480ae2dfc00003e080be750034e480d608004b133ad5882342743b0003801df00000a6107640062080035b0190188046080012501317c806603f450000833c04000ac0464e8004a080109101fcdc825e080232911be38821a2ca23401700804e4f0241e4805e0617280024080033b030c0080020832f7700059c801e08096e50001c0800a080032b02d33c80240804b85001f148036c879a8015cb28540007a253a440034081f1630004a4801a8c34d0003004127000060807d9f000a4c806aa9c95000083ed16000280800cb9005df081943181b800fa,
  0x4da0c4002a2bafc00174731ff8006c08004a3017980804602ced400080810345003cc48034afc56c009e0800d81003ec0801608433c011cab8cbc00a6975f900072080d3b1007eb480180d4ebc005c01ed340078080554f01eeec800c033184001002fb8c0168cd836c00140802bf30008ec8046080017b31897880cc0800b7b05ad8080d807737001a008003970168b08100080010f01e4b08224271478001008004fd00394880380800a130958588016080009711d87c80500b757400fc06b4d4010008001cf0daebc80720800f432129d08026080125f430c0480d81d83fc016008c286d00003c80fc084fba300009c8032080cb17004408802e0802b99035acc800e0800b110078808006080058f007cac80a06c80ac001e08013df00a81880020800b893ce344803c2bef1c001e01cac0004008053ff01ee4080bc08002ef0075688064362e8000d2,
  0x8004271bcc14802a5c3bb8001e080052737060480840864cb100002c8096080010d02bb58802808baad5000018807808000c105f658805c08000f106dde080768a7d040110080a22f00ae1c80be15a638003c08001e700a1a0800806733000fa0849d6b00033c801a08070bb0057b8800436d320001a101ad4003440052401520800107ca4e60816c0800e7d0019988080360cb802f2c06924005608025f9000758826a025d84000a0ea5d0000c1ef5280008094c1800180802b13002d5880d03bff8800e608001c90089e4805808005bf00291c801408013eb0046ac8010089834d000084801808002a50857c481e00801ad7013af480480800e2703438c800e0915e800360800e6b413bfc80722cadd800520808c5d0001d4805a17ee3000180340e000502575400004080f59500055883d40a43b0002a080bbdb00113c80360824c170000d080160828fc0008,
  0x29f8a4003804844c00280800293014784827e080b069003bf8801c86d30000680869a9f0000d080f6080821500024480760995580014323270004c0801ecb02da9880120807e6100324c8024080ad3f002ba4807a881288003a4e5f7c00b00878c9700002c80127a32400046080004f08000e517e2cd00b619f53803640860afd00018080da1ad48400280a134c006608aa525000030808a021e1c00260bfa70004228c48c001208064db0031a8824c080017507e7708048082db390009808094080052903220880a838fc2801a00801ec1005e5880240800281af1180802a66fe0c0030080114508b18c8004b8eec400860806c7301656880420834ea70004b4802808008bd35b104805408019b50a8fe4801e08004190e070080420808db5000b34801208041350304688062c9773c00fa0d1e2001ee16ccc4014e080188f00de78827c0800355254cd080323ef7940018,
  0x5211e8002801e5e8006c080101f01f950801e03753c002cc660f40018080d48900055c802831f0a4000c18d9a4001e13ed680032048e54002208005172702a080ae34feb40042080f91100054084b80809e95006e3081142e2f38002808005a7015a38807e0b1b04001a031678001e01c0ac004603fa200020065f60008a080003511c7a48156080d015000e208028080184d0024308164080006108007e103e61900648cbf80003608005ab0ce01c80020800a7f009d708004a016b8005408003df0214208060038460001808003d100a8908032080009d08000b30c2d5d011e085e8d1000270803c302b98003e080dd6f00058c81084c267c006a01f5180144080dca9000930813e081b26b0000cc805a08015bb007d40825e069cfc005c0807fb5000a64806c08eba7100002c803c0809e23001c54805ed10dc001a60800a496ee8d480300801e3d078c7c8010,
  0x8024cd0029e8803e0d85fc000406d88400500803517006a4c8054555f94001030732c008415ccb4000253f41000c4081d4d10003a880f6024c5400262eff30065e08028c1012a74800808bfdef00001480480800a3d012704802405095400c009fa3db0000148040024894001408011c32f1d0c801208085eb000da08030038680001c06cdf8003c08015b522bcf0800208095b10002e4801cad3424003e0807321000668804e1ff22c0022160128000808017e9143e58801601ffd400ba03bd1800240e0940002c080065b3d7e78801008003350762a8804a080218500271c801e03f1e80028087ea49000138807e02274c00e609af965000020814a71bb7c03d2abf0c8038a066adc000c67ed6400040800e2100d794800e08007db8f1c08802220bbe4003c08011d11113e4800608a442300003080f2080b9890016e4802a,
  0x8017f513bebc80e42b307c00d60801b9d00c3488012a703f400840800c4101113c802c0800b650407ec813c077ff4004a0803235000cb880040264600030cd938000780e9070008c39fff800dc080ebb1005dc082f0085d8410001a081ba51ac440008325984005a8c70e80042087643b00005c809a0785d000620802fb300d64c8036080c8f90001c080ee0800d2d00231c800c922c2c008a019ab8003203d8640006080064d0680c88004080129716f2c0805608016d9001454802a081bcef000dc08046080490d000654806208010f105bb7080340329880032080032b09859480dc0dd07c01080a4b2c00ea0800a5700a7e8815006205800c808009490056d88436ac151400e402a6fc002c0801039028ef4801804f424001e080363106742080060803edb00478c80ae75bcd800160b09dc00260801d63048880807c,
]

theorem S0 : RSFrame.seg 52065279000000 52065279997562 0x410400000110500114000114100000414410014410104104000000110414410004114500514004114104510414410414410114104100001151455550545515450515554415415551451455545451515554511450115554515555555511555514515554551515154545455515504550555555455555414441455515551555555551551555554455455551555555411455555555555455555555455555551555555555555555555555555555455415415555555555555515554555555555555555555555555555555555551555555555555555555451555554455555555555555555555555555455555555555555555555551555555555555455555455551555555451555551555555555555555455551555555555515555555551555555555551555555555555555555555555555551555555555555555555555555555555551551555515555555555555555555555555555455551554555555555555555551555555555555551555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065278991808 0x0 D0 7594 = true := by decide +kernel

theorem F : RSFrame.finOK 52065279000000 52065280000000 52065279997562 0x410400000110500114000114100000414410014410104104000000110414410004114500514004114104510414410414410114104100001151455550545515450515554415415551451455545451515554511450115554515555555511555514515554551515154545455515504550555555455555414441455515551555555551551555554455455551555555411455555555555455555555455555551555555555555555555555555555455415415555555555555515554555555555555555555555555555555555551555555555555555555451555554455555555555555555555555555455555555555555555555551555555555555455555455551555555451555551555555555555555455551555555555515555555551555555555551555555555555555555555555555551555555555555555555555555555555551551555515555555555555555555555555555455551554555555555555555551555555555555551555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065279 * 1000000 ≤ n → n < 52065280 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065279000000 52065278991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065279 <= b) (hhi : b < 52065280) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065279 52065280 RSData.cov b hb hlo hhi
