-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065002
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:13:34.305193+00:00
-- url     : https://prove2.me/submissions/654778fa-8866-4a27-8d49-fbfd7ae80d4b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065002. Every even n in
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
  0x801231036c90802607516400041a4684000c12d7c40072182ee000a2080059500648c8054080045d00444c801e0800fd9002268800608000c1225aec80086c40b4001e08002f90cec6080040d7e9800420846f6300024c803e0726c8002a080ef93002efc80060fa46800365b1e34001e70f4b000e8199080005008019db0075a0803a0800a1f001a4c806e2e3e100048080ce7b000400815c080044f01f95886540800f43009d6080de0803b230054f4805806ce0400806584d4000a080017508002a502a12100080872c41000170800c23b978005227f8dc00660805029001218800608639a30000b4803e080035b01c10080160801343002dcc80904fe75c00660805d790054d8800c12b910002a08000df41abc4801e080cbc30006c080140b4fb80054d6441000b41dd158001002fa48001a2b096c001e08001df0320c880160801b2305bfec962a,
  0x803b89007300808408057610008d880a208011a1366ca4802808ad7dd0000cc80540199440032033328013c2063a0007e0800251080064700dfd5000208013430041e080062ed8c4006a08000ad025b0080260807c3701072480160820947000d688078083a13500004880d8273a0801580802813028fe8819e080048b0380e4801008009fd08fc7c816e0801acf18510081b60803991001e6c823c60f02c004804eb14000c0801e8904b83c806a1177e00008b2eb50002808337330000c08038081300f000170801c08004bd828198807a056044009c99418400540825ad1000074801c0285540024080013338da8c801402c464004836167c0072080041b00c308801c17295000240800c951cc908802a02fe2c00120814cc900021080502b8170003408091db0005288170a588e80514081b9370016e0800c0800059128a1880f0bd3738001209a7a9100000c800c08001911d793c801e,
  0x808fb9008ee4802861632c0012aa25f00006050f9400b0d2e9840036080122b2f19e8804c0819eb3000b40801406452803f47a77b0015208025cf005a148028080016120448c802a02d138002608006410e4b74800430f9fc001a08000c521d720802802a7b000680800c2500ee40802e8e3b54005a080003d08000430b3d31003608000a72919248014486554006a080159b1851788012082f01b000ad4801a0f4930003c0801ef7007d988042083f5f90001cc805401d46400d2080215900cd8880400800cf700265880c8046388000441e59000121319c40036c3750000247b06d800c8596488001208016f700448c801e6d3df80052085494002c0a532c01481fa79c01021b217803ce0835f9f00004c809c08003f513685c803a08000830415b0801e08007f739e82c807a0804e7901cfc0803408001518a06a880a20800b99003b94810a,
  0xb9ea04002a08007f700268882480800a610018988160080017591ba68829c08132f10032c0802812c3900024081b469000468802608046c9043f7c8024291ed4019c0b2aac000c0825eeb0002f48002081b893000d408078080b7d30022708024080f697000a78800c08008ad0fa090801e5d277402fa0800043080004f077cc1000612668c00280801cb701dd6c802a0800f0d01a2b08002080492b01bee4805e126b10000c08972470000788008080011908f78880240805bd5000c20801e08019cf010e7c81cc0800883b4006c801208008710034988050080ef950034e88178044508001e0801ca500234c805a0d5df80002080103d00193c80400860b2f000054801401b5cc0094080611300285c801a0804be50048e0837008000c508003ad049381015826dbb000280800727006d80804e080db11001734803c2dd41c00b612a60000a0081495f0000c0800898e4f0000408000b5080012501db9900cc1061d000b00801d410400d08006,
  0x803a2b000524803408010a30020948012080ecb90002a0801a08032cf00d42c801e0f9670009a08030d709f9cc80060800e75003ab0806c0800277021948805c0806427003ee0804008040910008a0801a08003978ea9ec801e08051d30080508198080184d000a4080c008006ad08ecc08004717858005a087e1bb00002480ba080155f00699082cc0d9e680030085288004c08001af02e2008018080026908002bd00729100600801a5102d210809cc83958000e6a382c0046080006713c17082d8081c23b00008081741cb908001c3a7760002a08009c700f9e480242d783c006652f9c8001ab3a6a40048080002564d41c80a007928401e273615000121f456400161541a0007e08058bd00b42480960803bb90249a8808c1609a00004dc1268003e056efc0012d9af480058080206907ad78811a0808eab001a1c800208001fd02fd70801008925c30000f08008080006d1042608022,
  0x1b8d0401380656e4001608a1edf000018812c880ce0005606c574023208001cf011c10801851e7600026082697700022480160850e670001c8804e30606c0014033254002876f02c003e08bcb9d00006881ea080009701b7bc82760816541000678803208016c3005b9c800608b19f5000028806603116c006c08bf42f000014801c0800833004be480660800a61271140804408015051090488190080069d00349880c20828e1300005c806c1a917c0046080088300a41080960800043080035b0492b5003029ee3c000c024cfc002028521400520804e350006a8805461140000421a3004001a080eb070003e8808e08bb5400083680bc00120854d33000128816cbdbe2001c4a12aa8022208001eb01214c800a081ac990021c080500800ffb0a852080660258ac00481006b400c4080164f049c8c8008042424003403701400f81621340294,
  0x210ac800a87b82f80026080eccf00017c800c08070570009448096cd104800d20807a9f0022e4828804fb6400540814c3900043c84a23cebc8000c03c810002a50e35c004e080cf6d00018080060803c5b00caec801a08001a3016f40802e714c9c000c128fac001208248800180800cb502c868801a080244d0007e4803a080ad53000210800e081f47700070481ba132fc0000608009a943ddfc803008001f71bf0548050163f0c000c080062f0038cc801e0800097da52a080eaa725f400406bf5d400fed57db0000a2465f4011608024b500857080c6080b37d002384800a053010000c080df99000e88813a07142c019603a908010408062a500eab080e80805aef028fe0802408e4e77000048823c08044a102152080164a589c0006183df80014731f000048080015102e630800c080a2d1000c28800c01f9c0000a080041915951c802c,
  0x801acf049164805a033000002a085254059c5b1c24001208002ab701090804613c08c001a16caf0002231fb0c00320800f4302a3b8800c128950001601d0dc003e08000ef080036d010bc9004008016bd065b3880140804409005180802a0800199080038b00f6050004bab9dc00620764e000b208005d10e723480300801fbb00bb8c800e080009701c180800c080d159000158800408031ed000c6080180800b1b2df8d080608950b0017c01dde8003408008f9068b50800c0bb6c80020c3c9880042d8f6bc01f8080325d00ad6c8058080811900194482fa080b5af00036080860eed7400903c2644000a08016e1249360804202c004002c081b6a3000124801008024af09806482de595318001c080004f08000df25c0b1003c08000d3038478801e5e572c00329837f8000a0800a570016bc808608003050071c880cc65a820001023838000360800133281afc8006,
  0xcc240007a081a245000f94802e08009fd27a1d0816208036d1006774806607dd600038111d9000b80806c65008400804211c13c0084bbd5a400142bf51c003408042b50007a4801474438c00240e3f6c000a024720006606a68c0044312b4400180800e270025f480ae08000b30df180815a0802a1d05567483ce17c93001e4080033b011fb8803eb2f5a40006083f0530000a080124d5c7c002208d2c4d000018800c08000ad080026b11316100680800bfb001af0805e08aad710000848002080002f1f67f0802808018f5025c808014191198001ea513e40018072c1c003c080118d0059e4805a080018507cac0802a08000e514d46c80160800b7b078240802436bce80138194088028a080f02f003674802208000b5080038f024751003211806c001008296ed0005648030080137b2383ec801a83381800180dff78002a0806e8900337c806608002dd0286e8800a,
  0x80077900a3bc801e0393c000b40800cc7224e9880840918f000f608004d506848481b008007f7003c54805a15c030000808008bf24e3c0801e1046a4004623f3e8006e05083400540209b4002e08009433d45c880440cc3b000468c3b2c0084b5bd8c005c0814cdd0000c48012080675b0037a08414837e1800cc76da20000409da88001e1348740006080215f0015f0801a080d2890010dc8210080884015c5c1d0400fc1302ec0016080018501b2a080364588a40018080c81d00521480240845bbf0000e4803c0845f0d00006c802c080179500128c80842a1f9400dc08000c70ca3a480420842d8500007880122da434003c080083f074844800c01fd4c006e0800949634778802206cfb40024080206501746c808a08043330004f8811a08000bf2c0c04830208000a70c94008004082293d0003a880321d9e04005a080011b088ba08010,
  0x800d8b1ea40080340197880012081d6f3000264800208065a1001930801c080150b0038288006080082906603c802a813288003204fb1400360800cf700cb0880600b33a8001c08000713eddb0804208369d100008480549a4d9c000e08001e70cfec880461a0f64007460614c005e08023630009188080080073727ce7880360800ce3021ff4803c0800c111996e48046039888006c08003df008c10800c080566b0074e880b093b368009a0361d40414080abb9002934802c08000c108003b3061bf5000a080134f0038d08002c49f84002402dd840108080682d00208c827092e66400160841597000078807a49174c004808072cd004604805e01d3e80054a194c00006080092b00228c801820b97400502db29c0058080110500560482060a02ee900000881c808013c3016318803a080cee3001cbc806e0596a800a80800107168028811a09d4bc001c02fcc40048,
  0x1ad8c00046d62b400200899a2100004c800408048cd00414c8038080665b00091480069ac6a8004608005cb002d3c80182461740012081883b0002888062081025900409c80fa0800a852e725081760804e0500496481800858aa500028c804c08003130227c4801a080336b003688801c45048002ea0a8a6402f404b06400480921a210000348016080e97b000d088078185d48000808018eb02a998801c08000c55b3dd0802a08dccc00060826b63000f90801408030df001ef8803ca9a710000a4048bc00842d837c0066081bc5f000cd88006a91874006808009250b19648042520e5800220446040062080061703ae80801c0803ab70141a880420800f4d16c11c8050244ef4002e08000d304b25880120834f570005c480060814779001188803002ecf8005a08025b1000b6481a6309098035806097800feb07ca400400701c400840808bbb00021c8002,
  0x974f0b0000248038080157d019474803a0811d83003e4082b402b7c800fc0800a130e98a0845c6ab4d8001e080066501418c80100805da300c5ac80240830cad00030c805a08055670069f080440803c1100068880180800dc74af1f880e20dbd2c005449d79c00560840e5b000200805208e6d400485fd114002634c8800004046b48008601e2a4005410ab9c00300490fc00520801d410e7fc0800c0801093007ba880060800dfd14076c804e080098f0051008054080113900451880d82870e801d6081205f0012c484f00802ba303368480ce080006b08000b5afad81002e232164001a0800b7b003250800c0806c970004b8812c083bc7d000080800c155e1800183ebb680040023e68002a08117d100015c803817cf3c001608003770bae88806618b4fc0044920c540010080002f057474805a080775d004e6080b00a6e4000280800dff015cf080080c9e200006,
  0x804d95018958804008001fd01af288014080ae13000d0080ae04a924004c08003e500f87c800cd34604001208845ff0000308110080267b0525d081a20805e0700060c819e0841fcf0001b0825a0801849009a8481a201be88003c08012b9001440809e080048108186c80720808153001160802e080045d0c824480360662b80018431cb8002c09034b900001080ca0db384001808015b500b814802008d1e4004e17f69000109e7810001a0801c130567ac802a0803b71000c28807004dfe800440801c090dc9a0802406002800fc0235a0044a0810f57004e8c82501cb7a400980800b23003dc4801c050f64000c080b8bd00036c807405976400060b1e193000008807c03fb40002408007610191e8806029c4a8000e0811f59000ebc804e08051f5000b0080280800a1f00423080de08009e33d96bc8018b6ed9400184572b4005c066884005408001f708008f50089ed0088,
  0x803fad01fcdc803a432c1800140804339000aa0801e0805c330009c48040c50664004408b01c0094081181f0007bc814c0807eeb004fcc820e080059f016b0081aa717f5400c6080050912a86080500a138000060525f4006608137290024b88018080089b00b5d880120817a0b0021f480580806d5d002c4c805008027af026764804e0805261000e188034da340000907039e00300080d8fb0007208038250630000a08026ef005d3c801a0e5dc8001e083f30b0001b48022080018504dda880385d5a680268026b3802e20b02ec002c080121f03211c802a0c882800181500980066080782b000c448004080152b00d374805008008a51a8834801e080524b005fd88036080fb2d0008448024c148f4000408505f1000054805a315b88002a0800dcd04dea480145682f4001c0bbc1400560865a800540801d890009a081808f1fe000ee080018d02e284800e,
  0x8133730005c48036341028001408002f502c1d0805824900000541245d800680800d4f2631288048080264b00f1b8800c0873c55000020800cc62498003c05b850009c081262b0001b8801e08c25ed000014801c09651c006e0882939000088809c08022ed0ad170803608033830006d48070039594000819a4ac0024560774001e0801c99006110800608153e500058c801c08017c90f74c48002080fd99000118803005f10800060ad774002208024f7041b0883b618474400600801655000efc80a80245fc00763fd1d0040808286e10000c080d42ca3c80006044ffc0018112fcc007c08002875f2e9c800c080072700fa8c80440800a1305209c80180803dab000ff48012036010002208d3e4001a074c980022085120f00009c803822b58c000408001f73df92c803c080136900e7b4836201b800001e40fe340064080856300099c8020,
  0x8006a13ad6ac812c08032ed0004a4801408004090c53e4800a98329800ea0801d9f08e794803c0859ccf00006c80209426ac0006031a600012080df4b00012480e80a2bac002a04ff0800200806713007a3880245269d00064139f9800144dc56000c008007cd03fda083ca08009a300170480240800e950099e480380746fc005808010a5000dbc808c04489c02581530bc007e08011d10025608078092b95d000010805a2d3524002e08013eb1c58a080180804ce101047080867599ec004e8af188007008009890063488098063898007e9eb574000a0800905d94838801208004bd23451c802a0804c55002c10802c0f0238000a0271bc005408003a90a16048018080051b045ec4802a04c78800900807bc700088885d60969fa500000c82a0088e44b0000248012080040709e5c8809e0561bc0078080490d0049fc8004080bb5b0084b48008080fee90000f48010,
  0x5924d8002a0b85dc000608003590800449015249004e7512ec00fa5dee38004a0c95fc004609e89db00001881a41dc340005a0830709000084830852ad4c002413ada400360800b0300159880a095308800aa0204740196182b9800080800b7b041e78802e5ee8dc0090093a96f00000c81d40800a390078b480020800709d9c7f080a008052c30007b0803e03f13c002808017770f6a44804abebc10000c4bc418001e0800ed1000fdc80345fec74000201a0b00028083dd3f0001208038080091d039a308048064520002a0c1744001008001fd096a1480500904cd7000014801c0a16c4002c081b27b0012bc807e098600006608933c023852e78c01dc0576a400ea082ddd50000b8804217b0540024080783500184c803a025f980020080071f003278801c53118000720802d4d00876c80a20800a3d0211088126,
  0x80098501857c8354379b3c002a0800f7f003e288014080548f008140807e096b74000c080e7f100035c804e1d7350002e08044c90011648068081600f000d64800404f8fc003e0345a00042080066500472c8054081f1ff000dc4803a08375d90005408050080095f0176208064080147103c0d881205657e80264080c665000ed080387be5a0009a17de3400020805fbd001d98801c4cb8d0001a08368bf000044802a0804c7f001c4880040afda00060175f2004ec0208c8000e21cd9c002407f24c00300800dbd0e03a4802a08004430a02d0804008002a501e810806222003c004c0801253032214806e08008c30042e8803602eab402e2071188016c3cd4100014048038003c0807d3f002bf0802827fa8000362e668c002c8dbd2c001c08ad94b00003c8036080d873002e08803206d7d4002242813000240801a89000d388008,
  0x1f39e400060800bfb0019a0800c080283f014fa88094082ad7900096080780807baf004470803e080854f00989c828c080224b046404822a2ff168008e353acc0020080b14d001a44806a080043f5103788018836358000206a6cc003a08000e3015e7080140823065000068808408004c1008d8080060251d4000a0800d8b1c3fe0803e0802e57005bac802a0d1f500018443420001608007550e5a4c801422937c005e084cf5700009084aa0802c1700225c8402080bdeb000d08804e0815583000c24806e08001df00908080288d231000140806839000238804655575c008c85463c006c04e23c003c69080c00185c6d4c001e221ee8003c27b090001e080393d0029fc803c1ed9fc0004823c74000e0258e8001c0800f0b1fd6a08014080011b0395f8804001b858000617ada400442e786c0054080c61300012480e8371f640144,
  0x801357000b8080640a00f80024cea3f0001208004070f303c808408005e70030cc8042080002f0585c0813a0802b2700167c819e7f6b7000220d7de4005a06bfb80020080285d01415880040802eeb098430801e7696bc008c0804645029404800c0800c9503d23480400809bb100062480060816a23001518801e0801d87095de4805407a0f4004407643c006a0a8078003c080041b929760801e08013ff03fc848024080e615001bfc80300800e7d0633fc800608017e1000990801808020b1013500802a0804091001c74803c0824ac300014482c6080129709c54881e40335a000360802659000d44803c2f46cc000810d72c002208003a18d5688802c3c9e5000643ff588000c08000290cc330808c0adcc8002a08d2ffb00007480240809247000d9c81182b4424002a083cd1300007881d4080038b04881081e21845d400040800e8f014c64801a08b8dff0000508048a32200002a,
  0xd339800740e2c600030080234500f5c081323dee6c0022a7ac4800a808005573b5f3880320815997000e748022083398500006080c6027b04002a032f40000e0452140006d5d528004639012c003c1e45fc034808006790029ac82e8080594d006f8480ec0801dc50007c480640802c2300cc84800e08121d5001b9880040800dd3060cf0803e01d5040024113bcc0030080161b00dcf4802808007f700f204810e01d0a0004a08d97400460805b0f005c4080800801c19049340801602b554014663dce80036976aec00580d23fc0018080051b28b99c800e4eefe000520800029355a34801e080006b0ab54080260800185009d3c80a00800d4f00117c80328a829000fc1cd4c801a40800cb500bd1083907f06f001562bebe4005e080d4810002e88038248018002e086087700012c800c08e953d0000248030080524b00b6948062,
  0xdc248c003c080241701aa3c804204093800ce021b2400d00806d31000354845832b66c01602036ac00140803235026c84800a08004c1004c208002aab28c000a05aa380068081fe850000e8802a0a15af5000014804605b33800180412c8001808001c100c13880020805b19004f9c801e1000017080004321efa9001c08007b5529b0080ec07cb880012080890b001b2c800a0cba90001495ad18008862c74802e8080009708000a373e5e9001a0d748c0018080158f007edc82c4082e49f00010480360800b1509e030805e052b9c002402a5dc01aa714be800c201bfc4018002377c002e042a0800321b6dc40010081c40f00030c8078b3a6b4000808142b500013c8042027e50008216547402ae084e731000190808e0704ac002408039bf000e1c800e08000a3017290801008008834a62508078080007f080092f01f9e1010427ca580028,
  0x54a280130069c1805060801b05003ac4805a081948f000b7881960a215c00020800e71020b88801608017f50009cc8006080236b00249080260800869144eb4801008018d10384248044150754001e08003b3004700800c08074fb0047f88108081000f0001e880820470ac01c80807a6500dac480ae080393d004f98801808ebecb000018800808185270000c8801608073c90006e48044080669700265c816c065c4c02ba08008f90026c881900847533000048804e44514c0020081364900050c801e04127000a038f55000260800443007b3480525780400026080032b1e50b480121bffb0007208001f71297f4806007043c005e303ab000b67dbb340088080008b0bbddc806c080065b01905c80cc45462c000608297b5000978805008029a7001048806008000e502e7f8809609130c50000448094038f6400420817d2f000540803c080378d001a28808608014e317c06c82ce080021d028aa0804e,
  0x80cc0d000db88016080009d0b12c4805a07cc680032029f2c00a80801f6703658c807e0807a0f00576880e21d16cc003608000670348188008084e32300015880124d380c002208e64a9000060801a08009ad02b3cc80700801d0911721c810e1092f0008c265fa80030093f58006408c190002a0874aa70001bc8014081f5d900088c804c0809ba10032f4828e0321000354080022d0511c880a805992800420800e090779f4806e0ae9b1100000880360c4eac004eadd4a0009608bd4400220801655024f3080144ef99800060802b1301c264803a0805deb017a78801a081405300038c805a08003df3efde08042081bbf900116c80a8ceeaec00820800d69001548812608019a300213c80200807c31011c44800a080690d0022988012080448f013224806e080229f005e288016401e44004408076f10015d4803a080002f24540080324868540012080a81d002c0880240805b2500f590803c,
  0x5e3e0003c08006f103f0a880689e42c8003408013f3003630801a0801f5101becc807c0280ec00a842780c0032720f70001208023c900d0fc80c6080146b183e2080f6459044003001ecdc01660800065171948816a04d504010c0800be93a382480f81b7ffc001e08019db1f687082b682a3dc01020800b570f9d80804e15d2240024025fd4000e0802ec101058080a20808c6f00445c80224a2968001a08010bb33e0b480760b9ef8000208f323f0000148078080107b001c8480820801df903a7a0800e080518f00ac84800408031ff000d7481320806e75000fa8808608055b100386c80c401d90402c602b1a8009a05b5fc001a0805fe3000310802e0a49ac004408000df9f92bc80b4098fb400e208001c102bbc080dacdbd94000a0661f8012208000c710f56480dc084ff5d00018c80080812ddf00229c800c0800f7f003ea4803008083ff00be3c804e,
  0x72aa000160bee9c00440a96ac00420802db5039dd8804c080007f0883b0803e08089b300055480d003be5c000c08008f9499c8c80de080083f0b8fe0800808001fd014930808a08000a705dc64830427819c024608000670800565025db90012045d1400140ea46c003002bf0c00360801777004130822208002930061e4814801bb04000c05e344003208061e100ab40800c09b318001e0862f33000034800614c5a0007c0800065298728806008003f5003d08801408028d503a1008016080587b01d04c804a1aadc0007c1e9e58000e080fa21000274800c210154000a08003b901530081220809f9500833c803c0800e4b2aab4c811e08d756f000078815c88b87003ba080112749b65481b60804b43001770803608071cb005664800e044d08008408003710429a080300801e130ef7808066080051523134c80a008004e1008a0c802a08045130025208002082242100016c80061f1ad00058,
  0x9cb9780024080034769a9c0800a03ef7c00260995ee9000020808ac86e3c00cc0802c9300211c803a0800067080020b0bf4c101b606b184005c0811aa10000d4843008000fb08003d1017e750054080574700483c80f20801d7d000d708078229840011a08001c1186cc4800c05921c005e084e3110001f8801ecf82d4001808001157af67c807408031ed005a34802a1d15500012080279500815c8016100002f15d74080722ed1cc00a8080b26d00183c813ea313d0001e0804d83000ec480d20800851042db080b688f94c00a801f57c000a1991a0063e27b9b4002e08004a9015408804a129b240004082f5010006b480120800125a91988808a0800161b825dc801a080920300340080120515740012080031d00ec68800c08029ab0a0b208010080d321000d808038080c8f9000610802208081590163ec81380833a0d0001a48014080554f000bcc80540801d210054d480120800f4d001868801c08000952ab6108008,
  0x8f8c6b00002080600804739008e608060d47be0004e1728ec01f20800f5b0280a0832408006c500fab8803003da38003c30d6c0000a087225700006c800c088b6db0000548090573d8c0036080de97001818802408a75eb0000c080068cb6ec001808193f1000a5c80a2080a2310003c08026089a5c032a1bb060002e080d03d002784800608004bd00ddb880260808587000314804232a2c800d007c9080006d4e62c000e08000e901d9e080280aa67000600801ce10c90308050080d6d9002330807208002c52cd3bc800c0800595011674804c0aae74007a080015d014858815011ddd8034c37cf50000249d23c000a080254f00244880324e3a0c009a0800b5d601c808024415ff80042080002507bf84822e08003b9004e7880fe3293b40030328cdc000402b9a400c608005fb00472880240807a9b000360800e474a0c00660800ffb0121588018,
  0x8046a900071480ba080ae490060c0801e080214f02174480ea08003b9033990803808029e3028240800c082e5d90002a8806408002695d5ca0801e1ecfe4002a0801c8b0039f08206060964004e3071380088080f1370001388006081d20f0000b4805a1d83c8014abf28540090082e3c000843ed8400dc0800fb532b4ac8060057ccc005c08096cb007864805a08329e3000190801c8c7a9800aa0483940006a602b800100d8c4800440e9770001e2ccdd400a0081363f0003cc805004bb0c0250080017b00c3b4811625bb4800f60be15e7000004801e6aada00004080029500d788802a39975c036601fba8011cd87d00002208083b9000714801a0836e81000188808867f098002001acf8000c080421904f12080220698c40054064e54001a024a0000640905229000018801808153430001f8800c0800641030db08008,
  0x9fbc73000018800c01b4e00018080003d08002232741d1005064a990001e07274c0132135830001208092c300036480820802f1107a0288042080503f00039c802cd11524002408016af2b972c802e08a048006819bdb800300ac7980006d784b40160c6ca140026078c40001809fb7b700001080a6082e8f5000864824e074a0800a207581401da0800bdd002890832a0806c9b000ddc800aa20c78006209be04001c0801a17002184801208006656477a88018582e28003c02298000080800c4118fd30803408021950134b88014095660008408023d500251880b20875961000054801282d250004e0683ac00060800fad39a4288050080f0710006c882169547fc002ac05cd8011208001b10f948c8012374f40005a0800f47004e5480320800b6f6aebf8803402a8400038080017b080060d016671000a0800503012b4c807a0801c55002138800a,
  0x85dbef000284803c08005ab01e914803a0803b110012c080080800059089d70802808030bf024c608056084ec1f00016c80dc0955b1b0000248008080079d001e34804236a5b80022081d7470002ac807858353c0380024ddc033008861d300002c803001affc002e080d48005a0811f8d0008948014080599f0048d480360802501000f70800a0800301080033701c825002a01abc80044080092300b4e08030085ec0300028080160707f40026080001d2379688028081d17700043880360807a150053f4805a738d980090085354b000318803608014b700629480784e38640008b7477400220800eb90010988012082e12700045c804408069f700071c82ce087332700018081b002fb20005001b080003008005cf117da0800606a91c00101962fc002a044a600048080032900651080300802221000f3084b05205f0007808015c1051f60802608009eb010bbc802a080999b001b408006b7f94c00be,
  0x34608c0038882fec00240825e37000104801808001153a9f34800a081e94d000450800e0803d750023ec8052080021d01aa90802a0290940096020d90002408013df145158801e08595c003608027550274e08198080d1b100375081e22138b4037608000c508004cd01350100f209da865000014803c08014cb0046648172080a3f1000b4080660801237003ccc80320249d000520800e1700c0cc80140af174001cc8e91400060e14800024330df8002ca42d20006a080abd300525c801a0807a2d000668801c315de0001a0801a7d000c14805a080015dba710880820791ac0026080027712f9b8801208077e10035fc80186bdea4001e05fd68009cb75020001c08a4a7f000018847a080b69b000264813a05180000b80800191023c7082000801697000a7080be089487300005480060a9038007a08009fd001dfc80120800779020710805888ddc0003c069b28000e,
  0x8005fb11c838803e185efc001e08000e902d8c0807c0805a4d000a98809004df88002a01d394003c09216c004809f47ef00000c8030029b44003008000ad293904811a04ec780012383f7c009c08000df08bc5c801204a0e80062d2f2bc000a08024af00b4008020b8d14000124143bc00040b0dcc00388a2a64007018fe64002408002090251c48002080067f003b38801c26c4c0002abe754400da0a2d1800ac14f0a0001e03c1a400200801297040214800a0fd0500062066f44005e0800aed3b80b0804e084148b00006c803208659170000d0806408000df025938813e0800bc30b7ffc80620801f5100c2f8819e0800bdd00de4c83180802c0f0025dc81e648cb50008e0853125000204806002991c00360803085006498806e08053830005fc811a567a18004e0801e950135f480060aa5700070c398d00012,
  0x800f43381210806e08065c50003ac800ad3d100005c2023d8003005fac8001c080015b024ed08014a60ef8002820134800aa08001f308570c802a0801bbf000910803c08dbf802b06c30a8001a042ecc03060dcaf8004008060ad00de78826005264800525a225c0002026b900040080010108002f9069151001804e7e0001e0801db300126c80020c3f2000ba080003508000610aee0d000a5518380048080f503001098805009b9a8001c0800161038c70802a0deaec00620800427080049d0043a9001e954b7400221654c8006e080694700a754801c083c1c003008014d507c77c80120800083080028309108100200801e0b08e6c0801c8a7c68001808598db0000a88048080048b414d988050053eb800040800c5f007aa080480d4850003e08003f1008bfc80881d898c003c07604400844c782c003608002ef351108801a120f340076,
  0x130f68002a08051a7003f3c801a024a4000480805e73000350803a15309c0008025114008e0647d0000e4ca5fc0006192f08003408000a707d40080240805b97000d6880e0165fc800c6081a00500017c83d6c1d1c001403925c0001e0802d610140cc803c06c3dc00e23a903800fc08000b32393d081ac0804f3f00cb38801e08032e901aee4803c568cb400520800641385c20802a080014b00f6e48078080a93700690c803205fe48001608008db22b2048006080020903c3c0803208130b7001cfc804608002ab0489908014080172300327880d00e10a801148675a0049a58a3840012080388f002b48802a1f55ec003403a9a4000e0dcfd000400800cb30027f0802060f91000640267d8004e0575c400500d70a4012408026810043d4821027d9bc00020800eef42b9008036066c04004c0800b9300ae848006,
  0x8004250b5e00808a0a01c40042083b04b0000a8814008073ab001448800608005957d7b5c80e8080562f006f6c810e052770049aae31fc00360802cdb048d9080040800943007b18801a080065b0c4fe48088139aac0068028f6c001c0803f6700a764801208084ef000618801e03d3ec002c334ef4000623b2e800040802a0102349080e4080025903196880500800b9b003ab880e80b1b5800180800fef0f7098803eac8604001c0801871084084801a080febd000860804234060c001804729c004c08e5a0500003c80084f411c001e307cb800a017e5d802e40803865001ac084c00800c9d075240804271a3540020104be400760801ad70040b08020080080f1ad6b0803c0800151060898803a08f469300003c806608bada9000048807e09764ad00002480060c2910001a1cf804003c10228c00220800f4f007ce08014624d18004c100001108000e3150ae1000c,
  0x2937c000264ba9000040829d350003a88018080d709002598800601b7440026081e97f00062080420801e070086e48016080042703f3908068080099b03e0e080100801e0108cdc0803013aca000de080b1650070bc819e08486cb0002b880140b2cc00012020da4001208003df0098a8802a44531c001c085d8cb00012c8012080007f08001071c192900140800e75018620800c080040fc60368805a08007cd0623cc807608003e50ade38805609c85400300807d4500b26c80240801afb0d287486180840a57000344811a606670006483ede8001e080071f010c5c801e080366b005370801808d6c00092081daa3000b54801608058150003f0803e0800727016fdc8024080025711a38c80b2081ba07000eb88014080bb6d001ba08010080013da08d80807e08e58c500003c8018080047f003abc80a40c0601300000480240804bb300046c801853a40400066409780094080014b01eae0800608004cf00366c80180804f2d00bba48012,
  0x6a3e48002c08000bf2a6710807c6d38d800020b8f9c006408001cf08003fb00ee5d002a38086800320f335c003a0800463005be080180d6b90001203aeb4000603ba00002a08069a300d8cc8014b9eeac0016080363b006d08814c08095b70016408024026c7800be08189d7001644800203e218004c0211e00036180003b07175481d4080a6d5002db486fc0806475001e9c802008002ef2e71ec8016b850a8003e55540400120af0d8002431af000042025a74001e081cded00034080120cb48c001001d034003e0804261029680809008009430077e080280567f000360ab3b5900000c80060ff6480018080141b001c0880021c8acc00360809680010081c53b000348806608002a104ffd48002080860f00a868802408006a31fd240803008075b5018460806602015c005a0800d1f0fa0a0876602588400060800b6f028578808a,
  0x8014990065b8802a08001eb196dac803e1884e8008a072e9c00b408006230061b4802a55eb08005806b7a800060807aed002a248054080773501958480200800a49002bf48024057634000a0819480008170398000408001611dac3080500803a31050b10803c107b48020406ca10053235acfc0018301314003e4fb1c000960810f1b00013480103848ac001e080648d0007f880ae08001b75a85bc80241598ac001e08005290208c880300800d8b00760880320804e0b002fa4804c51e34c00120806b9f0010f88008080b215001108800408001c903c0c0804208000a301629c801e0800841026e808108503a90001801ca400018064c50006215e99c0046023dc000cc06283800929c1b34003603a028009608016cf000f1c804608006d30b91608074082292d00011887560cb51c001e08006fd006df0801e0626840016,
  0x8000fbc68c00801e0803ed70122bc801e05744800ea04a47c006c20df6400302c9f24009a081f18d000a088164876080006025324001185e095003f011ab10029a1277ac000e08001c9046ca08010083b03f0000c080360800469007a0480020851e4500025080049574f800380443d8000403597000242364d8006003aae8004808030fd000b2880601858c800020801d69001784800c1bb374005a08590d10000e88060050c180004080011ba1f46080080802cff000af080a8080044f479600802804311000c2087bf9500018480100800355d85e5c80140802029000874800c2cb7440018080240b0736e4809c293164010c7fcdc400560800167080065500ce21061e080049d00d034800a0800b2d169ef0803203109c0046080031d0385e08018d0305000082095a00048023170001c080e35f0016c8804e080e0e3000564814a,
  0x8024a10006b4803c1d2ca4005660285801da2feec40070a955c400180804f3f002214807e08002abd2f7f884b2041ef4004e0803229001888802a080091d004004800608002d7070678806a0806a75008b5c80300805aa9000b34805c0826a3500074c809c394fcc00fa081ec0b000f0080080d0f30007e080010d080025f024e75001c0800125025944801e080028706468080421470b400320803b2d01d07880280800dd32bc9f8802a081be11000384806e0800d0109c568806c08395b300004080780800d210058f080e2080031304b9fc837a083a1ff0002d883a0099b58015603ffb400080800e750042dc801c0809f770003fc804e07738800540884545000060806096b520000e08044c9015884802ea146a8009008000a3019d2880621186f4000a0800b23112650802606739400060806ef3002e4880240841ed5000050800a01c14c000c082ea3900081c805c0800a9300a2c4802e080029501b2108008,
  0x80926b0034d480ce0df7e00006124724003c0801885001b44805e0846b790000608024080399b000d98802c096f800024080266503e2888070022e18033208050a1002ecc8102167950023e08011a502e614813e084bae5000348803c08008231231808002ae14a4001c0800d855bd5ec80a4469c24000a97c3c8001e0800ad904575c8030051d44001a080f9610053788010326fe8000e89e69c00c40234cc00628c5f900028080042d010ec08030afa0a0005003ebc0005a080059f20a8b4805408231b500031c809c08003552e14a4803c15be5400780f9254000408d430b00002480a823dec401340377bc030c191f5402261d592000a40803a03007a68804608000ef020c7c806e0542b00004268ea8002c01f030004e08026ad000dfc8034083f38f0002348032081c54f0006c88058080035b0b5ab8802a01c0ec0024,
  0x3e790c001401ac84004608001b77eaba8802605166400520614b8005401e6600018026130000687d5cc003808013f301cc6480520efdf00026080222501d4d480160801f51054738802094fbc8009a0805abb01e75c801808019ed04089c80065f6e980096080040f00ea3c83903a0c14006c01efcc006e05ab7803d801a858001ed58b3400100d4de400200800aab00a9c4801208032ad00114880669838fc0036086f000028024570003629568c002a080625300af50813408712bd000058804603ed6c003c08082d5000c3c802a0803463001770801e0800a6118e304802c0666f40028080018d08001af0645250186042b4000da080dcd30003a480301238ec0004c6e15400066e63880080080018d0403e8801e579b1400360801d5301d810804608e8af9000054808aad8770008a269fdc01e0,
  0x2cdd40198061774061c080d489000b648056080e48f00046080120800aa918443c800a08007e199e358803616e21c00801f426c007008005b32422d4801e08042e300cea080121a5cd4007808031450004ec804a080017f9fdc78800a0813f03001fd4801401dc1400ae08001df032c6080a60d3d6400a4086a4c50000348082084ccb50003a8802c080ef9f000670802a0335d40010112e84000e1bb920001e080dfb500324480460803f3700bcb8802408003fd0f0ff0804808050030045c0814a0b3c4c00f80805539004984814401dc8404923b7fd0009a09e2de300000c8068085385b00013c800a045468003c080038b181b0080800800bcf002800800a082249b0000b480a20803e4101b168809c5102100072c212640006792780001ad43a7c006a2889a800720ab18c000e08001a300a13880820803c8900084c803e0800fb500101880220846e170001ec8024,
  0x8010e700a810800473cba800d208006a10024e4801208003ad00834080fc0db8e800c608004c7006f54803201dd58003c572ce0001208012af004cfc80242916640006192aa8000c03635001200800a8501e9b0804ea3ed4c0040197a840030084d6a10000b4806c08038c50237fc800e08008ad0232a08114080010f080085300fb4900a0226518023a01e80400fe0800cb902277882dc0800107632470807807106000100800dd517fe808012d79d24001a04fc780010080169f002508803602f9dc00440818f0500016c80460802923000dc88066bb328400d80800e6b29edac80aa0d586800640800565047c7080262af80c000608004b1041548806a08001150138e4802a08049e500435080140802dc502bce8801008009f73ee87880560800bdd60e7348018080078b2c6fd4804608002c50ab3c080a20834b6500056481520807b4f000d78800408007b50062d0804e2178840020,
  0x2dfadc0030080007103492481860216a0020a0800c076c9e2c800a080006d176448800c08007370020a08002080452b0045ac80640800595228f54801810eb1c005a08623e3000090803e08076550095ec803476f4ac04e27948d8001c08000291679708134080059f079da8802e0803b110006e480c255850800227481ac005679dac80004086cdaf00003080027bd1840006080001119000080940800c831af6e88060080d04b002a188030080de0b0014e8802a0800fbb001d04801e0861d800060801e0b00e13c803218fad8001e0dbd9400a88033cc008809cfb400fe223f6000220800029080007f056b8d003039a83c006e0222e0001c02dd080048446628003c39666000620800cbb674554806a0817843002178801e1e4af4016e1cc5f005d6069444002c080291100068c809c08005110800515006d6d001e4e8398003c101d400018,
  0x8068870162fc82000ebfb40508065cc4003e0800ae500926880360804f09008a4480400805261006f24800e0800823054f2080580802ff90020d0800223083c001608006ad0db90080560802fe70040c48126095158001e027184001c0801d3500b4248002081387f0000d0806c10c3d8008209d322d00000c800c0e763c0030290664004e08004a90c7560801e1859ac004a02c77000a8b52f80000c080024118605881c2080022300679c82ac09b19400540800c8300194c82e208000c508001c903b56101f8148190001c08000ef08004bd012559000250597c008a08957850000e080285b08f000300801669000ff0802a0bee3c00303d12ec001208001b736c0d88006a446540050148dd400100805deb00a9ec80484ede0c00de081efe50000c08080080060799424080462c7b34000c08018ad0b127c80249e532c01ee0a6c5800dc024fc0001a,
  0xd1fec00d24239e80016080068300503485e20805eaf01b318816acbde14004e083f03b0001588054081fd5f0001d080280801f010066c0804e08001bb07146c803608003e500532880121d436c001e0800b6f007248801a080d9910013cc8028080aeb900ca5c802c08001fd04dd74801e08000e5025fc0814a0804e850316cc808eb52030007436fbc8007808000df2cde18801c080040f011700808c080577d0019a8800601d0fc010c0818a5d0018e4815e080158f0af648834008000e305ce08822a0fd6fc000a71e920002c0237b800160800e5d001cbc8006080041b2ea8b0805c0263780006082888b000c04800a08b5495000048800c08002ab015ae0800e080005908001a3157185002e0800853091cf88014080002b127a008016073464001456636c0016047880002c082ab1d00006880640806d7f00e0a08098080314304579080487c2b60000671315c002e080020910aa48802cd991200136,
  0x80037100d2a8803e0800883001fcc805e08017e901b780804408002cf086ed8801e080036d00877c80700800acf025a6482f4b3fb8c019e2ef548004208006fb00459c800e080064d0023d880360807b5f00bdf480180802c9307595c800608010fd005f3080061dc6cc000608008ad0c366880480802753006c68805810a0b8001e0800727003f0c800e30d3400030053d20000a0fa22400201622ec005a2f60c8001e01dec400d00800a1f030dd481f41e0d4c0346019c08000c0940500062519334003a0810c19000df8801e08034bb00180c80183627e401a608001f3007100819e08047cb0075f480061906d800761db8540002022b5800120de584004e08069bb00048880b80800097044568800686b17c002614cd4000042a1668000601fe8400ce0818307000290804608009a301fc8c804e08001bb0087d8806e081509b0000d480a8,
  0x80277702ade480422a9f1002e003add000ae08001ebb725ec80200800d210082b4800c0800139019c34800c374dc4001e1bf0380010082d13300034880482d6a380056087f4a1000034801e0801223340010804008005178c5710802a08382c90000fc80a80800ed100174c8014076e8c000c0803c6500061c8060080020b02f6fc8052cb1ca8001a02f54c00701f2264003018606c0098080562f000334811208019c700a9e08030080f8b300210080ec7d5ad80118445998013a53a08c017e419e3800da0df204024c09202c018a0800d69009eb880260c4c9cb00000480280802b3302321480265594c0004e08026dd0033748034080025f080031300bcad0002216478000a13a88c005a08022b7001830821c0800a7b256d5880201befd8001c7a7b40001a08127a3000e548006081834d00248080060bcbc400be0805083000438801401f270010c,
  0x800a39063b1c800208001c100e968808802b098001408001cd03a480801610641c007431541c00369b2c000046217404000634cd88002a0800aab006a2c8036080036d00943880180800d2185819880140a10f01000010807e082188f0011cc80fa080a427003360815202599400526e2488004a01eff400a017db04066e43e2c8001819c258001e081b77b0002fc804808003fb0056cc80280801aad00201c800206e46800160800755020a0c806808069830036f48004b1b424009e0803f91005438801c0800293013320800208023e3000e748028b76c54006c02f5ec00320233b0002841f040007e080546100785480904f902c006808064150058e480640804ffd00135c810208024fb0d54f8848001f72800568f4884008e08002f5008340802c3db53800120332a40030a5071c002208000491736a0801a08014d500feec800c,
  0x802ccb001ec8807093d9f8006e187b140010080017501d7b4807e239cd0003608006fd05e7ac806e080264b0cb828801003b988008a445f1400b6080067f0cf028809a080303700069c800c0800427041fdc80900800a7b40e2ac801e08420730000c0804208024f5003e94800c1a62bc002a041d900042080fed7003da4805a08043b505359880363cbab4005424402c002c0251ec00120803119081268803402c520000805a050003c0bfd3800040800dbd0d3b908018080166f244da080480451500090080af6d009870802408009ef024798802a0e532c0032080637f0055d080fa08003f5007a34819a0805bc90216f884d8080005308001cf17ff290336080152529fcc4802603fe60004e080943f00977c801e080dac3004678801eb2e8b4007805bedc0022168f18000e065f44000a08010af0115988006232c8c00180d2fe400020801163000d488016,
  0x76fcac001e02176000060684ac0004080511100bea4804a08004d501f8f880e2080010f02d5ac800e08010c9018bd8800c08005653482808022712434003c08023f300342c8030cb28b4000808000c5016cc48090187e4400b208001d31594508026844c3402140d647c01ec09e70c027c08007cf00209480260800e21015c4080061719a4006a080004f13056080682c3750006a0894cc000c0800a6f002394801ea3dad800140803805041ec0804c19ef78009808007c9002be8801221276400220800cbb0391b08042080819b0004a480500801da700ade480a6487fe0003808006bb002710808e080025708002ef00fa45005634896800de0800f31132b6c805a080574d008a98825213ab0400f0081725b000f2c80221ddbd0004208001370800199044845001e0800209023a90804a08013c30249348084080061f01bd3c815c13affc01ec2dd9e4010208e3c0000c,
  0x4c9c8022e080546d002acc80180ab5340002080480b000968807e0804c15006cd4801e0b7610006c01b308000408001c93df5f0805008026b3000d1080ba080586d00037c801e1511600048089ad4b00005080dc01b918011c080059f0038608028080446500b610804e38ee3c003203f370004258336c006410c29c001a080cd67000dd0847e0836bc900075c800e0800869001fd8803402b110002c0805f35006a7880120800ac10029ec8078080068300a8c480d25c35c000d20800e3501c7fc808409e38c00a803367c0046333d380156080420500e43c80121377780032080089b00220c800a0371d00008080c0b50015e080ae0800a13008ac4808208000ad238e00802c043768004802bf480172218d2401fe0800095675a98803c024cc0002c08062a500d648808a0805a110013ac8042080011909eab0802a3dd614005408ece4003c,
  0x8003ad00744880421343fc024603662800ea080319f000b84802e0e1f780018080097100bb3880140804723019a908030078130001617d264003c08101f5001314801e08023f90008d08018142b60000c080002b080005347902900360827b33000714808002aebc006408006d900303c8006d5b778001a1109140022037e9000480684c000320801acf00eac480221b32b800b094e7d8011208005d188175483d808020ab0856d4800e0801fe700194881920801de10057d48054080872b0068e481627dec5800f6ab718c00607b52ac001202aab8002e02e854000c0a0d34002c02e4fc00420c695800460800a2102952c805a08409970000788012087b4c001886c6c400f81abdb4000a080000d13ce00805408002b35f7a98802402193001380864c2d0000608020024260009603070c002ec49b1801e0,
  0x6fe50000405a9a800900800f430039d8821e445b74026a08002b300e248801603c294004808010a51443cc800607cf5000500528d000521aa32400541f058400080801843007d6c808208014b7064470805a080057707578c807a2b84180030150c5800520802d490034a4802c082f231000a048028080004f08001854f2da500c0082b7ad0000b48012080259f000948805011c2a800ac080075707350082880c1d10054817e8a000180526f00042080043f437b64803013454c000437b38400024be8c000427881c40028080009708000ad02c13d000e080030102a410804c0979c8005c0800071080010715be01009408000fb08002bd024f19001408cb95f0000508004080b11f00058880540805fe3000c0080fe0809bb7006404801604f9680024025ad0005a0800ac175b6c4801208255ef0006a880024512bc005e0800b2d004cc880260801d7b0db10484b601c4c000cc,
  0x80062b19146080680b46d00004081bfa90001f88048080055700fb288072561a14005a080ed07001020800e0800409054044802e0802bbd08ac1880a408214cd0009e0802a081ec9b00098c800a576af80008080087115d4d880281bd15800981d3458001e0f311c005808031f70010ec809e080069d06b080800c1467b801c008002b338fa1880ea3c476400260802e2d006968804808007c3009548807c0802a6b02214081260710940038088530d00002c802ead5848004401af20016e0800ed5001084843c08032590010748044081a903001d248016080267b000b88800608016ed0088ec803e0815115000190801608005090800511002e8d001a709670001e1597c4013001fee400380801c8d001a2480720800d0f0014c081c208052c7000cd480c6080f7510007d0801c08130eb00376880d808041770321d880380800e5900ae388004081f139000d50801e08001df02cc348024080006b1ea8fc805a082556b0001688014,
  0x480e4004e0808131000c7880725005440008088e6f9000104802a0357b00030280a50009a0802d4300192c80ec2841dc002a08001bb00cd30802a080010740666c81300815ea7000edc80fe28ea4000c408003a1011d48801408046df00887080788e91e0009c0363c800047696e00060080132d000f6081c8080010f3eb89080c0080043f08004bd0043510420080467900f1b08032cc3604002e01b570001275b16c00ec08107fb000584800c081add7000e74803c958454007613edf80036080b11900420c802608008f553dc20801e08338750001f48066080022300a238801608118a90000fc8014080183700a39c807e0802a4f0349b880302fa4780010080012500d158804408006170425008024cef828000c080249b005aa080c00800fad0caba080c4141ee800f201acfc01ae0800f4f007ff880300a8a6800c001f7e8006202b064040c0804aef000c0c801e,
  0x8069170033a880da1e995c00042f586c001201b07800061fa544000608001e70800239082e010060080002b0800409175d4100682a32f0007c08286f1000b2880140e0c30000c0805c870002f8801c0800ae5056d008042a48fa4002c01b46c00720cc2c0030c08077cf017e28838a080138101ced4836008029830017ec805808002a1027eac801808024a100cc54803001a51400200321ec002e0800013080003d235939001228f20c001418869c008e1a71b0000c273a38000c106aa0001408008230066e8800408001b700a77080ae1d277c001e08174c50000d880a208002dd00abb4805608018eb00c5f8807608968830000e4800c080028108002bd030a5d00623b5760001e0803a6300429481260801e0700123880fc0807303000220809609c2cc00e4080244d00089c852e085fa0d000290800a0c566400a21876f8001808022bd000678809008ba6e500004880060b34b40024,
  0x4b1d400240314dc019813f824000825f33c005e49cf200078080224b002d308072bf667c0632975ff800e244fcdc0072043980001a08002c508003df006375001241ee38002a0857a3d00026c801e7b1c18000c035c80002eb2d97c000c084bdc90000b4800208017770328d880584302d8003c0800ad9005be0800208493f10000ac80de0844a0001e0800d2d01109c8010a8b754000208043a50013c0801c08003b908005cb0047b9012c080007f03e850801245102c00541a0ab400f6080043f151de88050085fedb0001e8803608436df000044806007db2400b829172c00fc0232a403c8131284000c0c080c00060800edb0086b080464e1fec002c087d863000044803c247c1c0072080328d05ea9080a0085d59b0000308054080015b090fa8819a08003ad00461c80b40cabf0d000004802805dd440062082accd0000c88160,
  0x80006b053460809e08284d700016481600803b3900455482ae02898801023815a40022080eb63002700802408009ef0066d8806e02fbdc0036028fd0008208068c50227dc80bc0800f2500cddc8120080015dcd916c809a024a80003008000e5017520803c0803d73030318801482d98000400800083194400804204fc2c003e419500003a080102b0023648008d53ddc001e080031d01244080487d5eb000827080b400127181e800184699380012b4e5740054082b84001405e504004008000e32c83a481b8030f1c022008019cf0138b48260bba044020a08020690120e080f00800829061180804e03d00400ac02c8a4001e078e700012080d81100021c800e0801619014c50801ec73a2400a808032cb00a84c805a08c8d000100800d0f002f10800208011a700580c802803e2ec004e020f400036084318100032480d8,
  0x80038b04c0908040080003d09fb7081f40800e57001e8880b80b8f9802c0246428001208014450cc13c80040803d1b0004bc80080819d27000164800c6eab5c002808000c1036294804a4d48200010080089b00c000805a02e2e4009c08002c54aa114803e0fd8380016080028100c7d4808c0800b1101015c804c080006b17e1ac80660941700020081141f000a1080640e22d8013408005d51e0580828608057a900a2fc8048080c99d001734804408004191ff19c801e7184e0008408c50d700002883061b905c02ee08021b3001a5080040e3ad8000608074b90016ec806e8af040001808047170119508022080694300bdcc801a683cf8002808310cd0002888018080b435001a588008100002f46cd7880403b5f6800060813c5d001dc48026080178d006110801608006470038f4804e2369580048080836f0038b8804a080261500380c805808030df001fd480de036018009ea0985c017e,
  0x80f8f900447480e402659c0012080a805000de8802a0817f510002cc81740801039015c948010af7e2c002a08007370286f8803c03b49000125e167c005408247310001148006236dd80066080082304dbbc806001a54400ce10609000280807ebb002fa0815e038e0400100800d5501d04c802a080ebd5002370801e0805c6f000b94802a080f8c9000c60806008112e5000d20800c080085d1acb688056115cac017208029e300448880b608174a1000244807608030d70019e081d001c1c0003a7c437c008cdb383c00122e165001a8080438d04eb4080380dc21001380c2f60002811481000307ce0f00050075ef0007c080b50f002448802a080ce470024e48024080733d002bd4803e14198000640427c801a4080fda9000150807e63483c000208004e10181f08054121e08001e0806e9f00089c80c60800119086e00806a08008f502fed4803e,
  0x84e0bf0000a8806e081072900137c8064879bf4002c76c7cc001c1f4c1c0012080009d1038f0805408014e3005238801408010f300d6c080583b5a1000268488f400c4450f54009c0d6d1c004402909c0010050c7c006e0802da90b2d0081a414f9c800d62efd040078080480700060c804808003a10488dc800203a1780070077e3800e00802b7b068af883ae1ad524002a080e5750074a880160dd1cc00060802717005a00801809a77000061e459c00b40800a6300a17c802c0826a790004cc8024080085d046fdc803a0801ead028c68816a1cb9d4035a055ac0001e510764001608284db0009d88020190508000a22cc4400020806c97010f00802e0803d3700b07c804e08000c108001cf187549002a080ee0900083480a808001fd00c3e4801808009fd032a0c802a0ccc600078080c4f700141080da3bc27c0024038d8c00d8,
  0x4534ac0376903d68003808197bf0004d8810c20013000ae0804d5900066c80ba0a1ac0001a03ea34004c080031d087a14800c080345700e67c802608013910504108034720c48007a082298d0003c4808a08003710b6de082b00ad34001860800ae71df13c80320807f3d001450801c078d680054a057b0004495e3b8001608020e316176c81046854440124081df270001d4801e08006a3008850809e080025908589480121437500036080089f003f2c80d828526c02e8042b5c001c0823f3f00009c800c25932c00248a9b3400540950f4006204b3a0000a080051b00e4b4804402b69c005401c06c026a08006112205f883581ab218001a080048b005d148072593b0000d23f44b40004814a04000808003fd321e3c80220800025415b008006080040f60d7f4805c022fb4004608001eb6f4ad08006032a84001e,
  0x80d65d004f40800a021ec4006608093e500db60802004bd60004e039f940036080c42d0004188082080501b00464480da08023f900062080840806fe901427880180801c2d0027b8800a067f14002a080cf37000b40803cae68e80002080bb2700068c80d00803f67001194815208128a1000100807caf4dd800a808001a375a5a8800e0877207000094864e0800577106a0080063fe2dc003001be44000a08002a508003df025681404212a434000208005810c21c880364d680c003a022c98004813ae0800142845a0002208002650070a4800e080004f0a4300802828c89000f6b9dbf4021608000c106fa98806e0818695000574801e080095908d980802e0800f0709bb8c8014041f0c00185c54d400d80801d4100091c80ae071cc00006ad9f5c008204b510003854ebc00028080443f013590808a02d51c002622ef7000a208039910584548024,
  0xc46ffc00580800a6120dbf48048080147500e73c801a0805b250010e880520d9b0c003008001a30283ec801a080b6590029b08042080560f0210d4809a3cdc0800c80800dff02fc7880063c8e6c00581bd7dc002a0a3db8003c0800ceb0fa6e0800249778c01320829299000098827085c658014a0500ec01b00862b9d0001fc8076080035b022878804208001df00cffc801a06b2c0000608003a106214c808e0800503003e88808408213cb0009908060418a70003c0800b230313f8802672798400b40803335012b5c81926beb80007008090530004208008082c4bf000050803419aef8000618eff4008420000056f27cc805a988aa000180801efd0129f08012080055d01b09c80302576dc0002082451b0002488010080357b00dfc8802a08000610407f4800c04344c00300cf33c000c0800de70708e483c0080244100699c824062aaec000206c0200030,
  0x80023b034930805a080550700325c807c14a114006608009251d81888234080013d022950806808009ad1b2480801c08815800180800b7b6bee4880240800397578730803c0809941001ba880088f07b8000a0800b99047a248098080c45700033480a80a26f401c208099490005b0803608005db03691c80fa0264900002081a029000f94801008000e30800133020ea500201211a4004e08045c7001090801e080004311e75c808aa67680009a080d1950001d4825a080101f0357e883dc080166900342080080807e2f0002308034080aa4d0021a880120878eef0001a4801804dcac0008080021d010804801c08004c7005514803008013ff0021b4803e0f3d9000120e462c00160d7be0001408018b9005f78808ad75d8c004c080230901d72480cc08080d700e1cc80e00830c770000d480de0716a8018a5199cc0324080275f00e24482cc080d5c7000d94801e0801145003058801008001df080038f007cf90012080019100e1848014,
  0xd911b00022084eac70001ec8036080074f0037e08042080051b007d94800e8426c0002a1f714c006c90979c001e08003a1019b28801e080363706001c802a080007101f5b881d8208a58004e08008cb00657c80180a4e4bb00000c804e08003c76ac230808a064e240686080006708003fd08e49100400800c5f0b47508014080116f0116c88036023d74003611e5b000521fcc44011408001070107ac803008088030001ec80060800371030918800e080a423001e94800a080fb47000498801a0800c6d063d9c8012649090000c092af8001221f44c022c0b7b0400c0081d80f0003848072048f48000876d5e800240800469568400801e08045bb00043c80460800dfd0b66b8801a0800a7f011f8c8028080df8700033c80720800fd9000e708054085c72b0001f882060807baf0003d48292080811d005b3880d408f43610000508018858aa00028085343100003080920804c99001ff480820805cdd00070880bc,
  0x80040702ec2880e808043f100e178803c2e68f00026080b3c5005fe4805e08013df001a288024033f6000020802eb7001b1c803683c870001c08019db004a58808001cc2800160800d130196448078082fb1f000984815c0808851001464847c57ae9400841fecbc00364df4880024080220f04943080460800e7500297c80260813b7900017880340802d650008708108043c200018080204d007d7080380806df700e3c080e4086b8e5000038816050d6480056080312d00f76c8070a4eca4001a080080f09ef3880105d0f78002609480c100001c800c06dd74002202e890001a080a6ff000b74807c085d947000054805412572400e408005d504be4c82fa0590a0011001e4000096082a02f00018481c00deda401168fbb28006c0800685006730800619f63c0010080b9990001a4801e08002a5729d6880980800329004a9880ee0594fc000207379800e4,
  0x27fb880006022d1c006601e600001205184c0012080058f00526880502a7b9801a808175d5001368801a19780401ec080747b0003ac80c61db3f00018083000023802c01001ca329b4c000a0811225001db88042080163d00252c8036141fd8002008004b1010108800408000c508001cf10e5710008080018d2565a080300cd640001603c4bc0024a4571c00cc08064670006e4801e08ee9ab0000188056080383303a9248096791a200052332e44002c6c0ecc00d03889a400f008000e5312bdc80920803037004e8080220800aa95d786c81ac064a1404ae080044503ee0880380803b23000968803c08003ad07e26080060343b4000408000df01e15c8018080049d00320480180800bdd001ac4801202a288001408362210000a0803a3c2ebc001e0805ad3002970819a0804fb700571480d8080049301acec801e0806fb5000890800a07c02c00c2,
  0x8006118849c484d6050620002e0801c45094adc804a0801d350033d080062dc32c014406709c0034080014b0f918c800808062410005bc800a077af000360804ee9033e4c803247f3c0001602e49400380802f57000dac800409bfac00aa02ccc8004e041894010015fec4003602a9c00002080125f00c4ac805a08010f327542880180800727013be8805e057b7c0186080170f24d3b081323499a4039e0ddad0022008001e70800581015d510092026654000a081bb80014032c900018084610b0002208090051880001c08000e9071598806208002c515e2c48052238b60003e0801271000c04801637b1c800363eb884002a01abf8000214726c006a081ad070011a080027b1bdc00300804945012cbc80180800d876f2cec80667d314001080801bef0049308036022e1c013e08098f500147880a208001c93834148016,
  0x4cae2c0044080625f00686c804e08447c100048880760800b1527c63c87020802ecd0041b880a87e99d8000808015b501f528803408007370943e08080d93060001e01b7940052084e5f90003c0806e08016d90e3134800a0258f0000e08010a300bd9480a006ae24003608567df0000488032080009702ea74808410ae3c008e08000d308001eb1adc01001408018d9067a78803408001fd04c0b0801a09f4a0b000014808a0a62c800180a1b78004c08003f5006a2080380823bc100011080600be55000a2080d68700178c8094d1390401d6118c58043008020c501ea3881102509d800780802be70275c8805e0802c870967a4800608c373d00006080b01880800004080202d02b1b880122c61e4000609f2271000018801401c5a00136080099b01c80c81582aca540012024fe0004e08001cf0147ac806608004a903d748803c080103f257b00804626b8e4001e0802029000ca88276,
  0x800c5f7bd8d8803c063d80005a080112709126c803c08742f100003c804807e27c00068853a8000e059b7c001c0803aa5032eec80500eb8ac00ea31dc5005ce080007f049df480e60907ef7000028801e080013906331c8072080fabd000188801c0801619019830808c084c4e9000038801c0800287005be08018b3e47000061db62c004a08018d717c470807608118c9004c1480b608002bd0566d8801c080a4ff00108080de4f9e5400080751e400760800dc906af68809e58f85c002e3118b0000808adb9f000020803a080001308000c5699205005479a9f4038008008e98abbb480280dfdf40090501f0c011c07dbe4013808026270a6d74815608006a1126440809607d9e400520803c6500f090800655fb54003608000654d96b8801808003e5666d98801e0800b6506c06c802008008150029a480480d0ba400940802e85092a54800e083b7bf000068804e2cd5fc0070,
  0x3adc0001261b8cc0036080157f02d770806a08016e50229d480c26e6138001802f2780006080416b00046c805a080023b0a31a8802e12000c01a60800685233ec0814808000d31747b08102102dbc028204f5d8000c080136703f9f0803c0801c8109244880080800065054e988084062600001008003590f036080ec080549d008e888078080b647008ba88024080743f000370805408003770074f8804eb8219c00e24c6b780018080026544f4d88042080025f027d2c806e0372b800480804f0700089880521cd55c00ce0801e710008f881f008000893d35788044086799f000100800a080002908006fd0ad8ed0002ab2fc8009001da280034080041924e460805008003734aeac080660813af3002ffc801208120d7000910804e063ebc004210645003face6b2c008c04369c01aa0803b530017b08006082b64f0008548030080975d007cac801008005adbe7a24805a080022d0a2510800c,
  0x1e72000362a971400c00394ec004e080004306de18802a08bc5b5000054801edb8688000e0802b330074fc80661abc60000a0802113001fa4805408029050032ac810a0502d000fa3288540176d2e53000b8080004f08c4008132080183700ee4480060800cc7008bb0802a08002c5024924805c413c440024023bf4007627ea30004a08020a10971848012b4e94800a808003710800481011039007e080f043005dc4822e0a40d3900001080640950c91000018806008c3155000048803c08004cf1b1530809008000f1080020b00ec710006088eea70000e4809c082f3bd00036c800e080287501079080220805093000414805669838000540275980010080050317d7c8804a65308c00fa84d6b0023c08005ab004e8880603cc5a801020800f9509a6248016034d28002a020e4400a8080232906efdc802a55d850001a081089d002dbc804c080103904b26481980800e4b047eec828a,
  0x8009ef94babc800604d8080002234ed4008e08055850005e8807a10630c004001d16c005a18bd9000180849a8f00006080840818cb90000d880140d811000220800c9159c0948006080023b054a20801e080254b0130bc805a0806a7b00df5080186b1300006608085ff008214801e282288003c08000df08000e3052f8100084caf3000100804945001ad0804a0649b4002408038c906d94c80040809a91000e1c801806824400a805cb5c0008a3dc74000a0800c9d62abb880180800acf532338802008f379900003883000800b5700431881ce569a5c010808307d500057481c81add5401f803f0ec00a6080016103b220800808087a9009c5080706e3fd0002408009250029b8804e037c8c000603420000a80cfe700008259ae0000c0804e9b001268802e0852831000054801e0800017080028d1052d1000c08039eb00c198801e06435c00440816999002c1480fa,
  0x80013912066c8060080006d022efc80488f178c002a2d066000260aadc4001c08860930000b480ae060b40006c0800bcf002b3881b6080e095000384816a080009517fba880c60802afb06f55481ea080614b01957880c647ee54002a0800fa70075a8801408017f5003ac08012086579b000134808849f83c01ee0c9550005e08014cb22b684822808785dd00008480260801b83000a5880060796b4001e0802777000b3080220806cfd005f4c805c08000e90321948396085bae70000388114719d4000060802d610075dc8010080082100c1d4801808e7629000054801451031c006a080004708ef088054068ac000621c6a6c004608009550fe0d080300802b6d07f350806c01b978002001a248004608002bd8863148014080029500bb1c8384080011b9b5dd4811a590438006a080cfc50042fc807447b0c40040080243d01b1a4817455a7e4013a122b70013e02f8240028,
  0x80052f0800565009ae5001c080dfc3001c74800c0800115023f048096080128f000d50821808024fb0193c0808a0802bf3000c5c808e08008cb079b30810812210001b810477001260cb2731000004800408570ef00020480060801d530d0bf080480801a51001fe0800c0842b65000378800c08020c3002b50806c070068004e080405d003714804808005d101335c80245a924c002a08000710b68508054080125f000f18801ac3fdfc00280800be10308f480867a3318009408011d72943f0815e08181db0000d48016080010f0193c8804208001f7437b14802c0812ea500395c80300277fc013e0802a250109f083840808893004df880ee0c3c2400062e2f60005616c4fc003a08005cb09a2c080546eca1800060801f0f029b2c8038080163309002c804e164600002a080ab0d0017b4805a168e6800c408016d30040b0805a0457a4007a08002b30071f880c003bdb800040813705000540804808008bf0059108036,
  0x1361480334080007108002410396610198080510700bbb080d80801edd04ab8080de02e554003e05c01800480800dcd00a55880063e09a40072ae8728000a0859acb00009c806c0805dc102a45c800208008bd0180c8806008004d500a208804008001af080049d01d659001a040f240016727458005a082db0500006c8026472408003c080da8d000140804e031a4400222996a0016e31649400f2258fa0001e080069d042fa4864e08066d1005cc8803a08012b91ef4a480087c9f34001c08001df0097bc80cc01c6d4001a08008dd0101c0800c146ba8005e0809ea10020ac800869b294000c08007613b05cc8022025c80007e01f76400260800a8101a398815608047a50039648022d82028000c938af0009608004c1008f3480e49ca014000c080031d07e6e4809e7e1fd8000a03450c00360801d21004278801a145e9400104ad6b40014,
  0x801ecb05c5b0801a0807b1d00820c8154274fa400480345e4016a081e8b30004f082c40f75f8009401cb0000f20800cc7006f2c801c080443f03621c800e01fe38002a090d040010080002508001190d76050012080d40500585080aa01f99c007c080018d100a94809c08000a33c2d9c805608057ef00040080580800e35003ab0807406ffc8000c080020b19fff080160811fdd001c44805a4cd61000b40804bf100229881f41a7ce0010e0384ac0472080013d19afa08036b7e69400861a77880028080011b403c98801408083b90002b080060f18dc0058080205f00261c800808002330082b4803a0800e590023d080248306880012c8448c00440800dc713eaac80160a3d7000080800cb5003d40806608003cb08008ef003cad00780800a67002414808a0800ffb20869080b20800f59014b7480144aa5d400e833f0cc005a08009c70d3fe081d00800a7b07ec4080221b1284001a,
  0xc588000300800dcd00c2a080304f1640000c72a2a8005a08005a7003bac8026080006b08000f110c1d9009448018000a20800a670060cc804401c5dc000c08f29e3000014805e0800611050520800e04e0ec005e35ec68001e08008ad058be4809608004070b00a0801206b634002a073908005c080a075001cf080a608017cb0012fc80c00801cf300a04481b0081387d0002dc80c2085715d000040801e063fdc000c050974002a15df4800160802335014c34806208021850028888048080259d0005f883a2082a23f00028c8252a73c9000180800241044380800a026754001e08d1500050539150006408029e9001008800c0805beb00e310800e080002b0626e4800a080ab5b0004808042081553f00144c80082ab53c00b20832a53000168802638479c02520803419000628801c080023304362080d2c55a94003e080069d003940800a09507c000c08002bd0094ec8012,
  0x800647034e90803e1daee400420800cfb001e70801808001332d5d40801608049190233948044080475d00069480640800a75018b4c807e08006fb036708818202d074042a08003c702eb30802a08005810240b4818c3653ac027602d31800148dc970002408029d50226888006080064d08c4c48030080139d08603c8016080050300a23080086863800036132ebc001615faf80092084b185000334804e09d1c2300000880100f03a8001217414400240818017000174800e080100f00ae80801c36292800d4080b11f005f60803408037c9063528809c0800049080044f0a8c0100e0080a105002240815405740800360800053127944803e021bb0002808001cf4edc2080320837f1300035c81740800281026aec838403c58400700468b400509ba944030c08003fb13c204801208002dd08002f901c031002e05a33c001e0803e810007c8803c720540001e1124dc00320804fa90025608010,
  0x85880000408059f500088880800802acd004ee8801891cd68000604f1b4002804c7ac001212e86800380800fd3007988832408001990bbbb083e808636f700024080a401eaa8000c0800f0d0705a080220805243029ed4807208404470000488024080089f00c8d0800c0aedf800480801d5d1555f8800640145400420800b577671a8805603d4140034080036d00c87c81b8080068303b9b480160577c8000608002dd080037100b9dd003608023290cb0108068028e400016080055d0c068480180800c25002ba4801e0801b3b10be588044080017f01696080122770cc00280ea54c00863c386000ee082e87100089481ec0862837000234802c080411101b67c8084351844005425526c00f40801ff308fd3c816a34b4a8014408025cd00b020809c0801f85021b388018080017b080032b030659019e080e6110027f48040aa38bc00480800419016d348026080178d25dc20803a08003551a5a04801e,
  0x2373ec0046c62058003c0810d3f000f90803c078198001a080356f000adc8052080033d1c0ec0800c257b080006025314003c0862a400ae02ad38000eb9539c002a181f280004080001763d89080620800ddb01835c81d408001f700e68c80fab9f550007210403401445e0e240006080083f0023b88008100018503fce8801c0800d8d1574d0803c08000d308003a10540d9000801bb18004608005a700e2ec80201339cc005802be9c008608035990023e080460809b170017f4847a0800a970077a0802c0800191116128802e09de03100000c808c0f937400220800a6703a650803e08000b3026aa480240dd93c004e081ad310000b08034080132d0916688054080fa130002a080920804285004b8c8018121c94030c0605d40028081270700015c8012bbe9c00048092dbdd000030807e08004631885bc8026083096d000178801608468d300003c808c080122b0290a48012,
  0x804e91000960800808049df0008908004080027712e02880020808cdd00a5bc8018c1c0cc000a0800869134f408072080290300081c800208007d31c0888810c0800dd3001bc0804408f3680184080089b011d90802c08019b500095880d207dcfc04c008239d70001148002080035b129fd0802803b2e0005a080052f003174805c4ca1c4004608005d16fc5b8803c080001d0eb83081e2080609d005174800a0806dcf01069880440800617509ff0802a0801273001ef4802808046d3002d5480d2d4f8680024080003b0d7a0080142377d8003c080144501e820803a0386640032019a38009c044470003615b0fc0040080289f019ddc802630ccf800640801529018e70811008039eb04e290818c080157f01f6e883a6708f6c00560800335015f208028080155f0032d08050086cd49000130800a02abc4000c306114008c29b4a400963109c001f20cd4fc000c080049308004eb006a7d0018,
  0x17092800247043100036026b5c015008e0ccf00003c84c4055c94003033b57c0024080986f005e54801e14c528003c0802e6f0028c080403c62400002020a4400540437a40022080001f32793081b20804b8500083c80a208011fb00d85880360823dc00040efa0c00d20800f4d097230800c0800dc908263880740800061080008380c691001643508400080eb7bc005a080120d2360e0807603ea54001a0800239010580801e3fa66c0028023afc00560800c7700f758800a0801fe70304bc805a080134309c180805408003fd037ff884b808012b503cf5880a82cd32800dc3da5e000660801093007b9c805a0801e4f000c60804802c3100014080687100f03880220260c4002a08009f702427081ac08005d508855880340ccc900014820c58003a30e1b4003e1934f800e40d247000ac080085d2fcbc8800e080141b04aa44802e,
  0x8002f500bf7c8078080025f1abe548494080375d011f14801c08001f7720ccc80140df00c000c6d6d74004202b9700022080e1bb00261c80380feffc00820320e8003eb7f19c003a0804ad500e658806e03843400160818f370001e0810406cc28021608469e5000044804e085034700035080069e0efc001015dd040006080800b0038b880c60764dc002c0800047076484804cca7a84000c080044f02a60c800808bff870000a480400806f0d009a14800c08000e501a19c807808006470132b48164cb609c003a08000c7041250804a1001a401060800233060b1081dc0238e800b402779000400800313b51610800608000a702d21c80e61a484800f405265003060800f6700204c80a208127150041a08138712fb0003213e974005a08001c15da8e880060cabec0004080189d002664802001e56c001808320e7000134802a08005090046008004,
  0x1ef87c007e0802200138296fd002be0800377025b5480c00d964400f0113cdc034873da9c000608006bb0f6798802041a5080030080ae23000398800c3ce20000700800a3d006420801a85703c00580803a310268bc800e09575050000208024215ca800060815f23000854804c080804b000a1480620800469036a30803c1db22800600858dd5000038810c3f16e000c624fdec0342080035511e47080f60517d400080831a390000c48060020b1c032e1e907800e608008150047748018084cce700012480249f5adc000a08004bd00b460800607e36c00540801df903662480740809fc700d204804e082abbf0000e8805a03034c002408140db00027480a0d8f63c002401ade4007e04b7f801580b042a300000880a81900e8029e0802beb04485c802a080064d8d2fb88024080e1890057308026c666740004080fa6d001c2c806c,
  0xa6d454024e8594f000340803469001068800e67b08c000601c660001808003d73aff90801c0804f09039978801a5bda3400280800e09003edc808c1a8f34004c02d2ac000e080044f07ee98800c0800cf7005a508046041d84002a0219f000c80297a000ca0800e7500be4480060800089172500803e0806ceb0041cc802e080006703e4d8847029e2b80342a4c13401c808b013d00005c8040080314301d01c800caea95c0002080c59f0033e8801208008530033a480660763e800340800407022bc080120800acf13032c80120804a7d005e38802a081f0e700009c80143b8c0c000ab6a8e8001e6d4e2c003e080062f008a1080280803419009de0801a08001f7007e2c8082046668006208030b9028c3c800a0801b590f5a3080240800e8707c7888024080006516b840802c0e3ed8000a08a4d4f000024806223b57000521c4dfc004208001d30800463007e190066,
  0x801ec10368f8807665d804005402118c00a8097374004855b81c004401b1fc003001ba04004608002575c8ce0802408253db000108809c08013eb123720800c08028210030d88024ba4bc00174052f08006e06b13406c02023cc0060080025f22aa5c8046080049d420cf0806c080ca690071b8800208005d1003c4c801e0805a29002798800604d95400049c495c0042043f800012100002589cae4803c0800581002a54801895ce5c00320ed3b000160e6d6c001a06be900048080010108002ab02d221004c08000e30552188002080d82500044c80787e33bc0028080041b00b07c80a80800167080017f00c9e500060801bbf01c668800608020770362f48054b0e13400ae0b19a8005c08002f92135e0802a02302c0034039e6400261a5408001009e358008449a430014c08009ad00342881d808039ef00652882100837297000048825e,
  0x834a20004a0497e406cc0814a1d000d4c800c6c95e4002a125d88001cb0fa90006e08034a502f9cc80fa080010d02e6808012175c5c001e08005db623ee0805008001152835808048087f969000050806c036a28005a0d330c00189c06c4003cbbbfc4001008692c500017480b06a594c000a045348000e0333dc001801f06c004e08001bb24f2c0803a0803d3705a54c803c0800e17105bf4800e0816f2d0000f88024081d1070004d080dc0815ba1000948800208097390020e4804608001eb04acb880140800a6300ed808022090a94d000024806808dc64000a08069830002e8803c080a21300066083ba08004a90050f4801403b68402ec08012730147e480e009798400c60800aed0420a08060a374a0006403ad88000208075eb0083a4801c19b8dc003208086e90006c8809608c7129000034802a147f0800120325fc00520800da3001b308014,
  0x13fde400580803d21044fc4805a0801d21000d808018068f70002a0e0034002408037a900cc24803208325c90002308034080a28b006eb88026085160b0000648078080011b0ecd4c81021d6be800280832e4f0004f8800e4307cc00060a49421000010800a0f0984001a08003fd00cb7880280923b800180c6e88001408cdc750000408016022704005a0800be18552a08026a6c9b4000a08022910fb10080063e433c007e035c2801f4080031d1c4710814e5ffe1402160544c803e4080001d08002f92b3081005402e4e8001a080059901a8cc80a608011fb001158800e0800cfb03aa6c8082adf478000605f2bc0008023ccc000a048fd8002c01a2d0008a083b11f000154800a08000b3262fc88044086a12700020080060807f79007eec805a06bd40003c080290504df7880063563e4002a081ad2300195880123dca84004608012b5013b7880cc,
  0x1efb400087014ec005425113400640800577002ba480b4080119b00162c809c0800b1b0015fc807a3ff700001c20fe08003c01f410001a02007400043a392c0002080422901a810803408002231d7f78803c02b47000060800bc3881c1c824e2019980004080ff7100018080082a91d0001c08c4b0100001880ae04d3f4005040de2400648cf82c060e2607b80030080082104f9488016060dd400060465c0001e03854400360800653003648805608001cf080031d0088350022080003d1052b880020800fe916174c802808009a30e1894800e0cb668000a0809da5002e14800608127b70045a8800e1f12fc007c0800cb500156c807808001190b607c800205a7f000581090200038a2ef50002a0802f7d002224801c080377503b0dc805c0253dc001808a4c40088405dbc00c8080015d080044903839d024c080083f0cf3ec8570,
  0x32e940034080011505841c801e08006df2007d88020026ac8000a08001e7008e14805021147400e4084111900008c8034251fc40038d0f07c004249ea90003c082068d000cb8803c01e2200042081b14001c0810e77003c5480c81d674c00aeb1f21805b608cc55700006c80360801c2b02cee080380804289001df080240800029067c28804608004630673a4800c083235d0001ec8062080c3470035c0808e0807a69000fe48084433a3400560c341000d208001911d135c80120800f530012388024237fa0002e0800ffd0a599c806c080048b295a94800201ce08000c7768f000101cc95000cc0b6e9800120800a31002094802c6da22400240a10b2700001487200803e0903aa3c80540808a79003904805e02df30004e028b54005a0813db30001e080140801a8700831880be02cc7c001808a50e5000084800e0815f67000430803609c570300001c8058,
  0x1133100038bc5c0000c00b9380000a0cadac00425863c8000608002f9004d04804e049440003c0d2af8022e16ae2c00e407d844007824816c029aaf09800032080061766efd480060f46f0004e33259c007e08017c913d488801c08004630039c0803e0802ff901388c80780db38c003a0800685021d20806045f12000680801ca5078b30801c463f98006e084f98700010480f00819495001c8480122387f8003c08001af6c3bc0801001cce000d24b76ec005608341db00005080a036f330033c046248023408001fd0093f08038041240006608012c1007ef4800a0802011128d60807a080041b006ba480de0800aab0099108004084a26f0000a880601ccb4800147e28c0001802449000520800f7f00459c802a082ed75000198803008004d57acf88804408000b5080076101fc310096161d64001e3240e8001e,
  0x807d5901540c80060936b67000010805a080394d000824803608016930e9f50807808267bb000220815a08000e529714483860b8e2000fa1363d4003e0802c87000fd0803408069c5000c18808a0801387007cd481fa312640000c080035f0157e88028150c48000e089d5f1000074809c03e9cc003408011fb00579c80c6042450000208006f764801c803a080059f1e6978808a042bc4001a080079f7874b08040019c500054080047f003cd880320bd10fb000004803003c17c0066080478301fd08803cc06ce0000c04d4c8009a0802cad006e0480d2080083f1a3730802c08014e3047708805a08f294011e609a68021201d74c04320800577004d20815601e05c00047d90f40018039d74005c080201d073c34807e08be615000028803408000d30544e0801208007eb0c545480022bf0a800643eb290000c0811255000108805608001b7566314803c8bee6c0022,
  0x8172670000c48390080021d015acc812608106d9003e0080580f1350006c02398800dea8b4cc00a8024cfc02b2b1aa5800ae06db9c00120aafe80044080012584b20080300f472000968e9fe4007e080b9f90006c8800a0800e2110f07480080802063033c7480640800409008f04802a0805563006d08800e0811c1d0017cc80e80800c9d0d4904802603c8000010086128b00012081ac0802c39002df8831e080017f0c731c82dc03511c0010313efc0014080181d049ec4801603b6a00012080022d080033b008e2d001a08032090078f880280823095000cd8801241ecec003c08004930099b4806e0813d2d003a0080b2080006108000f103672d002a08011d100e3b8806e08009251841448046080110b0084608030025f80001808005f3d087508044080042d16bbc880640a6b0000425238cc002a080e45300115880e0ac4e1801540802831002f40801e04eb7c001808010c1006834802c,
  0x440fe8000c0d41f00002080017b02d1b4805a08001df0760288030b181f80028080564d0035888002a46a94003603c748001e685064004803343c00e808000d30143dc8092045b180186871eac0010080015d00faec811c0801c2d00a114800a066720004a33424c01c008002f9066f6c801e08003fb85485080081ff9c0000606da54001208012972cc2d0806c080240b053ea88022b3562c0030080170f00126c82c608071ef01b56881ae134004000c60ef1c000603973800147d8ca00066082b44004e3fe468008eaa6cdc01020c94c8031a04b3740046246ca8001a080774b00440c80120806ddb007340802e740f940044080156b05dfc480600803be301080480c4055344006c0635ac000824da9c000a0857271000078804a18de8c001c0a77cb500000c804e1800007342ab0c062,
  0x379470003e0f041c002e080025f08fd788006082af5b00036c805454104400201bf184005e08000c1015d988006080483d0086c4805a080074f00331880260803a4b008e4c801806491c003a081620700124880022eb8ec00280ae57c00aa0367f00048041120007e09dc240028080004908003131d3455003c080024101cd7c80d43e8b8c00521a4990010a080179f002e0480460211b0000c27e6b8001208000170f5154813e080055102ede881c8080024b4ae00881a4080035b007c2081b619fe0c006e0471e800120800c5b1e1324804808004073f1c94805a05cd1000065580940060054bec002e0800059080010d139549001e06b5440050080051b00f1f48018080c98f0002cc806a030048006809ff6800e40800b658d9770801e027acc002a0803f790005c0804c049bd8042c080a7d10001508014544b58005a31adac0016,
  0x13f59400941b1ca400de09a46ad000018812c080022d182ac080f00800fbb55b7e080680803481022570807e02284c00040800373018c0c801e0ddfd0004808002b33f00c08120037800038403d098018602e14c002c0818c490002fc801e0800f670425c8804e0ee96c001e080004903c280803038506000cc08f64d500003880120291bc000c16852c001208010e7006b08804e0f71cc0022084a67b0000488030080006b030228804408008e1018520803c0800463080067f005049000c080004308002cf044a71001e08003a108869480a805987c00180868243000094803c088a5d100001c806c080008b08003590ada5d010c0decfc000604a2200054047aa8002465f2500012b96ea40008088b205000104801847b4ec0030080d53100068c8082080410b034bd880560839ef50004dc807e08009597a0840802824e9d0022a3f49fc03e40d7fbc022208001bb080043f00f41100a0,
  0x80cf4d00108880540809c65000740810e0803c4f001d0c845a0807f430008d0803c031578009c122340001e099cff100000c800208074e7000280801c0801369033fa88068c2cb88004808037f70006c8804c0800209694dd080080800d1302c840809c299ee8000408001eb014700802a082e1a1000474801808652c003c0805bc900351c804a0801619002e30813008fa90000c08133010014888056080f5c90008d480300802b2701f69c80480844f2d00008c8066493bb000465dab8402900803c5b0162048064080055d01407c81585033d404660809c9700072080720800119d823dc8026216bf0000408001a5031db8806208047350100e4802466d9f4000c080017b044e6c801e08000b321bd588058080023b69a5d88036080097700570c80500806e93000cd4801e06c4f0003008e38d3000050800a0805d410008ac803c08000ad0194c48050198c8c003c086f295000104808a87e2e8005e02c9040020,
  0x800a390f77e0804808058c700331080100800119117c90800e5ab92c003c08018df00263c80640800dc907f14c809c0801337005064809e084ef73000160831c535698010801d148017c08052e500086081541eff18003e0d3aa4004e0808c99001060805427ddf8017a08083e90028dc804e0800283023968801811e9d8005a080c22f00034480340c2cc40024082253b000ce48066080010700e5c8803c4caf1000146d7638000a57cb1c002a0a3c8000e4080199704dec880502ca638034802f1880070080016f080017f01a2f9005408007c90345008018085d8c3000030803e08007bb1e647c800a3cc3c0001202379c00785ccba4005a6840a80008080047f0069c8801c080025700c9f0803c080103900d66880427e720c026a08005a708005bf0070e1005603676c0046189198010a673e7c0004087711d000024803e080152b014c30804e080044517746c8006,
  0x98a620005a100006d097f04808208011d71ea668800c0809829001650801a0800107080021d01e7c5009a0802d1f003438823c0d955001260921feb0000348154080bb5b000f6c801808019ed05cd0c807e6e66700032080397d001d84805208002392a9978830c08005d5024db0809e54b63c000c0802e0d002e7c800a0801541012f4880840800bcb02b8c0806e066b2400523009c000081fb590002408017950d95e88054093c400082027b4c001a1eb4f80004955980001a03ab440042616da801d40800e4b016ae08396021aac005a08cb40001c080076d01135880663fa7dc007208004eb058668801e0800a85ccef94803009aa34025a0800db70fb0a8802e08006df20259c805008002830095248022618588005a0800cbb0013bc800e08ab88f0000b8804821cde8009408014bd0a7ac080ea05a48c0096080008b08000c70a2fc10026080144d03c94c801e024158000c,
  0x80041b00ca808110028420001e08032f900b6fc8034080db3100048c80420801619004f3881f208284b10002f4806e3222f8052801ebc8000c08002951af9f0800408009a31c273880441e3c80000a4e52ec0030029e8c008a028608003c0800407003d8080680cf5b00142afa19c00ae080217d012150802c08010fd039b68800c080438d015760804ed5e974003c0800cfb0117a4801004e74400021736080124080281f00bee081c8080009708000a70590d10048080000d08003e52d38414002819f4c003c023b34000a080177b00f2708044037d9801180800c6d063df88300171168000207f1d400040802807003fe4800808019a30008cc801e0807d9f003fe0802a0fd2ec00b81e73d4000e141ec00024c782f800220527f4002a04ed20004ac4b26c01d20800f290064f8817c099f100072093a87300001c80d608031210028e08080,
  0x8050030061488046080a31f0017c4800c04c8cc002c08725400362c0b70000c0276680004056730003e080abfd00751c8162037b1004aa080ca5b00028c81da03864801aa0485ec0018080174101076c80e8081230b00063c801804857c0018080f763000aec80381a8c0c00246cc18400580b714400300806faf006324806c080031d97debc800c32f06400320802a830013d88022080a223000354800608000fb08006d301d62900020802065057f74801c02d56400e40a22ac00b408260950002f48092306a58004c55b36000da0dbf6403c008728870000c4820ad8ad38005e080027701578c80424fb52800182459b8006008004270353b8800c9e57700080080030500e8d080ca09480c00080950625000014800a080121d253578802623b40c002a0802d6500b798801c080139f17130080740801c73001228802e0725c4001e,
  0xef9d00038130e20005a08767c00160800469999fc080126c852c00f025038c00080800089080015b019b954046041ca00038080675b0011f080040800443017658800208000c509f434805802a4d400420806ca10003308042080210d02d74480b4080011917244c803c080017f198264801e0804c570004b0804e47a09c0020051fa400de08005930255e8816e11a84400420801231007ce88004064830007808013d90052e0803605081400060fe5f8006608001e7265fd480c8084cb0500006480d2080015b080026b012ea9000ad6d18400540800e87001524809606df80004ad0e70c0052023d48035c03c5f001a8080001f08000a70a8541003c080010700f888801e3c048c008644c1800022181c8c00e422d454010208003fb071b5080420804025000b64802c0ca4140006081c9c90000b8804c0800043080006512cc31000c08f71800200804bdf00bcc88030,
  0x8024af08901880de01aaf4002208003f198d768804e0996c0d00002480fc08021d714c4e480440e7b8c002e056760002a080023b0387fc800c1cd364002a05fca0005a1e59dc004e0309f00024151e78015802e5c803be080d715002364826408701170001148038080653f000764801e6c54880034071340000e08044f90468dc802ea309f8000c080035500cc3080780800259044dc080060800907035f04803203eb1000420800241171f8c801c426264003e4f0d18003c08001cf00a8a0800a080427302399480bc080189b000c4c800a0a0200003008004cf005460801408073e700093880f07a1818000c050980003a080002f08000a70794dd00b401d48400080f1d6c0204310b3403a2080091d1a3288801003cbb8002a080a83b000234806608008bf002838808a0800d8d0646d4804206c6f0000e31446402ee081780d001c888034,
  0x21668005e0c549c00328786c8001004f908003808001190d158880840c91c002460800aa901838c824a080025700db6080a408003e5265da8800a25bdd40024bd67bc004e3bd2a000241c70b8000e0804609014534805e059dc0006c19219800d4080e8bd0001c08030c8e2e0000c08008dd0020c8804203ddbc000c0801d69003a348016080040f00ae00803002fee000320807c73002f6c80042d975c0056415e88022e51dfac00be080002908000e909ec1101400ffbb0000c080913d00494880224bf3cc00ae0e6e68005c080189d034e4080e808002a108002f500f5710368081e30d0003e0800a080abaf00c48c8030082fe1500011480e40bde3400080804c0f01526c806a08003a90eca008054221fe8004a080413500055480160800b230082f88050082965f000608800a02091c001a0806997002990805a5e05c40180080c21100025c8072,
  0x800871007ef4812606a7e0003608025cd023524801080cf1c00a808337db00008481280bfa405000004800a080017f03ed6080140350a8008204227c0020080042d1794f4825c0a1124014616747000e8080082766fae0801208014710ba414803e081382300068080100f9960000c87c1980012080019950f754802cb5189c00c60cc4c00070080006b0800107d1e561003008000df0a500080781ab35000540800119042fd881280801c9901551881904874e800e008293c50008f880041bd350002a08118810006cc8026080025709c7d080180812dcf001760801c0769f8009034f8180338662968002e0800a7f03bd3c808071dc64001c085019d00003c801e08015c50026e88110689af800e20800305042624801e08d318002a01f3ec001e080047f01d808808c08001b10091008030080e4550002e080540381e800100877d5500013883808e19c800f0,
  0x1899fc01a4080013908004630120cd00da080033707190880dc3ead500080080023300e630800c08004c106fa1880de0548b4002e080a1c5007ec082040800443005b3881280800295008cc8801608004cf00528c80aa035008000608011390ea49480160800139080068300cd5100126839c400aa03fc88000a08017e9006d44801a3304d000a80820825000220815c0800971147d7880e8080ce470013f881320813f6d00014481f80801f8500c54c805c08b923300005c80300800be101e32c8024062ef4001e04694800160800199b8e53480260f2f50003c080f503000238800608003df005cd4802408003b92d526c8058080080f113c3481380805d79004d1c811c03cde40046080676f00648080c20802cb3005d64806608006536a397080c00479b0027408023a70778f88072080b8070009e4800e0800aab5867f8800c0807cd5004c90803608146cf000a3480280805fb30007d480080800c5f0085e48010258dec00d2080010f08002cf05e7a1007a,
  0x66330006608029230132cc800208008ef027400800c0801bd702c098807c1af5b0003e3141ec000c02bd9c0012080085101d3a880040804283006c30803207363400180806bef0033bc80040f3f5400980da48c00e4a5802407e60807b8b005770801e09cfcb500001c8004080d1030029dc807829fdcc00243905dc001208206830001b080080800af311d460809a033714004e080972b00033080060816f69000ffc801a045170000402c5c80024080a6ab0039c08026539194002eb63598007218d62c0008155b94001c112464003e331670003620bd14000604c1f8004608000fb041f64802a046bd8006c080024b08003350288c100200809a0f002200800c0801087001c788024a690a00058080052f045870801808000290800043068341004e08004454a4174803604b7380044075c7000e408009e3002a5881c6080036d37e624815c,
  0x21b10012003ef1001ec1f4e3805ca0800959001c74809c0814e1300072c800e03ddf0001008006490d8a50804a08002950142cc801e0810d63001e20800c0806ae10033f88054080313900566080960503bc002a08000b3016b20802a080c1090035b4800a08f352700001880024ecbd40006d3d1c8001c1dbef0001477afc80004d2b2800050897620003409c6d8004a083515f0000a48018cdb254000c0800269d4cf0c801e8376e00006026d2c003a081d34b0002a0803c0d8a08000e1162c40030080015d0265fc812a08127bb000498802c080291100a84080b2080007f0cae54801e01e5a000f80801ae30010108018080ac57000b8080240f6a78008ec5afe400c80ca0e40262080089f015f18802a0800ef969063c81b0a8d61404d46790440002080146b003f8880160862140030081a7010002c48002083eef70000688004,
  0x18d5e40050a8af34000c15e4ac0082023ce800060a28f400202dd3cc00b808134bf000bdc804a08d683b000068822c09645af00003083f60800edb006a44817cc4876c0016080003d08002510a26c1004a153ecc00a074745c00c608099bf00ac208032080089b006404800a08010af005088801208002650f6a2c80320c49a0003a08699ad0000e480ec08001d302af3480360801bd1010e6880246297a0003c4d7fc80004a75fe0000e080341307f47480120806053000320801846d2700012080365904675c841a080026b0a199882640803afd00077081ae0801d69003054804a0804bb500bde080f408000e308000e9014059007e080062b0529bc80140c2974001032976c000608008f93023e8805a080023b018984807208010c9111bd0801204aebc006208026dd044f48805aa709a4000a0801273003660803c370398000e01af240030094351900002c8060192e3c008e,
  0x3debc006a4e8d0000600802afb0435c08024333c180032080002981ca0484ec08152bf000eec80c6212ef002760df52c005a03d93000665ae8e4001c088f6b1000024804a0800a7b08d5a8801e02758c003a044fe8001808009ad006318801208016150015e48078216b7c003210df2000280c9e70000666c1a4002a25b390001801d64000a417d4e8004008001c100e23880480808bff001f08807219cc2c0036080049d00f2b8809802d4580004024960001808003730af1d080f214d53c00100800119024c0c8278048df405086a011c001e1760100030080019100c81080320c60ed1000004802a2120c8009608005ab0032b4807cd79d8400682258a40040080077319b294800c01acf4000811c3d4004c0538d4001e0800eb93b4d0880183f238800d817d228002a,
  0x8070ff016ae880c608019c700830480320800665068b288054776e90003c081963d000188804c08000e9012660803c08005e715bf58805c01e7700286080eb63000144836201f5a0008a080047f1c2dc4829e0801b250fd3b0801208af7ff0000b4801e08028d5001770800c0806539007338800208049e7001c6480240800a9f3c7cc4800a30000034ff99880960808fb9001eb48026080e279000a408052080004f1ebe1480300801003033ad4803e080fdc90026c080d208000c717afac800408c643100006c803892e604001c036084010805627400bc081919b0012ac806628379800a0075078026c0800283006800840803943000825323440006086ddab0001e0801e08005dbace32480180802627002c7c80e401e69c001a02cd8800060800a97002ce4803006923c0006080448f009400801008030a9044fa080420211ec009008202c0038090e7090000148064081d801000294806e04cce8002a,
  0xaa5f8002a08000f108003df02592d0008080663100127480602fb5ec01d4047e6c00600831c2d0000c48046080045d67edb080b406166800320823c9500031480d23e2ae000b408038c90418b880cc08005290090a080e8639e7000b00398f0005a08035b705808480120800265072d8880a00806b950014b88024080010105cd30802c0800a750027c8804c282960000608022ed029acc801e58261800301435c8004208000c5d0494c803008009f70af5e4802402730c00fc298c2c024eb896d80388372ee801040801a110d16e080367cffcc0046094335f000018802c0803cf10235108030a84df0004e382ccc00640802b55054c84803e099e30002208003e505edf4806065ae6400440800f3158c28c8036080e363000338802808001af051048801e3df7f4001402e31c005a080303b004eb0801c3180a800022804b4004e06e70800e8,
  0x9ec70004a144e44000408000df04a2bc80261a3ee8000a8b707c00d208037f302a210801808064c7007e608068080032927bfb08052080019902970c8066b29ce0008024c7a000400802f4104c320802408001c108734880a8081008d002598801e08002b300a674800c0d3c5c00300800a93003ccc804202cc70001a080093507687c80c008016b50128bc803a21bcb800de080023915e214829011fe4c00ac08014e32d38f481ee0b33fe90000088024080015100f730801c080085981547880380217b80012080872b00257c808e080040923b188808c082f065000a7080044cbd98007208001854f4b8c806608b838d00004881e808041ef0563a880e4039d00017208039a10210fc8062082f44700045880160800515004ca4805408001df017064801801bbf4000e469418001008041770011e88042081123f0022d480ec084042d00035c8136a76250012003c990006e02d8240046,
  0x1823f4001a0eac68000408008a5111e70802c08075eb0024288040053e6800300843dc900007880ea08000531c28f48446080033b01f2888034080467b0011d08432501474000608096a9002580808408035dd01cde8804408003f50505f0807809010000ae08054df00109c801804d384000c08006170286cc80400d20e40030080021d0686c4801208019db0009d8800e08000e508001370fa25d001e080dc7b003400809a0800641003d748024083517100006c8024080160707f92c803203de280072186ed4000610bd28002808b8a80032080d50d00035c803a07a6400054bde1180044085972f000190805a2b5a8405b20800ed10011388078024a7800220802b8d00d5cc800608001150192788090080005302fc28801e089ebc00060812f13002c7080420803995002a2480500801a511651b4800a09746550000188014099a90002208001f3031d4c801802f5d4003e08008050029808028,
  0x801d35148ec48100080042713f77c809e086b0ab00003880a6080010f020154801e080017f022350805a0e7564001a080565d006dd880520816e5b00192c804408004eb08005570047a50036029bf0005a0888a330000f4803602041000fa3061bc003e21a84000040d16e80018080a2bb0012188060080099b006228800e08017bf03f1ac8064034c5c005c05f884000c080156503aa448570b75d9401c208f2d95000010800a82c8fc001208002cf00fa98815e08363f10000f4810264b8380016c92b44000c08010fd02badc80380806c6500035c800c285fbc00100800e95003a448018048204002608001df0642d0801e08017cb012c6480040801f75008a5481e61c1c40004e0800061080006d05f9dd00060199f8005608001b103e1ac801c080d069003abc803c0800a9f01b654801433562400160800eb700b38880720a8e8c300000c804e080f661002d4880020b25dc00880800b3f00c7748054,
  0x8015c102350c800a454260002a12c474002c0823d91000ee48096080518f017798801c1789b000806639b0002a10fd5c008e08004431aeb60806c120df800569df28c002808002699a49648066080006d02ee008030049c20006602880c00840800287130fd48006080064d0054c0800208041e70312f480840800a9f00608c82c80804289014d3c839e0811bdf00368881420807fc9000aa4810e0802225003558806c080079d009c90801201a19c00722c39280008080049d011878804e080aced000d3c802a336d780072080722f00343c8012bcaaa000b230c0b4000e0801cb50949a080424c642c0028080051706e85c8012080022d01d298802a0803c5b01b9548036adc3b800080b5e88001208050d50005b480220800751002af080aad0900400ea080044300cf98803408006530691e0811034d80000128a2014028008020b10008ac830c0802f4501a3c48158,
  0xd4ee00096080037301a0f4802a7e2ee003c638d4a401080a1514000208000e5080013d026541001e08053f3000524801208004e1144b20806c08012d100566880120ff05c00362f8d08002408017330e18b080240803307002e4880240808d370003208066080010d080013901a23d003c127d8c00700801139029304829a08000a30bb3c880140800427012ca08046080095921f534805008004a900562c801808141550000ec809c0a6b1c001e08002bd03a5708040020310001408006f102bdd88010080018d03ee6880480872e8000c085862b000120802621590c002e0801dc500be38825a0804bad00b2fc8444a38f8c004e0800623014320802a0803acd00a714801c08002931aac0c80120800097017970812608002ef0523a4808a168870001202229c001a080269f001318801e0803c17027a64801c0f807c000c080062f01026c80544a1054005408024f50103a4803808019fd0493ac801608012471a1a808026,
  0x6b7a3000ae6214f400c40864beb000084825a080017500dd18806408003e50428108300080137b030e70824808004a95e2160803a8f514c008a0efdd800021740bc0012080096b024ad080240808587001498802808064f100f1f8800601b06c00b47d9a9c0054080741b00078c800602ab70000e239b84006a08002aba2378080180247500092091a04d000014802808008e9006aa4802c0a3edc00180807a9f00020c80a208001af0a5190816c08b63ad00001881dc037280000441a858011c0800c2f02894080de080085d0086ec80d0080cce9000e9482a008098510007bc8020080144d01483c801008007cf04ad84800c0809e0b0001a4807a05e6b8003015fec8001e08002f9016e2c800c1a3b04001208027a70c9c20800c08007c30083f8805208000c108000fb3528cd002605acc800f08f1e38003a08000710457a48066080ae670074588014080292100c8b0803c2540a8001c,
  0x800e1711f5c080160839340096080098901db0880320466e400b80803373044cf4800c080429700290480360800089124a7080ba205fbc01d00832e750004ac80be9178800062083dd9f00025c801c085646d00003c8032082987f0006e080180e7eb00060532690001c0366d800200801aad0032c8803a02921400360802e97000768802610000433cbe64809a3639a80212080024100b6ec843e154ca8002209078c00120803ebf024330803208056e70034cc801608002652121c0804e04a97c00de12736800a408009d900836081a803801000120236040080032bfc00242938ac000a080655f013890809e129b440016245868001e0807d6300020480060800137072ba0801e0a4fc400148e2b3c000a2785f80002027944001e8674580012080b10700044c80040801565082fbc80ea0800a21947a18805a9c3f840032,
  0x58fe00074161bb8007c080510b006b40805a04e21c00320800c5f002188818c287e10000a08003475fe23c801a1a0fd8015008000bf0def5880d22608cc006408002232fb50c80080350540040080065b04a6c480060b0a600078080046307e150807e8d0a8c0012037e90003008032ed00195080503344b0045a0800d85002d9c8018080138711546480061d9d6000720aa90d900000c80561437b00022254814006e080b38700083080cc08005a71e8b1880fc20686001f80802cff0019708046080025108002810107c5005408029a700141c801403ef2c004c0a0194000e184b20001008001b10a1940802a08123e900099c801e02c79000840802ed307d9e880060a8a8c00240220d4001208029870b0430801e08181ab0000e48002064750001c08045f7006b28805c09b18001a816557000ec1f1458014e0803367010a1c80fe,
  0x50a230008e0f5e2c006e0838ef10003588024d98010020808002a1023c40806808017090f89b0804ed926640004032a540018089c0400500803b5f015484801e163ac000240839480088080020908002e30108d90096080009d08001b70499bd002a080028d0938b8806608055ed0075b48008080f2ed0003ec804c09c4a4300000c81d6269cf802ee019fe401aa02228800060247ac008e080045d09a2f0807808035bd000d8080aa08004cd229a9c80c608001d308912080280802d1f00e5b080fc08025ab000c78800c0483c0001e0800a3d1375ec808a0800a49004ef08006648fcc004808001252656ec801408020330278e480360800bf51f27c0803a0800c890176dc801e080edf70023708062080009508002e702e61d0004080132d005c4c806208005090c3680841803f570001e08000bf040d1c801e08036d1006a68808a0312e401820ea940003cd89ad8003a08016a9058fa4803008046270023dc802a,
  0x810b83003fe0801c080390100352880440816e2b0022608012050bc4007c12a88400260ec3d8007208013ff05b384801c08014cb000aa4804462e5bc0030a784d401a40801a4d1d2c7c819e08007cd21b710830c057728015c11206000946bf178005c08054a9001b808094080041b00f76880c85129c8004c083d4530001b08024080049306c8b8804808000470535f8803008011450014288012081224d000cb48042080120d004710803205a9dc001c080019907cc8c802408fbb91000054802a080023b0ae1c8800c080110523e20080140b1f98003a080337f04bce4805a1bb250008a1ddaa4003c080044909fc6c802c08091bb0123c4803a83f74800e004d13800240803ee1027f108058080268f0022e0801e0801e4d007794805a080010709cf3080a4059d98001c080abbb004fb084f408042890084c880881fec7800bc080249b045bc0804208ff6c007c01ee6400da,
  0x800b3f012b24801c1057ec00601f51d401dc95bc94045408002e303fb7c81c4080002b6aaaa4801c080266f071c7c80a2056e5000020803ec902a5cc801c080005904dd3c8030080065bb176a4801a08900d1000080801e0805a850015448102080033500584080240b36e8d0000088052049e6c004e08012292f1f18802a080cfb500099c804a3d2dd000360816ae3000d0480703074c4000e08014710aef58800a080092f0c513c8062a9fbd001fc08185cb0003488012027684051608003a910c5488276086763900021c800e352240001c080038faf7298801408170ef000220804208004ff4454548004042e7c002018000110d6ea4c060080152916eacc80b8080004f05fc0480540800b6500414c80367945b000442d6ec80016080132700372c801e0801d09067920800c08060cd0073f8808c0802f7d02add08060080183b142fd08028080005302ec20803e02365c00421fa7a0003c08004076b99088024,
  0x3e4c4006c25ad74008e08010b100136880a808e404f00001880da020ecc00f008012410017fc805a080038b9f3670803608036e901238c803a080059303fe1080300f6090006214a3a400cc0802e7f001afc8124067524001e0840e550002708062145c3c007626aa2000120800cf1001ddc80a4045e74004e0faa78002a460b6400a601b408007e02796c00a8081174f000eac8060082ec1f0000fc80fc08006a343bbc483f646a5080044081fd2d000100806c080013d5323488054d2f8800022080486b001b84800c0800fd12d344480861d1548001e08003f15280a4803c4a4404004208001df08006fb00cda10064057468002c083888b000040804208000970ff7e480300800b7b02f494805a035f3800900800c410034e8802408002dd0079c08010080007f2519a0801a080501d000974803c080050300a49c805e0800a13808a28807415d9700064307398006e,
  0xd0641c0012080124700166880120801e710066e480323921a000d008000e5dc260080240803c6b0066188060027b28001e0802beb0a5474802a032e98007808003ad010db8804408006a1003d9080041bcf48002c083c4030002b0801808008dd1d9360800a081aef10007d4804808282e50002dc803608351eb000330802c0804111000f0880120a29357000014807c303a5c000603a8900014096a7800220800c310afca48054080080f2a93e4806808040df000c6481e0135c8c004c080b0bf00075c819e02d3d8006c081456f000780801408009ef0389788072a600c402ca09fe60020e1fb804001e804228002c08152030003b080360ab50c0028940a4c004e7b2a7800260806887008e5480a2081a05f000d4880463426b4001e080003b4b25808012080357b03b8748038080037305e48c817808000a704223480aa088845700002881bc080166f043c308040325170001a,
  0x3ba5e400c474c0ac004a080040703302883b445aaf000c624683c00ac800cf4002a0d94e8002c7e4480009a858c3c000c080114506a95c801208052a500beb080ce0800b930185cc8004081ab4f0005ac80086159a4005e111120001e0801d1b03324c802c080137b00c8ec80060800679014c008028080048100d650800ec806b400cc14624c024608000e907a6308022080238303bb74805a0801b31000a98800609a44b100000c801e91d3d0017a1d00ac0030081aec009608002c508004cf0134710054080005308002ef0b18e9008c16ff70000608006df0b299480780b5f0400ac080037700e64c800608002650556b0803801cb2000040801c13045468800623829c005a219798001408006fd10a51080220a587bb00000c8188094a1ab0000148046a54fb0003e281944000a08000b5080016724fe4100080800f430c7d30861208090e90004848006080002908002330f5c81009a,
  0xb398400481dbc9c006c0821c2b00107c83de03504801b60824d3f0002a480161807e0008a08a607b000084800e0b33f0015c08016db00917881020800a8101c79c801608015f70031388072080222b001c2c803804b884004608003050f28c8805408004c700b880801a08015c1000dac8004080a543000bc48072152d600024080043f45edd880060400ec001208019331eb8f880060800d790017dc8036080160f2a4ad0800c08007791efd98808a0800095023724805001ea9c00d8315d3c00c60800a135d3f8883c608030c703052c827a08039eb0009a8800c083e5ff00009080385bb620005e0804fa5000a5c8068080055dd86dcc80520800043080017547adb1002a02087400b4026b2c001e0341280122087be63000034801003f9840006429648006c1089f0000c0815bed0000a8802c075880002aaf2b5c0004082986100068480360bef6800860805a13011bdc800c,
  0x64833c001406f07400760800989001ba88036031194001e3dcb3000c6146034014608047cb000c38811e3d329c00f0080150500123c847c1643e400ee0801307000e88800e021724003a0a55580098080009708000e903542900120a4054002a08086c5000b50807c0823f15000dc8801461fc30000c0955735000028806408008dd004470800c102fa8006e08006414ef59c81180800bb76dab2c801211adc800a2080c205000f6c80120800b9b273a80803e0c2e7c004e031bc801241b6ea0011a04d34c02ee7445d003aa05fa04001c41463c001e024b5800121801a4001a08071c9000a308072080079d02866480180808a770003648042080010700ddc88016082b9a500030c80080b7e11b000004800c0a5e740078043cc400461da858005c080028701baf080e202cafc001e5fe170006608784570000b48014,
  0x2b20dc001c1545e4003e058ca0000c0800ddb0b2e68805227873c006c0449dc006e081c5a3000130811819d58000264c938401da0803d7903aa808648080029303d69080a23005bc003a080011900e1a8800608007f79fc8048042080f8d7005dd8801e097a30500000c8038080121f00ed44802808000711176b48062080257302d2188106080078d22671c8008080008b06329c8052080044f2ba958802608005cf003a7c802e0806839001080801208240bf000174800802c77c002a0800a9f040298806c122e60000402cfe8007e08004ff7f317c8048082cd3b00048c80ec080ab0100016c802a08008050064a0825003dec0017c08002bd386f78826208000b30800779015445017c04690c003a0d3e78003608010c900404480320a93480024080013309218080a801b250000c0802e3900926880360802f0b0201f480220816c8b0001388036243d8c004e080074b008ca081040868ad70001b88016,
  0x826c1b00028080a80851b45000350807808006df1367c0807c08000b505b008814c092ea9100001080220a5194500000c80900953dc01e8080d2e30031c4800a825bb8003e052b9400f03ae07c0184080004708000c7035035403e0802f6f005e2881aa085067500004c809c0803a6d03cb5c800a080127d01cc9880cc08000e383e5308006093093d00000c80140807d7700875c80a6080055708f250801848786000780aa3d0001e0805d310007ec80740807e9d00b0cc8046080179b0b040080262650f4002408017a51649fc80e408017e100425c803a08007bb0960f0806c3e9c5801401cf298032a3aac2c03b80806371000294802a08034130368408008303a90000c080094d0059a880c611fecc000a0226c80062080363500191c8040cb45f4003c0800685164d0c805a093c471000018801a09c0740028046224000c080034702538c802008001f71d27ec803a080006d2761688018080008b035178801a,
  0x8039e500206c8112080191b000de0801439f89801900809af3002bc881280802287011648815c8b6c7003187aada0000451e6280044080783d0090d080520887925000024803608009c7073740806808002b3007390808808052930114608024080011931f7288012233ed40006080152500211880205ff70800580800685008268802a3a578c003c08016a9000ec4800e089eb57000070801208015490035e4804e08095e9005b908148a79ac0034e2a4aac0072080083f0b55c0808602b93c00060804067011398802408bab89000020802208017d5001ac4802c06a6dc002a080019901c5b080280b4de00012080800f00924c802a0b3d48002623f134003a08037c90530e882be0801e4021e2dfad0001e080047f21a334801c04911c002a0824c3d0000a8800e09ccbc001e10c1300004080049366a548800808000c50753c8800a03134400200dc9dc0012,
  0x80148d02ec388024080448f0020d080908def10002c401db80054080076100d4b0800c08448800dc25d100001490d898005a1ecaf4006008000e5080028101534d005e670428022a063cc4007008001c108003e5017e45000e0803eef0426e88118a639380116a68aac002ab72ee800400f9f18006e095f440052028fc8000e3c375400101f854c002c19a02c000a080a7ab004e008206080048114a50c81a408052130107e4811808772c002002cb5400220800c9d2832d8801a080c7d50089d480900854b400c0080017f00ce5480040821b9f0002f4800604803001205dc99002640800ad9645ca88096068664000e085483900004080040807925019518802a0800e3b00335480120802e2d043ec080143412b8002a086bb630000dc801202afe0009c0800dd3760e68801e1a1f4c00640a638df00000c801e08881dd0000488092,
  0x17eb4803500800dd50096e88084080e323002cb0801608001a30726fc802a01d070008a080012500d194801a080083308008bd001ca9001e7d0e840024069734006c080082100574c8012352c58001c08003e50123f080246353880230080239500194881680202b8003a9cb664006003ec64000c18216c00126ce68800660800713005244801812321c0042080015108003cb0171d900805170d800100800c071ea9f8806c080050ba00650802ad84a7c007e08002f900528083866c9844004804085c002408017e9020fbc800448596400140800883010e048018053c4400de08012af01568081420800151026f7c80060b3df0005c9ff3f80018080753d00c278801c8ed4f000840800959638088803c080243d04041080ccb09688003e08001372d58fc801601c470004204a61c003803c14c002808038990026c4803608051a10195608114,
  0x80413b000e6c80fc080174101351485040800e8f0028ac80061e54e800763c8ea4001e4b9750002416423800b617b394002213c788005a0917dc000608005170f0bb8808c08003f11176a0804008004d58b35608030216cc000240827b7b000b88800c64cda0004803f030008c07764801860802b99000c8c81b608000e37a42c0800a08017e10160448018081012d00017480300545dc0030082f2df00012c804e2e692000900800115013200800c0dbcd8001ec43a04001e0808021001710801a027bb400e408092f30021ec8324085ec7300014c803c080e5670002ec807e0808dd900062880040998d000844c24c80012080024b02f7e480b6080049d67b4d8800402fc70003608005f34a580c80240803aa9000e7c803c17946c0024042954002c05636c0060080aa8300367c802e080203300106880b47c86c0004a10000f1298324806a,
  0x50f28003e080835100578c80160d06e0005045c1000006291224009a0531c000ea1302e4001e17a5d00014080307101e718809c0809d15000a90807208ea8c000a0801bd9022908805c7b2e60005a101ddc005a08005150101a880403809b8001408005090d4ef0804e70825c011417c85400060802e57083140801208043f101d2948048080d7cb001b6480f403905400d80800cc7004b0c810a081c7030000a081cc08011c304ce78805408018d9010e60804274cebc02a008018ad07bd14802401bcb4000e0800d55057188801e2cea6c003c080040f08005e700514d008e08013670077b880f01c6938004208003f50b6a6c80a2080083300768080920804a0f00fcec80340801cb7061e5480086ba67400060805b0100b188810e02f54c00240801ba7000adc802a086f5ad00002080a890c4f0001608006df95a06c8014080035b00820480c04412d4006c,
  0x80008308000fb50ac1902ca0a8b9401b60801ec70208c8801e0bbc74001e08004b100d6b080264650f400ac0203dc00a8082309900042c800c08015250124bc802a08005ab00fe7080145c5d08001e0455bc000c0804f67006b9c800a08001677635c080383bc1d000b408007bb001f188040089e53d000018802c080015b08001df02b1f101540800b650034c8805008032a700fd188336071534022608017090096f0800208004a300f314801c08039fb00bd24802c080907300619c83b408017f50018648028080179b08b404802a080021d0085b080061dbf8c000c0b5944002605de80000cc07138001c9b721000180800043080023b28c201001808f2b00036025c140002084a4dd00016080a808056750021108010080220900075080180802beb00054080800800815adb4c0817a0424340216075920046008000c7072de08030047b80000ebd08d400224caee0001e0804e5300399c81ce,
  0x804f1900acbc806e0a3ed0014e08003b3004b8480061a7a98000c0311d0000208021e501172c8030b61fa4000a080015d347fe8805c105a0000120804369003f6482ec08016c304e5ac81440863340038d519fc00d608026290029a080360800059056cf4802c1706840048080e01700010c802208000df02df48802c080a6c9001c3080a8019d200016080139d07bdbc80740808c7b0001ac809c50406403428deb30000408009a30cdb788024080001d0dbf00805a036da40014029f8c005208000c708000d3079681000e0802dc503338c80220807e9b00246080b411ce680014080b1e5003f5080820896ed700005480360ee5600098080188f06d870803c08013d9000ff8813e08019db0200cc814aa30f78001c080004f03e670804e25a484002a08007372a15c08020082ce6f000200801c7645f80090b3d6a800240800e27002760802ab840f40026083773b000140810c,
  0x802a13003a5080629f9ee4005866cce40048769cec006608003130052e0802a080335f000abc801e08002a50247b0807e0771b4004e080386f06ef5880540c0ff000068f1804009238f32000040802da90005e88048080017b44b128800c589950000208007550038b480280800335b1d4648026080024b155650806a0800bb900165c80420817ba30000a880ae39288c02287f920c018608001155652c0800204bf1c005a198218001e1198f4007608174ef0005a0800e021544001e0800139029bd88058082acad000138801404ab90002a0804dd701cf4c805e080016f4c7ee0803c1adc78003e022f24000408018d701e594804a0ef2f000040800a3dba037881c40821deb0005808184080015b00f22880e63f5c240058080be93008fac80f80796fc00540801051037bac80460832ab500004881e20656a4009c25734401de080009d08000a369c5a1002a,
  0x8024c5076e348216087fc9900017880760801af30015cc8180028be40198080024b0f0abc802075c4640064080b80f000204800685ca28001403e170003a089b4f500002480aa08023e30006c88028080172701f128802a067c14005c081006f0046848024556c54003408028c1001e3c803e08000e30142a0802ea31a84002415ca74006e0e2d20001cd8a788004408195d10000a08058545a90009208016f715c244847408044bf000fbc8090341f74000c08000df0c09a4806408003014cd5ec802041f0fc02760a1b1801b60800805011044804e080d03d001b10800c0bd5d8001c080398b0182a0800c08001cd5afd98808450da80000c0803c89000408804211529c000c080520900123c800c0800851005ff4805421f86400540803d2d005ebc802a400d70012c080009708002bd08ddc90050083d580024bf29d0000405d288003c100001708000490a5f310030,
  0x80001d1a5edc803c080075718a7cc809608006fb00b3d8800a0800a810016bc82ba080028d32ab00804608025f905d93c80360807fb501309883d23c04ec000203c220005a02ce04002a044c9800720b05ac002e021be8008c0800cc7011b0080220802ff50005ac806008022670df794813e76b18001980202b0000208000fb122b648006080076d2705c080840800301080031d021ea900360866bad00007c804c08009890323ac8018033bf4001a01da1000c00887c250000d0804e03cdfc00ae080026502ada8817a0801a2301c5bc81b02ab93c008a0804879020650800cab3098018c6ca0c0000c0dcbf8000c08038c901a9b080281344c00072080119b003f54800608017a5037830800604effc001eb639880014838f600022080536300ff84809c080048b0032dc802a1fcad0007a10c4fc00420804e6703a0e880c0259b9800100815b890013f88302,
  0x8013ff03694c800a08009a3008eb0800c7d9f88005430231000420800119037884800e080008908001eb16bbf1038ec87b64005a08003df004aa0801201bdbc001a039d48058c080035508004cd00d7710078080046379cb00802c4c730800880282d8003c0817c57000120805c08006a13c03e880181e8a0800120800e7d08635c800c0803853001a748004080fa3f0001748042080018508002590738f10062086ad4001e63c5b000dc080159b098bf88078198888001e080da7d00015c803c60b8d4019a0801f011538e0801211dd0c004e08150b5001a2080361daa1c003c0805c3300277c8012055d4800a860d92801ae0803cc7000a2c8180088a96d000024801a330aa800540800a7f0d03f082380a7ee001041e0c08009008011c30036f8801e0690bc0090d8515c00100199bc001e080109d003e4080363b23bc00360801229002928804e3b8a1c0050,
  0x203140016080148d079290810e678744002405aaec002a08013c30213188036095bb3100000c8180086443f00002481c4085ebc0096080cb170004d88004021450000e04fc1c002a080011b0119e0802808025f7047e50805a2941a40012832128001a040a0c00fa0804dcf000810802649212400240800abd17fc6c800408005d500b94c80140800869158aa4802408007b515fa3c801808011d11f78e480280800f7f01041c800808ea631000014803408023dd00162c80660802c3905d9008050291b6003d2080dd390007548466065f10001808000df31044080c00800c890015c0803c08065ad001c68806c0292b0000608008e100480c805c0bcc3c005acfce4800cc4203e00012080591b012d4c8010080025903edcc800201b418001608000a30182dc802a08000b301d928806e15c58c003a088d9290000a880120814dcd0008ac800e0438b8005e08001cd52c0148014,
  0x220c40022080006d0533a080300805aa9000480800808001f70800239009791001608005d100cb94800c08033ad000684803c943a34004e02740800121330bc003608005a7060a98801e0807b550001ec80260f340000a008170e90000c0801a031c1c0016080009708b560800c08004630116b8807e08014e306779480aa28b448035e0c65ac002aa5fdf8013e7af814002002cb24000c08c88d3000044800608038c504af38803c08004ff0059b0801c080156b0011b88018080065b002658800640a81400560c877001d4433fb80246040c84016c0821b7b0005c480064292b8000e2480b4005e080228500138080380eaeb00016080004903ea6c80140800de701fcac804e1fda2000700af8c000983023b001020c79fc0210099207f00001c80880a848c00240801ecb000d5c805a08006f122146080ae046464004231dd000032,
  0x8068400030a4ad60009408000710403f880080801b2f002908802205a54c000808002810dcc9480be08049e5002418820c080016f025cc0804cabef28001e723594000c08030a300084c803e08132f1000478803a080036d05ab34801a0800a9f1b43d080282510a000aa221a9400a649fa4001ac091bc8033c0800025080015b9380f100528345c4002608047510005008004c22ed8001808005bf00ef5880b0080110b0049b8801002785800c0080103901ab6880d808013d529b068806e0800a630095b4809a217cc800f6c5dfe400900804bdf00915c802008031b100cb7480060801357008390800a08023bf0183e4805c1f8a64001c040e84015208005b321c2d88034055e60002a080010f12ee5c800608043af03ccc0800e08131cb00112481560803215003dd8830c08c77410000208150083218300014080520802185000a5c801425090c008e43dcb800e008048a1000bd882fa,
  0x8b203300004c830a08066e3005be08180188d60000808005f3081f70800a019eb4004e020ee0003008002e7013f80800e020fcc001009679a100000c80380e49c4002408590d70000dc803c08259d90001f4803c0800fef0ebdfc8012085370d0003688064081de870001b080420800e4b002b4480ea100017505e87882d01066f80038031eb8004c87fff0003e0dfa9c0096081f2d70001488160080163d01cd58824808039a100a73880240cb5f0006006df10003a08010af15e874800e08728d7000020804e2dccec004008000d301a7248146091d98001602660400ec1409e4001e0806295000ec880061342240076080009557cfc0800c01c03800c8080785900032880460bfe5c0030080061f526e2480300888c550000b481f20805aa3000a38804a081646500171480debf9c7803ba67b5cc002a2336b0008e080769f000eac8042080632f0007508038,
  0x407c68000c08007610162b0801c0de1080048080004705f5c8801807099800621225040016020a4800240800bb9002d00801221798c002a8275f8000c0801391000bd080260802c5900bcfc801c0800b8920c964801e8c07f0006008019a3018cf080720800e2f2df5f480b40add6c0038083660b0003f48058080004908001331eeb5d02180802b55014ca481180f5634014a080bd19000b70802c0803c290003b88076080262901b86480621e86a8007008001a3014f28823c6ba250024c885ab800462a3b04003208f8fab00002880368b60e400423eb138003408006070903f080a2080bd5f00033c801e08006df003c9080c6576b1c003805677c00600bba685000004806a08000b3042cc080681883300006080010f2e412c80b40801565001b9481a809cbba700000c800608005c90032a0800c080dd690009a8805c0821979000a308136080ef2700018c81c80263f40110,
  0x80004384210080180836f2b000150801e080078b08009d9001fbd00242abe44002619900000160f69b4003e7aacc800460873243000024802a08018df00547880181e11e8004209a095300000c80800a963400342f064c001e220020001408003d16e6668809c0800335056540808a96f34c046c02b0d40002110930040c1ebf58005021a07800b808004255a7848800808002ef60c9f8800408008c3198990802c08237890001e8801e080b13100022c80280831e41000084801e08d32bf00003080020812d87000104804e08004cf0a0510801804ee6000160beb9c006808006c500d76c80420804b25000560801c08c37e5000018801202fea4003e03c3b8000a08003ad03828c807414bffc003c0360ac00ac0800e35004ac4803219610800180806d270018b881007c8918013a0801a3f10b87481f2080dcb5001a5081c808006f1053500836c080100f0017c88270,
  0x689298004e735b7c00da023ff804203c31e8000608002e72748a48016080003b08000a3043141001401a99800760801505009aec801e0d02f0005a04acf4003c1f3344001208316e7000060803c234c48007a08006f733881c80120802b270418d0805e03bd8400260802d6100813880b4080002f08000350be961000401c9c800240801d710ded50803608002b304d85c801208003b98229c0807e04f23c00060801e3d00b89880060d6d9400729646080030110208001240d5440014080457d00049c80160f1530001408193db0010a8829408bd1b700002084860800347014794807611365800600800905019518801a0819f3900193c8064080024b0e8224800c084406300006c80fc08000c7022494801e02a36000144bdbb8005e08e698900002480200230b4001e0dd2c0001c08000ad0800125018f19001a080130700112480300800a7b020e4c80340879fc0006,
  0x100000b18d080803c080015b8cfb688014080051b049de0801c4d04d800063097d40074068e0c0016080101f01072880269f8ecc005807d28c006e0800949004a90800c0800a9f0fd95880727af14c001c0801b831cad3c80aa6045e8016008093b5000378801e9cf8040026080285d0741a080d80800137080015b022491011e080013902175c800801c0240594084364b000104804019a5740006bc697000686ec4a00028305190003008004a301d43080200886f0004008021af0209108006080361100c74480260806d0d00a6a880280800139026ec8802a02d2dc0060041f64006802a67c00f6080281300084880a208020a115515c80164880b8001837f06800d84bded8001a91ec7c001e08038570006b8807c0266400030475da0002a080e275001fec801208291a100028880020564c40006080015d07aeb88072022a5c0076,
  0x9d1f97000008807812017804fc20b3e00054051e58001e0825ec500063c803609cff000240236e8000e13b19c0016,
]

theorem S0 : RSFrame.seg 52065002000000 52065002997800 0x410400000110500114000114100000414410014510504114000114110004414414114410504104000004510004410404114110504104000014510500504404010110104114014110410504504410114500100414014114510404500410104500504510004014100404414010104500504510414114100404414410100110504510414114410404014410104110400514004114510004014404114110400014404104500504014414014110400000445154500515554015414551554001455455411545555454410551555511455155555555555455545551455555555555515555515551555555555455555555555555555551555555555555551555555555555551555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065001991808 0x0 D0 7604 = true := by decide +kernel

theorem F : RSFrame.finOK 52065002000000 52065003000000 52065002997800 0x410400000110500114000114100000414410014510504114000114110004414414114410504104000004510004410404114110504104000014510500504404010110104114014110410504504410114500100414014114510404500410104500504510004014100404414010104500504510414114100404414410100110504510414114410404014410104110400514004114510004014404114110400014404104500504014414014110400000445154500515554015414551554001455455411545555454410551555511455155555555555455545551455555555555515555515551555555555455555555555555555551555555555555551555555555555551555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065002 * 1000000 ≤ n → n < 52065003 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065002000000 52065001991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065002 <= b) (hhi : b < 52065003) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065002 52065003 RSData.cov b hb hlo hhi
