-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999813
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:02:46.10384+00:00
-- url     : https://prove2.me/submissions/546754f4-9365-4d54-88d4-1c8810136ae6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999813. Every even n in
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
  0x8039bb00ce608064083a7db0000d880023f182c00420800611a8101080047afa48001a08026c9078ba4801608001253ee57880740a270000ca080b21f0008ac806c08000f101ce9c802a080098f0e2a40803c080036d058548800c080248500309080021c214c003c0800a210023bc80d2066eb0008a0800c6d00454480600839f430000f482f897ec84030c0802807000c0c81d029a8a4001e8b6588000c0808a35005840806a2365a40062110c78000628985c000a085d2650000a881280801e2b0186c88012049e8c002e08003d1a3ed688024083a4590000f080786a0e00005a080518900576c80267fc700002e0ae6fc0056070cd8002808001b10800283070f0900840800eb101c4a080240802dc70034c8805608023030c5e1c80300808a6d004994802a03a9e8002408001670800191184431004e080179b00a96c800a080008b0a440080660808fc90001a4801e7f7cb800a4080062b672530959c,
  0x5bf880042087bcef00017c802216155000ba56f43c03b604cc70001e08005290032b4805208003b314ac90804e08012c10bc73c801e080ea890009d8807208359e300036c81340d5e24001c08000c701971c804420d86c0108082c8ab0000f4801246c55801a21617e4001a564a600036194b4c0018082d09d0000948024099e1c100001c80280802c9f00086480320c48b80078069f88002a08825fd00008c806c0803ba704294480060800c110242e0805e0816307001974804a91aef0001c0800dcd1fbdc8800c08001f307d5808006132b7c0138082aae50000b4810e0800593003138810e0c78e4007a080b5ed0002688060080033b00563880100800e590048d8841a0807bf101428c80560801459000f28801c265da0006e13e26c00060811f2d0009b8812608012310234ac80dc0800a99001674817c0807fc90038d4802a1c96e8001608e4ac0020065e7c004e,
  0x80025f037344802c080159b0037848030080015dd3fa2c804e03f4880052080227301604480d4080206902e82c8034080742d00024c80120801a8700327080440250a800580800c5f001e48827208126590013f480c6080c72d003008802411a10000041dd10800020a3a3c003064115c008e08611800120834a4100014480b4080269b00f324800c03aa94019408001b104bb3c800404e9b400d20800035080007faa8b0100020392840028080207d016014805a04f57800180800089080013d302e09004a080f59900012480a6080064102869884320800281032acc80988891fc00249e096c01065b920000620a6d74003a237d68001e0803ee100180c81220801327001fd8807208026d50006ec80100800cb3029814800605c7780006a7574c000208094b50003f88088078588004a02089c006605bd48010008001a37785a8802a08005770a62cc80b4080038b005cac8002,
  0x4974c0038025e4c002a080876b000488803a08020ef01aeec800c080032b141054800804dd1c003603cf80006a03c2ac00246704dc00261f9538000a080363106731480841ef4bc010808007ed12c4bc80140d67e403cc08001371240e481f80802033001114804608002f9042210802c0800277113108808201d01c034408018eb002e0c8022039fd80006099704700000c8030080940900045c8014b8786c000a080049d00d620803809b106f000010802e08184a90002dc803008093c700c11480021d3770002808080a50124e080c6060744000808009e32a4d2480ac08094e1000bc4802a183078042c13cd40001a02f8f4001808001250d286c804ccea3e400fc083012b000a8c800869caac002e019f20000828bfb00046192354000208016c31fb640801c0800167015c788014080096b00d060806c0800d3d0bc18880cc08028310053f0836a,
  0x5e6dc000c080431f021af4806a080017b77e680802408001c972a548800e01cb14004c645c9c000e3ac40800fa080f19300015c802a0800be90221a0807a08019b10062b4802a0801d87004fb8806a027114004a08057c501a1508054080fd2b00077883a208008c300cfa484e60803373004838800604675c004c0800edb51360c8012080033d0d7b50803e5157a4002208004099adb50805490b7d80024065c4000380a9990001e08025f900190c801003a5fc00b4080e7cd0001a480a4a0999c002208174c5000180802414e188008004c268001c080005308000c7551401001e080001708002950e946d00661899d8003e08015b500d4a48012354f28014255284c014603dec801ba08130cf0000cc80d40805b4b0007fc801e01ae30009a08001fd03fe4c816e0cd020001e0d851c003c07c4f4000808036e30373cc8094080d55900029483140800175010ab48040,
  0x80003d0de6d8803c02c700001e0828def000204806e080048b006c8880480800a31104368807e0805afd000ba480040b2eb4000e081e8330001a882220803857001514821a080021d08004490114c1014603acac00463359e800186ae588011408003cb1b6330805c0f04d8000a055974007a0785b0004c0490f8002a6153b4020036b9fc001208008e1014780803c118bb8001c0848f31000090802a08023ef031e84804403487c00161d887800cc0f81f000067304c400083da0e4002e08287a70000d880bc603d4000700802063001da080566366f400340800e3501038c80022fef78003c09e524f00001080064766840082c04a4000aa080545f0273bc84180806fd700026481ec15e85c00500279d4004608023630351d8800c08032630037e0802404c1b800542a6690003e13bcd400100808e150008348014,
  0x200448003208f828500001c80bab244e000e85aaa10000c06b47800680803d0d0007e88112080676f007c2c82f003a6e401660266e803b42a18900012080479904800c801a0800065071b788024081244f0005508090081040b001e10804002c250002c11a628001204da940040080114500618c8032080c011001bb0802414c2d800460800b1106bb5c805c71f464003a0800d87012930802c0859ec30000f88040387c18009208034d300379c801803251c000c0802b3300c29c800c02abbc006a08018a7018d20800c0808b070008e880a80800a3d02845883b608d8d401b401e0cc02241aea0c001c0818dcd00021c80086e52ac001e0801d53004e88800a0800c6100bd8480a208000c10936c0805a08002e3035f3480e49be824002c0801feb000cdc800c08173e30001dc80540800c2f04f07c80540856040028080023b4c8d148006080398b0161588018,
  0x800ab5002a94c018080035f00d3e48058080002f1e572480420800449005508802c08005fb2ece40802e080085902724c8038080571f00061481da771ec0000a081fc6300090c812808f8fc004208000bf02ac388016a2381c00320800ed5001a388016080529d000c84802408000490735b4804808009430029348012080075503eee0804e0fb7cc000c080289f0092f4804808000bf080047f02a63d003c081517f00162c80de086dd8015c822330013e637a0402940e220c026a2cb308002c080103f2253e0803c0a156410000088006080986f00025c8048080059f005e9c806c0808acd003be48018080121d001064800a0e18d0000239599c00220800599006438801e0809fc10006248036080202700450080920801bf70050748024168df40012080276b01f5d0801008420f7000270803203f65c000408005c91cd67c802022cbac007c0800aa90029c4800203a0e8001c2005b0004808012530630608054,
  0x8003771b0cd880ae0800a21037df4801e080020b00b8e08036088a6e50001148072027450004e0808da70044ac800e080477d0007488012298834000adc2f60001208055a90330cc808a01b1c8002cd9601000640800d1f194d4880440801d75030700805803fe100024080008b08000fb25e7f90038069578002a066e6c004608024d9006af880200804ecd000698807c08000ef080033503888100ba0801f750a43348230080cbff008b7c813001bb0400ea08001fd2319d8814a2c58fc0042081fc19000ae0809c0800ae700301881140802d4302df008168080051b018ab0801418d558000404bc0000620808c27003d0c8006080bd6b004190802403b228004e080006105566c803a08030a90017e880260832c5f0000a48072081c201000ce8802a2bf9dc00100801619164964804436bc240054094f02f00001c81920e49a0025e0844a9b00008c826a08000f1015ad0800c7659f8001c080040f031e008002,
  0x1c42c400341ee4e40006092d30005408012b505a5e880204ea9b800583eac48005a29e7c400b604b788015408005fb00bc1081d0083fa2b00025084fc08a17e900001880421cec9c00124006b0007e0803199003c9c8044401b3c002a397ac800180801607006fc8800a08002ef01ad0c801808001a50103a4803208011d107af008066032b64007c6a18d400860398900030c2abf000e8080055100ba0080083c2ad000220800293007b9c8054080824f00159c80062e4838001a0800edb0154b4801e622ca8000c3e79b0020808010c1002820807a0800ae560100c803c09949c001e080069d02a448802404ae7006600802fdd00cfb0802a08072f5004c4c801822628c002e6990f000080837dbf0001c0801c08041f90272b8803009ec88000c0800833003ed08002086a03d00019c8034080344500048c807408e878f0000148082,
  0x80008b08002f50f6aed0014081676900136c801e050c60003608000670579c4800c068bdc002a03e7b8002408003d1341240807801bc50004808001f753e940814e0d386c006077d3b40032054b00002a0800d850121fc806c080007f04513c801208055fd001190800c0804061000b1880a825f298002432da00002212cd14000c080003d04dd3c8026081052f000e088024083c41b00013080280800f31010d40806e0a958c003a3c4f50001a6ae044001005c4b400c67b8cd00164108ce805c20800e3b0dacc4807a08005cf004850813004bc90002008012712124b08022080085f00273c802614bfa00010080003b10fb008014080199300a658802403ce500028074640001e20d594003c080b81900a20c80060802a5f027d80801e080c59f0012848062082575300008080600846b070000408018745af0000608044a5011edc802839d2540038,
  0x21b16c0096038760006808000430725f08088082011d0003008428080008b0e89f0803608feb7b00004c80100800b510066548020080928d003e6c801808003f50bedb48012080811d00bff0801c080371b04774880080857680006084eb7d00007c801008001eb08002a502b3a500b4080016f053124800e896c48000a081b60b0020c480e418bf34000213ef880088080038b753078800c4a4990004408000c701a8888012080151f03c37c8036080127300195881fe0598540282519428002e660d1400200663940016032010001802fe800018080017508001bb083f1100c6080232700b4b480e40800ae7006bac802a0b5d8800020800665012ba4802a061630003a22bffc0008080c03700a384800c080b22d000184801620b008009608005cb01e63c80320803b21007f28803003ed68000a08000b5039b948074388d1400280f5a9c003e080594d00e8d0801c0800241080067f00a099056a,
  0x8002f5020a4880ec0812785000b608006080021d0a85d48036210d28000a5d773404980805ba3004d1c80020800095080010f1b9161005801e8700036112cd400060800a31da8518806230c02c005a0610000040081a605000180802601fe14001808084e300056c80181c5adc004c08024d7005a5480b0178b4400e4080f2b10001fc803c0637dc004208003cb00d6188040080056502ec3880ccbcb800002a08008a500672c80e67cc1e002620c1d340042797ef8028a5be53c02e6341ad800baacc2e400140807b17003ae48010080018d080051b00d0bd000e0857f9100026080180801511022430803c1701c8003408101890057f0801467985800cc01b9700004313db800f8d5bf3800762f7e7c002a08008512f4d388030380e68003812aeb8001e082e7350000c480d6081b407000420828e08014cb285bac80c8080052909cfec8034,
  0x830e830000cc836001e69c00c80abbfc01300815401002eec832a0827c9d000f6080c808022e101f49080780616a0001606062400080512ec00160800611bf8e188006080563f00029480021df9f800060800de521bd7c800c0445840040097cec005a086a90005a08da51300008480067af6700008b8a90000100804c0f000ea0809c75cdf8006208a9ed30000c4803402b1c400080800a61474194801808000a708004bd030f7500c01723e4000633b7100090081c20b000130801208543550000d480a208005bf224738813e08001df0ec33c829252dd4800f2080f2b300307c80d0080029358c17c806c0800923179c7c8222080348b0448388062217ccc006a33f1b0002001f630000408067bd00130880442ac680006008000a7468140803c0352b8000490b34000024b003400822207e8003c0207c0013e0809a9d0006fc8006,
  0x81b2ed00176c80300800e270011b4805a080a309002ee8804e037744008abdbb58003406423000540800fd1001d28806808043e70023088036ae16c4003c0800061284594800a0805293002880800808006bbdade50802a1362c400340810283000c2480aa1d0a20006a08004e10a63ec802c0277ac00040a16d3d00000c804208050fb00b148804a0814cff001b5c81e4151c2c002a47e21800324a291c001c08ff74b000024801e0800623002d6081200e6820025a1fb26c00fa3b8b78032c080241701e1a08004080b69b003e88801a0800c6144d044802e036df800980adbe0700000880240802f4b09b1b080100e55f00072080c71b00636c8054080277f00357c801e01e948001e1027ec00260abfe00084071f18001208006c50316dc807208761ff0000d080f40824965000108802a0829a9100030c800208005034e73f0801c1317a8004e96a824018c,
  0x811be1002320803c08005d10bbc188054080005908001cf02920100600c85c0004c0800a9f0600d881320800de504824c8018080018d152d848024080e8e500594c801808a7e4b00009c804e0801b4101ad00825424c8d8047a080055dceecc480120802a1d022340806c4b7cd800040800029080002b0cb3a100260802485007e5c800a223200003008070390010e0801e0800aed3731c4803095016c0006089a027000018805608003addbb7448028080015b080045501802500020718d800ac02fca0001808009d9003ff0805008007510b5f70800a9e9fac0074881c54004e2acc980016095e74001e0800923001a10807e080002f080020b3fb2a5000808327310000c4803c081ca0b000f5c80522f94780090098d3ab00001880ba19305c0012278370004208002ab01209c803808008a5029d4c805803075c0186588fc000fc08000f174560880c608989a700005481b2084aa610000388198080128f005c088136080016f080032901d84501d0,
  0x801543003c2880541973b000606aeb9002d0052210050404e6f800580802861081b58809c08000d30be9808036668f7c0006080016101cfc8807408132f10025a08012080332b002524801683c1900006cd12d4002639fde800520808e75000474801e8891b8018008028df01e28880600817551000168800204d4740016080006d0800115147049001a080cc8900139c802236e130001e0802f6f01a97c802408005270856748080080d6bd00014c802a15092804140807277000430825e2893e40064080095f002db4807a0802a970059f8804c0800059031020800208004c756802480781d38b400360e14c00036081cafb00106c802e1bc7c8001a080015d57004480540800dc92acc4c80be080010d02f0a080c2081c393001024805e08121750007e0804208046f902ed94802a04c8d80048200118001a03e3e4001611a73800780801aff04c428801203a7f40032,
  0x13ff94014e08084470052c881a09564e8021a0801ba7008cf4802605610800dc0818ed70005a0802601bbec00701d5f740062081209500161080222c268c0008087be27000104801c64edd40024080016f0173c4801425423c00d20803551005170806c086d1a1000148810e08120790001c481ba08000c108001073739990014080008308001018a7301000a9b892c00080811bc70002248076474c30005008001c9067bb080120829677000124808807952400f61ffef0005c0800577011de8804c0290a00036080d8ad005274849e388ab80030080025144a828806602eca4004a15d408000608004c1043a548028064eb400420801807018b28805a08008bf0d0f5c8008080a40f00100c802a0800e6b40cb80804871581000a201b7fc0060080f175000bcc809a08ca3f7000018809c0800107468480804e080586d001404802a080006b17c370804ad1fb1c003608036bb02fa50800c,
  0x71d51c02960c8d8000d280c34400b8087ef2300006c802a0331f8002a08124b5000f8480062d9dc8003e0812ee7001c0c8040d29a5c005401c254003c08020b11709ac800e080341300358080c601f48c01ba9d8180005c0810dcb003d5880041b78c000f208012310636dc80040800e59002d0c801e0835929000048802408001612cae70801e0801c1903b4fc80120a8f3000200800565010db0805a086e6230001f4805e08021350b4e40817c08008db1c32f8839c080035907bd7080900800cbb0145d0801008004490311d0804210000a70bad148008087a3e900012480a822c2d400166daac000060811cb3001f14807201c410004802cf4000743b1a28010c1bf240028a0802c4104592c800408000f101260c800201f06000e20266c4001408012bf051b6c8030080275f0023bc8016080295d023d48805a082be590003fc802a08017b300dfe0800602af9c00b0,
  0x3c8700078080043f1158008032080c6b3000c9486c408010212d681c807a0801c4b00272080060800b9b0c5b3480a008375b500012c801e08069bb01c638806c080dfb7000240806e081473100016c800c0806079000f8c80220241c8000e05e5ac005208028d903acc8805c02c3b000d20802e0300bbb4801008010e7006d5c800e079490001c08007c3143e0880806143a800f4080316d0070b08134080008b08000a311d7a9021c0800b890dae3080486623e0047e03de84001445ed340034084584700009c80380962e4000c4a52ac000c0b8734d000004801008002f55fe2cc80ea08003a90342c0806e082761d0002548012083c7f7000040801e0c65cc000c2de42c005e0801cb7002190800e080cb99001c6c8028019ee4002608002c5006658805e19f8e400560800209733070802251e544003c08016550764f48072094c70d000030808608125090002fc80b2080006d035e808260626cc0018a,
  0x51ccc009c080094d00282c806c314f4c001a01e6d000fc5d068800ca09dcbc002608007cd06ab5880282117b8063608011c3022efc808608001c900f1f080120801d41001d8480460803bb9000c00802608abc3100008c80220800c1105bc50800e14af34001614e7b800e608026d50016e4807c0801a89022884800e080cef500068880961a842400340800829034f44802a083d625000060803c47a588000c1224300014080015b080018501b48900c408007d3193020800e080550d0002b481720800b475fc8e080800801c4f000c2085e8081cab300049080b408010690268e8802208018551052dc80fe083588d0006f880280800eb90a8bb8803c15dda0005c1630480036080b01500068c801e01a780002e09cc16500000c805a081855f0009f0800e786b8400220800c8343725080660514ec004a0802f6f000ad080101e2bb0002c01cf8800220800dab1640ac80d8080144d37d844802a,
  0x7b6dbc02880805413036534800618af8000440d2f98001607bfe4000809763400840835e2500011c80461f84c800123b844c008c3841fc0016082f3d5000240809e080cd67003af48010080288108d96c802c3c8fbc00487f87240006085e36d00005080ae1661e4005a080746b000b20802208006f700b7cc8750080003b0f59c4800807eab40024080076d00334c801c062de400020c4eb8001e7fbb6c009a4dd9780002cef7d400660800aab0042f8801c20f6700096080006b0800593069565000c08123cb000bdc801e02169000240812cdf0007388050054bd8003c08000b31203b0802208066410099b480c0082a8b100066c800e08005f394f810801e0896c7300004c800a0335a0004a3decdc004208008dd016bc880040800dcd005040803005a960001203dfec005a08019330058c880a408057a1004040803c72c398015a,
  0x11dc28005e080276b00ff0c80260800ddb003e80801c0804b1f0026888038080d8d7000128805808001df09ead8800c363270008008152ff0006d080701e5d3000c6ba78240002b460a00024d3c5e80022026a9c015e048ed8010eab7a4401e401bfcc0462080008b08001c10285f100204ec950001208017230e25f4800c0816f7f00250c801208033a10055f08016122a6c0006080071f004158801a0803d7500186480227b1f2000b05e72000006080035f1d80948004080f0710001ec80420808a3500340880540805747010ec08024080010d027948801201fe24000e08035ef0180b88016080bcd1004f5c800e080a6ab00079080cc0801025001468802408046430017308042080064901cea480c408172b7002cc4850a2cd030002c080015d201d4880580800d0f009918803e0872abb00004c80180802cb700490480540800f4d003a6c801c0804a41000f3c802039e5b400f002098c00d0,
  0x131e2800c0080038faabb5881ea87adac002a08003ad00ce1080020802ee7013e74807cd946c40042080006708001332959b100060453e400fe0802f05000bd88028600768001e54402c00320805341001c58807c067a40014c0800167080030500cf0902643afee000104e6e40000c080de3d0039a8800e83311c000a164178004e0801343002f34802a37c1b8005a6bb9d4001e080020b013f9880f801f208012c8d8cf000a6084b8e700005480020800133031600804608003c7005b2c804408009250a6684800435252400b0770c8c000608035b7015098803a08016af007f74801a0843b0d0002b08010d85850003608165e50021e480600800e5d44f4fc80a808033a3081d8c815c098e2c00f001f914008008002dd00e62482aa080151f002418814410b24000da0801d1b002e4c801208002a5008ae8800402b4a0000826653000061a2fc4001e,
  0x82d5510008e0801c5041c800900800b29010878806810bf28009a080440901590c814008db1d900005c8160080013708005cb01b84d013e08001f30e88d88008090618100002880040802f510360f0800e6a229c0046080033d007c08803808e0a550000388004081dba3001ad080500801e250a7b308036080293f00646c804e4c5fb8037808011450245488028060dc8000208043bd024004812a549bd001580800905021fe080161afd3c0042080004908000b3145411009ea9672c0054080a8970002548034049314001a0803cdf016670819c08042f10011288002086534007609e330d000018808c2c1c10012a08018a717064c802c1faa14001c0802e1f08e68c80060800089080023901b181002c0814b0f000158823808049df0007f8805a0ee494004e0a4aa8000c8b8b70004e12af44006e03eac800840800b1b00b2708048bb9ac000304340e000ca1f7b5c009e0800257060950815c,
  0xe5060000a08016d90ae6b4802a08001f700c4388006098cac003608005d1004080801a0812d8700187c802a08002d74d6048804e7b700401f007edd4011c080cde70002748070080120d2c27ac800c080099b010f8c8008080095905a94c80520801e89000e58801e0743ac003e0268a0009a08020770026c4805c08055f302eb4480d0080c27b00186c81fa1608200024080004f08c488801c080298f021ae080a2170d54000205a7d8004608007cf00bf1c801208003ad0052f8809e38b12c007e08013d50953b0803a081684d00077480b408019b10dbedc8050167ad40016080017f08004cf00a9f9007e0250440020080fd670001b481420d96f802040972c001d6080007102a0bc8040081208300320480da0800d8b03586082ec080002f0661988026090c07b00001c804c8ade9c000e053ac800520800a63013a4c803208003350282808016657d7400b616b47800c4080143b0081608020,
  0x80015103aed8804408004454a042080589117f0001a105634002e080034709bfa080500de440000408001a308005a7009a6900543bdff00038881e6003dc083be490000a8802601a2ac0090a63bf4001c0803a5100dcd4811a08064c1000f308042466be403ce3605f000880800f530dce60802c0824055000098804c080012501e0f0802608603b900004c80820b6ca00024759b28001e0813e6d00018c8044555094001c0f3624002608000ad0b8990807e049e74007208011d100a9d080c00800aab0160d0803c3317d80078474de8010e084fef100008c810c04929c00360800641247c68801e081a6c900069c806e08005e701f8708010080017b0253b08054213f4800660442a400180807925008bd4805c08007130ed92c82260801b370072d88410089153d0000288064081c41d0001e08090be1ac00014080033b013388801808001f308002390211b9005a0800bb900a64c802a,
  0x4db26c003c0804bb301484480662d41400008080017f02abf080643c69a80026664aa401060396f000a201a544003608004c10074a0802c080040f1c31d880780ade48001003bb0800200800e0902b3b8802808000df08001a51b4d89003208006ad006d9c803a080446500093081ee75a84c00c408b4ea70000248024080036d74ed04816201b06003ba08dccc000c0808eab001044805015cadc0024065824003cddc2b4003008003a9005464803c32b7140024082171f00112c803c02b25c0040d560cc004a0f7ec8000a258c54001208006a31a42d0801e080018d00a794807208003cb0fe31081ee0800c5f0015948348080aa4700177480fc052274000a0818b9f0011588030080042d027648801e080026b00e7fc81105220c4001808085ff009a6c802e08c91000ea0af1940042080085d00f43880980802875001f2880640d7d60003c,
  0x209e000a015d920001e4856340014378cdc000c341be40010026f7c00320800e1d0caf6080040801c8d0020b8800c08000d30800119053581002c054868002a08000e902902c804e1883a8005a08012b316efc4802a080091db69630835a35b24404e60800a936c1af0801e12143c002a0944cd90000208004028e18000608017a50026948072080024b08003b9009b89000608012c12d2d9c80120211f800420bfa9c005c072cf4002a080031d016b5881180801231039b58801e9b7cfc015206c4a8001e08005b300dffc800c0bf56c005a0800f0d003c70801002a510000c24a068000842ae580016080023b9a392c801e0801d7101cb608054060048001e1b234c00420800e6b016a5884a620784400d60804b4900114080b008003770227e0802a0801b91000a048058080a6f10001a48044031234003c0656840096d2847000d6,
  0x24eb8004e080cfa9000ce4801808168890005c4804e0e37900012080009708000e502a15d005407305c005405d36c001e08006f700600086804d4b0000a607557c00023fad900016080b6e3004404800c0db1a40026082b6e100016080240800ce51dd3e880520815f430006cc805a080035b15c4808008096aebb000010802208bede70000248024ddd03c00f208025bd011300804840e670003a080f88100198c803008005db0028d4801408006a189327c80403d4ebc005c69c674010207895800120802a01007abc802808109d50001a480260802cdb0075c8802a0800617077a7481ba080602f000270854e084129d000064816001be4c004208586990000308072080047fbe1394800c0806d5d00087c800808008331471c48016080062f019548801a08008591fe154802a256c100046037efc000221d780007608059e90032f480201370e400040800065080014b075d7500060800f6b612cc080b0,
  0x225840006d33b60009c049c98001a0801223225bb48066080957500023880d2080823101063480de0800dc70171e8809a08ce8c000c13fb3c000c08248d100042c8014080949f010ec4803a080bcab005e3880e6100009d03b45c807008000ef0491048026080230902cbf08238080014b08af608006080ad81000264803008076db00a6448006033df8001a08004a943c03c800a0802b33008a60803622b87c0066bb8e880072084804300006c800e0a001800be0818edb000edc807a0d9e68037008033d30039a881ac080018d05d2c08004088cf8001208006df00be8c80780456b4003e223d68007e0800f290f880c80cc3cb9cc0042037b100070080028369ed3080fe8a1b74001208055c900685080e4080029506e1b8808408008ad0f7540803c0806ebd00294880101b9408001e03a104005a0800107012fa88032081561f0001b4801608016e1001068803008000c70351a88018,
  0x2710400b21be358002008108c70003588010080811d00133880141773700028080000d080041b3c0001002c0803df300a718801e13341400e421200c000a5a93f00026081012300033480a20821401000400800c0811e6f000e6880780a172bf000008810008000d30237a88012080302900206480ea0800bb70ae900801a080074508747c8064080adf5003d5c80660800c9142d4e8808c08000c71446a0802808008510179d080a2081e4130000e48066043ec0006e22753c00f0080042524229c845011c824002806909c000e0800107b8ad28801c03c3c0003e080254f09571480160802f41004b18808c080013905a400806c0985e8004c08169b10001b0804802760000360da85c00120aae500008bdc22000a00820fb10001e0803c122118010879057802cc08000d30d4800803c0800a85125b88801c080181304b4508074080a1050003b881fe0800b03392a1481b60800ae70ea700800a,
  0x8004cf2c5f58805a2ea96c0028da90c4001a08006df014c808118080139d047c70819808028f70029a08114170e6802a60800d21003f6c834e08339470001b0807208c686f00009c800c0803b2d014e44801405208400605ebb2c001e08002871a833080180817ef9000340804005a6c0000e0801ea100ae7c800608064ab0002488006710a1400a877846c00b4255dac0028081f1450000fc807a080023b01f930804e03b4a4000a0806fcb00fea0801a0800ed54a401c801008023510c081c80fe0b4890005205ea4c00e60da2a0008405bb38000608001e701c12c8046080006b1c6800802408008db0056e88032080095f00191c81c80800377119cfc84f0080010108457c801e081358900268880060800bfb112bb480447c8b6c00460801f99008e9880c0080002f0e28d8806e08012710032b4803a080d17d005928803e08082d500058c808e8f6be0003c78f73800a208005930265148014,
  0x416340030081ab0900009c807801a57400e40daa840072067d1006840827e53000108806c0801a35004fb0802a4ac844000808006fb007ef4803a08007c9002658801a77813c00300bb521900000480120800b570044c0802a0809d27000bd48082080161b05e63880562611fc0078080136d00e53c802208001252958188038080078d08008a50027b9003c180000b7f49208016080017f021084800e08130eb0001588030144c98001c03804000b408011e70037c8804a06d28c00d05b1844025e08017e110d0288146029fbc033c080471703164c8118080188f0146dc803e08002510daa388036080063d0033d480181aaee4001c23e8e4003c0800139080016119ba2d003c08036d103cfb4803608005cf007e7880260806689014e94801c080824500189c800e0807039000268801802ed1800100801139003fd880d84837f80050024928003a09861c005417e9ec006e080019108001bb024b91000c,
  0x9bcaa900001080dc0805387003b2884560a4836b00000c800e01a05000b409ec68003a03de3c002608015410017388034082e74b000780800808071150196d080060248cc001e08218a7000a48802e08033eb0022ec8026371c800006080432700103c800a46f920003608cf45700005480060805c51002e0880440807219001be0803a080015b00e7cc805c0aeadc007608003590092b8805408013f90154e0800e0801d5d050734804c02f34c002c8005e400ac57ab0c0200096cd4008208081c70042d8825408002ab3742f0809c1fc4d8010208001192b7f54815042658c002a080269f00352080401a8260001e080a81d00ae3c813a0801343080a108004080ac5b00c3d8803c08005295188b0802a0801591003b64801a0494f80004080456101b7e0801a082ae4b00008c801e01ef50006408004815ecd8880ae2b1b5c0054080067f08fba4802c029dac00580809feb00d7648018,
  0x802c93001500802a080618700453c807e080016705f910801408023530087c88082019e24001e0800239023028800808c9fa7000098803408036590478b0802014b7f0002803e4c0008008137110001408004082e5d90001388024364a700002050c54005202ef38000e039c5c00e80800a575908bc80e008001f30097fc80be6389a00032061fac001e080229100908080640801625026a188204140eb0031e080038f80d51c822a08004cf047d208078080260b022bd0802863f12000484941f00044081ea39000338800ca0efd0000a6d4acc001e06d7a00038086f4f1000190802a08340e100004c80160806c590036f080080800b6f0a66a0813e0802e010116fc800408023350143dc803893798400540800ae5056d2c803608ccd8002827d5d80014080316d000a60807813f430000408293270001f8802a081b217001b3c804a0800035061c00805e1112f403da,
  0x100002b0a3f5c801416948c003c9c011c002a08012471736c08048bdbc500046086e0390000cc804a9cefb000820801b4f0c42e4808c90503c000603939800220438fc003e0800509094048803c0801a870066d080280983a0004e02964c002008099490009ec80400808c1d0001ec80380809f91001d7480480800c732fc1a4800a363e10005c027b48001001e07800c6080389907a694803808006a303bf54801e09633c300002080400c6ba0013a05762c00f045d87c00a20800949001f8880782e65b8005a0801ae30bae5c81aa0806227001db0813e020654032a08030df015100801e538c9c007c049ecc00a20804325037c68804e0801b05014e5c801408022750008bc80344efa74006c08024fb011f3480120758a0000c0800a9f003528802aa2387c001a0800035080007f053fc1001c6fcbe801080800935004de8800608005770e2c748036,
  0x44108001c080c73900084080060a17b4006822efdc0066080c9410003b8800a0800607022f8c801e7462980012afcbe400020802fab0057e080060dd2fc000a0800761006180806e01d2cc003408001cd01062c80620800e5700471880460802ce9000ec4820a7d4348006c080006108001392b110100a4208c180012080028d02c23c85ee080135d03cb1881020806f3d00163c8046080033b09f7f880140800641016100800c3790880036153ee4005e08032090075c080021d725c00280bef1400200800373db076c802a9e5c48002880c9e8009c1bc330000281337c00160d6da000381f3e70008e26474400440830f8b000104801608021b5103020802a0801cf9002a3c808a02f6b800020837fc900004c800a15cf600006080082344a62480780800047080009d43c59d00c60a88e8000c0802417001a4080e42964d8038a080035b08006df0053050498,
  0x80025f0086e08198080725501409084ce08009ad046acc81ce03453800640803f7d00e9d080080800151080048b018321001c061e18000c080022d0293d0805c080bdeb00095880b80800259072258801e08111df0002648054138f0c00b429247c00482502b400600802527068e5c80503cf79400180bb4ef50000048076090b2b1000030801a0b9c9c004c083a4890002ac801841736c000611c20800088b7de8001e1e91e400060807a15008ad08028429a20000636dbe40074b7d9b4002808002f900774c819a080071fb268f880b80806e4500022880f60800d0307f92c800e116410001008015c102f2b0809e080006d0664c480880804c7901149c8096156f480032250d6c00c40800053053e4480322b04a8001e08000670922fc80540800a990066ec8276080352d001538838203471c009c08002690800337008dfd005a08070ff01a148800e1cd764003c088502700001c80de,
  0x7e1c4006c080147117720c80480800ed500322c8040080023303293480242941740030080187d03702c80062714d000c0152610008c093968000c08009eb023840800c08066290009e88010082a5ed000168802c162d7000060f7a44001608004eb064c68803c317d00004208003d106573c802008a2b40022055e1800ae3f88a40024425dcc002408b0f6500003c803e147d9000580801835197b20801426d92807ba13eb04001808002c51d61e480920800b9b00367080600800bcf00a630801204c5d4002e1e3c9000140ae608003c2a7d90002e08017e9002a0c8024080373f000654802a080cf0b000fd8800c27f9000024080f077000168804808001b1009048805a196c8c00120800b15002a30801810746000080946f0002aaf437400300bc59a5000004805a08000950688e8806056db08000c08000e51291708018,
  0x8044450292ac802253f658006c080122b0357c0808a061c74000e080838f00347080280800e273ea3c0803c627888008a0dad24000219ee30003c795b78004608029a7004eb4801a0819c1b000758800c0805b1f02ede0815a048b04030608018fd05bb6083cc886638004e9ca08c00b4096a60300002480140806e290005448048534d3400180801df5000b5c8040080ffc70003cc801446ecbc002a08029e3040ae08072024ee4004843907c000408000ef01cf148054732dec004808002e708008290074f5000801e6ac00840802ae3004844800c020b9c000608198590000d0804608001af01d64c800c080068500dd7c800e08003130384d0804206c5d4002a08092a1005ff8804ea115e40192414ed805ce081ecdd000774802004ef3400120800c914f7098804ccfda4000ec1d1de800360804fff00722c8006419fb00070080dcbd001ad08002,
  0xa0cffc00104f76640056080009d01d6f0803008c2700118039de000b00801c9907318082d008023d5010a6081d2080097156b74c82de080020b297680804008003e55e0200802a0800655005a3c80180817eb500009c8080049ff400060802f81000b30800c08008bf05a118805e50f37c002408000290a817480a8080043f01479c805c04efd400a0080326300137480260801da703e140805e080024b12f1a4803208010c90200e0803008000f101c840802808002cf84021080fc0a3d2800b60800e5700347c8006c47980001608009d900960c8024080230b0094ec807208010690019f8810a368be40090080368b0087a4843e3da0a8003605c80c01c803b17c008856fcc4007e080004953fbb08054084bc2900004880268a10b4000a080279d027af880120903e4005c08012cd000f44801e08022ed01a5d0809c08006d3015d58804c080024bdaaa80805a1d025c003002c88c0008,
  0x8006b9002fe880302886d8001205d9540020080003b20c59c802222e7e0001808004ff07cb90800e31870c001681fb58000e0607b400060803bb7004f4080100800abd01a2208044080073715a118800c01ea0000c00800277080052900cb81008e4e78540038025a6c001e0802ac50039f8801c808080001e0ac0ec000208001a304d44080300800d2b011ba0800a0807a27000edc8042080188504ae088018025c9801fa098f63b00001c813208005d500cbc08180080f1af00634080beb575bc01be0821b090000c8836008014b7003f088006080043f03cc94804e08017b90215e0801608007bb8882f480480f726c000808258770009c4804602ccb800180670680012080025100825c807e08007f7a07a788024080026901209080180823b1b000540801e0800047274e2480022bfc00000c0e81d800340760800072080040f09122480ba080099b040b18814a0800199080026503cc0d002c,
  0x8239c019608000ad49e87082fa08000fb78c774802c96a15c002e08003fd0062e88002081354d0017ec800608016f7001c28804c080bb9700504080080bb4b0000c080095f1aef58800608017d5001e8c802a18d868004601af4c00440803aeb00517c800c0b356400580806f9b000a14802a0801147007248804e080263b00729c810442f7840070081ae0300009c81ce081bc770003788290d7d81801bc0521900274ae1ab800420828f430002ac80a41924ac00240a981400160280c800020806b7500232c800a080044f35bf50801201c14c003219d5e80012032074004c080302301314c8006080058f002940808008007c332df4080540b5288004608001df05aad480925796b80034080012544bb008014120188003001b208007e0802867000ca4804208002a13b5da8801c080970f002f40805a0800265449fdc80e60acf4007d20800dbd338a24811a,
  0x8000a308000b30aa465032808041090016a480e603f628002e08001c1185454802c1250a4002a04438000049789780024080118d0016b0804aa59154001008079b1004104803c082607d000e04801a08002ab0f893080ae03afb4002208007cd0863708054080092b002bc8800c08026690536d081be3e065c01082bae3c012608021af003308815608364990000dc80400961140018080055712ca4480505a73340004088b5400140802353000a5480820977b801c20295bc01022fa8a001ee03178c00c4069ec40036080052901b390800854590000a808005db06847080220803a1f015bc4829a080061f041a78800e081336300022c80240806c590055dc804608000e51029a8802a0655440044024d2400400856e630001bc8194409234001808007e1008c54803008018a724bbac800a08041770538e08002241cfc000a08018d100217880622907d40084,
  0xccd70001c0800a13050748801a0811ef3001d8c80427b806000280800053090930800639f864000c100006140f134802608177950006e080940801a21077b3880f608001c900863481860d08c0002c08001510800281021f290048080366b006ec8800c0f4e4000120801115001b1c803007982c02160218b0008413e03800ae050f24007e40c6f00054080033d04d9c8802a151184003a3b25c0003c08712db000048800c381d5000260dcc9c000444fab4002608004d50e867081729137dc0188691b2c0028824ae40026080089f03bb008004200000371ee28c06c08016cf01aca0814c01bdd802ce022e54008cddfd4400120545b0000ad60d1c009008029110121bc806e080006b080010f10d621004e0800af101135480580800f533be67480a201b630002408017cb00b3b8801e0800f1700b8bc800e080930b000310800a240264005c,
  0x80ad45001d8881880800a2179da68804808007c335c4c8801e438db400600803df3004ed4800a080abb9002148804e08012cd37f194807e0802069002a608008080986b00031080060805e450054dc80220a35000012139d7c0192021ca80110136828004001fc68001a2898f4003a061a100044080205f000cf88102040dec002805c0f401fa080ea5f000fe08460081f9010008a0802c080a223002848800ac4bc3c00020806fbb00c8f0808a0a847c000a080011b032ad8801e173cc4000e26ca7000100800dc71b621080664584cc006888b7dc0046080024b60c258806c0876bfd000030802a080083323be0c81760800053300b508072039674000a080007108003d702eb7900261d6834001c09e4f2100000c801e080181d001008802a2cf7cc000c01e66c0030080075701d13c80b622c4e000488b831001300800f430ab5d081da080952100a41c8476,
  0x8010a5038520809608178ed00023480d4b1de34000608007090a99c0805a1bf634000c08030df00326c802e7cc8780056bc5ba4000a364068005667fe1c000c087fd6f0000f4804808045e3005464801c0802ec107850480246741b4001a0807a5f0002b08012080684b0009bc80ac080040f0e72dc80560811a95001a6880224643f4003847cb9c00640800295024cfc800e17bd5000d8078aa007c00371a00018080010f284250801a0860ec500005c802408007b501525c8028a7ecd4003208001eb47fe00801808006119da23080365d960400c40806d3100054c800e100011902b7c08060070f0000b801d0700018080002908000e3146521003012b100000e6f028c0012392fc0001008da200006226b0c00369d90f800720801349003744821e0489c800c6084d91500007c83ac080026b0c357c8038ac95ac001016a7e400f6,
  0x8023ad0192f88058080281b0294d8800c08003f50a0140804808008bd127650800608001c108002950696fd005a080011b08004b1011c71003e082db2900006480962ad4d8003ada54c40024080128f005694807817efd400422442a8000c080003d1a46008032080079d01799c8016080005302c3708056be15540016035658010a0a41bc0034032a3c001202d37800a4080655700637081000808b2100033080200846da1000230807cabd5a8039e28e3bc010c083c82d00009c814cb076740102397c88003408002810320a0800c080154111407880022e49cc0082065a000042062bec00d408000c508000df0d921d009c0f5d640136080023b03b13080320c79dc002a08001850212788018065168000408005d100c24080a48564c8003c056d80002e0d608c001801ca6400f00800985014ae4801a0804f070105a0813208d0ebb00002c8196cc9ed00318,
  0x800955193e188278033ba80082083510700012c801408012470044d480221577b801263764c401640809e5f00748c8298a79ed400aa08004a9ca43208022080160903ce1c8066080edc5001110802cbde7e8002e255b4c006c03a07400129f2d6000089e9410000ca77088007608c1cbb000084806e0801bd700809080660800b2d0016948192857440022e0800d79019ce4806c080083f00ea5c80420e2678005808010c1093b588024080178d2b119080060918cc00064f35a8000c0800e59075f60806c1fbcd8004e0945e2300000c80866012e001ce0801d69000b7482d60809ce90013d88034080adf30001b0804e080020902504480123ce550000c1451b8001e1c5804002a04dec8005040859800ac082b90700051080260804801000914800c08259870000a48010be30d4002608005cf5f0e008024080392302441880a00474180038,
  0x80076d6eaf24804208012530e8ff8800e08007b500a9e480600800cb5090c0482f20801051004c388030080a2c50001988174265a40015c080136d22d568801408ae5350000208048080b0b1000b30808a0cada4002e080089f29a5a0801a2e97b4005a082e9b500005880240800ce300497080b80801a6b0f6fc080260806e15002e4c802e080794b008c8880a20800fb501bc9c803c17be0c002ca2a67c00dc08015111254248176080016108004ff00d961032428029800960808eab0001dc804c0800bdd0039fc805c080464500b7348046080006108000890a05f1002a806694003c08040b7001f1480308ac03c009e3d38c801380804aef004df880a20800287011f24809c08115430008a4808e0800ffd0b3e208090080001f36300080600800f4d0b52c0804e080009702a99c801e0800ae7063b58801e02a264007abb8578003c080082100dfc081240800c83152aa880620800e9b0054c480360801c2b0035d8801c024930004e080141b01cf5c804e,
  0x80051720262c806c081dd5b00140480740826fd1000e448028080025102ff64801e02025000fc65b968000c08002830105c080f002dae000b4085736d000198801a08000bf095a1c827c04129c0040082ebf10000fc800e080fbf3002450801003c1b0002003f7f00030294e30006608039a1002d1481120800b2903c300805a0937e3300002480ea01efd800c8080010f269cc883f4080016109e70080200800419060ac0801231f04c000425e21c001a6ccbe0006408002a1080031300bbf9005408000952506b0801a080068305439480160805b0f002970800808001bb08003e501ce8100842b10980016080055115d65c803003cf540080687e8c00c6081365b0000e080609a66a00082080319f0004a48036080001d28017080b60ce11c0118080358f000b7c800e0801b050204e88088080006576b0d88080082d953000238819c08009a9081e70802a11f0340002080a65100111880240800e171028908022,
  0x800dff002ba0800608009fd300104804e2cc618017a08035d50096148016080003b08000830b2ed94048082cc8000e080092b02ece480820800e873e95f8805c02f21000480802bbd09cca080420baa57b00000480700807aa1004434801409d8dc00461127b8006c0720300002b86a14001c6ba0fc00660218b80018080015d00b5c88114080023b0618f0801e080016f06fb9480480805b4900039c80de0f9108048808044ad001af8803a080015b0c31d4809e2559b80070080891b001db8809c0800e2f00a1108048083ad8d0001e0805c08000e30337288012080043f0127b4805406295400220819a930000d8802c09aac000126738c400900856cf5000184805a080658f01091880cc08002a5042df0800608005d50570ec801001bfe4005a08058970040b0800c08038dd00085880140e1d10001e020c8c000c080e2ab000bbc804208bcd7900002880dedcdaec002a14eb980046,
  0x292464010a080061f010fb88064109e6000905fac00003202a07c0076059190009c4bd5a8000e08bca2900003481f60800251012990804a080cd5b0001348060029b24002e0daac0008a1e8c34001a0802d07006d18802208064f70009b4803e082c0410002f882d035e46801fc080052f0059a0801408010fd010e8880060800de5019bc4800a08021b500145880180272e80078666b58007e0801ec100d2e4804413bfc4006485560c00a208442a3000318803c080074500c870803c08075e50006d8806c08004699d9620821cc16878012008004cf9201a880020802bf901717c803c2cf1f4002403a6ac0024081fc7b00034c801e0810ccd0000e0806408034f100cb288032080059f039e0c803c13c58c001003f1ec000804284400060800dfd510bc0801e79829c006402f00400120436c8003008046c700eda880500800373071048851c,
  0x87107c003c03af34001216e07005680807b37000240802608095170024a480480907ee500004c80a84db1740016103488000808004a30800503008189002808005930142f8803208002dd05e90c8048080030100518c803c020e4c002a0801ea100090880a80412e801b0081f9b10008f8803620126c00160800595053e80808a080144514739c803e01a09000040801f7b001848808a01eb1c0006258768000c08019310636f08018080094d03df80802408071210008e88120036978018008001910212b8818c087052900012082161a59d401dc0c08d4000c020bfc001602c1a8001e2c988c006245fb78000a0d3fa4002c0802f6f0010dc804e080022300ead0804608011ef009b948014389fbc0148080062301b15c800e081da07000d30800a080069d066f2480ce082714f0000a080520800ffd0014ac818804ee840030c6a0e4021029a96400b8,
  0x80028d013dfc80a808027a70012d4855e0305b000402082900018080098f02976080060807faf0058bc801e33a7b8002a08002a5080042700b34d002a51f330005c3f8eb8002e08017bf04a4fc800c085bb0b0000548006080109109a4888014080037103f4f0800c080913d000b18803a0f1cbc00ae24274800260815493001324809a77eff800360805ae500ee2c800e0807aa500106080480808ce30021b08088081938b0003c080262ed884002808059f500084c8006080079d02971880a808006cd1cdc88800203a33c003cb426a402888d676c015c0b5fcc005e0800cf10153488012080f50b0005f4806008000a702105480ea080263f030e70815c08026b3011418823402f55000ae3b259c0092726590001c08227e300100880660800ec3005bec800e080baaf0015108082090ffc00362c0220003221653c000603b8f0001608004d5005244800208001a300e8c0808a,
  0x8011c50019288022080183500186c801208013071299f0809e08003f506efb4800c6c75940078133eec0042c8e47800400873e9b00004880060817dfb00015c801a0842109000038824403bfa0000e2d739400ac49a55c00840801697003024804e0801af305c8c880083b5078005243308c016a08041b700508084fc1791a8003208182830003c4802403d09400280804df9001bfc801808052bb000bdc803e0800a850037a0801e0803c17004d44802808018e500407480a408c328100001c80060800151058c00802a2da75c000a1de6c8000c0805f11000a80807e08150b90001a4805a081be5d0004b080ae0804aef002e1480aa082e30f0000e0800608027af01381c805e0f29e800240800b890031b080d2080015dbc4ef4804a08006df630db8801c0800e4b50b56080d4080020b02c1f88004080024b028350800c080085f0054d880366a422c001e08041ab000510801a1fbd3c0096221c3002fa,
  0x805bc900125880ac08004b111b2f0805484af3800565993cc01744aee7c0354080031d1fdf8483be317b50000c080887b0004988014080b7050047f0804208104bd0003ac801c080283100b9ac8002082752f000730806408158930007f88020081683d000238802e0e61e400380802e0701ed9c80280800647010d94800608000d3032640808c08002b3466748800a080d6d900083480187adaec002c08a93bb000034804cabbba400240fac44001e080a10f000690801408075a700ec18805810a2c8005a02157c0024108bf4002c02fc8c00460804bf100f948802408010c100189080241e3c7800200801dc511ef8880b4081c091000b00834608006c51bbe44801838d504003802155c00ea6386000564080033b40bcb880460800577011c7c801e668e50003664ceb400180a5c9c0030080909d0016448018075ad4001a03f2f000340867b190001088008,
  0x32b040036036c10000604e7640022088c80009e47b17400640800b89004c14801a080049300ad08811ed07a54035011101c01a2142878004401be6003120803ba70014a48004080ad530042fc800c095cf4000e08004a90040c0810c080179b206448803c01ff5000260804be300053c800a080312d0004b08012046d1c001e33a71000ae045e64001e080062304df28800808000b308000e90519c9000a080013d194e5c8032080161b005410803008001df0350f080420ea764003a717cd8018c046ce001c8080370301af1082520801df9004cd48212080c77f0003f88004080010d08002d701830100260800371021c8c80480800fd914f7f480464c1298003e01c9ac00040802467000f6c80ce08018130028a8801208085d50059cc80a00817e87000534801208007d303e0d08068080015d32cae0803ab8eef4003801b1cc004c080c5750006248032080134900bfc080cc,
  0x8445090000f080900a9770001a02383400044029e40008103bc40046080059301f818802a0801cf300450c8056080020b08b1c880720800b6f0dbbbc80049d52ac001808011d7026b5c804208018c701efa88150080076d0088f882ac08000b51834808014081dc5f00021880fa02577c0192c795c001f8080044f0811b0800e080084123816c805a080689f0005808016080078d00218480840800ad9086ff4807e096756d000030800c08000b302a0a8800c08004fd1f61a0800203e44c004204d37800a00801da50026e8804808457d900046880323f3e5c00480800449064fcc80060800a8100fc08806608024d70079348048083d53d00064c8082070f6801d63b818c0298092c94900000c80f208300df0004888120080685d011f3881181b583800840801529257f1080e40808fad00a0688048080015b5afca8812e11d46c005816b2dc00300800185040adc80240801c81000b1c802c08001912171748048,
  0x8006f70411a0802e080095500255c803208016a9001a60802406a2c800540800eb1004070806406e358002a23f8d4006e03e55801661280640248140ddc038e08001fd11a600814c33ec18020408303bf0000a0803408089ef00d848803808017330050088004028680000819b7700034100001f5d6fa8800c080d873000330803c039c180062089754100003480100803a67000d14803e2c8558000408002bd0257d080600800e1d31ab5080020802e8500595c80e20806c5f0009a8800c080017f00e5b0801201fd040092920488002205a114001e0800517009ca8801a031c1c0036100008985313880b80800293010fc882ea08074e7008af481e0080016f122cd4828e062a88000a0800199314db4804206af5000ba4dae6400503a9bdc00f00801a1100277c801021483c00260800b4710ee30803c175948000a03603c00063aa2380024,
  0x809a9d009c4c800a0800f0d001800802c080015b08002510121a9006a6739d4004e08005f30d6248801a4c08a4004c8b9a0402220803571011e6881160fea040232413e0800500755f8010c0897df900006080200a38e000300e50c000a2080259f005654800c233a04000c11f2340042db0998000c2409b000300800bcf526d9080340803437069108800c08a81000c6023934027e042428000a4cc41c0012080680901bdb0800e11a34400460817bd90010c8805c7a25700042080044901aaa480580804be5006d44857004167c005c08008ad00cd848066048ce800ae6e4cdc00043c090c006c0f0b04004a41cb88000408012bf0b48408014047b880040080072700c888807e03c324001a1a7d280036692eb40022087ae0100010880420cefdc00200805afb018fec800a0800c6d0153608020,
  0x80057734f054800a594360000608009f70018cc804208030fb005d9080140800133014948806408002230a74608030303840002a0800043075da48054083fd0d0005048200081978700015481b641abc80006084d7530000a4802e0692d000960801ebb000f3c800c085620300005480ba0802da900169880480d90f8000808007eb025e2880040800b65055fb080060a92c5b00000c803c0800d0f006174800208653590000c8801608000ad4a550c801408d664009c4486f4006aae9528003c08d50d3000030803c0804d2902a018804ebed39400b405e1f40024024b6400180e5644006299dec80012082383f00046c80a067c914025a08a70bd0000a08226049d7c0138080963b001224806208008bf52f760802208f16c001a41c9180004080013d08001a30bb861003008007730381008062051f04002a01f35800a216af0c0172080010101d64081080801073015c9080ce,
  0x1c7bd4001e286458002408001bb0d01d0805a07b8dc00740a3b8c001c08342850000e4803059d6fc002c0800e9b059714802203078000182b293000604bb37004443379f801520800fa3010c04804008001910eacb4839008d4d4001a08006d3523eb0806c0c7378002a08018491b64e4800a0800d8d0022b0800814ecc000220800829023274808a084c4210000788032040bdc000c080384b008c2c801e48d0d0005203a9d40012080064d01549880384f5b18004208008c30aae64800a0d2c60000e01b5a400826393c00066099804008c169cac00ae13990002f410000c10f8098821008003cb004e0880520825f1f0001a4805a4f75e0004408076c3000bf8801808045ef0028e8803c05fab0004c080031317c688802c3f2380001003c36000480d13d000b40805da300034881c41f98e00096,
  0x80835100e804801e080001d2d8000802a080006708005db04f66500120733b80072d58404004e19f8e803546831e000e202dc0c005a08005a7017448800e0806403000a0c8088082729900006c8290080e915000f3480360800eb9003eb0805a082fc7100004c804823d6740016633240001e08000e52599bc810e01d988008c0e825000ac1e4cf800120800a6700aee480060800c890286088020388448004e0202ac00180800eb1001394800a0df6f8001e081551b0004bc80e60a8ce000dc5f3088006c1b2d30014a0800067080019108db9501b8804e540054039a0400060bd53803603f9bc800820803b450013a480fe95e1a801560800151080029500f3350040080179b001a1c8008080269b0443b4800c0276ac001e080008b08000bf01d609006408001670a1c40801803021000021c12cc00cc0802239001e7c80460364080042080077340a40c8048,
  0x991400012080a6c1000254800c0811bc90001dc803c4ee5c400060677000030058720004201aecc031e08001af08002950566e1042c080089f504bc881b6081ba4b0001b4800a365388002408001b108006d30096c1001eb55834005aaa6910000e0801241004c6c8024312cdc001e02c45000180803b2d04ea0080400800139013680802a0802fb301c404807e0801511008070803679f944001203a3200062227324000405d2c40006081ddd300007880800adfa800788f3df80046080ae2300219c803c0800e2117ca24801a04796002204b8760000c068358001e073a64001208018a700c3d880600800097080021d05cd1901b606db6c04bc0835d400540800709045b04800e036b80001008005957b486080a40800e570235b8803a080003d080022d0f2cc50030081772b0019d4802408002dd01f8848078080089f003a2c803c08022f700090c80141ce7640018,
  0x80862f0065f8800608030d7057c64802809c1a2300000c808c08f65400100844d9b000474800cda1e6400120bc2c8000c10c65000320568340058083d0c100003c808a1be4a8013207898401c808004bd03eae481cecc9c48006006976801562e395c00840803cbf000a5c80440464ec008a085792300009880221f4e14008401e06c01b608001f32371508014080e8ed00030880ba081165f0044bc8018087485d00003480300800869008e1c801e08004490db808803007ec3800181ef9f8001c080008b16bc0080260800cf100265480ca023be002f00801db70182c080a80802a83001810807008001d3011f70833608004490b13e4803008076030029dc80fc6f764400180656dc00020800623021b3880220812dbb0042248024080010109324c80960ca260013e0803419016b6c8024042eac002c05e6fc001e0287d8000c08007551da6508018,
  0x43e8400d2b0a618008c43a27001a885614002a85de9f0040004df7000121a25fc001208033c102a4088020080041b08005fb00a2f9003008045bb019838800408002f51bea00802608001eb12a5d48012021230001606e49c0032080044500b900804808022f70097d0801204f754004608000b308000b502db41002a028cd400a80800cbb00936c80020801fe105474880e4adfc500070080034700903080b004d090019c080881b000ac8803239f0440046080264b000ca88026080900d0001dc805203f4f800300e0b0800f0080968f00040880e0080b7d300308883d2080007f080009d01d3e5005a02e9a0007215c88c00face548800140802d710330208028081e8d50003f0802c8ab008002e25581c001a0806839000ed880340803a3101500080d808005bf008190c1b2077a0401201caee4001c08401650000fc801a08023630638c0801e08517e10000c48036,
  0x6535800061a097c0006080025100dd40804a080bd4f0081d480420819e800040801421307da080140a0b0800240801c9904f6f0807608119ad00060c800c08028750c7254800e038c90001e0800239074674806c0da254002a11b9e800400803f7d01a7d8805a0804639001d1c800e080161b101a6881c80897435000098804c0801aad085d1080800fe95001a20801f7500eb148086036260002e0801b6501f7ac800c08003f51166ac80120e82d8001277463c005c08015d70231a480180801105002a2c803a080112700bcb8800605583c00720594d800b4080153700cab081dc08205c3000bc880f63c7a0c009408008dd00e70c825418ecd40070b82dec007a3a9a3800060880b40028080009770698c800208072710003988012080f1ed002fec80360809e6f000cc880520821a6700042c803219dad0003a0803d1b0006b48056080341300085080d8116920000a,
  0x304e5c000a080017500ece880aa143eb40060080044f00de5c810e0888a3300012881aa2f9f84035a0828199000070813229cd340052080176301150880020801b410029bc80100813e310000fc80180800425009e4c80501bf69400a6082c84500082880060800295006d2c800621e2b0002a8b311c004e080c941004ce080fc08000ef01e5e880261d996c003411787c001e03c978005c782780009408024290104e881d4073f50002c080586f0013e8805a02ec54000a0803f8b01b5708056080280d00670c800c0807c4900b50c819035946c01ce35bb9002480800a7f0bd680800a0800d8b0ca71c800c08000a308000fb056d9d001408013af0ae6dc801608050b7016500806e0817299001ba4801208026830a780080fa080e2750001a4806c080d5310025a4802408015430029948038938294008408009f7002254802a091d6eb00002080be081f111000144828435968c022c0801faf01062c8036,
  0x27988007001c27800c00378d8002a04794c02ba080075100f13083d60802149002b2c826608001337ee4b8802a0800a3d019d84800a08001370a61d0802abc71ec0020080d823000acc806004c3c4001c1302e400320809fc10006808022080349701aab480420800aa910549880380e91c80004087b7b10000c0800c05e8a800260800e4b03c27480720b84c8001e1da80c000ab648b800480800971014e6880f60800de700dd04800e082a997000c1080f6080217d01d7f4800a0800089970b30805a29e26c001e13902000d2080132d33bf94824c36318c04a00ea52c001209268000941a0d180006168f9c00084e080c00482e3e1c00ae080b213002590806408002770e2458804208010513b1bdc8018081c1710015b4800c080022d22077c808c08974570001048034080fe570001d4803c082e9c1000204804e222e280008323d0800ae,
  0x8a18cc0014de186400cc081eeff000164800a02a318007a08059d10009c48004074c940036080285b003810800c216c180212080010d0d98dc800c0803c0d0014cc8012081f1450002088082c5a774017408003c75b01dc801e08022a3008e5082a82d3fa00226080510b00251480200b698c000a0db30000540613f80042595b9c00c80774ec00220800107575400807e0804b5900141c801a0803d33007df0805a0366dc003c0800101026b9c8052080178d00d500803202f3bc00240800ffd007b7c86ae08054fd0080c8802e45591c006e0801cf30211c08006080025733020c8016080addb0009188008080e327000b18803c0801567007d0080d2080078b14dc8c802a281a88002eb69b5c002a45e0e80020080da9f000bc880100804969000768800c08002a5080032900672100302d3a80002405b998003208a2c950000ec803a080045d07bd208030099c000044,
  0x1ba0900018080078d04f900804c08000ef09adb88068080ad3f004d9880a6080029308002dd00adc5003c08041f300072c80c805533c005e64c548014005397803640802c0f0012c080182ca3f0002601a4bc00100805c7d02d75c804808000835f544c800c0802a8900a7648032838e28002429c330008408087f7012d18803408000f102ade080260ca42c003608000a305fa8880f0030ba8027a022cbc000c1e102c0018080028104d3ac802608012b928f0408060076a0000a208000bf080041b0134d5003608013ed001bb080181778e0004c080006748dba8801e174cfc008a0baaf8012e08012af0d6d9c80ee07c20000e602878c00ac03c96c014408007cd00bbec8174080caed000564800808027c5029c44804c08395330002ac80380824d6100010480407e2fc400260b73181000008806605612c00d2080069d2823b88088080080511a5588036080064904f23c8168,
  0x805261014c64801a08030bf0006e08012084a1e30000748078600c4c003408097370008ac809e207aa80040080033b008e38815e08003471a4c04804201f288008ec7be4c008a026d78001803f2580056080c54700586c808e08002c5072d80813a20b5bc00a0080068391d69480080cece400a620871000fe0837bf5000094805a084579d00044080e40866f4300002882262b247400f208000615d98f8802e5f21c400360800277194a00801203daf4001e02fb20005008010af00230081a808017270051308096121cbc00384398c4018a31b900005003cfe000120dc31c000a0835873000198800c080142f000b10801e3d27ec0032081ce8b0000d080ee08074e1004cec802a08002bd09714080d808808eb0000f0808c2d4da80198080229d006698816c08009e305859081328da8cc001a08bc88001e080864d002884801c08044ab00df44801a,
  0xb715c00500800e8f00210480460801675005e0880e0080ace7000628802e0529ec00060801aa71e1c20802a355f4400200ede3c002402ddfc00120802b6f000b60808831d55000680801a69014e0080280803d6f026cd080023d345c009a56aaf800500800acf3b72688064be9d7000380800f5b01c2a08070081e1430005408006065574019208003d105163080320800a49058e1c808404ff54003a08000c7018e7081160960ca900002c801605bd880096080026502a42c80c80801f4b0008fc836402aaa401a0071504004608008db4eea18803008000e30114a880200818941000128801e0a2f34001c08016f700f7d48006076668005c04e61000784301c0007608006550a508480143b507c0106080010f01536080c808000e3080020b013ab101601d2f5000b00800bc35ec1908006080280300163c8030039a5400280800d870a4fdc8038276d7c0178,
  0x8027ef045df8800c05f250003038f8b0000cbbcae800428214e40002080467b0023508058148860009808001f70160308004080046901ca88806203dea400060800b23002ee880163a283400541a1e4c0018080782b00039c8002080018d2a0350805208010fd28103480142f9e1c00a82a9d4c00be080003d9476b880b60b288c076c0db12c00d4096734007c02250c000208005170b365080280805c29000f00805c2e42880006081154f0028f480220800c250f50e8804e13dcc4001e08001250eb320801e0794dc001408001cf00d96c800a9c4cf80026023d4c003c066a8400521af7c00054080af7f0029588038686168003c2403b0001e1c7fb4003402f934007a080430f001e9880580813e0d000d68811608000890967e4800408006410a9cec80560801cb5020cd881ae08b67170000b483740e9f6c0208,
  0x826c810007c48034080067f016104819a0803b71008ea080a8080119b1b659081f60800a3d0d377c800e09cf5800280e8f9800fe08006df00211c80640800e7501b1748066080269f00067880cc9a14f000360804e3700042c80d42bac5c00ee6de5a0001408057230003c8808468b4f0004c08013af399888826408005ab003d50801201e474002c08188400060b2b88005a080ba5f003f5c802a08002bd0800551009581006c080dc6f0010b883000800e3b3e7418819e7ab8dc005a0800f4d042e38801608007790127bc803884c22c000a0804dcf00ef8880180806c35003258809608000bf0159fc801804c8840060080008b07200c800e080010108001612a8ce1001e0341a4004008004c123022c80243805140018080264b019fbc80749bd02c00b83d77cc007a0874387000020815c08bb49b00003880e40800869002da0803a035f0400920801cc902634885220dce2c003c04af140052,
  0x33cc00003c080eea30001688030080260500c678803602913c001e0800fa709738080440801777000e3880120800685110b64801026aeac001a0800071080058f044481004001dd0000bc0a43380006080031d00aa4480046b8a04002a02886001320525e40186081b4af0008708234080014b0eeab880140800f6b438b208036080254b002884800c08bb0270000148034080028d034c2c80080801565001c3480460820dc100007883ae0274440122bcb868000c08089270027a080420d81e4000cb0fd140010080017f0123b4801a082c09b000c10801c0811117001278801e080d459000d74807ab6633800400800cb3007f98818218eb0c00060804c0d00b338800c09a5cc300002080a80800377156710800408089b3002e38801808016cf044f58800c08004092a59408084110958000c080282103f0608056080febd000104808a429da0009a08776ad0000e480c081e7cc00f808014e702d72481e0,
  0x82390f0012fc804a04b6800012074aac011e080044905c2e08024087b14f00004880060800025187b6c801e0ab0900048080321700990080020810e1d001624801eced04000600800059080015b54e20100720800f4703cd24804602c4f0001808004c7203220801a080013d04e244804203d1a8019801cd48064c0800a4907d820813808008dd007050802408055970251588048080023b00b478802c1c06c0000a167a6c00120800c310025c8800c080085d0481b0804a0a1bfc00180770fc0028081694900195c805608006df06e630802a08000e908004810438150004093c1a500002480c60803eff014ef880081366b8002a088683100001c800c2a27340022151f68016408005ab011fc080ba0800167043184802a5861f80030080076103eeb8800c93848000ca08021e902415c815e0805f001b655460c02d0084e86f00025c82220801bef0ed920800a080014b014784801e085b900048,
  0x800b2d5b950080200803ba50011c0801c0801591157f98803208007f7007954806c089705d0000c4800a56afa80066080da8d000834811601d5c001f80f99b0003a08233710004ec83b6080f503000cd080c608b21c008e08000bf23cb98804ed4616c0078500f340036427f50003c080110b272898802a080015d01e75c800e0a925800045eda60003c080157d02dfa880740800277b79380800a087c42d00005480180800083028a1c801e0435000038080015108007c300e0f10016083bccf000654805a6ec0d0002a0fef7c009e128c20000a09e304000e16d290001c080386f009e588002020f140064084dc8900011480443a4084001c08000a308000d30e3f1d005008d84f7000014806698f0c0000608016ed11a21482ca0802345101d2081780c3c9002f05be23001060d98cc002008026f5001a5c807257eb6000dc08001252e98788006080023b03e0f48024,
  0x80ed95000460800408006a32d1a58807282761c00420804be902f310800e08018d1025c64802e033d080006080151706a64480b6080085f3149c080660802c4100713c800a08002e3942c6080360586bc002a082f0630001e080660803d210029ac80020f27d0006a1cfb9c002c08263ad0000ec813c02d3fc00da0800035048568820408128cf000430806408002d7854b08804252f4040014080c091000514801601be70003008057d301ea50800c91d17800621184ec0096072088008208002390098948044027a6c0016080684d007e908018080036d375d808012084f22f000114806e8bb980032a08005cf00a43c824c08044bf0022c48126befcb8006408019b10a998080300812a51000720804e0800565cbb8e480180b1a8c001e1a485800240800107016ad080180829f4b000060803006f8400024080007108000f107b8e90036080337f051d148032071978000c1762700088,
  0x80dfc3000ec08078631cf000240805e7300555880c0042158001274888c0036046628004617d8dc002608011a70015e083ca0801d390008ac8210080007105202c803639ba00005c49872800ee080050b00ed0c8260083264d00026c8022035fb8001e02454c006e080201100833080060800427a3e8b48018166b2c004207279000160807dcb000234803808262c1000124804c0802b990006848008095063700003480166ad4600206080060700a21480420a2b900154080a7ed0001c8809622263c000c08003d7445b24802c08003550857fc80120e880800a20e3984006079b56c0096080c7c1008bd880706821b800780801ad505e3688042080107300117c80383c0a04000408000b303a38c801a0a8ab0f0000088004080040901e75080780cb100006607fddc004a080325d0042a0801008002ef019c80819a2d54c40438040984001e,
  0x6a5194001202eb5000040801697003a68808008001335d167880c6252c8c06a808944bd00001c800a080397d008ad88012080321500af8c800c3b24c400560358300006080010dcb23cc8046084abdb0001c88090082ff800208579d800348fbd10003008062e900429080aa04009c004e085da9100008080820a5ec9500000c802408168dd001f748012437c70002022c7f0001e0800d870021c48054562d9c00240804a6b00659c80e2080187f0439e0803c0803611003318800c0b7150008aaca88c004e080230b0955208570567fc0000e02495c002e08002bd00a488800c16b630008a4220ac00080800b8d002504801e0572f0005208000c108002f502619d00b608012d101cb408106097c6c500000c817a08007c308094080260801d870033a480342f784c002003fb5c000a08165ef0012d88024082b6af0002d0808c08010f300444880040800c8909aef08008,
  0x38a2000703168c001920800ed500a85480bc081188d0005b4812a080132d2722b0811056f7700154080022302bdb881b69ac47c00840ab0540032080af57000190809a0809f7d000414811c080158f009824805a08036cd001fd0804c080185513e0a88030409d88001a0802e25008a2c801e062cd800360b0f44000c29e4540036080007f01d6d88016080c4870021fc801408007b5179f6c805208005fb0036c0800228a61400360802f41001370808804c5c000b40801387003fd88396080259301113c82b4a3cfc4000609107070000288012083f6c50000c48022080486d00b2b0809e233a5c0048060a6c004c0800c2f0d4064805a0972ff700001880140334d001b0080097700a870807008015f7006a5080260a01f5f000014802208001070219c0800e080403f0419fc8010077d0c00060800c9544b3f8800e2ff93c002408350400b40809c9d008e1c80280bb56c0014,
  0x815fa1000338801208010c901174c803403326400060815aed002eb08036080503f00234c803237c90000641dc89800204e88780010080060707dc5880020d211c000c085b0b5000044803023011c001e08028bb0ab6a0809c0801c730c752880280803929009d3880060b58cc001424ab04005e09a068000ed995d400c408004c701f884800cd2d5fc022a09395800462473d4001408836f500002c804c76983c0050080052f0d4684819026997c019808004d55f081480b408028c102706c822808002cf0b1d8c8008026314007c080470f00042c80120800653004038806e08020e7061db4803c08a28c00fc080017508001df00f4f500160801d71107400804a65cdbc008e07f170002608000fb2ef9ac800a453a50002c08035170009988006087eb770000748024094a51100002c80cc08589e7000304802a0800e1720a9688022099bc290000248134080d50b000b6c8006,
  0x8000490e7f188050080e653002918809021a8c8003a0800acf00f4bc8008080007f093f948040080eaeb005e44801a7f0b2000580803c29030e7080140812079000aa8803c1eea7000160846f9300003c8008665114007203f2b000427b2d7c010009e66400180800b2900162c81440810f51001bcc82d051f534030c0803cb50028a48246039ab0002c5be36800101413a80008080378d00045880249ddde00034081b14f00016880264aaba400900800ddb007f24800c0825339000914801208003d707c990804e081e64d0001f480300872b5100004c80167f348802600800bcb09f2f880366c4cdc000a0829b090006a8800c08001b700ebb08014080186706b36880462386140008080296f0332b480060804a7d006b00807c080107313ff6880660800b9305223c801a08e22fd00002882a06d14e803b801d3b8001a25fd14001e9115b800820c12b4003e,
  0x801bf701804c801608008db08cee080ba1647e402780801085001aa48034985ac4003208000fb08004930255b10048080266f00aa20804c194e98014a08011a509a70480440848c7300018480160801ab10e010081760661f4000a080134501740080740801a2f058ef8807c0850a8f0003608030080002f0ba240804447a47800460801cb50029f480087a7df4002403a60c0096184a68011408002d7064f00807008001f700c7e08002080015bb5cccc802e03ad400122076e44013808000d308000e903985d00a608002cf0246c0843408004630160e880040a6410002c088dc670000988010025a88005408119ed000f30807808010254da9c0800608116a100026480180801a05009444806202fbc0000a080097101541480b63af640018608229c90000a480ca08005950028e0802607811c0012082382b0001908058080c56f000300800c100002f7da7f880680800d2b0023d8806a085833f000294801e08003d79ac6088078,
  0x80044f1a130080180805281013a708038080065b014320805e080029500f8f48038080098f0dc924808e08054eb00c22880440800b7b02a6708388080060776d580803c080152b0043988006608cf400260813f99000c50800a0802681001ac4808408000fb29e08c808c42f7ac007c080042d011fac81940794a400062901500022285a44000c0a7d3c00120800101024ab0802c5563b8002a08b60c900009480d23b638000040215b8000e095bcc008808022bd00177c805c16993c006c0801c130f4f7c802e08007451510e0805408003e5036a98809014b878002008002c50641a8822e0802719000a24840e2d1d60003a10000175bc53c804a08001b70100a8804c8a51c0001e0fb76c00063c0a38003cd567800030080b01b0013e08210904200006e081bc7300008c802a43ccf00064816c480032160dcc0030082b98100017c8004083c7bb0001bc8038,
  0x2ef90000c290f080028080010f26b5a8800208047a500a264800a0a1af0006e0d68ac0006080856d006ab8808e0808747006d5c808a2f6c2800020803a4b03b684822c04f5fc00020806b11000988805408025130124708042080040900a384803c053fd400caaa6820005c0800bdd7a3be8821090626800480ad8c33000008804689b86c001a080010f571a48811a086e7a700011c8012082d20007c98e9680006080733d005c94804e080003d5c37008018080991f0018f0800c080013d1a0718802c080501b0382a0801808005db0484d08322080169f000a2c80360802173006480803c08078d3006378805c0802969006e50800a080619d0005dc806618efd0001208115550004ec80b40a341c006e0865e9d00002880e4081ed21000c4084440802e1900129880286d8918002008016e1006a28801609f82b100000c8012080092b001ed88020080063d01c588801c084ac3f000120800208089f5005404802e,
  0x1f59dc002a0800abd314800801c0800be9004d58801808001c90566b8806e2c852c0004081a9ab0003e4801e064818002c50cae00034080316d053da8808008070bb006ad880ee752d6c012c081fe7f000dd4820c080305501ff84810818d25c01a821798c00b00274dc01360800053080017b15984101640843de90000f8801c5b1f40003e1c8efc00ae099878003408007572d1e008026080646700052c801e052448002222e7740002109df0000aaebacc00860800107013cd08016dce18c001e0807edf00bdd880120800493007be4800e080b569000698806410c0e00024080008308001851ceee9000c0800b51031ec081080c69f0019804950001e208009710444648112061608003609a965700000c803808009adbc8ef4807208078a100540882c80803edb0393d880420846f390000b4806e01cd1800ca08215350001148192084ccaf000030809e0263e40012,
  0x800397007d3c800a081d2fd000258804a08002a108003e500ba4500640808e7f00ba6c805408050ef0004a4801858701c00060253980036092d49300000c800c02c46c0054080015d048c8480fc08005cb0349a4817a120ab00230581450003c4d1e9800063330940012080008b08004ff01c9d9003c9b759000780800b8d00b260800c8dcd280054080018500eea080246daf98004c08016b50012c0807208038ff074fc4801a13de18001607c50c00840650dc001808002770069e4802a08030370638d0803020b950006815aac00030080654d00136081f2232b94032e01c6e0006c08013eb00b1a8804408000e34c8040802e0a22dc0006299c580002071e24004e02cc1800824c76c402c006ce3c002208057ef000330806805a260002e08040f900a614811c080340f00091c80f608019990068208004082ccc90003d8804808dfe7d000018801a,
  0x801d1b00353c806608013c3096338804e18ab04034e03fa9001f6080486b000b7c81b608149050029e8802a0800529004074804408005d102464c803c37345c00242490340060c1d41400580800b1b007adc801e08a6933000030801408018fd000c98800408005e70e48a0803c08026b300094880262afddc001c0805c77002eec808c080007104918c800c01bf1c001e099bd8000c020fe000304000002bd4b4cc048d0df50006c08047b10096c8825008001392f6e68829c08013ed0376408036071be40028080e917000a748086176d98002e0800943013cbc801808057890025a4805a60bda800480800c9108db58806e0817bd90016e481ce08055b10043f080f00800dc90145108064082d66500022880e4182040000e0834d1b0002b480ea047f30005404793800a2080034701060c800a0801b250049b0805a0800da3003fb48072080199302d13882de26a134004e08001750e8b2080d2,
  0x808e91000a68801a18d57c016208005fb010f7080301162f002980800e7d2b93e080e6466274050402a22c00884b6d8c004a08041cb008b18800aa152540024523bb400180801a11024f6c809809cab67000014800a080006d08d4c88012146a24004208003a100a950803008004c7cc4fb0805008009ef002470803c02aed80006081446700126480403cf2f400ce34423001b0080c3cb000230801202b5f4005e2e30500014064628004e080150b01f57c8004164f1c005a0800e9b00e67080cc080164513c878828e90d32c0278081826f00097c810802b784013803073c000a08002331f07e8801e9b0b2c002a08003b97aba28801e080090500cf848002039bd80028080089b012a68801a95ff240012080009503e6e08028061f5000c00803a8700069080ae08055d9001224812c0805e9f01464c80f008000c529a7bc8036080044f1009b0800e,
  0x5607dc000a08001076e3010800808003770911e0805e0804c5700039c80060801dd7039dc880f2084685300027480121800017210f70c00c108928005804648800080807f31000ec8801e0869b9b00005c806008531e3000074802229545800960d7c6400920a6b28300000881ea656b44062008000ef080045d0307e5003a0772e000622b819c000a0801df910783880240801ee306eac08068082b9f9000110800a02c4cc0002080040f720da8805e08534c700008480183581dc005469b5d400120801085007260801e0934a4004e08031a9008448804a080121d0790dc8010080007108002dd05d75d00200be1cc000a0800cc725bfc0808c080006508001cd108cb90004080ac63000a2080240801a7d067cc8801204595400180800aa90023ac8032081123f000160801e9c47b4006a0801b41000930805608206ff00020c809601b988001008007c3015f18803e9c7a8c007608000f104da30802c0249980058,
  0xe1644005a18fb1800ba08016c30cbb24805e08007bb10fea8810808003590b26c8802a0d33ec0020080036d02bc1c80060414680078080175d0124788028080328002c73c36000ee080e4d30001a480360800805327ac88068080035500d2b882640c10c00528087c97b0001908018080015b1c834080100805f7b0005a0800e01d744005807ed440026080d873007d788040022608002c1c9f7000e8047d60001208014710014c480720800377021b28806008813bf00013880240805d170029d0802408005e70089588044121c000042065d6400ea080055100fb98800a080a3fd00171c802a080026902a6c080484ea1d0000c059028002c08001d308003b3014741005e08000e9011f4c8014405f44006a0800905005fe8816ecb982c00a831c65c021c0a85040008082586500008c826e115e7800b09c3ab8022624210c003812781c006c,
  0x284340006346d280084080239501d6a080180800af102e830801808000e302820080200801d4b0071c0800a0aeeac00320d22a80052084405f00045c80080da1c4012a2f8ec0004808000c1019230802c080747b0003c88076057564003808012532eeac48010a8948c00620861980046044f6400600800f53051a74804209018d3000018800e1840cc00ac312b940072082577100099080240813e01000168804a080089b0480f4803a047760004408002b303d1f88004085c00900015082420800e35001dfc82d6039c20000a949aac001408392d10000a4801e080d70b000a8880043eb86000480801837038430800e080552700084480100801f97008cc480301f9284007808001bb0a49dc803008052bb013bb481206e781c035c31466c00161e74400036080071f00f0e4804ab8b7c0001608080a50048e4801403b4340064080079f0023dc802c,
  0x80427300e6ec801c06942c000208008f916d540824a0800883090f2481ee0d8c100060080025900b81080467b465c00d4080490d00086c80121a4398026408000590800115734db100660c6bc8300000480220800e3500b3a0805408ed49d000048804808003df0c7cf88054080042d1a2f80800e0da4d4002e08001ebbfe368801e080b8eb00a0a4801e7af8b002120b6ee400ae14a1300010131b50001a0b80729000004802e080136700df20800c08002b332adc8805a04a8ec00300cb304014c19de24010e2ca080006608000c50690c4807c080038b0144e480200800c910030d480340801e1301911c808412f4ec00060804faf002d008072080121d0eb044803602547001d0080fa13000fb080940800425039558803226aafc01bc0857cd100004c8312292ef800c60259e4002e080045d0e2b0080303c73e0001e8d0dbc00020b58200028074cd0004e,
  0x80015d01add0800a0800779004dc4800c080444b000474802a155c100012023d0c000c33267c00562ed278002e058b0c0122082f58001004dc88007a08087bb001864800c033b8c004608005d1010710802c08000c7080038b015269007e08003fb00b3b4806c08001df261d84802e080963b006af8805608004c7370d3c80fa080015d11c9b8809c08618c50000f0810811c28001020800d2b006114803004b65400d2080386500d9f8851c0804a890009c080020808f590129bc803c08004430206d4802a080083302d0b0806a09324b100000c80ec080006508000f105258d001e08011590026d880360801a210008e4800c0800a61001e14808412427c0076cb025000140ab298003a08009d907a82c80146bb7fc00060804b07006ec080280809a55000270815c080a60d002568800242d00c003a080080f0129c08048080368b001410800e08003a91c417c802a790f4000705fb3e0008c0444280066,
  0x8000e501bb4c80ba119748000c2f22f00032080611301ccc480300800c2f3a5a0c81867201a0000a0c5e2c0246080154100138080d40ffb78002e0801a0507ecfc80720647e80012138f3c00b40668f400020a10080004310500004208044a101581c80361f5c9000381675a0004208456fd0001cc806c080051b00412c80522c06a0007a08ea88300001c800a080303b006558806c080022d55e24080500802fd10092e0805e0800ce31455fc80f060837c005602ee28000a080089b014424800c080d0330007148008026fd40076080009d08000c7020f71002008000e50800265029b3100c6080b9f900072480ac0800c9d0031ec800868776400722997b8011432e73001c20808c7b00127c805208002770080e88012080062f5e24ec8356082946b0000e8806605748400a6116ca0000c03d0f8004808008cb0b3a48806008003a10a5528819a0807e71001e8c808a,
  0x804e9b002bb0803208004cd204434802e08002cf04d790808c081f7e10000b880fc08022630da5c0807808017c9000cd080340c9d08002440626000600802581002fa0801208002b304b2dc801208020e3004038804e08002650de53481ec0851c4014c0812e4100046c804608000f103e88080d8080119b01d0d081fa080082963dd9c811e08000c101662080020806c650004b4802a8e2938000a080011b23acfc800e060e180018080026b00875880a01d23c8033208008bd00303480180214fc0072080010702a37080881bc960007445edb800160802159158334807e08f63e90000308090215f100062080006b055244802a08021d7005278800a04335c00a2080006b022980802c0800907001fe88022048504003e134ac8001c1bfc30001e197e8c002a0800269005ee0804a0e483c001804c19c015c083e6a1000104817408298ff0000d4812a08000c5036498801808046c9006fd8801e,
  0x63118006a08028510a3adc80060820b69001608802a0a6c82d00000c80c8080059901253c804c08000c5800a2480180807eeb008e5c811408307810000e4800208003a1404f2080c00800301024320801c080d117000438804a4672f40424080035900da1c829c08053f50002fc80ba3111a0008e089e1e300003c80140287bc007c0dd06400320800b6f00fbc0801c86bab8005a6d5c240008032b7c00840341e4001e262100001608037070025ec801408d91bf0000448102092d08002a06c72400400b3e44000c857d84000c0801cb50b13fc80ba0801aa700b190805c08040a3002ff880de7daa54040251eae8038a0f2eb4000449791c000e080003d08004e1058281001c08002f501a0b880680803e77000518804e022174000a080443f0003d88030034a58002c03427000940e7318009c082492b000150800c0802e3709fb28803c30c5a00048,
  0xcd8610001c08003710800727005bf90060085f42f0000a8803c1f6d4000a806cbd000020817a01000374801804f39c000c021304001201c4000016080a7c90029f4806e5f4e98006408010250bdab0802004ac50001604c0d4003c0209640042669b58003c0802d89000690800e0e564c000a0800a7530b0a0806c0e4bb8000802eb080054080004903db708030335a10037811bac005980eee900048630180006208283e7000494801e4e9c800058080007f3f5d908068021500003621a874001034437c00549ec0f4003608047510022208002069bbc0058030a8c002608006a3002260800408005ab002ef88090080246700d3c8807208012bf002c7c80089b76ac0028080078b050064808aac7ca000180819639001cb0802a08084400142005f4007201cfd000280813b89001b008014,
  0x17eac4001a08000f1080063d024b9100301a48f0001224589c006608002d7026560806c05ea38005a479014002808015c511736c803c08005f300af14807227130801dc0b34700546081542b0002e48004045e64007208007bb1084c8804801d2680008030a8800825c396400140800dff174d2481562e18000192062abc003009a13c003003145400040801b4700207c8014086cb570001b480166939c0000608003a114a654805a080006b03ed00801e080b5ed0001a4805a297b10002001bd70004c0807807001548802c9f6160003008009ef01748080180800bb71886508004dd3958001808005a72be34880060a283400723c21a8007e4678a4003e08001c903ba10801c086bf75000048800608096e500789c80d2160998003c088c500060105450020aad2fbc066e0804e5f001160803644f74c0102,
  0x80ba0700a108814a3b0fd4013807340c01c60feb08002008003295430f88004080004708004a30539a100bc321db8002e0802a250403d480781ec8940048080625f0010a4804a07be6800d8189908003a080155f170b5c81ee08e7fbf00006880d208149f3002764803008003fb14585c80224dbbf0001288740c002408003d787d65c807a0800be1390cb080dc0822b11000078801223052c002c1ab66400160247b00054080151f00ebf8805c0800c9d5b74d08070049410006e10d47c01ce0baf880300255a18001630ce1c00060802a89004740802a080011b0377dc8032080db23007778801c080011909dad08086080d740040099c03d0000248092080dfd500322080ee0809cd90015e480140252a400100bcd3c000e049ae0004c08050770342a8800c0a7df000680e9960004209313c300001481424f1d78005a0801bd9000aa48060,
  0x8336e3000064800a037d7000180801867001d4080065180c400360803b2101c338803c649050002608002650101d4801614af18004e084e0f50000e480060816361000db0805008051cb0004f080602a3cb0003a08542dd000114803c03030c001208000ef25d640808a0809a5700af74805a6d97e80024082e6a900033080b00800685027290800407882801f204a1fc00c008002d7026f1c815ca4e8b40368080d04b007244801243d608004e0800065027344800c02a464003a94a7f0003c028398003e080028d0d63048042148f2800180809faf0002c8801201f0cc0082080024108003ad025441003e0804f63000394800a057ed000060ae96c003e0800c77003bd880780827329000ed880280806d3f00cdc882b20813c7500092481fe080015b00ddb880140d3720003008045c700128080a09d0d40002008021f1001900804608047ed01ec6c8018081eb0f000f548026,
  0x80464500495c801802cf04001e0522a800a808005e70232c880aa0803a2b0413bc80d80b5cc4002e0800059134058801a2dbf54005408c63c00060865600052080a74500a89c803227f9680010080002b4a6a488002083fbd5000334803a0273c0008649025c004e51ed980112080004308001af0a58f501521865b000820800c731216a486320845c8007207585c001c21fffc002001c5a400420a763650000088010080cd3f0022c8800603357c004e0800067265440c01a0b7fef7000004801c8e5534001a8b71e000460802135004dac8084810ccc006201e0f8002a0801d390af12c801208004a302b9f0807808001b111782080040f6b280122064a5405dc0800b5d00ea5c803a08001cd009c18825a0800419080050900c46d00a20800edb0134b0802e0800281cd20e4800c2846ac00480807d390045cc80260813409000220804817c6f00006,
  0xca794007e08156fb003138800208000fb0e3b3c801c04a40c00960c486000081ff55000822878a400483ecc0401b22c6ea80006080004f080028d041d3500b2080049d8f9298808c0270500052080279d03fbc481400802f4d00170c8022080015b5e9758808a6077ac01dc0829c27000c5c8322080074b016ff880540802405000b1080380806689000500801601dc340032287a50001c0800aed0e0088800e080dc0d002f8480280800199019ac4800e0dc030002a4952b400ca9767b801f408f161500002080060fb6fc001608004bd05e12880bc03feb000ac0801c55004e48801e76758c00ae3290400014307d78004640a334004401e4340010100009704710c804a08022db0177b08082080008b08000fb03468d00301f8bdc015808017ff02f20480ba08009050067e8801e019e4c007008048010005c4809c01c644003e080018508005a7012f99000a,
  0x8120d3003e3c800c08b7e270000148070072c0c0006080035b0975d8800285d5cc003408003f101a40c807a08034570044a880b80800a850940688006081e25700066c840208000fb277f68813a081cf5d0002d4819002256c02e2080004f080019934dc1100060802ba500bb8c8024b4573c00124d9da800201345780012080201b05789c801c080292300d32c8050080018d2df604801808000ef08001f70aedf50018cd50c40004a7984400500801f91002be4803008067cd0002e48046080083f076368802c080035902d1708072055b9400a6080f0010056a081a001ebe001b61abbec012c51bd2c028e08002511d7700820e080112d0e9e5c805c08006b90120ac800c055a54001c58a3f4001801e4d4000e08007735c19b080280802f27013bc080480577b0001e08007270284c4803c080024126ae94802a075d980042972774007a08004070d8130800a3a5264004e080022d025680807e,
  0x8c48eb00008480b6095ed800100811a13000528801e181bcc00180800577b5fb54803c080085d00f954802602ffc8000a080033d058fec820608002b3a84fa881fc08013270285908050339e9000223638f400060803611001800800e01f5c40058351f24001e080b1dd005a7880cc0554a000ea04c31403b0082b54100073c801208003fb0120e88064080065ba7634080500801f1b0380e0801808046e502bd30800a0801931004e3c80620801b83000e48805a0801349002944801ca7826c00208b8974001c0802e0100de6c8018274efc000608063710084a8805a0846e4100003c802a0a1bb0007a180f14002208028bd006378802c212a2001f68884a401ee08cd08000c080076d007a80801e0812eb30000dc8016080060798dee88026080011911cccc802a0206f80012371a2c002a14fc0000100802bbd002820803c080e2c100013880240873139000060804a,
  0xdbfd50031a1321b400281b6b3401a40801583001074803c02db940182992f08009cb2eb9001a808180ef00036080480800209072150800e0800f4d0171a4803a022bc0000808032f9003f7080660cd784005208004c1008c408036080040f00d44c802a0800f07058980805408013eb0281288056080ada10001cc803408070790049a480080608240012636e90000408000671c9db880440807771005f0080124ede1c003608001a37b87d084fc080118100550880e09ed758010e080152506c3c482d60438d0007808003ad03a400807e546eb400222e77c000020802ce900134c8084080413f001d8c801215eff0000a562c8c002079e6740028080002b105e7c801e0d6710001205885400320800853022628802208008513928ec80600800971018aec801e604b18000c2252d000c014ec50001a08037d500265c8052414108005a,
  0x12372c0002025730001008064390253508030080786d01917081380806c31010a408122081408300125c801c39ea9c001a0802be7001910803a08dc24018c03638400b0ce5d44023408003f101bcd4809c0801885000a048010082929900030c800283b2e0000a3ee65c000c05e50c00120b78d00026099a34001c082e5b5000054801e08000e908001a3012031005c316618000415873000e604f63400a602dd98016a077fd4001208046c9013600803c0800c6d02b3b8808208004ffba37a4811c08027c507222481aea524f0003c08442850002288180089931900001880200a9538006c158a20002e04c1ac01ee0816f7f0000e880dc0ed2700018083d37300024080780800713023c70801a08029e3000554800a2edd78000e19f5c40028080275500758480020800eb10014488030080e801000d7880246a52b00024075478007c,
  0xa492400580800b8d0970a4802a3c4a5800660efdcc000e080115f12013080180846d090000e080100800469005100803850687000462699dc003c0800959179b74808c0b42d40030a36a4407cc08000bf080010f047d85002a0b2548001273eb1c00020226000046080227f0bfff480441377ec002a04f49800ea0a55d401901bbba40056080298f000ed8807008002a14a4528800202c53c00220800eb91931d0802403b508002c080f121003310805a024ea4012c081adeb000e44808e080006d021f48803003dd28007e1c6dc4002c08003fb0159bc80f4250ac403dabc27d80054416470001c14791800d40821a670004d08060c82f1000060802069066a3480464966f80018080004f80ef6880203bc428001e0800b471b0044801c0800ce300438c8194082a04100098c8192082b9ab0003b88018c2d3980022,
  0x427e00206080aced0030c4801e0802c410011c880b2074cac003ed44598002e027ad40048080addb000b0480620eee68005a08003cb06376480280f563400740482cc013208005ad033748803410b2d0002a081e15d0000fc80c6080038f17de70807a18f87400d20800ab5022e8880a008254f50010f8821c08124cf0011a08032031424002808020ed1668b480240b26ec00300800757003aec805c08025e10040c4803a2c2bd8002c08006c5bcd080802a0509e40042bc8798008284c2f404880219940046080029501fc98800c080260f0405f0802a09a968300000c804a036fb8000cb36f5000120809f37003014800a199c98009608000ad08000c502b885004a022318004208031f700a5048072080013d07f7f0803a080015108005cf01953d002608000970ebf10805445a468004c04e450015e0b29540066080061f03e968805402e4200012,
  0x2c91c00560801069006298805e29af0c00fe08001cf04d7d0815a01c52402e208200b3000108807408e42890000708010080010f0e343082d6080e6cb00362480022094e0001208312bb000064800a0800ad99bc5f8804a0c7fdc00220e1450001ac098b4004608026650162f0802c054de800e80232f800d2080742d00038480200818ceb00030480100808231008c048002100003b069460803008008512762c0805a08003fd30a3dc80602dc86c00d6080472f00222080ce0551e4004c0800bb93a18bc82c60800067080010d0f0aa1013808006a11fa51082c4ae9bd800480806f17000358803c08003b90071608016089adff00006c802c12c21400040ef69400661c22280036087cb4000e0800043429b008052364adc003808015f7000b2c8106067c20009c0801e89090d38803c2ed19000508b0550002e56cfc4010201f8f0018e08025d9002404809a,
  0x6b71a8005e08018ad1c439480320800443037238800c080035f022790804e1bd93400360802e37005548846cb09fd000180800c0b04a400802a1c28ac005c90b7ac000c082fb630000bc80182bd9ec007e080dc61000a1080ae224224000a80a24000420800137d72e84808c0818e1d000cec803a080159b00b3d080301201b0012215395c01060bf58000920800185080025101d44d005e07c860006608352c10006fc802c9a8f14010e76e02000400814009000f60800c1ca29800960801cb5007074806e08c5a7300004080400800f53001bc0800e0f0814005208022e500468080120800b2300e9648020231454005a0df618002808007571ce1f8801e0812d61001f7480504e112c0006081a7d7001bd0801c0aa298002a0800e59011cc4806804d27c003a0809f05000a20804808002a5045a50803c08269d1000198808a84a1c40024070dc40024,
  0x800e5d04fc68801e0800cb900902480c8080067f009a4c800a0869ae5000078805c026360004c083a9ed0000488002c8071c00c0902abc00d8080060d200aec805a07942000480800347069f5080ae175aec0024080009d0dbcf4805816518c00364f28d002547fbf3800ba080259f07cd848012080030100a6d080642df9180026080037109bbf4801e3a0ac0006c080018d01b77880546fd0c0001003bee00048080023904a1f080320b9794002208024fb0018a880a42f9a20002a0803ba700943480580800c770019a4823c0553ac00040326940018084f00f00006c807208a08b500001880487bbb0800900871c95000138805006d238002e080019101c1ac8026031250002e21c57c00c008bdccd00003c801808009a31ccb6c808c081ab6f000c14801215111800601c70080096081e223000b0c80e20805f990035b88132080042704fac48176,
  0x8001df033ab4803a20d1c80044080112d027bf080cc08033fd007da880360809e510004348010080009710f65c806828cb640006782ef0003c0be468007c037fe000180800029114330802008025930038b0804e04edfc008e080399506d39881ee0325e404000801dc50090fc803208043690224d880880800aab054168801808001070aa6e88020080229f00119880cc0bc860028608004630192b4800608000e90199388012080029353c214804808005db00d674804408461c00422112f800280cbf28003c08003c70207c0800608000290ab324800c0807c070156b4803e080101f034ba0800a0ed1a4003208004eb0a0af8809c08000b5080020902cbf1004801ece0000c080206502669880360809a0f001c54800a391998007e18992401bc080077905c8448330080fdb7000324809608023c9004728803201abc4009c2ff24c002ac6b8d8006c0808eff00140080466631a4001e,
  0x803f79012eac8128080aa4d002dd4803412159c001408019510dfafc8018080055d0049dc8190044acc01620af5c003020803e57031e6480a202bfe8000c08346c9000160808a288e6c000c061f0c002e08008590ce9b880180800a3909f01880120801279023ab480200f87c4006a0829e8b00093080540801933261f18803006b328003208006236e440c8052080092f5dd1a0801408000c70172e880460cb904003e08316a90000b0830c0276f8003001bdb80006080013d012014801008043e702274c80060801949049200800c080029508002f501273900a838e488003c29c8e000b40838d7700052884046cd2d00010085170001a31fd44000a7943e80002081208300160c803a0825ea7000c30806c0800259017d4880420813bbf00284480ae08d073b0000488186083427700005480f0081d74100045c803608005990f71408020689f800030080ac5700c92080064d441c0024,
  0x800acf0b8d6c83e8080015b05402481ac0812fc10005d48048a683bc013005825400726c90f000aa0f1ae400600f72f40010c7a2a4002a080008b08001190d873900142a05e0001e08007ed00efa480ca0801aab032c108008081c83d0001c0803408001fd02d4f880246ecfd0001e08a17400200800e4b4951ac804c081726300129c80020c9a18003a6cf06c0036080cc23003468801410c2b00042237b14007808000df7938a48354483a3c006696c66801e008018d91c97a883de0f3874004e0802cb7062ed0808e080275f03fbac8012561990000c23ba28003c024c6000605ae3a000180800049b504d080da40153c00040800db70205a4801208029f3030f90800603ce7c000c08016b50150cc8054080198100156c8032479a20000608004430896d480ca08118a900360080380803121016bb0802e05fc0401dc3583c40124,
  0x83091f0002e4804e070f780070080052f19e1c880786af338028eb155740080080048b0096bc809608019930033a0814808006fb55b810824202386400f65d69a0000601b29c00160846780078a86dc8005a0802f750554dc805008b620f00001c801c08000290b91548068080258d037b948022b1bd78002c0800c83001dc0800a20937c00020800611008f08801c081da67001ad0805a0804067000a74802619ad700030087b0c10000b08082a1e944038608013df00500080700800cbb3bfd60818c08001df50983881e608012df042354800e08003a9006260801601ea1401f204d9d000c00800d850020d0802c786a48004608890d700009c800808251e90009a480120800377019c5880340805ebb0015f08074080003b080005904e309007e08019db02ca8c801c0800d2d01949480560801237000cb88018080019100d768801e0801da7000d0480280911a1300002480a8080263f04b0b48080080050b02c9e48138,
  0x8000830cb6ac808c04d834002e02c3400030bf83e0003221d21400f00a39f4002e08108ad0006c0800eb9510c004e190bb8001602085c000c9dd4cc00ae7d4f48002c09a837f000010811a0800c91002f54804008bc5f1000054800e0805e1b009f40802a0805449001b74800a3b41c800309b9298005c0d90400006957f04001c080501b026e5c802008000d308001fd011fbd003016039400525775d800120819643000a2c803608069bb0004f88128088007b0000388010080074b4b6438831a0802ba90025548028d17ef40024571bcc00140286fc01c81a525c01c608039250004c880ce0800eb704270c80342d999c0024b87a9c008c080028108002f90071ed001608054e90034f8817c08007d35005a08016020dfc001a900d400046080bc3300018c801a0805dfd014a80800673dd040054081d12b00138480580800241044b5c8044,
  0x805671016bd0816e7f177401540206dc001408009770289048024080d1c3005a1482b00ece5c000e9fbd40013c080f8590015a880544bd9200012083883700012c80180801297016b3c804a01dfa8000c080009702c7e08004080142f00f7c8802408002dd34adf080200800449006cb080ee08013d50c36cc806e0846e8008a0804729007984803418d044042840902401de271830003e06e324001e0e753800040806a67000570802a08000e3844a0480660815cd700015080620801c8b000dac812a0800377010a288032528f94031c080c7bd0004d480080d9afc00060c89e000100800bb706768080300805d470101a080440800f43005488800a4d3604003e052528004e080080f013aec80040802a6b0009548012126b4000121b3c6c00120807e43001308805649313c00d008008270eb0a484e808023bf00697c80400358440050080032b05818480c4,
  0xdcbbbc00580803f5f005ae48006137418000e02494c00280f711c00180801bf7001b3c802608010f3004240803008006d900c1a08024418268000a181cd4000e08e118005a0907df700004480280805e4900051c805c08053ef0017d4804603f660002c044a380018520bc8006608003a16e369c82ac303064011808000e5034f74856c2a01c4006a124908000258de6400160807e2900ebf880480800449007b78801a08062e90007e4800a02d2d0000808006551208808022080148d008ed4805a1ba2a800660800acf034254801a080007f0200f8800c0a51d0003a080c7fd001554802cd4fec400103ca08c00080800d6900edf48016080491904387880c0b81ef8008a01d6dc00aa082ca7300032080341622e8003c72ca800080080326b0066808072ca8a0c00281c358400fe1ec65000be04782c0212,
  0x7cc8c0004e080058f0075b4800c04b2f4001e0800e090025508006080010d1566fc80860640b800e2080042d005a3c851c08072e30010ec803c08057c5016fec802a08017950170708002080143300cf5c8030086c53500017c80480889d7f00007481000806faf0179dc800e7692e00034491f5800080802c69065b48803a0660e40090027c84003808049400d267c3c0002240125c00080801cb5095ddc80660818f490007a08090080006708001c13154010046525084001808006d9157e24800879e49c004804e2fc003009b2e4000440c8b4000e0805b3d002b60800aae83040002204dd8000c092ff0002808022f702aae0804877a930017c08156a90006c884fc0800a85001c2080180814e730012f0802c080048b003d78802803511800aa4ab87c005e080da7100238883840800199008c70800211104c000a1c609800142240b00006,
  0x800fbb03436c80880478ec010e08000c7080022310dda900e408004c7063480800c368c8800360cb064013208006fd00241880aa0801f01006734831e03915800f008396a300009882640803055001ea080582478300002080366d0006f4800a117498000c1a3580009c080038f02e698809c08002651c38f080260807f3100576481540800db70046ec8002080246701d788802e1ba22400780877e4900003c803e0801a2f009af080101abbf0001427f5c8000a0803085001014802a080004f5dfa2080840801db300d75881160801faf05468c800c080013908001b1014da5000a0801f3911214081d60b03e4035a0801fe7071f2080ca0803e2f01848c80441bb8cc00fc0c30940012033f68001608889e70000248014080850900d0c4805203a83000b413efa8004a51b7a400160317b8001e790dc400bc081d9ff000ebc81aad16480007c060ca800021fbf440022,
  0x3fe4c001e08001b1019788806c0752d00020080052942b6b0801e080a693004d9c809c080107301895c804608001f308002830186f104a60800cb90023b4801608025f7003858801208038410175d4817cad107402ec080074b0ca6bc802c24c5e400163813c0009e0818d1f0000948016080179f001788804e1c554c003c0803b9b06ad1c804e08008e102b72880260ade24003c04b32c00069365c8000403819000320542840006080958f001e20800487220800cc080013308002f9088ec1002a080121f02c3ac8068082069900054481f008027af000f54803c0809f5300035480447edda40558b8b58c00ae2ce970019e081fd0300104c80045b983c000c0840f2b0000e4801e18e928009c01d2e00020080edc50063a0803a040074000c0bfd0c0002835bb00004232608002c0365f0000a0800edb06f8ac80021c745800d067fa280002,
  0x81177f000aa4804e080122b0491d0800c0800283009d98810a08007551a05f480e808005e779ee6481ca0807597000a008040401b80027634916400f80801f7b0031e480061007a8009c141aa000a002e920001808013c33d9d1082760801433059d0c8006515e68004e0a2ecd100000c80382de674000c08363250004c4806408011f50242ac800e0800e59062810807e27f344003008001cd0438ec80b408002c50079e4802a0cbf9800a008011ef0048a8802a0800a9725da9c8062081132700028080c01b7a000052080680300150c8026a49a5000e8080051502d9c083b0080b3090015a0800c3c3458001608015c109d9d4803c0ad136d00000c803c080029504017c80b6080385f0181c080363462f4005408069c10012f4804c08070ed00e54482ee0ac9c800aa0868deb000034800608002950172a88064682a10001a04063c010203a38800360802a730027a4801c08149db0028148018,
  0x8074890003648028080021d1516bc803008006cd0342fc804208000c701e6f0809841aa000094080425300f6a880660d3a7c00f205ebb800a6084c6ff0001148150081c5dd0002ac81fa023c0801a408001b108001c907850101060f80dc0048495dbc006e08018df011cc8802e02b2b400d201dbc8000e05042c0042027ad800ee745d940068080008b080016f021a2500120800b2944f6d8804ea64594001e0466c000666653b4004008020fb006954802c085324f000034807825e05c0040d7433c00420800053038268800c080a2070002d082c009aa30034208fa8c026411114c007004f4f400240b6b44001a3f443800280800aed0158e88008063e18002a08003b3015ae48126080099b709268802401d1e000101a4000000c08058a900f198802a0bdf3c003809ec17900001480220800fd300282080300aea80002a,
  0xea42c00604972d400560272f0012c0a5e4801c63bd324009808003cb39263c8022080029301e1388042080011515d434804e0461e800200cb9a80048132f5800280262080056080e8e10005fc8066080092f006c20803408002ab0800515007de9003e08151270000ec8036097c100064080050b0089b8800c10c110003cb08c6800360801999003fe480181488e4020c082790500046c843608000c7080014b027859002616561c00160ae06000200805e2b009ca080880801eef0043b0804808005095da98080ae0800b5d011d54815c6fa92c0140028b1c002a6f5f38001e0ccffe7000004804e122a400012080003d15755c803a08000d308c62880ba080191b1456ec803608025ab03b4a880140816bb90001a08024034f780036080183717114c800a781098000e0c1cf15000004804c088a5ef00011480f608018f5009c48800e45ecbc00220802f05000e58807a,
  0x89cde500001c80420805d4f006730800a10adcc000606abf0000608017a50848648002080014b6f6dc08016080b705000ad4801e0e9e380008055d38002a0801db7001804802205eef00018080006105c7008020103940000a0523d40080080005304dfa4802e0806869017d30805a08015430018b480740800a9700eb0c800a0620a00038ceb7b00004080006d0319688006918ad400440800e5711d9a4819e0b37d350000088226080af9900224480667134c0016808039e505c550814011c050000608a5fbb0000648172080002f080020b25f80101fe080fd0f000564803e98d158002a99ef8c002e080038b0103388026aa1d54002418208c005e816048002a0800bc303744c80e6b46ec800220800053044bd4810e0b55a8000e0802aeb003e5c800a08f18c10000188006b0fdb400381d3c74002a245758012c081190039608003ad033cd48034,
  0x34795801880809c3500444882200807d770015a88006b5c7dc01da0815911000eb88032522974000608030b904bd48800c10d7700082080052f05a00c80e69ff8e0011a080061f049abc801864ae94002228e2e8001e01d3dc001a7452f800640801d39024240840808001fd00a410801413a3080022120ce4002c8b8d0c000a0803cdf00c108805408004fd04f6b08062081e917000334823e0800b111181d0803c2404f80018081e05b0000d8803e08139c900017c800c080048b00763c8048771fc4004024807c000e081742f000478801650f484001408901c70000ec806a086e4ef0001e0818e01cdb4000408000610800125159d2d001a05a268005a7c4924003608004d508262880c60811b6f0028dc804808088670015d4800a0815589000678800c080138701eae080620807aa1000e54804810010c1001ad4806c8999d40076080fb9300052886fe0eaed4000c,
  0x80069d007e408022080a289004b6c8012089441d00001880203f3ae8004008010b110903880020806f9b001504800a0800a9f00bb80811608016150a04bc812604b3c8003009047dd0000288022080201d002a8480d203024000120892ff30000cc802a0973a4d000018801e082b80700008480420800053267d98803c0d6dd0002c01a2d80022081041b0001bc802a080336b00546080480804c610003f080c01932900018080015b08001750274e1002a08004fd006d74803e0c2f30001c08974f3000078819802215801ee0805675000724801002937c005c492c1c00300f5edc01a82ec71c0084ccdf5c009e080c7a5004f0080423836bc009c3bfecc00c452ca4c00b408028130007bc8122080109333653080fc080017f0216c8801c0870de70001e0804e084878b00045c8090047724002011a70c0046ce3568012808024dd076f4880947b04e0008c08639e90000b880a0,
  0x8003ad01095c806e019e800058182e50004e080413b002cf480180800cc7002d8480060802eb10004c880020963c310000148070080044500b28c804e0812cd90006188036086498100015c805402a9fc0032080c253000b0080160811069000294800e0829c2900087880b80cb7a8007408035bd003220803a08140f30001448096083f0350000c081e60a4691100000c83e4050d24019408008bd1ff73c80100801d750043ec80720800b5119dd008020038a4000280800377004dd0801e080004308003050bb135010e080033b26590880146d4cf0003609634c00220801a2f0516c0800e0496dc004c08035c3000bac803c08026cb02b47c80b4089ad45000054803892dbcc00105a387c004a082298002408030790008c080360809ac3000afc80ae02c6d800c402853001140800259244938813408004eb0409608252080042d016eac80d801f8a4037eb1ee100010080008b17685080200808a350004108078,
  0x80595d0068048062962df800e43372a00166094dac0068080038b02f4dc80dc0849b11000054821e0800ce5193c1081140800035084a588094080019102808080420449dc01460800c774ccf70801e080982f009a4c80282d5ab40018082737f00020480241236e400440beaec00e2080316701caa0801e08018670015b4801208893570000c08014939368022e0800445123a7c811808003fd04e714808408006bb002ab481021a220000bc0531b800100809043001368802608024430618bc800a08001b7036888804e080038b08004a3004435004a0ecd28005a0801acf03031c801c08033eb064374806c0801d710043bc8080087fc5500001c8046267c48029608006fb136a3c81d4081dc4b0002fc800a07bae00018118d100044080098507956881440662e0007e18d3dc013e123cf8002a080260f000d34802a08000e91c3840803a8cd804010208013812ca9a8800e25cc0c0028,
  0x802e5b00cd5880acd891e00032082fed300060480280800d2b0121ec801208004cf007458800c0719d0003008020b1003d50825814b9e0014a05943c006608001cf08001f3098d01003c031f3800320a648c002a0803623000cb080de02ee0403c007a95c005808013bb00d404808008391d300010480220816b770028e0805ab4282c00240ff654011008036e3042dfc801608075b900f648800e080275501f244805402d3dc00420800125088790805408001758cb5c880306722f80034080413f004da0804e0800773013c2c809e08000e3020e88804808139db0003e8813e0211fc00f4084987d000174818e02ad7800a271183c008813d46c0042084fae1000060806809b8617000010821408004490c0be880a2041ff4015208003b933590080160810e7700018c80208135fc007809b8e40040217aac001e0801091053f588050084edd3000308802a0805071001a2c8004,
  0x813b49003dec801a8fb100001e09a662700001480940dc32c002008055270002bc8106080227f01299080b0070ab0000c080675b000ed8801ead5534004e231100001e12d8a4003c080615700028c8042080119b0722c88036dcb82c000408002f90915fc802a4de5000060022740001e11a954000821464c009a080037703e640802608ba78b00001480300b27bc016c0265a402e4081fa47000b148312794bd0004627129c00567aae980010080009d080058f0360d9404a080dfc300280c8006025af8003c080006b36f92080040264d800060231540036290460001802121000600817a0b0026d0809c1fdbc8004a08009f70092fc80c40800fa301c7dc805a042d380020080b9ad007a18800a08c4a9b000024804e080548f00a398812c0805da90005a0806c080010f0b4a68805c106c10000a0801915006504801e08001f700f3c08044,
  0x100003d03ae48802c2402f00004083b7d70000d8802031ee38001c0a00b00006721d640024032ebc00540800097bbf9d480545f226c005acdeb88008c0809203005ba08204082cbf300009881bc0817a3b00062080fc09e248003c02a3d0002808068e10026a08012c7230c0006080628d014c70805a08002cf08004190067a5002a080f41300250880080882a3f0000b8801046948800062414f400a804460400320800611004478802208072f50025d480304982ac002a080024b08002a502bbc1004829f9700018080a8fd002280802a0af53c000814c9ec00720803feb0091a880d208030fb001294804c080510d0006848066080001f0800161106cb1002c30d3b801028e7e3c003031748c000a0800101158e20811a09176405d00800c830043bc80020804d810007b8800a054e0400660abd6801760890ec002e026be000260ba9ac0070,
  0x31c1e000220803d73063ffc806014f13c000205e76800480802773009698804c08004b101641080140800047080041b0c683900821fa91c0042080097109480080080801813143870801c0800337015018804e0801e490016d4802a02e338008c0800503172c3080300c6d70000602325401080800fa3005e6483cc1bdb04016c6dd76c027e080611b000428801c080878f00f2d0802a0657e4001e01d70000b408003cbcffb88803c6173a0002a33d38c000e0802d3b00407080640d51680074d03f000076094e14d00000c80440800b6507d564800c080021d2ac58c80067ba52800360800a130060ac8058198a5c002a30a51800600800c9d2cd0d880fc080d2e90003c080800808eb100e6c080a20800043065af480ac14f2ec00140b9e940042098c0800460800db7002ff4813a0f5a0800fc08004e1004000842c048608015c01cd900004,
  0x1f5554001c2a05dc00180800d69099dec80307fb44400cc0802ab90a6aac8140024664013208013ed00a4d88016080016f145fa480480747b40026080c6eb0002f0801608040a90108fc80120800355098e808012c9aeb40062309358002a80d89c02580a183410000148072022d5000180800c317a7c8080840801223029f18832808000f108002ef01ec19001801edf8002a08176cb00114c8006080095f2ca588800e0800e2f0050fc801c0800d8754a0a4802a027d5000aadb3b74003607e7f00010080684b00039080060804819001eb4800c0802ccb0007d4801e30aad0007e08033ad00096c8146354b0800d26917a402620804fcf00c0c0805a08416a50000848024080094f0418d4801e94aa48002a09986400560804aed0103a8801e0800c0b2999cc807208004ff69a388802403fda0007c02d2b8045c08007e1001f50807a225e0c0012064198003c,
  0x29440000401e3a8000e09649c900001c80420b1d8800245f9030053a37b2440066b6575000045bdaa8006e7d0d1c000c08000efd05d5480640800025886ddc805a0802291020aa8802a96ae6c013408149a700044c800a1063c80012714714003806560c00242761f4004e080025707711081360800265019b24802c0811677003d8480460806bff000c0080200f5a40005a080181d01457c80820afb48001805b488003e08225bb0004248052826668001e0800f5311cbec8048080217d003e648236080006b0cd280842c0854c80028080bf8005a08000ad08003b90a0a950006080047f0032e880126cd674007e08003a90a9f68804801f8d8000e080545300043c80960800d55005a20800605eccc003c08001fd08c5dc8018080295d002b3c81e00e13ec001c0802bbd007a04804e08d1f800ea08023030030e48056030728001e,
  0x80051b0174b08036169bdc04da08000e96758f081a830000038f7260803e0825abf00058c802a7d38700034080efe1000648808c01a23000242f9978009a0812f4f001a948038080478901df9c800a080002f08005c90a875100b60804b1300f07480e205fca0002a03c21c000e20c090000408035dd006a388054080090787fa80806003eac0002099ae80000a080002908000e578b8750026977f6000884a18d0018c080079f0038b880f038713804aa0800a8534e71480ea0800a1f015ff0801a0801345124edc801e080158f005680802e0ef5ec00260801349007208800617dafc001e08003b3090f50804203a8a400720984280040a254d800140800b1b16858080180803ff1003790800c099f280010052a58000203ecbc002ac6724000821334c400da081a97b00026881729b0d3c002409fc6c002a34f968004a080268f0041e4805a,
  0xd7d14008a080024128837081f6080139f0080dc80180801fff00132c805034d2f400280abcb4002a9c9a50000c083727f0001988104375d1000280411c0004809a5f0013e139ecc0140501efc006c080422f01e154802a080015b00ca7880420903c400180497d4001c08006d300c0e4800c0801e2504b9cc8038080cca70017bc816808033eb000b9c80161993f8001e080524300038482c608096fd00bbd080c008d0b001cc08be2f1000018804808002e703bb08801e2528ac00e0085cc8f0002848228080045d0c95cc80be08001a588bc60805ad54d64004e084b559000150806e08086d7003b14804c41718c0026413bd0004808b68d90000408010080013300c12080489119700006080055d8d6fb480740c4d84000a0800d132d8f2880780833259000408800e15482c00dc0884e6f0000e4801a080026900953080127fb9a4007008007bb0389ac80fe,
  0x5c1434000a08136e5000660808a080026597799480683f714400101692fc002a02b8d8015c08007bb2296b0804e08001d300e28c827c21cd8c006203abe8006c080059500596080f408000e308001392413990014388f70000609f990900001480a226f740002e0849fb5000054802ccb3134010011e6d40020080101f00431c80225490d8039c307950003211b1840018222b8c005a08006830149c8802a0c83b470000048090546a4c0016125ef80026593c140016080006d27c270806c080017b4779d880060804be301f7f48104082d9c025c216b4c00e0080632f0008ec803a0ace18000212cc74000c08007512705fc8006282170009631d56c003608123fb0041d88028080025f025e48804e3845c400b60233000018080521b00b7d0801809acd53000020801046d58000680ff67000de0869b2300010c8168,
  0xd5e028003208007c9041e7c80600838a8f0003ac8052080007f3fdec080141a694800340800125080015101b871007408004e1063f88809401a520003e08002d70068ec82340800133080013d0f3bcd029a0800b9b467dc880ae0805381003c1c827008075a10003648028080035b0307448068080655f001a8c80240873fd500004c804c0800527004d7c8026080059302db80807603447c00180f6dbc0042203460002a0803a6701157480a208005cf111d08804a0800c6100381480041c3b9c000c08075890122f48126c26868002c44e250003a4fa484003208051cb017818801c0808ac1000660805a4ef29400720258d8007a03e6b4005808105cd00132c845250000029243e2c1f00803c29007fe0803c288e88010809037800020800335057cec80fa080080f02c6a0800208025930253fc8070ae438c000e08003f158d7e08036080546b035104802408c89c000c2f1f5c004e46b8080162,
  0x231a78001c1f758000480808c530002108012096bac03e002726c0096080009d02266080300800b23044180808822185000c20801e950037ac80600800a9700364480f6073240000a080e68f00015c803c11fa54003c035f0400060804483025e90801808006f15a33008060080092b0021c08030041d60000c080006508001512e006900120812ae70000cc800c081478300038480b60801b6b000b20800a08000a701f53c803caefc3c0012367590003208250a500008c802208010fd02cdd880926af1bc012a0804c7f0201f0862c0800869ce3728800c0802a5f001220801c0800dc70f64f8802c080341905c650807e09155a900001c8070080187d007b0c80200801fd300cfd4801e0558c800820b5cbc0030083d0d900003c808001e36400460800e4b11059880b4080001d08000835b8a2100503ab700001602f5440008cd2cd400480806947000514801e0983ca9000028804e0878a15000074806a,
  0x80a6ff0002e480be080004f1699508036334fa4000e07b8c800640801c4f0ea840802c080193100401880e28aaefc00721dab40010432f518005801b288024c0849bad000270806008023330c59d082a2080519700259c802e0cd8f000420800b2303d5548002ce0b18003a0800df301458c800c0800fd900540c80620800119520418808a080e8bd005284800c29dc040208064a6400aa080e7050013d8801608011a503f4a48006191f70002a035c64000808172e7000db480240802ccb000ff4814a035210036008027e30052908034989bf8000e081fc090005d4802e081c7450000f08012080006520c094801402b7cc002e0c043801642883e001a208017b90271bc80360801163341550810428865800c01a44480100089ac4b000078804408100ab0021a0805201eb7c00120d1568002a08004630417e480360806227008da880380801d71034af88018,
  0x8019a90fdb8c80420800ceb54a1f081740b5cf1b000008802e08001e7080038b014a6d0006268260003c233dd800180f5388004a9c8a1c003c0800427006d7c808e081ad5f000990801a081e1cd00008c81620800c0b004f1880060dd0540016080010f0800139295ce1001a04b04c0040a1cf64002a08158ed0022088120086f2800082d69c8000401c2c0002c080076d04d548802815a818001e048ec4007a080055d011918801803dfe8003c081c2310001c0809a43eef4007a080011b080041900cf09005e1b6d4400260800a31003c1083d2276fdc04f8083178300065c802ec45de00050080100f002200801e08142870000c480220800da3041b80800c081b4f1000a98801857364800c26e7a3c002801c9a4001208018b3032dc080264176a40022b00bb00060046a10000c080026b1a0658800867b4a8004c08017f50013508086085173f000034800c,
  0x9b491f000018806c0800d4f3ab420801408001df30c11880303f49a8002e0809991000aa4809008019fd0b24ac802a210a9800b4058f20001e08010f100f0b48036adf028001804b2e800060801a8703e5ec80380801517078f8c800a05011800020800bdd002efc80a81f2304006413095c0078080063d15c1ec81e004491c00b6080008307eac080969f305c001e080135d08a4e880640805147033a5080260beb04012609659801ea0c8d5402d00a78e3700000c80120801763046fe0801e06339c00060800425006ac880501a0f38001028d92800963db8ac0008042f5c00a2080296900065880420806d3f000a3c80305155fc000a1796a00002591ab4007608011ab0219f0803801c780006c02fd98016e3233bc0006080122300464081f00800593080075500366102dc029a780006140d2402280f8bec002c,
  0x802da100e3d080180802851008d00801201c59c003c08004a3003b9480780803857001ddc8006b9bc0800248e4b2000560801147002e04800c029c9c00460b1ed00048c5b14000ba0807f33000f3c8020080072701231c80c00347bc02fe0800623012ed08036080033d6fac8c80688a2f5c0028080040701e5c4805a0800337b514f080ba01ab8c004a243ea800dc07173000060b8c44004a0ca4f00040080afd500603080300800097727ef080200800eb9033df082d0080033d1c64f08016080085d003d5c8018080be7500041480d201a070003e0800c9d0b9fb4801e0680d800180922a800dc08bb8bf0000308032063c140010080041900918c802a08e926100001880380800a1f0077088384080224f00c4c080900aa9200034082ff6b000978800e0800b5d02b4ec805e080013700b8e0800c0835a29000048801e03114c001a08014b10210988040080017b089a188030,
  0x6ceb40028081dd61000a4480180475ec000c080427300a34480320805f3b0139f083780b64200046495594002464917c00020800107063998802a0801edd0196fc80609ff0440024b670d400220ed0d8002a03aee4004808000e508001370382bd014c08000c508001cf179cbd011416259c00040801ecb00c7448126085c72500003080a40800f4d0045f8822e08016c30df46c8034080020b92d6fc801e080014b028a88801e05b5fc00081eea4c001c3e082c0006080001308001072d673900ea11a54c007a0800d8d03dbd083184dff2000960800e950249ec808a51d2e0002873f05000120800283007efc800608006cd46f4a0802408007ed3000488012620bd4000c07803c0036387690000e0801025011464800c0800161016594803008036cd07918c80280800d3f271b24802a4a7798002a02ccc4004846f6ec0054861534000679f62000d8,
  0x65a6fc0060080356501949482e80801a4d001c2c800c0805a670002f480540800095036294802c04cd2c001e08006dfc8066080100803413013e008020080299b0049c080182cf930005408079b100c1a88018102a28000c08034e102cae080b80800503007830826c1f0be801f07ea1e8000808026350389f8804c08d0f0004a4de30c0088080227300509480140800c4105a6d48064034794012c0800e7127edb4805c080009d1930fc80be0800071080022d0726f10048080070906c12080120820a010000b4802629f1b00016084b52f00003c807a0800641024550806c317d8801da0ec4c40072076a6000487e23900034082a3530000a880300803a310542b8803c260f70000208003a1006ddc80600bb9b3f0000048022032658002008010c10023d880880800fd1063498801e18755401a60800c5b288c70823834e9000186080891b0004748104821e6400040ee02c002c,
  0xd8207400ea080138701a278822808001f7013c488112067d4c009808737330001048046606738000c163620002a0ad724005a07c068003601aae40014081b4870001fc80520801d9f01a9a080b4084bbd500007880cc0800aab005ca0805047e880001c08026ef00289880780800161011ec8800202a0a4001e043d18003a082b123000204832c080b40d00039480220429d8002c0209f0005a1cabf4003c070c3400e805b38c019e054be80072080944f000c24801a022ca00064c91a2801fa080006d08000b3064e35001e0a5f880006082ee2b0000dc8034592974000808042b504b80c80f084c754000408007274b81cc80620818a31002218811408004633aac90808808000b508c40081080808209000210800208008830097cc80a208006d300f9f880be08000a7281c0480c608000590659a0806e1687e4001e0800977024dd880160b1564012c,
  0x80008b053b8080740e6338010e20fa7c048a07cc680170081b1790006c8800a08005770838a4805ac9a4400036080035f1f8d7480301f0464000e1011c800305a2438003c0800241079700804813685000420800ae70041148048080bff3000a34801008232c700009c80d87d22fc00300934bc002021aae401022d5a88001e08158b1000134807608001330585c081ca080037702151481620801537004b3881ba0809a130002f48092082c5a3000370803432b48800d40800061033640804008030010719408020080002915400082506deba0013e032e7400180802f8300327c8072080463900bbb0803e08005c900959c800c0800e4b1cddf4801e080686300f700801c047dd800cc080183b00237081281347a0012050bd2000060813747003c04801e057dd8003a594a4401567db2d80054150ed001ec0855d1d000348801408008dd025b70808a,
  0x80045d00e76080800902e000d00800eed2b0c8080ea08255ef0000fc800c0a3ccb700000c800e319858002830a9380006080008b080024105466d005606059000d0080058f01b4b0808606d7e400c40802cdb01158c807e0e034000060800277080035502dbf5006e080aee30007a8801c08000c7080020904eea1013acd26c40028080063d003c8480b63109100078080a24d000800807e05ce540012080016f0148a080288b9770001e0865c7700002480f609c8025000018801e08022bd0030b485280801d89016ac4822e08004250925808050080694f000920804e2f7b140046081eb5d00160880681081d800301d73e800120801cb70027c480be1877e800120930fa300000c80380832cc90008e4804099c594001a03aba0000408f838000e049d5c00601733b400240801549025b14808a0214a000a80803b45001130803408002835a06d8802608099ad000c4482560800a310022508018,
  0x100da800ac538a40009608001a5080061700ea9d008c080beb700094c800a4d28a8006cb1fa50007a08011f5003c8c82ceaa1c0000ec081209500351880be77c1cc0062080de9d007bb880e232cc9400547523ac00020800ce30040b8801201d8b400e8081165f003774828e080d6c7000318800e2cea2c00120801d3f002f08803401b9c00048080071f03d8908044280888003008c67d9000028803470d220000208040b103d09c804208001072096f8800a0800161150c84809608001376678a8800e084d3110000448456080030525123080244eb3f8002a0808ec70002848070114384009e078ef800240809da50037d0809a0551ac003008071050008ac801e0800655412f8080780cd7d0000c08054d1003c18808a0826ffb000c6c801e08001fd1fd538802a052cbc0030080019900c6fc802a,
]

theorem S0 : RSFrame.seg 52999813000000 52999813997456 0x410400000110500114000114100000414410014410145144000011150015410015514000545445001445510410441404451110455500411451450551544414455154551454515551451555541511555555511451415415151451545555455554555555515451511555554515555554555051455555154551555515154510551505555555554455555515554155441555555455554555411555455155551505415551554555455555454551451545515455441555555511455555555415515451151555555555455550551515555554551451555511551555455554555555555551515515515555551555555455515555555555554555455555555555554555551554455555455555515555515555555555555555555555555555555555555551555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555455555555555555555455555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999812991808 0x0 D0 7591 = true := by decide +kernel

theorem F : RSFrame.finOK 52999813000000 52999814000000 52999813997456 0x410400000110500114000114100000414410014410145144000011150015410015514000545445001445510410441404451110455500411451450551544414455154551454515551451555541511555555511451415415151451545555455554555555515451511555554515555554555051455555154551555515154510551505555555554455555515554155441555555455554555411555455155551505415551554555455555454551451545515455441555555511455555555415515451151555555555455550551515555554551451555511551555455554555555555551515515515555551555555455515555555555554555455555555555554555551554455555455555515555515555555555555555555555555555555555555551555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555455555555555555555455555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999813 * 1000000 ≤ n → n < 52999814 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999813000000 52999812991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999813 <= b) (hhi : b < 52999814) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999813 52999814 RSData.cov b hb hlo hhi
