-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065088
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:26:32.239729+00:00
-- url     : https://prove2.me/submissions/75d0d25b-c9aa-4a1d-b1f4-288845a3d674

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065088. Every even n in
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
  0x7d2ed4002e08000b30900d88032081792d0003d480b80801849014e44805408001e700f594805402946c007e02e578000208030cb00959c8016023448010466f650008a080074504c39c803608000c53bf710816e0813b1100080c8016080443b01d77880129985a4001208033b9003ae0802a055f8c00a8080080f00c66c80200802d9d000d34801c5b602c003e025eb800160800d13009f54802608022f70a5190800a080003b080008308fa0d00785edc4c02c60800a7f19b7c083fa080064d00fc9c802c0366040024701f3c0016080020907788080200800e5915f5c08024a295d80016039e040002080015110e8d8803a08032cb01136480120803b21007d10805c08000a30c7ad880346c7770002a0800dc90049748008028114002816f674002427bff400ba3c4860004208001d303f4bc801402847400040802abb0569c48014081b54d00029c80b417a89c1632,
  0x800d03008c6480900804327001404805a10e0a800740805dc1004ab08016038b5c0014080e02d004d5c807e09b1db7000020802e0cb75400060332e8003c080011b16b480804e11d1bc000208000c757f260804008032b3013da080629e59fc004c24413400f2080065b0226a08364082588b0000d882d20801d7d00277480ae0431a80058130de8000c08027d10034b0802ccc390800fa08001f30fbb8c81800861bfd000144804e0800b11078348802a081732100051c803294c610000a0800de5110b2c801a0807f6d001228800c03df90005a080021d00805c801608005170100b080560668bc002a0807d030002308064084a92100016880020e13c40042080008b08000bf06b3e1003c98e948001e20ec3c005a0465f800400800fad07b0a881041f663004a221abcc007408011d10022e4804c14b98c000e09bb91d000010805a0804e53001fc480220800bb90469c8801a,
  0x40a25400f0080013700dcdc80aea2d6f000407e7590005a080ad050059dc8038081c93d0002b480227cdfb80006166fbc0014083156700004c8028c24ccc00d8398064039208071950005308012b544dc0028080175d21eebc80020801bef051718801e9ccb5c001c080bdb30064d4804e08c04d300007880184de278000e046c7c00be0805f330007e0800c08052c7032c5883f20800d3d3f9f94800c0820b1f00164c80580800841001dc480180802e7f0039b4808c0737ec0046080151f0022688008026b780034ab1d7000e008015290790f0802407a90800be3991d4008a298ea802f607123c005a08001a500af288064080127d07e630801e0805597002904809004ac640072d258b0008c27f63800420812779000164828e08008bf006148812c031300005208002232f0904801e176a60000e0822c150001ac803a2f06d00012,
  0x80010f08002c5066a5d0098020b340018080489b000f3480180800ed500692c802208001eb0354c0800c1ed21800060295a4004aae7228001e080033d01f76c8010072f240084082736d000bac855208028210ae30080247596a8017408f1c69000030809c0808a5b00b718803c08004cf8d43e080e0074ce0004c0db40800b0c2b67800ea0def7c006042161c00123b909000480803571021ee0803605e51c0028080016f0197dc8002d8b4e00054080b5fd00254880361310a4001e9022f00004080228701b678803208001d30095bc803a082425d000e1080200800b577902b0802408089d1000428802e0802ec305c964801a08004d568be88804e069ddc00d60800107018db08146031a1402523545e001aa080017b0210bc81260801181001600800a0679740062080a6990076e880640682e0008a114bf400240808fef0018fc80a84f191c0044,
  0x8009710687a8836c080055d043050806e034304001c045cb4000208020ff000ff88006080619d003df4801208006b901d428804099d2180026080321701421c80640801ff3002cc4804a031720004c0800815104c58802013b298004e4dc1dc012a080061f00424880de4a05ec004406d7ec006608006d900b8d880b402e220000c0807f190015c8803c7f84f000120808af10027c4800a080405d023118800e08000e304dfa480420802d61002af88004080158f00111080e00802b3d0026f08090c7dbd000a0080099b01e5708002081b3950007dc801008000970dbf24802a8223d800480817acd0004f881040804bd901600081900800bcb00e8e08176093799900001c823208000f19dfe9080aa1845d4014a0833f85000208801c080229d049d108024331b1800240800869009060802008001c90195e08030080cea5000140802204a55c00cc0801021015864800e02814800a2080275f05d45480b8,
  0xb95768005408005d50eb7e08048340f90005e030b3400d40810a7b0001cc802808a1ad30000b484560b33d002a608013c300237c803e080468d0129f88052080102513cb0c80620800e9b007300804e06efa4001608000bf0832988020080375d01697880240d65d0002421f428006c0a62b0000a0a70ac001e080139f05cc408138080170f0317108008044ec0002e10000e30123b4800e110078007e08004cf21fa7c806402b3740042080074f08009590021010008901150000c038278008a0208fc00ee081663700052881e80817d0d00248880824c769400929d6a3000ccb89e88004254acb40072080092322bb308070076e30017630b37400820804a41000720814620dab4002878927c000c019ecc006e0810993001d508006141c1c00360d292800160800a81039d5c80720800d2b00a21880fc0808ee700069081d4,
  0x8000e5096594803e0800ceb007e20804c08005d513c518800c0800f7f009b10800c08d8b8001a5709040040080fb8f001c74801a08000952161f0819e771904001c08008bf0021b4804e080033500b2208030080063d1a19c08048adc7300044080207700cab880843bc8600378032150000408044fb0005e8804408052eb00082080540aa475100000880ae0ba904006a04c18800120808639006eac80667590780006089b1d90000b4800c0801c4f00395480a8080074503251483aa08007cd0194f0802a55b5a400040800841027654801e4b6768002697c7e4001608000ad08000b5042c01007e08131290005dc802007570c003408016eb0081fc83aa036ab800c402f28000840800139178e78801408004bd00bf90800a0803437031524801e080001308001cd8b3801002c080013703a078801ea13b34008204d298001205f8140014047fbc00600805623002d1c8132081dcb10004188018,
  0x80c3e30008388078081a2810001a880dc080a7ed000d8081d006f32000a20ca8dc00b8080026b45eae4806e080025f00f2b0807c080064d05b1b8806608009c70594fc804a1670f8001e02c44c003c080490d000f04801c272424001410a23c0016080a90700172880540c5bb0009c62cd1800860808f71002fb4815407869c02cc03353c00065f0780002808005512f2bf08018080061f480000808a0801d2300537c800608062210204608138080004f18d8f080300801c190147f0812e0716740034451b6c021298d2c8002a0806b75013e64803c0c01e40018080021d02959c8004080be8d0002c4800608008a5006948803203e09c006a5c1960015202603c011a080098fa24a78804e0ad0a4002e0801951005d3080600801d4b099e108006080024b00c774808608002690c2ab8804c080cc8b0032a080fe6c727401c8152d2c014e032bf8004e,
  0x801fd3032244809008000c126c01c85be29b6b00006080024101f554801429ad2400721c92f8007e0800fa701ef64801e080021d0161c080400807ebb00984080300550e000384176b0000403f2580008080990d0016a8802208056710004a48054133434004a08140210023a8813e0d00ac0184080107900a344800e08002a1010918804e08098150003d4800c0312ac007601dda80084080e50000808311bf00050080b2080022d080049d007915007a306bc800340800815009e4080243e719800140802a89001070802401f988002e0780b4005c267b6c0012081897d000370803608000fb91de7c809a0ccff003360800c410717b4812c080003b080060d05de1d006e08002690903d08034080e3110001c880c80871483000038810e0bfc74012c14a3a4002e0800ffd098208803e080051700c404804e08002513046f081000907db500003080360362340066080003d0681788068,
  0x8014330b18b0800c0800d8b0012388028110898000804b1a800c408004c708005090047d1005620faac0006081e2bd0002f88052080004308000a705487d0008551be4007008006111b864c803e055cd80010080692f000528803c080085f00c9908048080055d049bc0800808339f100005080700b1e70003e31bb44012025eba4032259fc70001e2ab1cc00300a479c000812823401cc30dc5c03a4080130d143f3c80880800167876714801ad5d700003a08001f758e624802ac88ba8000808000430d0eb8800c0a5770005808004632f79608012080122300297c80360d03b000540bbea8003e08016e50838248094080083f005544803e18c338003c0800779049b10800408066c5000378805a08002770b76cc800e021698002e0840f4500039c802c080063d03f79c8018082160700007c833c04de540034088a0370000cc803008000df04ad6c80204bbbf40094,
  0x40ed800b40418e00006080ab5b00051c80240801bd90011f4802c0800d0f03da3c8004080010d024ffc8038080039701727c80c0080103d00529480520803bd702824880144c765000602e04b00046096204003c0a9e9c00320845d0100003880a63ca11c0212080010107f35880e424e1b000d01c33b0015c4db15802f0077e48000417637000180832cc90000608024041bf8005a7fba14004a08020b90089508066138814001821c95c001008023bf06282c801e08006fd4388e8803c066e400048080217300231080740810967001ac88084d12cc000120822b4f00031480060801d6304dc30801e08020e7002204803641f218004024c2e80074100009d3918808034151a58043a03c8e40082080003d08000ad073561006c08030850040388002081a08d0000ac805a2ace50006c0801e2f05bce883041541d0008c3b6dc800b4,
  0x64bf48000e1f39e4001e17adc000120cf094003409c804004e080002b44f778802a080085f002e74801428138c002808002b33034748030081755100012c81040800c2f02cbdc8018080312700492480760807e0500acc8812e080147101100c801c08026270060e480800804b31018efc8076471b280018080074507f1b88206064eec000a08001071e57a880182526d800060800fa3001a048030080207d159d14800c080016f045f9c802a08051170008d0807801bc00004845c21004ec6b236800aa0406340090080dc31000c8c802a080079d001f90800a08a534000251d8c800240800829006290809062fd5000060b6b1c000604adc800120803b7b002b248010080e4b5003654800e43f748006c080003d9e0c008054019948005840f1b80006080468d04227c802a0801fe70ba7988152080018500cfd480a61a500801fa4e794c008e,
  0x4626c00aa0800ceb001798804e0803f37007b9480460800bcf008f4081460800f672edcb4808a03766000d0080003b7c8300806819fdb001da08029e300433484f83fc17c013e2f02900022080032900ad6480242556b400060804efb0014b880080800dff001e88802429c120000608016cf0b7cf4805808001330bf85c8084080179f00162c80ec0804327010b94805e02d9180012067cbc00240802fcf01e09c801e08058a90002a0800c0a7148000e674e9400c6080181d0bb160800608005ab00679c806aad9e80009e01f844006a0804adb0021f0802c080008908002cf05e289003a7de4340026285ea8005208037f70057e4803c03da0400e6080999b0046f080949d9308026c098db00556aca94c001ea500d8006208118a30040dc80120801d95033fe0803408007c329e518809c0c5a00002a07443c000e0813ee500391080369023140046,
  0x579cc000e14198800420485bc000a767640002a080012505bb9c8006080010d08001b7090c6100608fc5200038080005908005bf074591009a03e91c00800d4494001c080146f0016bc80020800edb3c1fc0800a79313400120805761032118800c080024100b010802a0f0d74001e05862000560800107080040701250d000a08005770088e0803c05d048003608002a50095ac800608176f3001950803c0800cb3254fb880540801a690b2e90806008052430004b0866008002e74c1c70812c08139c90003788074083cbcb0001f0800c080d69d00011880640807c4900af50800e73f9cc0060080062b016ef480c65266e8002a06da24001c023bbc002c0731e400240800a211d8ed48040080195100213c80261045f000c66058540016cc0768002c0800e710f6880803a3eba94004406836c00040836d6900066c800e14bfa00010129b400024049368001e,
  0x3919c006008009430192ec803c08813bf0000ac804e08078950038088042080043f101284800a0801f670209a08032458ad400180800b5d0bcb94812c02f2fc02860459a80066802cbc002a08031ff0274c8841a0bdf8400144d12bc0006080010f0800191051e210010511d40002608c290500001c80c42090ac0002086dded000028801e186d34000c0b974c000c08003fd049f5480a6400bf0004a01fbec003acfe238005c03b9f00036089ac6900003480240f4b7c001008001910b700c8032116f98001c066600003c0800067080010136b779001405e660001e1196fc00fa176730003208010f303179c803406c624001208017b300174081dc1239e802c4021500055208161650009648024080010d00e434803a080089f13bf608002537b5400700810c03000c24807e0800fd30039c0800604e20400440437b4001c,
  0x80008b0e3c608004021378001a451b0402100807fc90095fc8006065168005e576dbc00142b105c001843f9240042080564d000f208016bbca4c0020080c59b00372480160278e80036212bbc0036080050b229a10800c0800377739f08802c080c829002840802e0804e85025cd4801a08003c7123b30804608004bd2920d4801e0800acf002328804e0800c7305919c804a08002090382a8801c100002b3a4580811a12f1a400060800a8543f74081380803a4b002df08020080c8950015d080a60815079000114803c080f8a1000b9484800805b87002634847408007cf003a5c801808256c70001bc800e09d06dd0000088022080008303569480020803daf002630804c08002d7262758801e080026900c9cc802c0823e21000a6c80542130ec004801e794008a084c5800041b01b0005c0933b800540813b290005b0802a0801bbf029cd4801e0235a000120891ae300007c802868481c0050,
  0x8011d70410d480900c33dc003008317c50004c480a203eba0000609ac0c0046081c73b000138801a080049d6adeb4806ab3c7c00032080161b00995c808a021d48005208025cd01944c807a0ed9d000be08004093f8d3c823a08001b11ddfc0801204455c06900801145010dc48012081331f000108805c08002ef00ece0801cc7b558001a0803ee100baac802e080018500c37880264bcf34003603a2200010080003d0cf000802c0800175374f488042080102b00ffd480640e070c0002230cf8004e76d23c001e088480000a08000e916e6fc80240800f0700252c80360576d800360caa3400200800305091d6c802494271c000c62914400120802bcd006e78801e080640900157c80360801ef706be6080300801d8903538080060e618c00101a8bcc0018236904003205e04000600fb300004208000bf03c244842608012410021108288,
  0x802b31003bf080360805a1100626c81ba080244d0007b08060080010110b5d08008080062b003920811e70433400720819f15000300806008063c1013440800808066d1002470802843eba0003e082b5910000f4806008005b392836c82b008024dd048b0481d60852153000088801e08009a904b8cc800408024850c7aac807a057ce0002e08a177d0000b4800208006793f9e00801044eb60010402453800c4046cb0000621ddc4004a080061f2ae9908040080009501ebd08054080402b022ae88050bd49b800060800d1300cf8c8036080349100193081369df9ec003e080085144399880a8080b56f0007d8809c080010d08003df03fe01016c04ac5805060edd8400fa08221b10002888056080201100842c806026df04000a08004c72262a8801408026ad0a0780801c0880a95000108805c0800f7f013c90801c080503f000678800c02bd40005a0931a4700003c809008080e70054fc807e0802ed3005550801e08011270026348008,
  0x80022d07f68c8024080d3b100015c807e037c08006e0800679b424a4800a080b8eb007008803c7996e0009e0350b4007001a34c028a080058f0c4270846008572170002d080121b479400327579a8001656bd64000e05bf60004e08004bd1eacac80280801319070b24809e08002770d8158802a1a818400700801a4d1b0294803c04d514001a08001010800407027cb9009a0801ab90217ec804a08159b3000250808201dd3c003c080119b001b3c807408010c903e6bc805a08182470006088004080115f0615f080749c92c801a2658a1c0312041b2002de13c00c007052772400080800a2104c744800a080017b011e208012080010d03573c801e0ff0000032168e740012080025f00eb58801808477e9000038803c08005d13a15f0820e096d4400b02ca5e4004c08a4bc002c080281f009eb48178051c0c004aa9a720007243526c0096,
  0x800cb302ac00800e0941fc002a08015250078b08006083fb0900033480f0019ab4001810439c00124df5700010080279d0ad5b0808633867400160800a6f8c3358806c080006b04cf20800c08080d70003d8805408000a37688a0806808005ad003850800c0801c3d0e9288801c08000c5080021d017c41002615cafc003c0801a6b02022480900801039188d4482560950d610000308002c09ecc00d8071aac004e0814aad000b208028081b271000db0801e08005b301137c807e08044530068e882120800eef146a14812008015c50017b483f4084cb8300005480360800ef90443a0801419cca8000a080021d02ebcc80067f26d8003201a09c001c080ade7000ad48048d32864000e1f5cd0000c660c38000a0804ce7009f9c808003d9ac00160805e3101678880306fd54800562133dc000610afe00030080017b08002830130c1004c1d63b800603b5998000c5816100042,
  0x1c52800360800a6700bc74800c803d4c03ba09091001b6091fd5300002c800a080037751ef10806008003d107fb3080600801ddb077e5080e03c0c1003a208003cb03572c802808000e31c63a4800c0802ccf004074803608011450019388068080755f006c38800c0802fed000f50802209be8c00128b6e480024080aed10061e08002080bf4d000d8480761e95d000060406ec003605c838002009148f30000288028080055128c6988002081952b0004cc802e080612d0003d8801ed0b7d40048080063d5268cc802c8d9bb4004208000610807a0805a0800a990033a4801e03967000163f40a4008a0800cb9024090804e08168ef00015c801808007c9002c6480120802195000f0080b408000e302f50885485ab788000c2aae50012a0800d5514c0ac8006025f50003c021678007a0803d7300a47480ca0ddfd000de08dc579000024802c08002e301259c80400801c27007f8c807e,
  0x8002cf4b99b4807228e810002008004b10054b0804814c000001615bcf400085c2994012a08007132ffa3080620802d1d0111f48232080792b0038b8800808039eb0251f88034035430000c0801279018288803028af280014d07b90000c206488003c0800089050560803a080048b0864fc805c431eac0244563a54029a0801091007e488014080122b000fd0800a080509300294c803836a0f4002e05d39000de130464002a968460009e0c77b400c008002bd007bec809a0800527002b5082821000161198da48002448e88006c08009ef005050804e461e040048416aa400180806ff700068c801804e574007072ac2c001e080069d078618801805236800143bc29000360800ce506a714805401b874000a08000470347e88002089e7df0000ec801208026cb001280804e0801ce11c40bc802a279cb000760e1564000e,
  0x4edc50003076bc9000e4080dca90008b88066080abaf00099c806808028bd032d74809477679c003e0804133003b08804e08309a900005c812a08000e5462cd88066036f3c0030059934027e1028f003880800b8d002ac080020817eb50001dc80106285cc004a082088500027880423fb434002a13a69000285596e0019204d22c002c0804d4100a484807e2976f8008abf17f4005801cd04000c0312240098080317f000a94806a080015101e07880b40800cbb0131a0802008000c508001a31d1f21002e365bd4001407d144002808004070097448096cf006000141294e80028080050913186882dc107070001808007092b500082a2080107903020c828608090fd0023108042080e609003624803008032b70189cc801a194e2800400802db3002e38802c080ebdf0001c08030394360002a3eceb40024140dbc00460817a530001f88042,
  0x53fec8003c3aec90008c06b10801420800c07001ddc82ea0813fed002260810c080040f238c68819a02683c00189bd88c000a0800373021c3080b60a6c5400360f9c580022081959d0001ec802604a998003a071cac002a080095961eae08018080039704ae50801808002f500d800800607836c004208516fb0002d0803c0800bb90750a88054031410002608055510027bc80d818a814002408010871fb86c8022080375d0149e8800c0800061080006b0af5f100c6085397500032481b2080834d015ec08006080e0e3000afc86180800853023d7c804608e84830000188002372c7400c628d8a800061f747c0010081d34b0004ec8002080307d00d7d880940c6390000e036acc009a03fcc00048080099b327210803c081b22d000168800e080332f0072dc805808017e9002d84800c6d0d7c00300ca62c000608016eb00c228802a1e8d54004e2df9780054,
  0x8002cf049ac0800a080e53f00380480080b723a7000004801e0808c5d0007a0807c5c101800380855c8007820df68006408000ad185f40800e088ebb300012480761efd98008a05c8ec001808007cd01bd74801aada8c0005a0801c13046904801e01ec50005a0802e79000634800608000832c0870800437fa88005a08034e100138c80f61d5ff8003c080336700fed0810205810400a808019a304554c8324080044faadc54821208b9ac700007080060ae0ec001277810000960857f0500016480d24310b00016080009d03ea6c804427325c00780801aad00473c80240801e2500086c80360801d35000c28809008000c508003f101e509002e080944f0018fc80540311ac006e0807c73000b788034d84d1000381a8600004608000951bb46c800e08000b3096b4880100835f2d000078802a0806e9f0009b480023c9860001c081f697000eb88062021124024c08012b30025c48022,
  0x80058102a5e0810c180000d15f888812e090194033414ac54000c90a8cc003c25185c003208007ed003d10802e570954002c1ddab400600786a4001c0845427000054800608019330050e8800809a3b800700804d0f00b088802c5d2570005449d678002a0c535400420802c410075d0805a19319c036a082088d000558804a32fffc0018cc77bc0064080006b080046302112d005a08000e5c8a198800615402c00500bc8fc004253f57800d00801cb70019988006abc12c00546fe0f4008c4ff0dc0052080012516bdf880622f8594003a0f91500098080041b01eee081eaa589dc00603ee254007e0806ac9000990809e3ea02c004c17319c006808038a7000fbc800c041c2c001c08002b308003fb01f5e5001ea058a00038080046300d45081e60801f49003bd480a608005e75f1a6882780800d3d00344881d4,
  0x1af41c0072083d78f000068806c080049d007850809602a5bc004602ccb8003e080259700085480f6080566b001c30817e080c461002f94801221e61000360831aa70003b480ba08003131eb190807e498dd40008a2f2a400108ff00400200800a8543939c800a5b0d10003283c7640030080061115d07c808e080024b010b30807808157c3001fe0808a0800a7b015b4c82b4080db1700076c836001a3bc008a0d44b00066020114015a080004908000590a3c51000802fd8000180800449008d508010045ff0004808000b3018420800c01fbd80020080a2800a81543d8006a8a929400b6080035b01bd28803008039010227a8801808010211bd298803a0804d95000384801e0808a35006798802a0804dcf02b29c803881b054002a0801343002c60800c08049d3007408806a023acc001e0801aa7003a6880ea2c87f400d801a31c00fc0804fcf003174812e,
  0x8005772c4c2081d40800a4900f2d880640800757096e708006030234002a0800e4b0501908012080474d00b76c806017211c003209a028002878bd7800080a065800101c003800140800097077e60801826a31000520bd4ec0026080035b008b40818c0801a05002b88825033e208009804cfe8006a0801f4b01bffc807208002e7065fa082c4bbf00802fa08162c70002dc80140800eb10d585c80061782500004080b7f50001f8802608006ad00512c800a0802f51018ee880120802a4f044c94800e02b208001002ea58005c07a3f00028080098f00ea6080080804dd7000df0802a080044901dc2c806639647000a8080011908002bd042d61000c0812d19000ea8802e0800ab5111d44803e08002ab00aff080640837e2f00007880140804bcb002e40808e080089b005f0480f2080667d00274080ba850444002808015c10364d48134080446f01ffac82f208000bf013f50804e08043bd0009248044,
  0x19fe800766a1ae4004a080387d000ba881480800265055e48803c8590b0000808000970800283031601003a081041b00444c801a08043270017c8800a6dd2d400620800f6b00a88080a008003010a1940801e038fdc00201bfb9c000a080279b06c0908006080006d1da894803c7f26b400023514a800e47b836000f0090380025290235c002208feb0900001880180196f800c808001af163f8884bc0800c5b1e2c20817a27a46c00461b09600014080023b818a68800a56a804007e15604800020b8bdc000a072e70001e99f084000c080f4850002648006b992500002080052902ee8c80160efd0000480800ce509537080140d398800900cfd48004c08027af023c10803c08004d500f64880ae082344d00018c81a6236b30000a74fc34000e023240004c080025f01e52882ba08b95401565bf5b80234,
  0x48cdb800465b2a8c004208869800420800a7f1c4f94802001f5d4001c08005a705c364804e83fb200006095fe1d00000c80e408004190092ac80560252e000280805c09023310809c51ba48001808001f7080024b032ad9006808003d762f6c8801e14ad7c00427193380024108850004c0800061059718885208038650010a480ea26ad8000140803983009d78807c0742e000960fee44000208005d11da5b0801259beac00460800581012d80801a1879f4000a080008908000c75a13f9001408eba0b000010800408000bf07baf8800e0800b03058f3c80340d1b2c000e083eddd000068805a08016af000ddc800c08006d95d8c5c80185fb984000608003a10e83a0805416826800100800097080009d0bdb29040a0866faf0002248178192d8c000254ac700010080092f0c6990804a081cd4d0004cc80520817131000c488044033b50001e080064700569c82ce08039a10015188020,
  0x11e724001e082e4b10001e8801602196c0080949804003c0336ac000c057bd4003608008a503bcc080a657a5e4005c08657590000ac80340810f3f002afc804a0813099001c40801ebc49d4004070ffd4010a0803e29006eb081f606c354038408071db00de6c8296b3ced000300804453000370801608006796470ac801a080025108004e1009e51002808008dd2094c0801a08065ff005144800a0800119018d6880120800b7b0016a4803e0801391012aa880303dce3800ac08001cd00a1a0803808002ef212a508004a7df480008637aa8004c08001b700ed00805c100001108000611652d9002a89f43400120824abb00041080943f49c80072080100300231c810a08001f3007af08048080b2b7004ba0850a08035bd014f8c805a08134c30002a880b208002dd0534b4805a080010715fb40805604c3dc00420812c1300163080160808eff00f96c80062f3508002a080003b08001cd06f055007201e660002c,
  0x80032b017a9c807e0664f800ba8d8d6c00840813427000264806e081495300062080120800503019a8c80160802ba3005250800c0800a393fb05880d821c1680144080035b080078b006301031a0cd93c033070379c00248a76f4001212ce00006a03f15c00240825dbd00099c806801ccac0058080435700a65c805a080018508001eb07a731006c0837b0100043880360801915003e04805612fac000480802051001990805238d1bc007e082c1950000f0802c0806efb000298800a01de1400140847daf0000ac80ea0802897033e4880520fa17c00de037c3800b602698c00460fb37001fa08027c50019b483a2165058019c794d600134085afe3000028802208213cb000c848006a13bc8001e81789c004808104b30006e4801a0804a23004148802e062574002c080055d0c51c48010065cc4001a027ce0002808000251347f080c20802f510682c48054,
  0x80008301c4e4805808d2719000084805c14a7e40004082c0170006e4801e080425b0447d880600393780044022bd00066080118d00170c823a0b26100004080597b0031688042080011900e5ec805c035ca4007e08004250c6d70800408030790184c8801408050fb022520801c08007450a6e78803c01d3d00036081393f00048c809c080022308002b3007c75005408000bf08000c121216d007834e4bc0150080001318be74810208009a37e1d10817406baa800620801d1b0b00bc8006080a1b70011d8801cb086e000b008027530a2a40801e08030d1000f4c806a0802e3302b0b0809c08013190faa28803e0801d3f0aa50482760863ded00017080520438cc0140080463d005dbc80a8080001111705c806c08001512095548046080df69001338801208004fd00b574800608009a91f7bf8801a072ca40078025e2c00fa0833ff50000f0808003d210004c1ada0800063fad7c003e08003f51788508012a2f4cc001c,
  0x1ab88c007605284803800aa7d05000008803008296a7000158802808000e34663f8801214ff64000803284c001e0263d8003c0803635032710805208008155aea2480cc2c868c01340800425321dfc800a25baf800308fc3e80084084c6b1000090808c1ef428002407ced000520802bcd066d14809e0800fb53f0850805204a04c00f207ba8801ea0800fbb049404804408001f30a274c801e080e3000340806737000a38805a06d2e4005c08039a100daec81180807b01005f9480d80c867c00e025345c011e09d080001e08598c300003c800c01bb64005c0800c890069bc8006831b9800220801499254064801e0800d810129d8803224f0dc0024080586f00105480deb0758002e208009fd586de481620804c990055a880c625304c00d2080e6530001788046080028d00dbb48012080164f03e4188072080526d02b1dc80360802ea3002b388002,
  0x801e710318cc80e608009eb006fb0806a2c88e40434483cd40036080189d003ad880280904c8007e08001b71506fc815c080134f002334809608002dd124c988026091dd3f000014801c08089cf00948c800c080227f00362480140800ef969817480524eb250000603998400020800049080037104ba0100b408005cb00cd788054048bf000240802065000de880e808b094700001880060809cd7005dcc812e080009d6024d081569808ac002a1b4fd000180f74c00052601ddc00d408015652c6ee482080809949007aac80de08001af1a4b2880bc08057b5003eb082a408000ef35e03880b075f8380018075f28000c08032b3004c4080160800fa3009bac800c17d26400620bd4a800880803bd101c96880fc080003589c97081b81f9640003602b654003aa48e6000128cb284002649f51000040803fbf00c8b8805c080399b0014b080060801a7d092e3c801e028b68005a,
  0x476a800180502d8002e0342240054027c0c002607529800d008001bb08002cf00bfb900200801b6b000ea8801008001a5011a78803c0868a0d000060800c118668001e080052f0c4644804a0830c61000628807808020330223d880361ade7400360803e65001f1080281256a000081080b0000408070c7004ed880120800463080065b00858d009c89379c003c125964004a0956ba5000020804e8850f4032805555404f2080003b080045d093db1001208000c5012c548008081cbfd00017c8016aa2f50001a0800ed1180c74803c080312100ad24801008024bb005b14801a08000c705bbd08030455f90004027279000121eac440102091ad0100001880240edea0000e080043f08006f1004385019eb353b8001c20c01000140804bad0103d8806c2661d0002a081fbaf00008c80f0080042700ad0c807808054fd0008d480ac0802eb701cdac800208021a10e20f0801008000e30800191095971002a,
  0x80139f001f7080460642fc004e100001f0a78c8801e08a85210000b48036080037100666080620803e770230fc808a0800d8d002788803c1860500036080011501937c805aa7c230006c083111b00078880120a597400160800c77007ab8805a0802ea5004bfc8044518d94019249c40802b20800ad94dd5bc842437f59c000608000ef01323080382cff000024c98b78002a2d6ae4002808007579e2584801408382330000ac801c08562cd00012c80500464ec0018080364d00041c800606a8880058020748003808a7ced00006880b20ddd0c001e08006230047e8805a080079d003bac80120d05c000140800191118bb8800a081760300119480c20800655003b80802808070bb00c33080ba0830f4003c01babc00320800c890087a0806c72389800880800d03012798812208361150003f485e6431178001ea6ed7400128d3c78009622866c0062,
  0x80902301126080760c73ec003c080045591f1ac800e0802e9d001be080166b3dcc00264c8328001608068b10079bc803c0807a9b0114848140099694007831961c001e0804ad500158880580800f4f009d9880f635850c01380805afd005064821e0801fe1001eb0834801e100001c8f03b8001808023ef00e3e880360802e3709a5b480240800c91029b74805a081b0dd000450801a1e1964000a08002dd00e088808a0907f8d000024800608b3c03000018800e0edf340028080251900174c803e0800049080025f0de7610016088ad330000fc8042080e035002190802c080f65b0003388012080028d16d99c800a0800281044ca0804e068244001408041cb035fb480f008005ad340414818c0800bcb04d27c83c608016e101b87883282b98d8000c0800101080010d0b88310012086e0510001ec802c080de7d000d6480100808065009924802a08003df03cf0080980807d33000b308016080670300423c80540800b65144b948068086c9bb000044801e,
  0x808da70037cc8028375e7c002c080fda9003d1c8064080c103001014800e42e200002a7396340130080004903e9dc834420825c00184489fc004850f884004001a94c004a09e79ff000010818c08ad580022094556b00000c8002032b90005ac18914001608041bf015e70806c0800b9b351fd880fc0801aa700be20819808014750388b0800c025b780030025b48002c0227600094080037100691880027d3a940054080f9a3000a9c80660328c00054080a3490027f8803aaa18f401be1df6180072799e8c00c4082de3b00069c826cc936ac00160c8988004408007b5128570800c0800053067d68801230910400c40421a4001e08012b90027308078080134302cf40801a04199c019e080029327b27080ba13bcbc020a37a8b8005808001c9168168800c1b9c00014c08046c9002f388022080024b00a2b48002,
  0x2030f8005a0802bf905db84800408002bd11463c804808021970008048072080004f0343688038080019900c4a8804c082aa570001e0806c080042d04a0288066080013926bd1c803c06903c00c808014992e357481f64b24d80014067ba000160807939001104803008a834003010755c00320802eb10005f08030db2c50004226df8c003608121a500010080340cc0d8003021f1c8009008509f900004880921074d400720800bf5028e70802a080af1300014c81300761ac007a02cb7801540800d3d10194080b69c427c018408001cf00c42c8408d430f40024083c437000054803e085ef0f00002880184fcef8000a474bc40008335bf400123ba1000016084249d0001bc80080840af50000648126765e6800300577a8001e080a6c10003a480123576680012080028724b104807c08000e375cdd4806667515001140800449016d28800e,
  0x800fbb04da84803808001751424148012080a855000538804203e2e4005408005d500881c804ea4b1e0000c049808003c080299b0951d080240800c9d00bed8807e019e04023ecd93b000020800107080037703012500ae0816b7d0003d0801058de5000625412740016080055d639de08084669be8005c08002cf9e38a0802208555430002648074080040f049a74803a08001eb7ad30083860800a3d006fec80a88d12ac006c2879a4004608046a902c4c0800c08114c5000b588006080e2cd0001d4802a080a9390043f88048080283f02a768800808072fd0028788210081c9e700158881f0ccbb080086080048b007f3c8064c86514001e08002091894c8801ed8c5dc00660469b0003208085ff0002bc805a0a656800dc08193bd0003c080020940b4001608012b30e74b0801a1cb2cc00f40812dd30009b4800e0800d55273ae8800c027ec000340806401014ec88122031084043e,
  0x8013f303cd3880b4080683b000f908038080017f70eb80804069ab00004e0801c45194d84811455802401e6080009508001393099f1005a0571bc000e34f52000840804c670006688016070cd400440801f5100eb3c805a080727f001db0861008002dd18d1d08002bc123c003c080098f64306c800a08003fd08e380800808006f70076f0808e0428340014084af930000d4800a080035900c048800e0b517400060800581037bd0804c080011b09382880983609c800c608004cd00332c801e08000290fe92080220800f4705fbec806e0800445084dc0801e0800c7300146c8058092efcf00000c801ecc826800080800b575f3458814e0800e3500161480420800829031038800c217fb0003808117910003a080400c14a0000c08006553ce4a880620813531003e14800a0806ebd00111081861beb5c001e0667f800ba08006d9002484800c08011590034bc81f204e1f8039008020fb0273a8803c0800f9528c6208012,
  0x864d63000048800e1c033c00280800bb9007cbc8002955628002a53a61c001e0802acd00b1e8804e3705dc00b807b7d40078395afc007e08002519b4420803e36cb8c001208009a917f480811808004fd07b57080180521a00374083d0af00005880480519c8000cdb8e30000a080e39f0000fc80c60801d530eaab0803c080189d1d62f8806c0d4520007808011f50292b080d8501f000044035558001001c4b8002c09b60001ba0714540038080d4e100079480663aa45000660cb7beb00000480420800683170c00812a02af240092021118016c081a59300135080de93167401a608034970417b8809c032d500118080003b1a10c08038624bb00018080793f005ce0802a0fe704004067b8f40024080e2f300783c801e08025310037c880440727c0003c08af1ed00005880662b1efc0022205ea800f0,
  0x80011501a32880143786a000120c6ea4001e08012470925c0804e083ed290004c4810e02910801080a2ed8047252472400260845593000118804807b568004208698ad000034806401cb0c005a08017412369b8800e14e52c005208025cd01d7a8800608030a303924c8066080003552f6e081ca0808461000cbc80ea08001b708002f502c2490018d72d08001e081cc51000314805208003a101c9088072081008d0003b4804ec59d780048080101f0259c882060ac2d40274080021d00bc34810203bee000600800bf50780608018080032b16b5d0807e08009711f0a1c804a10bbe000404d54a00006080187d0049ec80420800a9f3672308008581480000c08056710006f88042d4a47c000c08002a100ca54816608000610fb400826c08005d13681e88018080a98b00054880405ace58006008029e9003888801e71fb2c00680d388c002408002512d4cb4801e080023b7887888208,
  0x828ba700066c8012084f6d500015080420286d4005a1fdc580020b3ce2801e40800f4f0146d080c8a3a800033a08112a9001cd4806c08003a90143dc808c080b1b30013cc81140800bb90ba6ec80040800a7f02d42c80680b9c140006081aebd00161080be080062b5fb77c80660761880030080012508002f901e979003c041a900054070bd800b6407f3c012c02e8d4000692a38800469a0a4c003e080041b659b3080100801a3514c13080140a28f07000008801603be5c001417e97c006407bffc006608207590000c081a086a2800154074b6800f630309c01680800137011e74819a08007cf01f8288010049db8011010679800a00800ddb001698809c026a9001800856f2100027080120807bfd0008ac800e092290000408c359f00001880c008d888002008005290104688006080188f00a2ac804008018d900122480080bcd7c0022,
  0x809557000b7080240817e43001e7883c00f28c80020085f19d0001a8801608187c00180826f41000ad48096080333502f7c080c8081b5c3001ff0802a0800065a599348030080160f008d7480040878fa700009c80200800713110adc809c080026908002a103f0d5003a0800de700127881b21c00b401ce080159701c4d8804e08129dd000124801e080062f062f5080100801e89027b10802a080032b00aa6480720f2388001801fde800ae08020e3001254801a0842571000058807204b7f4002a177ee000124e89ec0006099d49b000010807c15e50800140809e6f0049308138080121f002ba081980801849008e70820408006550037188018080025f04a9d8800a083416f0002dc8056657058003490669000489a9f8000120800e870078b480180801a6910ddfc8086080021d1c0820800a08009eb283ddc801a3a3e88000a088d51b000054810803d5e4001a080004f03d480800a08004070227dc8026872fe00016,
  0x809da90005d88084080b63300b2c08040080049318ec4080080800c83001210800c02e8280004080003d084a50801a17830c009a0b4af800c2085d77b00002c8016080980b00031880560cec84010e0c93b000f4080450500b8f8804208000b5016044803662a49800504ce7e802920801b6b1cc0bc814017b79c008a0800529819200846e08002f90168ac800401977c000e08012af005300802408005ab0feb18803408001250179d08084695778004e4899b400140800511038e3c801608038b701b3d8801202a59400022a8450002e06f81c005ad3ae20003c0ddbc80018080008b019f388032068f6c003c0853340046c5865000560801d3f0009dc821c024d0c01d20ff588005408006df88b7e0800e086b1cd0000a48016080327701f968802608000b308000e37f5fa500765ce860005a081b14f000564803c080026b1ef7bc802085b1cc0052,
  0x800355008800821c08200ef00009883120804f0700dedc800c0800071080009710fbbd005a080032908004930092190004080e2ab000930801a098d94b000014803a08040b7036978803e08243a30000648076080cde5005f40803c08006b90560e8803c080022d246db0803628a19c000801d2cc002208009eb05535080080800805004700801008000c5019c208092080061711417c804008000670a3a1c803c2afd44000207814000220800071080015b025ee5001e01fd40001e03a35c00cc0800281010ca48072080010d00e598808408001cd080038f01c681002402b54800d2029d9c000e08007cd004ca8804c080074f00cc60803008017ff1cb78080020802351013984803a1644d8002a08007374d13cc81ec557fac009c0800d8701a18480a408000830800283036d8500ac33fccc006c753b4c00bc06c05c01540801d8700254482ca08132830002b880060800af328404c80200980540030080862f001f7c80305f649400420858f80090,
  0x8001f747b9a482300805a29002b8482d00803d2d002fbc80040807d77005bd48090248964006e080314b0004b880460800cf101191c805008073df00cfec80d863a71400780801e010ae64480460d59c000300800097080013d0388e1003019e60000366c13a40050023b4c0040100061700708c801e08005655cda68800e4736ec002e080134f0cad40803602223c000c0236dc01160800425029cf0801208006c54afc5480160802e37003e40802a1b4704009008000973659dc82fc02ce9c018c080c6dd00013480040809b1700068480380800c0b001304800a080055104161080900800529194910800208012cd00bccc80880215ac002a01da4800c60807a27012e94808c134da4002802bc140090090b34008c7c24e40076080176305bc50808a0801349014ba480080800241038dbc802a021a48000a0aa85c002608164ad0014d880ca1a84ac00e096235401f2,
  0x80a22f00bc1c82282081f400aa0a1a40008a26e9ac00d608004eb590b80810e081c8c1000354800c0893121000024800e76fc9000102199f0001a34b8a4002a2e7c0800520fd6a4003c08034e105514c809c337d7c0014080683f00247c808e993d50008c1a8328001014f748014c8d6da0003c080061f02f968809a17b14c00263dd2a8000602089c005208259c9000708802612c6dc00a208012c117fbd8846e6521fc01f20463b8001057cac80036080009502f3ac802a0802e1f0021788014083419500016080940838cb90000a881160828bbb00017c80224d11c80006080019910b0e48030a6e45c004210001b703f25880bc080a985000260800a083d98100005480060800133222600803c08000b314a4f8804208002dd0b21f4811cc9f9a4001608002d701b4e08054a35df800080800fef0010a880a895378800be,
  0x2b8800010426120005410099800420801afb00344480a2080006111f970848e0803191000f4c801e081a7710000b883900801ec7004718800aa0170c000e5877e8005808014d507cba880020815b57002c2c8018080201b00829480162910a8003008298df0003a8807e08020270111cc8032027a1800221cab8c00ae0800923003168805a9c65040002080029308004ff00f2e100225a33840038472934004208019b50174f88018c9cf880010080112d01402880540c5430000e08020ab0012f4800c4774e4009a08000654806788014142ea00010080010f0378c0807adb02d401500464b40180980c8400a014574c0188058934004617eb90002408221ef000078800e0801645003dc48022549498001e08001150c82d480b69dd7800058080c7f90017d080962b60bc002a080019102e590800e08006fb02aa9c804c080039706165c815c,
  0x80413f004e2080180800b470c3290802e1481c400c008003a90076148188080b65f001d8c80ae155c78008e0801525010b6c807a12a6480244080115f01e750821e03c8ec003008149f30011a480480c92d4f000004804608046b1000df8800610c50c005a0543a801d048570800180805ffb0033c880040808bff0006c0800c1010e8001808001a5255e28800ca3ff20002a081bc400147e979c0060080042d003b5c8042879e60006a080020901f3ec800e8b315001e60802a650169cc864808002b3012c04806008009ad7dcd2c800403b9c40024336bdc009008000e5050004805a0fdb3000420807240044276364001c08007c303edb4801204f008000c080002f04fdd08026027bd400ae080102b25e278807e080139f016604807e081a8c30001d080240c2b28002acd79b400640a7484001e01ce90004eb2dacc004a,
  0x17ede80050b63c38004803ee1800ca08014990073ec8006080008318c82880600498a8000e080228502848c8052945e58005a0801381000e4c803008068e100a0a480d8082f44700032480360ba94800180d43e8007808008db005cb88050080095f18e858800c0800a3d0fa7c08054346ee8004c0805a1f003900800808069970033d0802e0800d0f0011ac8078080099b02924481d06fe854017e080023300730880ba080392f055adc81940b983d7000004808a1e83f800dc08006070ed3608074083ea80286b6be2400ec04171c003c08001b708002dd0239250016024d50003c08002ef010668801439fe30003a0800b1506fb94804408c2efd00009480820804601005fd080b6299dac003608082b5001ac8825e0800047542cd4802802952c003613a34000ae0807b3500b6f4803601fd5800ec081531d0000e080060197740022080044f031c50805408038d70085088044,
  0x2e69400040048b400018080d811000270801a2fe4d4003c085ad370001e48018a8cae400540808335000214804208020a1048a488004080085d1ee280800601b54c00f208066b50039d084d808000f1040920800c0fb05800420ed3e4003c0800a75030c248032080b047008348801e33527c024413a1cc01322cb5c0001808002a1a30ef0801a08002f9012bfc8046305f10002408001cd01b64880023072a400060825e1f000338804c08000c52183a080ae0801c5500eeec803801bac4003a0801c27027660800208006fd01849c80183f2ecc0156080be75000140804604275c000c080647500c48c80604f512c0014080f743002014800c08141d90027748072c7ad88024c025ea00070080cdf10017408056080092500196480964f805800780800377096c0884082c412800760803541033b1c80780242ac00b401ea1400080817b7f00276480be,
  0xdfd8c0076080460300807080263958fc003c08010bb178514804208002e3249f08804e080af9f0009f480606b540c006606fe000048348df0003408022db052ba880d8051978006205840c023a087bc1f000020800a0802e2d014acc803801d31400b811cff40018c1683c03fe4b68000058811cb00048080063d00624080500800cbb2606e0803a15e16c00260323200076080a59700d8b4802a080038b0466e080c617c8bc001a3dbfa00012084d6870001ac80820830c77000678802697479400d608002d717c1c08026083279d0000ac802a0800e1d0026608060087658f0000a081ba0fb3f4011a080004f032148802c0800355039520801008318d70000c080e004ca00005208012cd06d7f48054080013d40782c801a080006d9d6e80805a08010fd34428481b02628440184080003b080033b068e5d003601e40800d2024b4c00c87ff0840042,
  0x80300105b2308014080813b000dd8804206d834002808ae8ef0000548068068fb400dc0803437014a24858e0a4e5000680809299007ca0838a080556f00bc8c801e0810b790026f0804208002e3080039700f1cd00169b9be0000c4d935800747251a000461ecf6c005a086c41b0001e0800c01d3280006d4a714000208025810017488016084a75300009c800c082b8f10000e480082d6afc001e087faed000098801c080166d2ab430803e03de1c001c0801b55001734800802ef2400160803533010680801e114144008c06886c001c0804df9010704802a080006d0800223035ca10062d251dc009c177e4400420800125080036d0317e1001805ff90006a07803c021c0802c59068a248228080489700bf34802a8ccf40000e082e109000484804808047890003ac819e0802cdb001f488454062b5000120813627003e1c805c080f8a1000b0c800a0687c0002a080044f3b93dc8008,
  0xa3ea8001e05df0c011a08000bf062b9880300314e80044081ac33001ed080220d94c4009c15293400325eced001ce08009fd01c69c801603f9d800600807d330001c880360800971d79b5c8002081b179001d48806a08012af011ea480200801ca3001b8c80700800a3d006bac81dcc11f9c00c608048cd004cc080160801e07001fa4805a0800a57003de0801229ba4c00960656100036080794b01209c80262a33e800405a9dc8005a0806cf50005c483484afc3402040202ec002608012b501f64080060b9644f00000480060805d410007588076668a24001a757658003c08003010db9d0801808162c5002320800c0801db7001b5880305b9e080078233a6800ca50399400b4080014bc4ce6c81ce08630d7000060804408010a3000de8802a0406f4001ecc75c8002408006cd2e9a8080060822573000cd4801c3d221c009284d3a80004,
  0x3485c000100800aab2a29a0804e0812d6f00084c806e08058150008d8801008005272616a8801a0c12a6f000004801c08022730a389c8024082ba6f0005c4800203a1b0008a08023dd0a117c8048080038f007c24801802fe0c00460800cf10015f080540253080006080015d01e39c80b4080303b0147cc8416081f4150001b8811808479ed00025881a608023b100d48c8046080336b0022e08012031b3c003608002c511f31080140805c5102c0c8800a06b19c00185cbb54003808116b9001de4804e16f97800281757e80032080ed110001e480120801c990067c08064080063d22ff38818608035c30005dc802c0807a1b005edc804660fa38002c103a3003485f69e000c009d76000180801505000a90807e0802ce10256fc803a080e045000a80805408002510305b8809820b62802d00823b8d00053880220c4fec004208046330006c08036080044f0311f48072080013308003e50439510026080ca37005bf480be,
  0x80f02f00040c802ebf4ae00002080457d000e9c800a11c1780026057c9400280597e4004854333c00300805d0b00129c803811483c0006a72880003c030e08003c0805b2b00aaf0801c6529c80032044344000c227194007032ce5c02000beb1c019e0800c3105044081c60813d150000cc827883a49c024408170ab0001ec800e019ee0001e0803a1f002cbc80220800355980be0804e0800ef900641480180800c9500596480062ccec800360801d21002664804415cfc4004608b9e490000188002080044f072f948006cc9548004e08001e71ac20c801e5f76a0002a9023ec003c08008bf017444804001e4a4010201b57003aa082a4790008d4832808149530000cc803208014e7005338802e08004c1006f3c80262d6560002a080004f123f44803a080bd1900901880060802a6500060c801425b70c009008028210256648042,
  0x80446500552c803208041150039a081080801ad5119830803c0805b0f001bc8810c0802669003fc0826408001a301afe8805c7b13400004082d4c7000a98803c08003371d19c080142e4468002a666304001c043ca4003e080042707a8f0809402a018003c71445000a20800eef0276b4804e01b930000c022308007a0800bcb0024d48042296180009c084f21100009881120f25d402e80800dc950ac84801a11d7a000840804a8f000398800c047b0000100e56e0002402620800084d86280024080ef6b0001c0802201eeac0008088fc9900008c801e04e25000900ed590001c08004fd0d45388074845c50004008264d70000908002523a84004e7e8ff001a4080017b2062d882140801093029820813e09699b70000248008080169300b144801c0802c7705a6e484ce08001857cd880807e0803d73008544801e080021d0dc0f88008080ecf3002a68801e,
  0x1a91c018c086022100006c8006033210000e0cb0c0700000480a6080cc1d0003d88078141e8800140804739000670802e08003fb5899a4803c8cdffc000c04b6e400320267400034305b9801800800b93a76b98803c12012000720286ec004401d524000c266e9c001209849550000288084080f38b00029080120802a6b040d6c805426aba4003614045801c26cdf0c04b612381800e208004cd006f54807201f9e0001a0802047000ba4803408146cf0002f4800c08031430110c48012081279f0006d88038d6eba80018504158010e084514000c0801fe1000914806c0800ffd00221c803a0800053080006105a169002c042bf0009c08006474ddf28801c1716600024092330d000018809c080b947002b2080de80d90c019a501d90023266ca8c006c0800b5d00cda480020800359008650802e4e26f40030813a2c0078,
  0xb106d000160804e0b00201c804e0800ac1009798803e080166f010acc80300800e270149d4807e08000df02933080241548e800341dc2800032088a07100002c80a0080c0bb00129c80120724980084059af0015e03560c00703437c400140bb0dc005e74e110002c0800d8b033508801208007e1035c14800c03a06c0318c5d34c01080cc7dc00900800da312af4c831e08000ad31c4008096080a7b100024480040ca644000608013ed314340804a8677cc0022080065b450078802c080009d08fc3080340801391005dd8801275d89c00385dde2c001ed7631800045fdff000060a038c00d2080ed1f0031208042080fc6d0001d480360620d0003c08006a3560ef8802c0800aa9035ea080520b0f64006e0800151021a60803a07071c00120803b11031128805a093de8700003c80840800823080089f0025d504e20805077000478800608105cd001f3c8004,
  0xcb7ee00018080017b08003b300ba11002a3df954000601973000180802c69000ce0801c02077800141bebc0008408005cf00ba888004080074b163470809004089000260802011014bf4801811794400220800b5d02103080ba35a72c00260adc90000c70fca800300904b8001208069d30059ec80340805abb0084fc80d20b200800381389f803a80fac2800a04308a800f80800b29002578812c0803229003da0801608006c53131f4801a080009708002dd08d2c1005e08012b3001d34801a100013702adf0802a1222cc004e080283100faa0800a0800bfb0964ec803608011ef046b60812802c83000120e737c0022080aced0068b880081a5c480096081aa8f0007948034026b44000608222a7000228805c08005c90c3dc08016080017b011f4c802008002d7004dcc812a08064db00b280823a3e19cc0336021360001a080006b083d74800a08007ed0037c88044,
  0x86d00003c42214800fca5d230025e02dc6c01da2856600120087546f000120800808000df08001f31224b1001c08174d3001b488032081a50100020c81320801d870a5b30805e375084027c08001150a5054810e04b300000e01ddf4003c0801eef181fe4802208009350142c8800848c538001c080006707722080920c262270000048028232c2c00ae081ce8b000210800e0816e9b000c7c8010080160f22c8cc80140bd3e05000004801e08001cf0104b0800c01a9c8001808002774f5c98804e0805f57002204802e08020ab0059d08606348f3c002008176930001c4804803cc34002408047ed030584800a08052bb00d908802c02a520003008008690115c0801008000bf03252080660800fd306adc48002129230000c0aef28001e0d3dcc006a08013df0205f880fe40e2e400040d3cec00020800047d55020802a0c4d17300000480340335c40038080374f00062c808a,
  0x804f6d000480800c082662d00022880500800463188bd880b49f42e0005408028d9009158804808016ed133d7880d23e5814007c06afbc00080802f5707811c8010709c1400360800397042930800c244248007802c7d8006208e0da700005c8016084c1330002e8802c0805b7900c320805408054910004288006b3db140024088d5ed00001c80044086e4000e967b8000a6bb8534002a080a349001fe0805c0800bb9002d38800617a25c002e3900c00186081910b000174815823ae440082867f0000b00807a050024a0806c99bfc80058080006b08001df04e1390008080146f2da7d8806008005039a799881080800d1300a6e883040801aa7019410809013d3d0001a17564c0054080c75700070c8010080a0010040ec802035b3f40016255d6800440804937000760802e08029a700072c807a1d37b000480803c890004c0807803d730001e0807415003fc4800a,
  0x81dabb0007a88004080188f005430801e189bdc000e030e480006281cbc00100ebf14000208018e5000aa8801c0802965003930800e08012730036ac8042080006729f09080c608134bf0009bc803c08000a303574c805ec2c7300056080057757f78483220812ea70005a0829608009e300f32c804c0800cb3021a2c804202c32800b02bd888008aab2e7c007e07c16801c0181f68006e0855b2f000274801208000659061b8803001eb08000c10ddd000040802e7900478880440b61a0003a19869c000c08315400244ba4dc00060973800074311438001e0801565141a54801e52a4e0003c0803c3501b1e88084042ce0002e095139900000c80540800209014b44800c0c0ce40036080006507de9880020407540046027a3800500800fa704ca1882aa5328b400aa2c774003a808009d9008bf0807202b8ec0046,
  0xc5230009a08046cf00c5f4829008016b5001b8c8078542aec00d208014b100290882260bbd04001a0800139080016100ed5900340838d8f0000c0804e093442900003c802608017ff01dd8880040702f000420803eff05de7c809008027350f5e2c800208002ab007798801c0803c01008130800c700bd80030072f480014096b8c5000010802a0282ac0060081f7cb00008c806608016c300b350808a034e7c04060800d130d8090804e092ae4300000c80180800c2f1316c480260d66280048aa9c380526450a74003c296454000c080570b01d424803808e244d0000348016080089b01ea508020070070001e2375ec002e0800119014a4880140807211002890804008000c702cc10804e08002d704778480d208000171374f0800e416a14005a0801efd0791e081f832bb7002c20c80c400a808056ad0010448056080044f010c30801002aed0002c073fe8007008337870000788050,
  0x8000531a4738801a0bc5e400107b740400bc8d8f2c01a241f7a8012ea3865c002e0800a97015660838008018df128b6080dc0f59b8002cd1e630003c0817d49000148801003373800122f3bec002008daf0f00001c8076080253d0009a880441b256000460800b1101647c800c0801b41001254801a0808e80096080015b080049d00fe0d005e0805d79001da080a2083faf1000054820c0800425029f9c82f20800ac170e120800208016cf002054802208001a51e05e88014082a3c70005308048080100300a96080220802063003bac802c0806d7300890c8082088c8000780776d0006802bcc0020408003fb071de8807202223401023b5e70000413ea6800360fd29c003808e7e4001e080366d018cd0808808005cb004ce08002121e64007689ad50001805748000300800c83040aa080246ede2800b408e07eb0000308024031db8008c,
  0x8355ff0002e080240801025006038804801dd5800ac08a58d5000090802a08024790079d4806206a4f8008211dfcc000c56dfe40014032e3c007208075d90017b08028080006da25be0807acb30cc000a540c18000c0800e4b6bfe80801eb4555c00443fe134003c15d54c0016bc2518001201e6cc0002080014b0800161029c5100280846e5f00006080740d6e5800462a2cc4002a08273a9000528800808000e5080075500fd1900d8174f3800b20601a40008080d4690069dc80780800b6f2bfad483cc1476c403180809c1100038c80720734a800ea0e615c001c0d62cc0066081ba0f00021080120820ee700030c8002080032b1e9838801c08009590219308030080f35f00027080320ddc5400d8bf0864003603feb000521c96d4003007f254000c02bb24002a10004cf00df8080600498c000ce0801d231af5fc81de,
  0x69074003421d16401ca4eedd004360283d4007208006417237e080260813b6d0002b4817408046c700392c80760801a351592408020080acab002d808046a995e4003c0212c4000802242c001608001bb29fc408036080078b004c14805c0800ddb17a0ac80224fe708000e080485b0003f4808408165bf001fcc803a169bc0000c080010d7a4b588002150c04003001e80c0034936aa4006c08011ab123a2c801e08518e900025880cc0800c250032d0812608012b900a7348464089f451000034800602b09001ea0648e400cc01ebac00260ed7d8001608026690271bc8026080022308006cd007b2100046769c800441848b00024080008378d50880ac869070006c0800d0104d5988036028c2c00440804bbf02d76c8012080025fc94f40802e080179f00156c803208756eb000080806c08002f5074fd8808e09c502300000c808c080395b00b6cc842a274b6003e0,
  0x9ae1800961fa5bc006e0bbe5000b408012b900488881000801855014e088156080135d056694800e080226700418080060994f81000014801e080028d1d9a988034081270d002970803e05d31402ac7f942400040801ad500840c805c0642f4002808003ad080042d00942d0012495168003008001cd3636488014080074f0512c08072320e7c002e080018532a0008002080108700295c82ceb23860027e08091f3006b24801608009f5b3cb08802c39db200018080c2030071f0806408000d30497e8804808003f507f5a8806c08001d300e58080020803e2f037f6481b6307570017e0e928c0018283a1c002c7a593c00a20f5ed8012cbcbab0003a0802681006ce480786eee3c00740ea62c002208e0e0005c0808771010a1880b40800eed06acc080d2080018508b754808208041bf00061880120807bef017ff48006080028d12baa8803c04659000260800cc700160c803c,
  0xbf4ec0006035e1000b4087ae6f0000988352083041300023481d60806811000a48800608018ad002a0480ea08047a5002cf8800a0800e4b00113480020c2b0000b811b53000c8080d8ad00020081cc080015b08002ef010e19001a78779c001c080a9df003f3c8002080109d0a52a8806408002570800419007711001809b100008a07ca0400420a1b38004a0803cdd0029748046797c58002601efdc007607935000201bfcb00058080259f001920817613e8b4033408007370023c4803c080158f002a0c80e6080060d39edf8803c08000ef08002bd044e1100c6081328300399481f2052420002408028bd000d2880ae04087c000a08000e508001e7103ed900660d2a8c001e0803ee1007260805408009eb00a2d8800605240400320802e07002af88028080015d0138a8802a2ebaa400206d53dc010001e12c00545b2c5400e00800107080034702d0ed00a60800a757cb81081ac0474680190,
  0x2bded40012080028100a41080a40800b290ffa5881180c400801ca08268c900005c80ee080011557d4888210288198001a080011502d65c803ab6c040006e080127903bffc80420800ddb00baa0804c0800293041b0880320c9c46b000004803a08171df00225080d40801ad5022a188076083fb7b00009c800809b01400040a73f40008099a3c0006080014b00b73880180803103015ff880343f4f500090080006b08f790802c08005510040488046286c8c009619716001380802467006390815e08089b3002b94801282e670001202272c00f40d84ec01500804d51008a0c82c408040f700107482401f4994008045c0ac00600b85ea1000004806408090e90006e4802008017e913be9c80720989f0001808014bd000b80800c07d2a80022080008308000ef02a3fd0012080007f02d9008008081adc7001090800c08027af00989880581dd828002a0800f4d01367480242b64040068,
  0x1ae60012c2871b801f208015490014b48156556cd8004c0d5ea000d43b9548004608197e1000a8c8018080160f000a2c805486a1ec0018037fbc0002080183700d7608058095913f000030802408057e5004908817641b7ec00762348d000bc0800abd02bf88817808000c5080033702bc99001208ca6c002008072d701a0b4809c080062f05b0cc80281991dc00263680f00004087fc5500004880b6039c94011e0800da35319c0807803f39000025b8c6400460801cc9095dc080120804c7900201c802648a9f0002814d0000066080009729a66c8332036ad001ba02a59400200859fa70000d4801e08024dd0027e08024080007f09dd08800414fa90000c7892e80012736e84004e080008b2821988002060fac004e441218005e08003470151ec800839ffc4005a26db680006080095900505c80520800665a59b28802a,
  0x854cc00280ba0e40012035a60003c080028726029880380ba9e8001e08016e50017448046770cd0003e24151c001e907298001e180002f0e007480120806f7d001cd880a00800ce3066b28800e673c7c003c0801f3900211c806a03fc9001ec0812bbd001248842608002090414b4805adb3bb802787a7a2800100807d9f014d4880147e18a00094bf9598001408002a5447a9080100804bb5030270801a08043b501a914801c430ee4002c773b9c0030080085d18ade4805a08001511d4818800c08954000d80802a25045d70800c0800a81024fb8803a02e4f4005c080170900e9d480ac0834d8300039c80ec08012730bbcac803608001f70211f0c02e019d1c00500cc362700000482b60817e4f0001c881a0080004f081de88034080977f0001e08030080089b0a02c0801e2c00ac001e08003f503016880380801c4b002888804ca59240002c080149900161880e4,
  0x807d3b003078800872cc980016080314b03ed848006080269f0081c08002080dc9d0031248082080062f103308800c08002c5074fa080440df5e8014806cf18019e08007c904e57c833e183d7001cc072f7800200a71715000008804e079ebc001c3be7dc005a0801efd053250805a0800e1d004164800e9c85a0000a0814495002f048074455dbc001208062fb0142008004080014b00cb58808a080103d3309b4811c04700c000a080092b01ca2880da080248500955c80c008003d1102a248042080045d0069a0802a08042cb001364807eb6de30000a08045bb00cccc800c081827b0000b480121731c00006b9007c00421a559000080a73e00024080a6c900cdb8803a3af26c00a8d8cbc4008a0804813011880839c0a86a800060814c23000114802a080047f1028b880680801d53015148832a0a756400dc080d6c300048c81440800d81002f4c800c20754c002c,
  0x802ce9003c20801069a500001402da28002208036bb00041480a40800b150058c48036133d2002d07d66c000a6cad814002a0800bfb005be080120801c7300156c802a08009fd00c0a880022f1e0c001c02a60c0012080e4af002ce8801e091b3c001a03a738000a50fae4005aae2b5000e670a1a40022032e8000181d0310003040be1000140800d135ba9c880520800dcd004e3c802008aec6500003480040802a010104c4801e19c92000322133ac046e06622000f688e48400d2086c17b00007080224afbd4008a1510f8002a080585d0149f480240805ddd028074801e0802a89067da080d80412500006d66794004808001df00974480060f3d08006e0313cc007e5a937000c6080194503a47480ac18bfac001219ce7800801e9da8003410d400001e07c764001e,
  0xacd4f100000880700caf6800545211f0001e0808a8500d2fc80180802395001f14803808018d100092c802e0e137801e6080091d006edc80b60813a57000b20804e27b9ec00dc080413f0301748138080092b0025a48014080013701748c80ba0e9300000c080958900426880760366cc00b408050fb000d2c806e080055700f9288004294750001a0817497000a948096163f700054084183700033880e808004a9066ac882540802ea501117080f008000bf080011b0a7cb1003c08000c10a1f68801808071c90016e8808828a028003608002590ab78c8236080022d01f540808e080f6530002ac820408179450011ac80ea13a838002a035b1400080800737006e84805263f540001438ee980004080366b06bb5080560805abb000394801830007c00060800925897a4880240807f3100212080be0800305458184804a080db670012b08030080106905501080c0044dd000584596c0010a08008ad00cebc83c6,
  0x80b11f0036708114080003d1d8fa880360965540024084092700017c80b43e9b94026a01f948040208004b118467c8010541b54003625e04800121b65040014080975d00f16c806ac23778000e0c8edc000a129798001201b60c0054172644008a4d15280030080044f0055c880267a2b7400280801565009e1c81082c897400b061d25400e208a50d9000018803c08040b70003908024080201b01cf988044088ac47000080801808001f3008b70804c086318d0000d8805a08004c10170dc80f20802abb0038e08064149da8000208a0acb0000ac801e08065110190a8801c02b0200098674e100046054264012c259b24021e7edb10008871778000d4050378005a0828693000ebc806c0802c41095c5480340800c2502121c80080800449b6e70c81fe03e9680064080d4050002d0800c8669e8001e0708cc0032,
  0x7cefc006c080006702fb74835408004810efde484dc0800a31001894803608004b10d90008064021108001808002a105fb98800c01e330002c0800871032db8800c08001370b1f80805408001af0569a88012080220301632480060322480088080022d08005c900cf19004a0b1b9c0004080392f0095348038083eac00a208019a9002a5880460801d7b022efc804808041330014f48014021314002e45e50800b0039758007e08173d5001414808e3e9970006008255a9000270802a08127c001e080001d746b20c1b0136f8004d408013af00a9f88264080046900429080081dfe0000064c5a1c0010d98f3c002c080283d01051480a008000b304299c8012078f18000808004e18634b8801e16ef2c002a0803e230199288078080068500dd98810205d41c00520811a55001da080080d3310000408024dd0f50e8800e03141400643d0fd40024080049d0b966480e6,
  0x8005a700690c801e09ac98007808000c5080020902476900386b40680052080019125b60c802a0c0f60010401dc4800a03aa808003c136b60008602323c010e1bf15802760810c8100127c81fe08011d7002ef080a215dd44000a0804c3303d7e880cc0801e130502e0800e087c23d00007480361e38080028620ce8000624b58c003c039cb40078080dea1003edc801808036e3000594800c03aaf4001e081cf5d000930808a3f0cfc00de01b0c00030080177b000ae080da33142c0046080fff10014a0808c0810c190005c8801c9f88b000180803a270688e0814c112e08003a3efb8c00080804df900661c80f408023ef00117c80300801733005d9c804208115e7000c18801408012d107b310803c1a9dc800460855afb0000cc80200800a7511e34c80820802ff901ba0880540800301009ea080088a3250000621923c00180989ec0058,
  0x1014940016170490006008133790000f0802a1449b40080082c4230003ac80dc01d6dc00260807e35002e88806629bb34003a9ad2f80048757128001e080001d4d2e84800c2d1fbc0060080cd3f0019bc807a0d41200058181ad00036080e7e9003b6481aa0800a210c17d08168080071f021060810a3194ec015047dac400940873ceb00002480140800923001b7c8016084cbef0000f081c2080152900c7ec804e080119b0175b08036080fcb5000fcc8014267a7c000a1129c80024080758b0002a0801a08063b30012bc802801e62400120373f80020080830b0012f8814e080438b0004bc80fe938f20004e080020b00a244808a0925e4300001080d20bcda7d00000482e60800269a3ae80815e08032cb00049c8030080010d00e51c80fc601d3c003c05844400ea56dca0001c6681a80024048de000ea08005f301cbcc80060707400006,
  0x100001fbb0e2c804008035c300b2ec803658cf3800720863f7f0000cc80ec45fa94019e0803c1700c9d082e6080229f0b7dbc80320eb2a0001c0806caf010a8880320801ecb0045a4808a08006ad09709080766df71c004a087dac5000170804208210670003bc81420809b45002328800c094b9000440801c55021688801c063cf0009c08001190227e8806ed1dfd40132080a1ab00df48800a0c95f4004e0a42f8003e1ce4f40058080023bba1e6c805a4ccb1800540802d1d004e6080324dea7400580803209016a94804a080e1430010e880760804c010004a4827e07aad00072021d1c0210080017b00ac0481ba08004cd0234a880380823c2d0011f881363235d40036080007f06bf708050a8c8b0005817c040009c08008e10024d880860fcf2c00e808011d701a304802c080055d23df1480048cee9c000808024dd0055dc80580801d3507ca1c801e0808843005f10804a,
  0x1288e000063f2f04006021a05c00260816ec5002348808408004d52fa80082b205a974054a080061101942880b008000e50293d8803408002a50c99c080420800a572dba3c801e080eedf000d8080680ff85000060ea37400160800e5701ee888068080d9330044d880405a15d8000e308d5c000a0800e09002cb8802a643e2400324cdb40003a557b4400b608004550045e080400806fbb001320800609fba0700000c802611de08000608004fd0197b4801808014a106eca4800a08077590005b8804208110d700147c80e0080035f00598484a255a670006e05726c005e081d3110000d8836e39308c0030b0ac1c000c080fbf3000d848058080017f19ebac801e08075b9001d58800c0747c00012081095d000864803e08000fb080015b0a4421003a08011d1022eb480740858031000074803a0800bcb003bd080080ce54000a075c60000b40800623007a588020080032b0133888012,
  0x80007f0255c8805208002ef006aa4802a0800059080010d085f510038082386d000380800408001b7080030500dc39006e6bbb2c006c073dfc008e0c8b08000608000971f9aac8024177c3c004208005fb032cd0804e0805afb0004d480020800049052850801846b200006a08007bb035e44803c08219a70004ec800c10e9540024151a4c000e5df7e8001c1ef00001b22bc07c00d604b21001580800b155f75c080240570e802d00800cf10059c88286080d03d00026480a40800259008fec8174581164004001ac94004e12a800000c0c3dc8000608da16100003c800e69fec0001008017e1000960800274905c000a08002f901429880de950dfc00a8135da401885c36bc00b808b0a4004a0dbfb8006a7bec1c001a0549e000469c18fc001a080009d414920803a069b64000c0800241080050b00f03d002c066bec014e,
  0x8a7a4f00007c800a080043f027b58806e080009d0b6fa4800a7f25b80006080005908000830ab2ad000c08d1d4002008046d500b47480b4208f34007211b7380054080378d02492080a2ab410c007c28bb640014143c6c006a08100fd004b48802c080035f08003f100ac910070080047f3848708080080fc43002c30825e080033b5e367c813c0fee5c0134189184021c0b65fc003455e45c00665b8fa800083f8d88001c080001753946080020307dc00820831a2f000528805c22b2200052082c68100006c80782317a4003cbad2240006da39280036080018d00fbac8108090784900002480660800a39023a00802c3aac680060081656b002dc88040beed98005604d56c00c608000d3032ab0800c082044d0010b8801c081181b0003608024080050bc7606880440e49b000a808001b1db59c0844a0803b71000494820860f27c0194a536940006,
  0x6f6a0000c0801a2d0009b8815a08003b300c9cc800e32a908001008001eb05f11880120800e9501488c803e3b6c08005208083ed000234802a84c90001a408108230001c880260800529006cf4801c4d088c000e08000434d61f880ba0801ebb12839c8264371d0401c80802875002c8480b81ccd9400480987cf900000c8168226a7c0150080023b00e40c814c08098a700025c800a0800d2b2261d080060800821004b54802a0801f85009ab080140981301000028800c080227f004a508042080034700670480640678b4011a080161901c8908078c24660001e08000bf1984bc800809291ff00002c802a080006d08002870d138100183822d001a804bc00002008000f108001d30123410048082f0690000b08006032dbc01b008090730034e482e2063e000028028ad0002a080e4530075e4804e0803215000e408446080138b00682c80347869cc001e080433300105080240800af32d0ca8800c0818c010009f0807a,
  0x803491012a44801a080024b00a3c08012082104900160c804868c914000a0809d0100e268800edbcc14001004383c00205a56e4006008123c00280800f530224dc80ec080189b000b448102080247d0063d082c4081cf9f00011882560800959004d7c802a3ac1b80032130ccc005408d4c4010c0a2c0c00260ad13800520803c8900cc6c802a080011565a060802608009ad004354804e0809c350002f88028a2c588017a0357e4010403427c00040800f3100a464803e080341303d738812a08068b1008e2c80aa08011ab00274080243b87780024061510000a08001eb0a2d5c800e08001190cdb8084c805059000d0022dd0002a09dc440026ad2c3000762146440038080078d0039148082022950005a08018c1006ce4800809fc140016084b6bf0002a0803007f20001a4080d59700010880441bb2f0001e0816a770005b4802a,
  0x65b950003899dd000030080289704c4208030086bf090001408004093ddc5000018807208016a90d604480065227080054034c200048db993000780802ba90673e0800e03af3c013e080448301d16880c6ae202c00220800cc7133f6880f0080021d0785b8805a08cc6400b4080294700077480fe22814001e408012b5361d88801a237a5400647cb5ac009c08030df04c05c826c587b3400247bfc8c0012be3880004201e4ac002208019ed00091880d80558780006083a37f0000b4800808016cf007c64800a0800059b5b4c8801a0a4554007c0a0666900000c8020019bf400de104a70011a08018fd0056248100080a6c9007ecc801e080013d08001f701fa41001e83fff400667b337800d80801ab905ef68807208001eb080026506d44d00626dfe20010ca4bc9801da0970d6500000c832a0cc3c000140725980012080032b48b1c48040,
  0x74696c0012020ea0007e0236fc00700309e4000cc4b834004208182530000a880600806bbf0035b8804e853fec010a080011906b8b880360803607000be4807819ac2402e62b185000f02facf0009c0800107076ea880b4080002b074e50800e0816009002194803008001f32240e4800a590d00003816a87000660800281080074b005ce500340802b33014d9c80de08003770581a080180820bc10005d0803c08000f11caad88038080352d029ee88096025acc006a07a9b800800a5955b000008817e0555b400860814033001d8080180804f6d00077080ea1bd0ac00a2394f780022080020b022b54800608ea61f000018804a080ced7006b0c80a0341814002c2ab344003008025f7024194839cac2fa401e40858fab000054800c0b79e400780802e07005ab480327babb0004808b99d1000020804e039cec00be0842047000078803002a168003c,
  0x80002f168ad8803c080052701ad80801c0800f5b001248804808001f7008aa881140c5250003c080016742e0b8815e08000c70800301072555001633a7700014080006b5d842880160804ed70058ec80625b6af8002a037024025e080fa5b000c3883ee2b6cd40032087ef3d0000e8804c080027700a5f080360c3b4c0072890820001a0804601000d0480425feda8000a3582fc008467290c0078143574002003710c00180809e3b00090480600800959057124805a513fc80090048bf800041553d0008c7aaa28008a91f294000a0805917016170805a38753400a20809f53001b18804808023a700463881fa080dd230070e4817e0a71d8001ab5fdd4005208006cd00ca8081082bccb0012298753c033a08000c50156a8800238af94003008016130020e48018080eb3900028480220fac20008608009d927aab480340840ba300006c8014,
  0x6e8b000c0080002908001fd0d515100362c71d400320853095000100809a080f74300090c826a081a533000348800207ea0c002a08cd42700002080240890bdd000028800a08003d100765c804a09e7637000010812608253d50005e480beb463780018298d2800800803d330411b88124080002b080004f07c711034accee340036080280d002a7081440800283080052f00e66900108979180036080019122b2dc80560800b8d0231b08016080023b176a24801408b3f2300001480349c10d4002608081df0012e8803c08023e3029f90804608005fb0025bc803c1997f4003603d440015008028db012660808a080025100732c814c0814e8b0001cc8022218d300038080bd5f001f408004082308f000108809e81b1ec003c2acb54014856258404400be454006408001e7074c7c801a0808a5b006da8800408013ff335d30823c45c9280028318738004a08204bf001034802e30ef580014080741500e0b0800c,
  0x81816d00021c81040dfa5c00be0800be903121880202c9f08002a319334001c0801cf9070df480c0080413b00534c801208000e9080016101eb29001408002c5071e6081980801c4501009082be080154300aebc807e0800427010c78800484add0004208021b50dc2cc803e080007108001b122a83101a2100006d428064803c081a42b0010bc80060800a3d02c688803c08000ef0800329027db1000e10459c00960808b210031b880ea080033701858c80dc023d9c018801d3a40010080005308000670b9155000c02b5e4009c080933b00207c8042080121d2df37880a408d670004c0800d0f040368805608224a500008c802209558db000018826608006b904c8dc80fa08006a3005478801a080443b00047c8006252e480046080a5c10003fc80ae080a135000a2080560eb99c002a08000c161dde08010038ac0012208008cb014404825003915c01584f49740064080022308003b9018b7d001a08007cf06ef50801c02fbc8002cbf7ce00028,
  0x930d270000148046040920002c86f9f80058122f5801ac08003b30067c0808409dca4300000880c61d34f4057001fcf400063e62c00028080bc3b008eb080361218cc003804a0a40010080029308003b3016cbd001e08f43a500001880360801c8101941c80c092bddc002c2120d40006db9ef800400242280014523840001c08000670800095031ba9006208947c00300803145011014801e08001af018988803c09ac4bf00001081cc03fdf8004a2cdf1400600c4911d0000048022030a800024080016f0800509017f59002a0267b40018080094f02a1a4804a0802dd30014e0809a03e94c01ce081a7970000908096111c24000e0808e7f0006c88006080521b017aa4801264c1a800580800b9b06d4e880ea08001330e31b480240cb73c008c0801f0f0bec948022040950001808011fb2f2680802a08560ff00029480440fb29400460802263001b7881ce,
  0x100cf400b21a68e00062096588d00001480843644fc00c0080012500d484808a08015bb1da800801eb47fc40034086dcdf000024804216933800f208074e10002a4806c0801d21000bcc82ee080a4d10071c0807c05f5680008080fa21003c5880824ea704001e213048002408016c3097230803c08da8eb000018808408042c5000c308018080071f0036008072080202d02f1b4800e0800de50af70081ec0242a800d603f1bc000c10557c0032080102101270080163d15a4007408000c708000e32b7a5d0022080cbb9001c08804e828714002008b08bd0000c4803a0788e801e8081596b000658829e080013d00ef7c8024080005303039c80ae108dc8005c0806a370041f0802a08083570062bc8052080033b5013a8804e080127d006d8c80321f17c800a61faa9c00f6080065b5ba34080080800161016bb0802a083392f0002cc800605569000040813b6d0004c880a8dafbc80026,
  0x80008908000a36ba4b1000608142250000b482240800779496e64802a0800fa1005cf88018082b9b1000b0880182c0f48001608119990001a480b608029f300a250804c0805f5d002ef8805c3b25e00034086fc0b000048804808061c900349880ae7ef5340006080033701f38080145b23c8001c2a6ae000c8ba76d0018408000a30453a8820608000492cac8c814208005510ca96881ee01c51c0090080395b01e0a4809a080011900f3d8821e2c7664000408025ab0cd1dc8002080007f08000972c8581003a080cf0700063c801a08004cf0056f88010638d78006c08044a1000a2080200378200022080141b0080048026081088b001750802428532801300806c2b00e8c881560dda9c044c22c5ac00120800313216500803a13bd5c004e080229100a590800e276e0c00120d4710001c080010108001c900fa390066080037782314c803c01b7ec00300805d47007c8c803e080161b012188808a597b2c0240,
  0x8004c730a374803208008ef0c0b90801004d0700056080187d0030a4800a08012bf1c071080600801c2b014cd0804e3387e400360800ef90012d881a6080061f28ff34845c14308400ae08137c30000b881da0803745002b4c804607f398000c080046310c110801e1042bc000202ec10003c08004a30aa738801e080097752b97c802808076df0005348012227dd8000c0dcfb0004808c9a00012081abcd00015c803094bf9c005a08000a70246a880181145e800540e9a90008c144398001631b9240012109e1800660800649190d34800c0956e5100000c80241162740020080017f02ad64805810776c0068084c32b00010c80240edadc0036080348104e5c88052afeedc019e080152500127881e2080443f00076c800a080028150e470829680c1c400820814c390007e08110080b1a90002008060080f11b000140800a05a21c002a080016f01bd988084,
  0x8006a312beac81de05139001dc0ca678019e93bd1c015008013eb01242480421d2298000408012fd0209108012080142f00123c806e08006c50044f08046131d6c004e0e54e8001e0803daf03d5548020080041b01262c809444055c00023f2f2000b408021b30b41788064080cb71001fb0800601d4540006100004f0b3748809c7162e00048080166d0057f0802608028df03364480701a802c00a20806c650003608042080be8d0001a4809029e0a4001496f6ec001c0803eb9001b5480087dee5c001810590400106deffc0002080835100c6b88084062b7000120802159053104802808011f500f4bc827e0802903028f008174080097101ba8880ba0837e2f00005c84b6085a7e50001788040080c77500073880060b028c0042080017f049818800208013270011cc806c08003a90df91c800401995c002c08055630053448006080094f00ca608040082badb0000608036,
  0x43bec00b20946b0006e081fe1d00017c80160806f17018228807808023d506f7c8800814bd3800540cfac0000405b7580020aa0168001e08029ab054394804008003f100737480320470c8000608001fdcab05c8004081270100024c80060e4b88004e080a56d00aa4c801e023b20007a3f8234003615c680006a080014b06c35480a80826ec70000e4805c08007e10080d4819eb2925803f0080016f2644e8817403fee002bc08004eb0261a8803008001075cf0e88012080022d03591c80120800283a9ae80803ed4f7c4003008070bb001294800c19c1fc002a78ec0800161901dc00060800029080002b179d01003c08007cf003138802a1137b4003008003fb07e2ac803c798f240002080c1450004a8800c2a9ac0001c08009f56a075880260751fc00760800f5b001a1080063ca1dc00540fef7c00540800281384c8480300883740104,
  0x80051b008a84805c01d1c400160803929001938807203e07c0024080286700414c801a080083f007918804e0f9944000a08229a30003a8803808182930019e8804608001bb00b5d4805037a41c00a608009fd655a40801e0800ceb0f4e0c80b60a2db8006001f2c800d604001400e666b7e001060801d5d0035dc819e080751f000e588006080730301d16c80260511c0004846ca90005e1e81fc0126089948100004883080800d3f17d50880640270300060383e50006008002f9080033d007cb1000e57c1f400120800e95011890801e080064100ac24802e0808465004fc8801427005000360803e2f00040c801e08d6e800340408c00014080076d02e918806c08294c70001c080ee080006708006d9030805005008008ef026c8c803a1cb3f0003808f8fab000020817202cd840036357c9000320efa1c0106080069d1069e080bc08000c108000df031779002e09ed3c047c,
  0x82bf15000424801e080403f0040d8801201ebe400040824fe3000594800608000fb08002dd014b5100842622a8000c08016cf0b8e30801281108c00a42a1b64007e080214100318880e808000439bfdd8812c08000bf0800137019b010296245f6c0006162e98007808004a9004718801c08002e302bce0801a0803a6300138480640800061080011b02fcdd004a0737b00088080001724420080140801a3f02db78803c47de60003a4166340008080224b0ddeb4807c080101f00e3c4812808001510256ac810208013072999f0806008012df15d670802e080018d010824814c08254bf00038c801c0801e010033cc80320802011000dc0803a10934400c295802800240800de700f700819c080009506d998833608003fb01173c800c080061700405c801e0801d7b008bc880448ebc8000100801acf001260800cb9ef38000e2a2a7c00303d67e4006c0a16e4020a0804625005ba0817a1ee54c001c0800a8b00dbfc800c,
  0x80dd17000d0080960800293069ac480540f4e14007e08c89000224fd16c0068080690b00389c8156080017b08001e701375100400800577004ef0807a0803383014bf4810213a378004c080309100c720801a025b5c0012072fe800188d9ff800a007a9e8006c080040909c540802cc4daf8000a0801afb0072b4802c01ad3400640800b93210e04806ea8cdb8003606742c00ac0802abb00708c81520d2130006c08001cd027ad880761818e400560800779026c808018080782b0027708004112f98000608046b103e1b4802a081c1db00025880540814219003b40801a08005d51e2a1c811a80421801721354bc00b0047bcc035808005d112cdec802619d168002a0820fdb0000f480220aa10000eab1930c014a07a0280020080bcb9005d08813c023fa0011a12eab40026080035912caa0800c0d9f180006031804000c,
  0x8018710ae4c0801e41ad8401cc080010d08001190688bd0044080921500bd8c8088727104002609c0e8001208010f3048cec801e0800481005fc8800c080d5b5000110800610c184001e080230900b18880400803c3500b3588008b1cd58001c08008e19504008086b7ea8c006c08000ef019834812c085cd5b00006480ac078e04008c0a275400340c1d64005607ef4000cc1a59d8040c0801c33002850815608005db37bffc8026080003d056e28803042267800160800757086a24801e080e447003570804e037f4400b60cadc801a81e3f18018008134ff0004088018080128f003f78809808001a5080021d01ad69002208017e90013d48038133e8c002297e120000e7fd5e4001c08f994000208066f50041d8806c032d70001e046474000c0c866530000048024080f6ad000184800c0969c5b00001480040800d5509d77c801a080044f2f2600800c0800f4d0011d88174,
  0x805a3b00939c802406858c001403ff4c00580802c1704c83c800208013ff327650807808091f10003a0800a080013d0216fc801a08013af001c48806c080071f05df40802e04547400cc03a1f4003c0801b9d006a5c8114080003d0c1c44802c84acfc002202eb900020080089b0067308010085433d0000f0801e442b5400720800821012a50813e08116dd001bcc808c02f7dc04020583d80142080189b01101c809824245c010239b0c000222210340006080d37b0002d0800e06c7940078044d1c0022083760000608002bd0ce97c809e0800281106d08801c080044506ebe08018080da9f000f9080780800e09004c8080d20800e8f009e1c800e4f2d40007208018550bde3c8016080378d002b508300086258700003083020803a270011fc801621ee80003c66a2a800120801f0d00303c800c080c8d5007614809e8656700028080006d182340807402ee98000c,
  0x8007b50335888024080036d02208081504c40a0004a08009071f6bf48004080644f01b804802008005d1005564800c080202d000d1c802e080011541dab08036080753b011ebc80386bc41c00b805ef4400a20800e6b2e98008080083db29000100801e0800463009aac81ae08052730005e8802601d36c019e08001eb20d02084f61fe02400127be970000608024cb05871c801424ca7c000c806074008e080015101bb28802608001c13c82dc807808067c100076c800a0800b9307af5880900a64e800300800115045ac8804405f4100048080240b000980804c080028302ffb8808408000b501de20803e42704c000c09003400060829acd0001408040080009d0246c0803c0800071026f28804208001b1a61814814c08003c7004bc4820861a52c010a088ab5900009884e408065530003c0803e298f5400120800683004a60812608ee33700001c80580800eed0423cc804808006d3003f3c80320803be1001490805e,
  0x26dfc00301b5d0c002a025998002c43b0d000ba5257dc008a0800017255338831e08043570048bc81bc08000ef03985c81680bfc5401aa08009f739ad50805403b4680012081a02f0000bc80820805e45000900802608001a5021c148004080b04b0016d480d8048954003205c0a8001609df8c00061b89a000420805a290005ac803608005095a08d08048123ea000c60a25ac00060803c11004938803c08135c5001b908006082619b00029480620806fa300080080a00801ddb0345c0806001e6000008081af17000130804c04a418002cacc30001de080009d08000c143d60500c804b9c4053e4086d8001a08017631bff748006080264b00bac8803001f1c8000c05a38000400800ce32f6400809804dd50000c0814b79000ea880280818413001548801a0870ed30000448024085aef9000194802204411800905e4448002608005f37f5e2c803a,
  0x8075d10003f0801e03864c00480801c5500c57c801a723670000c08021f100122881c008002a1280de88050035f98004808003350090b8805a020af400600802a1d014dc4801002b8fc00421c60b000620812f7900032c802809398dd00000c800e080016705bfa08030121c40001808039b3003a3080580850a8f00006080fc0b26980036d551cc001a08d64cb00003880040811a3d003cc0807808017e10dfcb08060080055d01a79080800921325000010808e24a614006c05f1b4003e1353a0006c081386b000ad8801e913f04004225dcc800bebd9984001808007bb018624803808008a51768c484b40748bc033cc0f0e400189ce64c002c08006470622f4800c080108500a94c801e08000590a9ab0808208036e30012fc801e080051b036330805c0263d8001208006ad00274c801e080035508003f100e129000a0801f750050dc802001bd3400460805afb0002b880de,
  0x72f18001a080058100628480160802c930004f8800688c7c4002c01d1ec00240800503022a3c8016080503501aa908036080134f1f1d548032199180001286159c006c08dbbc00040323c4002c08003130800427010545000c08065a5003c64801e0299f0005804d0a000e0c008e000c44797d805660800be103bdbc800c3d5044001008019490171fc80980800bdd00d19c80580800dd529526c8230030e5c000a080004908001df41c281002408001a5043848802c0245600004077388001e28b8040014091980300004c802a01dc20001808a550003608025f70014ec804e06a838004e080281b0420748022080103f003108800c080006b080009d053a9100241e3f480036d7031c004e3803a0010a0803bf500316c855c08028c1008124803e042f58003047f8880028547ab8009e02158c0006080e1f70012a0804208001af008ffc8016,
  0x80195b000f4880020963ac00400804ed100a73480740d48b400de0344f00030080138700163080fa06c87c0008080ff5b0027d48010c06294004a0801ec7000f9881a401fa500114091e1ff00003880180a2038000404995000b608001150ab3f4800422ad9c00060810f61000810801208d2fa700005480500bc55400c63a2be0001e06971c00464161a8008a09b6fa900000c802402cdfc00183a518c000208196370001b88028080a9fd006108802a08001e700e1e48026081594d002738801c08007bb002be0801e0800097158cc4800604c3c80006080101f1d04fc8030080649301bf548042080026b080808800604752c00cc080b443001d34806208262c1000380817a0834057000604815c84298c002474209400be080629f004590801804f620003c03ac68000c0802dd300087081f210d07c03420b14f80150080042501e1088060,
  0x8111290001e08090586c80001208042d300042c804e080059f05a3c0805a080009d294b04800c07809c002608164a10007a8800a05265c0030080118109ec7c80cc08004a300498c837808005d101a784825a08019490234c880880958e5500001880f20805aa10004c48028080002514efecc0c6080570100e1d8800208079cd00033480940811eed0007d48006089d4c3000030801e080314509e2bc80da080065318b80080dc25ff3800320803c97001594800c08009a300e80480100802af101e5dc801408004071228ac80a0042504005c08005770049b4801e0801c8b0cfd30805202e1340038080a97f00c54480720802881003c58800407b150000c90f3a80110080307900fc88812408001330800199028bf1019808000a327f1e0805c0800cc7006fc8843c080356f086af0803e0f31c4004e080036d05abf88016787d64001e08030ef00a7d0806c0957fe700001880c23e1b54000a043c8000665120dc0068082e20d0001b48046,
  0x80185500cd1489262d79a0003a080024107335c80204cc06c00100a87b1900000c8038433a2c003a08b93800127678d4006208040f90445408048080204d0007d0803408000e9a56288800c0800a1300261080180800c9d001200802003b9c00018080036d004370801c080da5900058880200800c11055fb880280809ca300ac38801e8126dc00687e306400be0806aa30005408002767a8c007001a76c005606395000480249a002e208220610004dc854c08d331300001c80c6024268000c08037f104fae0801c2cfc88002a0b6f34000e080051518e708801055be580012093dc7100000c80120800907007170809608073210044ac800cd2651c000208001a508003a1044a3900960884ce30000ec80ee0bf1c0005008095b7000520803c06938800602099f8000408009a9019020801e2f580c00140800f170016f48046080021d006ff0802a6313a4007e,
  0x74178012e08036d102796481184fd694030c1ad26400d8150324000e080f743000308803c080011b276b208054148e280036080060733d90480b403b0bc00120883a7d00014080761f5d5c000e08085a5001808805203f84c00e408002a502a0fc8080024374003a458ec801f80800fd3003378806007d058000208010c105990c804e8bd5880046a71dbc001408037d50022848078061fb4001e089b22700003882860800167018d8c839808050450075a4802826e494001e06d0e0006008000493cd02080260802be70046f480ca02a6c00002279bd4001208001eb1ca9a8803062811800ba080151f000e8c8028080002b05dfb4801a08019b500f140802a0800445c0e03c801e0801591034730809c0801c270354e8800402cd900078080006d080011b276901008a080c0d7000a14806c08004b100b2ec802a3f69c0003c3f1e4800ea080078d002d848024,
  0x103ca403ba08001991d8e4880127d82cc00020800c9529e2e080400813ee5000de0800665e1340032060070004e080661d01bd0c80c60337e8015c08038050005b083b808001512387a0805008000538e238080c608013f9000ecc806604c6a8000a08021c705ba7c80209fd8ec00160800a61005478801408001b700c2808012083ebf90000ec80341f3d4c0042186a50004e1aa45c003e08dd26900002880041e93f000240800a9719426880e42b9ec000e63e38cc03160805efd00de48804808005c90223f8803003d968005405e89000380800b1b162940816801c090002e01d214001a0809b9f0051e08264080020908002e7015b99004c080317f007680802002ecc000160808ddf00081c802a08005db0171c080420801efd0032dc806e080082902d820805208054df030a1480aa035c38001c2c5a10003c01e7080048080191b077d1880e63fdffc000a,
  0x8001fd00c28881e201ae6c00940800713004fec80b40801c9900ab54806c0821b57000dbc800e080510d002dd080340800083080032b020bf90086080010f01bcac800608079ab0058f080120c616f9000004800c08001df14550480b4080655700065c80420801bbf00f938801c0354900024cc6dc800440dda20001603a0a40036080279d0009a8803e27250400043b8dc400c240ffc000640800e8f00277884203cac38032a080b03f000aa4806802b504002402942c006c08003c700847c804c01989c00200a04c95000014800c1e018400100361a40032080124703e60080240803c290328d88030045d480078080bf890012b880a208016ed06365c80580808c3b000ffc80440805dc10003d480180800a3d004f1c8012080061f00e968801c157b600098a9f0f000280a1a60010e0800b990041f480560704f8001608000ef0cb99480260809e47000220800c08008c30043a88046,
  0x1ccc74008c5745dc004208001c15eac18808e080ebdf0005c48026080010dd33f6081a2033a5c0054067284010222a790006e0806661000e2480c608001d30800269007c590024081dc0010201f37c01ea080539900163880380d8818004c0800d3d006de080420801afb01ba44800c08028d505a66c80560802e0700d37880060814d55001f0c8006080017b4f6000801e0801dc500a21c80042632a40078097bfc0038080427d0004c4810608000a7058ad08302080079d00af1c803a080f5b1000ac88054064830005051bf9000603c5410007008009ad01af7080560821e8300020c802208030c7000600802a01a6dc001e08027ef000c90803c080107908c538809e080009d08000c50359d5007e0801f67000c40802a07a65c01020801e6d0fb0c8802a0fddcc004608001eb0c47e88012080417700051c802008002a1007d3c803a08020b902835080b0081622300067080820803835001d34801a08008db001b088460,
  0x1ad38006c080069d0702a080042cd408012808011ef1a2e68805406bf20007628125c03e608000df1154a88024246920009a080016f08002c504c26d002cb5fcf402080f834c00d80804c150358ec807403905c00040c9924001408050ef004c848060080149f002074800608072f500c17080a8080142f0063e08010159c00015e285d7c001e08151cd00096880582718a8004832ed2800d8138828016a01e074003408029d50c7b54800802f5dc001e1925b000b40800a6f01ec68808408014b10035e0823a0802add0012f4818c0800d030045ec804008002e34e6474800e5a25e8000cd6c720001c729fa8007208058ff001404801403bc840070088f849000114802408005270277a4805a0804613003fc0800e03d6dc006008004550b426c80480800167040ff4806a080011908004e100f18101a4857f880098192c8800ca1d29740048,
  0xbccda8002c025af0005a0802b330006d48006028e70004e0c062d9000004801c0eb794037a080d62d00066880540802141003040832a080e005000184805a080b567000148804e4d9624000a33598800068ee0b4001a080215f07fc18801806f788002e0800a39027abc80800c62fc002aa83508007631305c00300801e6d07ad3c80540800925009a5c8030160284002044d56c002208004b1030330807e01b5c40086065c780004080035f006480803c1eb538009854e94800d60319ec003208002cfadd3f884060caa4c0174080143b0408e480a8081663f0001ec80560800185010aa8804c080227511274080320558d400340b9e140030b6871c000c0819f1500194480207a4ac400360816471000290800c0801b59008228803c0805da901d740809a08019790f938480720854b53000048800e05705c001608067ab0056a08074,
  0x2e464400240803749028064801e751480002a0800c73001654802ecf10b001080801337010740811062e660030a080016101a4cc8006230e80000e0800fd30a92ac803a08073c9000a5080300800949342f9080180800d21114c6080ec0800af10de628820a080735b002c24800408b6bc00140d1af4003a08006df050a3080263f9b0c0004080017f0252e4801e080618b0243c080181323300014080103f07a338803408003b32c1780801814d510026a080223902bfa4808c08006850800757002325009c08027ef04a8f4801e01fd3003b808093b5000780800c02a348000208003df08003f501271d0046080ccd10020e8802c181e8000420848ff7000214804608125db0003f0805647ca5c00de07a13800106deeb800480403f800e60811821000104800408000fb17fb8c806e0599c80094080040900468080140502b8003a16b80400ae51e05800240801223001a4081bc,
  0x8003b9193270800c08003a9048008809401fb9000d209f650b00000c802c087291f00007480e8046c5c0036080669b012ac8800208001c983a98c80703730bc00ce083ff8b000088802a081b9fb00026c810e54aad803d6080067f678c6c8116082ecb7000af080d00800e35002d3080380294e0004c0808ec700223880329f7b9400722c744000720801c2d027f34807c082d4550008dc801a0818805000830801608024cd001824802a080040700fc9080200800fa100ea50802e080557902817c800c19f2b4000208002a110e788801203737c001c148df4005a0801127045fd8809001c42802e416600001b4080076d3241c880b608003350a1b0c806c08000ef0800511029465002202fb500350743810001001fe30004a080005308006b9045d2500160da8b0003808270eb0006e080f00800923035d40807008001df00d260803c0801b47023d188024080007f0209a0803c0804c57000498804831f128004a,
  0x5a11e8005c92f200002208005f3004584800e08001391b88a0800608005ab013f948028a63cec000208001335d674081e4080010d24e53881620809287009f8480481755fc01ee08009f70028d88208080026b00b0e8803214c59c0060b07d540096080280701835881242f54a000440839a250000c8803408004e11b1770808c04079800121595b4005491624c001208046c7001ee880e405276000160810159005784803e250ac8009ac525840066080588d01033881d008003fbad1e38800a080025f069c5480620bc5400010326b20001aa1f45c003a0802af10008888030080008908001253546490066081ecf700114c80660800107105300842e08028bd00b4d4814e0809c010001c880060642b400c8080da7b00040c801208026290009b8806c176bf0000cb25a18005208001eb080032901e0fd011408111e5004ac48116100006710f5a080280800a6301a73080360a2e4c001a,
  0xa6fa4000e080f2db003a18800a142e6c003008009d9001a1c80300b53740054080030500e70c80680850dc023a081d429000148809a6875640362048af00168184b200024d9a8a8001e08000b304a95480100b1774000c05d4d4000ca15b54003608005b3044460805a0802ba5060abc813a082238700006880a21352bc001c08020510014f480260804c1b001810801c08041ef000498807208031ed01bb648024867f0c000608028f70608408026019d9c0052080015d017f10807208028db00228c805ac4efd8011008002ef0aef8880a00807577000258835a08026270cfc8480320800b292e6540808808000e902a2d08014082c941000b78803c08009d9006ad0805e0518940446080116f3dfdc8802a1f2ab40010080157d00102c805c032c8c000608025f9080270806a08234e3001164803808003f1175354803016423c0022081653d001bd8805a0802ae3014c4c801e,
  0x804be501a54483120800d6916f170805004db7000480800823067300800601d4f4005a084d2930002c08024622a48000a31047c000e080632f0002d880341b84600032082f74300026c803608dbb0001e030f14007c0800af100276c805c43f0e400ac02802c001408010c92666d480306933a400040866d9900011480080801b310031948030049d2c003a069c1802460800e3b0146f4812e0801763053b7080fabee2940344080055717443c81da5939c0004808087dd006c10800a083657b00006c803c11886c009096429c001e08002813977e8803c08002f500bcd080900800067441210800225985c0018081e84b00072480400f63b4000847746c00040831a3900072c810a086b2df000190817ac08864004c080bf6b0005348032080f5fb0018a0804e081c74014a08298e5000290817a080df090035d480843f5b7c00100ec1b40048,
  0x804e050043e08002080006b1a930c80780802d650023b4801c34959c0090080011900fa748012080002b08000a70726f100840802225007a88802008b6b31000068810008000430b371880a80442080084906a50003c0826029000078814c083dfd3000200800c0803d7901be4880243585e000de4b1fe4008804bcfc019ac5762001d88895f000122e0a4c00560805b97001520804e13a0b400460394f8005a0800259234d2c814008001910261348066080039700c89880060800a49002134801c296e74009008037f300051c80240921840024088c4a700009c801408002d70080ec8024907fcc017a08243b30005e081ba080055708006df0047f5005c0abf1c0010605fdc00361754880312038154009c087d6b7000174800e125470005408127010022a8801e080008b5efeec802808003b90063fc8002080263f0020788022080010d208374806e0840e3b0001e880640800067080009504c231007e,
  0x81763b000258804808004490258a88060080300103e178801808001c910fa2880f802cb78064008005290075a880de5328cc003e04ac80002e080063d00b61c802a0800c110035d0800609ef94004a0807c69008170801051fb10000c0335b8000806767801260801a11030f7c804e0800e2100190080b4278fa8001802d338000401dbe0003e080329901ed0c800408002a1012b34801828d484006e081c037000d90807e6ce98c003003d81c002e08043a901102880681ed38800422c8acc000412b8140002366cc8004e3607fc008409511c00960801ff3074788804208012fd00530c80f0120a0c00462988a80012030c0c0056080006b458348801802d368009c080262700544080400809f37003240804a080814300186483cc08000bf0689a481cc3e7dec004e1c8ba000140363b80046080015b00cd448006,
  0x8047710104dc800c3a75ec00840814dc7001df4800e0802bbd06c9e8802a08079d900850c80220316e00056947884005a08001af019f0081489508b0000ec49784001692ff88000e0800d2b0066f480beca3b3000d808015c106daa0802c14b62800ba0800c1100250c80100804417000a8c804808010390c15e48056029758000493699001a02d5e9005ac03851800400961e730000188006097af4000801e844002a02091800169a56840020237f2c004608003cb5908b0800ea188340022384cf000320e6554004c0953ac001801e63c006008026ef059364816a7cc450007208005d1057164808a08052db00053880240af5d000100800199030ff0803c0257e8002408002336ce2b0801e1567ec00628f2250000c08fe49b000028803c0e8b20006c33ff0800160835ff3000294805a,
  0x5202cc0020b5232c00b20808209001b788002080013d080025705c24d002808000950610bc800e025b0800580812fb30014588038041648007e080247900147480e20802011074ce880860866ec06780800b9b0033f480460803229000d20801e15f57c000c08018b300d44c8014ac93b4000608005bf08006f1004dd9001001ea380042375f3c0078080312d00288c801e0800047034ff88084080d513000c00801a082877500074c802e074910005a08086ef001b0c80060821c0b000ff08002080028d0bef9c802e08109b70033f080240801763022ab880320b3f54002232a120000c08068c500025880180801949005ad881042858f000060800e8700134c802208001250228c0801e08011a7003f548038bdc6bc000a08000b3848a00818808015370132d0825e0800d011134dc855e0364b8002e0eb1ac00920804919015b48802ebfe1040018080096b0b4054801408021350092448076080020900e9b88012,
  0x8001eb03c858805a330ef40030637af4000c08005e7333684805c08af92d00002c8040080092f0307d4802c0a6c1c000a0824a430000d8800c4858b00036080153d029ebc800c080107b0b23a48012080025f009258803c599850002c1977f8006a080643900579c80985debac015409379ed00003c815812fb3c006408343e5000144801208024430873f0817c10db580196080359b012cfc800208167ad002d2880280807091005b688014080064d14d43080220804fb702a99c804a2c6968000c08103c3005b4080340801bef0127f88002081ca710000ac809a08f514100006080180889f41000030800c0802b55005fb8844638a32c0006220e4000420800c77020fbc802a0800185028358817e0801307000ef481260804c670019e0817c3d157800246827e000180800175027f5080102d7e300080080099b0e723080846c7eb800221f7904002c0f89a40052080043f0428b88036,
  0x80018d08f39480128af4f8002c0803109011510807e0805dc7000b54804e0803d9d016bf8802829df78000c0dbab0000c0801877009b8880f80e5df8019206c9640156080c857003b08822e0ccb0c0016120450004208007ed16173c801808450350003e4806c0800a570015b4801a080289700c610804844ff20000c022e38003a1a3ed4008608016f70f73a8809a2a636c000210f6d0001c0807c1b009978802017586800280800e8f1da0d8802a07895400080800d690023b48012a7c6c0009a029d6c000c6cd614001808045f5001a1c803c0804e85001e84803c08013572437bc809c0817c570002ac82660443300258214de0036008003730557e08070a19b80009c080008b080009706fc49003c04c59000304e6bd0007a1521ec0016081309900015080500822acf0000b0806608019ab000e5480047b63fc003e7ccae00034,
  0x8005a7016e9c802a08574bb0000308090080011b00d8f080380802b7b025ba0802801c470009608003c70800427008acd009232f000015c08262bb000b38826e10c1c400cc1caeec014a01b840000e08083ed00137c804008093a70003cc800608024b5002118805405d9f0009227c814000a823e180002048fbc002808002b304bfb4803e080060d6a5f98807e64348c0024047fd4000408025270f086481648087b400761acec8011a03af140044131bfc0142080143315ae1880a40ad1e0002a42313c001e0800281283cf080300a02b002a4032dd8018205585c00480d39840006bd0ec80004686b80005c0806f53008ba880e41a390000fc209fa800280800859007a88804e080033d025fec809e08000e5254fe08070080094d180c00801e08046250333cc812008124ab0010a4806c979c74003601fd40005a,
  0x2cc7a8001208231d700012c8048087ffc015c0800a6106c264848c08269330000e480240800c25014a3c80261868b000c008007db092950803c0801d210285c8800c08008f90e0fc0803008004d501afe0801608012fd000e1c80381a2b8c000403b4e4001496758c006c080011500e9d480520803bc300415881dc0846a000100800f9509f84080300822b1f000420808c08021f50237e8800690aa540006080684d00821080460838a8f00020480741437140034080c803000c3c8024080016f0a48a4802c08019b50c1694804c08003b9873b1c80c80e3c6c05140fb13c008c0808687003cec8010080634f009a14804eceefb000060b6cac00200801a211574bc80340808f5300069c80a208453d9000048800808057e5004ce8800c08016450ad090801808000f1021f408064082762b0001f880381702b80064370a4000266deb14001c0322bc00b688447001ec0a3cd8003a,
  0xae810002401cf68000608003b328a7e480080809d3d0001ac8034373df400623f31a0005a0800233443ffc80de08007ed01cf70807602c874004808001a37ff83c802a51b46000020813d93000344802806522c008a08062170004688098a6b7a8001c0801609117f90806608003715ca03c807e0803c4f038ec880480804bf10007c8809e08155d500049c80120801ab9004168808e08005ad4048a480180331a401d6080214f016de0851008000bf268540810e01efdc003a08008e90113d0800c0712c8007a032164001e0802077132b78801008014b700664880b414f6a0003c9f40080014152240004808002dd008570801c087dbe10000a8800603d404004e01a2b00030141810005a2cd95400fe0349c0004c08042b500133880202c44e8004224fc74005a08017a500ef308178080014b010ec08030085b51900006080382b84700004,
  0x2d1a140066109168004e08865400340802eb10328d4804832e134003207f280003023e6a00160733fe000bc01af6800e40800ad9004de08006462cd40006a5af2801d402b22004b066bb0000060297f4007809af66f00001c8004502c5c001a088612f000068802e02d0b400180bb344001a080016f0121d8801c0811327000150800c180000b080006b1465690072080024b5b7c94805a0801c3d064b6080383c9d3000fa0803b03006144800eaa3da0008a08009719be3ac806a60016800840805f7b02355080081b69a000460b316c00140730c4001608001072dce40801e08620db00003c803620d948006208021d7000dcc800a08110f5001140803c080019900dd88805a0a2676900000c80aa08095f90038c087441c3088000a0801da7001344801a09f6d5d000010802a08224810002448004080149910569c805a028fe00018,
  0x800b9301dc448132080026bc33ea882702ca388042c08018850058d081b6024d4c000c13d3d400420f855800280800241006cd880840827d0006c551b380006235a4c0018044d84001e53b80000180807d09000510800640104c00140800a4900fcd4802a6ac598004608007730a9a4c80485ec41c00066098a0000604d0f400121064100092080df3d000374805208001ebd9aaa880544e948000360802b6f00051c809c101fac001a42c5480096021fac01c608097001207dcd30053a02f88c002a08037f705707880063e9f940002059e4800120c53d0d000004807e080092f001b988006080062f03325c803410d8ec00320804ab102672080c00800fef0054a080044645c80066080026b09996c8008068d14002e05646000d20fd824005604f970003008045f70028708096,
  0x80651100099c806c0f95dc05221311d80242080085d0ab16c80a801f7ec00340800d8504a57480180801e0b0041ac80184a0db4010a6fe9c8002808002933ee878803080a8e800140491500066080af270004ac803c080f257003b44807209c9bd700000880ae8fbc1c006408061910026c4801408003350abc14803008007511d4dcc801e080003d080015116ea410030bc2a200028c9285000240800c41005bf88042679f4400360801b5915b0e880560b5aa401260800b1b025ae0805808001a30c80d0809c0d7ad8002a080183b0033cc862a0824709000db082120802a97070604800a08021c10328f88042080018d06b49c8006080154104be8880205433e80058084abe5000168800c986100007a0800bf5216e4480060819783000a00800c08000610602f8801c712b90002a0811b670045fc800c08002a500764480860801763008f6880484582d8006659d0ac004205ab980006,
  0x800b9b06ac5c82dc08034f1000ad480064073a0003808003a900cd10802eb6117400140800aed06007c80cc080f63700013c8018080b93b00038c80222f4f600120080130d00186080f2aecd6c0034080094d005dcc8032080160f03adf080120378a4003a107c28001808018d1169848801a080e5450003d480180642dc004e08caa33000068856208001a50276b48066080236b0076c8800602325c00660800f3100ce40800e0803bc30006ec8042080015b03b1a08004083f3c10002e8804a082305300028480c4d6fcbc0006081d12f0000f0800e16136c000608005cf00642880120800fd125f664801007446c0062329bc0015608019a9161344805aa500200064847818001a677f140012027dc0004283b19c000a0810a0f000a0880da030bd4002e5aef5800201a529800d63eabdc001808018c10092ac801404c204002208048e5002130804e,
  0x2c6e5000240656880038080a5110006b880220804e0b0005348006091ed80098080011908002f900f99900060802a2f00d7848078043c3c019203aef8017e225e0402d008001b702e524806e07d0200048090c30f000010804c2bebe8002008156250000b8801c031ec0006210efec000c080003b05d8cc80280800e7d0052bc805a265b60005a083d6e700012c811008016d901ba0c80c0032d7c00c40800b5d0882fc803e080b041004a6880160801d7b0044dc804e080050b255cc0803e08003591f91fc802834b15c006808035330032cc8052080002f26250080e60802a8b029e64817a077cc0029a080073740807480d20dde88000408000c508000e32975a1000e080047f96da44801c080068501a69482164d7de0005a080011b025b9c804e0800119039c30808abd1884000c6f504c009e080111540fcb8802a080195b001a6c803c5a7e74000608409f9000110800410d4180012,
  0x800d850b8608804e0ab74ad00000c804e080011501e1e0805c06d2f80028247c98006c2e7340000c08009eb2b2648807408000fb036d408016080754d0113dc80d4028a0c05a005ae44001c08008e9015c84804a04f2200030119480002e01e42c002402de34001a080113905d548801c827310006e7f7cbc0064ab57cc001a080098527e7688058cf16c80048221418001a080a24d00d214800a856dd0000e394d4400b80800097019644803608000350eb248803019eb28006608d1449000084812e813790006001b710013602216403f2080118103818081ae0802a01001af48008080064705bdb4802e08000bf3cf4f8800e080025707120c80461b79b000144941c8005e01ba2c001e836010003e06cac4005402553400a2081f921000fc8800a080020b080031d01d395002008001bb009f2c80340ba264028e,
  0x80815300ee84808e0803a870006a8805608003f526c494805408000e503867480d00927fc008608090df0003f880cc5c48200010080146b03a500802c20f16800222c0bd4009c08042e300cec48254088638700011c82c408089b30006ac803a0206e80002b866ac0052080036d0073208038846d900016142f8c012e37e33800f60803eb90058fc805a080348b00363881200806037001358802208002952f901c802a0830aaf0005d0802401a298000c08006a1025c50807e08001cd01fb54803c0e2c14001a08045a301d408802201eedc0006047b6800ba0802bcd006414814c3376640058039864033c08d3e49000024805c01c19c005e0ecbb0004e0267e4001a288ce0000609c944001808027770015c48042d2ef20003a0801d3517256c81164955c0015452537801f4088aa8d000050814434cfe800120801ab90009ac8016,
  0xf1514001c08044d704b17480de0805a1100a248802608001850c96f480121fcb38003a3540fc007a080269b003070804604725c003c44576400328ca758001820fba8003c0801ab109df0080908ad3a000a008002c503a56080020a284d9000014800c029354003008005030e653c80dc3780fc012e69fbf000fa2bac1c02100800239b14f2c80a8926cac00200f5c440054202c4c0022080983b000480805c080564d0002a8804e0802063052124829e3402300110160f300054080010d2a58d88012b82a0c000608001f719b458806608028ed00cb5c80465920e0005408213830002888042c05a6c01ec08006a3006564806c0b924400fc0800c11002d24808c080211302575c806c0800cfb0011448018081e71b000274802e080006d08003a10a1a91004408426800180849429000428802e10736400c01e0ce401e804325c000c,
  0x559680000608020330ceab4802046f0b40034080092f00a8e480240800067080008910155d004a04309000c40814cc90008b8806603431400b60800dab05963082e22efedc0264080063d00b084803022df6c001c01f674001e080008b1c82d0804808005950bacc0806e080008901a7d4801c080a00100b57480540f3144000608001370281e8802008009770040d8826a0eb64c0006080079f004e28804c080958100384080bc08000b5ac8e6880540803235003220803a2a957c000c08b82f100006c806e080299b002f7880342ba850003008001a5d61c10804e06d1dc00180800607036cfc80060801639001ba8808a55137c001402075c000a0826a950000d880841bf6c0008ab0e47c03200800595003e0c820e6c141000b402c20800068fc67c00960793b000b408007136204a8804a395ec4006c03db34002e08000250b5200800e0800fb3035ce48084,
  0x80758900386c85a004d65400100800ac127711c807a08000c108004c701449901321362ac004608010bb3012a8800e34f2bc001e080025f0a4e4080461eb0340024094ba5100000c802a08017e1009fd8805408124450047d08024175ea8000e088308f00003480100826749000d5c803e0502f0005208020e7002e8c802608196b1000e80802e69702c00ae42eef8003c0801867001350803008013d900ed308014080009d5ae3f8807802cee8002208f1cc0102095e97b0000308066080148d00b424801a1022f00016610dac00bc0800599002f44807022bda4016e0235b001c459dc8800160800af301e4bc80da0a37c8009001e8d8004c0804be5002670819a080055d025094806608009430647f0803c080769f00a838827408007d3134250800e092716500003480e2080321d006f908138085e46f00006080140387c80042080238f000ed48004040374007a082cff5000128801c,
  0x38559c004e8a7e600152030e2400d8bce36c00d0ad4714004e080058f2823f08030028110019221a6ec01a60807b5f0176c0817a0812815002864828e0800b5d219b30802e0804045001cd48018034674001e08000fb059f28801e903c84001a0fa438001c08011a5029ac0800e13fd540058080002f08001c90933b5000e0805921001a38803a08023d50f80c4800661e0a8000e02fd1c00060803cd1039bf0801038ae1000cc0800d3f0011b8803e080005304255483c00801877001acc82e208013af005df8807808061910278388046080413300ed9c80485bce6c006608053810353a080480803541000630800602088c000208de5cf00004080820800aa909384c805a08106af002ad88044080063d007a80800c08001cf0800209098849001e18fd3c001c080066507461c80bc0c6ae40016080009d080028d0a89310036089b989000024803c080120d14d90c8044020504003408019db08529c8050,
  0x801e9500adcc808208070bb00174084ec0803c97002c5880180800089080040f04e4c90026080cc2b000154800408003473fd3a48062080010d09d1e0803a79b954000e0806521000c70801e080b8cd006974801c080009710bc848102084436500043883a20bbe5400020811c030009d0804c4172e8001406e57000540be8c80034080004f4bed00802c082930900026880b412fc400004837fd8006e080089b218c3c801e0800869006aa08066083670100005c804e080307101c118811a06fdcc018c056d4c01c0080035b03a3748024080029508002bd036295000608083b1000f788018080221b0085c880080805d670066b880fc01b0e0006a060c0c01b2059428003007c1f8001226c884000c08719e700002c80780a70ec00526d07e800540fed9000604032f00080891310011408004eb2db52880100804751005e68801a0800af303e2c4808e0800727003378800808003b9003ef88016,
  0x46ea9c007602ebd8003e055dd400040801f39027c248012080ff71000270800603714c000c03096c00186384e400063066f00044085d1370002488004080a74d0002a08062080061f51b684803a0800aa9010d288174080016108002a50201c1001e0808f590005dc802a0809ba70007b0801208105cd00029480260808a0b0019408022421e84000c144ef4002408003ad2d1eb4804aa355d803be0939e9100000c80e4080094d00a62c801e94aef800120803e1d010b0c801a4e51500028080873500c36080b00800d69005f008012b5fba400100802c7700753c802cd48e64003c082bab90000ac8216080241900394080fc08005f3002ab88090080252703bcc88006ae2aec00b8113db40014253cb4000a2c22f000500802afb09cad08088080094300a440801e0859fd10000548038bc2c9400300800c25920f6c800a08015410657608024159d0800061fd22c0044,
  0x8044db0003648054080013d08004e101f1fd002a089f8e30000e081aa94744c0036084e74f0003a081d40800af30020c88012080097100de9484aa080064d83380080220f27fc002408001b7008724802402cde4001e0800647030cf0803008f4291000030803c156018006608031ed00120c800e0297b0003608007d300f09480400801a110025a480b008023090c94c480ac080040773a3ac8198080883d000324800ea02d40000a08001155db12480260551e0000401ae3800c2075994000a0801069003e40801e19f2cc00540804705000534800204515800c4080158305c4908014234f38000a0804d8100030c8054080075702af5480a8019b840012080a59d0048a880120817aeb000bc482540ce974026a08021fb000e4881aa069b3c0174020abc009002a43400405e92fc000c084321100012c801e08000bf08001df065bf9001e5f508c00140800b8d00134c80ee0804ab1001a588002,
  0x88dae0060608008db005bcc80ae08000f10101c880102a0918000823b46800189f8708008a08000e908003c70426950070523c2c000c2efaac00d80803ee1002db4800c03f3e400620801e25057bc0801c080049d003af8800c0800061080010f3ca051000207c964000c0800851001c1c8012021df000ca0804f2500042c803208003cb00dcd8804608002691a0a0c80541567a4000201b80003fa080089b03164484ca080118d00312880460818bf30004bc80240c8d84008409b629f00000c801e01f1a0001408022310018e8801008000b50aaf58800e0806d0f000634802a98826800187ee558001e0806bef00bcbc800608098870006108018278500004c83e7e8004404f8200058080059364f9b08014068308004e01a87c00ac152dcc00e053ca3400b2080181327b7f0806c37de08002a0734f4002661d25800341a8230001a,
  0x1920380078019ef8006602e934001c06e1e40048080f5170041ac806e0230f800360808d0d00614c807065f964000c080049d10b71480500efd74002e0868c3f0001f880ea0eef2c00e4081546f000b7c801408003ad04e41c804008001fd00a11c803802a6ac00040800de5031224801802e53c00680a39fc000c01ea04006c2b7b6c01ce0806d9900fce085760803ffd00064c801608010510031c880540c276000145f0c78000408002a503af5080320814cff000614804e08012fd005c30808aa4ee14000a753288004a0427f4003c0800c8923cdec808811ed34006e1238300010081437d0021908072047a6c0096b927a0001a08c2b4001208002a108003fb01d079001009d18b300001880180492180002080028300ed34800a215220002405ee480054335fd000300800db700f7b0803c080015d2cf47881dc,
  0xb0a9400420768b800160648540042169b7800360800da3013944801408424ed00023c8030597f2c00180800d130011a48018080c3e3006b5c80dc080038b1c452c800608013df00423080060806403000d5c804e0679c8007e08000bf080013934d6ad00185249f4004211fbf8006c0882600066081182700350480e028a0540286bc89f8011c1891d0002e030cfc00080800a7b00851c803471afe40026080d94f0038b081200800305893050805e0823887000b34805013312c01480803f8b0004148074bceb640016081494b000a50804a020f140010024aa4004e080014b015ba08092080036d08004cf00477500b808003b93a194c805c080064143d99c80d002697c003c080018da70f7c801a138ad802ce1242e4031e0800c111a82908002080147501b8fc80240800d3f062e0c802a0819b2300041080a202c1a40016080081502e6e0809e08008cb0b8d84801e,
  0x80024b0b778c804e082cf7b0003d8801e0807cf70001d4802442576c0062080463d0011f08012080032900f604809608001cd29da60804608044ab009f248012080040f013590802c0832cc30001788052aa712c0008080150b0041d480300f472c00640801ca51b858c802004dcfc00700440c4004e080022300fa80c0626d9e1c0078080063d9518fc824408005fb105414812e079dc80084037720001c0a1058006c080044303aa70840e8c8af4001a01ca80003c6f5498009408fbe0005a080154100c4ec800283c3d800820832c7d00051c800608001f302eab8800e61314400368c7310004c7bd36800b00801b370c62c8804803870800be0a349a900000c8008048e2c00363f6e50008205720401409616fc00061fdd8000780801997046e108034572928001aa6a01400400801e0b00c00c834453885c03a8,
  0x2c7ec002e46cb48005a033504005a09042000201cee600006080d06f0002cc801e040d180004080138102df90804234530c001808008f50225cc8020081c117001634800405457c008c082fe61000194803408023a701edd4800e35efb800b208e8d8300002480ba7b38a004705621c0006a8b1a3c006c0803e05002ab480ea080065302b140817a0800cb319a154806260da68000a080158300ff5480020804369049b10807c02419800d208005b30036b480147bd64c006a43a8c800020800fd1030cd48066080edfb000db8805408011a7192e60803602032c003c49c69c00c01f799c02380984c150000248146028e80002808000671ebd90803e12cbcc004e137308001603546c0054154fd400180802f090012cc80c00800053098f9484a6262988000c080335f00c95080100800709185c10803e0800cf1012a3480a0,
  0x86019d000148804e349d840028bf8f140008036f4c0040196b3c00080830aa900016c8006029b9000180893347000020801e08051a300b38c80280d7fac000c080157d01df64805a0800161af1ef880f608575950001a480c0ae67ec007a01e69804ae07c22404b2080028d0ea7d880240800a610069a080160d056c0038070984001e08003d101421880280801357051fd8802ccc99a000240800cb318a2088040085cc590001c8800208021950048648040080035b06e844800c5def94003eb76e00001c080007f0314e8801e5a5fdc0018085573300006c802c1293a40048221c6c0040080009d175e0c80360800bfb00a5a880740806ff10147e0804008005950058e080200801645001ea0806603f5a40042080010f013390801008397e5000750806e080975d00b6fc80720801d3f04ddd082a03e5210010c240468055408001a500db5080480918a0001e,
  0x80002f080004f0cf90100320803983004c84805805f76c000e080243d037cf081620803f5f000614805a096238003408001a5044070801808006fb0bebc0801e0800b1552095c805408078d9002dcc800202bef8002a02cbf4001605e0c8001a080690b0006a4804008099ad001f7480442e4fcc00f04b083c028c083270100024c801801a5bc00062624e8009608100a5004d0482880f513c01860809257001ce0817a0802051047e14803c08131b30039e4811a01e9000044089a42300002880280805789011e6880180813f190001988038080026903464880360803235075a848018574cc40016080001fb9154080621dfee4000c092958d000014801ec2b348000408abf6500006080080800b8900a51080061e4ffc0072058820000a0272c40656156f2001620801f4b04d2e4818a2617f80026080612d001f0480640286a4006808004ff250c0c8010080109100f3fc800e,
  0xde228000c080005905ba408008020bf0002808043930004208060080016722032082660801cf90013348016080fde500016880080845665000188800408024c50ab4b0800208047cb00c7cc8004089453d000024800e0804fff00bdb8801e0802fdb007324801209ed68000a1c05fc00020800bf502aa10800c64a518001c080024100d5608080080585d000460818401ff98016e080188f0560c4813a02d418040608024430053f4801a090598002e77dfe4000e0d7710000a080844f0001ec80f8096b8c00120e51c8001c28cdd00006092a9a5000024801a03cd700036080490303388c804001af94002a0801625155c70806208003770127c4807e08008830291b0802e08003b908006170041dd0048080004f2d8b2c800609842970000188002080085f02fa9480a80adc240082080224b005e208342026cc400983fcdc4031c190014004a0807ced008920806c11f5e80064,
  0x807597008d9c80480800a7f01ad9c808408117a90001bc832c0800b8901c7e480d008004c714a75c8024060d44001429ea2c003c2a2d14002826df6c018208008050030e08060080015d0c33208048079d9000460803b3901293c811a080036d0203d0803c09352b700001880620802011000a04803a080007f0b9fa081928f3b2c001a081ae9d000ab8804c080e0f30001b0803208cfa40010080110b1725b48050142724001e0450b000de5759b401fc73d82c00500806d27001dec801c08003b342b46c81d008004bd1bf2fc81b4093aa1d00000c80b002cf3c005403cd9c000608083d70004e880100800d4f392538802c080135701c490805a0802861038f5c804c15bcc40080080029308002ef00f285000403e694002a028308003c0823fbf000150802c4a903800163e6fac00180d0284004e080002b080009da15081019a080085302f1a4801e080052f0904d082ce0802a83029d9c840e,
  0xc447e0019c12a54800440800f59005b60800c08010fd00a988800c085ca290000b080a06d2c300060079cb000365ec92c002603d658004e0803e3300127480602d782c00cc0ea25c000a1401f0012660996c0024088d75100005480200800be906f25c8018080dbf7000134808808098f50029f4812e08004ff1700008060597bc0000c080025102613882e2080175d002b1c8040080a331006ad4807808008dd4b1c8c80200801a3507537c813008001b701f08c80480800779098e2c8050080026901a2ac801c,
]

theorem S0 : RSFrame.seg 52065088000000 52065088997396 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110045140000011450511514411410510551555515555514514514414515514515555554504151554515414555555544555555055555514515455555555555555555515555551555555555555554555554555555555514555515555554515555555555555555555555555555555555554551515555555514555555555555515555554555515551555515555555555555555515555515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555515515555555555554555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065087991808 0x0 D0 7575 = true := by decide +kernel

theorem F : RSFrame.finOK 52065088000000 52065089000000 52065088997396 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110045140000011450511514411410510551555515555514514514414515514515555554504151554515414555555544555555055555514515455555555555555555515555551555555555555554555554555555555514555515555554515555555555555555555555555555555555554551515555555514555555555555515555554555515551555515555555555555555515555515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555515515555555555554555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065088 * 1000000 ≤ n → n < 52065089 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065088000000 52065087991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065088 <= b) (hhi : b < 52065089) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065088 52065089 RSData.cov b hb hlo hhi
