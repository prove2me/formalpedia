-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999955
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:19:45.924586+00:00
-- url     : https://prove2.me/submissions/40e178b6-8f51-4860-8edb-38fe75a68b83

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999955. Every even n in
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
  0x81297f003dc8808607fd6c00420800b290017a880064cf4cc001801ee14001e08002b308ccb0800408003b31e9ac8807e78ceac00ea2ab478002608036590007e4804e60911000163afd7c00301aa89400140806fb500034480961075d000dc17f5c800360800e716d4ae480960267c002ae667724021c08823310000ac810808004cf0d5d34802808000591d8b9c8002150fc8002e080063d01728c804e0800d8100387080025f7314000c08017cb17ae8c805a171b8000160800241080043f0069fd00300804d41000fe4803c0238bc000608005bf0445b0805c0877a8003c180740004846e730001208e2eb3000014808226554800120801391396cfc802a080020902a3f0801e5a59c4000c0800f59060a748066080d94f00729080322a1e5c00400804fdb00077480a2c58758001e650964000e0d2ef0005808006531cf8c094a4,
  0x81c4ec00061239000002083f41b0003bc80240800de5005ef480420808c0b005350801c08002f50493f880ce3445dc007e080013d0746608040080071f0020a0805c08002810f3f9880220805d05000b1c80360808fc900b0e8800208072c7003584812c61333401c20800c910067e8836408007615d09f0802a0800599004344803008005290659c480423b2c08003608020ff00fda4801a3e11e800a6ad486400781942a4008c0213f400401005840036037f98000e03928c000608085d50006708060080006d3f6c10804244d2fc004e08002ef086590806a0e463c0104088622d000044801c01be1c001a0821b0f000d18808e080034729976c803606c5a0003218f4cc0082083681b0000488056080016f056a0480c0080070905773c81420f844803da0812d25004024804632e21800180811f6f0004f880620825d4001c06fe64000c08000612760fc8006,
  0x5e268002a0800b571d1c74804e080076d020e18808208009770688bc80ea08011ef05cc70813e080058f01970480a2072d50001a08036ad006be4800c0819d65000de480b40814d7100050c800602efd0000a01c08c00143bd934000c080568d000e74804e090f6f1000020800c08aaab3000028807001c06800800862ba3000028823e0800a932521ec819408e094b000034803ccdc54c002a0800aa90188a8801c03774000b4080ec51001b1880c20800d3f0c091480dc080682d0006848026080078d037ff0803c0801c09005708805e09359d10000248036082f2450003f080ba026454002608001370944908046082b2a9000054803e080016f00d20880460800841005f04800e05194000ba2484bc00c419044c01c40502dc02da080016700b2f8812808094800060801625000e6c800408001a308001cd00e6ad00662b20780030c9d908001e11a144000222b48800640800c6d1990b08072,
  0xba0cc006204fca80010080aa47000588807e0800083080008b01bb35000209ebe801141a80f000060831e9b00028c802808004eb037d7c80060800355006f1880a80805c33013c98801806f67800425e8e64000c0802c2300210c801e7c83f0003c08002a53f8748803c08000890857a080300806b05006c00800c080e61500304880303041b800240de3c0001eaac94c003808029d700e344801c08002950852fc803c0802335011bec801a3dded0001008001910d7cd080127eec34003608002330800427027901000c08209290006788042080442901aa5480720802443001f8080ba59004c000e08094630001d080100800935010b30800805ca40000409272fb0000188026112f9c001c7c2dbc0036611dd8003c54471001ec08302ef0005588240080001d0afde881200800f6703f9d88050080220f05f30880160800eef001d4c803e0d3eb0005808000350800061bd2f41000e0318340006,
  0x802a250098f8803c0814e61000460803c08ce79b000028805408016bd0da9008030080016f01e3a0803008008c3037b4080b408005a7005cf8800a0805b19000924801809d6ec00180800d4f004b9c804a03b530000a080031d024dbc80aa0851977000058804608017b900cd4480240811f8d000114801e12895800aa0e186c016201d0c0020e0865299000054801e0800f5909e23880d208004c7005004817c03e8fc01f8080bac100070c800a05fb080062081a08d00008c800408011e700ecdc802c7c7f9c000452bb64004e080b443000780807a0800b65056ac48010085e90d0001448002b3fee8002204247400560807faf0002f88004c0f090001a0801727001e14805a1efc580004080023b006480806208005cf0426ec81b63419300390084c457000110814a069d540046080fd31000ed08078080df13000360801e0800e8f0054e4804e08005d1086bc8805408032ed051de080380ec1d0000a,
  0x800d55011dd08046080c42d00183c8048080051b0044ac800e19b0e8002210003f102b4dc802408005fb0d1cdc800e12523000180286a0000c08004ff008468808a02f8f4004670fbd801d6116e7c000c7ff30c005e0f26880144083c9490002a0801a08015490a4b1c810e33f8500064acef78001433fa6002c2059814007e080620900b220801247d60c01a001a02400280804c0f000ad480260742a000100843267000240809807fdf0001614c2bc0008080ed3700035c807202b730007e080005903db1c803407115400427003f800062b2f0c007e080035b019c80804408118a30003f880b801e468028808625b5000258802c8e2be000420801e2b00931c800a12004800da0800d1f00309480700800d13425a5480c00374f4003e1d055800d226167c004204213000b8080006508000c52206e10164,
  0x803c170108b0801c062f88001a03e37400cc0801e8f006ddc809087fb74006a3984a8002c0805cbf000f4080341c4f28015c08019a90046e0819a080020b0210f4835803bcdc000c7a5314000c0886c4b0000cc803205eef8001608086ef0005f4805408107a5000bdc801e0808ee7000a688032098ebd500001c801e08a57e100005880420832d9b000344804c0800133cfe34c803e08fb6e3000020801208002f9042694800cc89f4400240802795046f4c81e002ad7c0006046c1000824d8bfc00140c4e7c300000480040781ec002408001f3080020b01466500d87c6f1400624269a0007802e2b0006608029e9005b548258093331b000014832e1179a8006208244d30004b4800c06bb3c00040806f530150248018080082147934c800c08012cd0bbd34801201b5b80066080230908e3a4807803d8cc005402aaa400f0660a5c004808016f9005ab48062,
  0x8000b5abd164831801f9d4017408004635807f480260814fe7000470801208001a505a1048004080240500840c8086057a780060738338009408001990b14b0827203c964002e2b9dd000542b7b980006026754004e2892c00044759d88004e0801d6305d48480060802d1d02a4f080120810321000304804e080079f003f70802234dd3c00060801613018d808014080004304adf88030080122b007a9880240a98b000ae7d17e400181c9a14006c02a634000c080260503cea480340801a03006444809008104bf00303c80de080006b0e4390820608009e3001fdc802e08004a305c74880360273b40036024c9000080f21200040080017508001c9050e21037e0992f1f00000c815631bca8000e085ebd900010c807e04fba00018098e100064080006708001b10a1f290044080021d00eb60802e287d6c0006033ca8000e6558ac003c0d3b04002a,
  0x1c22c000c040c0402a03066f4004608010af00e02882cc6b6cb0004c083a9af0000d880900802e37069c48802aa2993c003205758000b201d274002a09922800980800a4902c408800c348680006008a5c0000a081cdc300012c80500822b4d000424807c48a95c0068d077f400e208000a308000c70ec881004a080b46b00019481f8b67bcc00120800e3b42e528800a08031c7011db4806e7e1a0800960b979400c0080657100f004802425a1dc000a080017f0af9e0804a080b9ad001714801008000c7019e0c800208134c3000988805e54cbc4005692e3c0001690a4dc004e08001c90099488062080332b08179480342e368c005408006f100cbc4804a08003d1009cd08060080d343000df080240800e2f001388800404f68000a8080148d015690806e085c9cf0000a481001b9954002c081ce9d00019480100802a55001b54803e080338305a4608046,
  0x801f99001bb8804e082635f0006ac800a08240cd00013880e4080001f08000e31a8831001e0800e1d00c95480120800a21019d10805c08004430ebe88803a0800305080042500af5d003602c2c80044733cf0003a080044f1628f480f20800bcf1023b8800a08000590c3f3c80020806c2b00e5a08034a84bd80032a7e1cc00040801cf300089480320817549000358802432b7e0000408eb78001e148c74002c04693c00dc0801d5d000e94806608008230ae18080da08005ad03b0e4800a02fa4801825aa2dc01ec01b27400d208024c500066881020df1b4008208016d9015510800c37c4b8001e08000a7b66b748044083b0db00036480100c4fec00120816249001e9080b616e92c004e4b767800b40803653001be080280460b000262e2c6400223dd7c000065b764c002a0806d0d018ae0806c28426800b408009ef181aa0801e19001400720802011001b00804a,
  0x80052901a954800a0808c1d000288801e080013701b4bc80560503b00010080044f0fd2f08032080067900f44c8078070b5c00341f7e1400261894a80084080050b004540800a0c71c4004803e934004462d1ac00ac08069e50031a4807218cd08002a20349c02464be59801aa01dbec0318080127900120c801408005ab00cb848012080193300206880160800eed0095c480023e061800306078b8008408000350800061546a3100161f1acc003c294f9c00080800f4700c7848006080013707c750801008127070003908006080286700111c803e09308800fc0813969000430807c08090fd008fb8803802c648004608000130ed8ac80361dfc7000b00801433001c108004834be80074080003b2219008030799ea0012c0801de100405881ba9d9a3400ce081dc4b0000c8823407739000400800853dd16f08014081e66100027880d6080040f0046ec807a,
  0x349164001e0802bf9026ee080440a60b8001e7273c4005208a5c2f0000a8809c080052f00d8c0800208000e30151e48034080161903426c804409e6b0b00001480161a556000143af7f800700b5458009c0800923052da080184ea410000e0354340090080330700923c81ae081814f000378803c0802329001260800608005f300f8c4801808021af00b55c80420801c1909a9e0801408001010c46b8804252693c00060800e6b001d388052036ce4008a0808e91000a5080e00ec930009c0da90800be080224f004b3c805406a8b40008c4ca5400246b792c00dc277a640056092db8003a0800bcb6bd18c800c3de72c001a8f7488000a96ffb40012080f8a10001208024040bd8006e09592c009408060850292bc834a77bc400330080036d09db2080ea08032f3000f9480100800dc7088af4802a02c418003e100c4c0018,
  0x8006d3006cac806604d450001208000470e331480041c23b4002c08db0c00460801e49079f8080320cff14000a080119b2fce08805a0800e6b0013d480f2080032b01f8b0808409fc3800120803853009d6c800c01a80c000c12f6a401440806f4d00e59481060800355061f8083180800b99038970803008011810017708026034a5400840ba20c006436ccfc023a0804d270005a08008080010f00fdf08018080146b003e20802a0801a4d1b8d44800434b5c400960800dab006af8801e080132d2d1764802c080082701068480240800e1d001ce480040805f65000c3c808c08123190038ec8016081b6710001b08062080560f0004548006080006510e9e0806070f96000960802f050541c48310080006d073ac4801833eebc007405edec002e184fe0000e0d8fac00900800a3104852480d20ff9400238080100f350bb0802c2e0f48001ec18ea400be0800a130084c08012,
  0x8088210010748024080451101809c80085e18540022080042d676608802a0ebfd400241a1fe400a2080039703d758805c6c505000a01fa970010e0800eb9033e3481d40803e1101d7fc844c01a1f4003c424bd400126b5288001e080033700ce548030064994000c0801b2311f044801e04a768000c080096b0cf6b0804208008296cbaac808808021490295bc801e297600000e0cfee400220a49a0003c0fded80012416e14001e08004cd1b29e88026080a6250013ac80660800a990140f0809a08013df0082bc803c0802ff500081c8014778a9c008203d0380024023af000e60801ec7005f14800c5618d401486834540414051c6c001e0800c83008b68803c08001eb080023300b4c1003808190090023f08094535488009283671c001201fc60001c08005ab012408803613df040032080017f0db24880600791a8001e,
  0x3c32c000460fba9c0074080050b031534811813cee4022208020e30a39088372046be4009281d750000c0810c9f0001b8803c0800709047a40801c080028106cbb8800e084c45d000214800a080696b0002888008024608000c0e95d000160da76c00563439d800580800bcb002448800c02067000149f1f7800400ba7f8004a72a5bc000605e3e8007281f464002a080080500a190803a080094d009fcc804a084347d0003c8822e01a50401e0080460300274c805e08082450005d080b0080079d002ad0808403ba08003c07b0b0000c0335f8005e082cd6d000ad480ce0800151017aa0803a08023530050f4802a08000e342f31880c6a2cb7c00604e78e4001e6bd5d000740805281014e18801c076290002a1e28a400600802c2f003174800803332c004608017a50018c080320803cc7000ebc80161a44b00036,
  0x8009a90022f881dc03ca700018080d021000b20807c7fd9e8006608007db19e32480440d5c5c00d0021e1c0066024228022e05193c00a801a1840086081c03d0002f0801263b384005ac8a8980046029d240020040d5c00301e3e44002a029038002a0c1daaf000004802e0800199008b3880cc08008a5024b10805607f454004e27708800d602b73402640803bf500104480180801807000a748020152c8c000c0803497001184800a034f380150080110b00b5c881080800a9702d94880f2327dac008a08069c5010370802e08003df0d42a480680804bb50018a4802a080103f0076d0800628b6940018029fbc00e208000d308001eb0b4e1100c608006834cecfc803608004450054a880060d7f1c00780802cb7001a94802cb2a98c0042090f80011e080422f001974801a08000290dd77080520800329011a848030103e840026,
  0x8098b10004d4803e149ea0003a6c411c000201ea5800720b9180b00000480180d5c7c001e0805d5b017d98803a080a3ff00acbc802c2cf49400305bec7400241755ec000c0945141000014804808009850030ec804206b3f8005405fa10003c080c92f000148804e080296900698c80526308b8007e080002b2b797c803c17f5bc0032080026b006500818a08008594fd8d481fa0800d21001d18809c03a54000e208006c5002724801e9153c000960ee5840062080050b003b30800c367a68004808007612298c8801c0e78100098420ac001ea06f024006e08035c3006b50803adc2864004448885400163982080008174d8800540800269069d90800c0c57b8001c0801ec70062a0802a081e7c003c6034a4001a080119b004a60800a080e32900038480180800dab0018b48042a43238005008001af0283e88058,
  0x33544006c08018c7016d6c800a550e4800120628a4008a08010030ed60080240800d8502dc188036206bd400180833ff5000594809c082b8dd000534800c080098950b7ac8018021c24004a080815f0002d8800ca1ca70003009b012b00001080700802ee70031b08014080f5210030e88054080217300512080c40806b2300322880260810bf500022c81da0801949101168846608492400660800517036240800e08001c101e07c800a08095cf0094b08030080092f001cb080aa113ef400100865b1300009c802a0800c77001608808c0999d0000412c0d8002c0fc130004008006d3636f308012a04e5c00020800223178af8802a0352fc001e0284a80004080187d0215d083121433dc000e08001670ffc10800c089f59b0000288052b0a63c00ec080061108006f10038fd000622dcf0003c05a9e8003a15e09400b04d774c00ac080222b004ca48126080862f00c66082e2,
  0x60e868003c07a5b000200840813000050803608705c00760aa2380110be4ea8020e0800c6d00c954807208218dd00013881b808016e50bf73880067cd24c001e08bb0d90000a080040802209000978801a0257ec001e0801279006248804e03907c00480800161040f4c80120877f450000b8801ec6c73c0010080024191a07c80060800d790011d0801e080036d46701c804803117c00c6072ee805ac042f00001e080038f06e82c802a0800515156ab08038295400002a080151f025564800c04934c00d008028970ec7e48014080179f018e6c8016c043e0018626cb8c00683d79540018313b4c00600801de100284c8024afa92c0010080006b4a0cf48020080ceed000e84801608010fd215400800821c7f0001e01d2b4001c080031d01746c806c026cc4008c02ac4401bc044ddc0102080009707f7b0823e03767401b8,
  0x80397d000a60804e0807ead0001f480640801a3519fcbc828e3349e00006080127300b9dc80080321ec003c1c4f14005a080005302fa2880840807d9f00b0908016991314009e03275802bc08007c9060bd08110041ab0011a936ff4001808021f10025f480180b6534003008000c501ca0c801c0ef7e4001e201498000608019ab003c9c804a0320d800fc1f36f0010208369df00007c80dc086dd950000e4800c0742d400263c601000220df1940044080001f080013909f1b5000a37965000086799c0000c02ab48005e0801433026f64805408313ed0001bc805408001854221cc800607a9d000187000e0000607abbc00ea08008690a3380801a081de190000c48034080f34008002575c00100800035adff4c800e080006d0ad438802e081bbb70009b4801a080007f0800683028bb900280801669014b68819408000e5029d20801c01fed80150,
  0x802fb3000b04806802396c007e1e20a8000a080334103aaac800c080fff10026c4800607e120012605cb1401320257d0014c962fa800a80801d690349288016080a4d1004fec806208009e300464880100267d8000e08001b7016ba4809607cd5000420672a4002e08007c3c909f0806e24d90c0046080023900a75881b8756c28006c23c960011a02d76c00460800b57198de080180808e75000930808c6941d8003006563800060802c9300159480fa080082703442880aa080079d2ab7bc801e0800a1f123ef8800a0803b9f000b3480321825f0003408001670103388018080a4f300037880180b7528003e080980500607c807c0805fb300027c801208001bb01611080260803ae500b48c806608525f500003880a0147018005a793f2c01b804ed3c02141afe2c0092081bc800700801b9d024198803c0560d0001208000b3ceb83c80b6,
  0xe288c00a207e7e800d0081b1c900046880320801e2f0fdf94800c2856f4000a0801ec50a453880664c2c6c0056080028d1debe08112204f9c015e6000002a5b510c0125afdfc0016141ff0000605469c0056025778009405be9000020800b110084ac802e080033b00b6d0804e08055ed006354806808104990004ac83f001d7a401d804f23c0014081d84b000574800c21290c0010080f53500021c801208002ab3908d080180f54c00030080001308003cb4277a100120aae2c0038087d32300007c801808000c103d7bc804808bc8c900008c803a0812ed100172880500800239080ab8807c177c00004814d63000f608006bbc3daac806808005b301c2a482443f156c0018080009708adbc8050081190b00028c80ccd3913c000608041f3001268832208017b315c1ec80aa08080ab0019a0801e0803cf101174c8046af87c8001408013f30048d0803c08001f300eb28800a,
  0xce11c003436867c00060803dbb0088b0807a08000590ccefc809008012b31099048012a31338000608049b5000614801e08008dd01ce70800462a648001a02b9f4006a08001751f008080a4080546b000f58814e08000b505cfac81209706bc02de099014d00002081e6088634500008c805e090e095000048802401e0f000442a84e80090080460900c928802e0803b39019ee4805c0b33bc008a037100002805e170000e08068d700c5a4804c080075150196c80240804fa500680480501830740006080061f003db8800a0800ce50070bc803208004cf0046f08040080018d15a41080f001da90001a0800925009ac48058021a1400060801b05073bc0801e08000e30acb9c806e084ef910000888226b447c4003008834c1000024805015af240088523d64000c0370140030081807d001c2c802a8d630003c008000ef23988080803edb80002a080010dca08dc8030,
  0x801bbf0c5038805e0a5121300000c803805b31c01f893eb2400640806dcd01f1ac8006123588001e02dbac003608dc90008408027e302b098808a0306b4003814cd94045436e8440150b1b3ac0020081359b0034e480400d095c001205ae28000808017e101ae78802208004e108007eb003c55001a111f7000180802e9700362080820f3ccc000e080083300da80801e422e640006080535d0275988004080015b080018509cc3100065bd8d40060080089f0040ec812608003fd0d0b48802c0800e570034c0809006afa00024080121d052b58805a082ae470000ac808e080db31003b8881442ba40001b209a4ec000c63ceb400f4642d2c006821b4bc034e2425f0001c0288d8000c083a1210002a0809e0800fe919d09c800a081574f0003f0801a462394011a0804a810026488034991d4000300802b690079e080540b54b8001a,
  0x80f72d00251080220802b310050ac807e081593b00021080080886e2d000040806a0800ae516eb64802a0816f1b00070880b602dacc0096046a80009607810c003a0ee020006208135c006a2a0a3800121b24cc00a2047e2000309f618000560800ed500435480460800b3f0088c880741998a000040b86f80018029aa8002a03ae9c009c02637c008c080036d3609d481204ce52403f62d213801b0080101f03d3b880f0080040702ee68801c5315a0000c4b53b8001e0bc5740062087c069000098800c08000e36636d0800408036e304d298805a86d93c00d40801565003854801c08051b90036cc800e897c38002a08084110005cc80880802f27013704802a080a0df00084080060801ec7001614802008045bb0018c480160802eeb001998801e084625900020480420802755052db8803e080300d008d04801c78e3dc002a08000b5022b00802c,
  0x80092b009db080aa0ab46c0046094a86300003080360ac761300000c80140804f750003bc810608002bd0a857080440800e5d0026c88016080275f003444800c038ed400b01d5e94002208033a105ca0080326d6b5c0042080e8bd001618807015ac98000208001cd00c89c802a080123134c66080100810d890003c081401d68c000120803ebf005894802e08000fb0234c0801e4a0d0c006023bf2c005c9956a40046080006b080010d4a3b81013e0800a7b0025bc80627b92c0025c8e558801920800727028a1c807208030fb008880829608017ff00bcd480181c342c00b40828dab0006bc803001db0c003a3a8f18003e36b404001003e7cc0036080058f0eb26080120800dd5002cc48002025b68000c0a26e000880800f4705ca30801e0cb8a400480650dc00245b9c8c0002037d480084083dbd10001108042080038f01f3f4845008069d300ba7480de,
  0x8032c900327480280801b9d0ed1ec83060305280050465fe800dc30a860039001c3800062080027757307c803a02b5480054080386f0011a0801aac572400180802fe7000c6480060800469267cd080180800de7004f008010051360011c10c148000a080058f105f24806808e35ed000044803c08001f71b8bfc80160823de50009608116080432700a6dc805208003b3006f908018080001d08002c5140d61002c08133f70025b8816e78d864002213582800380801fd3004888810804faf8006a08199cf00015c8060084a4400f881f124004204dde00024025d78034c0800745002f4080aa49bba400040802ac500ba84800e08e831500005880c00b6a880010080065b17ab8880300800e750060d8802c080046319d9908076080091d4db23c8026066248000408012b9131c1080960803469000984809c080002974ccf4805408002f90f4ee481040802af101f9fc800608199390009d08010,
  0x81ee57000108803e03b6b40028083098900030c80180877b1f00017480e6051b0000f408113950000d8850c0804a6b018100803a01d07c000e042530002808000bf6801608014ae77c8002e09f03df00000c8038cf6c4c004208116510005c880660823f770002d4802a3cc7b80046030bdc000e04d42000480257b0000c29594800240805633003f5080345b9b18001e1dbe9c00260800a21007f00807807061000064861040076081f98b00031880320c9c140046048b28033c08037a9000690833c080072708d648807204431c00260800d8b0a6748800c1891d0003009d67000180800185145e2080120bdd240052080013d00e3e880240f1ef0007208495af00027c8038035f5c00360800fe9041dd0802e080040906a55480200f99a4005a8560c000580800013332430800e03044c005aab8a400036,
  0x46c2a80008195d480054080009506821080120843a0b00016c800a01b97800021f3804003a0801bbf00d9e0803808018a7052e108064044fb8004208006532892b48038080abd70004c4803c080166904fde4805e3d3d4000300802f090028e080305368800012080003b3dfd1c802a08017331abff88036099e9f100000c80120806f610004f88186026f1c020a08122530004c88026080152900533c806008b3c4005208001b14c0ab8803c0800d870020d081860c015c00f2080047f1d78c081de084f8610000b4801807d3dc004446c484001e08043eb007bd080b4031aa80024047620000a95d2640002022448001811e85800420800577002c24801202ced0002202891400320f1d0800640802333021a80801a02a52400640800d1f1e087c8054081079900042c80d408760d5000094809431236c00f0080cd3100098481142ccea4001e,
  0x12ff60001a080036d0bf444800408014990013a4800608013eb024318803e06dd4400a808087c7003adc80640801aad13b9cc800608055670089b880607fa7d800da0802089010cc480f408014d50032f4832608002b308004fd011b3100a0080016f040590814a080058f193a9480d81ef084004a0801d41001768801808019a90145188042029ee40006080a7230004e8803a320e4400480809fc70004bc801ac209c0000c0800aed04925880482d0a88004c08043f1000780803e0cd65ab0000048048039784000602d208009408075a7000540800e0366f4001e080986f003a88801c0bc610000c080204700a6088014080e705002950802e08003f50278ac807408005f318c76c803604bec000a2080150b023f1485ee0807a9f003a6081b0080035b080059300e24100460804963000fb4801e096ac8001e08000590f0dd48002165ad800100817edb001fc8807e1b4d7c00540847da700008480062487d80030,
  0x80165504282c806a0269a0010a43fe0401800803d2100549480b801d6c4041c080ed3d0002bc80dc080c0d90038f48020080185502398480280804b0d00eab4808a080051700403880141b4ea000160800335011de480020a3190004005df30003808009fd01fdc0801208010bb05bf0c80060800cfb04477080280800b8901014080020800137080014b0441c5001c1cb4ec004a10f03000a2080037102030c805a0227a800040810321001890805a08168bb0001748036080012503bf70801a0806e8100039480040800f070ce37c808a0800b6f00348080ea08002413ca2fc84f202b2780176279f0400060b41900048083abcd0002c0808a040fc400a80807e61000934800c0801349078f8c801e080007108006850329d900160800a6f00345c80020804ce1038738801229b0dc00100810cd500051c804a08004430d74808082080010108001fd0188c5006c01c58400320800377025e4080400800b4703a8c080080863f00028,
  0x8002694ad964817284a548002608000f1080016f07d17d000a0918480012080ae230003b48092035ff0004003df50000c2a6408002c08005a70aad40801208c481d00005c801c46a514000e607bf800400819345000108806808000350839188010083fca10000d8803c08012b50025e080a4080100f16b8488006080122b02264c802848d674000e39bae00034080005908001f71bdb49009008385250002e8808c08000610ddf0080462e67ac00480804193015dec8122080439300d66086ea0800f0b002c9c80461b86400020081e5bd0001008016050f7c001808001390182dc801a369b30001c4fec18000208171f5000134803c08040db03632c801cbe269c00060800ed5004ed8808c08038e3013d2080102beb40003608158ad00234c801823d3e4003c08007790027fc80500805e2100cebc800c0840cbb000314809a0420c00006500f34001808001b7080048b01ad5500781afdfc0050,
  0x8026c90cb7b4800808003a9016c6c802e0836b2f000138802c0800c89171110802a0800481509dbc80222cf478008c0800bc33384808010131460004808062ff000930800c6e4198005a0a29e40008085b7ff0000ac807001d6ac001e08009490094f8806244cddc00580800283b17b3c803e08040df001f88817e24b4840060dcd6c40036175a40002c0628d80054080003b08000e33b944100480854919000070856e48684c00ec63a63c00040806c7300870c8024080033502e0a4808a0ac9f8000c7c7400000801cf9000229e364c00141cad8c00120455600028082e37b0000f0805002b57000181cf3c000060fc38c00160801b7f004338805a0810181002034804401d4ac00540824a9900032c807e080782b0014c88208080036d00598880ea28d694000e080058f0029088024ccad2000c4080002b0c0be8800c080071304adc08302,
  0x8007eb187e188164081b92b0005f081c00b3190016e388f14001429864c001e043190009a0aca4c003609df5000500419f00028080035b467a00802608000bf06ca8480301ee44400660813ab7000938803008d77e3000058803408003590b00408066080049300540c801e0800a930cccd883b408000a30183308014b9f078003606fa1c001e146f80004e6fd30c000a08f97000380c4a2000060455cc007c0d8d44004208120170004088090080d549000f1880200801387001e28800c061d20004272c29c002e080158f004c80806ec22f0c001008001bb23fba480da4492d0005a248e6c00100805d47000c3c8024085af850000b48062080085d003ad080240809851002498803c864d70004e0426a403b20806731008eb08410086d5490000b08028761ac0001a080b6ef00023c8004081bb510000e4800e03e798003a,
  0x80ccd1001894828208004070141a080a061ed2000621683a4002e080ce93004200803c08027c1003b2880744537a0009a0801993010044800263cc980054400ac0002e080223904806c8012085fe37000240808c0766a80024091a54d00002080dc080002508002d73a3579015065cef800660ebd7c00142bd3a400120bc890003a080276d01ce24802a080040f24ad8880540800595064e00801a08001df016ef4803a080078b0071b880200801eef0023c880820823ccf00029481880800cf100e9cc809c08002d7093dcc802e080177707a130821211d454004608017e90063c0800e3d33dc0042151820001808192830013f08054157748005808069d30004388032215a34011a080833500260081860f92e40060080062b4bbf74806a080037308008210052e1002c080326b00e69880404b019800a808185800124ebf340018147d2c0030080236b002094802a099990000c,
  0x2a84000360ca91401a4082de1b00090c804802385c000819e794002208004fd03ae78804e08f9d9d00003c80ae0800b510014d081da08871990000cc802c082159f000094803402dcb4004412d844000cb998ac0012661bf8001004dbf8002c0800ae7010880806c0802b990bf9c880c617d724010808043b5001394805a0c01d800fc76e5e002d008de7bd000040804008002ab00fcc0803c08000e91078c880540802a5f0008a080bc0807361000ed8809410e180000e08001cd08a3c4802e0801e4f020b08800c01cc50002a01ab2c000c0800827115c5c8018094470100000c8018080105101466480e4080004f1663a4823a080020b00b0b88036026c7c003c08016190091bc801a08020470313d0803c13454800122e8854003c0801db3007f34815a0801c4500fc48804a4137c400100702cc001e081799b0006d880244ce2d0006808023270b7a00804e,
  0x60b9c002a0800e4b0148c0805a09b48f700001480660800371076040800ab2eec4004808210b900041480441567ac00161000773004e78808a222a8c00629ef2f0001e01f1bc002a01be00004c0800d8b0042788024248d60001a03dd2400183b33a4002e0807b77018ba080260840199000124818a038700016a080078d52171c8024081683b0006f4823e08023dd0e983880c270c8ac00a6080094d002a18819a08006cd003bfc805e04c2780054080001d13b600801265eb540012067fc8002c080033b1729a0801e070ad4003a08001854a0d30806e08005990f896c81d447ea0c00ca080166d019668803001a268001808045770150a88050083d6a90000f880340bc10000c202dac40072080b4430028d8803008006b9753a78821490e5500056b34d4c0066021778000ab1df8c002c08219a70001b480fa079728003c,
  0x1492dc00160800a61018a38812008079a30019f880aa91a4bc01420800139484a40800c96e4a800d230dee4000c08020470321fc801e08004c1005c708062191d94004c08000b3709efc80060c3be800e404e1800062080060d00a49c805e080001f08000290ea00100140b5bc8003c0800b9b01e6a08006080de9d00157c80cc0801a7b00943c80ba090607f000028801608004d51cbfcc81dc7508d4000c9e5b740016080427d0127e0803e083632300004c83d8556e44000c08021f504633480280c63cc01220802a8b002788800408001190264c0801208001b76a5564800808000b5080014b01b4f5001e086c90001e08016250010cc8064080010708004c701e655004e080006d0800097025a71005a512f64000e081439f00322080161deb6c007e01a74801100803209001e9880a00803a670008b8816e047244001e08001014e7ec0806e122a4c0280550d7c020c08025ab003cbc805208011a1002028804a,
  0x81984f0006c48330081680d00010480160807f15004548804e080077984ab0c805c06a88c0028552bf40038080313900731c8064026e8c0024d1fae4004e3a6608000240da3400400e631c00020800ceb001bd080120800de5017b84804008046e501788c80d2c569b80038040b98001e1485a400040800e9b00588c8098080017568e9248060081352f000cbc808208007bb01d4c0808a0810c5b0000fc811008000ef00f53c839608063d90069e0801894f190007602ba34001e077628005c0800fef03fb90808e080326b0021cc8062080018501fb10806c4a9f4800720801615018eec803a08102f5000540806601b87c0080083aea90001948016080026503d908801e080118d002214c03608b9e000360801af3076b3c802a5a65a000b40800a6f06535880140802f4104fa3080a668883c003e03942803489204f80034080042d003690801a080095f0047a4806c,
  0x899478002a29163c000803cb2c01a8028ddc00180800edb01c0bc807e069a980026080038f03029c806c0803c0105adfc80301fe3bc0010080083371a30c8024362c34000e2ae3f00012084ec4700010c8070187c8c00aa0801795007a98814858e8e802ea0802cff0015dc820810000677646c4802c08086210009dc80580801f390131dc803e0800f430138a0809608d1e9700002c801c0203dc0014302b0400180808c6f0004b4801208000e5011ec0809408000fb0d3608801e0800d130ff6cc802042c004003008e005700001480e8032004006008d15c00a40800d8d001ffc8084085c80d00014c800a080025f080065b00631900301f4658005a080019901b0b48008028ba4013e0841a801440966ffd000020807e0804be50004048040082060f000234804e0802467007788802009b2b8002e08025bd0e70fc805a08020ab0ff978810808003cb2d6a98816e53b3140164,
  0x805ddd00d4a0802071caa0008ac5a35c004034bb04000808006f70dd324805206a278001204fefc001808190f700105c8062080892d000340801608005b33b4fb48176ad663801ba080015b1c7c94816a0803e110003e080521e591c0030080300d0139a48032080d5370002c8802a080975b006f8c800a0804b590051f0808c1498e800820803fcd017ed480300801ddb00c0cc821208013ed0dc790803a0811fff00012c801e08008e10029408018080b11100111080260805dc100799c804e2c12f80018039ae80012081671100014c802808016e50047c4800c16c32c0044197b24008a0801d23002cb080342b31b800120859aad00003c803c100000d0800011845f1d011c17a2fc005a080b04b004ea0845cd4807800520800a490019d480ce8370c801260c700400520800527209ef880928bbc44004e08098290014488016081fb5f000ce4801217cc8800060801cf3001e0c8042,
  0x1cf40400380800d2d0406dc800a0c67500020080d1bd0003108046080103f02133c803e080235103ed08802e05166c00a427fbec02f8080e8e1001f14802608080bd0022b8804605daa40038102184006608000c708002510757610064086a8ef000078808406cc9000b008003594eb6b0803608576b90000348006082f03b000568806a03185400d809ac2c0002aaa250006a080277700d26c8020080025f01994c801c080d279000264807e0802ecd000828804e08000c5064a7c8002080011b080015d1d66990004080007108002dd02f341000e72ee84002e084319f0000488020130628012a0807a2300357c807e0800161020868817641ae6c0372080610900f9388066096af400640802c5703558c80385c6144014e0b776801380eff2800060800fd1012cb4801404dfe40018080063d23e0b4807c08006f105daec8072080078d056b98801a03bf440040118404001408018b3003acc802e,
  0x5559cc005a6a8198002608243d700050c80240800a810baf1480280801b8300180c800e023638004e08187d90006f4804624fae000200800fd30052a0801608317c500006c801ed1320800062b07dc003c080041b6af3ec802015b704006a08026350007e0805a0edce4002002cefc0048a3246400760800e711eb31080a4a5a868011e13545c007a0800c2f0bcb48801608004d502f96480184cc374000c153984001484182c01260800653002e708102080156b0248a4808e080033d28b7b0840a07d5c4002408003477e419c80100cecac009e09fef8000c0800ffb2289e0800a0509c4005a026fe80018080078b062418805a08006bb0035c4802c0801127005804804008001b105853c807e4de62002a214363c0034080080f04ccec801a08080d7003700801c13b678000e080700f00101c8030080006d17d7fc801e620a70005e,
  0x8024fb000f8080182c6990002a080477d002b9c802e08062650005a080c8082d8db000050808220e7340134080128f07b3bc804c081e6fd00195c81160811ddd0000e080341f2d0800260806a870101d482460804e530111e0803c0813f3f0003388040080017f02b3f8800627cda4002c1747cc00401333a4009e08192b30002f8800c26b3f0004217200c008201c758002a08b1f0500003c800e5dfc98006a08034c90015cc808609dc58013c080012559d8a082300818283000140803a080b66300044480ea100000d0800025545689402406321000a284815401560800e5d0480c0805c0b080c3000008804e309d34000a080ba0d00aae8807a0802f4b00615480302b553c003a1763d0002614273c0028080016701e00c810a08007739974e0802808003770addf08044315d4800ca0fb0dc001a08001cd0143c0810e084d61d0001048412142c800066080005902d0e4803c,
  0x802f09081370810e0810b130022048178080df690016448152d98340002208006470045b480c008000890800359045295009e0c6040000c15b31800dc4145700030080015108001a3056011001ad617ac0046080a0fd00a8f08038a874e0001808059ed003a3080fad88694002c087d9c0186133bf80118c0a3f8004e08000bf0320dc802608014b10043408028080f0a300015080060800b4700351c805a1a50b0001a1ca26403220800c2515f618807a178d3c006a0843a690004b0800e25171c0024088e5af000064805408028130077d4803a08001af02721081a60bacbc001c08034bb04d67c801a080ebc1003ec8800c08000bf09286080364881c400a0080038f0a2144803808002a556c0fc803c08002651f95dc8040224f9400620800e4b001148800637fad4011e027c000150080018585c6e0807201dc1c00c608003554655d080020800dfd0032e480240801d7100283c8012,
  0xee138009408000e3025b008020080102b001040803003922000f60bfaec001003d6440012080011b05fdf08020080771d001bd080a2080060798bccc801c080148d00434480b6080094f2eb0b882d05a17c8005208000bf37ec0c802c0800c2f69a324804c0812b3f000684800e73472800ca052b8400020f922000160800b1509026480c23dfb10000c01bd7800640b1030002a092abb300000c80122af828005c0ab260000a0800133080016f089c9500440a0e901000014802225ae8000120ffeac030c29a9240080080050304504c801c0804483002e74803c06d26c0122080254f000710804808001a3d159c081d8089d30700003080200863fe5000070804c10e078014c9766a000ee08000a701e8ac803608000b308008e101b31900140328d0002401fec8003008030a90180b8806018204800401278d8002a0800b3f2f7c548030080143b0040148092,
  0x932850002408001cd06d36880ea03ea3c004e08015c50037c8808a08002e30e51f480c2080005902aa00800a0808e7900051c81d60802b3f02eb40805858f2f0007208016e1000ffc800601de2000660800061038ba4808a08075b9001a40800269cebc00120800b99002468800c08017a501f5808378080011b019ff080120fbb4c00fc27246400340800f7f003b948006082461d0003008036080055106ba54800c080033d080042501151500e4852e1c001208000a30d593080449298d800960800fd155ecbc81c2514cb8018c08006b90098c0802208017cb1656cc802408008834bd7f48078045804002c080018d020d7c8010ad73e400060813e010003c080900800199119b20808c080059908005a7004a99001e05449400281f2864005a086c1ed000048820c08013df001670807c09082800060827e99000084812e2a6bb000040b81e8001a08003fb2f6084811a08758dd0000e0808208008bf002ab480da,
  0x803941073f448060080214905b11c801408009552dcc4c800c37dd1c003a080fa6d000258800e2e900c008812e6ac00a80801613022cbc80c210d6d803ac225a2002f4023aa8002408000df19a070800e08006a301f4548028082f903000264801a0ef4b000240802e97000b688046080064d009c548050080046303a8f480120801675000a88804208097d30006c48012084b277000250803c080006b0bde388066dc68dc007e08000890712f080480800815167000802a0800b0302c834801208001610630c8802e080033b005e2c806608050b70178e0801e0804f3f038964809e4b0da8015a06915c00060322f801700b02a8025809250dd000038800410000610549f0800802af8000281210b000120802b4b000c2480840801bd10015cc803208004cf070ee0818608b31c00c60802267112f4880ea2db434005807b8f400140a230550000148028080b21f004ac48008080340f0032fc80d6,
  0x80aaab000288802a08438f100003c800c0c49ec001269c288005441493000320801ca30cb91480281aa63c0054081fff30001ec802c07f66c0070020ab40014061c54000a045960001801a0d0003604f49400c608011150233e880d40800fa3004f30806c16dc0800e4b42c5000a61ff2cc002c083614004c08259e70000cc8018094f4bb00000c805401e024001e0808119000c6080060804f63003ccc8096080186701960884ac080092507fb10801e08016e50223dc8018083ac40016080d259000618800c080044500c96080560801ee300478480fc14b4b400400800257080052f00dbb50056080002b5abd1080340814bf3000318800608004550041c4804a0800923020258801c16aa300018080058f104220801e0be7c4000884d4bc00660759f800c4025f800020024640002e01c37400660801f1b0009d880140803551002b708022,
  0x801387002c1080da0619240040080565d000f6c80440353a403a208004bd02a67080400814dcb00039080441ad748000a0afac4003008013810013ec805a0d21e0003008008f5130500835cc1d878001008098b9001398808c05279000224ec87c00067f3bc000c80cda90003c0804a8f0012388012088212d0000c48136080119b4d5c0880440800061080033b11dbe100f00800577b5694080ee08015412ff43c80d4036664002a1a1118005a3e94c4005808002f5004d1c805a08001259e679080260291640010089482900009c804e6cbb08004e08005510239c480a40819cff00027480420d6e2000b4a1b91800d2080fd6d0004248078603ac40052080207d01c440800801c430000a07a634000c276eac00c00801c091b3da4805005fd2c00305ce79c051028f15c007e080dded004f7880041ec060001e08005e70176f4801e,
  0x1a814000e08000650ed340803c0800cb300153880300800fd301d3f8803008002f93e1d88808e06ccb4002c04c9cc00280801639036684801a1e9bf0004808000e302ae0080fa07abec002a022ff8002c080005321e020803c03a438007e5c831c0010601bfc033e18d850001c6750a80002d989c4005236cb10000202ce1c001008001d304c98c809697d2e001f40801d3900147880a003a458008008010fd03a258809a084bd13000054807e08001af020c58801a0804ed1000ebc80120609100028080353b001ce0805008019c71ef38080d20c8d4400c60802f7d000910808a080644300dccc801008028bb00531c809c08005bf02af6c80a808069170002f48048080a243000bf48098023c24002a08003cb071180808ab9f85400300810c79000334800add8c68003609d3e9d00000c800e0530f000168b7874001208003a900b4608048,
  0x81143d000384800e08011f500e9f080060803703002fbc801eb43728000c0269900016d2b2bc00060802af100502880680804f2d0113488010080759700142880680244e80012080006780213c802e0800949004728806e19907c019213fc1802080799c801e2080061100343481b60801aab11b95880b8080074f03b4788008081c47700185880240800c95001490802802dde0007873b930003c08003b3003c48802a081ff6f00029480180802b6d007b9c804408052b1014cfc8088080178d02ebcc802002f74c000a1fabf8002a0b5adc001a080276d0e908080400804ac501cb00809208008db00da2480060802cb3012a3080180800329080040700ae21000408017d50014888050085c53700018880f00801607023af880dc0801d09000c6085fc04d6f8001c45447000300809bb70004b0803c0800f0d0ed468807209bf1c00360800ddb68a8b880601232880006080033b33282c8002211888002e,
  0x2e37fc0012080467b0398c8803a0807d5900a3a4802c0800955407c4480060229f0000cc3f0c800a0421d28000c809ac000440856cbd0002088138164a98005208005fb02c5bc8030081ab9f00009c8012080008b08001f31573e1003c047fb800846148e0013e080ce9900297c81760801c13005218813c0b43c001100801139170fe0804c0804d270079f880020834a0b0002e480040801813035a3c803c083043300005480184f26fc002c082a979000074801208122ad0027888004089894d00003081220811471003b8c804e170bf001928dc0ec0022024b88002002802800a858c7c8000c080011b3fa8e081d8039b1000e470ba980066700e24014008012790036f48024bbb0dc00880a3c70700000c801808000b31a0ed480020c73d0007c080264b0fa03880080800bf50203d8803a6ef33400620807d390001f0802a08006070029cc83462f54d000a2,
  0x640dc00ca486ee802b81eb14800ea08001390800515017a6d01380800e714299b4802c03d8bc001e081cb2500100080180800829040810800c08052db009cf88030054a5800240802033007ff0802e08001154550dc8032081a2c90006508114492758005e6f98f401b202cde8009003c2c800520636240008081641b0001ac803a1a5a4000140802c87001888801866b348007c08001df08003a100873100c85ec9600006ab8494000a080032905b1408018080008902d3f080240803ebd00055880180800f250654a8805c0805d5500a1e080d20b0cfc008e0800a4971c760804433ee8800184348a800040c2be0004a08574d300004481c0080003b08000650d580500f00800d2d39fd8c828895dc3c00383c5d64000a080365900b7d8805a02760c022a08032b300061080240800e3b00e0a8804c0a7a3000a428a4c800d009be6800302302f8003e,
  0x8332ad0001bc801a08001bb020170810e080246701070c805a08001b757832080300800a7f341f008016080015b00d5fc802a059280000808270710002308028080098900b5e0804407d5e800ba080b9f900223c813e034bf800ac189ff00062081188100016c80662215c0002808413e1000450802408007db028a2880480230e80030298e480018132588001210d8a4007a4aad7000360800a7b07db3c80160803a1f00e088808a05102400500800a31009d64801e080219711fa288010080063d00bc28802485c50000800802851000e0080520800373057d148318080040900b3f480084d36cc001208136250001d88024930b3000a80817eff0007a0802408009f70043d8819c080123703f660808a0809bcb0024fc8002501ba80012af754c0040341c4c001208000470d20008020028540006c080016742c1d8802adc5d540088081ecf7000b348084aa62d40050,
  0x8002e30543e4808c19765c001e0800089ad4260800a24e94c002a1b21a800480803a5100f048812208005cf17ba5c80049b80bc00d206a968002c080009d055a20806a6859a4001806a8cc006208000c7071db8801e3e9cfc01b02bbf7c0486084dafb000190801633e574005608337b5000698801699ac14001208909a10000a8807408001a300a7e080fa04ea2c009601d7000024098328003075da88005a0802345095c1c800e030ff8004e1d42b4011809bd840068085370b00004c801e0a7e1000280e31600030415b00009e080029304f9ac8004080075500dfbc82ca08017f5003e88802a0807bfd001194800e4e6e080006064b2c0022022428000e0494ec000a080ed07005298806008216b900013880ba080a37b000ec4803008000c7080064902c245005a08000ad08001851b67b1033e9e3f9c00720801c2b0016708016,
  0x8dc2880024080008912d770800208009f7001c6c802a080944500032880400800ac1003768800605016c004e1f82700078bc97c0033c080a0f1003d6881d608007736b5904803a08011c502b218806608001a500d32c819a08a6880102080202d017fb48052c8910000480801c090080d0800208137510005e480182072ec000a0801a69000c18800e0800281080060d00736d000a0342a8006e080058f0052fc805a0801273005c4880060801ec503284c802a083c0590000c8809408088fd002460800e33e42c004602c1180006084c52b0002348018090cb4006eb8d060001c08004fd22b52880aa01c4e4002a49b5c0024008579290001c081da0814ea30026bc801e08001cd0800295056ed100700b6070001e087f54100002480cc2c6994001e052560000e0a988c004c080453100c30c800e028670001612246c0078180da4003008010a5006b64800c08004ff24b85c8024,
  0x801459252c5080a644046c006808001cf08002650262ad04681c661c00301305c4001e0801d89004588800c0800a61039770801c0800ab500b38880180997380026080018d00db5c803a080183b0fa398812208001af012494802a04a2f000520577a40036080af2b000ea080184512900030080149f007e90800c081caa500085880140800a390106708082080001d08000c53d81a500e60800be903ddc0806a080a3c7000174802408001f311a69c8044046d2c0012066d7800460815bed000294801207efa800c80a9598b00000880100bd078001e08003133338dc806e025780007608002d7074b2c81b8d5075402be0abf3bb0000088022080082100bb74801a08000c108001150c8471000a08d1635000024801a08025730e6618807808008f9005618802a0813cbb0002ec80160817267000108822a21fd3c0004080732b01a094803e082d96d000260803606772c008e08005170a7c8880440d1270003607328c0016,
  0x800679005820801e080009502ff948014c8fa1400305427bc00640801d1b006dbc800208003e5074db080764a0fac002c55b59c00700a2da40018080116f0b2e54803e08024bb072c4080460805e270021fc800c0803a4b02f99480060b7990006815b5c0003c08005fb00bc78802e02adec002078260c005835dc2400a402e454003a0804adb02094080a201cc2c002608008e9005a508072081c73b00087480d8051914031815f1b40174080213515b79481c21a3200000a03f5c4001808039bf01572c805a09ade8000c0803c6b06a5908018100002b379440808c080082900536880820800d8d3e823c80085d265c00340d4d9c000e080027708002bd013fd10070035bb0001e225bdc0026080060d112238801608075a1008c648012084a60b00037880060856dc700018c8074080a0db001b948030082865d00052c8082080582b000600800c08006cd0093a8820c,
  0x801f97000df8803208024c001e080a207003058802e0edfcc003e08020c3000910802208bbff900002480240810d53001194805c66e1ac00d00899f4002a96fa380026066b840030080118100218c81560800b570017c0830a08000d30290dc8006082b7ad000ae0842e63f6bc003603efc8000408000e908000fb2e04710002081c94f0009a4804602034000180818af3001470803c08008bd00409880380bfb48006a16452c0014080009d08000b52b26f5000408003c701f5e480120802195003f00801e080155f0a4cc48002080015d11d1c0806c0800df3008d88800608f0cef000044802e080064d7c4580803833d15000169e5af4005c42513400a60801af31a0d60802a15422400b6040d20000a0a1c5f300000c803610dfa0001404c25800dc03fcc0008c79f9d8000c080014b08001fd03e0310084c4f8e805080800a1f0017e8807abe2fdc00300855bf10001548082,
  0x6b883800100e20980252081834100018c802038ea3c0064080025162c8d480b60800f0000c703e28010e082e3f90000c48010080042d38a1bc807a0968f801e001c718009c520ed000c4080017b013b48806c0800d0f1535d0808401e828001a14cc74004605110800aa0819c93000dfc800a08109e70001e0805408005ad1e1548806c0800fa1017820804457d52800a0080e1ad00043880da0807973000694802e0801f75001c3880560806e3b00391c80e4082f54007e0800c3100c368804c08000e933a68080300806227008ee080782d74100054080e171002598801a8508bc002e083c6610000a88026043e94001c080109301377c80480800c25017b44801a0806727001430808456cd6800641c12e0013a100a6c0040080262700105c8114087489100005480e0080eb401320801f7b00946080a00806b5f02142080b46ecc58003608058550194948162,
  0xb46fc00326cbda0000a04fa340014071594003a08001370743d0816a08002a111f6ec80825702e800a440b530019c5479c800444c8f50000c080630d009178800c3aefe00012093a89100001480a83b9c840408080586d002ef4805808008f5045ec4800c4b9dbc003c49cb54000e081237f003a40801808e224100007080640800a63091878810e090d7a3000024801808021b50034ec800c03db5400360b1f1800560800463051ea480100800e71005d0c800c08014b700212480a8081fc4900083480500800c9508a05c813e09006800360907c400d0081202b00030c803c08d1da900003c805c0801e0100388c81ecb855a4023808052db0002dc8030bcdc84001e3025c800080805c0f00ecf880820800185009714801a0541c000223d199400cc02f25c003c0f7a4c0092080e23d000548803c080010d01339080480d87c0006c,
  0x834cfd0003d8802c08002c50184008006081e1ed000314802208009f7045ff08078080074f043d40804a09427c00824852f80258069a3803de09d8e400a8083c8f900003c8030080092f0616a4802431971c0072090de000500803df3000440806605440c00ae0805419003578802e15a5540032080ab11003868800c409c40001008002d7006de08068033ad000060805bfd0019c48010089d9c001451d43c0018080118d18bd6480060965c000120c0587d000004806c0801c4b0009c48028100000bdbd0bc8032158dd000544dcd8801840822b670002a0835403f6a800089346180030033ab800660800397c3937c8024125c6c0018021484000621ce18005a8e90ac00b8080982f000b94803c0800b4703e99480140b436400162d766802ae08008dd2f42d48094080597b010df4800c080bd8f00021c801208016c300b6888042,
  0x8080030002d88006079ec4004c42bea4002c080153d00f6dc82f40f60f4003a0801d7b003780801808009710324f080d4080013d00c51880040800e75333120805ca6bd780004084960001e09535b30000248086021f58000c08007f7b5658080400800f293630008014036c980012080208900086c8034237aec003c080071f8061548014080043fbcff54802408b76ad00008c8052080ca010054c0804e0805cbf017dcc804e0e42b800480353b8006e080017b010fcc8142881a4800f208472db0000448018b10494016e0a2fc39000008827002a568015a082e62d0000cc800608000ef0800805016d29002007862800d22360b4006a20d210003811ba60004c5eb16800180a47480008081a8090011988058080a2470001688008501cb80052498cfc0018bb188c000608000e32d8688800e01e89c006c068f3c008201e510000c,
  0x2b980003c0800851004c688066087f82b000024802614dd90001e08001070243c4800a0800be10041a0800c0800d8b0e5b1880301dfda800260766b4005218b4d8001e0b5cd4003e0802eeb003f808076d8a734000e106568002e94094400863d3b7000060804b49002594803a4a6c10010a5bb21400dc0ab81c026a0800293128490802608f702500001480660a61505000008809c0aca20004c18550800740800067991ba0800405a0d8008c0485000010082235b00096080e411665800cc19d8800204080096b001f08800e0801c27003454802a178628005408dcee3000020801e1043e400400800dbd008db480382b60cc007e080037700e878807c0800347ca7ac080560800b472d479c80304121ec005218237000d207eda4004a08014d50f5d6881bc384760012a08003d7080050b0043bd0030054e0400aa,
  0x80092f00341c8294084cf2b00008c81b6080bd8b0002c88024662620001c486348003208044a100199c804c080854f00033c80381316ec00040814d85000aa4801a030040007e0c15ac0130080023b240d4480120800049c486c0804208032cb000504802458d814009607c3c8001808001c14d8a5880680800c2502fb78800a0802c0f002fc480ba0801c2d005f40800c0772680068ca28c800244e1330015618d34c00580800e7d007ddc800e112b88000a8e215c004e080094d072258801201d40c00080704fc000645a6b8004608190670000e4805005a48401440800251055bbc8034080006108001a504167d002a0800943025248801e080011b432abc80441a2d54003ad0080000680d05100030043df000fc08006fb0452c88538080b54b0037388024080336b0011a0804a71917c004008006a1002b7480800383240022b69a480024,
  0x8001b1057d28804808007794bac488076113b2c01860801d6305c850804408043bd017378800c08005db0cb4d08034081066d0002b8807e08d774004808004a9009a74804a77db38002e08021f1005604804408028d509562480241c264c001e08072d900062080420804c9301160c803c0800c9d0410b4801c0804d0f00e6048020027ca4004608034130529e080140820c8f0002f8810e08005e76bcf2480a0080009520736c80c2024c88000a0806b1100059480500d372401120802c590180c08252080059305273480080de5bc003a0806d0d00040880140803a51000a90814205625c013808021dd0009fc802018dd2c003c083fb7b00004c8012050fe0003008001df080026500f8c10046080ac4f00684c809e02af28007e08001f30327dc804e1354600016080a0df008a3c801405cd7c004e0c4a30000608017d500401c80180800151036e9c801c0874f350001a48018274efc00904eb7240098,
  0x7ad2b800300800c9d00cd9884ac01f4c0004243780400367dde90003c08001913c38d8807008001d3075eb8807a059b4c000a0805f27000750803234d0d4003c0814aad000ee480520527700032167e240024083bbcf0004c4802a0805ebb002230800a8a67ec007a04f7a80030080aac500a5e8800c08006ad084b30800a08001fd01b57c8080080051702b81c811e08001c901c56080b408008cb0113e8800c0805a0d017ca080147702180022080328d000a7480300803f0b03f95481fa08001d30085608040257fa0001a0801733002aa4801008007c30030e480060800d8528d70080140800ec30432388048080120d1b15b8803a080bd9d001464807808070ff01368c80ea080010f0b4db0835a080036d00a05c800808018b3008854800a0803e7701c188800e080010dd289b4800a0282d8003808032c9004cb88072165f740010080024100675c8018035ed4002637dc9800060803bad00f9ac802a,
  0x1e23cc01d8020544000e080099b012d28807208020c3001dcc80a60802527001e4880ce023bcc00160838f4d000720800c0802f45014448802c080025122a95080180374c00094080089b02668880682fe148001c4d2b3000120814b7b000294803608370b1000600808a874b8403e4555bac0006324e58001e08124cf00048c80080800b9900d5a48028080016f1047b480140804339003d8480341a52e4001405500c000608053ab004a388084970fd0004208480f10000948090080112d0088dc80f008004551ef94480fc1c0b8c00120800883026a10808a0803cd10210d4800404b3cc002601be0800820800119080059500e70d001e0800745036528820697fdec00341c6fa400020801a3f02ab30804e111874005851c3cc003c6590dc0008080184300190c803408000ad0f468c8066102468002a614c4c004208002870192308050080792501a090807c,
  0x80056503f260805215fc84000e522b60001e080b76d004244806a0800101080017f036c9100300846c9f0001b08002080122b0c718c800a082c05700007880620b6e0c0004ce4234002a1bef28001e08001b701c17c801a0867a8100011880721560ac0018091fe400520800757018c9080080801c4f06454082be080055701a5048384081170d0000dc805a03e378004866bde8007e0c90df5000004802a1ccbb8001c080011b03135080680925a0000a0855b050000e480244565ac00601fc8b4001208117a9000120811608002093df964807208f45cb00001080101448d000181f800000440802d7103d40880580800053080010d17aa99005c08005092af890802e08000ef085dac80901f17e401740e207403c60800283080057700ee21005c0801f51006db8803041250800120800f5b0015348048080006b037eec810c55b69c00180807ce5005e8c80120851fbf000078803e0687d40024,
  0x43d7c004817ea1c004e08479570000a880aa74335c0010080cd3d00156c807208000890800119024751007408007c3002d68827a080004f171c6c800c05ca6c00b63921100028080010f08002ef07b18100080800905032c30801c21e2c800060801b9d10da3c80620800dbd2a2828810e12dccc002a08003d11643f8835a74abd400060806dc1009c988010dd6e0800240800ffb0103b0803c080003ba06d888008080193100825880280801d3502c32880180806e3b00d848808408ab7850000c0801e2e2144000802068c000a11cb2000fc080028308002dd009af9002c20911000406b5d7000dac99d8401865cedb0004817f240001c2cb1b800626604ac000c0803c4302aea48066082fe3f000220801c0806f83002d7880de042ffc0020080193300351482ca2416a8006a40ff440072080696b0002a08006081cf9100014480a80800cb5338fdc807808010870016a4801a,
  0x85e387000178800a082362d0002048002080700f000320801c0802e85000ee880b00dc77801c008007db00b6b88078080289700a548803808383b700006880540800cfb03c040805a08012bf01f6048084503474003a0802be7053f10800c5e2d68001ad44284001e080152b006d88803a0800ac1c0b0f4803c11e32c001e08007eb54b760805c05408800dc035f7000a89242a0003202f9fc00ac45351c0266087c2a300005880760803c710004bc808a08083d5000438803c1a4960001403c848003a537e64007e08000b32eb588800614a3fc006c0800af3008844806608152030007f8800c0804b77009cc0801e221634002408025810212948018acf7f400740800a13001d6c807008000670384b480120805c75004b6080367333bc002a08020fb0752a0804201ea1400320658d800b40e5330000c08001fd0800209010b6900b408013690088f0802a08b858900001c8004,
  0x8000a7021a50803e0800d011e0304800a5845e00012080387d00060c801e222d800008080142f030e30807c5a904800300800f6b18b9e8800808002934256f8806c08a297f000070802801d160013808026b3032af081940802e0d029708824a2770a400148f5e44003a08001fd1cea3880501620580142080007f04a2a480c808000e9080023b11f51d00160800a750214388002021e240018afe34c00280802cad000684802c08642d300014c8016032bb000060801ddb03b844809808369c10001e480340801085002f04813402f0240024080026511af5c800408003df08005fb0082a500261dbd98008402c48001c0080299b0591008066080bcb700543c808424432c004a075fe8000a04398c000c0800a85023c9480500800a6300c81480ee43f2f0001e060eac0038081f98b00083c8060493cfc001208657410000e08088080016f04dbb082de05e424005e491fb800b0,
  0x8029d7001a28800808009a90111e8804601a70c003e10f970002a0802add00d43c80a608000f106a3b081700229d00022021c54007a2f4db8000a08945d700002480ba0800a8b0026708030039c30002c061388002a08d6dc001c080357b00194480d8390804001804ec9c00980801cb506394480180800e2153a184802e4d51d0001202622c0032c2c578001c08002b30199b0800e0800185080049d020bb500460461e8006201fe94006a08003cb0250b0808c3ef9f8029a08041f3000b44802e08017bf0242e8804e029eec001e0eecb0028414a14800961dce34000a79d3e8000808000b308004d502357900480802e5b001c7880164f8b7c008004307c003c080060d11a98c800a0822bd9000090801e08011f5008c1c801203a6b0003203d1e400c608006113cb2408108c055f0003a0800d2101d6dc803c0802813002d3c802a,
  0xa940c0036075f38001c0885c0001e08002ef01623c805a63009000da080010f2ce6248016080015d08001d30a8bd100300803bcb01db50821c080002b14575880ae089a8400a40803b39002264801e0800df30080a8800c0800ffd033fe0801259087c007c10035c003e08012710017788040080065503b6588056080dbad0032fc80222fc2f8022a1faeac01560801ea11062b8819e08032d10020fc800a040cf8008c079210000a08070f900186c800c0800d130785dc808422c224002a62a348001e02bcec0062080492b000e08803408009f7335a0080c2080279b044c44814e0800ae70034e0807a0edc040006080024b0c8d20803c080007f020968808a4124bc005208039bf0211b0800297a29c000c3e50c4002208004c70ca6b080b40c73980018081fed10005b880d2080008303cb6481ec08016750027b4807e08003a901f2c0813804e150006e0a29640046,
  0x592f4000408001c900eb2c80328f5c48005e08000b50217d480d425b55c0078080153d056054835a08001bb0dc720805e080d01500200480480849343000084802412780c0078080100f09cfcc80842fc9dc003e08001eb080020900fec9001c082579b000060801408b058001c022ec0000e01d92c0028222bac002c3ce67400dc080011908571c8098226834004e0805921010eb8802e080aa8d00264c80b008009f5022e34800a8656c800487a9f58002a214fec0060081013b0001a4825a2b187000e2452c1c001a08052eb00b7f8807e08000bfb917fc810201e518002e1006a400180803067003114801408072cb002464802402e69c00221803d8003c0805567000de080020921bc003a13cc080014081d131000f8080460591fc03da0800115080019902bf4100a6086c77900003c8018dd0a84005616a82800360801f750029fc8024,
  0x80bb3d0001388098080ac61001018823a0440d401a2080007f157680815809db7ed000010801c08002bd01ba08800c0800a61020880803e0871dc0012269960006605b15c001008031ff09c9b4805c080403f0007c4801c080010d08005770204cd00261476f8001616353c00848d0fe400020811827000880801c08001510e8bd8803c0800c77055470801e1dc9c4005010b0f4000a44dd2000380e6590002e03fec4005028d84c00220a7f7000420800161071cac80ec080292100148c80b8283e8403ce249f3802266ccc54008408008e1bccc94800801dee4000a0814741000330808608000e302872c803a08007db044070804803dbc000924b2a4c00729d0a9800300801a870059d8802808002832ee8e880180800b29002268807e918624002008013931b52e4805208049370015a8800e08008058503648042c34c4800120807f630059cc8030,
  0x8003b937a89c800a08bc0f30000488096b02f8c004e0800985269490805008c0f000160a172dd00000c805683336800d8ba9b98006a031ca4006608058a9003ca8802408001a51c2f60800e46c034000a08022e504995080620819bb500008c800c0811e150022b4802e0802195020d48802c0800a7f00cf20801c2de08800bc042fb0025cd6def801e207e65c039408004194caf04806c082b6af000624805a088f2fd0000c080680800b1111c95080480807741000220803c08147bf0007e880062ec46c00180803b81004294802e080007f200fd080360800ddb034464801e08bfca100001880180809cf1006558800268144c000c0800a750016848028021edc0006080263b00120080480800449b2de5080480828b5500012080d20800445012204802408006c500786c80660800301008c2880bc2561500054032a9800340383a00236175ffc009a0806fd7000600800839ee7000c4,
  0x83c30000c080061700830880600884a4f000028812a08000e503b424801a080749b0012d0802e52c59c01020801dc5029bb0800e086ce4001208000e908002a10617b1005a08000710800133028ec500ac46b54c000608047bf00058880d40800f7f0327d0801c1a9e68004208000b508f9dc803608109f7000138802a08010393666cc804801d7840030080e2af007314804e08000475c431880723df6d4008a9cced0000c01ce78007e40629c00380802c35000e1480600361dc00040804e4f000d7480124fc5c000143a553800ac100000b08000c5269341003c0800ed50a85b88050026de8002e080f077000e4c800e080006d259b508010024630002a141384000608002d70fa77080200802a0100127080043b13d8003c080007f633e70801e1dde94023407e06c00ec7c3e5c03c408019b5004974814003f1fc0066080e35f000460800c8a1e580006082b3030003948018,
  0x80aa830009648046080130d0c41a080240e0aa8003807eaa8003c03fe50002e08004a970ea2c800c09bef1500000c800608036bb0009908018aa17800012533d24001e0d8360004e0802f4d000a2c800c5f65a4000e080aa350004308004080009702f4d880480803023008e08800e080103f020584806a5f50c800a20256bc061808727c0006089d40b000018801e08092d7003ec48038082328d00010c80420929cdf000028801208040a900052c802208a8dfd000090806616a13c001eb13fd801260805eb700b2ec802c08008f9003cac80784e3ae4007e913f58000c01cc000036080c2ff000274801c08057af0026f4801e691920003825a3b0006aae783c00500acb7c002e080ded10001e0806e08bf15f000014801e0800503005078803006c038000c08016af12c910803c08d928000a08039410444e4806803e1a400725fcd700450,
  0x38a7ac000406513c00300800a3923de4c8014060d0c00164c3680005001b860001207accc002e080842500516080184f467000328b83f400a6080004715378080c00800cb3009600803608012b90dec0c805a0800133080019902b0e1031216b53400b6342c10001e12da7404300801f010058ec8042080188f008070802c0800e8713d52880580800dc700208880260391ac00040802513001104800e0874c83000068800c09ede000660800c5f002014802a080c019005480801e0808acd002a2c807c0800c250150848024080163302a36c8032078d6000040802c170638288002029c84000c054aac00a0059514001aa95428026e24ee7400121473a8005408018d100f12080d42fc728019804ea7802d0080a05b005b2881026f1f94008210003d103dc20804808004690bded08002080992900028c801c27c0e4000808000b308006cd02e1bd000c,
  0x522cc003c0800fa103a59c802408000c12a117c8002080040700929080520800f59057b1c809e08351eb0000508028080028707a3a0802608107ab003ca4801e0800049049b68801602f364003008045410050c4802c0802a6d02657c81b6080b281006428813008001d3080044f007c0903848c982000f00e748000bc082554d000358806409fcc0003808a1d00022afb4d40006040980003e082387b0000dc800a080a1ab000690806622092c001a0c0730006a7775c4002608084af001d30800a08000b3015654805c08274c70001ac8042058e800012154b8c0078325bbc0034080050306ea3c80c2080028d00808085f4082bcb500023880160b769c006821cc6400b808023d5002c7c802c140b1c00700802ce1005994803c0806c3100c384807e0800653016080806c0800e1d00f378800cb3a33000080802d9d001280801810b290003a080080f0b93ac8018276c240038,
  0x2cd1c002808026ad0167c480020802af1002368804c9f2100002a135f2400aa08009257c107880223ba084037a1ffb20004672cf3c00080aa6ec0006080f0670001a880160800713014d84804ed5fe70007408000b501590882860d497c004e7c59600020080065505ae6080f00800409006e00800a576e1c002a0801c3d0a5a6880260803c970046b4801c877674000c0800eef002f1c8020080032b012f4c804c04ab74000c02aa44000c6a8534006008002516aca64803802c00c008a023a70001208008ad0037b4800c88d0d400302771bc00d682eac8030cc00450019a080120d04b2ec81fe01df2001c008007cf0c6c60800808006850076708012080337f02902480040801b2500132c8014798bd4004e08015371050e0804802b370001208bdeb700001480120254f8002a9d27f4004608000ad08000b3025f09002a,
  0x805789000424803a0801e1300bbb0816a0805c1d00085c80220800cb900a1e8801e0800bcf32d0e480260804a03000d308070080055711f2508026083adad0000f4808e0803cc700d7e8809008000e90102a8805402b680000c094608001a08002e701142c80520800565017cd08080080067f66bc508066080115f0014d481680814ed50022e481860805bc900038880e22b043400060804bbb0006d880600c3168002612877c003408b7f40014036e8400640e784c0002722530002801c8600048432e100006215cdc0072080074b0470a0809e096572500002c80300236a4005408d76c009408001f7027cb4808c521cec00c008024a101850c82921c4c58001a08002391fba7c8036083712d000128802e426a7400066a91d0004208004e1008cdc800e08412a90001f080822a945c00b0098bfc015603cb0000160612fc001e01d4780056,
  0x83e2190002588194080062b13d6f081a40454d801482487a80042080392f00aa34817609f728020a01c5ec00360803ba70006c88006081a9a70000a4804c0805f5700c60c80320e326000040f3078001208009491139ac801e08118ed003b28802414d5d0003e080023b07e96480be0b97a80012080017b1457ac80020800101027790800a08c7e4004a027548006a1f13dc00f808cbaef00007c80ca08026c902cd308104080089b001b0881f8080159b0016788256583d640042a4bc380002960794008e028ea800480800283043ea8809c08000b507080080304f49a0003c062bc80032080f0d30008b4800a0832500024043398001208011ef09d4ac80620800bfb002f80803608080ff007c8480a608007613f2d4880443d88c0004c08001a50104b8802c0804a570202908040080015b0156908056080b735000a948010080127d0030248056080ae8f000938805a,
  0xa2c04010c08035ef017274802608002ef00c3a080180805c51000ef0800a0a11b40042080374f0007f8800c98f4c000266ae8d4000408072f50011348030080009d15780c801e0926f7d000030804e0800e5d086844801e05d4f80012080822500b06480840800cf705cf1c802630fb8000469d5d44002002c95c001206b1b000040bf4480024080a7650002408014301298005e02d8c40092082c7b9000148805e2a387c01c48d5f240346080281b0168188078242448006208033a100e27c803c07072401c20dd3380036d08c64001c031a3400080226dc00580c2ae4000e080124105e0588064658530000c08003c716cab880180dbc78001e0836bc9000204809c0803d210171cc801a917a80004e6d2484000608006f1010988802839c5580006080d9450006548020439d84007608009f7732210803c,
  0x835dad0000c080126fc62400620807b3b004c5880365179dc00160802a55001740803008096cb002be0802a2a5fdc000e051490000c0800493114ba8800a2500bc004408bc66b00002c800a0801f0d000888801443390000222edba4009e0802aeb02ff80802a0800d3d68230480f0080089b06b294800606c4c0006608002f508472481c608002e70157c885640800035080007f0afb6100622c29fc001001a0dc00560804d05000490803a4f9bb4003e0800f0d00dea0805804a4f000080801c2d000fa080184fb95000240800161100d38800c2b69300012202c0400640ad7b40002080acaf0027a080d00800d5549764080080804f85007f1080480800a6702f4e0801c1025b800840801cb7017520804e1a73840068134d6402a008015f70059e481c80800df3028d8480046ddc34001408550cf00012480220800ae701c9b0810e08002b3080038b00c3fd004a08000a7602f8082be,
  0x3db964001e08ed2000161de584000e0801ae3000b9880280800347004ba8809e08005290249a4804e080254b022d30801e08012c100107c803a0303c00038dc7dd00060080015d1046908064cd7328001208b9f71000024800208000fb7cdda0803408000b5080021d1b364900500812acd00015880244c32100108600440027c0bc978044408000291c4e4080040801ec5000888800625c86c0096080013d08003c702490100260800209080024b018f45002802df84004a080007108f5d0802a01e0ec00182f48e400106b985c0012030fd800240827587000240803c080101f0057488042080c77300114c801210d3a000120801b83023a3c80080817f5100228480901d3f84004208005bf02c248802e10b0b4001e08009c72115f080540b16a800020800269080035b01e58d00161d128800060802eb1004fd48060148d3402060803631009080801c381eb800720800e87000fcc8012,
  0x15e2f400040816cc700167480060892b8d0000488050276b4800060832989000194818c080661d00c27481ea080792b0002d0800c08007139c38888006080214f03fbf48054036e4c00120807c370001e0803e080172300127480280800d131a781c801a031b2000ac0fb298005c1c65d0001e1e1754001026c964005a080015b06ed008006080cff7003dd48008080a355000184809408007cf03537c809801a63c017e080018d04827080260805093008aec80163257280042088eb9100003c801e12ed7800a40807ef1000a10808868c400004a1273cc000a9b49780026080fb4002e0800551084330800e0808fb3000f2c800608014cb1488f8802e46b12c006008000973f348c84e60aaa60006075792000320eaac400a8c7237c0018632a44002a028588005e0808acb002acc80fc0a521c01380800d8d0072848062080010f080018d1cbec10012,
  0x9e884001c08ff01d0000548006080056500a38080064e04d4003808005f300319c805421c07400220802273001698803e0a1edc001c02fafc004a14579000b20800133031c2c80540800089c2697c80060802ddf017e088036080222b08eb6c80721f39f8008c080a805003d10806a01f134035c10fb2c01000800935005f64800e08000650cb288801c0801f9d08b410803c0815e03000138801203af5c006608002dd0c7ab88014080640300ede0802aabd69400046660540068064cfc00160b9058005a0800115016dac8030080871d000f24800204979000420800065080056503c2e5003a08007cd95a0788056dbe92c008a01a308001c08000f1040380801408fa980084a2b1d000ba0807e2b00311c80040312b4006e080033506d658802e08000651128fc8014080e52500301c80de02e3d8005e091b0c003808003c70cecfc837e1bb3b000ea,
  0x8127a900132080320802b6d0216bc800608003010800335015b31000a05add4001e080024b04a6a0805010000834e7a0080460b4fb4000c080041900c21c80e6069d100490022fb00008a06ba0001004c440004228bedc009808001df08004cd012c75006c214fe401848a08ac0018036a1400aacf566800a24af624001c0801e71001a34802008009d900248c80541c6ebc00888641d4002c2ce61c000a02ce38000648981c001e0807a0f00030080303c0ae0001e0800ce3047a6c8038047c24002a08068570003208046080005306956481d413b72c007e1ea1d0006008013490037508002363f2c004e11deb0008e331fec003e121f280378080e95f0009b8801220c63c000409f3a5900000c8014080041b080071f006c1d0040043fd4003e089738004012b1a8000808000470dc05881aa1000047d1927c81c8,
  0x63404002e08009350b3940802c082bde900071880ac080002912d41080080db080042a0224c4002a080230b0017e880140804219009010803008029a7000dd080360830e5100043c802803c7a4001208000b3080025f16cbf1018e9bc8ac001e0800dd33bcc188090b9c43800160e7eac0008088036f0000448024879e44000605c858003a0809ba100069c80923168500024080012501bf6880220800c0b0131948006080bdef00181880260804d95000674806608003cb18d06081f21653f4007836eef4001603ed60008a10b3840012080038f0c7b78802a0811ca70001ec8096080059556d888829a0869a5700014481be083537b00006880a602eb6c002a0802c5900f28880380803ab704434880660805dc10100cc800a080078b007b488066080025f7d697c8006057f90000203005c0004080029303e8d480540801cc90330fc801acb2388003608000e90296b480343f663c00ea,
  0x8003711c8f48803c0818f2500012080481628d00068080281b0025c080040921780086889bbc002e094650001a080080f03698c80040800f4d0023ac8002080019101171080189f73a000583532b0006e9d58740046080e46d00079880aa21a4fc001e09e2c530000088066083672b00073c804008000e9261da480c20807b1d0007d881fc4011900036080170f0c5e5c807208005bf0a4ca0854c08001fd3646088050080285d099008805408001b1d3f64080a0be5180002009f7400016080064d06603c80021093d0000a0800233d594bc802c0801f75000d9c80060222e80072027e240004080c1e700339c805008087dd0005548010967c2c001a2966c800120c3b9c0016083f41b0003a88038024608001663140400f6086fb2700012080aa9f4ccc002a274d68001e08012df00fe9c808208ccdcd00007880a20bc7cc0020748054006c,
  0x7a376c0044020144003608079730056d8807608000c71e2bd4800c026184014c0800a491487cc836608054490003a080040800985070998808c080051b31d140802a0c17b4000408658e10001d480060804f7b0053e8807808065a10004388018080058f006c188018029e980036081dab300024c80b608002ab00cc50801864ac0000c0041c8000760a131c00600800e27008c4c80622290100034080a5fb0016c8804e080151f23f78480f2074cf800061bd3ac000acad4d800e6080078d0105a4802a04ec58031c0803cdd01785080900800293080b5080b673592c0012705a00002818dd100020a19e300006043c2400840c6d2bb000004801c5d11dc000c07d2a4022402ee8c0106080de190005e8803808006cd080074b002339000608047a5001424800a08094a50008288050080028100698880401529b800181000017a5a818804408000610c0e90801c,
  0x8021e9003c608098755090024a07b96c01760800907008fb0804279df9c00040c3eac0018080061f00696c814c0802ba901ee74815c086b69900005c8010300f6c0012080023b40fb60807408002b3070d08804008007519f6a38809601fa3400ce0801f7b006fd0818c08007f7043118800408000471b3570800e275174004ca0b4d4001805ffac000c08001bb041a54804208017f5130dd080303010500140080034705c110808e3927540020080f93b001f0c8066080c7070004b880ba080f38f000dac8124081c39100141c80120800853041a7880660801acf00150c8378046f8c004e17cf100006021a14001a1c4350001208cf8d500001c800c03cf8c0066080af5d006c68801e0800bdd2d38bc8010139404003208059450232d8802801ae08002408002dd58f17081b208032b70330dc80960339e0006610f2ac000401baec00140800049080031d08c72d01b4,
  0x80008b08003b3035869000c0def9000080815db1001b80807c08001b700c408806edd89b4001c0801ec5057e4c80e4326d9c001232662800060802b1300932480420800c9d005c5880203366b8004e08053ff00f08c80c6080109d004a308174067f48034816e38800be12ecc4003008000bf68f9948054080d7cb001d04804e080a3a900e268800e0800b4700151c80280c621c0014080283f000a24806a07adf0001e0a0794003e029878020408086d1000490805e08584ab0002f48006080a64b00118880060342fc008c0805fe700a22c80122794c000945d5c28002c31b3400010080004f06ebe0800c06904800122921c400120800bdd0480c0800c0232f80018036eb8003809f7b8001808012b500e8e880d6080007f123114804a897778001c08007ed2f29208050392ec0000a4a1a14000e0378b0003a0804e35002f7c801e,
  0x801ead004bc080ba089205300002480a410bc34001c0802e6f00963c802c080402100041c803608997f10000f8800a0734f40078080013902889c800608035bd002a4880240a63b000de08000bf08003c701608d00080803ad500f154800408331f90000e4803806e30c01680989e6500001481cc0800377071cdc803c0800805033c848012080023900de1880864dd73400240801b65002aec802204c410002008ef9c3000010801e08004490800581006f1d004c90ff9c001408014210806ec81f209975a90000108072081d53900010c80e208003556ee4b880182cc058005a080106900123c800208086b3000220801c0803d850005b8800c080011b0e8d70803cb4f0a800420801af306318c80183957cc035c08323590000ac8276387800001c1d4f1800080802669004bc8800c0805ea50250a080482109b0006008e3e0d000050800a0917940084080d91b000534801201fd10001216aa0c000684a920009c,
  0x1d7fa800506c7c780010080258d002b38801e0800287243ad48038080193302c6b48036080016700d0d08010155c70005c03e3f8031e080364d01249480dc12f4440320085b1390000dc80ca0829d77000450803e08016d302f20480060800a5714e7688028080018502d528802c080399500538080401f11000018080119b053910801408002a103b938800604ca14004c0802a6d06b5d481200979cad00000c8062080032b09dd0080ca0814bb70004bc801435bc9c001c78030c001e080008b02b2f0801e08064490120848012050bb0007a08004b1008aac801c084017100008480181e8bbc004e0832e310008e880500801feb02618880ae3abf34002208022e10008588002080121f0079cc8234bc89240244097f8c003211236000100ffb40001e08006850a94ac800202848000120800119057904804608004eb2cf3d0803c12f40800b6084ef3100004c814a080e22b00267881cc,
  0x1a9b740024080094d09e244802408000610800071027aed401261498800320800083085e1480be080ea19000408810e7341e4007a071c7800cc08002ef85e0e0800a03a74c004e11d1b000c60800dcd0102fc802a08005e700baf0800808014d501e14081ec93b348001e0373cc001e0800971a1add0802a08a55bf00002c804003ddf40150080266501fc448012a87e18005c48e560001002aa800030100003d31836080060d385400320804739000a90804c27571801740818181001290808c0802e970145d8802a12676400ae08053e9001eb88028081240700031880546d347001ce0807f4b0068f480a8708ffc01dc08012c103e8c4801808001cd016214804e09fb0000520fe52c005c0804061007f9c802208008e101b420808609d1bc000c08089b30005a48054027d9c00180802173068e948076082399f000438801805302800440d6b40004c,
  0xb09a80034b6b20000860804fdb00bdd480b276b21000e4084a521000078819a51458c031608029e9063ee8801e0a91dc000e080048b00407080240802b13028168800c0428300010a431f000240800337668e688032080013d04eddc80769965b80014080baf100067080100f435000685daf6000068b4ca400d60bbc6800f005233801f4080042d00fce080060803611000af4806079619c001c0c462c0056080a3310096d080549677a8002e3fcfcc00ba053cb8002cbd0160003c056e18003602000c00160466b000a808261df000180802008002dd0614c0808208001bb080020b0292bd004e080003504eea081f4cdec88002e028ca400500ca7dd900000480fc081b8bf0004c480122d41e000e208090e9000894804a080177b0065f8819cb602b000a208005a7586cd4801408015830f07548082080063d458e208042,
  0x80006103ca98801408001cf0800269058ba100ac08d0d87000078803c08003df03c4b0838608008c300731c80fa08005ab1e6cf0805c3a1c98004e0209840042080d3690003f880040705f0003e01d4ec001e08023dd00f5388004080019129b1d0803286a014007008024fb072024804e04a370002012061000160800a13445e9c800808016e10505dc803c01a75c00580439bc0078080050301f26c80c80846e8b000464813c2c424c001a7592c0000a09612c008a08051c1001938801408015d70114d08016400c2c004402224c002a083326f000938810c08005950108f081100802b6900073081a80840bf70002a080360800e1d0035c4822808003a1016134800208032f9008320804e08046c700e63c80360801b3b0672b880300826fe9000748801e0534ec004c01b20400243a4f4c004a0801bd90604e880b808037d500fa38803c0800a9701fda080f202c75c007808002a500938c8072,
  0x9ef94c007401a51c009c08000df08001670151e500d6080161303ce40800e080184d0009dc82f808be83b00006c800690e478001e0802a4f00cdbc801ace8bc800908a3cc8007c447c6000022aacc4003a0802263002ad8800c080030119aaf0804a89752c005808000e5010fbc807e0800409080089b00423100e008008a5034bd080e8081b1790000c080ea18dca4004241cef8003c0829af5000150800e02681c000c0800455015f7c80a210d468001c080777100fb408086100004326a5bc803609fe31700000881b4d95a2001a00801511000fa080d2087753700010481b679f8d000521c75140068080470f00592c801e624b60001c084e8ab0000488006083008300075c803808011a7004634803674834000100804e0500246080083edfd00088100000b23100080540801b5901bf7880780997f800ba0800de503cb9481940800bf50374b4805a08021f1015488804c0804285005b80803c,
  0x8a989c006a08797ab0000788036a7256c0030ccad64000c09eea40036602bc800560800ae703ffdc8036dccca0004646f7ac001a7c0ca00004080038f557808800e020b940010b5233c00320a6b1dd00000880040801669000bd0800c081e2bd0004f8808a0800c5f0062f4801e08006f1014b0880a21224b4006e16571800400800551075bb880de2d26ac04fe080040755419080c00800e170b9af0806632a9cc006008004ff054b0480681c08ac0048080c4b7001754805402165c000425c014002008074390011d480420800059611c50801e043f1c0054080050342b48c808a130468001e11323400243f8adc005a081daa3000d608004047328001208027af04ddb4803e50d8d8001e027ea4002e08002335fd12081b2081d2c1000cd48096080135704d4d0818c1aa718005e0800dbd3cba3c80306ce97c00a8,
  0xa8eb80050344bb8004608006b96c297c80140801a3f000e2c801c080716301c9ec807e08004a301e4808032080006b05dd648052080742d0025f880360804dcf0074dc800e6dbe5000040800047161838803e079a9c002408038e101c8a4801e853c480064080107323dde0806e0800565026c8c81ec977fec033c080049d2ed54c82702808c40022069cf000840255a8001e451adc00b47a5224003608012730023e8800e6925fc001608000b508007c3017251000c080024102ffb8801a080017b384e6c800c061e04008a08015bb006c38800a0fadc4006008003cb73c3bc80ae08000539d3038801808100970030a8800ca34e80001a27685c003ad69878000c0800119050dc0802c047698001008005950d21688054548520000e34ce140054080044908004cf00efbd003c080033d080041b00b0150166417288017c080360500262082881c14b00228080086900bcc08072,
  0x53c580026080995300019480c0080319f000cf4804608023030515108008081f33f000b80801c040c68002602b724000a08000f1021888800c8bc95000a4a073980004080201b02e98081260388a4000208005b30be6108036080193101dc8c8018080d5df00245c807808451010004f480a60800599120c4886c808162550009e8800408010250435c0805c0c41f800225e7cc40054081e5750006b4801a080018507aea88006080007f08001a51608650072080833500060880120804135002b94801c059664000808052430108a4802e081ea9d000150801a0806c5f006554800c080308509e54c8042080e4f50024a0803c0809bb10022e8801e080124702677c806a083a1d70003a88008080020900c898800a043d34000215d7f000820823c95000aec808a02ea2804fe7f7754019e1192e00032081857b00028c804208003d119a2a8800c080015108e22080300818101001900803601bb6c001e080e6f30002388028,
  0x331514022c084c04b00003c80188bd7540086046300009040fde0004c2c167800020ba5540046443658000e08005d1002f9c806a083bf3b000078800e08007bb0db25c80240800e9501d2548022084820f000120802c08006d34163688118081cbdf0001f8814608124450032ec8024082e2050001cc80221e498000380805f650005508052468c2400c8080146f001024804e08023c501784080700214e000200693e0008a02417c00340800b1502202c80380803e2f03ee54804608001df0da598809e080089bd422348034080050b005c9480481f338c009208009fdb9a97080a008020a1000db080061a2d6400240b160c00807721cc0066c9563003d60800ef9009774803e3d3a08002ea1250c0050a1d77c006603e600004208168d9000184801657c51000186b2620001a02029c0136080019976098080b47078f80018,
  0x802beb05dd8c8030080002b1fd04c8036268e30008c955688000408002ab2f8ad0804a0803ab7002e9c800a0aabf8000608028d906b4e4803c08023c910a9348020081ca510002bc80040800923002b1480300227640042afa23800680802a650039c880165e881c007402211400120801b2f0a9030809a5a7aac02f60832047000050836652f63400405d2c34001e030af8001e08006df02ed64804401badc00120804d1b0119e080340801a7b00bda88006528054001a185438001c0800185034500800208013eb0010948004080036d008ff48024080152500c99c801a02159801240801eef12597081460801c8d009f3480246ebd5c002e0803c35033900800e0818afd00025c800409c847500000c808420000058430b4804a03d840001015bb20002a080299b000bc48008081bc3700017c80221d608800ae0d84d4012606db30012005451000fe,
  0x8022a30ee3b0802008007bb0bb67080840809a75000238808a080c767000604802a080116f03aa00803008012b3032e608004022068003803603800ae1b28ac002e1e4a10008a08009710e772c80140802e57003e0c80340dbccc000802ec3c0060080526100137c806a1afdd800146bf80000a00800a99027240807a7076e40028089dfc700009c80203aac0c00180800679059734802e26841000080801ddb000d6081de0800b1b02900480aa506ef0017e59bdf4005c0812deb00095c801c789054020625a5a80070345d6800020808c7b00b6fc809008000c708001c90138a5004c08006551fe984809008000fbd1787c803e080386f00afa0805401c648005a08007450a25248186080102b002678800ac13314000621d4280012080077903723c802c080040745c88480dc0800f2513292480420807dd5000420802408be1a7000018804244cc1c00f203901002da,
  0x9de1480016a03fd4006e080041974608080ac08c0e4700001880380aabebb000008820808003ad0377b8814a087536b000024807804c41c001a1c2b30000a18daac001a03f2c80058080052fadcce8800c080032b00df208014084ff800960484cc003c08006850025e480180804c9303c7fc801e3ca76800600822b8f0000c880b808687d700004881140800ce501b7b081d0099ecb900001080ee0802353001cbc80ba0801d3f0abd2080060800b8d05daec801a161de0005a053ffc004008000fb00ff8480541c2c0c003e131fc80018037b08000608063050003ac800c080076d30eb048016081925f0002e880bc229190003c5bf3a8002408dbdeb0000708042211f3c001208001df04efb8806c1432f000180a4b60003c9463880018082750f0002388016080022d05ccc4804a34f4c8005e080081501452c81320800cb501180883ba08000e507e444805a,
  0x8010e7051ea08012080522700e43c803803c86c000645ca400048080063d034cf080480800a9f001660804e08015f702d704805a0804337000490802e08002ef03de8482f4080cb530092dc80ae0885f0014083fd700072080038b0045f48042b44838004c060c90003829324000300803ebf0020e0800a080044543a13c8054083dce500033c802608116fb002ff8823a080da8d00015480404cc61400120801fbb1425c0800204a284006008001670646cc8030086a1810001b480464069500072777684005c6c2bfc0028080015b13655480a80800e090032f483da082d2f50006a0807c08006855ee858807408007453e0a40802a08002dd5d320c806429601c003051b5d400240800c5b0025d4800e08a9a5f000020802e0814cff000cb4801401fb1400c4080003505df0c825a08009d9003fa08066026a94000408352610001748072080040705a3a8807e168d1400069eec20002c,
  0x81aa71000190800438eff8001e08017e103f06c8044714794003008497c000a065c70001e080052708005950035ad0048080088303534c806625264800180de678003c0a8b70002a5c8884006627153000560789140016023988001e080a80b00b9dc8008486064002212fa0800980460e8034808023f30062f88058080033d00c6d8800c0ca1a0000e0802d4d03c47c80280809b1d00458480ba08003350c5dc080060801d4100cbac8008080327700112c804c080611b0008948050bf301400100807b5f00461480026b2f1800880e7a98002a03e6ac001208001fd0159c080d2081001500531c806e0800281008e4080c002e7c0017e6dcf140006a169e8002c397fa000e20800b9300140480360800ab50b23b0801e0826fb30000fc80020801ab1005d50801e7918f400105149ec00c0080035b0b72ac82a0032cdc00ba,
  0xa2d4340006613ec000380855f510000b0800a0800edb05d54c806816c5dc00420800617076948800a080de29000e7c809208004e108e6708016037a1c0368085c1c0018080004f080085d02e445007c1db49400080801f6700535c810c0808dad0049ec82ee0434e8003c08050fb021e7080023e0b0c002a08a48630000588076085967700003c804409b3ec0016af25580014083235f000050800a494ae4006e0802f6f000500801e17578c000c365d7c0030080026b047e64800a04cab8000804d6c8003413e8400008080263505e43080420994e1300001c80040804f670007d4808c024d0400540800397084914800a0800c310ba2108020081b3830015d08010080078b1558b08090080018527db308096080a397001b8480bc080138b030be4811a0d45d8018a06bfac030e346d6800a808013af0a0f5881aa30dba400120b710000340751080074,
  0x57d64c00422ca2080024081e7970006e0807c02ae2800120800cfb06cf248012080035b00bd60803c08000c10416b8825a60440c00661ac1e802c20800295008bec803009dee7900000c802c1fe5a4000c08039fb02c954806402fb1400a4080036d080d64817e0800a3d003d688002036f04002a08008ef0274f0804e0801867030ecc8052080099b1ed8f08006080848b003e1c803208000e3080011b02260100ee01f0ec001e080634f0068588002080028102bbec80b820610c001aac9cc0001602df0c004820f6c4013a046cf0009a68b0bc02f608004c7524810804614364c0008080024b274064800a080161911d5408158517370000c081f9d9000ec8804601c20c00a4bd43e40022080399b007320800c08e5dc5000018800e0bd1e9700000480180800fb3078a048016133a10007805d5a0003c961458001e0805a4d00adc48018b07aec0018,
  0x38c100072097131d00000c80b60801c8d00cdc081f00800599042ea080e60805db90009ec808208002bd013470822e4ebdfc01400802ee70010c48034367a7c0008a0286c00360683f000281d4a80000203880400040803383001d6480e008001d3019cb480940820bbd000b04801e08927cb0000f080080800301007cc080de080144d18caf4800c08003c700c0f4800a0800fd11a1c48809e08047890024048034080103d0011dc803c081bcf50008c4806e08071690009a0800649aedc0022080089fbcd5708032084f9210000bc802e08004cd01143080e00806a37020cf0805a08020510eca3485ca127768002e080266901d31c8014c59af40016080142f0023e880f80803c6b0007a8800c0a5d369000010801008000591c21b08018080215b040bc0801e020994001a080e567001d90803408731f30000788032021df40070464cac001a08017e1009cd0811e26e494005a080026b21000080182ddd100032,
  0x81574f0006cc80020808a350002c0802802a510003206e45c007e0822159000350800a1102bc0042080e449000138801208006a3061f2c80240800151080038b0113f5002a051d38006603b58c008c2b8d5400d008074e10009248018d05dd400060800115080041b0138a901220809aeb000fdc81f608001990330a880380802cb703d14880280821df3000558801e081814f00093c803c4be5bc037a0801feb00f560807e1c822c004057ec9400360a3ab8002004979800880d90f80032c625dc003a080098f001ad0801a041bfc003c08014b7002b6c805e0393d80002c2e28c004008002e721cd14803802a79c002208004d507551080d208042cb008dfc802c0800427d1c8fc802808036cd007aac80680c5965500000480fc6afce40046275f700014081167d00234880760812509000174803818e82400280800fef1cf554802c01eddc000c088797f0000c4805e,
  0x4ea7200046080569b02a7a4801201dfd0004e02259c00c808000652335ac800a059d3000120cd95c0068080147500af9480420536f8002a090f3df0000148004080023300d284809c13967400302a4764001a0838cb90005908028080173322548080bc021ff80244080010d011e8080ec0da4b802320ee3a400f0099e94000205266000660813e9b00115c80280b17d400240802e93001d4c808a0349c8004257ce04001a05fb90005e358a1c0038080015d0cb9bc802a08009c70019d08012025cc40022957ca80014080046302bd608114080098901efc8801c0838afb0000c081820bb99e1000004806a0800cb3033108802c0803b2100bed08018035260005408b999300005880d808071db000f58858e42926c00040929ac00387602dc000a071160009e033f44002a05cad0003c162f88000a,
  0x8005f304bd58809c080694300163080281013a000300807027004d40802a080008b31329c807a052ce80030180000bbeade8805e01de140018bad98c007e08044d7035df08086080029300b4bc81b405c334000e08190d30002e0800a0773f4001804524c005a27e988012008070ab000708820c01b310014e0974c4002408337eb0000848056080019900cbc0805a08009493a012480340800acf010d64805a32fe500020080138b048af080d20811a1300497c8012160bf80052080dc7b001b54804408004cd00394c8034080281300069c8068084f03f0000f480220801511000e40808a05634c00200819e8b0021c480fa1f84c8000808245c50006688072080321704ed34802e0806871000258802619f6640004082be6d0007d482d806d2f4042408020c5002c4c80180da52c001404c444004e08057c5001358801614cebc00180d653c00420807f610006788014,
  0x444bc000409fd10b00000c80aa0803037067a008078040db001da9e9adc04f808001b7038edc8028042234002a0817ed90000a8803808004cd0e2d4880420cc694001007f4f400120454b000380802659000f208010186f000008390eb0004808001b1042fe0800a080baaf006b9480482060dc00120800167093378802606f31c00528078e800540803437008a008054100006b4762c8800608072e300591c80aa0800a7f0283288270341fd8002e0800dc903ee74801a080187d006e7880b408000430800359038ea10016034f74004ecf37f8006c080043f00ee8080ea0612e40200080bdbb00016c807e08001012b4350803001ded00192332a5c00a8080039703d8ac802404cd84003a08008a501aee0801e0aa31c006002b374002a0828ad10004b0800c036e5800126108b4000e08002870168b8801c0800755105840800c0804eaf0080888140,
  0x8ff881000010807c09310800720800035596f4c81d41418c40014028424000a080474b0006908030334a10001401e36800060601c4003608fc5cf00001080420802221001c6c804008069c500033c80500800e3b1a50fc801e2d07f0007c0833cad000318806c08007cd243600800205ac2c00dc1e74c4002005398c001e0802a5f08bb5880180267b8006a0968c1d00002480260801105005248805808000fb04c068805008047cb002dc8801e2b370c063403a404002c0805387000ee480d0081129900012c800e0800199080038b020a510004150348005a08082850005ac8018080010f4c5d2c80560803c6501f9a880460800281007a04802c080132d00149c802808028bd0048b48002079b20002881ac50008009e9289000010802e52c26c007a0800305007300801608007d30186cc800c02721c00364617f0000604ef3c002c0804ea10044a480361c29800012,
  0xa67f0000401d508001408816a7000020803a035994002a077d48000c0801c3300570080ae0831c7900015c80f645d908001e0864e4f00009c803c080269b066984801ec1e2580060080023b04ea9880900801d21025ea88086080011508002a50af595010608000591fa6d08068080015b02750080642e7988002402ed1002a60806bdb0062dc82f4080b04b00153c80e609b754f000010804e08c9d3900004c800618f5980064080013d080040f016c81003608004eb0069e48008080089b01d2f4801e0801cc90356d880180803c43000e78802e0a0f8c005a08002775bb828800e082869d000464807602d180003804e230001807ba60003008031c700f2808028081d5870000f0804808f9a000440800b11032488804818408800c0206c18005803b148003cc515a00038080b213004390801e32526400a0082068d0004a48006156df800aa973d14008208009230022508410,
  0xe281c00067109f000ca08016e1002cc4800e081b101000760801008006a100a500808008068ed000e00806408001b108001bb047e0900420800241080038f02d2050032080014b01eb308046080035b0d04dc804e2833f8042e08001af080025f009a85013e08000bf08002dd028871028e0213dc001c10000652a8ae48006679830001a080a06100039480100f23dc00c60b5530005a0270fc000e08004fd0eef40800608453a100004c8010080006720fb7480060800cbb360588801e08000950d2ec4801e083d59b0002d0801813c6e00008040a500030081b21700113080520804a7d002a0c802008006fb0bc7948072530968002a08004bd00314c800a08000470800049768541004e080025738064c8164037f9c008a09317800820800d8b001a94801e08000d30da0b8813408000c109b1e0849c080dc39001e788026082c6c50000a4800a0800fa103ae78801e08000df01842c80500e9d74006608027af06e320803608c032b000044806009b743b0000148012,
  0x3232ac001e02e11800040804eb3001320803e08005ad005d34805e0297a80056031de4000a101f58004a4592bc00280800233097614803209746af00002080300811db50004c0801208004490ab98c802a0811abf0044d8800c035590002899c4e0003008000f111898080380706d0000c01e3e800400809505000c18803854c8d8001ed33bdc002a08002e3037268801e05ecb40012050b18000c0828099000100802a0832c3300037480c608000fb080015d00ec61001e12847c001245e840001e0809eb30036ec8016539b380032091c30b00001c80c44be49c00d44e271c001e082db8900066880482da35802fe080366d000d1480ba0800bf50a6ed880260800e2700130c809c082405500043c8160080266f05db4c80da074f30004827b000001e08004eb3f8054801603880800240803ed70020708042420c24005608028df03962080a2,
  0x133af0009a0803419036cfc80300801a89009e34800821961c006608002f5066940803c0801d7b092158800407f140006037e60000a8cc94500104476f6803c65083c400f0084ea5b000034801e081d8e500070080762e7874005cad669c0030081d4490001e48016080b14d0081f080180ebb6000241198980042080e29d0004ec8026083990b00051880b8045c7800140803745000bf0801c080a511000f78801e084364f0003fc803601f4d00030080397d05e3b080f6099230100002480485d0bc4000c2b52940032ce5078001008002f500d158802c08073ab0002c08046062f6400240e7654005c081fbeb0000dc80dc3e637c001410d95c001c08032cf02046c80320801f850024f8805408000ad080041902b1f10010243b10002007bd90004e087864100013480d6080101f075b88854c08045ef0044d08038080df990002e0801c08000470c43988002,
  0x79d5d40014080080500718c805208000f1d33da0805002b240009608009e3003f2c80540a8f7401aa080022d0f0428801e08385a300032c801c01e894000608000df0271088006376cec0072237b280018907d5800c008dc180024080005908002330534310020046b70006a0701f40032080062f028f5880160805deb0004ec800c082982500095481a4080092503324c809c0801871000d7480ea07db2000386a9c10002e32cde40014080152b00e5648088dd0d9c00082e6324006a24dc9800080800e21004ca8804c35e23004a07d8870005a28af24001e0814e2d000e20803c0fc21800120801307007594801e080003d051d88803c024b30005a0804369005794810e029cc0000428bac8001208032f900a9bc80060828dad000108802a0805a850169a4800c080038f03369c81b81b861400766174c00002449e640006,
  0x1cf58c0012023f8000300801d8716b7a0800a10000a32320bc8008080014b025eec80286b657400e60809145009be0805a0802e9d02a9d480e20b6ec8015886c22800360800c2f00c794804260e8a8002a01f57c009a0805a11000fc080ea19a90403bad1caa8003809cda8002a080648500d73c805a082463d000280800a08000a727e4e4803c0800ae7076c1480547a45dc0030080774b0057248002080041903eae88030258c3800280815db70002e8806602f94c00080803e11000524803408001190b4f84805008009fd001db48040084a29700039c804a08481f900004080480800a39131330810808000670800115073ae1009c01c76800d0080011b08006f70147d901562950bc002c0ae4e4039c24c40400100800c0b245fdc80201cc1a40076050ac0002a0814c590000b4805a0403f800187812d800320dd2e40114100005318fc2c80be08001b1035700802a,
  0x800f4d005d6c804e4fea98003c080063d14cee0801e0853c5700003c80200a7c3c000a124f50000c2c62980030179fe800126c63e400b408001a3398c1c80cc3dc4c4004e0800409080042d008fb9001a29f26c003c0800f95021be4802805a414003e08000c7015d608004080c487005088804e0800b1b0e949c80060814dc70014108078080024b203880801e097ba5f00000c802a020df00030081a023000b1080fc14809801801d2548031e137cc402000807d4500088c807208000c70c37788018872458003c080358d0075b0804808015910a5c408018043d900006080064700753480360801c330b29b880e8034f080018200bf8005a0800fbb0031bc8024080010d06cf84806608f2317000030805602751400060808d370068a88006080c9e30046dc8058146f4c00200801d7d004984800a1d6a780030284b38005c0800065080031d0f7df100540800f5900909880d2,
  0x80e615001620805601fcf400280801a2d1a3a3c80120814fab0000c080300529e0001e02ccf4006c4609a4002c08d6cb700004c84360800b1501015880fc0477900024128598005407056000b005b1c0002a240194006c0806f110023248016081468700016880140801b730044c08054094d78005a201f1400420285a0005204e09c014c02a694004601c3c8005449deb000241e8208004a09e1ac0034d3a8ec003e08001e7024970800a0ca50c003c100001f12e844803c01a5d400120800029082a2880e00ea05803a807b3b802520800e2f05d9ec801806b2e4000a0800b93006ff0805a9bb56c00a2084ff4b0001688032763f54000a35e260000c0803cbf0621a8801a533bc4002e080006b02b30880180b6778005c080bcf3000550804e01eca4001e0246880022,
  0x8004c70972e0801008001fd05514080021674dc0046080163d115d70803c080006b0f0dc880300800239006f1880bc08010731ccca08040123060003008002c5b1a80080367b9d5c0060080a1c300021c809e0583e800040800cbb01aaf080e6080033b0b878c83940800955135f3c800608009070173d0804e081b6470011f480ec821854005407421c00a803b11400a85e001c000414b7640026080594b000280800a0802e0100f384800e23aa70003c032d2800400801421011cb88042095094001238eef000243b3c28003e080385f00ff8c806402f6ac002a06b73000300800107020850802a48f66c004e9c6a80009801c210004e047a7c017a08001d3080026901514100060b6cfc003c271e44001c08000b51b2f34807a67aef000580800e750031e081a6080062b004864805e081f7d5000af8800604d49c001a7720b8001c,
  0xb8e2b000160329f40044b46f44001608062e9000390807e09c054000e401cc8007626cde4004802622c0114080036d161afc826a152dc0031801ea500174999a9800140800727117980802a0a70840004080006d044eec80020604a0002a08118fd00367c80300577c400482aa69c001e380620000a080007f0b52cc801eb25ab000380635200052080258d00e13c804808044a102c2d4802009001400280a617c006808023ad00064c807c0f6f0c004211faf0000255033400c6050a40002a166dcc0460031ac4012608007c95c26208072068f1c01c4080033d01d3e4804e081126900059880220803b2d001bcc801e0806fcb000228803e08006cd005c0c8022080069d0e173880200801aad00ca58808a0b79f4002a080042505e970802a08010030319c48028dba35c00500802a1d000ca48066,
  0x4f3f1c04000805bfd0043ec801a020530000c027c88001c08006410023a080300800d4f017400804a021c940024080485b00b4948010080110500159c8042034080001e08006b907f404800e11651800180815c13000f98800a0801edd0015b4800c0800cf1002f1c8048080433900543c8066417810001408023270083d8802e0803143077f4c803253162800dc091230007a872ce4000c07af84001802267c002a0800bdd010f4080580815c410006f0808408016f7006e28830c0bd51003b6080f0c50001548076080b98d000228803208002bd0800445013e75400c0800bb900f3348052080016f030858801a3aa324004c02c4e4005a080281b003378802608390a900012480160809133001500801208628c0008466504002a06b2280012080a52b000d348034082218f0001d48012080001d08001c10979c90036080007f08002dd0bbb55003817a67400180bf2b7b0000048090082d9550000c48036,
  0x805111006200800408064a30151c8809c08002cf005f40800c081f2af0005288026428c240034380d9c002a080024b0476a0800808af70000a03951c002a21e83800560804c5500980c81da08006790a532882d602b75c000417ba34002a08000a7018e40801a089a63300008c801c08001af08001f70b15f50042046170004a0801e4f01e77c802808001010800167270b35001ed9e150003e0802e03017804835450237c003401dcc40054023de4002a080001f52258880144c3600003402b8d8004208024190122f4802a044ac00014875bb8000a0800025c2a9fc806208230e90001c080d205711c00520b1288002016a3d8005853167800e40800f290018c082540551c800220811f0b00033c803802b6f400222bc860001e3f0ce4009208e851d000040808822eed000080867ba30000e0801008005bf00b58080620800b6f002a64806c,
  0x81fbe50003708016080042d01d09480d8120bdc0078080013704d04c800201a1800012094bbef0000348048081b4fd0001cc8030083688700004480640378b400420816c4f000ea0807e080024b0ced9c800808003a9496d24806602feb8000a08050ed0240cc804818f53400486e5b3c00300800409007164803016379400120c2cd000665a3f8400360f11880080080038f346af880163c306c01e80e5184006a23fa180024480360001208006f114388c801e028f80004e0801993040e848062081c837000b60801e08042850035548064188a0c007a080f2bd0042b880220803e650054b480080800823551384802a08009890da18080181c63f000221897d4003c30156c00066e48b8000c08027e300933080540800fad0090188042aedf44001803a68c012208005930056f081f208003f5004334809403b934002a0904b00038,
  0xec6b0002e08001b70083948002100004f3117d080340216780006083e36f0002ac80320814651000c68822036a1b8017c0800c410956e0800c0cd588054a4bd3740060232d94002608005a72d8ff88012b22ba40022081458b001800803008001b706f960800c080018508a978800e0801ddb0804a480222be2b8002002e95800300803c9705d8988046c63264001a0202b80034080002908000670fb5e1001e03adf4000801f21c005e080015b42c0d88050390c98001002d13800743aad700190aa9f7000083bd380004205df1c00520af578006208009490052cc8204849f1403660813aad000c40801c08000fb041568800c9fd2f000240800175153ee88014b96e00003a1d8ee4002a08006470351d8802c080605f000520804e080037749a024806408001f76001d480a8156bac0036080002b08000a3077ac100243800003c453d88014,
  0x80061101180880c008021e5054768800e0800133080014b09896d002e075300003208047fb019e748034080033b00fef48050023aac001c08001b7029b448032106dc80052081124f001cec8066080080503ba488024036240003c0801cb500160880d2b557d401ac160024027c08004ff005e1c806a080028d01680080200800a9f0d9f40801008ab0af000060800c127de800320e842c001208000c53c2f00803c1090d800fa1886f40036080018d01048880060dc4f40066259ef0006c8192b8006027583800240805fcf0064508012147204005c16432400cc08012bf2eafec816823437c019808021fb00362c83460809bb100069080bc065d9800460800dc90018cc804a08023350085b8800a0800b9b044f1c8084080098f023904800e057820003c0317c80016080014b23a30c80180800de76a1bbc80060801f1b033cc0805a080415900a44c80084b56740036,
  0x19fb7000242d2378000c196c30002a08024af0078ec804c8023d4004e0be908009808008a50060b880041ffcb000260826e75000ff4801008fc1c004886d1d4013e341bc8017c080068305ab20836a080039712914480380342bc001608000b5080015b1945b100360b6ebc0086099398015608375c0004080266904107c80260253d8006a0256a4001a0586d0002e080217d064adc80660800ceb0011e8802608008c3001b44800a084f7fb000078804a09bd1c003c9dfe14012034517c0010080035b008bbc802408004c1443c648018080082300f48c80240ffaec001e08003b3006a8081b222d834034e02c080001c081f5fd0001c8805a62579400240805d47007f2c801e01ad30005a633d2c006ecb8280009a032a840110083e1af00025c802e080326b0006908014080055187c5a8802a64b3dc002e,
  0x8d5fa4000413bcb400b40814467000504802c080014b1320148270080137b0018f481a408733d300003480481b7684001808f93c00dc080113944eadc8020073474003c0c853c002a7f224800340802fab00b6a080180800313413790800c04c2480014080988300055080c608007bb003514802a2653900046c48114003650e4b800420806c0500030c802a08004c108006fb00534100f208002e300c22c811e0802e79003a2080722c979c004e08008330d46a0800c085968d0001088024080262900e4c0811608005ab006ea481f6080661d0009d8825808003fd080042d01051900d4080004904c190800a22740c00260db970000a08234190003fc80260801f7500a8b080640800b1b15a9f8803c1c64d0001a0d2574006002c434001c080ba53000444803e9f161800780801471000e388052168bc400aa080005304c3c0801008250db00006081380800049a63650808c6aab580054,
  0x8046a9000568811a03997c0018080050b41662c804008991c001a0800283080035501d00100c40800a9900c918817608045bb03b6fc809a11470805220d955400740800e7520242c801e083844300071080240824995001238807208011ef00b9a4800419f89c002484b604002a0916e00018080010715471080960801ff300ad64802c080056500ba648024222164006008cf82f000014804e08254bf0000f8804008176f3000df8803008023c905cd7880480e92f8001408002d7369c708048a296e0004608152b700098480ce13cdd8002208000c5276c54806ea061d8003008001f708005e70140a9002a02f7340088297c3c0288184c74002008001a572ca0480120284e0002a06ec6c000c05611400120800359014ff0803a0804cf3001794802a4bf618019e080b215000714800608002330c0a808048d5a590003201f49c002acb3918006008000e9018088801e,
  0x80aa5d000560803c080006108000a70885290030043c880034080048b00f66080a208e2e3500006c801801a514001802c7e4002607c6f000303432b000180ecda0000c08009e30b4148801c280290005add0604004e032640000c135eb800060800683302034803208086d7007fd8803cc52b400090080b3810036a0800c067708003608a6d270000c48108088844009c080603700032c8250080049d04248c802a01e420002435a1980066080074b02b3a4802a1589b80042080b2fd00672c8006080062348a458802408023bf01752080320d08f40214080082100b6f4822887885c004e0d37b80044080006b080013702a261004808008ad00ea50800a05d564007804ab74003c081394f0019ec802056b37c00420800b15084c108036080240501ed948006589378008a080b9b7000ee480420800649004ac08010080001d080059f0e1961003c080025f0062e88008,
  0x418368005a080001f64d6c4800803ab44005e1974d8005a044a6c007408005fb004d848052080006d763d8880fcb5c95000f00364b00026080254b00184c8030996e14000602e268002408005cb003e308040080a72d00c9f08038080018d00d2a081e40800089032a48852208074ab012bf4803e08038b700219880340316b0003e2c4ea40030080023b4b2354808408c967300005c800a15601800301be1d800020800b990016dc801c66b4fc006208045c7048aa88066080ea890035bc8016080007108000c1035ee1004e0802fa5000a5c806ca3b3e4002a08fc8800080801f3903da6880a05726280002087d1c004e0276c8003ca8f89000480800b9b0032e08028080f02f0027f0805c0804627002158803008e678006c08017f500802082ec19ebb802a2080538100c974813c08002c501cc5c812606e940001a371834000409c34f900000c8032,
  0x80033b37365080020800f0d036c7c801e01a770000c08000e9502da8803a08003fb43c86c8036080022d023bc881500807dbf00c5588168082779300007883207ef9280244080c91f00096080121b5b74004a084a569000038801e0801655027a6480420805491003128801008d0d800aa07226c001c4111a4004806bab40008750c04003c08000fb021bcc802a08000df08002e3012c71000a080a4cb0021b480140aefbc00060800425006ce8801c08fe2b5000030803210f36c00720280a800a001ba38004e0839cef00012c800e0801db3000e508028080580d00648080500805761002e60802808043e1000ed0803808001d309ef2080e80800649024c9080320800cf106435480660971c01000020805a1e4334007ea9e0700364c3bb38001408833b7000080805203e09400fc080006708001070297cd003e080179f006fe8806c0802c41095e10802808001a53caec08006080380b022e54800e0806e77003b688058,
  0x808c6f0061d4800c08014b7002274802c0802bfd000b9c80181f580c001e080089b00233880880da838004207fe540086cd3268015a0801c0901163483b00800cbb00ce14805e0839f070000d8809c3354c0016e02063400cc0809cbf0007d48012080146b017aa8802613a4ac001c7a6364004a7081f000300801ddb00091080180801bd708ee808018080042d035450807208002cf032e84803a08001334d974880080574a8000408000bf26f46080021212d40036080636d026170809008006fd1f4e7080640812ae70018a8829694bdc4029205ee180092080e35f007a1480fc0812a85000334801e0802135002c6080160800b29001d7c801a5f6f800004080244301ff3881020800779001eb4802a617760003c3f9018003c08002870543f08014083e4f100044880880803d9d017b08802c043ca0003a037c44000c05414400060884583000048802c081120d0028d08010,
  0x802ccb0aa35c800a17b5d80032080069d01c444805e02782800140800133018460802e0802bf9015c0c808a1974f00036080161500b1cc81b647e938032409220c500003080060804bdd00ecf480680800c076167ec80060802cad00ee48800a081ab3700099c802c73bb2c007608002a506c9f0803e080013905ec94801209c00a9000010803408001d3121518802c08045a30075b080040a1cb8000c0800fe904d79080740847fcb0002a8804e607abc004808077b9005c4480cc08025d90016ac8012418400008a346a0c0076080081515a20080720801a2d09a65c80260805b0f0205d0802a01be0c040655f71002d208046e5025e14800a080015b00bda8807e080a4930001a4804a0f141800720802185059264808408023ef0032b4809a0800e7d00493880560805579000dac800a0800167d09788801e2f6bec001e083aeaf000690801408023a704e188801c080008301f650800e0f9bfc006c08001a302326c801c,
  0x8010fd002d58802208007eb01143c803208000a70e698080060439e401262db0f800a2080039765249c80ee0800683004ab882fa1c1d3c00e6080044392ea488018080a26b000728806a4e281400180802e3900d11c80ea080004708000f15daec101ca080dfa3005bcc80040800761001f748008081576700047c80b20803e33000870802008005d1066bb08010077190007216215c001a420058002a08000bf01b47c80480802ea500121c800c03e054003c0367b4003c3f06bc00220800c6d775488800e3ea9d4003c3522ec00285b9ee400261a47a8055c080dc27001ce0803edbe26c000abc973000180802875001560802c08001e74f2d28800c0807d770143b08006080239506d0c4801603dde8002a080468b03cfcc80600800d8100639c804a8afe50003a080036d00444c80260810bbb000550802208518c50000cc80441fb86c029eda28d80002cfc6bc0024,
  0x43d3801f60800fd10019d4813408071ad001cdc81200c989c00224bae0000303413a0007e08f16c001e0801d5d1703e8801a080df1300014c800608fa17b0000288066083de6700040c820407429400220803577000990800802ad0000160804fd90097d48012080010f0800175012b11004a1f411c002e08006110495c08062a5e224005e080006d03c0c080d80399f000921b67ac001c08001bb080079f00de8500d80810a33000d44800c080058f005c94800e076b70001008001c100c7b080fea130a400be080181d016ae88122081a8f70003f480eec2b908026c08002b3022e40812c080463302aae880d01dbb1800080837c01000718805207164c001408041ab005b7c80720803145009988805489e2a00010081f4ef0000c08012b895540026ac07b00040092970003849cfa000cad41e0400500832567000094801c0d131c000c6e0a84001a,
  0x4081400f408005a704625480560800335008ba881860a453400544916a4010c08011390c312c823c08000e58b194481144de484001008065b900b0348054080406100174c8020080dcb70003348052031020000258e94c009a08009e301945880180800119024ca8803847e2c80052083616100056480320800d2b024400800a05d8f4009008001a508002bd026ae5013a080a475000a58802e4d0ba4006e0756a0025c0804ccd015a9880c830c65800601947080006144a2400120731a8001008034bb0012a8801a080becf005e9c80220602d0033845a520002208305cb000714802608e96cb000050807619e4ec007208000950ece80804206666c003c01f65c0014088959d0000ac802813320c0054024bc4000c182de401040800be102e6cc80060881ead00002880b8084b280026080dd15002e0c801c076d7c0072080041b4f67a08044,
  0x801ec503465c802a080013d0baa9880740803841022de0800c460f2800700800035051618801a0800359006254806620a5f8011808001250196688120341418001408015b50820d08088080024b02a000805a0d1bec00c803647c002e0800137ae0f60818818893000422e515400f40813ecb003414816a0c2ef0016c0800b4708a828801808000b507d74880241887c0000e5b4404004e0588b800220806ffd0003cc802c28afd400222473c8006208114df000104801e186cf80076080564b00273c80540800b572f17d480f808114dd00017c80640800581044afc8050080005308e5bc803c080313904946c804e08008f9448e98803c17329000100f72300014080356f00ff0880580802395024228800608017270871748054155db4009e0471f8009a1f51ec007e9e98c80002080191500c23c808a04c18000dc08612190000788030080039741dc48806e,
  0x80321d00caf8806608043bd04b354801a0800f95000ef880ea049e04003c080034704314480a008004cf00333c800208020a10016b880603cc6e800400804445005aa88024783fc002a00800049080033706df8103e0027dc000787f8d10002222ce54000603378000541d782800b6556cac0078080098f00b66c803c2c0d1c0022080149904d4c0800e0800bcb0174ec8016128bf800264198dc0006178060002e08041210230dc802608007f700224880604199a80064080045d0036f080ea045c0c00b608005f31ae0f080d61a8944008a080a6df00d35080980805e0d0046c0801239f40c00a6080001d08006830eb83102a20800bfb004364807e08050710124f0806a080260f01d0ac80300cf9fc0060080ab4d0011648002080fb8f0002a8800cbd4600001009ed6000ce081ffc300007c80780800cfb046ae4802e08013f302ccb88014080003d0958d08070080e6f3000630808a,
  0x80a4b9007080800c0398b800380830b41000188801010828800620800f2911c134803a080047f1249e0804408001a500d1988138080008908003b90347390354080010f08090080be08080ab000324803008000bf06f504802c0512e40022081849f00058880e6032ac4001e0801ebb15d780800408003a90cf5e880060a1257b00000c8024080035f034d3480121d340000b608001af008864805405042c000a08185b10009788068082a0d3000088800acbe62c00320805f770053508024080002908001853f1b59000a0954d1d00000c80060800599430f98808a08000e90fc984807e0800191080020b0e41690084046050015608004070071f4803c0604d402b202db5800c05bab38017a156894008c08001eb00bbb48096080375d001e70802408472d30004a8802430644000121fbe4400a8080317f07de4c80700450fc0008081cfe5000cbc801e08001a500d660800a080588d00030c802c08019a917d4248010087663f0001a4801e,
  0x80917b00257080880801565003de0801e20bfd400020801f0d000b20807e080164f1e1e94800c0460dc0030175a2c005e091e4b300003081b0080085910c0b0800e1ad364001e08001c100ce08800c0804513000aa080845588d800c4354ab000f61f5c54000e0f2678000688a65c004e05f260004e93b62400365a0b9800900800ad9009028801e045d6400166d1af0005401ac2800181dfa78006677289c00b608884d1000040804618a674000206d43001c81e136001c00801ec7006f60801a081c6450002248046415da0007e08a0fc00ae080015b2de928801808000b308000e90674b900140800a61005330801634326c0062083b8c7000340806052ca0000a865f6b002401a40b0014e093452100000c800c0800d550036fc801e7a1e40001808000350f7d10800608108170010d480261de1f8001c,
  0x2161400101d52b4009618b718007208001df007bb480800927741000014805201e990006037d5500068080109d012e20800c02dbd80042080022300800c803608a1d9d00008880a866ec7800660800295387c94804208cbc6f00002880640832e910002d0800208054530005cc815c01d70403ea08000c70571608058080127d02b6b0801832d300000608005db01b51c801e08007b51322e8801e080040f16f6d4801e08264910003c0802a10c3740024081cac300072c801a1f1b30001e0803341005804818c0803a6d002fbc8004a26aec0042080e7890002d0801e08008db00657c805014c0e4006c11a37c01180801b4f002f04809225bcf8002e0e5d1c000c0802f8302151c8002663c10002408001511ad80880340857e99000120818c05e9f80384080059f268140800628c02c000608014450091c8807a049c4c0048080017501e12480060389c80054,
  0x80259d0066a880140803eef0033e0802203e0f400384a4d0400360c9a00001805fbd00082023e1400485a4d9400300cfaa4000e0800cb9013b40801608031d500503480a808173830009e4842613f518000808030a9009a58802e080572300f864806608004550387c081c20800a9300990c80200d22b40048a3882c00f608021b5010b80805a08d0349000014805a19ecb8001e107ffc005809b99c700000c800e36085000120800185097edc8070562f74003e2c4af000400800e59001e30803e2c83b4000408070cf01b18c8008660104008408016e1002e34800425088400388118a401001fe1a400500802033017d2c809008035e700d2bc80400803565000d2c80720802ec1004398807408011e71c3570822ca29558023003f8f8007603cc0c0042c3cfd800021c064c003a080100f0016b0802a089ceb30000b4805c,
  0x80003b1d78a080ae08020fb0236648002084cc370002c080365da0f4002208029a700f99080620807b9b0006f48090080161308f18c810808024f700af24801e0800c25038b6080360801b3b007c84801c180ccc001e08006f11419008012035db400500d91a4007e01a240008aa249ac035808019a912119482cc0736b4018a08002e701a730800e0221d4000a080004f0f49e0806033cf600032a07d2c00520806a4b000258805a085326100003c80020852cb70001a08012080dbc7005834800a0802fe7001608803c01c110002c08134bf0003688046080023901e9cc801e2d2e50000664e27c003208000a3a083e08058080146b2e82d08128080325d001e2080cc080187705979884840800e27034d40802c47d32800040806859011fa0806c08083e70154c880020806253003cf4808808025930006e4800e0800acf00ad788070080010f13bdc8800e0801bbf00fddc80060907d0001208290cf000a8480b2,
  0x2afea0001e080e3c5002a0c801a08024a1001c70803607310c0006081c50d0012e88030621e1800cc2e18c000300431200016080444b00066c800c080009502c79c8074080dae900139c80162699280014080489b0050608102042dc401180805411004b3c802c089b24001e082e9c100014884e004b6c8010631e63c00e025d65c0004080a05b00348c80d428c28c001808017c91ea43c800458bdd4003e4c35b800100805cbd000348803c0834c6d0004b080020800709003194800a0b47c8001e04e95400423d56180014081ed03000250801807b9a0000a0686940002080f8cb00176880b447212000e299887400180566ac01a408006fb0067148180080066598bc44828e080025f1caf588212080383300313c80240c091b30000048018c47e540006030a600046081cbfd0001bc800c1f3d94002c08129dd0007248022,
  0x8008e1003c0884800802ba90918e8819e35bda4006408000471d7ffc808a03efa000120800de50b69f48072ad8848001a04e2b4000a08000a708c73080502800005596050805e0804fa900333c803c1d86bc0008080bc990007fc800a0800757001ea88014229e5000e2ad7dec002c491cb400960caa68003401bcc00024083c56500025880661a40e400024c52d8001c2172900006770e14000608006a101c6f880680800fad0077f8821641f4dc0070095795b000024801405e784006a08003a952440080ae08009a945f534810203b460013e080062f9714548288bc426400a208037df0086108008080079d1198c080d806dff0001c0805abb000918807408000ad0b80d0802a2177e4002208018e5013968800e080e43b00052c800a032328000227545c01747dfdf4003c08221c9000344800a2516d000380800aed003f408010,
  0x8005a7004a84802e0809bc50003a883d40800bb70189108040064710001202225400546da61c0018080235913218c800208005d1057670802208cb965000024800e08771000ea0e954c00060803aa501e650802e08763c000608019330306d8802c0800ae5002770801c080074f00943880020800061c809a4800a06990000243e71c8000808065ad006b38805e08007e197632c803c0825a4500009c804e200000ba1bf08803cc43920003c0453a800982c919804e001ea780004080082900f330800e08071fb002aa48006881c480088199128018e0cab89b000004808e8e6980004a0800da301d6fc804c2c44bc002a080062b01200080207390c0006a080076108007f70029050018054354001208001b104681880480863c43000048803c0800409029d3080240802d610978d880902e7b98001a70a6d4002a088f34b0000208060080012587a7e080340802a6b00b0b88080,
  0x80e449000640806408551050002588144080011b08002dd0a4cd1025e04c6bc01a608030d7029ac8802401cee0005208178af0007bc80300802a8b06450c8056080ab110044f080060a068df000014805a08334df0007d0801652887c00561061a800180801c331de0a8801008001912da90880021432b40004080016f0800283059ab50030080048b4df5ec80bc03046c003c0804d3300076c80280801741006fcc809806a59401d2081bb9f00019880741d45e00054080fdf3000c28802e080066527b79c803608002b32036d083184b960002060891a9900002c800a1377600036080690b000c2480020801bd10039108010080b4c1003cf080020393c401140ae1fc001e02bc480022080f56b003d1480380bac8cd000004805e0805afb00058880380801345045a288028020b68005c0808ec700140080120801c2d000e0c80101efe3400060800cbb00429080320808d71000d0c806c095df9100001c822808003df30baec8228,
  0x5c5750003a0805671002e2c8140824efc015c03dafc03428f18e0001008070510006c080d208016ed01b294800608026b30015f0804e2bea5c006608097b7008f2880240806bff0032a0800808b3f0002208032f3002d0c8038675754002210f0f80060080008970ec78801a10001910dfd5c803a34ea5000968cf52c00082ed254007208000efbeae908088080002f08000470e4841019a0586240112080d12d002958805004c0a80040080cca7002a788018037548000608036590023f48032080123700b7888064080002b080004338b3e100200375a0003010b2c000a20472ac00460800305023370806606f624003e080275f00c2f8804208831c500006480d014d0cc002c0800851021efc81cc08002b34569fc80b6416938006c0801b7300ed50804624d8cc00080804739006cd4805e6c1788006c111120009e07252400820800025080015b0754e10050,
  0xcc78f80016080546102b14c801e90ef7000360804f7b017964801435021c005e080157d02a840810a2c05340060082f077000244801c08009851d57ac802422e6cc017a148518004e03447c009802a6a4013e08008a5032d7081f808201bf000bc0801c5e10b800260827deb00076c801c7a670c000e242eb80046ba1164001a0822b4d00026880c4080121f0932a080c80800b6f005f9080280581400078080357d0088b080141363b800ba03adcc012003958c01c61001e800b6080009d0800347021c050030065f74002e0e9040005408008531a8ed880260811a5f0002e4806408001fd07f74c802009800c00460807aa5000558800608019510ca2b4805c0805e1300d7148028080022306c00c802a083a9b10001b080240313c801140801931086d6080180803923001a10800c056568003c08000a73539a0806c0813a59002bf880e00801ee30063f8803c,
  0x8002d7007d1c810e08116c3001b78833608001511e0564831808003710050f480b0132df4004601c8c000200801607063100800c271738000cb0cbd000300805c1d01901080d208178490000ec8028080b8c000c887424000e080dc99007d98800c0800257085d90807008048a1009990805008025310008b0804808028bd000f20803008020330131c0802a46eb6c001809802c000a0800469012648800e12c9ac0076080038f02076080801a822000100807901014100801410e62800600dd6f80094c901b00096c3bcf40014081b98f000844811e080079d00246080800bb6a0012a080c6400506f89fc022e0321b000de08004d50d55fc807001deec00240800641002994801e08007cf11679080420d890c00320801b9d0084388040080766f014838818208088190002a48144080118d0da6a48118080011b00eb44801e08001a308001a501377100240405780068,
  0x80817d0011f080a8080151f032c00802a37ac8c00460803b89001ce0801a080030100682480120802c1700e758803408013bb1951e0805a0801a8703ab9c80e60807fcf002620800aa6d1b400180269ac00261f4c90005808014210295e0809008003cb027780802408000ef1722a8803c0800565006cc0805cd15748001e084179d00040c801e083d0fd0000b0801608000c70aec3c806c0802f7500cbf480423d138800c20800b299c427c806c087f2d9000154853a284468004008024a10006a8805a082a5ed000aa4804e0800133315df880021076fc00306de28c001809467c001c080624b01f71c8024093937500000c800218245000cc08051c10031b8800408014e72fc2508014080ddfb0006e8801e080f02f00667480400812a0f000ffc80303deb7c00cc08002092fa264801408010f30053a4802808012fd0012248012080031d08005ad00916900e44146f0002c02dae8002808005e7002a18800e0804c7f010d6c8064,
  0xe8c8c001e084fa2d00006083d2080599900083481ce02886000200cafa0000608002a108004b100aab500300870037000094803408084950026ac800e06c23000240800e3500219880ac6d61100008d05ac0000c0bcff80016080052f080071f0046a50056a88950001608007d3142344804e080090500f618800e0802ea301e904802208007f705dee88020c1e2d80034cbc70000121221cc000808004cf00ab4480180804423003004802a1d6b5800180247a80004a2e61000f2080018d00b4ac80360800ab502dc4080100803871004320802604e394000c9103b4003a080017b051a98808c08007eb02b490800c0d4c780186378bd4009acdc0c8000e0801bc500fecc803a081ff9d00124881d69d277c041e046c2000121deeb400141ece5c001c046c4400660826bb700009080060809d3d0033b480020800d8d00a780800a029874000e,
  0x8003b303ff30801801e240008a0805419037adc802c11269c002408005cb03df048012089d97f000038805208001eb04769480120800e870255608060080080f285ea080960b427c002c0447ac007008008ef00288c83546c96b401b61e6a6800a40b656000961da97c008a2522200096121274000a056fa0005008003fd7f6000804e080018d1a8c04800ca78f0c005a099088001608006ad003834807e08007db043cb080720806ca900246c805a028068008c0800ce33fc7c080180808bbb00dfd0801e10d74c005e080015b00bef8800208008bf371b3c803c14abd400282f44d40014032d940006a26958004e080628d0041448010830fac000e858ac0000487be080044ca6bb000300807d8d001b50800a0804ecd001ca4800ca1985c011c080a6df001b64800a0801fbb0022c8800e0802cff01dddc81fe0802519034dc08112,
  0x8003e5040b3c80720210a800360801bd900a11c805408008e104368c801e0358f8001e0e6bec001e019e3000a21eda4c031408018d900374c826802334c001808002ab0068ac80440809e1700017c80040800161056cc48078080661d00051c800e096b78008e08007090344048048054b7c000203d11800a8072c88001c0991b000f20b85d4008207b0a800120694ec0030080be5d0009cc807e76daa800140818247000220807e41530c001238cc80002ac1087c001682380000480801a2d002c70800e080157f176ce480280800a990046bc80b6080013d080055102762900160800d551071fc804208003370078188006081e7eb000e94800e08019c70b44c0804621ebbc00141679b40234239e0403c608003d1013f48806008061ff00026880820806d2701b8c480184bd6d40036080254b028d5880087b923800160eebb40006,
  0x238a20000a08036b90380048002387538002804c368000c08010c10b4f608062080b37d00691c80281216a4003c55f9bc0032080363b000df080300800d6902d5f080280276000002080134f0014cc802e080043f93a1a0805408006c5004548800c08017bf004da0801e0800f0b00e4e4803208005110d4840801815be1000229bf634002a0801223046ae88008148fd8002e08116e70000fc800c0930e4000c3e3e2c003c080017500fa5c8006081dae90000d8807808014cb0c1b7880420824463000b4c87ac091844000c080067f04efac802a30c220002808037ab0009f0803c18c55800140815e590000d080160817cb300024c805a08000c708006110120f1005a08004a3244a04800608024df000c3080363d11540018080518f00c744801453f5c4003408000c1494544809e081c43b00014880840800083080008b2f45e100182353d000065f7d3c001c080c031003c84800c08004450ca314803c,
  0x36e19401b408587bf0000b48036796b30001e3f867c00184149b400200802ee701a464800a080046300cb70800e1bdd8c0030080148d06869c8024047b0400640800f43005574806608032f900a488806c0800139044c4081da08003d725386c80bc01f6e4005a080064d00352080a2823d3c00161345b000440288b800300465c8002a081509b000e8480d00877bdb00012c8026267878028c0d95300078080001308004270c33c1002a080023b02c85c80120854bab0000788002b6c5b4003c31a08400340800b890153e4803c080149f01178480b0081f90d0003ac801e8a04d0003c0800eed313a08801e08ebc0700001480040802d71000b64800e6387f800280800269bf0da8803c08013f90019b0800204667c00a22f33f80210080085d04850883d808015670036e8800a02f9340042080086900ac8080de080337300bdb48078080022d0076ec809806e75c0042,
  0x8002cf031608809221b9fc0016081106b00103880323219f4000608006ad043d68805203d7ac007a087c29700004080340de40800440328f000120800e21388de480280800191024b948008080062f01a7a481f085d27400441d4724006408039b3004cec80e406039c0098876c4c006a02d99000b00805083003af0800a0ab033d00000c8134398fbc01363d08780032080534b016a2c80120801a6b0435808004080ba79001b1880141079500006509d4400be3c7ff8005a2ce6ec00c20d3e10009453f5c8018e02824402da83623800980803e8102a398800a4e0c0c00147a5414000c01cd9c0046080004f08000e903e7490044655600000606f3bc004c0800bc307ce3c800e49a3c0000c01af68002aa12fb4002a0801f0f003580800a08001bb03c9548018be874400fc08009eb0051cc80e0,
  0x8000590a74a0801008022db000780804808609650000308104204e3800100800935003528806008001070800481022189003218b60c00821c82a003025fece400f60814a3500073080be080fef500029480a808011050538d480de03d15800e608002950194ec804e086514f00004080420b7974003c080034700736c80220800029add4808042080009d080028710fe55000808377d1000734800a0800943007368801a01f81c008e080e951000ca8802c15a3d00078080300d0013c0804c08009f7057af880aa41369c008208000174bc5d080fc0800ef94eeb0880d8c14388021219b95c024a019e90001408236230009288078080244300a3a8809c456fa0008401ba7800780fd298000a08004630bea4c802410aeec000608000df0c71408008069c10001c080014b08004070354a900140816a4100019080e80800cfb004e0080321bd1e400120800175009b7880366d0714003608005a714f36080c4,
  0x81c9750007c8813811ba88001e08000e5061aac802408389630002948014080774b00f76c80300c0124001608002f9011490805c01e868004e08004930ce23480540763dc00220910d1700003080200801279002030804819ba0001b6036664000a04998000080ced70002e08022310124748006080011b4a38c8802667f63c005a0839e0f0004488006066ca4007208000c7080011901926900ae085bf40016afad3000da08f63c00ee080006d08000a32a7b01015c080c029000828823c0800dcd017750800c05c228002e080017f7d9f6480329ea238003c089694f000080802a080681701859c804e080154311f3b080ac080050b013e48800e080098f0174dc8028142bcc005a051348001a08002f505314c81980800f7f000eb481060800a391b6a988044081b407000520809a0800265007af4801e0f2e50005603a5ec00100ba1d4001e05899800e0052d180024,
  0x9ef10005408009fd003558801a08d5f5500002c800602f2d8003c049b10002a08023dd00127c804c081b6af00123c8020080c065000154804e080178d159cc8803408000b547ee60801e080139101253480aa598030000a26e4f400620acef8001e8d6f8c00520800137028cf88096423d44005c080cb170005bc806a0d5d20002c093119100003883b40800bcf0037a082f80800101080043f01b7b10020084491b000130801e0b8dfcd000004805208002a1079e90808c083070d00054880d847fe280016080025f0800359012565001a87a8380004080cc910029a0806601fdf4006204b83000060552d40046824a18003207ed0c002e18a33800140802fa50323f08040080013300d5f0800e080795d012b5c801008248e30001d48060080009d3f6414806208003ad3dcf108010080aaef00273080320c92ec00043486e4016e080fd51002b08801e04665c00484c07ac0372,
  0x8008ad127dc8807c72162000380800683006370801608002bdaef81c800cd2336c003c080085f01727481e00801d0902232c81ec7bf06c00b0080094f09408480043085bc00ea080127d0061208140080dded00016080e2441edc00e4080015d0993fc800801deac001608017e10670f8806208c3e1b000014802a496dc0006008000a30e0180800636cbec0004552f8400540800067080044903912d000208007eb0800829002d41002408006410029688022080150b00f3548008095774000a4e52b00038080062300b3e0806611fc74001822644400220806c3100ace0801a85c78400880803aeb00e13c806e0d2dc0010608044f9018cb483e4081b4ff00051c802c086a28b00003480ca312a80002408000bf08002b301dcb9005c1c5b80000c08035ef00bc08803c081a0ff001490801e04ab34001e556348002203e19c0014023374000c9f31ac001e18c6f80004,
  0x1cff8005a1d927400140762340048d0d15c00b81a09c4006e08001b7133ac081809002c002aa080df3d000174801808839a7000084801e08002b3059400802a08118c00301041b4000e0c61d000060278a4004820146c001208000830297108034080022d027948803e09e3840034080050902ae4c800e1e1c58008808003df1a4df880800fda08037808003a908003ad0156090028088cc93000078806e080737f00026c82700802659000c74800408006df0692f480603af71c0032082aacf0000b0801c080cef50005b8800c202f800036080b417004a1c80029a1a50001629dabc00060808ad70001c8800c080aef5006cc0800c033cd8005a25f59c00a2080c9190042f0806c0800b4700634880420800a390fffe480060805449004578806208033cb00095c804c98ab04000e0806b890098f0801c5ca738002c062ec0000a080a2d1001614804a,
  0x800d2100536880c4080007fb94d8080c610d82c00325eaa5000160807ba9002a6c8020082f87b00004c801001afdc002c0802da10007c4801008023030717fc805008492df0000a4804c15aaac01b80840ec00880947dc004e08008f55448d882ca0800bc30055a481dc0805b25001d6c801e080139f00b330801e503e3c00221069b00026a1af7c00580800043051a5c803c08002bd0188c4801a74fde8000601fe64002a0b712800a6898854000e1d5340003a0810b61004fec801e0800029080004358b6f1002628e5e400186ce85400d24f37f000c409a758009c0805c470163b080f00808c7b000cf081fa08382ff0001cc802205b36800c60d4c1c00140576ec00060802395044b48807e0c2ea07000004800608128a5002170800a0814831000a1480020802db506893880c408006a304d5b081563bd95401da32cbb00032215684003a,
  0x658d48003c0805d79001d30800a3295a400140800841003194801008008e10069b480cc080028d19893c8072080037702a138803803d77800280800a6101f3688092080ff7f000514805e08000c508002d702f8390212080159b004b5c813e080007108000fb37da69013e076444004e08001df1152808028493110000c082c699000438805c0800c830462e08184081252100034880300801619001668803208001912bc214800a0819c8d000180801e08154510000e4800c4fae5c003c080002b1a93ac805a080010f04a100804e87bcc4000c08002ef5b7ebc800c0801e89010d048048081118300018c803c03be44002408004438d5e14806c08011c300cd5c802008050350056a4801c08666c70000848002080665b000550804e080ca93002efc858e08000970495988090481d08003008010250538d88030084153d0000c88018080efdb000c88801052c308001e090eac001e0800373bc78708050ac87d0005e027bf400a84ec96c003e,
  0x8006f19e7d3482883ef5cc02d6a65bb000f002cff0003608005a700b7f4807009333b100003c804e4d58d80024343e000042080058f025044806608010bb0014708056a76eb40082080006b080013d1d4f010072032c4c0002085b10b000038800a05ca840026081ceb500014880160955bc000e05a890007c1de8480030080a5e9003c78800c901800000c08015cd02b5a880e601e7fc004c0818233000c6c80b609ed8bb000008801c08132af0005a08186080048b774e1c80d208038cf00159081700964f00048080268f004c4080180805f350005308036083332b00019c800a32319000f201f0cc01fc9b903400ec080b2ff0003dc800408099170095dc80020800425011f308030080028d02a59080c4080187f198df880ae0d0734001a06b258002e083877d0007bc80da080108507ec588072080688700047c80489bca14001e76d7c8003a0800269080030100dbfd003e,
  0x8147b30014108044099ba8043801cbe8005a08077410183ec80460c9138000c0800ae5006c608042710a0c000c0807d030016ec8096649e7800420800d79017e5c802a0804b1f0218408020080016f0e6200801e3fd46c00640800059436c448006080027709b4f0803208213830002cc80106767dc005a4bb208005608024af0b67c480a0084a09900021c80180a9ee40018087504d0001bc800c8d04140096081880b000618808c0813ecb001090801802a6e0002e080061700db248066080024b84cf78801e0838f6f00008481fa0515c8044ec78ef4004a081248b000428800a0d755c001208001eb2ae4608084080033d04711880260800a6700f70c80100d4874003608098e3000240807a08086d70002b4803608001e7024160801612e4cc000e143e7800100800527009588803c1680000002029fb4006008baa1f000034805e0802e7f0097808014080a52b00438880c6,
  0x80c81d00031880da0800b23097c4c801c27f114003008017cb002b44801e0b7f90012c0800503a03f38800223ac44003408051d300216c80420800065238a88803808001c1012158807c0833a0001e01eedc00140e245c00de08027ef009ec080122c94f401f603d3b001d402734800185cba8800aa08522d10000ac800c080421f00a96c804608015290364e08074400fd800ae432f0400cc080871f002494800c4445bc0004080bd61001d64803c3f4a4c0014080028d00578c80780c21bc00f4082a3c700009c8024d5b8140012647280003c080854f0024d880aa084e929000074802e080101f00406880740848407000070801c080d55f000dc88084,
]

theorem S0 : RSFrame.seg 52999955000000 52999955997520 0x410400000110500114000114100000414410014410104104000000114104010454144045514455540414515104515514555551514514544515414515555504155501114515154110514505514554515544514554554555555555554154555515515554555555554515555555554515155411555555514555555555555555555554555555555554555545555515555555555515555555555555555555555555555555555555555555555555555551545555515155555555555555555555555555555555515545515555555555554555555155555555555555555555555555555555555545555555555555554555555545554555555555555555554555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999954991808 0x0 D0 8613 = true := by decide +kernel

theorem F : RSFrame.finOK 52999955000000 52999956000000 52999955997520 0x410400000110500114000114100000414410014410104104000000114104010454144045514455540414515104515514555551514514544515414515555504155501114515154110514505514554515544514554554555555555554154555515515554555555554515555555554515155411555555514555555555555555555554555555555554555545555515555555555515555555555555555555555555555555555555555555555555555551545555515155555555555555555555555555555555515545515555555555554555555155555555555555555555555555555555555545555555555555554555555545554555555555555555554555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999955 * 1000000 ≤ n → n < 52999956 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999955000000 52999954991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999955 <= b) (hhi : b < 52999956) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999955 52999956 RSData.cov b hb hlo hhi
