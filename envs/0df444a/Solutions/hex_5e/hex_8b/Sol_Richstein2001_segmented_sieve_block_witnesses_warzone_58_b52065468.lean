-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065468
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:11:56.065871+00:00
-- url     : https://prove2.me/submissions/d46bbfce-a3fc-4a79-906b-1980dc4efaf0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065468. Every even n in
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
  0x80006b03c14c803cc15c7c000608004e12dcb988012080010d011af480060800329038fc8800412d470004a7cf654000608039eb00137080460803145000cfc803809d84400ea1b752000040800293005f58800c0800b1b07fe008060023dc0000c14d7f8001e08006830e4924801e0803143001710843808007bb568bc083a80800463006150805408090170002b88044140b4000122d460c003404a6dc0044080014b07de9480220800e572afc78802a08018f505e56c80540801073004314805c08041f3006bbc800c080d92500573480060807735018370800608008db13cc6c803c08200f900016c8006080064d0e9c0080280803d7505bd10817a0804f190047ac80020800c6100bc488096080020b19bcac802a104f18000c02816000100800c2f573f0080440e93a8004233f46c00dc7d8dc4004401c6b4001e08069c101e658801c0684c0005c0802afb0408b8801c08000710800101039d51162c,
  0x80006d024a388078937d88000e8e5fec0036089ba00190b8f2c000260805683025904803a08033ad004500803209db8c011e33c7e0000e082688d00059c8052080021d13bd20808408001f7138888802a09783c005408000b502cf1c8050251ce401cc426a740278083da210000dc809a091ec0003c91a4a8001408004b108006cd00322100e2080144d0687cc813a080a6ff00b078804c08271510002d0800e1b597400d80832cc90002e480ca0820ee7000090802a4f34c400fe08015d7004660810e11d05c002e039e2800080800f53002c6880460857f6500005480380800cb5131fbc804c1bd224047408002bd02f19c8008d498b4004610908000a8080db73000ff0806ebd6cbc0076020ce8000e08001f7018124800a080eb010005b88042080468b000714800208006b903df90800c0800c5b02463880940800119073b90837a0804adb00a564800c03be64000c,
  0xb374c8002c08016f70011208096080189b007aa4807c080103f18a8b48038080465d0024ac827cb0ea140052080059f02775081320801273097e54803208021f10009e880540800f17181600805801a3100026536c8c004605b878003279975c014404816c00f6080686301382081a8045a50015e394c640046080115f033258802a080065500414c805a080a76f000c00806203d814006a080b23f0001f880484d4e28005408004690085b0807238b764005c2d215c004008089ef00183c809208090b90005f081720800445004254811608003cb004120801009ffc000a8cf489000140a8ad80012081830b001cfc802208008f5001e6080740800115080cc880040560d0001a080dc9d0020bc808402932c023a4e394001000e5d40020c0eb688000a0800c5f0449dc802a0803023000e408038258730001c08c1e29000048805c01a8600004,
  0x305880006080033d17694c80aa03abc800840800e590253f0800c0879099000098803426661000300800049783a50c14002603002a01227b000120801b3100097c806a080002b080003b1b52f9003608009250097bc801a0801f99007978805e09676ad00000c803c2fd33c0006080660701db388018bec4e8002a080970d000264800629f5680014080095f0046a08082080002508001370aed4504449b9d54005008000c108001cd0555ed002a080166f2b7ea080640821e4d0011e8800e3626a4006608008bd0659f0800a0800fe9002e2c806e11684000040800043080058f05f9b9013e0800f4d03507c80d2bef998034eda1534001808034ff00081c80120800fef3d696880020800305070dfc800c057334001e08007eb59c7d080240800511012688800c08013bb0016f0800608118db001984802a080038b073690805808008290038a08066080008b02dec4802008f5a6100001c801e908c1800601760c8001808000b5c7a7088058,
  0x8002cf2a0cfc80080f66ec00a80824a33001004801c080978700606c801a0803d2d000628802e0802e97035afc803cbcf55c000203d0c00030080006b04772080220686040024081b059000474802a0800fa104a700804e0806c59000384800c0bb3ec002605aa00000a179814000c3952140002083f53b000170801e08001cf0cd60c81d4080c9b5002eac81980e75a4004e0800871001a20802e4b5c4c0012108a20001a17674c002a080023b08004d500b10900400802fed00556882903be6d80378166d480004036780000c77e6f8001e4c335c000608006fb1cd22080121337f4003c0801c2d0e0e8c800608213cb00028880240800cb90013b0800c0b440800060808a1900b19c80980801d7d009704803408003df01d9dc800208003470053908064080040f108018801e080198103d434802407478400620224e0000408000ad08003350595c90050019cb800a0,
  0x70e440166080023300e1d880200802135002e28803a080cf890005c4801a203210046208007e1005ce4811a0aede0d000008804217a0c4002a021160001c7069380056073094003a080364d003888804808005cb0ccd68804a0861cdf00007c80460c7ea800aa8f7d04021607d698001001fd58002aadcdfc000c0801ad50016a480425aab780018a54ff8002004e898000a0800da37bc81c804a08008e90dd4d08232080024b08006cd00d2b5002a08380800320826fdb000ed483f01c3acc028e0800655013918801c67146000201d31e00024082d6d7000118800a080004308001cf5303f500080801e1300680c80360802a65040b9881000533e8000608006c55e512c807484f92c000a080013300e100800296ce6c0034080464301b924803002d114000c1743cc00180cd92c003c11274c04d0c590a4046c087edbb00015c800c,
  0x822acf0011d4801c1dc16c007a12c4b8003c080325900ab1080ac019ba8004e22274400026d6268001e080312d00b01480b808005c90052ec80142b171c00100800cc7002cac805a08059ed000390801808002f55f93a080202c16e0001c080808d01561881140800d3f04e180800608002ef0800577006fcd007a0800d2d453e80800a90c63c00067957e0000e1e0a840016081023d001038803601ceb400840800137029b44802a080619300033080c60802a13000b0480861d4d4800d0080050b537558824c080002b080016f0c9181023a3480b401bc02250c01e0080112d000d14819e0338e80002080085f003c64801e0801d6304bed8802a080281b0c728c803a47f13000080ac28000180801c4b003010804c1be7d8000208033ad025954800c47402c000c0806b9500112c801c080062f00786c80260800b5106ef0080180ec4d000360197ec004008000d30800511028fa50020,
  0x8010c90072908002181ec4000a0803b39019578802604f084006608000ef03b42080180845193000130801c0899aeb0000d880382d3f68001808032e90014d8800a080123100737480782a7d640288299b2c000e07adb800245e0e200054043d18009c10a180002a0bdb5b9000004803c0c673e7000004806a08003d7008d6080540a35a8009214d9dc03665271f80118080008b080011b05734901640803b7b0006b08028080003b0dec00805601f16c0064a7367c0020816a340006084c361000040800a0800e4b5b66bc80723256c800660fa524016e080260500c8a0802a031a940008080bdef0079f4800c16a86c0046039948009e074fa400d008192370000fc81e2141428004e08031ff0006ac8054080009708005810481cd005808001152a498c80b6ae2cc800fc080060d002a2083f6081afed00088c800408002813251dc801e080629b008af0806e,
  0x80277f015ba080180800fd942efd080783598800006080064d02184c80380803565019d9c804208064930048808052933504006c08020e300d8cc80204975cc00640804a5d039edc833e0802b4f001280806a080e4170001d4804a0865df7000188806c08000c54a95c0800407f84800064010dc003e2557f0000608008330075348010080788500866480b034ad6400d017714403625e1bc0003a080021d00af5c803e0800329004b70801808004eb057020802808003fd0666908020080094d1bb930803405d9d80062080013308009a900d305003c0800ac10a643c80460801a1101752080a808014b108ba70811a080009d20e4dc830e08023e309544080120802a2f061abc8004083157d00057c80300801871000ef48002080f5cf0003d0803ac7cbb4003c08036400a80816e7300047480260805551001268800a026b14000e080177b0576f8829e08008410d8f3c813e0800b3f38a540810e27e4e4000c1ddc6c007e,
  0x80006111b2808006080ee1900017c80360805d6d0023a8801c783e10007408068ef001f58811e20a69c037a2d68780382080059f042e34800808000670800283188e55001c083b9e7000444803684ea000044080175d003db8804808022e1001168800c0801e25005f30801e03581c001c39c56400440800ad9005d34808201c4d0002a566154001208149db0019c8801406b3f000180800f3161060080d68be45c00cc1de4640026080062f004c90800a080c551000fb4807808001b1068c7c800c15f96c005001af9c009c0a5494008806f7740006080c6850005a08078080052903093080200c74f001b6080084100e27c816608000a701960880ae0b03dc0098080a7b10068bc81b408005f30431ac80020b8d0000300800ceb50b5e0808e62d804001a08011ef162890801608000a70151bc832a05e290005c080f0a300047880d8080faed001ad8806008026690091d88004,
  0x772540040273c84001e0f21d80234080115f009ff0822a0cb6fc001c66ceac00d208056ff0198c0808a0800aa900627c800208004eb014ac880fa6148740012339510001a080828100103480d8019ec400700800b291f7f4c8008080305500bc5c809004523c00180cd6a23000004806408005ab0d78ec8014025144000c01d25400220343e001b608001750417b4802a0800c0b0229e08090622d40000204c8ec00a80805567000a7c8006085de4d0001a08060032d20001806c55003640800a493cb44881ce0800d0303930c8030058bb4003e321470004e54bdf4002a08002cf00a4c0803001d2a000460802a7300183c806e080ddab00144881000800233014e9882700f6ca800740800e21748db0800aa2e46c000e08009fd8c7e00801e119e24003a0804459006db080180820e0d0002a0801a1168f4001c05496c001a,
  0x19b814020806b6940014150fec0054080468d00ee94804802fbfc005a0850bb70003988058355608000646d9ac004a080062305dc58800a560cf4001a08100a50010a0801008006b93fb8808032080149f065644803408000490b6004808a080001708000a30b856100c608234c700008484a02eb80c00ba080018d00f4a0800c02e388001c01aa30000c333b28001808000df0157c8801e08002e328881c8032984e48000a08003df02e04480e00652e400960800443166558813808011a709acb8815c080021d08004d500d901006439d3c8001e0800035171ffc8006080081500f99080240262c800020fac4c0084081e71f00012480c608083e9000770807e9de1ac00d208007131af050804c038cb800120805723001fec809c071b5c000e039aa0001608303af000084801208000a305eb90802a362a9c00ae080038b080044900cd2100020809a250015f480a0080044339ff6c8104,
  0x26bc800066e38a400ae080169700471080380811b21000140800c08083d70068c88028020dd80014080006b2c717080307c8c100078080013d00bea0801e031e5c00342b196401b0431904001e0400e0000815127000062510b4001e0803f79004a68804c080010d0f8c70804a06503c00dc08e9765000024814608069bb00026884600cf018006e10ac6c001c8555c4007e08015cd0129d880a20ab84c00a401a6d400240c740c0058082f2130000fc8018117dd4003053703c000207c4500030080035f0642d0812602602400c40800f070a196480120802ccb00c2e8800281d1fc00d61023d8006e7868fc006c8e99fc00a802308c00580ddf64005408059b100096c80260801093003d40803065f26004de193f8c013e2f4ac80026056c0c00482797ac0138,
  0x32514005c080249b000914827601f3a0023a121f0c0114164dd4047a08035510154708036080eb07000eb4803c0c9533500000480160800065029040801e08da2c000206ee0000100804ad5000a2080240383b8000608120950004748018168354002421258c001226361000140bbd18002808002f9076248803e0af8ac00461c3d100012080009d03e9c48020080241700259480160804297000720806285726c003a0560280002019924000a2d2c10001412afe8000a2ba64c00c608006a1158658800208018e5051fa48022383e80003008318dd000360807e3e4d8c002c0863517000224804808002ab08003f500c605024c05561c00d20e2d00058c080033b0cca68803e0810655001dfc800a1aa708003603a83c00240a3ddc006c047db400560988a43000020804624204c000c0801b6b0214448072,
  0x80095f07ced481481f8324000c067d7c001808082d5002cf48026080022d0cfa00802a080545300034c8090b45da40048080e143000104800abcb038000c0802029058fb08014abf418000c04da10001008002770b5770802611915c0004084c6c009c082cf2f00027c8110080017f01048c803c065e3c007c08000650bea0480300cf0cc00560800cfb6df23880040806c77001140828808000f100f2d0836006477002ca0803b2102555480d80593dc007208c4c03000018801ac3d43c000a03630000440800fb301b428802a080159b002cfc8004080265302d774806008006ad004df4806e080198108eb80803017e960001207f1fc005a020b48001e0804165008c8c800a08005d1320b68800208674b900020c800c6792340076080025f0070b080203a37b0007c0800e5700a788805a0805c1d016b24803808023d5015b84803008020a1001444800c08020e3000a9c804c,
  0x8b7f010000608008cfaf30000a08006df4ba5b480b6080031d02a79080c40943c5100001880aa0802ce9002e3c80660989305000028801634017c0002080047f008f08802408004d574261080a8051e60007008034ff0012c080260801433076a14802e4e69a800300894a800f60805563028914825424b21c002808279dd00071480f601c27801022e7a9c03c608018e501b2288024080026509abf0801208006d301c4c48020082af9500008c801202090800227c5a440080085cd47000064803a08002c508004c100fd510002409624000c08001f300eec48006064478001801a738003a036ccc003e0803e0f03002880c0294d28001c08016b515fa508032080bbdb0002148052080010d0a07888146080068300ec548046043530004476fee80004083d355000120808c080d1810001288280080452b000c78807a08532d500020c811e0c1728011c43fbe003880dbc3000b6,
  0x8010bb004b788014035c00003c0800eb90482388012080217d1239d4805208003717b96c0801e080025101818c801208002831063e0805401ccf800080802063006608803a08000b504cecc805a0859f9b00018080b0095ae0007c01a7a8010808000ad04321881a608932c001c118cd40020081542b000a0c806a080360501608080660800bfb00429c8014a09d24016802a96401b608006a3475f9081f219a73401380800bb902919480ea08001373c8cd8800a08012b300ebbc8018bbd8a400ec0630dc004c0469ec001408005d108009c70029a500340d4dcc00060800061025938801808002331770188012080116f014e748002081049900058080b20812b87001374803c01e03c00780806fe3000834806206683000486ccaa0009a125dfc03aabc6618013c0800cb3069720814603e36c00047220dc0060124e0c009c08006850022ec80dac359e00040,
  0x8007f7007f50800cad39880044080220900409080646c1db8005a02a9fc00080c7a2400ac44f7cc0008064334013e08102bf000c2080a20643fc000c2470dc00ee029838004e0e181c00600b217c010a080121f0099e883a21a70d40040404f64006c080009d08001bb0f000d003c1fe144001a0b395000340d7b68015608034e1000e948056435110002408083210027288004080050900966080601fa2e0000e081cbdf00176c803c7f71440004080011900f15c8024a9bf5400060803209000ed080180705c00096080016700ed54805007129c001e045fc8000a0805c3300033c80020288200022bd9414005a264ca8020c0800821035e90826408004b14db31883225b87d4004206f000004a026fcc00ac0e88cc000808003d73cd40c807eab888800465afc9c002a,
  0x18de9c000608000c50b4f78800c6c1e900042080730d000a2c804801ad24001e0800ae51a7a20800c08067e50004f88012272d9c003c04d79c007a99e368032a080092f003b8c8190080470f016a6480da0800be1026390800a0839ca300012c8044082bb070000c480643b47d4002a08005ad007b4880180801993002f28807206573c001e352128001e08000b5080031d05471500ae084c72d0001b0801417f258003c0dff10001c080cf9b000438806e46706c00a8080016704562c802a08004250398c8801608001b7060c2481ac112cf4002a080060d00548080340802ccf000af881440811fdd001cb081a63923bc002208000d3038100802c7faba800362741fc001ccf9324000c08006cd15a47c80a80fcabc01ac1a293400520203a000c21169cc030c900d9c003003bd14000a08004a9066c30802a08001af0107c4808a1368d8003c,
  0x80007f08002b304e7c9003c201840002694cfac004c5401d400080213d400a2d2e7e8003a08010f1000d44805008052970157dc802e080010f0122e8800c0800251017e80803008020ed08e7a080420ab8d9100000c80ae038ac0022a08002b309758c807e08009a3447ef0802e03f9cc00240927c6f00003c80780800013260afc803608000a318c3f08014080183b09a4d8807e08352ab0000dc80540e8f4c001e0823f0b00006880d2080eab3000964804c080029505b98c803ccc8f1c00480802c0f04ad9c801208005659cf180802a081ca0300045c808a08009e3003d68805a0802597003e1c80a45f494c04c208038cf0122d8802e08017e1019fd4803c08013ed04cc2c80c20801cc90181408156057754003a08e450f000060800c0804e350004c880060861bd300012c801e04f740001408014e7002af880340800373080037700a171001e0800407005fac80dad42240004e08112cf00011c800c083f8690002e48018036b840064,
  0x810e1f00024c809c08004d5009384801a08008534f84008006527e840040082f38f000054806c02f52c00da154e38017208059990003848152c52160033408070bb006558803e08000c50500b4801e080013703ee408004081ab8b0003d8805608c287f00001480340a2abb100000c805601b368000c080007104f6a0807c0800b89008148801a08000ad08001b7258f8d0028031d1c00120800bcb0a3140803e1ee72c0016025c68016408001a512923080a6089f0f500006c80140c3f5b90000048130080363b0348cc816a0cab98007824d8f8000c080493d012460801c0e79780048080014b9c58f880060800c6d02b98c800665a3c00008080020b0a4b7080b440e5c8008e0ba834004e30bc10033e0804a39006c9481c207f370014a09934c00280c6dec00205293ac000408000950bcde48036a94ce800020805ca700043480b47b263c000a0806c670002288060,
  0x3fa2cc004e029d6000f22e7bfc00069ca670008408000670800251051fb9000a083be9f00003c804877d6b40038406ef400221b8f1000422542a400380800be10014cc809c080267b01bb5c804e0800509006a48803c080044307ee9080180e636000c401b9d80002c6f994012c38ee4c017a080064d002c4880b453a76003121279e4006a270df8001e164004000c0800ffd0696e4800c08003550316a4800e7f3720006442a5d8000c04efc000660316bc002a0800e7130bbe0800e070034001018e8ec00c2080139d017ea0834c081f7800080c04b8001c03db0000480465f00054959148001a9a063c0004080034701397480d21fdb9800562b83ec001c0800cbb02ca3c80180801a5100fb64804204d970001408007c30a9af8802408036b900f9e0801c08007557ebe38801e,
  0x3990800060807e9b007b2c8010080245f032064809608047170041a0805a080002f054eac837208000898ca228800808005150042b8808e08024bb052b6c804e080026b08003f5021fc100302c4ae0002c056578000c1b62b001360813b250005048140332e0c043808866e7000044800a710a000018080041b03c5d08020080065b29ee1080183433a000061aa61c00120801ec500193080040802fab03a24880268a3fa40012d8e098004022ee8800441c7e1000162977bc009e0748d80028377238000c01d52000480800e59001170801ac1210400040803a03016c8c80122ff4f00008080085d0024e080ac22a3b800080800be9009268801c080e2ff0036c080662b71cc003c0800c910142448104195dac0126180ed8002208040db00e85c807e08004fd04c90880aa0847d6b00011c8406080645d0015a8807231f38c003c029e7401f8,
  0x800eb71b7b00805008d4a000540800dc70ab71880429e3e64000a0410a0001edbf2040002080183702e2e0805808562a30000f08080055a3000100804a1d030270802c0800eed004e5880340803161042f9080025f09b4009c0fa5d40036dbf90800421d77040016533838001808005d5080d48804208041cb006144800e081275b00014880220800f0d000ffc8060080386f018f54804a09de4a1000010808e080335b0008ac804e08004bd00cac8802a080d8370001a48068515ad400d81248dc01c208000111f1a80801ed72b5c04e608006fb00eac880180800af3009c288018080067f011f4880160801655007adc80d8084c32b000294802c08004a908004bd007f05000a0997b0002c0800b6f01188880e20803b53000a74801e798e58006022b168000c080017b014e2080d4085b8a900008880601376a8000a989874000c10f71c004208087c70003188014080036d03a0a080b4,
  0x7e3af80044552d1000340804e79006c7880060800c830030fc824c08080ad00b8d480f608003f500f10880140800a850434308208042f00017a08015c108826c8168057e1c000830a304000a17f4a80044080743f0002f0803c0211a8001808532270000688064068d600014277ac80024080051b16d110810608280970003fc80ae08006079b275880b43cc6600014216898002e081fa690000b4800e9e5b4000f6080033701e76c800a0800c110189c0802c0807895002a6880120800cf10bff0c803c17e9c40012080e8bd000e3880b8080607301b4c880560801b55011e7c800c1473a4004e02703800485f5658001e884ee40006080161b01da80800a2cea04002c08168d100025c809c0801c450027648016080003d08001b7076891001808004812d3a8080140aa9f80042adb6b4003a5306a00324019ea805a8080008302dd4880581e4548000c,
  0x840000020081b697000740808208000bf02c79c80a408013d90333d4804010000138f9b74809e08b6780216088679b00003485d00beb5d700000480341d2b54004e08002bd037e78800608002ab00f6fc8086080281f01799080dc0800f7f002a18803824cc6800240807295001820801008016af01c5c08068026810003028fd9000280802eb70006c080380800c6d006170808e087a10b0000b4801408000a708003970792d5000413c01400300401940084080ce47000bdc8036080492b012f90809008006a3088410808a08001c928869c80da08024050097e88036301e2c03660800b03011f90806a1000025080003b162d8d010a0800685d2f3088198081eb6b0006388138da2e9800540803fe9058b20800c08053f30030e8805a09063bd0000148046080a41d0007f880840804771013c80806c08023b10442c8803c08006fd03f750800c433f68000201cd44002e084f2c5000258809002cf58006c0801345000cc080660800115ccfc9c801e,
  0x800ed1007ab081901b8c70000c22db98005cb793e000c0020ae001e059e42000040800773007c088006082b64f000114800e0802737007e10802208000f1080544801401aa44000a08002f5253a10803c080074f0726a88060080004306afc880a2080440b00d32c808c2dd19c0048080175d000ac4800c0819f03001c4c80ae10f86803b89ab528006e08000e5080028d02236d007c2d87cc0498085706100030c803008018a700a83c80385cd844005a0807e29000260805e0a66df500000c801808000e9ab612c8012033810000874980000040ad9b8001e0845c55000084802a9e2db800600801f9d001518800e200a040030080082300cbbc80060803277018160802408001d30085b880240810c33004d3080180804b1f01cd20807e08001cd01214c80360807a1b0012f880b88f7468000e0808587010e44800a08e01d30000188078192ac8001a0454c400180800329ad8c548082,
  0xa311800ea037c0400163addd8001e08006f74eb7548032088344900002880a203847c0046080012508002690d4bf900480c169800540635400060080085d011b8080bc08025cf081788808808000d30ddf5880fc080045d3bc400819e080ff1d0011dc809c081cc8b0010a48078080142104473c800e02d580003c080def1000aa880120337b40064080478300180c81340800335014d5c837c89e8fc0014bc6fb4002408001c1080037301ed0500041b5a2400a2080040908820080c808008f90cc9d08012080bcab000f948010c011ac0042083e077000138809c0808015000c308008080074587806080667b2bf400fa08015b50196e080a808006111f9e308180085470015008001330104d0803e67fd2c0030697f64002a080a65d000280800c0800581024fc88028058788009c080075100bb20802005b3600034119f5800ec11b72000fc0810d23000118802808000490424c88044,
  0x80cb09000420801a08008dd00572c805225b40800800800dd5003ec8816e52d3ec003a080033b08003f100ae4900260800755076fac807608005bf35ee0080e0080e7d7004940800a0e1e3400020803541003928800a08003590800647006e95003808001f30bd40c803021bffc000a0800a938e2810807e080035b00620480b4075f0c02de0809aeb000bf080789ec9e000220818ded00011480a83668ac003e0800af30182b080280593400066afb6fc00ce0806f0d01a88883849d337001440f8f68003c0c4c90007e080794b0032148004080016f00e7e4802408064430012fc805c0801e4f000d64802a080156b2653a8801c080013d080083f010741004e08a714000c08053e90004148026080353b0008c0808208024670088a48084134c3400061ec588001e08062e9000b348036081a219000300808c385bc8023a02d97c019c04a154006801a834000408001f70b766c8012080005304e0c0802c,
  0x8021b50007788022041634005002d124001608009ef045168800805db1800340630c00086080990d001d4481560930f800041b9a800012046fec001e96f0600006080a577000b4c803808006d3020284800603e288004e081d7910003f4802808b1c400184d355c001408441850002b48024088f55d0000448016080424300276080e4020a18021e4a608c016008010930b2ecc80aa08002b30100a8814202b22401a408013451057bc80141c7c9c00069ecb18000c0742f000e40b2a4800760800be145c98481f853718c007a0800e6b1bfec880120891c39000074807e08004191e94a8804c08004c119cfe08132080038f011544800c08000591462bc803e0810181000a88800630dd9c004e080b80f000a4080520802f4508befc80cc0803daf001fec81c8080076d02450480b6080684b003b98801edbafb4020a080009d06fde8809c082789b0005008250,
  0x84b49f0000348022080006b08002cf07cd710048080055d003840805003fb6000e4aee6c800220808be10004a4800208070ab0018d080281148400006430134002005708c0046063408000603018c0014080b39b002a74800a080357b009ae08068084f0db000130804280dc640064080144d0012cc80840802c69000b0480860800469019090809628081c00b209fde0013e3338940032100001d45dd008154084c4bd000258853a086dc9900002481621b8b200024525d3800241f323000086c718000120800ed1004484800c718d5c001eb583980012080003b080004906c3a5000a08007d300c210802605515c001608079b7009b28804e07ee1c0014080026502cabc811e7e74880074195410001c01a6e8018c080283f02cb20802608070ff00059c8048097544007216bce00132cc62540514025944000e0800067080010d0279890078,
  0x805a6700048c80d8033aec01801ea98c002608056b101e6b8803a080148d08eaac801e1131d8002c08020471442b0801208097eb000514816c67128c03500859ca50000d4802408598c300003480165bde2000f808036d10035f0802a080033700689c8168d34e4c0154080003b09cc0c8002081b57d0011e0800a0b12ac0026080346d0260c080040800407004cc880120a650c009209fdf71000010808e029e14003013cfbc00aa0e2b2001720800bb956ecd48098c6f0340154080e09500189c8260080181d024bfc80c4080135d070194804a080fa21000158804c08003fd058350803808008e1008480800c087d8630000388058080004f0a66f8800c2233200048463f50001804122000140801f0f008558803616ee84001608001eb5c53208260539f20000a0e445c0014080305b069b3c8006080110b003428804002ea580084080043f0033f086c208de20900004c803c,
  0x8008150027e883cc36fe8000a808004a9335890805a0cf2b4003a080064102c8f880c6087c85f000024800603be50000608010c12c2914802a080872f0017108008080029506590080120837b01000184800c08017e925952c803a23727000181d29200044a03c78001e0800c0708995480b408009550372948118050d84001e080134906538880c8305638031008507fb0000d8806007db68000c03e700005a0805fe30002ac80440803c1f000514805208000d309fa20805a88e51c002a09683a1000018803608055d90031d4807e08002810786f081b80800e75003040812c0802a25038ee880cc08002570800529010d9100420800a7f00f1848018c2b5f4001801ddac00ee17c19000320850daf0000dc819c0a6402f00000c810a0804b6d0187a0816c095118000605d7a4002ccffbcc004201ace0000a080042524564c803e0801ba7091910805295ff94000c0b12040030,
  0x8012bf0a1a6c80e65acaf0000608028bd000fd480420818cfb0000e0805e35c034001e08010b1028998806603834c02e408276c00348f8c8c000808b894005e080004308001cf16e5a10012080534b0007ec80840f34a4009c12bfc4003608005bf0bad50803853b6a0005aadf23c0072080061702b438812c01b73002b208121eb00311c81500800b655ebf8c806c08013870c616c80cc0800a6102eebc80340800565036d14804a08033d3015200802208305ef0008048008080873500283c80220800115028ae8805a4fc74c00122703900030080c9eb0002d0805a0805a010007bc8030080881b000204805c17767c0324026e64002e080031303624080540801567089c5880381abb9800b208946b10000e4802432b9d4004e08005b30a9aa080ba03408c0050080644f0129c4807e6afdf00040022f5002f40817fcb000228817a08049ab0007a4805c08018d90108948012,
  0x803bd703a698805c02e900001804b3b000360822e3b00010c804c080044f080052900ba3d0018190aac003e7acf6000300803fcd000f40801008066e3000360811c03ed6801ba089a6c022e0804645003c48800228657c005e080ee2100088880180801db7006cd88042c547bc0024129e0401626b3bc8036c08071c9000b4080f00800409005be0802c080416b000838801208000b323312c80240afc2400181eb8e400c0080122900103c800408b314000201fea0003608097d30009948024080a2950011e48034100004f3869c4800c259e9c00360276c0003c02197801a00800e35006458802e0801cb7002f9480981b9574004808086e900365c80123406d8001007fea8001a03fb6c00ae0555f800ae024f5c02c80802159083844801a04ab28002a46d7d4001c0813c0d000dd4801401bbfc0052080006d23f2e082b2,
  0x8103f9002a4080d60801147002574801808011810024fc80203acea40054080164f29d194801608067c1000a50802a14e3d4002a08005b30baaf8800613cc5c008674edf0002486e318007c080795d009cf0806c08012df001008802408001f3012f308066322e540336080135d020ef881280801145001c18801008040a30436c8805001d8480042078c44001208007f70067408022126dec001209ee08001408004e12ba93080340804ed701615880a80803ee7000438827008c1027000018803802c0d8004e485ac4000c3c968c00300a084400caa0b18002a21aa524000615fe50002a198c2c000c083f3470000bc800401ddcc0426080ae6b004fb0806808019a91087a0802408070a5000de8801ccf5fa000060803f0d0006b480082509b4001c08797ff00003c800e0803d0d0006b0803001fcf000160a848c000e0812c490002388028,
  0x80008b080068503ef19001226ac14005217c1c000381361f0005274025c006c0802db3038bd4803207e2300052b8d364002a0800359010fc8824e081241300040c80660801459008b7081680800c6d8c5940805a3918ec04d4c9e8ac0034048d4400209698a4002e0800049821220806208112b70001dc800a041e0800021721cc0040080028300f4148086080026b0fcc088004081dc5f0001b08024244f08005a0800b110faddc800c04a40c004e196440002c683c78001e064d2c002e09bf7000425d6c0c0440080326b0008cc805a08117df000158800a07428c0002080007108000a707888100880803d1f03fcf0814c739198015c08016931fa0e082200800ef943cfe080260803173000cdc801208209c3000190803a0803925000b4c800e4c9e20003a176d6c0008079ba4000a1a57b800060801475219a5c80aa1a14580294,
  0x80010104227c801a0c61900070078a500108092820026c01b128006408006ad009f008074169a180046a849a40032080e893002008818408092150007e08066718fa4006808099c700070480d205812000120801fbb04a84c800a08002b306df98803030685800b408001bb00aaa080203713e0001e08016af0048ac80160858b850001f880540893d0002a080014b08006cd012c3d00ae0ba0600078044fd0016257d7c40032020c0805b80800c83001b68801c07aee0003e1f897400240818d9d000d64805208039fb004128800e08006bb0c6dc48040080022d0ddeec800608e2c030000308006080038f007b848048087c8a900011480b41db824001201dbc8006208002230173fc800608004cd007018806a080d9ff00120c8020080134f03e974806a41b23000146b3f0800401296a8002408004e152a7c0801808022e100a830804481b52800c0,
  0x77eb4000223d70f4000604b51000780800907001980804a1ad6bc007e0cf9500004080026900dd88805aa165a4001a080769f007c00803c080c473008ca8837202ce0c0072080008908000a3043ac1002808012d11d0df0806e08016b52c701c803c23c86c00101c6ac40032039418003a045aa4030218f620028e0800a31c5cb9c803a9d62f0002ad0d304005a080006b08006d9046309002601d5c4000c055f6c004c080203300a2fc80060800b8d02a480802c0dcb58005207cb3c0072080f2270065a080060800151707f4c803e2ca8c800760878ecb0000b4801201d20800387f4878000a080049d004134801202a0600024080623b000c788018139c08007e080e6ef006a74806601cb60002608015c51b873480660800425395968801c080003b0e811080b408000bf3f3498800c71bfb00014be4b2801980af4511000008809a,
  0x9d37f40038080067f0108d4805a0807de90018e0802e400000380e29c80260a338800063df3f400180800137080018502a9dd0004080a65d00069c80f2027530001801e5e000100ebbc00072842cc4006608027c501509080860800b9b00176c80a0131f04042e044a38001009b02800020874eb10000bc8006080366b024d488022991cec0062cc15500034080118d00217880060803c650390248096bd3ff000a408000fb017d08804c08478df0001b0807a0867beb00008c801e01ce80010c08c8c8000c080032b00a050800c2bd53800060802501000b1c80f60815e510024c0846e08001b1080023905d0b500140f24d4005e0bc280001ab9a19400341b58140008423f14001872b0bc000c080071f002c3c803cd8aa44000a16d70000080804d81002090806cd440b802560800515172fbc812e08001eb04c450808203e10c0026,
  0x80063d9edbf8800c2052500034694c08004e080d9a9001014801e1c18500032080033502446c81de0802ce90156308020068230065a080051100a82c8022080093500b2c8805008412a900014880240a0cf0000a0261840002acc8f80022080003b0df4c4805476d9940018080926b007dac80300800761034bfc804e08000c10800185228661007a0804dd700436c801c081a8c300072c807406a51c003a0803c97000a088062039db400040802c0f000ffc8018037824001a0803f7d003c988004020e20000627750c00243614c40032080e7df002eb8803c08029210aab9080780800191010b8080d208001f703ab74842c630f94020a0ffb9000280800f2900d3e0800c08023c900073880060808771000864804259f56800423458dc005446e1ec0012082998000c0829f5700015081c2080106907da9c80f00a1fc400445c4c1c000a08010f101ef908006,
  0x17eb0800221d3c940006080036d02a588803e05ac940028084a8c900003c800c0a24740042080375d018ed08084080d23b0007f880023f62440046106068000c5a4c8000da1809dc00b201c098003208181f10024a48012247b2000a00cd9e000481387b00080b1d33000880800133109b00809624807c000804a14c0034080bae300531c8030060474006088bd5c001a034ef8002eb8725c00320800a97007f588078080e23d00048880344b4f5001ec03a03800aa0813e0d0000d482b6092cbb7000018817c08002a10beb20808801e63000901217d000aa2d3b8c00fa0800337006af880b608006b900c8b4806c0809f370053b480ea08018d700a8d0800c080332f013b58801c33b280000804add000120d4d1c000a0800133058ff880064d181c006c099aa400b408017b9096c848062,
  0x8027c5000cc483340800b994bb4cc802c08013f90a53448012035840004008001a5012240801e0800167cb6d0c801e0804be900be3880780684a80042153dbc003c080ac6300210c80480800dd5035de4809c0800329075fb4800234ff30010602958c00021e9c80002e08378f10000b480ea03177002c00634100036080452b005a4480101801bc0014095ef400400c5fac0092080005908000c70a001901960828fc70001ec83f61ea9e0000208001f34ae80480b208154d30000a8800c08406b70001e0805c8e002800160809b950066b48014a90d3c00240d9c240052080cff7000138801a085d8c001e0723c800401256e8000808006bb2f6b88805201b57c0024080628300c1148020080903b0080d4801eb7868000f008004a3026020808a0902361000044807e08003cb010d3081c00800d8700b73081c40807ca30007e883e2087a74000e080078d02b8e88060,
  0x22b7000660800581029aa48022027cc00006080009501e6cc802a080102104dca08066083b5df0001148044426c34001e080154900fbf0803a02268c0080084b92300009480460807bd300075080187e3ea00008100c7000460f96b4001208078a1006ba0808c0800167018598800c0f96500012b22f1c002801a3ac000608000b31f371080ae0802a9d0009cc812807fe1400a80514cc0136080062b022ea8804808002dd00da58825208043eb05079c80480802add010dc480320803d970006e0800a319764000e08025bd0148d08010080159b0031b081a6080025f21485c82fa82d9900072066f4c000c18520400280230dc0002677a40007602484c003207c79000d26515bc0040132264000e080904300db508016080018508002e3010eb5002a084047d00015080aa086135b00005c800c31f634001817c3ec004c0801f39002bbc802c,
  0x802e9303c210800640f9440008027d5400847ebe3c000409253a500002480200801073005fb48052080949f0004e0800808024f50ead30800a08001d303d98c8050062a5c003c080269f0056a4804683c958002a082e1bd0000cc80268b87d80048080068305c848806402b62000600802581002ca080960800af300be5c800e0800b6f0046d8803c56966000100801087173280801a0817cdd00028481509d8a6402920800f95009648800e0801e17008d348052083358d0002b8810e0808da700384c8410088e44b00002c80ba04ecc8005e086f78500006c80440984dc00420894ff10000708028080042ddadf00801e0236ac00601f2a8c00060282a8000c0800611266ca0802a08005d502112c80084c4e64000615af100010085aa51000030801a0200bc002808001371769348012080024b02908880380800cbb040048802840a7a801ac0801c45002db082a4081ed0f0011b8853c,
  0x81c9e700015c8038084b1b10000ec801e63ce680142080082719b8c480960800095080052f025f0900200802c59009548805a29026c007004c9bc00120800a6f01ae80800608034d3003ec48014a05f4c007803d90c0034085b00f00012c8048d1826c015001c80c00022a224000180421f000c4035fe801085ff41800062bdbbc07320801c4f0b6a48801a01cb34000c0815da900058c802a01cbe8000a0a33ba500000c802a08005270469808008080783d003170805a0828c070005fc8012080af2b0001b880720261f400120bcc30002810cbc0000c020178000608005c9003354802c5eb14c005e512808008ca862b000240810e710003f8801c081a80d00009080d8080017f080022d03f6c10020080010d01bf8080a815c95001aa0d0bac04ea08011a5001d5880c62523e4000c08008a5001c2c8056080016f2ae488800c083a9070000a08058,
  0x6351c001a08262d300010080c4080292100094880740800a99006d10804e0808dd30007dc80400afd64004e029dd800904b1cf800124b41f4004211df90000c08018d90009d880020809b5900329c80e821ba84000e1fad08004c080123100615080ce080032916ba8480400b94cc0044080032b0167e482e608016190c6000818e163bd400a803b0ec01980800e1d00250c804608009fd0016c8806e0205c402da0800cb3009138806608001b70da6c4801e080065564dac080261cc5a4004808037c900b57c800c01a224000a08004cf01594880d22e78bc007a080f5210001a0805808ac80100003080060385d4001e04ed98014a0800373301a1c8024022b54004a080889100fc9880062f88c400180c0d0470000048022080ac270003d8848808004270047d880426530d400360800a610062688046054c6c009e0217f0003a5045dc0054,
  0x802e030008ac806e08bcc2100002880400800de7002ec88038083d3e50000c8805a0802821001f048016080199904c488804e02d924001e0806a9300f0f08044080061f196c8883360801e8902489c81b0a834f40012020eb801f6c7044c001e08047fb023df0800808001df0e290080460801391000d5c806203563001721165bc00420804111010848804e01e7d4007e033c90000c08012bf001428803e0b3d640064083ebeb0000e4803008007cf506d24800e60287800ea062dac00349d42d400aa0805dd700138880c602c2ac00ca0800c950019c880e0083066100023882880802be7000f58836c433580000c73566800540807825000ac0801808019930150d08016080059f16c77c807a08052a500067080344668480036080d6e1002fc48014089d7ad000034800c057544005e0834159000420801806723000500815ad9000a7080de415a8c003a0486600036,
  0x3a1e4003c07a434003c0801ca3086b8480a00800d1f06825c804a01ca08000c080417b0009b080de08391f10001948070080e5a300015c801a080154100e7e082aa644e4401104721a402106c81ec0124083faa500020480120801eef00222080600801d410da2e0801408006bb01fc788042082061d0009f4801e3ed508003c02f14000060800cfb033964802a0820c090004a08046080108713d9948008080b91d0042f48004082446300006c803808006cd0027c48076aac9a0003608006b900d25480bc08002a505e8bc813e146c00002e080061f06cef48006ab89e800140801a030577108018080229f09cbc0807c080bed9000a6883380800ab545b2d8811e0836e1d0001bc800e92f08000dc5ab868016a083837100004480dc08044290009fc8026cdd99000520800185217d9480140801b650965fc806a08004fd162c90802c080098f02add88072081863d00073480420801d99002450801013f650001e,
  0x666a84001e0807a650018108012080034701ddf484d20810123000228801208005090218f4800208001bb00bc00802e5b79ac000c04e71400205894140078085e3c700005c80520803925001c68800e0c14fc00240800be18cdf64805a08007570839e080e40805047004be880300800a7f333178809a8f8e2400740800cb500dd2c83782c8c0c00480804efb03a80480161cdbb00006080252701233c800c11dbf40048080026b02d36c80300348b4006608005950042f080440837e050002a883e2080b95100045c818e08000e9080035f057039000c0838b19000430802e08bd94001208082b5005130803c080371b006708802a0802867000ec48002080753b000200803c0800e4b02d6388228080eb63000bf8820e2ff904000c0806caf001fec803008001d300b3c480140800595005b04801c928734000e081328f0001e880169752dc002408004093c9f2480f008020110010a4800c99c1d4005608020270009708042,
  0xee7a000180cc87000c80803121011420805402ac6800160801ec70be9ec8002023e28002a0800805009fac808a08009250382a0806402ac18000c180003d482ac080420529a40066080005906d2f0802a0800fa34984ec80c82e35a400600801c45002224803c080f30b000244802a606100000a6ae51c001201dad8005408047dd00be20805a19e4ec011647bc4000164e4fd4006008006530047048054080265302528480da29e508038208000ad02475c81ec08002591b26ac80380803e1d01cb7c8022080040f2bd8f8803e080191512637c800442306c005408130af0006b4813e08001911cdf4082d00802d9d05d2a0802c051818000602a10c003c090e3dd000014800408003d145069c804407f024008a080356f000be0805e02c60400300973a400f03e892c00061a788800380804a5d001628801e03a7ec00301a2e740030,
  0x8c9b110000188002358fb4001e6332a800580803bf500136880f6028b2400020975680004080f6070012008068165010000c080164f00192880548fdd3000180800cf704cfc08114083bc170002988268087330900016885840d5a400052080565f00072c801a79a428000a081412900102c800808000c10cdebc8042080052f120a40800426dcd8008633bc840028091e82300002480c602eef000c61b87240006080460101c60880180a2108005c01a9f0001809eea00022080002908001759d2edd00020808d23000578802a19e19c00586b24ac005008132b50010f4803603c6c8001e080bd170008a480640857c9d00018c80c608015052b4088802605eb6400ea08265cd000238868a4bf9ac0034228c9c00025c8228006a080119b06899480a21c3680003e08010fd28c31c80100800bfb211c14800e02f30800823f6c0c0012,
  0x7dd4dc001c0801c55000b34803e080029302ec78804c08001250133808026839d1400709c01bc000220b810009408005bf0074b88626128e6c006c08077f9008e04804e080277f00075880340800c6d02f100800c0800397906dc8800602c4fc0012399a0800a201cc1400140801d9f00283c823e0804997000c90800e0a0dbc00a2080005908001330890310052039624001a10000650a5248807e09b7c9100001c807c0acaac003c0a0a2f300000c8002026818001e2fc2f400360803833000680804e08001f70340348010080ff0d00078c802a4dc010003020ecb00054038358003808000ad080074b0286294016080207713a48480120800c2f00e8c880b408049d3002340847a08001250483fc8240088dda500003c804421bec400360800ceb13671880480b23d80022080389900e70c80d2080006d0901e0803634089c0056082a22700012880a60800af10273cc80180294840072,
  0x801039001e8080340801237027be8838a08412c300003c80800cdae4100000482dc0c1bc400de0842d37000070810e3565fc0028025d94006c0803991005e7480d40800c31006db4802e081c8a70016388002080020b219d6480a23ac30000600803541000440800c087ae87000028802a4a93ec006a08008e14c17008014056ff800220227c400420caf50003c847c9800020800241029be4805e08017bf055ae880723d28c400320801619018ef0802a08c4921000014801c0800d7915c654800e080370302a0e8800a0800335027d2c80200807b550076b48004478854004802862c003c030cb40096088941900007884e002b8a800140804459008ef0802ed1102400ce5ebfc801ce08010a502537c80e80800a21267e348056085866d0000a08094125cb8003e0800dc90058ac801c0800ceb03e4b4801a08020e301b13080220801db300126c806609204000206a2100011a,
  0x803a1500298081321247a40312042d8800cc08000e9065aa0803adbf21c000c08019ed000f6c804208349e10000f080180879f97000060801808165f70001b08060080038b04eab080181c6500015e1fcf6c01740ba7ac002808000bf32184c80f20801b231c66d88016080d8fb000594806e08140350018e0801c08002e30ad6588056080062b002eb4802801bffc003e0800281127190800a03779400ea36e298007ec36b1c00141ed55c0072080357d044c80804c08000c7a7bea88054080033b01fbc080d208001370eddd4838408001332da824801426a35c0004080009702becc8086080624100a62880700974f2f00001881be0800577015d9c804e0801393000f208016080007103fa5c8030080276d0019a4800e0800551003488801c0cfa800002164ffc002e090d20000c0800137142ff8808064989800240e2940001008009590324608008080838f008270800a080043f0e210480fe,
  0x247d800d60801ab10250a480bc0817d0b0003ac80540801ef707b19480040244740050996134004608002f905b48880d40b482000283f88b0002a02034c0030187dc4004808016f701940482940804639000edc808408759b900002483921845c8001e0800c07006854801607b1b0007208047c301731c80140810a1100031c803c0810651000f2c801e162c7000d01354b0005a252fcc001a0c434800060d1654003c121d8400121d42e0005a05f6bc0016046e00006e080015108001e703655500280801d7d000a5c82220800ffd3dbf3080e4087c2610000a8803808007ed33429881d40801d7100487080a897bee000162012ac0012095f10000c0805c750003d880b004b18800069ca27c001008005d529d5c480363bc10000120800fd14100ac813e541320008c04aa3800c01af52800160805e13000e7c800e,
  0x801ee3022ba88368081012d00056880400800065080018d030c4900429cad7c0054080510700336c800e080d745000a4080168dd9a4001808258f10000fc80140801ae3001e9480820a0f08001409f8eb3000010802a08e80090000648004080017f0102548014b779dc0010080b69b000ec480c2080166f00b218834c0800eb90024f0818c0801e950616c8804a0808a5f000b5c803c08000470800115068795003608009a90019c080068e5c940034029bbc000e0800935040570800609f78ed000014800a08000df03e670802c08159950023d880100800c070018d8803004dbf802a80800dbd07148880161b20c40002baf78800340894675000090804e089e740026080ca9d0002a880d2082ba40046c8e6c8003c080100f221dc0806e08001b108002e700c635007608005813558a8809008000c50277f8819a0ccfac0094085072f0003848012080d91b001fc8802a0803635000564806237c3c003300822f25000220804e13f61c007e,
  0x8c406100006880300805093000758804e036cac00040800e3b00b01c8024032a0c0020169ff4000a080056507bc78803c08018491d745080960805d310072248066080011b080031d031969000c01b600049a081013b000bec8240233cd401ea022068003c0801b9110c800802a0839f4300021c8014d8f61c002a65c17000ee01b7ec000c4def5c001e081054300090080240800595004968803289035c0022080260b005b5080122b0b24002608729a3000020803665f744003a08000c5042cc0800c08009d9003c18801a706d24000c3948740096080031d289e7080b8082a9eb0000c08056080068520cc2c802208016d900d650801295072400260800295029ea080528fea64021c09453c00020eff80011e1a8efc00f80801a3f0870a4801e0810e8f002ee8801858a4e8003c0808119000df0801008003b9004b9080ec080b4130019d88006080038f011b8480ca,
  0x812721003910807603896400084f96dc00be0801e4f000d0881320800841003ccc8140154e3402880210940118134814015c0f2bd400084d248c0004080e7df0045e480740801b25001564801006da6402480800e270216ac809a029208004e096ec4000e0e492000400655200098080036d005230800408031ff031cf880440801c8b004c60810c1aa3d8000e973e74000608018b9005e60803c11cc6800be0e18ac00201a0ee400580802eb700a53c801e041dc0006c0800b5d004908800ca95150001202e1640036080030135754082d2065f440360b5e91c034e2cc0c0008a080052911c5b4801c51488400205837a4002e0800b03001488800c4b6540002a15d0a4000c0801835078f9c804a08002ef007240802a080021d0168dc801e08012af178c7080040847cf3000048807ecb8d4c0002,
  0x3a608000c0805df1001590804a5fae14000608028970a0870802aaf33ac00465ff79000980802b31019b80808808006797aab70800808e06000825fd2340006080ed6500021080aa080103d04c46c82040801e25000d3480cc0803173003e14805e080020b0a3e60809c0801a8900bf28800e080047f00af4c810808009431e7e34820a06266802e80804c7902202880346ed930000808072e3000260801e0c1001700000480100802eb101230c8006063fd800320800e4b0010f480220800a3d00a1d0803208020fb05cfd480220801f910b8c38807a080095f0095ec8004084b757000144803808021f102d10480040803d0d00f0fc803008005cb01f4c4806c0a925403a428898c00348a252c00440469f4002e213c180072080d99100036c8078080232f030c9c804808015cd00e004803208008f532e72080060802b3d009a4c803608341710002d8803a3cd794000c084d44001a08001c1012b38800c,
  0x804879001710804a0284b4003c7009240184080071308ceec802a0803d7b02fe98833208919ed00006480040800ae7045d8c801a0d11c800120800cfb03a8ec800a38b5900014034718005208000e30715d481921000013080011523de4103140800b8900dd18801c080033b080060d004f21000e081c26d00037480100802f75004c5c802a08033b90004b0801208003a90acc2c80f617a2400026088678500001c8006090ec8000604049c002405792c00b401a39c000c01e79c00880424740024080079f0266ac8054bee06c006ec7c67801bc08022ed03544083c695bacc001808016b50f880c80160801ca3000c4880060816d590000b4805a08000d30defa8806c08002e727e040802a5922fc00e4065c94010e08006ad0036488176080025f0516648012033388000a080501d023c1c8062a619600082080102500107480f61e9270001403f6e8004c01b99001d4,
  0x80206901093c806c16c51c001e0801b3100d3d8803c0802fc3000f8080480809a13000cd080280385e000440d69b8006009d65df00000880642b7df0006c0d5e28001408116f5003b90806408003050208988038080031d00513880960402ec011a305818012a08c27400320800a75023fc0808216ca040068139e7c00ca0800fd93966a8813408000e53cfbb08418080001143fbc0806e178054007c080096b046f44801e24cf3000300815cb9001fb080144821f80006073ff4002e0800a7f1f56c080128ffa6c00261afd100070069cf0003010e0f00008156680002a4d69e4000a02f7d8004e0998f1f000024805a0550f8002a6b180400080c596c001e0840a6b000058820808003fb03e0e8801e4e639c0018100004938ac9c800608013450013e080601364a000f6380c34006865e1d4009a,
  0x833acf0000d8800808081df00261880160801feb0163bc800608008050073508008080210d03286080463691a4002c101e1c00060802351002dd0801e808bc4005208015110087f0806e08002ab00c904821408016c3078f24801408006df28177480160802807000a388074080269b000af0819c080b58700013883440bec100060080dc49007070803c08018d90748288018080224f078308801e08029a10009ac8060080358f01498c807c6583ec002a08259f10001e0800206709c003a080048b4f828880720802b9900474c802404563c001408004074cf9dc80462c4a98018604a04c000c087813d000054830c27060c00260800aa9001540803c0800a8b011d28807239b84c0024080010701ba94801c03042c000e0804eaf02ef488028080260f0054188024019a100014080f4af0000f880880803ec900130880aa0801f75000e3c80820545a001c8080018d08002a502a3f1028a51b6fc00707e9f9c0008,
  0x800071093d74800e021400005205cfdc004a04f6e8002801d7d8002008001150fce68805a039e2c014405b00c02a40801e950212dc80a408024cb027b9c8028777f0c01227618e80004080230904af708014688c58000c422570000a080044f01af048054073ca4009608001e701e378813e08028c10023ac80c6094f2002e2080067f157e5480d208235f30000a8803e0800c6d0b4c948040080147100804c800e01b2e0001e082f7a70005bc806a0801ab901b450801408019cf009548806408003357e62a0805a07effc02180800043153fc4800a080113901de98800208021950895b4803c68c32c00a808004eb004b64812003a694003408000ad145d34803201f4f0002808008a5914100800e2e1b64003011b39403b8091044009208001f3023e1080d605cacc00e00803e2f00499c809a06cdb0005a0800ae5151c44805a09419b30000188138,
  0x27708c000831816c00580802ee7000834803c080015b04a4fc807a166ca800a008b697100001883fc08001af0084008042080217300cdbc80b42322cc003808182400460800acf002f88807408005d1c4fdb080589c7380027c20db88003808bcb03000028801e08004e123ede4803a0801a5100d0c88048119bf8003e0800dd504c08480060801c99001c3080180806c590003a080100800397015000805a29784c001a9fae580030089318002409f0a3f000010805a0803a2b01670c8006080271700cd10804608000ef011fdc80a80801003572ae480987fd16401b4081638b001e3c801822bc5405ae198ad0001e06508c0016454bd800120801087055ca480b0cb421400c6d226a8004e0800c8300215c808e0801949006780800c07eb28004208208b7000b04800e218dc8000a0800f6b0e0ff4805a0801e7101d700800802da70003c08007c9009a58802e,
  0x8004090c16a8802a08005e7029e2480180807d8f004634804603b208007e0884ee7000084801808003fb00e87480500c0f4a1000004802a08063670005c8804e080d9b500428c862e18c90000260800f591128ec802208091850011708006c34dc4003204ae00000c080183b005ca880c008038ff00c688805a0801ead0aa92c804c23f10c0024a30b840006304d2800080266f800b808022e500c0488020020b18003607766c002e0c93c000c2080327b00928c800a067a58005408000250666008060080115903a2c08002080bef90010f4802aca7ac8000c435e50005a38e934001c03d0ec012c080018d05e97480489fe79c00c20969b801ec0e38a0010c080011b01366881280801b250018588028080021d00bda880260805855024d04805a1d9288000c0801b4f007150801808035c3023a2080726ca13c0070080204709a65c80121ed5d8002a,
  0xaee944009008008e1440bcc801c08d72c007a08009fda789a081841040b8001a08027d10425ec800408004073c32c4800c9c9bc400781d0b2c01fa5702600220b10f60004e060fe400020cbd80002808d5ae70000308042080099b00396c801402addc000c0802ae3000c4c8010084514f00018c8032cd46f8001808370930000f880dc08000ad024600811008a654d00002082e01b4860000ca28e98001a11a17c005214feb0002605a5840022a9122000740a84e800180801d21009ae8801e2900fc0550036fe4006c0800fbb02295c800202c950002a4be39c001808099af001a2480a6080001708000c5355e01002408314f5000708800c0801cf900cae08006080a8fd0053f4801e080beb7000138800203212c00480599b4001c2000005be96a480980808a49001cc480760801edd1851f0808c080fee90006688142080023b02175c81d6,
  0x8a58bd0000348066028730013e08083350025248138080af4f0005b481d8045f8400ec080009708000a724310d001027c87c001808007db0033b480020800175009c68800a0ce25c00a40803455001f4c804603cf6000064cffa40012080247900351080366a7cf40062080298f002300801e02d53c002808011050687cc808c14f21c007264a6980078080130d3a604881c0098250f000018836808007e10069388210080099b03bab8801008003ad0053888006101c04009c0800ce501c14c81168e76d801a423f7400034022a880050090d8eb000028801608000b308003c7015025002403a91400020800f3102e7c0807c6d35480030080052702d048801a080015d028c3c8064414534000c08068ed000a14802608001eb009368802202181c00bc7fd44c007208007571b89c880101f150800900222d8009208005a700418c829808025730006b4806c200e5c0008,
  0x800233009504803c051b34004e081c8370011b880a8080001f21c618803668e974001e1c7070001e056de4003c06a44c01aa09d78802b4ad146000102d798000c0080044f35e80080c808006fd4fca90817408016ed000b98802e2f2e24001a0800b6500bd088060080037303c39880840834d1b0003b080a008017e900cc30801a0800377008bcc804c050b44003804ebec00360800e27001bc880ea48e674007e083d7b900005880941e6ab00024080038f4d0c58800c080064705b1d080a20e2f74005a4f5138001e601674016ac3e798020808244450002e88078080020b066258804e0801367003774801208019b50011588008080e0450054e880246e53100012a33d140034085a8710000cc80ae01b4f8001e24690c016858c49400f6080a4c5005b5082120b4394004e8895b000dc0801529018ca880bc080003b1ae0008012,
  0x80205f072fac800a080c4730004e080800e9fe0000c0800de711c48880180a3ac800160889cc30000b4804a080151f004e68802408f95c5000050811208058bd00552c806208613800a2083df5b000044806008047a500161c80340801c8b1275fc800c027ad4018c0802c9f000b0480260842afd00040080161d4f0c0050485cec001c080095f1e1c14800e07f7e000dc08809bd0000488038082140f000298802428df50004c074bf800aab44de400f008004a300481c82be0800be1001b38813608015cd002ab48200080e6810035ec8006964d30002a7bfa4c0016080264b000930800e080001712a99c805a080e9330003a0800403c1f800080800a8500d4a8803a89bc4400a208001251119308026081645d00014c80220fb100007a080018d08004e100c86d019e02ce90005217db94004405c8cc001608007090ae3a8806c057ea0003619c3ec00080802c0901b1848004,
  0x22cc4006408009a9006c54800608001f3009660802408043bd00ac08804e08afb4003e431200012604a5cc0148080094900663c8002080008b02cae0800408037030500e880b008013eb0040788112082969b00023481c4080134904a4ac846208003a108003b9006689001c0566d0005408128bf000678800608002870534e4802a0e47080048567ca8000e21194c003408009c7003ad48066080035f01e918809e0800eb107411c80460ec22000300800ffd03b400802a0804fa5000e4c806247d868009c08000a70191f0800601b45400580800dd3006d4480aa080fb75000a60809c080078d00e368801808009590f0c68807c080025f08005d5010d41001e08005150341c480020800493d267008040080017512e2808054080bf4d00013880f6080134300aecc80c008000ef080017f0459fd005083a25c005827d32c010e47f70001e608019150dc50c845c0803e1d00bbbc803e08000bf1d000080240aa7a8f000008800a082684b00006c8038,
  0x800e59053980803453e1b8007e19d76c001a26a5d8006408025070ca6e081e808009eb004bb081a2080629f00855c80307b93fc01140804ffd01563c806e112208006a08024c500300c80260b12eab000008804608008ad92544c804a894f58004608001a30682bc809e0800d4f061b2080ee05f2ec001e080094d01ccf8802001d948006c26d850006a0802ccf002f0480060800517915c30803e02927c00f60a8664b00000880e827f0d8000e0815bef000274804c08073c90099fc80321147c0003c13e0e800123e5fc400820c7620008602200c060c0801fa500691481d803f7bc001a0805639001d18802a081b973001cfc800408000ef01812c801e080004308000830a77010018d4541000365732ac000c080049d02568c80686c547c00b471cda4000a0802359020a00801a02165c003a02f2c8003008051a30143e8803001b4380032,
  0x8003f1009ea4807206c4f000280e1d8000060a8f53b00000c80500d6184000c0801e1700cf9480ee080e6c50013e080de080a1410012fc800808027370005fc80100991c6500000c8032020750006408059f500358880b008ef101000028804ed36d0c000a5ddb480038084315f000188808a0800b9b06c77c81209c15940264b456d400ba0808a0b003e688034274a70000c080002508001cd1400b90060081b4d90005b8806027ac08020c080397d002c20809c0801db714aec8806c0434b0002e0800acf006abc80ae080bfd5000fa88032080d6bd001a9c80a608014590010c8807e5e0a1c0090080139f005d54802a0806a670004388090079188003c04122000e0053ba001260c10dc006008007ed4c60b48022b7201000080800dff006e00803c052dc8000ad580f4005a08045050012c080c65ebe1c0038470d4401320803e0901f220805e0800151142d048092,
  0x8070bb0070808054092da8004402ad900042081e7ed00019c807207eb48002a143f540060080c6350073dc80661922f80058089ad9b00007882a2082e61f000afc85f4081a9030008bc801e05ca500016080143b231324804829c7fc000c0ec3ac0018083d86100008480420801615075e28800e3c9374000608003355013408006080ab710002e4800a6e1360000e153b9c002e01e348000c08a5e8900003080263043b4009008495c10000ac80280c408c006021681c00020800e75005390806008007f7224510800c2356b8005e1c4f340324021f3c0054327a1400780825bfb00036c810e080068505c280837808b470000e080f7510013e4806c0ad8340102025af8003a84120c00a208001670475e0808c080d77b004fd880180803bd700abc8801c08006bb0040e08008080170f066530800c0801eef007c18803c080232f0043408006,
  0x22d6002bc25ae380392080db8f0019f48282080005305c0808018048f70001008002512a03f0805008012df016df080900800359098c508022082856d000aa4803608071c3008f40803e0806c77011ccc803a0801a7d03597080020afde400041bc2ac00360ff468002a08157450002648038080127100da5c801c0c80ac0048080214f005334801451197c001208018a701378080040521b80026080006d241e0480523724080066162b1c008a080c09b0001f8801e08008159045b48098084c2c00360800233080030101dc31002408034ff000ec884f68b9f4402580800b290cfc3c8216080aa3b00324080020841ca10001cc802ace65e8000cd64ad000240809d2d003638800a94758c0008080812f00055c802208040f9008760803e0811ccf003794807c0800eb95d549c803c08001df08001e705e855008406ffcc0012080443f0258d8800210df9c00360475780012080891b0007c4803a,
  0x42b1f800280800469003468809e0804f4901bfec800a0910380024188520001808004a300ce708032860d2c000a0800d3f0c11e88006080041b03dc14802a080da05000168800e3b5d5c0010090c6e500003c8062081b0b3000b0880be09addc003804d48c006a08120f50046c880140815e21001270802a0808c99000814801008007cd7f5d74809808012470575e4801608085f9001b6080c8083132d0001308862080006103b1fc803c1693a400069681a8001e02202c001a0277b8000408003e50eb830802c085bee3000058801e08b7d87000034800698897000724abbd400f43df1c400063e63880018b875980042044b5c00020801e07029360801eb0282c0022080926b001620801a154154004608074fb0036608026051994002208003f108eb9080200800a93002f90803c0800c9505f908804e0810f07000b4480340801849002ff4802401b4a40176,
  0x4984c005e3fc3d800480800f1705548880367af4e400240800bc301163480260843e8002a0298240012b9e75000480833fe900064080d2086a20b0000dc8054080094d7abd14801e072b18001c27d3800012092278300003c80620800aed00d528800a0802351000d7480189fe0f4003c080654d008cc4803e0800c9d002020803008011ab09110081ba4a25e4022eb43f300408080a0790046e081347e6fc800ac08012b502d2a08014080023b007d4880068781c4005808dfd7b00006c800e08011592fd9e0804c080e507000ee880b49ed960000665b3ec00083b15e4007e08018d7047c7880660800b15060f7c801208ee38000c0233c0001c0800d69002ad8805c08001990800239080111001c069af8004a0fe82401060803a2706a2788092080011908001a50ac0e505f215c3f001b8d3c400002a6ad4dc004608d593d000060803608017e1029b5c8056,
  0x8001c934cc68802608001b103447480a2080009554b39880640800dab005460803c8fb038000cbdbd900024080002b0f0a088020082c8f7000a78807c02775000c20805dfd0004f480220828cc30009a880080801505009b788070086b5db000048800c080166d004080801408059ed01758880280801c8100c6d8805008020470fe558803a0231e4015e08017e1082c88805208004b100afbc81340804d2f000f04822823a92c00fa0831b3b0000a8804a7e2f5400780800577114d04804c196ca4005a080489b001578803808003a10db53882e203aaec004007866c000608029830281e88038026d28002e313a1c00300800397008d3c8024080c623005acc80320800c5b041380802805e7d0002c080259f004ca8801608008f90170ac804a0802fdb001508805808008ef0065e8804e0800a5700641480140800cbb00134c80120891547000080804c1506d800240800065029220818e01c33c00342f943c0644,
  0x1ab144001808001370d1fe4802a080207d038d58805e080156716eb64807a08000b506fce88004080007102b830801ed94b8c00380802fd100157c802a080009d06fc50802e3c7cbc002a0808bff0001e0802a081268f0022bc809c12240c00d804f5cc021808011f529ccb48076080044300658884ac7e9b3000222b32b4003602118000380800ce50012b08070083d0030004b080c25a92bc00a808015910077fc80de081aad3000160804c081545d003318800814742800400801e0b0c39488006085d64003e08003b3006ef080160802c870006fc80200803dab0071ec80100801e490055148018080029353339480263250d8001c0816c0f0008708050146b30008adb19dc01aa0804e8b03bbe880be08000470800295042ef500780ef9dc00060816e070000f08030080006d080011b3a12510020080226300b9f0803a0800f430048b4800e08001c908bc008150032de0033401b798012e69fc440172,
  0x82532b0001508030032af000543a78f8001a080027701ce94800c42793c0088083ef4b00009c80020888380018548138001e0316f4006408000293980ac8054080083307e4ec802a08054d100dbd8800e6f9f3404de91dca00018080042d3fd1108092795e3c0016080142100156080080999d0001c080518900ed18801a502e44016607252802540809cbf0006b0802205bf740002c8693800363ba56c0004080c59b004e6c8092080023b1feb5080240800761488e488010087348003208d0eaf00006480580830e23000054800c23c634001e080013d4d1c00803c08008bd008b38806808000a3080011b0556e9004202d0dc003c230744003a08a6ddb000048805c33ae5000fa08008ef02b8cc86e49816b4001a0308e0001812a2d00100b54eb0000202f9e40006080050b0049a080ae10004c0012179620008a,
  0x89085700010c80040800e9b026934801a080628301d9d88022080d7a7000354804e03f40800200867193000158801001cb7800380acf8800cc08114df0000d080160947dc003c033144008608013431b0ec0805ecbb53c018079dbec01f208001b73bd4e0839008012df012a80802008056e701d3c08018080491f00e7d080780800ae700dbe080100800c61148b008012082fa7d00009c807aa386e800285c3b080042137e1400da0232a000184989700024090338002808001990358c8802c08004cd076f40801e0552a400b40800d2104ba34800c034ad400181400a400108fb46400a4080afa300380c8244080262703a1ac82c6047f08023e29c67c000c06dbfc0014aa6344001808005ad0ca93480040800f533b8944801e035568000c0800035080008916cad14026081f7d50003ec80e808ad1b30000248158080019108d2b4803c066844005e,
  0x80271900669c80120cf618004e08031610025bc801209b34a300001880c208003fd07b9c480c6080089b01f0b881ec258800001609b784006c080077900219c800208010c1035578804008001c1142fc88066129c9c00120805437003bb8807e09936c001417b2940022027d200036080080f5a37ec80122000005c82170800e3236bc004608004633302b8806c20acf00008267a0001720323ac00aa081dc9b0005c8800c08000e902d350806aa6f4040036081610b000990800290b8c4001c08004932163848006127278007808290802cc13f5a000d20798040076080189d042c908006ba3dec0038232e140010c5baac00263db128018c71bf7001da080130d00a52c80340801f9901f46481c47bca1c00d0033054000e08077f9000d1080580800a9f02f700808405986800540805b2b00a770800e08002e705462c8060,
  0x802923002694801e080828101039880140870f69000130801e080165500eaac80240800119d6dc5c803008070bb000afc802e0830cad000090807a08319a50001f4805a0322a8003008006d3034b0880427f540c005408013df0296ec808e1359c000f808001a501a1b081cc020028019a08019970a6c6c8282081562300050080780e04700018080f269000160801c08001a51baf38808c01ff30002e08038dd002a848036080017b02425880386fb2a8008e083edd900012c800e08000833757608040080079d09ea60800c306df800200800dbd038a588034080002908000e30ff0610014080134501626880460d3314004461241c001e0801f6703998881960e493c01142f424c008a01a700003e06e1dc008a038290008e11e29c00e60800b990017c88006080100301c1ec808a08047e1024e688072080136d01b62c828212398002b2406484000608001a308004e100a7310016080064716bd5c800c,
  0x80011b10d20c80640e108400540bb02c03020e42480300a80d18001c0814ecf000ed0803c3d9ff80036080031d00900c80661ccb60004201e74400300398c4000608389f30001b0803208065570032e480423352e800780800e2f0801388022ac7c640072cdc9b00018080002b068ac0806008001370ab00080200800df30cb84080a20800f4701a4f4801240cf18001c08004e102e6e0800ea24024000607ebd800040804dd7006f30801ea778f4001a19f8800016080007108000b3032eed00c0080072700bab4801a043e200178242fd000060800dfd17163c808a0802f570195908522360da4018e080025f00a69080180800fb500ee00807c081898500010880a219530c004a73ed90003c17f128001c098e80001a080916700458c802e08012b302bf50804a080e3fb000e5c80342704d4002a0803db5021ba080240614e800d2,
  0x80038b065340831808015cd212d9084520803f9101886c804008029ed000dbc8008080028300b6fc8082085195b00004880420800e2f575cac80020721f000122497b4000a08087cb00058880560808cad002a2c80223d057800b6080a5f70067ac81300807d09002ff480120826657000288803246518400280802abb053e8c800204af0000100804a39005460803c08000b501a568802c1356d0006408001cd0666a881d01460a80142080057751246c82d807ecf40042054350005a08005933c1e74801c080cd93001134802603ca280144080b9b70001d080640800139844c3880260803a630005cc80dc2ee7ec0056080716301a1b880040a7310001a080061f02084c804608011c5082ad0801eaec92400fc0800d2b1c4f94804408001f7080025900f74d008808006850117b480140b8b159000004803a0808675000d688168137988009c080006508000b39a7581004a0ab6dc000c058f7c0096080022d0065488036,
  0x80d82f00125c81ec1a39e4001023892c001a0804a000305b5340004c080004f0800059157699004808004cd003048800c080019900f300807e08000830686c482000800ceb70060c8076081603d000948826608006b91a972c812a7946b8002608395ff0005cc80100800223596f7c803c080090507619480620739d00028055e00004407dca8001c08018c7036fc0814a081e63d00123c801e752490001a8d84c4001c3d0fbc003006e67c002608010af000e1880780817071001da8807e0910fc0334080003b0768e481260717d8000c0800dcd0097e08014081bc80094080058f11f130800e0dd3a400700800d3f05654480744595fc001c08008e13469d4805007fdbc0016080ae0500c648804a6a6cdc003c0801a2300c8ec80826bca180068414db8002e0803af30080f480500801fb500c074807e2f57b0003a598254002c022db40082,
  0x801d3f016bb8800602581c004e08002b3bd451080160824c790000fc801e094f2b1000018801e08052450006b480300827abd000bac803e1036700096080179b006b0c80641aa36c014437f6d4015e08000c70206088024b8da10001002c0100108080183509f6c0804a0805bc901d89c800608066010011e0805808000970181b080080262a0013e080011b080040f01e43501ea080385f00c8d081bc080035b027a68803c0800fef0056a081380803577011bb080300800061035790c05002843000580800167080023300a501008608003d701e5ec801e9e09680054085dfe90000d08036080b38700177480060801727005a68838812625800f8290518000c080518f00d780802e08001b700a68c803c02811c000630efa0001a0923965000014800a080079d0245b88054503cd0008c02c2a8012603afb40006080035f00ebc080760b37b400080801e8f000cbc80045367fc003204b0f80006,
  0x80006d0800481061c5100600802969000690808408001fd0e0c88802606bfbc001808043330334848262c615a800180802443020c2880384ab648009408079b700a980803c80587800140800133018d608028080a3f1002d30801a0880e4500002c8426080074f08e99080de0832be70000ec81c208371a1000070800c0e2e68002e0800e9546db74802a36973800120a268400983307cc0076097d880026080092301ff64802e080011508dc6080140a64d8000a47c0dc002c0800fa10118c48004080d9510014c480485a2d5400181000751015e4c802408008c30fd8e4800e0818e290026e0809a080380500441c801e08000e9080015d11f9d100384b8680004c081aadf0002e88078aa3f58005a01afdc009c26e6d4046a0824a5b0000c8844e080d5c100123c801a4c002800180800a6f0028b8800c04f120003a05384400b0d0cc5400061915c0004e28f5ac0006,
  0x80011b04a57480f20800745a1eb10812c0f07e8002e0818e21000ccc80540236ac0050418b2c00f6028838000a08069a3000e1c850c08051df00044c801608089c30002108006058284001a17099000b402dc98001803026800c40804ccd0034b0800e0802d89006a4c802acc68c0003a08084a90001ec8006080010f0705c0805008091d90105a0801c0b96e8001208001c904bce4804e081ca8000c1dbd7000540867780078080078bb2c3388312080feb3000654802a505380006e0439fc001e09105800520804f49003b948060080015d792bc48020080051b011f248016073c98006c08006b9073bc080300800097023be0804a04b6dc004c5583cc004a0800b1104aae080b408009e30192b8813e08005d10159ec831e0813dc5000280804e02a98c002229af6000120559ec00201c3114013c080109d08883c80aa080008904ad708010,
  0x83f46100003c80360464e8006c6b46c0003008019c70079e08008083d4590003108004080023b4b1578801e3e988c00d2080049d08004ff006499008c115cd00016120e4c000e080055705e838801e16f1cc006019e014002805f8a40218024d9c0028080ed4100155480d2080006b08001af051d39002c246040009408000ef080017b014e99002008025e1002098805a0a16d400360800a7f01587880360310b400121a6e1800ee0800ffd03ce0484800828bb90006cc8014db78ec0036084b50b000038803c08002f90079c0802208001cd0fd9748006080c2930005708036080023b15338480184ce4bc00120803d9d000690801e11268c00e007ca8c000a080003d0580e0817c02724800360818bef0018148010080051b0d895480261e3790004e341b24000c1825e400580812a63000a14809614ab4000021e6f34004208005ab08e02880360690f4010c,
  0x12f874000c01a1c4001208204e9000310805a7148540016045a50006e08a777300007c804c08011a5343e9c803606ff30001845f480002c99797800460800de715819c80920801d69002ba8805e0cda040008781dec001e08009eb02ac108058af9a40011a16cb3c014c0a0724015c05d28c004005994c006080b1dc0294080df85005f6482c608176a70000c8812a0842b0500015c80320ef8f0002205dedc003220f8e800105e65a8006015bda8003006b0b8001404e2800012185984000a0853aa9000078802c060550003636f8fc0060080161903d4248040046854000608002e3080031300eb6900180e1468000c200000b58bc9080325a968c001e080015b00d430810e0829431000154810603643800f8080808f000d488126114e9c05380800cb50a53fc80267a49700016,
  0x214fcc008210b36002a2081c6c700074c8052188058000811f608004079e9a8005a25f71c00800804e1700058c804608097eb001ba8800c0800dd50941d0800258ef74003005cb6400c4080180700569480cc08000df08002f9035acd0006080019122440082de3be90c0282080038f0239c0801e03e38400604a18fc0018021dfc033a082fda30005a0808c0465c80030c1b6b80064086740b000120803c08009c7005aa8800e080b21300034c801c1d0934000208030d10005908094082647f000708800c08cf71b0000308044080f2b300048880340801ac900b3a0803853393000361c2b9c00169e83f80096080027707fe84800e080b587000cb080640448c8002408003b3010b008096030f9c000608000b508000e317db5900e608000533ff12480b80ed1a402fc0f023c04e408792400260801337004b80804208013f30b1fec8094080fe4d0001d48014,
  0x8106bd0018908078228a200068080205f001010805e0800acf00719480086ad4ac002808002dd008a84800e72fbd8009a0806cf500ad7c801a1fd2700010080001f1a3b50803c0471a8001e74d27c001e10b4e000860947dbb00001c80820819b9700009081200802831003d508032080074f9dd20480165b8c0000141b2eb800d60c3cb4012c08069890089dc810a080006d07004080820209ac0030080ae9b00321c8012080050b36bf28802cb5eb20001e080062b08006a10043dd0088080064d2798f480440801c2700151c808e0807d9f002c10802c080580d001138804076e6a800a2080191b172d34819a08006fb0114e080660800f3129d4cc81ec080bc33001384809a08039fb00d7b880b4080e3290017a0803608016cf016f7480120803a79049a7080200230b000522d755400081e68b4004c0802be7008f04807a0802a250c1bb081360800a755d22448206bd13b800540838cfb0004708066,
  0x16c4e800483ccc18005a0802e6f018b04803808016db00160c8004083aea90005f48048169fd4003008028df05af548020080028d08003a10255150022035298003e08fc2630000148022080217d000828802440a4c0000c0806bff000a3880080866e53000028801e647224008482c92404ec083019f0003bc80c40802bcd001614800208002870432108052080033b990e048006084540001402cd98007004e5e8001208001cd0c4dac80020585700046b28b94002a080077325e99080f008001e700f5d08048080150b0014408096083a5dd0002dc80b0080f5830001048012183fb0000cb73338000c08027a7005c608012081315d000fdc801c080017b0c471c80180800c0b001e6c806c03c7bc0086026330003c0a9f78003a436e3c005a029370001408023e3033998815c08003735a181085640802d6101830880e808017c9000a98803e056d140042080745d0004888004,
  0xcf3834000c05eb9c0042080116f003960801423a038013c0832e030000c0813e4761e40026080004708001af07a1e9064e0a0a24000a108f180114080010f0448e0800266bca4002e030b4000140800cf1067dc88048a3bcb8004ea017bc0096a32f4000160800049080006106273d00083bb084001e08007c30027e88004080020b080035f008041008c080029308003d700dbc900120f134c003a08031270026d0802c083835300036880a00aadd8008005e2b800e40802c9f014ad0807808060cd0016408004a2e0280012080044f039594803001b7a400240800e8701c6d4800e08051c1019510800cc28058003a080ec6f000234802a08026cb000c3081220800469581bdc81026d8de801f8080164f000aa8812c0802e01009da0808e0779f40072080673100156083b608006c500de5c8066509948001c0803a6d0064b080981f5f400016080672700c69c803c180000b6a0c148012,
  0x800bcf615a5080185860e000020802dd30011b4801e0617e00042080080f059a74801c0241d4000e080618b000ff8800c080158f002930805808b44000420800469065c0480a22a3438000c0800f253594608008080069d03c4108064080078b08c7a8802040ca38002408008ef16a380805248cc54003235513800b221ec7c00180802a2503c63c813e080015b08002c5028a29000e1680bc0004080008302b61480f2093ee0002a02960c06f60b68600024307e38000408c010006c024c78004808009770627a880fe028e14000a080017b00da58800e02dc4c008e1580a0001a01a4dc001209eebf700000880100800859675e288044029560001c080018d00d098808c1c09d0000a0801ef71657ec804a05177800280816b83002e98806008617800541629900008080b5990002e080120831b95000154801c0802a5503f8ac8084,
  0xa1f68000c083c197000070802a03f9f400760311d000d83d7760002a0804be900c95480980800a850811ac808e0813d510000c081e8129b900030081d747000eb08046080026902ad14808a02f01000020802e5700f85c80361c268000c4081fef70009d8800c0e7ba00074081c91900012880280800dff297ac8801a1ba31c007e0818b29000a7884aa08009ef01847c800408012b30165cc807e2c2560000808000d308001f30393b100e43d5658003408004630a04a080120c8eec00264173d0003c32b898000a0801445031134802a08009a92366d0802031087000de080655f001624801ccb967c00423e1eb8005a0809f7700d4c4801a30ef50002e080022d08003ad0092f5003e32c398000c02ea0000222b116c003c1fd07c0036080084100784880aa09f19c00d23b0a2003460e202c044601db48005a11cd5c0022,
  0x7303c001e0a6c48003607641400300800cb51a3c8c80580800823002d3c811046b44c017a02037803fa0821f6500011482780800e75008c8c800ac8cee000e4080006d02f89880020800db7024f7c80182fd304002208001c90101a0806e2c71fc004209c640001c0b4e280002080004f5637c480040657b4000e02e82000240bec1800280800d8b00a338805008004b10bb618802e083a07b00036c802c0b17fc002e13d118001a08003730e19ec803a0bbbf00060084b035000150842c08000a71931e880800802ae3084d78800c042dc00048080068300ccd0806004ce500016080641500f72c805c08039eb00068c802231e1c800923540f4006a084f7030000f0800801ab40000a3c7b24002408001eb080024105fc4d000e5227d8005ab5ed2401860831a1d0006588352080a52b00045c8002670de0003a41c70c0002,
  0x8ba6640030084d0c500027c8296080c0b3000500801e080521500062c804608022e500eda8802c093cc27000020804e0825349000284803a080d21f0035708020042eb000a29392740012057fe800161184f4001e08009fd0078c08060080006b080038b038401006e08853df000104802207f32001260a9f14005c180b8c009603d810001c08000bf01f008803c08000c7d0ce00805a064a34007a080048b003098800c0800f590110c0801e0b448400ca0802c41035af0800e08001330800295065c550060080103d003404806a28bcc0018008185cb0000c085300804ed7000b60802eca2bf4003e69f028001c1f533000380932b270000208030080026908002a5022b81004840a5d000402775f000243c6f480018077478001a16f0ac00100808c9900666c803208085a900424080340eb81800327d860c006c064a14000a025a58002a08007c9032f348008,
  0x8006f72800c08144d089e801a8080011908004cd01f5d900300800b470dcb18802c0958627000010803006b47000101da810002c0824ec90010d8803005f1b8004008003f512dff88038080146b0b7ae880d208001a3088694803054b0cc000a8c67f000860814f8f001dd48010076b6c000c0802f510561e48018271f7400a808005ab00611480bc0216740054019a6c0396082d91d000160806a08000b566ffcc8006080061f003d80801244f2bc004e080074f00bf40804e54fabc0054060eac000807e964003c080219700321481180804a5703fffc808408036bb00c21c8042082325100076882760867e5b0000e48036080332b0024608056080037103174480160801b8303c70880082613b8000408002811c47f080f808001af08002e3011801001209589c000c0809e3300033480540803ad5027464809a03b6880060125b68005008043e70034e8809008de4b7000038822c08039af0052508042,
  0xa06cc0034080732b0002ac80207225dc00640800a63147f548056080d48d0043d0808234d244005c4e4834002e02242800500802441000c8880b80800151190d88801a1ba154000c08000531cd6e48058ce82840060370efc00120801625073db8807e87f9e40018461214003008078bf00756c806808035d5008e34800408004c70080f4805408010bb011dcc80c0d92ce4013e020c400024081d581001998802c036b60001e10b55c009637a308003439bd300230080215900851081c8080253d0b392081cc0879bf7000078802a79bd44005008625af00004c80ca08888fd0000c08042062bec002c86ea140012019fc0000a03af74001e08002cf007950808a080026b03b22c80200818cc003001b314006608097c300025080240803bb90010a8800a080b579007014806808082850070f4802a08011c3011510845408009230333a881c4,
  0x80335f04fba08046089847f00003c806e08031ed000cf880463d74e4003c48be44018608001f3007b4880b4080107b00744080440803e09001538802808025e1007d888014080980b0004408006080067f733d44800605f6180096081267f000104800408012230e832c800e0ac3480018238018001ec2cf9c00dc550e8402542bc8ec05321813080060080010f04933880083b2cb800120800097083144801809bf540064080b5fd0036e4800808003fb0a5f1c802a045ff8007c0b1ea0002c0f9b480034080144539fba08036127944006e080560f0068a8804c0804a890234c0806e080073700515c800a08506830002708030080eedf0009f08080080543b001e50802a063a7c000a5c1d38005c4594f000040803a150122b8800c0801ee3001d10808008003350047508142080198102b2b48066080006b808020825a130e6403de084293500007080280801c130449a0801a,
  0xd5d89800460802c77018abc8014083881300009480e4033a64018c3a68c40690026cec001808148a30000bc809c080da2300034480720800565017a38802e0801069026784802411b1f4003003165c00060819f2700109880063b256c008a08013270f96a880200221980018bf3738000c537410003a0810ff70000fc80424e14880008080008306557880b2080014b3f4fbc801408017230024f48004081353700036c80cc099f6c000e08103c30035e080104aa480005a0a0fa4000c0bf4b4001208000c708000f14379d1003e0809d610008fc8058025644004208004e1007f20807e02646c00180a6c8c0012025770000c9cc2b800240802c17002fd081da0800c5f00ed5482f40800a5720711481380803c0d0027b4809208024b50278008016080035f059844800c0cdaf400da0802fb30595d880340415e000328de164004609392790000308008,
  0xa2000005a0eba040006104640005c3ea0b800dc0805e6900c630804403eff800663461cc00c608000dfad4e908022080006107e0248074080071f00eefc8070080139d09ffb4806c08096ef00288c80cc04c47c0056210ea800401daeb8005608004090080d4801e0801073087aa0804804a930006008000fb080015102a47100c41bc408029c080009522f270834833c4c000460801f4b00488480a80800047112164803c080563f0103ec800e0804ee900de70801c10990800300229980002027d040076080004f1c32488044024940009ab6532c007408008bf12ae74810056a0b40012080160f00fc00803c05b9380024bced4000781cf0b00006080bc6f005ebc801a0324b0001846baa0004e080186701fa848030082cb33000064805a0833fa1000050802a08012d1003f4c80580800de5016d64802606746000821ede9c001a,
  0x8011d7004c8080380802ccb000f10802408003011851c8803a080134f3f8a2480140800295015cc4800c0802a010771648040bdbebc000806e60c004c08101bd000204801a08000c710239880040801567002b508014080015d0265a880163349ec004a0814280018021a58000a02be0c004208010bb0ce70080ea0801b65014f1c82fc080050b020c44812a0801139002760838c15f1e8002e084481500006c801a0801c19072e9880823a7c1c0002080280300f8b0804248094c00d213a0c8005e08000ef0243e4800c080028d0079ec80263dbba8000c059450000a02427c009008096350052148072081be1500040880320800a4900461c80640803d9d00069c80081d1424000a02afa8000cd735500038080631d001060813c1e71580314bd7b40020a080778100ebac81c61b4320008c11b6b8007003cf7800020812be300016c804c08165b300015c8006,
  0x684b3c02d6080038f00688080060803feb035774809001e584002e0c7518003602658c0018c1ec3c0006b02e90003603ff24002408007db0052ec802a08107f90012488018080031d5ee01880901bcf18004827a5d80068064c48004e08009254211cc801209cec800160800c0702676c807809552c002a08008f902cb68801a57e93c0040590f7c0092037c30000ab38cec000c080599f009bf480020804e0b001520811e3797f4000824853400160802e6f05f4d880200353080046080015b0aaf34803005a7bc003c080038f111b4c8012060c60009608024a10018cc80420803a130128108710511390003a1487dc003667d970003008011d11a4630808001b67000160800df30015848006080c49900139880241602f000080800cb3010d8080280800ac10014d080300803d33008610807245546c0036,
  0x80062b01e5dc8018313a34003808026c902042c803a0801003000de080987792f00058080a673003180800e08034a50044a4805205a0c000b001dba0018a0810573000ccc808c072c140076080065306c58880a80801565132c48803e08004bd04898c806408006adba350480140fd984002e080003b080006b03f8d1000e086e2190000a4801c08005cb049e6c8008558c7400220869e99000048804208051a10003b481aa247f5003805e80d000d6080158301c73480e0080125f0334ac800a080155f008af0801a203164000401c284003c08030a300516c805608016bd026bd08060888470010c080050300526880cc081f7ff0002a080501de940010c08067ab000618801408006d3065180805a08003732fbd54806c08090b90017a4802402272400280800119020e14804408038c500b41c800629d148002e02193c006c41bd64002435c46c003c08006cd4abd4c809202941004c2,
  0x8000b30356d0803caad6a801d60801ca50d5c7c801ea2edd0000a02a2ac001e080035b07428080980277900028080008972e700801208086f500728480b6080042502297080d652d9dc02a2080006702a980819e0803daf008f9c806c0800f5303ebac803055fcdc01000207e40038488cbc007854dfe4001e4afbf0008208033a3005604801201cf08002008059f3004da8801c0800b9b001b9080200829f2f00041080463bd0e40008049574000c93871c00160808ac10001b0800cbc06e80050080768b0064e8806402163000560955c4005808114b9003d14802a242e80004e8d1d940002080026b2fc920803478db7801c40484f00040080eb07001470814c080273500ec18806c0fe8000318170930009027f6100006080023310a734801c0800599006444806682992000300800b2d0ce340803c0b4a08002a,
  0x8058d5009a5c8492080022d007ea8800e080048b00349c8034c9e424002cad7b3c002e080076d0569a080480801855001f5080bc045128010208010e700109c825c02cf34004e063d80005abade8400780f05dc00141868d400181448cc00100800c5f0776648048bd4554000c080032b134694801a08000e50295b8801e8a578c000c03f40c00285af18c00620801faf0dd8608046080015d00f29480780feb14000e08006d91eb9688006080b24900ba048078cf2a7401b60800e9b002ba08006080708700294480400800c5b0036e4805a08032cf000660800c09e86801ee08022310006dc801002ac9c02ac402abc0254080398b02bbec8036057820000a17124c005008003f502b45c8018080b6e30001c4802a08205bd0002f8801601c8b4006c0801ebb0013ec80260ae8d800c402ceb0001202b8b4006e0800db700bad08010,
  0x81091b000ce4808a0805b79000a80800e0800fb5167dd484b0080109d0011248210080060d05a064822e4ee0d800160807957000fb4801208ba827000018800c0813a17002760800c08015c5009a98800207a50c002808000bf0136a4801a08000e31911808058081f10f000150802a0802c4100bcac80301253c400425558580038404728006602df2c0058080780700111c8014037b2c001c02fc7c00380408f4004e0801f9906ac40801c080035b047bf8803008004ff0684a880ce05c5b400288381ac02c4080103d0c8b7480de0facc800121700c4001408020b902058480123c8818001c0d8870027808011474e0b6080b408108a70001b88138128b28006c44c870000408008a5006be8804e08003cb3e208c802a0f7098001aa5ccc4000ca833a4000a080055700a1288014282eb000783f2e40006a0801d7b023f34802c080040718fdc480ac,
  0xe1648003050d0d80056c9ec24017e080028308dbd0800c0800d550040f880266c38ec004e0808d010013908018080009701bf2080281376100020080040902f6b080289d8fc0001a0ce7d40048080152907b884805808008837447bc801e55a370003e3ad4c4004e3c2c38005a08035bd0007e4801603871800323077d40106080102518db1882ea08008dbd90f6c800413e2c4001a0800fbb002918805234efe400020800b57364df0801e3d763c007c080254f03e6c4811c571a14032203b7c0018208009772c1bcc807008220a5000084805c0801459027c348024080075100788c801c08128a500042c804208034f1001320800808046a90007f08064080107b00a3f8803c250a700020c6bad000120a2a0400880810349000114803608001c90095d080a808023b10097e0800e079184001e031aa8004222c5a400b2186ba00066,
  0x560a8003a0801c2d05a30c80f803c91c005e082654f000198804e080e2c10005dc805a10000431dafd880681147b80018080871f0002d880044404c0002608001cf08004c70126c50034041d240188b04c1400a0070be40158908cd400be0801bd900123080020802f4d01c19c8576060ce000525754540098081247900013480121c11280022080064d0036fc8024080374f026304806c08006df0202d48084b0a5f4002647ec9000040802db500d308801acef44c00181b7c34000c364cac001c08001c10c8dcc8008080005332d994802862d93c001e6ede58005008001b10e5268803c0804d1b0221008040080336700f180801a0800ac124f3c4801ca8a1040078080033b00504c8042080191b0226e0810a08013d900547480641f9adc04e6082874700019880ba77e2b4013852eef400069b2bd8002c08001af714dd08088080085f0165608024,
  0x800599016a808064080130739b958801808037f30005e880143cd3a0002208004cd712df48038081aeab0003a48036081533b000ac0801808006d300809080061a42740016084198000c080671f001bc0803e0295ac002e080026508002d7008d1900501306280460078bb8000207c594003a08003a901f950805a08c816b00003c8044152be4000608003b3003ba8810008001d3080040700bb090134085f9cb0000e0807c09b7180386088a94f00004480060801b41050ff0801602f67c0006080076d005ad8800e5398f400100801aff008c04800e6437c00016069f9c0008128894001e08012230177b880164225a4001434bb0c006a08133c30005a0802a08008270a70348050080160f0397dc80820800b5700847882b4029ec00060380000210000119e7f6544f8080444b01fd908012080277705fdd48028080034700da3480123269e8005a0963def00000c800208006a303d7c0804057dec00044,
  0x8008c30c3538805846d958004808023bf001db880e603793c000a074118003eca043c0004086878f0001bc802c0806f2f004d0c801c0800c610a01f480020800025080006521df0100a825df5000160803aeb02355c80441fe974001c46d04c003271fda0002801adf00018080011b00d4a080429e6d240018081144900018c801462317c01240a700eb00000c80f87f82b402aa659ec800ba08055390005dc80121240e00024da2b4801f408017ff002450816c08003fd1e6fa8801a04967c00360814b4900221880660800b99007594805201e018018602459400260800757118eb0800c286048004209244c00220801c4f0041d0800c08038d50005b88038080026b06bb48807873c6e80078b404880112884c7c041a52191000360808e01000edc80200804cf10008d4803c03f1c4001207e2c8001894b478006c,
  0x804c1b0008dc804408016b5000a848174080d823000e6c8004418254002008001b75ce70c802a080092b0d242880100d468800c00305e8014a080380500e22c8090061e0c0012055ce0001209d56c00680297f4004208001f308004c101605900a20c9e9c0048080335f00271c801e256468003008013f9002a28808e08000fb5e6584817a107f2803c81f4bb8004803d7a80010080397905db58803e03ffd400121fea88006608007ed003c64807272eab8004608399250000cc803015618c0012154ed800720801d9f00390c805408003f1a726ec801432ab840196097998009e0800599d2476c801e0803ee1000b30809401ba08001408003fb24ed20822001bba001ee0802f401f604693800a809022800540804177000ea0803208063d90005d48064a3080c008c080364d005f5c808a059df8003008019970054f88018,
  0x800409a4a1b0800e046ccc000a0800095021360801227b0640080130f6c004601e0900128096599b0000208108081bfd90004f080040803ca70003a880381a8e6800043a7070002a1671e4002c4604d4007203058002ec459228003008643130002288002082dca70002bc803408120370000cc802608000b3032c30802a080227500082c80b2080548f00043880364b97d4001e080065b07c530808ab4d194003c0843cf700042c80265c50a8023408013f3000fd08298080118d05cac0802008002dd1a9780803a080178d1aeac4800c080af2b0001a48002b64410004e080e161004b8c8084047204001249a9a80022080ce6500188480440802dc500a0f4800a080de5b001d5880660a99bc00120803e810067088062147ae40118080001f08000611b240d03d80800fb500938480780ef334000e02b588002e08002830a2d5c8026081d9530001008078080042d0190708016,
  0x8017cb02440880540800ffd2028f0821c080351d0706c880d803b0e800320800869018ee4802e0800a85009618801e9b8eb4003619950000020817dfb00067c80180804513007cdc800a063be8004e593a9c000609aef0000208175a3001cfc80960802c570006e080c6080273502215c81c216259000a60806e9500152483140800b3f001c6c80fc05357c00120815f6b0025c0802a080064d00d6ac803c59935c00b2085295d00009082ae2dd03c002e08263cb0007c8800681ca2c001e755fd00002386a2c0006080ddab00220080641fa2c800182d32e8000608003ad07ad0c80780421ec0054082d5150001148002252aa00010080002508000ad2952c1008a3334740066080002908001fd1393e100020800d1f052c0c804804820c0468080150b08413c802e08006794984e0805a0253ec001e1b9e10005627f97400605b2b240004080029500f93c8036,
  0x81f60900011880123d20dc001e03eac80016080184301cd04801e276a500026af14ec00100e17140068080546d008594800a6328e0001a0802ee70004b480060800c9532302080a20800c2f0059cc80b40809241000d4c817a623680018a08064090079bc801e03ed30003602264403d8080ef6b0018cc82300804fcf0031b480602189ec002e231bb8007408028df060b3080649bcc88001e080037318764480260804f25003820800a1cbb1c00180a4708500000c800208066e3017fa88042080014b00e1dc8036785368004ca5eb50001e080017f03c834814008002c552f7ec81020800283009e5081c807804000060863719000244810c1992fc00066bee90009c0eedb800501e5ac80040d002a8002c080033501f8a08046080006d080038b0491dd0024188994010a0803b81009d58813e0566240060082b82f000b0c800a35b4880018,
  0x801537049fa08046080094d3d518c80200816d59002b4c803601a3c800100800035193068803c08041bf0361b080aead9a540006023aa80026092104003a39217800124dda2c001a080156709a5d0801e0c94e40022080031302e65080aa08000670251cc803408000d308003d701ffa5013e080738d008448810e196794027008022f7065a0c824c07fa1c00440d006c0052080002b08000c50b1cd9013808009ad18ac388030080005306ac9880a40800e3b008600806008346cd000140803008050c9000b20803c081eb150010d8807e0308e4000a03c738005064a858000616d21c001c0bffc4001e731a4800020800b7b070ea4800ca6049c001e08022bd0031a0808a21280c0084080e789002b2481662a83e8000e081a1010007c480c616e010004e08f53403dc0802eeb003a2c81c2080501d008c88802408003df0067b08030d285b000a808011830025808104,
  0x1d06dc002012841c000c080383300040c80a6080015d081df8801e21968400140802263001c0c8090152edc059412118402683b652c002c52f3cc001c0857e47000294800272f3c800c00330e800a80800949098728801608007510093cc80620bf8a80042080002b0b890480040321840044080faab00150480460833d81000168800c082aea50002a0800ca7c6b8005631d83c001c0802f8305e46480b60800ffd07a4b8800a08004c73189548062067760021c109fb801300ed078008008029d5070af883ba0800859038f0c80060e9f4800343ecb20003008013d900618080ae01e77400ae080224b04b9a88006080a56d0003b480360800eb11017f0805a04d304001808217f100062480ba080bb970027a880240802a1d0c0330806c3f67c8008408060790012f0802608096a9007b8c801c0800071080033702a3b50002080032b61db78808e0b5f5c0026,
  0x198000032080b65900031c80ea023f3800be080c95f0001d480204c160c00d008000ad04395c82d602844003b40800f0d00be98808a031e0c0018081479d000594801e0c3d68007410d8d0001808000c57684c0806008002c51d4200801c080030101cd58800204d954001808006f128398480068b53f800347dd360005004c48000580933f00044034408002408009f50125008024080187f0cb188801e080881b000ab4800c080d3b1003934809612b7e8006a118a940002080003527e2a08066037f6c00c021236c006c081f12700064480e2a6b25800a40813a6b001ff0849c4da07800920805e8b0097e4800a23124000549d213800d2086da9500011480120800161240db08054ab7338001e08307090001d480561ad4c0000c08000431a4c88803051254800362f1d3c00040803c1700186c806e0546e80016,
  0x801505003d808002058e1c05b6225f3001341dbe88002808004090c3438803008009850091f8802a089820300003c809008045f50125dc80065bdbc8002cae35e0000608006b9003c648030080009d029e0c8040080157f288c0c805a080c30100a08080060800649007be480140edc94008e0806a7500fa50809802150000100801459023b20809228adbc00760bb7d0004e0bb1ac0044080434f004f3c801878c76c003c07e83c0208aae6a4001e75c4f8001a086bb6300002c80e208000ad78f540800808341c9000070803c05cd080064076d7000dead321401d408000c70a20b4833208008db0359088064060ae0002c03936800402752380038083f5ff000038807e0800f6b009434800a080207d01957880800fc748000c049430000a08007cd00ba54802a080835d00178880123bbd3400260800653018868800c349b800040,
  0x8005cb00b4a082c40800463006a58804008000a70290888002080016f03f94c8004081adef001a34800602c04000125f3ff4006214d63800540807bd30034f0801c0b6e380014c7e2b0007808898f70000e080886eeef002480205c00006056ee40016080b6e3004218804e034ee4001408000df080038b0438a5001608021c1008688805a0803e63012624800c029de4027e08000bf268810804808007d300fa408034080043f00f2888006b1024c021c08007cf35981480a808084610011c4809008009ef00aee4806608056ad00031880da0800e092904d4807608004c1003d68808c08018a700a960801e08135b30000dc8016328f380098afbf58004e08196390011ec80e8080082903d95c805a080a427001ea880e0082ddf90005a8808408551930000a0805408046c901e3c8809004bab8009c080611b000ca082524f71c4000608008ef1672d0805802acc00030100008b6af0e0802a080f93100093c8006,
  0x3fca8007e080138708ff4c808a4434a80002035dd400d8080021d7f36cc80223754200102080095f07974c80fc3c8b8c0042080da9f0001e080e405a918002008116bf00011880300806fbf0006288036c2fad4001042512400680fa98400120801bd1003bd8810806815801860801979004dec802e080004308000bf0636010012080425301e87c803e092ea0001205372c001e0803b59031300802225170c0006087e7002540806c6501188885080800f31191058802a080124105b70480120c0480001a1602f4001608000b3039c60800c08019ed06d1b8808a197ea400f0037c440096078618019208061930026dc80086610fc001e0800c4102e3d8804e08006410120dc8006080031d00a5b080120ad6d4004e0802f4500091080d2080063d09601480dc080055702ccf4802008080cb005b84800608014cb003f8880463b42940006080009520055083f8,
  0x1faa50007e9064cc00160419880048080010f023a48802a08002e70051b4800613210801040804855001810808e09d4e9f00000c8066a5ff4800680801f510007d881ba0bf52c003c08f64c0086080049d03b00081da0a50940072160748007e0803a15001ae482164b32c0001c08001b1013308804e08eb9b7000054806898926c001c6d2144001208000b307a7c080500801fa501ed608082080189b0daab48054040fbc00f844a7b4002a36ee7000341f4bc8001a080022d080033b033eb5004608033d3011058809008eb97500001880086e7c5800100803acd0015a880de080109314625c80a2080bc5d0002b8806208036050015048450080312d00278c802208044db0014d08024291c18002c13c51000225eab4404ac05d92c0042891b5000040807b5f0014b88038b44b08004e083febf000164802a038ed800101b01980030,
  0x583a40018080002b08006ad0c1975001e03532800620800043080014b144d6540ba09b4c4b000010802a0803b3900076c802aa5e5480034bd738000620a370c00b40800e75001894804c0803f0d0039b4800c049f5c002c08001854128a480460800c9504a340802608021f500d33481361c5af8001e428eec0008080303b004894804e080016101fbe0802a18a8bc003036e51c003603cb000012647fbc001c0890d790000548018085048f00018c8006080058f004878803c08003710800641004c510054bf27b800140802089080ea080f008036b90522408046080071300c294801a071c8000cc080230900213881fe080058101e93486240801eef0a6b14801831bbfc0004080472f0014c48012080137b0797e8802a082ce0f00072c803817ef0c00a2080016f08003050238c1002208011a500219c800e0800bb700e5a0800a080136910c3ec802a08087b300025880660804cf1009e4c800807c09c00586535d4000e,
  0x9b97ec00d608004690294d8806eb08e8c0012a9a6780372028e4400be0800a8500220880300878e8900007880120800fbb00351c80427333b0000e07157c001615f3d8005a087612300003c80725ffc10046a0320bc000a088aef90000488038c63fb8000a080178d004c2c800801ca2c0046080091d30e358802008001c11d12a880ae085677900020c80042baae4002a0ed7b0000c0a996800121b6d2c00181c2774005a08006c506e1308104084cce7000158801008039a1005208802a08028d5016be480385bdcd4005a08011fb13a5d080160800fd901faf4808008002510254bc816c9fc54c00260800329080034702a3a10012080062f07d02c80040800e3b01fddc800c1bcb1c006808f796f00005c80420b42c8004e08062ff00576482f40800c4100533c80a009992fd00002482b4080006b080006d0d802d0094080022d0f2fac805a1e0c00000e11093c0058,
  0x61de0043e26908401000aac3400260800047080017b20c93900100a5d08003c107b8000540bd7980006085bcff000084800e092210001c020238001e0942b401b80800f7f0020e480121825e8010604a48401221ccd98009413473000020803a27032f8c80660809b8d006da0800a08031d506a134801eb35890003e08284b70000d480be08009ad00dd288018080136d0059b880780800d851aca188060268a88004403fa1001d2080298301dba4825804e09c00383be22c006008a200b00008c80280d5534008a08c838020a08000fb080018d107d55006606046801d60807577003b3c805206d668000e08303c100011c80d8082923300012480880bf61c000802ab2c00609005d4007c084c5650001ec806e07fca8009c081561f0001a0803c21794800580800f0b04a778801e0820741000084803c09932400b0,
  0x317628042602bd0400262eaf2000405e9ce00066088a34006808051e300c55c805408995e100002c800602b630001008002bd21c3f08026082dac90000c48066088c880018040298000603d804004208048a1024748803a080207d0028d4802cb54efc002809717c00140802ff50105d4802444388400de270790007c1487e800d82c64d801da1e020401e6551ec8003608000a30cfe94801e05cdc000561e017c000a050a00000808005d5005cb0803c3e8fb8001816ffb800240805c05019d0080180800ce58afef0802a0266d40072080052722bc988070081ae99001248803244d52c00fcae4c3402e2080010d07d0c8805e0805e270036b480145c3444001801bf7400222b3d400038070a9000340327a8002a08000d301545c805608000c703e8a8805208023f300567c80f2,
  0x11c260007808008f91269d080f6080430702fa74801c03d0d4000216ac9802260805dd7000264806c08364c300033c80320805045015500802a273fc4005804c3a40048086785b000024801808004b12f3f7c8002080010f011b4880ea080119b131b64811208b14930000c080e62a7fcc002e08014cb1f627880125243dc00f608006c5005bc8839c080011b04cf50801a0802e5b049504809c98468c005408016ed03926c801e080032ba5ef80807e08004c110316c801081f3e400c808001b101839480ae05693800060801da5000a3c8018081780d00124480ea083818900008880040800e170407a081460800b2d0014ec801e080cb99001b688016080001f0800029213ded003e08050fb009910801608009050158dc80260229d8000a282b04001203da40004ab93e7c00460802c2f01a6a0801a0800fbb04220c804e1ec0b00060080029501bfb0809a08007c300921c803608006f71040d084440e7ca80018,
  0x29663c013239add80022b2e1440032096fe0000ad6434c003c6b5434000218665000dc08039bb016608813208008830e7e6480320390d001446994d8003cd809d0000613b4c4005890d6a401b2080319902591081200805a0d00181080de084f140066100007f08dc8880940812d610000c080ba081aef10000fc80a484e5b4003402465400060800cf70aeab0805a821c34006803329c009c08002e313264480365bbe980042084070500024480341cb864001e0800241a5dbc0803e08007bb013f0481e00ef74c012a2fa570017a501b94015e0800151014f00800c0801615001418801c0852f0003608005513950c4803009740400144500bc003a08003f101fc98831e08008cb040d3481b8080adf90015ec809608017e90036708016080280703384c802a080138108dc90806c1cae08002608053f50055c48096,
  0x800dcd33ce88801a2ccf0c001e08020e3001178801e062e54007e08019ab10e280806408000a30c0378804408027a709013080ae0a690c008434226c0054080041b007d8480485cefcc0030821f6c003608003d71ae4c880340809fa30056a0802c086f565000058800435c700001404fec80010080050b011448800e0800989670b2c804627c5100044c818d800b808002d70076c881441ae530005c08275230001b881c60a1d51100000c833e0819b35000c50802e0800cfb7bc744800872d6f4000605375800220926f910000248072080085d01ebd080323277dc003a617358003c08098e3000960806c07e73800660800137080023b0194c5001e0800905016800802a0800be19a2c9c8026080004908001d325ada1008a01c75402bc080159b02b9ec825e0800af301a6e8801a0852dd5000104801e08719230000288040ae316800080a977800280816480062080077900602c800c,
  0x8000ad244e24800e4aafa00030080017f080018d04f341000a0800fb30030b4800c8b836c0012082d4f900027080260803ebf0047a4800c08010a5050fa48006080033b3dbc8080183556d0063c05efa80004a1f250006c058cc8003e08008bf003dc480460431d000620814329000e24805a14ccd8008409dd34f000010800c7ef1180004081624f000390805a0802ee700167482d2080006d04fda8805808000c1043cf8802a080102109d1ac8026084298002e0800c9d0059f4808c97f3b4003a0808ecf006fc0801a085727100002c80100800653407ea4802c080037108006a3005e6500b8080089b00390c810e04f96801a40801c2b00774081e0080694300408080a21d6f7c00cc08000470ae1a480560846cc300042880120d715c008ad06240000c66a5c8004c082750f000270806e0b518c01180e42c4027808016c3054c0480400816b7d00063c80260800ffb04c5588006080fe4d00415c800a,
  0x8080e1003d80802001c840003408005cf013ea8802a7ca49c010a0800d5500e65080285812e0001e4bd32c0026080051bbe93d8808208008c307aa9c80420802e93012510803616896c001a746ef0002408080db00fb18803c0f95b0032438cf180108080a8fd008b5882040f50b00180090960f000010806a080c24d000264804e052f2000386962b000240800e8f042b48804c0800d0f00b4f0801408669e30000288016080170902070c80200800fd30013b4802208da0bf000018802a0800bc3091c4480b6080038b5902e8801c08007450030c0803c08073e500c3788084080026b0105c0802a088a2db00009c807208015c10501a880140814cdd000260815a439f4403140800e27001c6c806a08017b32b14f080660802c3900bacc81f2080046949ed80819a082c68f0004048060061d440036079ba000100459000042080122901809c8020b82d0c003a080912700c64880500199d80136,
  0x801b3704464c801208001850126f0804808001fd010a408012081c2310000cc801408002f507096c8052080429103ec10802640aedc001e02e2f8000c0806b8900091080827d83a400c009a5540320080230300392c81725a99180026080049d028294801208026c900276880060805e1b016604801e080003b16cff0800608007cf008b9c802808001cf05f2448108090b43700005480260a8c5b9000008801008157c1000a388020082293d0000c88094080017b0a443080f60c2d9c02f60ca26800de8fade4007c08041bf0124d4802c0814243000a04801c4e474c008a6c1260004208067370004a480060800a97025e90800e5b2bfc00100800f5900945c812008003e533176483800803865029bf480dc02364c00fe080c1e10011e0800407a2c8000c154980000e08000d3012f4c800c08005fb00625c80228b2708004e0803c89001524809c01dacc0042080269f001dd080140324b80004,
  0x80d405001230805a08040b1017c7c81f402642c009666440801fc0802ea30052b08056080733d01a774805e0803ab700472880141c7480003008002330a92e08018081292f003530802e0800d871c320c803c914a9c0072080055d0e5d28802613f0f40006d97ea00028080008b08006df019e910024080016f5697488018149f28000e027e5400de0800b512f324086f07990a00004094173d000018803873d5e800520803e05000e7c804208000e36a2b408278092d10005805d1e0003c4971d80002096dc1b000014801c5bb27c0066080f21b002b2080080809c110021508096080f0ad0013e4801608025b10110588026080595d0295e4800408006170b10b4800c08015d7002f34801a0800d3f018268800a0803ba501bd8c803e0800ce305e508804e081d9e9000154800a080406702113880c20800e3b01849c8096080668b019fb880d203d94c0136394cc8021c08001c14c01a080241d0e9800d2,
  0x2b5bd001a008023c90009708012081e83b00013480480ea6bc000a0849207000228808c081458b000e50802e0822c430000b480aa0807af90006408022080095900333c80060801b2300645080445011880084118be0014208003f500444c81921e7ea8006005ef3800680b6078006c0b8030001c08000830250f880020343fc0042080169f097bb081c6027fcc00ec345d94033a15c1c80122080a9d9004d54804c0800b570d398c807808007c38d5b4480020800d6900317880421c68dc002a080004303eb7080460800de50013ec802a1ab65000440805147027128803001d93800241c2d00002208039cd003a8c8020080490d0145dc80181477ac00100807e29001d4c80d20800025adf958800e06fa0c0024080074533483480361c29e800e208001af00b9dc801450dafc018a0b4be8025e07f7c4013836615c00620800fb5006388807c,
  0x3b22c002c11bbbc001e0fdea00012248c8c024c08016db0ab98c83160800f07006798803002dd3800200802203056068813e02c2fc017808040a900039c801e072390006c08014e30e78e8802402d510002a09971400620801999008ff8803c080a4570002c08046cebe9c008408021fb000a14800208005b3002c48801008000b506940880680b95e8019c0812239000d8080540801b65002118800e51a90c0076302730000e08000e314da4c80b8091f38f00002483f8023df40040084d22d0000fc801408001750211fc802e0801eef00c1508024215fe8000e080136900155c8076080006b0252008020080ca730001c080060802ce1003aac8030080049300383c8072080263500e4d0825808d322b00004080be99416400120811d310005a0806c0800c07017f5880060800b1137275c8036080032927fb70801e0800a8b1e4f44801a08047cb0484608094142218003031b43800e4,
  0x81a9c900008c8096080089f0155e0801608069f7002424802401bf54001452d6fc0034080007f29f874801e15306001260801e4f04b234800808b97d30000748082080007103db0080440800f9509deb880660801d950054d4802408046c9024994800402298c00060814d0b00027080060815ddf002bbc80444fc3cc001c08005fb18a86c8066080aee90005e88006080023303f3248078080076d00285c8096080d481001d70804207050c003c080092f0028bc80620801a05000e5080640810ab90001088014d7eee002560800a8183cebc82940801ddb02556c837e0801efd01371080060800191011904802074deec001c080d2590039e4800206f998007008287510005588074081fcdb00014080280800e750168f08002178bdc002e2d1d70003e080001f07b7b4801e39b9a8000a54789c00660327d8003808003730a54788004082527d0009008056080344500299c80c40802c930358748032c6cc68015a,
  0x37438022002b848003884dc58007008018d7273e888048080d98b0004c880380818afd000208824c1da8b002ee579d1c000a1f43400018080019910f8908026027e84003a053190007208005770e9c7c806c0802d1f002db4806698e008004e0254f40002178c58007868c558005808099d7000618803c08034810375f08002080356f00097c802a6476780234027170014a03545c004202e6780004080008339b190803684af8c002a087c25300003080560806f4d004aec801e0893691000028801c08037f3000f90800c08002cf106b48803008bb10f000018800c0800a57453e40805008025cd0380e0803408001b701ca88800683ab6400660776a00012080013da9836c802a4a0268004a080047f48649c803c019a5c002808001c90a0cec840a08101ed002c688082135c840272080460301b6d0801832d4a001123e928c00f8,
  0x80277f00e32880744af0b00046080015d166f5c80260806a3d000358800c080030101d1a08028080164f02b89080960546b400140800c2f0f24a4808a08049df0004488078852298003408783650000f08228080034709bac0849e10c79400624ea1c0001008008cb1b4020800c045fd8002c2cc410001869080000360803d37017974803006a52c008408035a10427f480605dc8bc004008051c1001d7c800608015d700696080f2080a49b001acc80ac0a9c73b00000c821c07dd6c002a6d17d8004e0801763000aa48032127d18005a0800c110034cc804208007cf003460806a09d9ddd00000c807208008e9002c28801a6f8d0400300c649c001e0802c69001558804e0fb7ac002a861ce8001ea0d654000a0800a750264788038021f6800ba0800fa1097d54801201c330003004bf5000041b37680030024858003c26463000bc,
  0x30261800220b4fcc00aa08ef7000ee3d44cc015c0803af305c36480140fbe3c000c0801669000e8c8012228968007208000ad080019103ba7d023e5261b802dc08145070003c0802c234068001e08007610022e48030082ed9f000274800a08096d30002b880240f3330001404908800460d23cc014008004190070c481360800a99074250821208106eb0005cc801e08053e9001010800c08095b9000c08803c04786000760c1254002a08000710203a080f8284d70000c080024b080044901ec59005e02f06400140fc37400060984680028080050b300f48803c7fb66000140aa2a8005e01e32400a808027550013d4836824f884002272d308000208003f10620fc800a080003d08001cf4407010054c4e198006c080e35100018080de2d8e2c001a08056d5000b90809608012790a8cdc81a224d6e0009208059570004f48054080204d10cacc802e,
  0x80016f1e204c805608327d70002e0801e69a9dc00067518f80012080ab0b000cec818c05ffbc05040a36fc000608098510015888034080085f02c2e0800c0801ce102e90880204fd8a80004080026b006780800c0234d8004808002699b62f880c0080016f0398b8802c037d00002e0804fcf000dbc801408044a101cf1c805805febc00200827e6900005c80367908e00042080295d01c40c829e088a50b00012080fe08033c1001b74808e08000490800175044d1900481464d8000c08052190266a0800e08015c500112480e83457ec00bc0bfcec000408004fd4067dc800802443c002a08012b502f0f0800a080481d001aac806208002f9080040f01ba590034080538300033081020800151021b4c81ac34c52c00ca16bde0004815cb70015c080025f0068888062080f60d0014bc802a084836b000140805808004d50598b0800e62e264001202c47000700804c57041a30804208045c700630c8002,
  0x800a9900cfe480c00803d4300ad1c8066080352d002d3080128a983400b00685f4016e0a0d5bd00001080b408002bd017438819808020510b6728804c0803e0f0076e0801a081c1db001804800a08b5faf000018808a402204003208007cd002b60804e759b6c000408008bf0063848012080014b00cc18801e085164008a0800167121c6880aa08068b1000424811a0801b4f0023c0804c0804541012df88344b57aa0000408061c9001128801808db06d0000188030080204d035b388012080738500933c8032494e0000102f0ca0002c0809a4b000428806408001a56f5ac0826c0e2898003608064f900122c819015f78c01b015422400084cf754001c081110b00012c804e080178d0230e8800608450b90003cc800e08055c900071080180326c000a0081bc55000480801413c4080048080159b019868801808012bf06f0f880ea9ff00400581d18ac00729a971001200806c9100471082b2,
  0x15fe5800600800115196338802c0845a63000170819e080065b100b4c805a0803ab70099a0828c080a76b001518812c0804963032af0804e71afe401080418bc00c6026e08003e0808c8f0019cc801c0808a5f000294802c08001eb01e694801203d28800c6080051b0252c480160804c79001e9080600800377553fb080d40810c3d002a58813e0800ef902083480460835a01000120800c0778f800aa2800dc010e0800175080017b010dd90142080085f2194d4807a173120004608001370e910c8038c8990c03903a84f4001032b164008c25a58400780800be900ee1c80ae4684c0001608116ab00024c800621784800964d6cdc00180861c210000848006080014b0aa820800e57457400d075bcf4001e080025f019ff880aabb3c4c01900801877009dd4827802ad3400100804f6d02342480720800dc70203408186082e1bf000084808608005fb013c4880061588b40010,
  0x23990c0034103fd400380801933004fb480d6cb1af80038080a459000478804608003710d75bc805cd5af340048080089b17cb1c800c0800c110016fc8010352cbc00b4278094005401e024004a080019108002e700b2b901ce080306704ae34803601d0f0001c0801e3d000d68801a08019ed00cc8c80100801a03050cc480560817acd000118800467c2f0000605c904012608198eb000a98802402cf10000c03f468006c080020b0088e0804e080421f00b5148156364368005a08008dd01a874805a08000c7202fb0803218c4b4000c1ad43c00488dd78c0358084c1b900029482de080276d00290880400800347004848800e080017f2b4ffc800608006413d4dd0808ea0ac1c009e08b1bbd000088806a82680c004408437950001b4804608024d902b5308008080109d01ff4080180402d0001008001bb382110806c0800f59032778801408036e3001610805a03e45c006a,
  0x8000fb40020c804408054df000784810c08003350293c480720a0158017a5bbc3c001a080022347b5e0806408000ef080568811c08005a70486a0807001b000005a08007ed5a656480bc100000d5f3a94816608001cd0187688018172728004494f63000240808df7000338802e4de9d4001a081a8a5001b5880125f0504004808006d30020bc824408001fd0075e4820cc291f400067b3568000a080cde700030c800c08008ad0ae48c8026abc520000c0207e800300498b802080812b69000528811c077fe000640553c8006808017c9054ba880460805afd000f84809c08087dd0035f48114080013d00d5fc803675c030002605b724008e086c8800383af8b800700802027002dd88002099e7cf00001c807e0803aeb001298801808c278003a1c281c001a08000df0800407054fe1003c08032770008f8800c08028510005f0806408001af1115e882060800eef05b5948390,
  0x800305262f4080d006c4e0002684d7e40004cb64540050080a9fd0033dc801208001f3008258800a4c3cd40008080134f0b138c805808004e13418bc800c02a1d4004a085aaf700009880060800623054d1c80401c788c00ea080109d001398817c173e90000c086a8800283213d80066080336701e57c808c5722840394b6b9a4003c08000c10173c4806e084003100005880160804801001c5c8036087fe5b00003080060822b4d000924807abc90500066db10c4010e47cb28019808027c500dbb880b4c4ed9000ca08004090442ec804a0802351007e08801606a6bc000e1c1da000460802fab05a1ec801877febc003e093c69700002881244796a0000c0800713091368801808006f1002778804a0cb104000a080044f06b550802a080a85f0047c480e002f2b4001e021860005a05c23400fa08015430010388036080025701301480c0,
  0x819a3b00029c8024146ec40060080582d000334803408009fd00f9b480420801c2707eac8801e08059990249248002080093502d0c88028080cfcd002508802a17f97c003e08005ab69df88805a080280d017b7c802e0800ae52dd278802c080008b42aa808004070248000e080038f2f794c821c08048310029e4800c0803dc100ca34865e25e3f0002408006a39de4c88008080004f0538288006080f7bb000194800408000b30800335031f450050080310908eda48022080009d03540080029a241c005808012df00309c809cb3558400a2438690001808029870694e0803c080d181001bd8806c0801a89001cb08032083db1300004c800a65b638018e0920b1b000014802208011690293b8802601c0c4001c02187c0014087b4c7000154803008001f3008c44801e080009d08007b501745101ea084807900039c805a0706f800de1945740014065e6400d20808ab5000320831008004cd02c400826c0800223006cb8809a096ffc001a,
  0x80032908003c7006f21000c1fc80800106b8668006208000ad080016133b9ed000a7b3c30004a08005f308cc2480127add48004e7c6d6c00cc082a4c10000bc806a252270045008727001e0080455303fb708002080015b086fcc80240800d2101d0748036080bbdb000278803c8b0940000632530c003c081a8b70000dc80a20801f0f052088808a0812f2b0040c48124170cac0014093a0c0012080012507495080d606be4400060882c39000078812c081268f0003c0803c03e32800020801b2504e79c80280800de500347480c0a94cf4008a1e07e00020139f60005a0ed394009043573c02a4080279d00545481e6142008002c1bb7e00030302b0000780800acf06aeb080280801091002340805c06a8c800541008e001da1b9394000a189e28003c08002d70145e08074044528006a08003b3013df4809c09b3ac00f8,
  0x2fe920059c05b4c8005408032590178008010bbf260001e08005170407f4800ec7b218006c08006cd00305080beb64cb40062081c89100127080720801949001bf4802e095f10000813d4a0007240a864003408002098b60d4801a041e60003a0605c400421d122800140801ea101af8080360c9571500000480be048498001e2da6bc002a080089b021c78803201eab400be0800607017fe8805408006fb99468080382fd7d0002a66b6bc008202f26800500a9378029e080089f01032c84c208001672d24188002080092f0277dc803a0800199032460802602237c002a08000ad0bd74080360800db7004774802e080004308000df29b879000e080134300e8dc805408002cf0d1ecc803408004e12481b4800e0800949154c108030080b5ff00293080280256800002b8d7a4008a080006505fcc880523edffc00c6080004970c668807e080a14100078c800e,
  0x26984002a080059f06d3588066080cb9f00013c8034a68d2c02e408e9f3500001c803a0800d0f001cc8827214ad1c00d808024a1000dc480180800be1004264801e080085309cc28801e081cc330018948046a2fc0000f00800c610019208110080040f28280080840555e8001015e148002008012b30016a88022324144006e020fd800b408196ab0002f0802208036bb006e34800680c1c0001808003b3003d50805a0fd7340048081eaf700189c8108080bce100305483385756bc010684ef4001ce08003d70b336480141305dc003c08056890003c48034100001d38337c80060ef5b0000c08013af0e4eb8805c080015b02b240805453b4d801420b4834000808010030022cc80724a9c20006017fea0005e0800c0b037ecc801e0800059029d48806008140210001f8800204e64c00cc080188f046094802408000e908002ef0558350076081500d0002888240088f71d000048803c,
  0xc22aac003e2338a0002408077e100bf6880f408000a308005cf01ef310006080035b01944c80020802fc3028160803a080058f5d465c80360808957000540815c083c90d00046883780806d73004d58812208a8ec300008c812a083ebd5000180817c081832f001448811208001c1251e2c8014662d140060081112900022480a20ad368003008064930007d8806a4ab7ac001405c3e400361ca8d0007cd68a3800020802795000afc80a6082337d000348800e0800f2500a88c802e0801ad5006bd0804e080359901f3a480060821b570005b88024080067908008330030c100b60809d9700098c81361e7398006c0f02d0002c01ec28011e080033b0057e4837e3c888002100802605004020805a08037ab0075fc80140800d6910d69c8024082257700014c802a032398001c080017fc416108002027074005a067688004008191b900085880cc0800ab511ef20807208006f125bedc801249fae8000e0803e2f007c648018,
  0x80023b01eb0080040812e69002478804208384470001d48098080607300233c81de08a8211000048809008184450000d8801e17f58c001a08a1b80304080150b00de3081a4080003d09913880800804531022388801803ec08004e83e0b4001c76a544005611808800a808023c900261880a6301c5c013a14f0d8001e080bcd500214c805208036e3000408802408000fb1f7340805008000615cc7e0800470387800d2d7d684001437de9c00120800c6100a6e880c4080003b08001e71fa761004a0c90ec000a080213501c5788074158710011e02a36c0230088b4a100007c83a2060c10003c08002f90e8ee8802e08003fb2c559c804a032a08000408001370b4fc0807808a09270000308024080015d082c988018314c880098b77f7800300e9fd801fe080283d00074c80160f14a00084023358000808052c3000988800a0d8b1c00020801d7b008f50800a,
  0x90ecc01cc9b6d0c038601f9b8003a0800097080024b01c38d017408006bb00bcf4816e080136d006270806e080033b3456ac801e3666b800041000017abcd5080aa0800d0300979c800a08020c30043c8801e080166f0041348038113e9c006c0800e4b00104c802808037df027d2c808c05c39c00463a479000200802a01005f5080360800ae5075b8c804c0804a4500099c80660801e0101a580802a0800ddb0204b4804208004cd00d638809e080021d01166c812646f76005980dbc3002ea4108fc0076203250000224d40c003a75f7f800060c5afc00120800071312af8803042dd580026086ed2b0000bc805a86bfb800c405f2e000180800d8101053080540815a550020288062080392503f67480280801b0517c6f480800700c4000c04450c001c08005e711d594802c08089f500b9d48006,
]

theorem S0 : RSFrame.seg 52065468000000 52065468997562 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010451540104411050111500015414110451445501451114510500410015004501400410410054400504510451010140044415011100510104011455154010440011410110011401511041114450045014450114151400414414044100005010444054451000001414100541504014014014511451411404454445545514515050551514411555404555545115455450511400514515114511140415515550510454514455554545541545411455454151405455454550541555451555515455415155055451545510555410151401515515455554445151455051551510555455555551511555551555551555455555551555555555555555555555455555551455555555515551555555515555555555555555555555515555555555555555555555555555555555455555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065467991808 0x0 D0 7591 = true := by decide +kernel

theorem F : RSFrame.finOK 52065468000000 52065469000000 52065468997562 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010451540104411050111500015414110451445501451114510500410015004501400410410054400504510451010140044415011100510104011455154010440011410110011401511041114450045014450114151400414414044100005010444054451000001414100541504014014014511451411404454445545514515050551514411555404555545115455450511400514515114511140415515550510454514455554545541545411455454151405455454550541555451555515455415155055451545510555410151401515515455554445151455051551510555455555551511555551555551555455555551555555555555555555555455555551455555555515551555555515555555555555555555555515555555555555555555555555555555555455555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065468 * 1000000 ≤ n → n < 52065469 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065468000000 52065467991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065468 <= b) (hhi : b < 52065469) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065468 52065469 RSData.cov b hb hlo hhi
