-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999853
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:07:51.680878+00:00
-- url     : https://prove2.me/submissions/ff9b2e46-9b4b-4077-b2e5-8af259b15cbb

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999853. Every even n in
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
  0x16fff800bc0800e7d61b5e080182540b000a20433940006080028d01c5208022077db4005404ab44003630e718001207fc740014080127d0d613c801608002c51103708042023cac0032080155f042538802401fd20006c08012df002f78827c027c7000220800337007d1c82120793e801f2080700f0006f481086d5c14009610c7a8004c08005f3981570805a08172b700065480a20493f80042080f40d00488480180800517218bd4803c0c5394000c0800083c059ac803c085bcff00009c803c25ed44002408005e700cd14800cb4b064005c072c8c004229d538001c50c43000980f0a00007634a964002a0801505000b4080080800841172cf0801005583000500d56d000f64697a40046080049d3ef6e880200803455001268808e3588e4004a0800c6101afd88034032460006e0351ec15e6,
  0x5b7b4400020206f0003c089f0d9000058806a080001d20862c8156d1e578002002214800d206d4ec00a0080067f0981e480e422ce84015e02f750004c082e16b0006788158d2227801841b31e00390059d00003802bd3000880800115080026500dc810006a63fec000e08006d30339e8800608005d100f334809a080052f0c8838804a086134001003309c001a080095943d05080160e0bbc0080083b3590002e4801201f160001e08008690260cc800c08026590913fc80720da168006a080010101acac803008000710429cc801e067ed800680801d7100f4b8811e2b868401c82dfc54004405965c005a0802a9701dfe0800a08002f900bd6c81b03679ec02ea0801ec10881a880300801349000c28809ac51dd4006c601ecc00de080269f001b9080120800017080013732d8f5000e03dc90001c0448f800140801069007f90801c,
  0x80011b07e29c800c01fd5c00360966fd3000020801e0802ccb036bfc80600c3cf4005a5b4d100010411db0000808001c104be8080d20858fab0001dc820a080166d002a5880be080031300765c804e080ba7f0054f0800e080a5f70025ac802a412f4000280831f0d0005d080780801ddb0009008518081012f002450802808007c3006d8080060eb2fc00380800e4b69d3cc808a02f15001140800fad0040b88012083aeb90002b4801008fb14000c080ec51000e4c80180802ee701025480300374dc00440801e3d001edc809608000d3067c28808201c854028e36a398001a26d3ec001211dfd0005e443cdc00083d00f4000a080006b48fb70801208080650003cc801a5939c80046081b97f0008c484d4080098f011f9481920809167001b6080621fdc2c000c080c997000b0c80127dee20001e086bdc004612dba800080803445009568804208004fd1dd61c8058,
  0x4f49c003416425c006804c3ac0006cd14a00018080159103ab50810e8180d4000a24b0400038624ad000360805a29000d2481ea08078dd001170821c08003d70b1b288014061d30000408017a50d486880989c43e8006c0814801002f6081ae08006fb0027e4800c08010c10780b4811a08013ff003be882b24237bc000208004cf0b6650802e0863f2f0000b480620e3630006609355f9000014809002e96c001208000590800977029f21000604d21c00dc08000e5080015b142c45002c0821ac7000124804e0800b6f02b3b880fa080014b0a57bc80080f4bec007c1195ec001a080098914b95880104dd76800360864e40218080332f0025c485b0080074f07649480020b6ae80016080033b34271480722803c8000e080cb17004c4c806a08cab190000488018081c9d90014e8801401e1000060082ee950002c0800408091610005e8806c08001512bb420801808006790131108026,
  0xabc660001217148c005a080368f002ad8805c08017f309943080285f7a80006808005ab1e13d08210085607d000070801e2dcc44001c256c14006654da70002a080050929accc8036080002f1f6230806e08041b70003ec80040800241066a8c80426c7ae8021e03ff5c01fe0b3dd0003602e904001829f134001008066410134c48018bf7c9c00240807ba900f7ec803808909050000dc80dc2405f4002a08000d308001193aeb4101280806ff1003fd0802abc3234000a4eb08800140863c7f0000a0805211868c008c68c61401cc0800f2503147c8042082c32f0004688024714fc0000803c6d0005aaa8ba400d00802d43014a3c8200055724000a080914f0005b8814c08006fb06e4d080460804a230011dc81320800ce505d840811a038c1c0078080029300ebbc80e60254300034080011978ac38801a0800509a54ccc805a0812785000500804e,
  0x842a8003a95031c006617fc580038080023b01ea5880c0080039704db488028108588004a0231440022086130008c0800bcb1f8cc8802a0801a2106b404809a0ae2100006436c140018080590300827480142b5bfc007616cf20001e0802c810b2ac480121101c000c208015b5006e5c81d20e6c5800b4082818f0000f0804804656003200800fb305dfe081f0b85000005c2c2f18006c08002f500df10801e1352d4004c0800fb506323480780801619000c0c801a08005c9186118801c080629b007140801827ce70002008006650029508028dbb880001808003ad022e90807408000d301239881ea5fc13c005429fb1400920801669000e08807c080116302efb080060800d850090e480540809deb0002dc824e06668002e05ae3400068080011508002690b6a71027c0a2628000608fad4001601b54000240800851004ea8800c,
  0x80673700025c800c080cabb001324800a080af6d0073c880ae08006490037d480260814e2d000100831ebbdec4004e02a758001804e2a800580802a130d81f880180b4378004a0802dd3006eec800c02821c000a0800e6b5e80a8800e08091f10040dc804608000831542f080ba080410900bf04801e14fa0000120868c2d00009c80b08d2384017808001bb1030ec801e2b2c30010402802801369cda4c004a08066470009e8801e13826c0190083682900005480680679c400f40804d3300b0ac803cc9993c00240800c0701dbbc801e08006851c40b8801e080e43b002cf48020abf07c00b808019a300276c8212088e380036087837300004c801808005f3015664804e08016cf007fd0808404dae801a2b28edc002008002ab745174801e08008711f9918801008000c50f67c8801e0800727015354801a68dde8000a0800c9d006564806c080fe270016ec807802f334046a,
  0x3adec0016080b91d00024080680803a03002ab080a602dbac0078060ccc006ca892ac006e0cc9800262080017b0381cc801208000bf040b78801408004b1019af0800c197848004c044dc000500802db5013760804601b534016a0800295709f4083101c5f6002c6082b80700065c80305bb3c40010082550b000a74801e079cf8008449101000020800fd901937c80420808c0b0008a880401fa8c80026080fc79000604805a6821a8002a080663b000d94811e036d98005a08f1b400420808c1d001f80802c5ae9c8000c0800161c040908036080ed7900038c80581b08940186080018d080024100d009001a08007511775d4804cba5dcc002608010f100bad080d805bde00034049548008601b1b401dea29b1001be08e11e1000074803408007bb00297c808a08072cd000768812608040210154bc80624d8ac8001801d0680072,
  0x8015d70057508072082737f000274803c080014b0acccc802e080146b00328880140814add0002b080220800e9b250bb4803652caa000061d772c004244a4b00054083d01900031881ce023eec001e0800851045510801808003712575e080249a9908001e08004252059a480bc5339cc01c60802923014c2880aa080048b7da47c803c0ee67c0016080006d08002330ac561009c080011b080022300d0990158220828029e08251c300069c80360800aed003210805c094e58000a08033b9003cb48002d768000046080177b009834800c08048010036cc802c3f646c00360b2ec80066080cce5000f7c8030037f0c002a081c83500083881208f83e800fa01a19c0012729fc00012080058f63da7c80322984f8005e02a2f4003e0802f6f00350080546532e802d66f5d64000a70600800120977a3300000c804408003f5069c1c8070025e9c00240800427005f4c802c,
  0xc1c2c0012080410b0007388030068448001447e5500030070870007808009591b466080043fe53800020872d8d00002c800a08002dd00a2c0812208004eb3911cc8010080076d003f0c80080804fff001ffc834e09e041900001080f601ac5c002801bbac004812783c002a080094d03d8908024080073700241882840985c002020805617031e6c81101dc4140046080229d01743080180801b7f1d9d60802c080e9e70024f8800c1bafd0002205af0c003613974000e008002cf007e808028080358f0011108014090898001c08016c3000a50831808003c7146a6080487b4e3000180a09200002080217d002d648052590aa8001a0800a6703a9548042081dd25000080805a08006d30966bc81320800655056f68834c0800611292770808c0802527005048824c08004a9003fe0801e08456d100004c80240800685006424800a08034af0013f880a215aaf400260b99980024,
  0x800295582300801a047ef4001e080b9e7006a1080babdceb400a20230a800460800be177c3ac801208003b933d308802a57ccb4006c080184902394c806c0e9f6400020800209016120805409ed6eb000008807208b237900001c800408016eb051804805a105af800a805ee4801f4080b7a9009a60848a0804c07002f7c800c50b014001e2347c8002405c490001204ce0c0096505c20004a080291103f704800603a400000408003ad28fb7880200223d8008808000c508002f5046579000c6dd6d0003008003df021cf0802602a40c0034180b640008088484d00007c8006080169719516080be0800043a1130c801a08235f3000190803c082ab5f000cf8836a080c383001aac822e04e9180080688b98000408001fd058b00800808074a700f250800a080275f008c4c80500800175054ecc80660c9dd0009008341650002b081c80800dff0bcec0816c0800b2902aca88006,
  0x802719008264808208009fd09add08050080010d04943080121122940028811494009c080040f1bae6c803655aec8000e0bda59300000480700852cb1000114807e08040f700c8a08018080030144aa5081d408054d1030678816415fac0009005c320026a0800bfb0127b481560800f31011c2080424a0cbc000ac04c08002403edc0001e2bd4cc004a0801945001f30805e090a4ef000024801e274cf800a854670800260803b7b0228f4802e29cb80001404d7c801840233d0002a4ee52c001a084bab1000118800408527ef0000c08044051b38002a0482fc0004080073700c714805a0808e7900076880560a2acc0046080290501a0108006080043f868c7481080802635013e6c867a080122b0018e0804e08009c700242c800a0804e530006908014d88768002a167e9400b47d8b9400160801541078ba08044bebff8002e080024101c86c801e,
  0x80001f97f76480980803d0d0095ec80ee01b60001c408000ef01f928802a2677dc00060e93c800600804b2500d71880060800aa9a884dc80160806845000360801463b108022c084f07b000120848c0800335009cd8800c3d73d00006100009702e9148014025b5c002a08080c9011e28803408003b901e180800e4bea4400223817e0008c081089d0004b880a0080307d002a48801a081b9c50016cc805208005d11bb610809ed2335c002a2e37e000dc080008908000d302adc9010e080122b0086c48008081374d00012480780fbaac00040820d40050046084004e0803277091ac8806c0800a7500167080549cd108046208046cf016afc80d80800de50010548018080312d06da448010113d840090754ca4000e0800a9f0497f8803c08005d5004430804c0800125080058f0156190036080081508850c800e08611001cca1ddc8001208003d10b87f4809e0812ccb000458800a3e2e9c0188,
  0x801a03085ee8840c0800c6d9f8b20800c0800bc30041e88012080594b0077c480200c21cdf00000480300801549121024804808066c5000b74803c08036110031e4800a0898275000048802008002090088d8801001f428001458dea00018080f6eb006250806c0806f8f00d6b880a2080094300235c800a080036d38df00800e0800b23001d2c804002cf94008c0800d0f34df0c8048080098500208c808a080096b09cb18803a080143b20538c802a0f47a0003c20512802c41618e001c4409118007e84acb400c4039bf4005a0800a853c426080740803a5b0014c881065bd3f401740800a7520c9dc801e080009d05a678800801e9580006371b54000a2079d8004a31eb5c006a0378900002080e8eb000e2480660fa66000520805ed901835480d2c951780042288c3c000e0804b0b00a7c88060080823300e1c88054106eb0000608007bb8465fc8016080013d08002090955f90006,
  0x80d2fd00013080c01267f000ba0b0824023e07da6000180495900042083fe6b00018c8060080163900c8dc804e0800679013d10804208091db0047348356088fda30000e080180a583b9000010804c09a88f1000018806e202234003493c81c001e08004d5088518801203336c00380805d55000724807c080006103167482ae08020a1001f108018081124f000200802e02fed400181a1e64003e080f80b0003e8809608000bf080052701488501de082002900015080060800d8100690c80380347ec00123d9bd00040080b9cb000b10808408002a509457881d022181800527db02c02001dbb5c000c080004708005110900ad00cc54fbfc00400a00be100000c806e14f6a8004e0803bad000adc801e080005308001a33a5ac100040800bcf0cae4881080d3ed8000c3000003a250d080300aa07000a22222ac001e298dd0000e080ee4f000de48042030610003ad56a140452,
  0x81d23f000c5c800c01acb400cc07fc64000abf5980003c1a5d58018608024fb007e9c812208008cb007118803608276f10000ec807603e3a0008601c7cc00a00c632400320804bf10288b082f407eec802280800c73132688801018cb28001aa921fc000a1a36d000420920f40026a42c40000408001b11b9fd8803c0800a75012b408080080220300bcc08018080158305d7108072076954003408004a31ed9448026080de610003f88022080116f0045b48066b95f38002453c460004e766a040048dc62fc04b80da2fc010008000ad080052701e93d019408001193dfb14800608f2a6500001080460806113000f2480063ea0a8008c6e88e0005a246094005e0805b6700105080566f1fe400eebbf2480096081947d000204803e025580002a12aba4003a08001e76a9c0880320801dd7002c748052080076db1bcd08050,
  0x1df8800982504a804420800a930181bc804e0800115047388802608040f7008b54800608002b3cf617080c608052ff00086c801e087a6b3000088800c080215b0251b08004089d7b100001880c0080785300589880200802b6f005e58800c01f910003608043a9002354800c08055e700067c801c08010930034ec8006080011b2925a880680802af10350a880ca0801421094ee4806e0802ae3000e38801e0801afb00643c804e1af230004c89911801760c986c00220805bd50004c8807a730954024a08000bf0d854080980f3bf0000a080074f9fb3f480320800815013198801c217aa00036081a0ad00032480740800fb300fbcc8154c01aac035089e27c0034185d6c0054080238f1011cc802674a1e800425b6ba400400800061030e0480140800577049aec809408002f9007d64802c08001f7018eb4804c08001f36b8dac806203eaa0011a0834cff00076c80161ed8000150080031d0152a0800e,
  0x8001370192dc801c5631b40084080afd50004bc8024b79e1c001a036230015cad6ed80136060e4c0044032d5c009a43c1d000120800a9f015084806e080050304eeb0804c080358d035658811c0848809000380802e17496c001804089c00260800bcf170908800a08009ad0047f4805c0801a3f00d3dc801c01a8ec01b81a52ac030615e8d802ee0b8724006c08000a301682c802a081961f0009a0800a08001cf385b3c801e08000d305dd50809c0800329005f2880360803b2300204c802c14053400840805527000c1c80340348e4000211c2a0004e3e171c003a0289b0002c08000e508003fd024c29008a1aa28c000a0845bdd0003908032080020b014b34801608001392d054080120802d4900066c801a0800be1011e58804608000b50147cc804808002d7080b74803c8e78440026082e15f0000b880fa080958100429c81a4080045d05d20480c0080015b011a6c823a,
  0x79d43400700803afd02586c808a0808231000d2082c04c66a000e20ac0bc006c0717540108789a440002763670004008002410062d0802a08014cb008c6480022f658800125b6f6c003c0800407046eec80ac0800463318e948026080b8b70033b8804e11728c00286c4df400681ea4e4001e0936a00042080f60500030480480808a350002448130080708700c72c80aa086e280040037308009258b0f4021608002930d83288070037b1800545949c0001a3dab1c001e265b1000d2080aba7002d8c803a1578780092030194043e02e798000c080026b018e0080100800e7133e760803642fbf4000c31afdc00120800ad99c061880060a662c006008040df038094807e081fea90000f080da0cee7c00963dc2d000280f75c0003e328c6400cc03f9ec010c08111670004448014,
  0x84589f000060800601caac007208007c91a97f080fe01c54400ac7ea374003e08004cd7ae4608060064ba0000a08d479d000024801404076c00043b1fcc002688af9000040c77880018080011b8aca988072150444010e0807e0500a15880422a92040048080762100021c800807ee9c00040800ae501023c803e566e300012bff24c001e8783b0014a0800eb10b815487c89927f4007208001f70173d8807002bf9800120aabd5f00000c80423b0940000801c09000241ebca8001e081e6e300013c80100807a1b00e70c8026080244300bb408012435364000a0800a9301867880b492f5e0000c80b2a8003ecfd5a4002e161610000808361d50000e0802208049e7000354804e08005a708ebc080de048b4c00207ff4fc0058080010700e28c80b608009e376a0a881a2080cf5f000cfc81a00945c40048,
  0x2c710401260800529048158808a1f9e4c00fa0800239054d8082420800b47469624823497ccac00a8086d807000064800c01cb940010081087300027c807e08016d900ff3080060800bfb0015cc804a080043fbc2f3080046c952800180806bdb01fe1880240800b5100147080ba080229101df6480bc040f7c01f63b6b08008c080563f000400805e651d7400382d50a400100803b7b000474801e3f62b8030208000531583bc80ca0f162000a8480d50003094f590001a08011d70fc08c80220800a750cb838807808010853b15e88138080d3550073c8800c08001a501ecc0808c08448990000988096082bf4b0003c4803a4212d8002606f1c400162355f000800800aa9079870804235c69c0060029dec0090083686b00069480c649b4a002e2db883c02c413889c004c0802ec30030248096088687300003080120803f7d002acc80620807f19001ec88004,
  0x8018b310c39080941e6e880156080013d00fbf481560802e57062a9080120cc27c000e051d7000360806f1700496c802a08002f5033c70803008375670003d0800c05ad4800162db4cc003c0802f2901689c8006082d4f90003a880200c14f800300802da90091a8806608089fb0037dc814a08002230be3e8802ad23e7400820834255000090800c9ccee800360624b40194081c7cf001994825e08054530008c882940800125603a0080180800cc70393b08214080013302bc388012086b3750002048008080c8e30033048078080258102883480343eb91400123bb57800080f2b780022080169300150c802a2de73000241e56b800142b142000160808a5f0004448006b0de58005c0752b001e00800e9b0aa05080e8080006d08001a34c7d61005a0804bb5000bc4800608003df00bee0803c080f0770001f880140801aab000b00800a080246b07338c803608009fd004980801208002590430bc8044,
  0x804fdb000b98805808000bf08000df65ce99000208606b300002c8012080038f004a5080f6081785100070c82820802ccf04fba0801639a26c00140a69ac001031fa1c000608002a100b2e080180800943007bf0800c080165503d9c880320800af113d7c48144095713900001c80822330b8006202c17400b208065f300348080901981200194128698016008004c101a568820008051d300a7388016034ac4004e0800b1502bb908002080251300703c80540372f4000408125c900162c818e0800503002c6081cc0801843000f78802008013691c75e8801097a058005c2b65b000580800175080018d0b9b81006e02d724001e072d4800040800151102c6080ce03266c000c080011908002810261ed00ac08026ef001f8c816e0d5af8003808007cf069248801807a218004c3eed4000240806ef300b47882ba0260ec013c02127c00180800551076e84807a0805c4d0044988036080b5af000f4480f6,
  0x80b5bb0007008010221ca00054034f68002a0802a970c5ae4802c08004ff0111f4804208000f108004a90418e9000c08016af24c290803a0801bd101cd0480540723fc0018080271906ede4807201e6c00030080033d60b760801808002ef080051100d5f1009c082a901000078805404d610002408012df0603d8802ad33ddc00327b7a9000601b23b0001609711c02a803e044016c02e9440032080013d00f188826a0800503445324804c08b74c019a0801af3057d8881545e8e700038080264b003e20802e04248c00320800029080052910b621001c059778001403b30000be08001c90596c4800e0800dd5004648803a08015650d1e5c800208000b501d5f080640ebf380032080c0910072dc80ee6bcda800720804c1b000c248038bd9124000401a5ec01020800c8900fb288122080422f01c66484660801e01002598804801e8e8006e022a74004012c0e40032,
  0x80549d0098dc810409a745b00001c80100809bb100240c8032179a10001008044a103d11080560800493046ec4802a35a130006408001a301ca888060093498005a0979b7b000024801a0a1ba00040ca9320003601d34c0008080022d080031d0356ed00a8080089b7390fc8024080012503337c80546196cc0004092a75300000c802a3e8e18004a01c88c004045f60c003c117c3c009202760800ac20328005900803ae505bb2083600801bc5001e208018084f6210001f0801e8dd874000a081ba010002a08030080009501e3c0800e08b2e1f00002c80460802ecd0011e88030227ad8002a01deec001e02b0680006bf769c0018056244001eaf4a30006801f2a00040033d20002458b618014609380c001e4c55f0001c0eea5800600800185022ea88024085038300003080080800b5102bf0081aa0802c39001d448456,
  0xb01d001da08003df03136485082a3eac00de08002930d6f5081166dd7ac0006514718000c8e27400022080170f0242f48024db9e940002080d951001390801607077c0074022024000a1634880084080060d1a7600800215a30400b208139970033d880422d789c004808073850026348002088480000a080696500177c8026020da0004e080085309802c8052082fe510005a080c60802fc304889480b608001c9bbaaf8808208005a71a63648096080229f0037c88398080011b080013701268901260801d8703e654803c3cb5dc009c0807d3900ed9481b60800727c06920805e107d84003208014b710190080341fd0e8001808009550039d8800e09800c00286c7d7c0030402234000e0800af103a580804006510000b602e61c002808005ab018bdc802a0800223107190801e14c0ac0026200eb80034080011504c80081f408020c5000e98856e,
  0x83b779000040801e080035f027dc4803a0803eff0005d080420800fd9012ef48020299f3c000c01e0440066106708000a03e13c0044080e203000274806608319af000200806ac74afc00800688c4006608071db0029e0802a080028101d42c801e120d30001e33fb14001c033c0c009e080409104852081ae08004636ec3c485060e03c8006009ca180040081ff2b000918812612b364003c050c7c0002080085f002210809608009d90316dc800ccb0f9c001004838400142258a4002208018fd11a720803001ba80008c034198001208000ef080015101539500060800c5b0023188046023934001a031808006c1107e000ae08004e10e4164805808008ad10b33c8066092538000c0466b000380801b7f00e9c0802a089a8c0064053ae400306b8f8c00540f4a7c00b001e9c40090082218d0011b48006,
  0x8b26c00120800449004b90804809fc60008a0800e3500abfc817006a0f4002a08000e3131948801e4619e400640ed0840042080179b04eab0807e5290d4005a08010a3440be080b05c1d40013008010210082e081200800ce500f060871408006df016608807e08000972171f4802c080094d1994448004022a9400381c11a4003a080175d0020e880020808e510017b4800608001b1027cb880040670e000440802267037318800a664d0400082f3b54000a08000b5024ea0802609d04c00484048cc0084080419300248c80100800859001b5480601afa6c004e0800ceb58038081fa06a51c00f00800e1d0461ec80b432b95400100805e4900168c800808002c50055e4801202c6f0034608019b518bf7c81a6080010f0800373021b39007c080134301b420801407484800460800de500789c801897b87c007e08002590381c080ae589bb40066373278002c,
  0x5ef1c000a0800c2f0b6208801e024444003cc9dc7400aa080006b04d0908048023ec000940801ac9002fe8810e08000a705036480440801fa5000b5480040803103003924808603a220000c56d03800767b680400c0080058f017afc80486c6d8c002408011152585f4803808001bb678e5c80243da11c001e0c13900036049ccc00220885e4700006080f626ad7400860291b8008e39d6a400260800c6101b50082b6cf822c038608035c301e77882d00822f03000bc880120975bf700002c8096080017f080025f00e3d90058036d0800180801433004188801a1cf0840030080541900172c800c080c8ef000eec801ca58b8c000e1aab7800105fb638000e08006490e7d3480c4080d23b005c4c80060800ad956e45880361a06f4000ea74da0001c01f248001e462ef4003e1ad1700034080132d0888a880260834340034,
  0x8001fd370f4480060800a39002ce8803c081645d001d7080140800ce54b7c788090080016700f9b8800c02755000240802d1f000cf880280888c150000788018080871d0004c880260801ea10f217c800c87301c001208005150800557007b410030c6d5e000729d4a34001c0800c830bb3d480080800427582bcc802a0beee0003c24a4d8005a1de29400102bcd7c00860801d2118ef18803c6af9d0005219a96400060800955001c20805c084db8d00003880960887f310000d4825056e14c019a30ea9800d804b938004001b018004208005fb0132cc810e08065710029b882be3af554002417f8ec0014423f1c00660424a0001c080553d0051a8807a0fc404001c06288c0038080309105d0f4800a07ff68002c0803aa500152080540801c8b004828802a0709b400cc53d0bc004652014000fc08005d507e2e88212c1cd8402dc,
  0xd8df8001208003fb046dac80022e32b00088407280000c0e5218000201a01400a00b5f5c00420804205001260805008000250c4a00808410004690238e8813608006b902b9bc8258020094004a1241c80018078968000a01d1540072150d2000261525ac00580813a1700024c803c080076d0039b4803812ed5c004e080015101bc20800608002a504064c8028c9759c000e42e408006c47a9500054077e88004e07663c00dc24324c01ec080f93b0001d483f03dcb0c02c417cab4001409ce9c5000014803a08007d30158e880140800a637e623080067e06f4002208041b7018300803e099d0400b40ee8a4001e08001bb0830e08058080015b5aa950807e01c38c001829af24001e674b6800020807381019b7c802a08006fb0859f0800c0af3e09000008804211687c0064660d14000c,
  0x80038f3ffb70805c08305cb0002f8801e0801609005f14805408008ad061c3c802e08177e900070880480aa358013e0801c7316f314803008078dd00de3c840207b25800bc080028740adb08010094470001e14b704005a28e4e00020080003b08001b1406821001e08b7a4000c145b1c002e0802c5900105080240800f6b003d088014080b15b001480842c0800a7b2070c8801e046c6400520800bcb03d2a8801409534f3000020801008045bb000f008030080306700cd20802008008f9005320802208013272dc5dc805a0800053051438801408062ff0098c08006080283100323c80122abc9000e208405050001448090022f8c02ea080032b07b53880906e4a48000a25863c04c80802881004d348008080b65f00053c8012080146b0201a0803c83b948004801fb5800e8080f155000738802a080095902109c801a84bc0000462cf04c002a64b2a0003208001c101672c806008008bf0039048022,
  0x21697800080c2a980076080002b0891fc80082086ac0048d73b4c00c6080405d0007f0812648b4dc023a0814d5500011080fa081c8a7000f8482a6080d021001590805043c3d000041aa52800600814473000348801408121eb0042e080960824ac10000dc80c0080bf4d000f5c801c69e4fc003c08c0f9d00003c803c0819f390005648008027dfc0006080061707447080a01bbaf0006e08385250000bc802e136b180030080913d000468803808048e500051880a0080022307120880f003e62801f408063430202a0805a0816e5b00011c80180802d4303816481cc08029bf05370c80b60803b5f041bb880fc0384400030b2ade000280800d3d0020d08014178c480004142860009c01c54800a80807be900229880382579c80100080d9ff006888802c51be70004c83f388002a21725400240b6d84009c3b73b400e05a5c14000a,
  0x1fd7f0000203d1bc006c06a60c0072cb8490005808000c52cf2e080a2a0c23c004e057e40015c2ccf280108080099bb234b8806e01f2a4001e080020900d4e0803a501edc001807de5c001a0822b8f0010b8806601beb4001228d8b8000c333080001e082e1150000748084080cfef001cf4804e4c96a0000c0829daf0000f880181b7dd8002abcd3ec003a080051108005f3003451002c18def800be0803c1100f09c809e08004d502c3808532080a2a900236480f00826875000bf48026055570007c42fca80020082d845000718807e08df7150000648028080001d08003d718be750110080051114068c800a08006fd053028813208b3e9f000054808c0800d2b037e5c802a1b4e28003c42031000220800be105682c802c0804bb50083148022045e10003008008a5180c90802c1dbe68001e080037700721480280bf67c002c0803a1f0004b4802e,
  0x662f04001e1285380096080903b002064801e08002cf09e010800e5cad6c002208036110012908030080120d1738b0802612245c004008001850a84a48030399d74000e026cf80010080021d265cc8808a35e1dc001e0f4fc8003e071cb4000a0800a99001ab8802a4b4adc006201d33000044f570800320604540018918bd4002208016cf00171080020820add00010c8042085d2e9000118856e9a6a6400de133c50004208d78bd000024801e080030507c1d0800e080353b0081d480b208000fb01f3b083ce0803847002d5c8060080058100b414801e0808df5002d28800c03ef60002ac476b400120805e8b004fa88024080295d0048a080347c9ea80008170dc800242f2c600028026370001408d268001008007bb03cbb8803062ef9800060396b4004e08003d700eb8080c8080008b08000c1023cb101f65f802c03ba,
  0x30288800100800de7001c08806008008510824e88218080013908001e701efc900ca080ece7001104801e080796700040881e034c3c80020d77b3800280800bc3059b6880063dd22c0014080075500418c800c080087100628c800c08001990837a480309d02bc001e08021e50d0aa880309e8978001c080083f07eb108084028b18031a0801f0100b53c822608006830060a8801e08225ad00032480140803c1700c94c8004332c1c001a04dd580006054704001c08001a5009f54802a26b29001700d7f3000d2448cdc025207211801146a214000060c93bc004c083d6d900003c805008001a3059f248004080700f00957c803808000c708002b302fbad000408004cf138e348012260208000c0803b810072c080a807be10003c03c288000c65bb6000180801b7f0067b080980800133060e0080a2080ca9d00050c800678bff0076e0800b3f38ea148034d4a654000c,
  0x829ebb0000b080461d4504000608028bd001338802c08afebb000080806a080723b001e3c801408075d900305c804e09c598007e2303e4039c08013eb003a1c80780813c21000f34851612f7280064084eabd0000f080180804d0f002460801e2129940030025bb4002a08014590a8330805a08016b500171c800e14e220000c0801dc5000b688076084a3d10001ec801a268268003a1e216c004e08047390007f8805408006fd00fdb08008080065b271a60805a2d77bc00340a092c006e080991f00e4c88216b846cc002208002333a666880626396740022b703f00030408150002408002812c245880c008006bb015f1880e00bcc48015a083297b00056483740ba0691000004804e216fd0007008000a3080015108d6f1404e05ca24008407ccec00080308e4005a08001c908003a1013c5900463b207400066b48d0001408229c7000ef88016087995d00003c8002,
  0x80065b461f2c828e09e968001e081a66b00029c801e04d69000227bb034005a1fb8e800327443140006080280d00080880b84f92a800482c3148007a2debc4008e66c9a800180816e2b000318806816bed8001e5e8ed4000608015171db010805a01cb640016080116319d9d080660804681006804801a08110c3000650807e0c4d440004168bdc00900801de1003c6c80b60800199020ea0802808016d3003810828a08003e5004a8c80a00479940588080f41300029480269acf60001e38332c002e0800a7f4fa20880ae10da6c004808291d900083480200907e8d00004c800c080040f00815c80181441040084081f2670017d480fa080004308000e34c0429004e041e2c0018084c4f300006c80260805f6300334080480803fdd002b30804808a0e67000020800408ad2e50000188072080c11900032480b0080044300ccf4802a281180001c08005d101636880ec,
  0x80625f0069fc801e1e1b1800261f427c0016087c043000030803808003a90083e0800c0ad5b800241d6300003c0806a7500c988801e08077f900155c80245c88a40040080114503302480b402e1c4003e08003fb3e602080400800425080074f0037e1006c080029507d77880480b3958003608003e5003eac801e080a14100cc9080c21565d401360800dc9001f2080600801d23004c2082fa607674042608004c13041a080442a87080004351210008c0802ec3066e38802408001bb018790800c08000c708ad28800c0800b9b00b800803a9a8024003e0803ed7006070800609870c3000014801277fea000604b63a000100800107b6ee0080803c1100000addf28c005423808c003e39372800545ced20022c080058f018e58809c04f650005410f6c80062cf37b4004e020878003c0f221000ae022f5400ba083bdb9000140810e,
  0x800071061a948036080668b000f1880a40819ecb0002208042080020900db9480240802db5002e7c802a080a4d10016c080649c9b580008080019908006f1011eb900460802a6b089d3c804e0801993001740802a069564005a08505f1000168800e04a9b400062e2610001e08000d302303c805e1c0038001a080060d099afc803c0800b5d00e024804e07c6d00054058d7802b8dcb7d803f40802441001d10803c69796800c6080009d035f04807267c03800561a870c00cc081f7d700013480a80808b07012b2480361e1f78000608002a503776c80361c2fd0009a40ad240042188b08000802d0b8000a080062f01cb3c801edb1698000880cfc8003a080fdc9003d5c802a0800007080036d3b5381005418ff18011406ab30004a08002e312a50480b2081600f0003a881b8080064194fbe885bc0808a0b0013b0809008000c501c3b080300800a490227708002080fe05000c148064,
  0x33ae38007e081093d0041148054028f7c00360e04c800162e2e1c00300c11ac005403a4f40006080037710e0d8801e08004bd085824803c080083303324c810a2c56400058049bf0011008018e51ad1d0839c08002a1080035f005be9006656183c01c6080007f0e78a080a8093090000204c51c006408003e50174cc801a0bf810000a08015bb02187c80268c3b9000f403d6380080063628005402bba000060aef4c0040081d4af000cfc80c6113dd8002003e2e800ba14fe24001c1046dc001e04aee0002a0802bbd0076d4801e080004f08000c72b6471002603b9a40072080006103b36080d00800025080002bc54901404a0801fff032b1c810cd86534061a100de0005408030cb000a48804c06bd6000125f77440012080052f03adb880b6378cd4001009b857f00000c80aa1c42780036147254001c,
  0x803cf1004bec800403acbc00020a75e80024080032b0057d08004080cd250011b880380800089080009d060dd900300818cc5000e18818c9347e001f28fba6c016e0800511013960802e0db0fc001205c5e0000c2b9f98005a08008270067ec801a080005308001073b52e1001841dfd000220758340036080025f08003e500fd81009e0801d09011044806c082f1c002838040c0072080033b00ad8880740b5e10021c080197903acd8804c8a07800038080181d0055f0800a080015107c344803c2551d4005a080238f0755d0802c0800565003b48808218729c0032080af09002a508010080022d1b4d10803c0921a800960820e150001a480ae08003355490308042080064d005eec800270bbc800940f03c0000c0801cf3032778807808003cb00c6a880da08a10c500006480160851580006082bd4d000204801e0800c8908f790806808002d700f04080ca0800a81034a7c80540a0f5c0056,
  0x80008b0800095a8ac01001c08009ad0068b880481d0718000c01eba0043e118164005a0376b000480800139015ea0800208939bb00003480302c8f94002208002230a60f880081b7798004c08034450073b0c024a624680008080084115d5688012158eac000a0800071021480801423fa28000c08001750ed340802414582800240801bbf003fb0803c08018d100f788809cd24100005e080009705130c80440b92b400480800f67075df484c0a7b14c003605dcc0002c080011902c758800c0800593008930801e07531400223ea4b0003005f3100026942014002a0814c11000110815608004190f9adc803008053450101d4831808106010003c480460800805097a8880320c7b4c00461e8f880012080121f0d94ac802409f324001e0802aeb0a9710801a080b11d00046480ee0800af300e52081aa0800dc90065ac813801bc9c02940809ef900021c8008,
  0x21bbe0000c08008dd1470488014249e2000f671302c007c0801543001b2480382a540400460801597007080807808001f70c8cd080c202269c00f008002f916e7dc80760392400002080702700d21c8004080c5d7000aa48006080383500b9e8801e6576cc00d202284803380802cff0806688286106dac00366b3220004a08691eb0000c4800c080063d08008bf00291500540afdbc00a6089af850000c0800e0b5e04004004c74c0044080300d08c21c80120800ddb24c568804204f7bc030001bb14003077dbd40012d8ebd000181756c00028080051108006110043b1009c0983e8002a081e0890006cc803e080094d462ef88048080036d18bd088010049728004e0825e23000dec803e08008c3049a20803408000b3080023903a6c900a80807271006d3883ae080013908001df05cc05006e069850004c08059b301249880380800a9712f5788054080da23000980800a080334700312c80b6,
  0x8018c70063d0804220f8ac00340793ec000247f56000280804bb3008b50803208a87df00002c806c08131a100035c80460800823049bd880960b61fc004a08004cd01827882b6080038f0752f480203c20e40022dd69580008027cc80012032384003003d56400e8080064112959480780a60a400bc0807721001174829e0820557000990820408002b385750880a47cbe80005e08020ef0dabbc804e08323c300034880200800665008ff8800a08008530f069c801a081a08d000f2080160950c4000e080610900155880060801025428b3c807608004450206a0806815b0f00082080fbb70000fc838a03f3d8003208017b3002e4c80360807e35008608804601c53c0008080094301fbbc800a080004f2993e8800c881d60003e07b0f4003a031b900038525c8000d2be2fc4019e08002dd51bf20816807e7d0010c0801ebb001248800208004fd631954800a,
  0x8012b301fe54802c0802f51006f64803a0801faf014820802c0a98c801981aa4a8027c085960007208014bd001a14804602727000480853d4d0002a0809008000c701a100804808032f300393080ea08022ed00066c804ebe7400002a1279140024080005304f524801e08045ad00115880320848f0500008c80220819817001c80805a0803fbf00081c807208018eb00631880180e01a8001e0b054400140800e09005c0c805208000350b0790810e0801c730501e480542f8e5400601bbf4c000e06abb000400803cdf0016b0805c1b8978016612051c003807d0cc00061da170004c3aedc8005c2804c001240800dc90031f881a008002d709468880300808ba30038d8844e178f2c001806581400320800a6300a2b8801c08066b5002f70809e080251900251c801609a7a910000188032080040f003cbc803a0818ad9000690810206e634000608002f9004da08008,
  0x80001f08004071bc28900f2080a59700317c802808005ab0d04dc804e3d8a68012e0972ec03a208004270170d8837608008c30077c4800c5808fc001208000df0b18a0800c08001fd2564b8806208001510303a480043aca3400800259340060085493d00002c809604b470000408041bd000b58804408004a3111340807c0800e3b023ce880447b1640007010000356d0860804e0803d9d000cb4800c080072731532480301f6b24006c0802b990062ac804404486c01420801d95007c38806e1468c4035a080903b00d08882ac0802da1001780806a8189c400061162e0002c35f438000a0800ce302c43c802a0e8da00026a8cf5c00280800f5900a194807a08b425100005080940800e27200bc880aa09756401f863f9f4001c6f0c0c001208001af080037102725900200800d8d488bb8804e085a6290002a480340803a51003ffc800c053fc4000608137c500012080065ef0d40054,
  0x11ff28006c0d4610005a08001d3080f64806c093c9c00180807cf7000234808608314c3000068802408358b10001c0800a6e721c0008080457f0149bc8064064674001406c04400f60800ec300b2408004041238001e080855d0005348062080009709dc88805a088a4330000dc80fa08970330000f08036080074f02355c805408124130014ac802c082510500010c80102412cc0006a65f78004a08000350d80948006036ec800c427ef70044c0803a2703ddd880d0080146b000cd882c0080f10700024880340800125080079f0133510068080dabd000ca08036080041b01c0248024122a940024047f84001e042ff8001801a87800282f7bb8002c096fca9000010801e0ff4ac00600802ae30005ec80520815c65000690800c080136d100bd8801e0800b7b0043ec800c22aba400324866a0002e0801a2f049f5c8018080018d00cd5c801402e0240028b7dd1c0012,
  0x44bec004403791c007215fdd0006610c184004c8ab4fc00661a250000ba377a9c000c0802209034a9482b408021730c3bfc8082080010d01e648800c08059570007b080125eed74003ca27884004e08005e70be848800c0e766000620800aed07079c8052080006b48cc788008080217d0012e881080800b65877898809a08024f500f0cc830208021e9001fa0801e0801c2d0010dc802a3f36d0000c08126a700027880b208005c9004f74805a080002b08001a50686a100aaacd10401da084077b00036880964157b40028080f305000cfc80e00319c40150255a8400220273d800020811cf9000e9c800a0804ac500a320800c0823a67000738809201ce7c001601baf8007208060bf00051c801808002d7045a8c8188091154007808285ad0008fc80280800061a0ebdc804808131c5000a5c802006d9b4000601c77802382b1f5804ee08122c90007948022,
  0x42a670036608048e500037c820e0819c8d00085881c86379c800262e56ac00220803c1f00a248804408220c300046080540858eeb000188800a0db7d4000609c1f8001208005ad0031bc801808010bb047c048024974e5c004834a454003e0803a1501201080460803ca7011f4c803e020b880018080013d05150880662afe2c003c0800dab01d7f4805406f7cc001e08236710000d080ee08005d10cec6480d40574dc010819fef403ac021dd400984bce54002a0243e000882f6cd0001e04242c002a02f940002a08005b312495c808c08aabcf00001c82100808ff900080c802a290660001008000ef080019108fdc1006029bc800008082f9000420803805004cac802a9a64d800460800a8b1200848048080b3090004d4801e1754400008080062b34b61080220800265015bf48018021e64007e0803167000fc081a02db6800172,
  0x803f8b00084881060848bef0000fc808a391ae801860245f403ae0810e77000540802008002ab00b38080a689a774000805ee140084a77d94004e0800a31019e80800a10b03c001a02ad18001c08003fda2c300800208059db002aac806009cabc3000014800c080a8c7000824804209197910000208046366e1c002a08e440022833ac50001a080283d015b8c80100804d5900ff6c800609f510002038c9b000840230d8000601a8c400360c5fb0000604ca2c01420267c003f80b4e30005408006cd0686a880160ddcdc001e082452d0000c0801a081959d0006a480a208001b10f8d28801cd27350000c92eb480012080005347ecbc80625e9ab0000c0802a550633f8803c276c8000360396dc007e02d0c8007208059e9000d2480240f4394001c08658cf0000cc800211c470012a0803f0b00053481d6,
  0x8014e300311c808802370c005a081e90d0002108020080011515329080280fa8c0002a08003fb06c6e4802a080163305b308808a0801727027084805602ad88000c08077b3001540801c4ae48800562f88ec00c4ca8ce4049408049690004b4802a0228c8003c0827031000520800a040c8c00542f02a4002a08003012973908002a8b7d40060080042d003c7c801008018eb00642c80ba41a528003c20000037dbe0080660389f4003c681ccc008c08185d100122c80d20867a6f000200816808001e716ea7080c00e07d0003a370b3c003e08001195cc0c08028691d70004a2a626c00601354c4005a02e8c80004080080f8e01a080600800dc7377fa080064f095c001e0711d800446dc4b0001605f244001234e48000380800a390022308072080150504a39c803608053470004c0807008006470026a0819e02a504012e,
  0x275c7c0044080130d00ac648018050da4000c08027b907a824801e0800067080040909da1900040801ab90ddfd080484d544000e40846d80042080c17900720c8006080062f2106d880c00833b930005e8806e02320c0078080db31000314803409a859100000c8008095105b00002c8006095348003c4a0fe00024064fe80090080b17300752881240800af300ef1080e4590748002003cde800aed5c88c007898a96400120814a950006c8803c0800d8d118e80801c080038b0073c880320806fbf012a84808a080010708001752b80d1001e06b26c003c046a4400d26691b802b6080046903092482be0805a11000810803c085e7800541d33d0001e05844c0086057bd8002403a1e0002408001df00e2d88018080037747972880220802a400121e780000c2a75784001e0b65c003300802141000820801c08018d70029e880420c54fc0008,
  0x8075eb001638800808012df00f98880301959c800220bab4c02d80801ad50b561c80120800347009bc0804808a83d30000508070080beb70036f0800c13354800140e825000069db19c00f4180000bab150c8042080076d006c488054080098f0d215081aa080abf1000564803008004cf00cf2480023736880012020764000c0728e400720808d5f012f88807c467e20002008006cd01202080ac7ce588018c080009d0d8a50810e080678100195c806e12a198009c0e05c0009c080974300039880dc080027700a05081341c881800b809721e700001880ce08c34f700001c805e080891b0019e08104080d7cb000148809c0800683178c60802e08000b502c24480261a1848002e0803745004dac812e080001108003df109a01401608087a900051c80020806485017c30802810f980007803e91000382c70e0000408071fb00f888861802356800125c6f7c001a0803aa9039b308016,
  0x3f32c0028286be400f0080006d0800083d96a35003608079af0052e08014080300d007d08801008008e1002d7880300839f43000678802c0800cb5001960803022240000040800a7b03ac08800e081f9d3000434802409ba2c003a080395b0094e080380c66d0009a08018e50009b480962e3350019a3dea040024080032b0385248054080040f006adc81aa2accc80040086a6b10001f8805090876800f0082308f00015883e8080035500b7788048adb338003c080030103810080140800ae75b90a8804693225c0078020c9400cc084d89f000114808c080e4af000ecc80340800f290208148018068e44000e0800ceb001648801e08022090495c4802e0281a0008a1660bc009c05226c012208035c30016108118082bba7000060803c01e88800020800679004984805e08005990061c8805008006230091d880640800829124200808c081d1fd0005988154080d2610006c082c00800a3d57eb40807c,
  0x80044905537480320800c5f0669d0807808003294384c0800c0800463006ec8800c08023bf01bcd08010083aadb00009080361745dc001237d5200066080881b0042fc805c0e0bc400e208009710372a882b203b0c403de0800107080011b020329001408329bd00005080e80804679001500804202282400b00a6f3c000a08179ed0000a8805496306000ea099f20700000c801423ed9c000a08004ff0039f0800209377cb00001c801801ee84001e080283f08f36080060807db7000344800a080001d759240801471ef280006080016f0b435c802242c1c8000e1dbe2c0036045dc0003c02f4980046d049dc0138080d28300785480386cce2405fa08099f100917880120801afb05bf84804208003ad080062b00674100540289e8002e0831b3b00054c80321ad758002408930a7000050806c039208000a080163d0d293c800608026ad0563288062356dd40024ce17040048,
  0x49333c002e029c2800060802dc50036fc801e0803ee700864080240861a450000788062080288100368c825e08019a303f1b882401c15d801cc08e9e00212088c54f00008c80040e04e4000e080042d025b58807e080310900397c804e0802351008f0080942a3e8800080805e9f0041688004454440000c04afb8004e08ec68d000024805008047ed0364248052080ac8b000558807208060df0010ec800608d445f00001880124cc71c0042080010f0f6150c092088738b0000f48130080b6b300044481f402b1b4037601b1c800e453a5d00002080229f0016b4803cb3e21c0030080024107255480ba553b400052080040f01c8548078082b4ab00099c8014080055d004a24800c0ba27450000048052080050bdcfff88026083b42900005c80100460ec001a6514d8000a0dd3ac00062800005792f1880981633a8001c08004931fb8a0803208b59ed0000148030201b0c0064,
  0x88b488006434860000842f73a804ce01de5c019e035e20000808ebc2d000010802a080057706251c805a080022d2635288018d88af800108bedc8001a08016ed028294803a3b3550000e0804a1d02f7a480240800ab52eeafc802e1e8d3000120a061c500000c8014085dc430000ac807e0809247004658800a01ad6c003e0800b9909c24880ee10cd9400780801a6b00ee74800e08009a335341080c40802ce1000df8800c08018eb071bb081ce02ee0c02d20224f00396082309f00023c80060818235000148802e6355d400c62f0d30000858598000520303240030cb69ac000e081d3dd0006a0804ebe441c00660801085002338801008000a308001c911a3790012080469d03dc74808c073aa4005e0802209007f20800201ad7c0040080015d00be74804a0800067025e08804609981c000c2000007416574811444288400aa080b6630001b880a2,
  0x803bf5000580801608015112f484c812e03cb7800b240725c00022569f0006405362801700801237000d48805e08012cd244d7c80c29d78280028c1ee88003e83296c000a0800295069078800e085568700002c803a080018d032928800208b6423000034803a0800925011c40802a8f0b8c006c091d4c02120d891000600801183002ab084bc08008e9023cf880ea18000117a855c803a08009430dcd10804801c320004e08005a701349480080802f05044ffc809402a444005602c620002e22d97c00304135bc00240800097080031d0513cd01a0092f2c000a0800239094818804e0802063000894800c08017411870a4805a0816223002b20800e031a0c000408002b30250ec802a021d680026a7fee40018080acaf0008bc80160800527028b0080180e75d00020080094f296f30800a0d50fc006608000a30479d080300802309026610800e402a940036,
  0x8020ff02cc28801a03c34c005e0801a3503de48804a094c7c0034080260506963c80e60801981000970807826bb80005808cd157000030800c080122b00cc78800e080189b0334e482b6026d300188080006d080026b02ae61007e0857f010000dc823a080f4210004108174312e98001c08002f522d670800e091ed4000a0801f49001020805a0812f77000eac800eb05ab000100800e710014d080180800c95193ec0809c08005d100460880720800eb70047ac80180818d8b00063c8152063bf000120801ea10906bc803c0b664400460805125003dc88032080f82d00020c800a080011b054690800c08002a11ce28880f24c5f140016223f38003c71259000183e53e0005a21bebc001e7bba3000501f4b10002e080c7190008f480960822fb10001f881f402696000b20815c8f000abc8212043cb8001c37faa002c608001eb00c8b48030039e9c004c02b7ac000e,
  0x803a790017b880440803b5f000620805a2558ec00780804a8100baec8006081fc630002908006683f0c005802cd84002a0801d950a8720803c35fc58001a08002f500d96c80340804561002ba4804408b764d000014804e080792b000ec8802a0800d850475cc80a008020270097a4803c0800ae70c71dc802c0801b6b007f54802219c38000380802c0900575080424cfc0c000405031c00aa1dc6f0003c08450ad0003588042080363b02e324803001b96400f0080186717e43c802e08116770047e88032132ba4009c083cf7f000334802208175270001c88068056618004c1f63b00114dbb2f801ac08017c9000cb081e608002ef04a5348006080105142510880820800d3f0bc03480260379e801e4080147100e5e081340803095085048805e08010af00132c81140800059348e4c807805409c005a0800fb3005eb080361061c400680801591002384800c081fa870000dc8036080210d012a308004,
  0x387d4004e083b8c70000f884560800cb903ce0c80f4362814000211ef300088080033b13bd20803008001cd02c7c08014080642701f4a8802238010c00c60bc3b800180804ecd013b18804408001bb01a390800c080032b04ec68805a08006f10368cc807618c6180006077e44002408002f519f2fc803c03cedc001406797c004c038cac000208008f900c668800c81a7f0004008038b7028d1083ea08001a3019bcc801e04182001a6033a0c01cc080800f00023480080214e400301bfcac00700a0a6400980800fb30039dc801e0c4880000a40599c0066080009d01f6e080602545e0000e0800f0717b43c80900c876400340808885005d848110080037300a2748016080116f2891d080600821d91000a50802008049ab0003b0800c377278001c080a8370002a081ca0800aab0020e4810c5ca9e401560800065080010dd25c59040e08005cb002acc8042,
  0x80100f0013008034080080f0029b880a40854a030001d080100519f00054367758001208027c10110c4808a177ff0007208000b308002f908af9d00780800cf101365c817c876fc400ea25c7b0002408395fb0003688088080033d01dbc880a40806d0f0006108076086e513000174801e08046e5002dd880ce1d0354036013bb8402bc07a6040008080189d004a7480a0080019900f7448018080012505180480600502bc004e0838c8f000138803808559390001d8801e08074150007548004195a2c000e0800fd3391c888030080159b0013888058027be8000c024540004e08017bf013a9480600963e40050080d74d00021480040ea3cc009808268870000dc800a08013af002058800c0807e790077a0804808026690540308036027b040164074c2c025c080eb0100072c80420800593a057208096aeae54001414b18c00909a814c000403140400020806f2f0016a0807e,
  0x63d38005a0803dc9010ddc801e3f3e5800121c25dc0054dd0d840030080177b119a0c803c0812bbd000c24801a02a610004608015b500c7a4809808017ff0081c48322028710001a1bbc7400fa080a60d00031880420859a2300008480c241414000720247dc017250344800440800e6b00f9b08198080223901e040818a08366e9000054804808063c50009e4800e08001af6d3700807258aa0400100817849000864800e0885a7d000020800a02c964001208030a9002058805a0803c9703062480622b05b0000c584378008201f7ac001808034ff00168c805630eaf800286e2698003e07201400ba080b94700014880060804133018cac803a080431f00b718806c08000c5096d2081d06f3700043e0826c8f00033483ea080020900e23080060801c2702eb6480340805d0b00119480120264d800200489b8001e0f58ac0046028b900008,
  0x801d35003fc88016040164004808107db0001148060080032909420c802a080013d02a738800245cd84000a3a5240005a080266500306c8008080392300042480222590c8001a0800511019eec805807f2540024043a7c007401fa5402020800ed1001260804406f3e8004e09608c001c0809fb300138c8032080a72d005a208010084319b0000c080081e9e3000162ae64c00300ba2dc002464a5bc003e0800b7b0da2a080780ee9d0007c01dc28001a0800065080016105d8cd002808012290518c480080807673003d0c80220801885040e60804e4d59a4006e08002f900d048815c01b1d000c008023ef0075d0862401d2580028080006708001a33a492900061b0564006804f28c00ba028cb8001608055d9000c6c804a027398000408006f7099240800e08023f90020fc801e0fdaa8001c08015d72e21b080a808064a30013e08038167ad0001c,
  0x8005ab110814806e0ce720001814ced000be080024b02c604803221b5700406080094911a1a4800608014590470b880ae08005294ff53c802608005cb06c9508028ae2dc000740dd0a801ce0803e33000adc810c09d1dc00e60269d8000a607dac000e102e98000a2099ac000c08b7fcb000054801808001cf097d94804a08028490129b8801e0806fb50002a4800c31580c00a0080f6970018848062080069d00b62080a608c724100006c8518145264000a0804eaf000ab08032c1286c001c090519300003c80080808a5f003eb48034284a9c00a40b9374000608fd175000028802808039bf00b47880360804219003684807e083b5430000f080200b60b0003465dd3800740801f99000aa0801808002c503ce9082d0080047f17e2d08028080efb300048080380884b3f00005081660800751d4daa4819a44c81004082f3f00003407c93800301247880008,
  0xd73f5c00a81c616c0156041de80126232fac013e0822dc300089083cc080538f000958807e223454001608044fb0080d08102643e6c0012080f2bf0011e8805666f4b400640aa2a2500000c808a182e80004e0800ae502682c8066ab601800080877580040080326302b4e88018081b6230007388006b406e4001208f5e19000048803c0800e5701611080201652f0000a41f25c00b4081c2dd001cbc80601bbb74005c08004c7701144801008089ef0001d4800c08006d300e4fc80140800c11012ebc804608014a10baf90801408131ed003d188058438978001801f4e800125bbbac001207c2c00020c03a00000401be58005405133000360803e0905811c80120eb140005008019b5001d60803a080ca3900027c8042080064724bcb88272080033508004c100d69d001c3fbc64014655df800004080e9ef0015488092081036d00385c804c,
  0x13ebc0002411966800cc0805a95008da0800a024f24001e2e43d000240c7848004a08104530040948028081ab37001d3480ce0a8338002e1137b4009c086a3f700003c80780800e21523f14803e08083210125f8806c0882cc7000050801c0800419063b88810480ab5000220f86f40014080474b0043c4819c0bdaa4001e0b87700402026a0c00360a6da000560583f400480bfca4004605d468005c0ac2a000e208034570332ac8018039444000608084410005a080b4080007f080015b0444a9000e080406d0007fc805a0800cbb008558802e01ef3c007a605d6800165e2da4009e21ea700006080337f000c64801010c074008c0817185000374802e080005308000c503efd1006e08005c917b04c800a0ff5a0001808001eb0171308092174e2c0036080002b08116080180c707000180800167228a40809c911128002a,
  0x8247f90000c0802a300504000e41b1500078066fa00186204e840078080107b003ac4800c280000532737480de11263000340800b11583368801e080017500e2148018080f07900221480ba0d0cf80072332d3c001808030c704debc8048086227500005480140802653001d14805839443401aa0802fdb0036a8801a08001d305cd3483c60800fe9001b58808a08b1e7d00004c818a080006515b3d08042080c9eb004d04808408001cf08ae94806c2b521c000e080010101ded080241cc6880004081e57500024080844a2f9800440800679005c50811e03dddc000c16d604000e0998c000100484e0007a51b2e4002a635108003a0800e2f013014800c080a3e100521480c8105c2c016c183474014083e70c0024080120d002ad4807e08556d3000320814a05e7cc00e4083a6210004e482be080f1a5000a78801e08002f58ddd6c8034080265900138c8032,
  0x282f5000060a01eb10000148096077038001c0800d2b02e44080060808edb009a14803c0807beb0033b483c608000c10d4a30802608023a70311d480067464e8009c03e9e00028080090700ed30817c057d78020a0805fd500270480dc08196f700207c80441490ec0066081241b0015988010080388f001db88048080007f068718801403962000220800a3102cae4800e1b4d00007c0800f4f007e48802a08063ef001c748018076404003c91c614006e080043f0047508028080097102c9a08020080047f368da08090080004f066c80813009d6e0010aad093c000a01bb58001e08011a70147cc8044081cfd3000314821a080002f555f00807a08077ef017974800a080648500982881ce0435b4004ec0bc40003e02fb24009c080026500607c81a819cdac0008080610f00421480760ae9c0002001e380026408044f9000e1881c02b99c800260800edb0432748016,
  0x800295080044500bbf90002197d9400420800d551f0970804c028f68000e085936f00004c800448083400300800265080032b02c13d01080354cc03d805a6fc02ca08043b5010080801a1cd744009004e70400420868f6900006880185cbec800160b0db40008080127d1e19cc8006080151106f050801802ea00004e0803bff00170c819008000a708003e5054e35005a0802507012b10802008002c50e7d908084030b180006097144008e1c10a0001402b50800e80807d5900535880920ec4dc003401e054000208009fd37424880405e0f6800364db8b401820208a800420800347057d24803608007454b41388052080da0500210c80a44faaa401080802429000b9c80188dabc4018684b78002820a3c7c000a0832f80030080166f1495f8800c0800f1700c750800660938400e4080550d004914806e0805bb102944081300800eb7153c608098,
  0x2226f40024570bbc001e08190d3002048804e5c3a4c0048080186700655c810897762c01fe03ebf000d2080023b50a99481d80800c8361a79c83861508f001180e3700000cb86d5800180800ed1002928800608173d7001adc8006085eea90001e0804a0800449059144801c080028d0f85ec8020080d50b000194803a08003a9657960800808003df2336b0804808024fb001e8080a808033470005f080ee0807f3901503c82000800b9902a3dc800408066070038c4800608000e919e240805a31752c00c20803229000718800a6e5c1400122fbad000260806fd301d81c80300e13040054742bbc007006f114014013609c050410ea6c0018721de4008e080e6e9000f48800e08022db0dfa9c800609ad109000020809ad3965c000213e90800360eafbc0058081ad050000fc805a0800dc702fef880140a09d00178351180007e080cb35001b248006,
  0xb56b8000a01b75c002c05405c003408001910219e480480800c2f026d24803e0801c8d036a18802e07263c022a14a4b8011208000ef1588ec8078080c46100027c80380806727000d6c8088d5d644006e3d506800123cdc0c005a0693b0002e5fcbbc000603685800189bec380038d72fa800360808ce9002c148004080085d00ca14800608002bd01f2d880e0127108002a86900c017e021eb802be02625c01b6039090002629543c000c09a326700001c803a08098a7001f68805c080044f032860803c1bd01800760ab054000c080927d00b994800808020e700512c8022080402b000570801a03c35c001832cbf400060801e8900faa080960801dc5006bbc8004132dd4004208000671b2f88801408022e5006a40803cdae46800960d4f44005803f9cc001e08058150006f080201274b00012,
  0x49b1c023ec75bd0002008005c906301080120b7adaf0000048018049e14006c080253100062c814e08049550022c8805a08378bf000084811c97db9c001e080d9330004a080041ffae8001e5037240024080002908001150fd28500b4db663c04286d7a1c0070134c04004e639ba0005c35d59801960802afb003084803c0801d3915d2cc8008c54e6c00ea5c1be0003c0807f8d01562880301448a8001e0800a670a7d64806c40d5c40046162e88003e08003fd02402c805819b69c00a4178664003403d434007408018f500ff8c817a07d290012408216b90000788200080fe4d0009f880d00c6a98006c080346902fcd0800c0858171000168802624118c011a035f48000477c670008a020304001a0802e85045028804008000ad07baf880480800359074fe88068080016f0800283019ee9007008007cd071e0880684138780078,
  0x800e6b219cd8802c0801931065b10804608038b7003384802c0841ba50003c48048447604003423a8c400805b9ec400ac060ec40008080001f0800409278d6503e21e9d98006c1f0710001e0553bc007e0807e9b002ce8802a0800c5b02d0b480083887e400fa0800b510052e0801abdbbdc01b40801505003d2c80f808012710b4f448018026ec400e4080049d0178cc8096080433900131080ac080051505f088808a080031d2897f4801e5004d800300800175080035b05b78900380304b800060bd4fc00120809d610003f880280800eb1003fa880480800151aa4c1880ea08017b3116cf4811623b95801de080020b080041900d5fd01ecb1b43c007e072648003c08018490101a0803608006233a99bc801a08000bfb23300803c080112d23cea8807e3fb104026a087eaed00005881b66ce06c001804b8cc000a01f038003c08078530084f080a8080042702dfc080620ab8ec0018,
  0x376a401440800ae709e31c801a08003ad036920802808008e113a97080182f826000d80800a132f2fb0805c1fde7800ee08008f500317480f2080181d006008804628ed5c00ec08005770b8594801e081127f00026880420800ceb024fc4805e0810a0f0006d880240c27f0002c0341f802c80800e1d11dac882de10312c01862a44e000101d13c0004e51d08c00060802ddf0243488008109ee8006445bc400062080151101066c80121044f800ac0b1a8000da0802b6901581480347a1e1c001804c17c0206080ce470003f8800a08049e100afec8008080050908005950031c500520c77a0000603c93c005c046a3c010e081111700028081f608043af01097480f8080025900f0648040080fc4f00062483120800119827d008014080078b00480880523dd4540032080139103fa90800c058bf8001e24f9ec00220c9fd8000e0823575000074803a,
  0x8002cf0a03ec804402158400660e741800280805c7700aea8800c080008303a740806c02dcd8002415d020002008009f50029e0814a042284017a0804b490025e880ae0800a1306558482400805c390008bc8066020cb000120bc2915000004800408009d900591c802a08343c10002108012083868d00005480062c6700005a0683f4011a080002516b318804a08001f30114ec80d002c2d4006002895c005a08052a50032d080420800e7100ac1480120803d8501c6f88024080004708000e38d8b8100180800be9045b1080500807c370007f0804c060708006802de6801980805ea50024688490080023bbf1f48800c080296f0088e080186000f00014080d3870008d880120595ac00600800dd30022e4807c0803fd300744c802008030c700bb9c80240801127003f3480a00806965000ce4802a7cfef0000c08000df08001cd024df90050080783d0006e8803c08150010000e0800408448c3000108803e54084400a0,
  0x8001a302e6c8803c0924529000030802c19e77800281880b80050080215900297880060af20400060802b3f020b1080400810049000f90800205dafc00900800347022ab4802808004453d761c8158081222700078480220b599800428a1dac00f60801241001788801a503a5c03a605e75800260801ab1000f4c8006054520008e080c6dd004b3c80da476450036c0802501000f588024080036d0066d0801e080051b00eca4800a08019970767a0800c0965f8b000018805c08024c5001330801c19f3c8007e162fcc005ac4e5b8000e01ea34000a06ae18003208002f50b425c81b4196d7c007e08001df00bc10809e3c2c6c00d059dd8c01b8080008b0f11e480f408002c5879ad4802c080050b0729dc807808009770073f480460815faf000318803e10df7402c405cb1c002a080218500bdb0801c0806641000588805408001cd232ef0802a08011d70508bc8030,
  0x83a7510000f0800c0800b11004878806c08000970796808018bcbef0004231e4bc00300899cb300002483e008146290000dc80180c140c0012080060d1d5b38806c068380000c0837c39000418801c080468d0188d080480804e910037e0803e14acf40024080122900673480280808e8d002e2c800e11821000d20800139022d9c847a120e0800040376500030870030005a08000710380dc8048db93fc001208038dd0587e880120800fb3135f9c803e08a80d30000b880160827f250002f4807e0800035080005907b0c10012080037302666480420cc8b8000e1cb14c0004080215f02f67c805608004c10234b88084080fd5500014081e0080042d4e070080180814233002770801e080d37500127c805a0800bcb02e4208028053550005a08007cd3001d480120800233080039701a9e9006c080c541000960805a81e73c002a0d6c98004205a6840014081397b00038c81d80800c413233048156080011b0241b082f4,
  0x8001a3016be8802a0623fc0012080526d016030800c0842d2d000058801e49a7ec004c0294cc00320c81a0005e08168ad000f0c801eb145d8005a080010d09279c801a030d0000e27de08c001808000b308001f3078c55002c0ca7fc00a209a921b00001080a80801f4b0225e081b61a2f0c000ad5f66003ec0800dfd002a68830a080049d7f99d48026b2d5b8000408059d10007e0800e066e6c00100802eb10aca3480500804e0501db84801cd235c4002a9c18d800067117a400540813ab700060c806e08133d9000248802e1cfe6c0012603108000e03cb6c00a20800dd30456e8809c024a9001fc27cfd80068098998011408001a3028ca080905c57c000700800b8d0e9460839808008dd5d8930801c081806700010880d8043038009c3396f00026080227300302c807e08003b9469288800cd5cd7000900a662ab0000108010,
  0x800a8101af7c800c13f584001208016d3060f90803215ad9c0022080337902a8588026080227f0187b4817208002510578b881fa0cf99400ac081d02f00074480b6097141f000020841235d15c001a0800935059c1880a0080254f007e1880181de99800ce083d193000104805a080006108000e91dd4b900228ab72400300800c910089ac800208004c1007de080760800bf5002b8c801e080017f01264880482ee0d800601ec0a800b6080eac7000184803a09e1d80036a39ac4000808004a902b09480420802acd0007b8800c080b40d0050f08066659a1c004e0814dc700093880fa6545dc0252080010708001f3036211008005f810006c08002a5471b48804602edc40012080ed2f000108805cd911b0005212747c04caa35d7800b8080153705f748805c0831e53000070805e08008e9004d34800e1e9c3800347d3d3000082d4b800012082501b0003348034080fa9d004bcc8026,
  0x80004f02e1dc801808019db15e5ec8030080029308889c80020800eb9096ad880100fd75800320ad7a400060800f170054c880100822387000ca8801e12b31c007a084c98001204e23c00220333f000620654c400060800359020b00800a042cb40018044634001e0802c0f001c80802a35fb14005605ac8000760208a40020080035f3f3f2c8046080ae0500994880309f7128063208492310002a4828e0802c0900bed880100800c5f003be8804408034d30106c080644cd3b8002a0804f910020ac805a0806629009f90802409e2c8000c085fcc5000030800c025098001208000c55d0c54808043c98400040800b2979b8c4803c0801bd9001fd480180e5bcc00200a056400180820c630009dc804c082a1910006cc805c0803c1100065c809408000a708000c103b13d0008080358f00cc94801608000c7023a00807aac241c003a15af68005a0806dc1011db4803c,
  0xd4c5f40084029974006a0802b4f0168f080360810519000c9c80da064e50001650ccac01620e3460008c438f38000c0869ca7000190800c081cf85000188802e4c98b4000e0801c2700aa608034180001342bec8801a12e38c003a12fc30067e1214ac01340281bc004c080716300123c804a08003df01be80801806b5f0001e1bda5400161e6648002c0803f5f001030809a2a7fa4003092dd44002a0806aa3000228800c080052706a4d0806006f090001828b9600044200de800dc081254b000120803008009054452008044080812f000db8802410c690000a2345ac00140805abb00c824806c02f0fc005208016e10018488042080075500371480c011a78c01d60817c15000d5886960957b4f000034819e28e020003a04c6bc000c080c7e100270c8026035548001c16671000540c8178007e,
  0x8005d503578080640800b2926ed8880480800bb713c48880324d16a400c4080020b10737c80d4cf602c02b01d4ffc001411a01c03de08000ad09bd708028032a0000964555ec002a2a8880011008001f3665b6080f6080018d01b094803a0800097b3e800800c080008908007f701a0b900260814077001534801e0808ff9002ba0800c09e04800348f022000207900a0002e080dca90004ec802a08000e5080016f0d437100020805a0d02cc5c80046b3ae4011c01e6ec0016080002508000ad184c81001408008530ac678803c1110e0004606009c006c08001b714d89480e4080052f56861480441fd6e401e00800223009cec800a0804d6500a5d8803663cf3c00bc05927c002802ea7c00020810429001460803a083d86d000294803205ee98008e08048790040a4813e08003fb08007c3004bf1003e081e76d0003f480106cf8640002ab4eb0000c072388004c08290ad000060804a,
  0x8030590196c88008485e58000608156bb00019c800a08002e729cec880660827d39000f3c802a08003fb01339881e208129e300041c818a31f0e00200080001f097d6083a0587d60010a14501c00060dc0000004080009508003cb01fcf9001a08001af045cf4801c020fac002c5612b4008a01d060004e080958f002674800c33f7fc009a0811791002c588012c77db400061318c80024080e3d10024c0802c0806a670218f880ea08019b500536c813c080240b00087c8164066004002e164bf8003c022380006808237c500029080766f7c2c000c075c5400368ee0c0000e098e61b00001c804c70334400e608009a908f44080e20cc3cc01c239d51800600817ea90009d880aa65587401420800d010011a0802008f37f9000020805808005cb0123f08050226c70000c0801ab100a2388030956818000a329154010e01d1d80014,
  0x802da101d48481740490740486080010d0108d880305116c8003209aaa400420800b3f0803b08046060f24001a0859b2500005080220ae06c001e080201d0008108030080676f00051080501b9d90001e080743f00935c80600805b2b00334c805a1a8a00000a0a1e2c00240813333003c9c8008080b855000844800c27283c004e0800a7f003ee080340801849006438803808000a708001991b005900ae08032f900103c805a080183b0016d880ae080062f00e044801808273e300010c804c0800557a35b64800208002f93f3950809a856ecc001a706fe80144080351d00142083ba0807e470019c48220080002907ddb480800b3ac402082c3184006208018eb001d98801817b3e8001c080006b08000a70d2691000c080991f0002e880060541ec00140809539000afc8016080161b00fd9880540e067000320805e450017cc80069e58e0003602692c006a08047350005a08096080089b04b21c8036,
  0xea9b4000e08013af0a4818802eccb364000e0802875002cc08052080850d0001bc811408000b308002230404ad011a084248d0000c080020801f9701a7ec805a0d0d980042080051504685c80fa0800be1064d708596091a18100001480581505640014080748901b06480100a8c54000e754c9000520f936c007a080e3570001288010080102b003a688002080017bb4d6c480160801039008aa880260a04091000014804e08000a708b90080540357f800480802e0d00e8288186082e93f0008a48054bf8c3400a60809ce3005ef880120801a4d004ddc802a5b84b0004e09c13ed00000c803208119e1000170824604651c01a808383a5000534811c64087c007e6f0c400268080014b03c27080320800e3b003cec805e0d0050002c0849c2b00006880160800ceb00be5c80060378c000149747f8006402ad50000e4b29ec000a2a8d600024080008906a428803e2f6be40058,
  0x80064d2a26d0801a462f040004081e3b9000414801208001010159f0800e8866040018249c4c001802df2c006a0838eb7000060801e05c73c0006141ca8004208002a5060e64801e080071f002238800c03a68000ba08001e7704664801e0804f87004350805408010af5821988050080922f000368803a814c1400020804513000470800c080ce65001208805e067374005026d37c006608518e1000230803c080321702edd880368e8a0c00b2088c97100004880d80800139493f38809c08008236583e0845c0800b5700f16880440800251100fa08046313a4c000e38d548003c0802ee703f740819062946001e00837481000060801a24302c00481a4c1c001e02bde00034080794b00049880501c37a80024080004f1c77b08006081b0e500025480300e60a4003c1de2c400160800335016500805009f260018a08013d5011b8c80060800347063b408036,
  0x35431000b8968be000202cbbe0001c596658001408020ef000ac0800c0dea58000408fdf3700006080180dcbf000480394e0000e08da6400280806c7700303c801a08002651642c0808208002b33b130c80080800a930837f480700800199044d548126080064900df80803008001011c42208174085693b0000488356046e34023401badc010208031d50042e081740803dc9001a08803aa7ad14003c083d1290005dc800c080050b011a3c800c08014e3002c648018042f6c0002080017b037b68801816283800040801c8b023070803608184c900015c8002a82bc000604f8f80002a09124d500002c802a1d5528002e0510cc00aa460e88008a9d2f8c002874bd4c001e0c2838003c080a033002430800c08018c7001c98807808003cb1b35288036115b9c0012080179f2303b880aa8a933407740800bcf003c64815c0801c19005b64809a,
  0x805d4f01db508012080063d004cec8078080116f08364c802a080048b00a758800c244a700056192ee400d20a4aa000180973ecf000010802408009d9005228808808002514f2858816408000c702963081720801acf0024cc8030080338304a6ac807a08514e500011881ae027024002a084761d000048804208002833cb244800e0f69e8002e1ff404000e08000250659b08010325ef0041401a1d8013208115b100087c80480802c4109009c8026207ea80060080083f005ba8801841d33800a2095a0b1000014807203bd1000281585200042334d340002021e38004211567c0010080aef500915c801a080081514f000801c09c5ec500001880606931c80080080332b04e0f883180808df70004b8801c0804d9b00192080249a9c6800980800623003a48831e080028100974c81b00689d4005e0800c8900ec70801288b75c001e108c30004e0c9dec00c2,
  0x2493c00860806bbd00ee58834c792ab0001a02e30c007208002a100ea2882b801c178010e080af750006ec80240319ac0082080215b005be0801408000e30800191067b89000404e8d0000608001b78b77fc808a08003fb008c70801ecafc8c001a08140830000e0805401db58000420133000c608031990641f4800c0800281005c4c80300852d7b0000b4803008008f9008dfc80200801a4d000a3c809a324c7800380804be3001ce881260801025055b34804e0800d3f07b28084e0080068342c340801680007c00240803bb9000fcc8006080bf9300114080120804859000c24801e080224b011be0806e08083cb0025f4803a08205390004b080b6080052700af7c800a04ef30000c0800d012b7838809e169ab4029e080cd3d000480800614f5ec00143565e4000a15a698006653648400623e991800841a6120006469b748003204fa9c001c080046920e0ec8066,
  0x4f758002c113ab000220804e05001d04800208020a100d678800408002e7476160807898bb9000360800dfd21b58c82720806e170005208024a95788006a0803e23002f94800c06f0840032cad878005810c458004a2338fc000a6415b0000808000350a1960808408007c3b74b0881b60800b5100e78c836608049030003a0815008007c918a480800408004a3007f388042080222b0435fc804808002d70d497c800c08016d9206e1480620800a7b012ea8800a6b30dc00c60800823044c888002080040f00a5dc80281e75e400128826f0005c0b3df800040800067745cb080180805cbd000d80815e6a47a4001608006cd00f2588014080299b004510800402b938001208019a30a704c806e0801e2b007d68819c01c170001e088ed6f00008480ba0c3780006e1fc37c002208019150355e08068080013301ed9081e42660280006080eb310004a4805c24f2fc0028,
  0x800aa90129a8801208681710000548002080078b042400800a08131b30008ac8014082a8450009c4801c08021b3000dec803e0806ceb00073080545e7cc8009a20cea400b64e126800d608003f10eeb0c815227ba8800600c7bb80028279768001a06063400f003809c004037be0400427765b0031a080138700124c809c083f06d00047c816ca7d6fc00e6080141b132140807e6d7ee4001c031ddc000608043930006008006080cc4d0002648042038310000201b35c002a322ec8003c08001c10a59e0800608004630165bc803c0800eb901c304800c0496940010080394d00e9c4803235968000460810279004b0c800675ff78001e0acb3c001a08017ff001388804837c25801240800df3007f2085d8080008b048530807c080027708003b90075d9002c08059f300f2608042023c0c0024134ffc006c3794ec011808367af0000548042,
  0x487d1400820800329050b20802601ac84000402c76c001243f93800140800bfb00290080c634f59401983fd624043208000b32e92a08030509380000a285474000212dd78004252b5b4005a0952b3f00001080282c766000481f7070000c0800e8f0021d8807ecc25440036080042720757080743bccf8004c0810f00012082dc010000fc800608001c90092a080d803231000687f86a0007c04f428012e128d440006081f26d000140801e080002918f04c800a21327000840d78c80026c55e7c001604767000300801bef03c2d0801e06fb94002a0800ef9099180816a31a74c0178080028358db44809e08008c3001e80800a080587b0002f480140215e400883aa334015c0801ff30a8c2484e0073974001208027950013c880149a8790002208016e501fa948038080be8b00871c80ca,
  0x805ced00f8cc80042107bc006608007374d6bb0800808013073089e0801e0371ec00701625c400da7a935002fa072fec0186103e70017a08010bb001d6c802808002597bdd9480240801813001f8c800608008a50063d8802c08000434cd3608010032640006201ba0c003601a470012a03c47400aeb5ede0002408000352f5878804e084df9b00009c806802e9ac000a4d3ec80366080059f02d144803209e5a8007608c6f400a80800e873410f480863dce20007e035e8400060588980082075f3c00360809bcb0002e88056081b9fb0000a480360805d050292d080480802db5041500824c537058028c0803bff05d1b0803c0b353800da08f949f00002c8060080358100542c804008000df20706c80d8082019500132c80060801fb5026688804a1ecf64005a088e211000020803a0beb3c0026080817f001d60820a2c088400b4,
  0x800fd300112c824a0c4398002c06fc80002846e7b000022428f4003648f2c000944406b8007ebe29fc0006080024b0209d0801209f372300000c80426383e80032080328d004564802e080069d017b08802c04ea10009a02147400b62a9170001e054f3400220802335000990804a023aa40106020250007808225770002a08050256280001c1bd2d800f808007510131c8819e08b390300001c8028080468d000abc8140080116f00229480040b75c4000c0fa5b4000c08001d3015bdc800802498c002839b64c00320801bbf00091081ba6923ac0152080006b080017b384119033408001c90089d0801808006111328a0801203ce34002a080c655000c78801a13dfe4000c080008908004270a63b500460806065006870803c5276e800120800859001cd4803645a938007208001010ac764800e083f5530001a8804e08211bd000e9c8054,
  0x801b3b00e89880069e016c000605dfc0000eb0da0c0012080b000060020140001e698054002208061c70093c0800208058a9000d04803008089db0002a4801608005cf14aab080361c11fc000c080283f0023dc80680c6f14000a08bcf8007e087eda300003c824e0a4330006c56c9d8033408005fb0068d080020806557000e74800402012400745b28cc000c080051503821c80ba080629500883080720bffb0f000004829a0da52800644e87900002080049d08005f3006b6d0018742a8c001012591c001203ceb80006b3c1b400540801517000e648006080236b0456a880320806c91012efc803a032e80001208000250800029477265003602e830007e0801ad500e7548080080012573f30480a289d910002223475c00600800d1f00120c8030028af4000c08000fb0286a4816a080417b000e2080e808005154569308024080010f07ee28836e,
  0x8017ff0521bc80600e41e4007272f878006a9b700c003c9d9ecc003e080022304b500801808002d7171070814e0fd44c00de04a35800f801d368003c691cf00052080015108002bd0160bd00180523bc0038080480b008ad480ee08ac30018c08005170105d881e80800e9b004c78825008006830049f88044304ca0002a0dfaa4001c08008050605dc803c080035b01ebc4806c080008303f0fc800e1d43f80018411b68005a060704007c0800359080064700b425007e86e7d0001a86e42c00580803d7b00d92c801a0815155002488800a0804633009fb4800e08008c318717880a2bd697c004008005d500eb2c801408003a10327dc8040080cf3700561c808408001df417c848054b414c40110080061f00c634807208004eb002f4880f008001c90e447885bc08008f9004c5081ac08006850544e880521790ac003226711000100804bd90067b08018080af090068a08024,
  0x8001b1080024103ffa900920800a57015b3c811e1063c80048450b880020080022d01d9788028068a180080312b68009c0801c8103c04081c60800de748f57c80f208017b90034f0802e4cc41c0002081370006a9ef07c006043e45c0006080007f08001bb0716110008418f400036d7418400889e114400320800503424e20809620e4d40004083d7ff00024c85460800a1f009de0805a774834006e080051706bf50801645f0e40006165198008c0803979000dc080181dbc70002206a76400204bb6bc011a08018c100f958811808002930081a8815032f7d80002082d4190000dc80a207c94000840802af10035d8800602df14000446103400381405b40028080001708001073201cd0014163dfc0018082ad790003dc807ed3e5f000fa080358f000b7c81400805f7700a92482080800ad978e9ac80f26594b8001c0802ff9002fd08002,
  0x801afb014da080102f6700005c98ee5800520e5d3400bc080e5850005d4802a01b568002494ea30001e0d159c0004291a14001a08000df366c5880340801b55005070802008037c90011b080421adfc4001e0bb2b00072093df6f00002c803c0807e910002cc802403cdfc002a4c601800101d0a480086080e045000124803c0803bb9003934808208001396e7c30804209df8c001a0802d49001738800602266401fe1a4550003a080134900393c823008094090037fc82e85ce4a400c00800c07007354801810135c005e08005991d454080020800e7100fd24804c08006cd0060548072080031300edc0805a50f5440054935ba4004808004cd006a2c800c5acccc0048172374002605ace000ba97144c0042a1b85800ee0802e0300053481520951c8007812cc5800ca078a2c009c65efbc005a,
  0x4d82c005401bb04004e080020904db2080fc026a7805be080b07b0001bc80060801343007860808650b4cc0012479f50005e0800bfb004c44804a0803e090003a08036227f0c0006080194900ef9880240800d01006f20801849f1f000840801af300273880b40800065042b80800a0394a40012536868005a1db38c00e608038d7003f288022606e4c00145d6f5c002a0801a230b8a48806c08017410e1a10806022dbf00042062d7400640453b4001a0803f67000af08090080a04f00281080d20800f7f0010e480360819b0d0010c080160840c3d00003c805c1a9b6c0016087a5c7000030801a034cc4045a0800745493cf8801a2a998c007808207a900035c8034080033508004e100a02d018c0f4b6c00380ca1b40018083f2db000044806a4212300014081cf150003c88030054ae8001008040310005e8801a02ae9c00221e70b00038,
  0x8000a3080011b31745100129db19400f60801c73056480854661f0fc003a0800049080018581be8100420802af103b5448006080026b0d5270802438902800209dcb6801ea0804ac500849c80d440a0b400280806251016f7480380817abf000244802201d3b8007808005d50058c88018080075500b32880020804a890440fc80780801d99011ecc801208003053ceff08028022860000698e7dc004e02cc88004408006f70822d08018080125f07240080040e1dc8018c0800ceb0d7160809008000df048fc081400802fab013640806a08000530973d4802c2df34c002e080fad9003708831a080150500d924807810584401c80800e274586ec814824443400260801367008ea880a206d88c0066080033b4cf8c880360899adb00005c80ac0801d71000e4c80200804327001154802403db8c00060802acd0619c08046080a8370003248006d75488003c0825aa70002d0802a08d5340060081f3bb000a2c803c,
  0x1ab090002a15e68400ea24a53800b83e233800240805e7302a390800c08010c11e54d8800203c314001c14292c00020802c35000ea88052080025906d58480060800067907e788002355784000a1a2bf0008c168428012426f5b00036080059f0027cc8032081cb43001460802408001251fe00880120a78c40064096bca100000c805c1502bc001c08002810243cc80500803341001bf480be05376001a4080b22d003cd882c408019a90037508014080ed95000b18804e26a06404c09dd1840096166aa00006084c391000294805a6185a0005008003b9010f40801e42872c00180801d4106dbd480300db734001c080007181ccfc800c080aefd0018cc800c08006f7314424804a284e1800280800d7900172880020309bc005405a78400180800d8b00a34c802a0804e0b0067e8802226754c0026080082906b548803a0802b3f02e6448032,
  0x1950a800142b6eb000243d179800540818df10003408030080074f017a2081ea5b07340084080006d080008b0bdce5002008006cd0045ac80ba08003370640f08036080263f00cd548018080020b0800239026c55003c4262bc0028034854005aab5118007a08178af0004c480480801aab019954800c08001c908001fd0082050136080120d038df08008081c3af0006a08058080044f060bd08116034c0c025e0807d77004e6880c61c36f4017808017cb0523ec800e08011692b42308030082cef9000550803ca96ca8007005473800060801cf30009b48024080123100cdbc80b408001f701dfac801a3f5e58001e09086c00460801db3146400819e0e34fc00300800859003c24813869105c010a06df60000c0811abb000b98803a87b8740018080397900045c803c2559fc007e04a79003387c79c0025e08021a10007948030080a14100637c802e0802285020da88072081b96500015c804a,
  0xd6a8c001008005db033cfc817a2a078000e601e0f400520801c4502f0d0801408000f113a038801e0aeca4003476ff74009201cd60014ebccd6c006e024f0801d810cc080194080f257003730801003ec700006081e79300030c8030b2820400aa1b3b3000b424ad98001e29fbb4000608014b7317d40813208003e580fd2c80ee2c3a0000200800043100004703cdc1007805da70000c09c7c69000008800c0807e350002e080880802c69008d9080140566f800b801b9a8001208ada77000084805c271f84002808013af2556248024080062f2b3eb4805a080001f080017510e8710078080074b7c7d6082460fbba403a2080463900ac508026083879b00008c80363734d800280801fff08314880180803dbb0123d8801a6c4bdc004208000bf6d7ea0804808035dd00067080280802a5f000540800238de3c0018bfec0c002a080269b0016a88070,
  0x6cee080012843d440030ddcf340072080467f00033080ec080031300b2e8807005b128012202b6fc003045598400540833b0f0002b4803c0800653007a0c805808000b5080016f02250d007a080d9d300565081f801a44000900800d69011a2080ca0a8b1c0012be3578003c08014a1393c9080240800737016458800201acfc000a08000f110419080b43221e8028e080088323130c80600802add0070bc80a2080b443003738803e08011d70145fc805a1358780054022e500136080188501178481aa441ed000380802e6f027100802208009ad0023ac8050029854002808158ed000c3c802c9a1d1400a60802d71004fc8804408048010009e080fa2c01840288080033d020ae4800208007cd003d58800608044db0031ac80609c43f4002494d2ac004813cbdc003cb2cad400120221c800540805bf3000310802259ecbc00c20805d4f0043b8802a,
  0x81e5cf0009f080320ed98c000608002ab0078a080042d50b800c808015650012288018a222d8001e81facc000c08092710008d480041b366c0018928a7c00320804b0d0016788006080138100f494800a085f3d5000048801a080194900413c80180821ae500021480182cb7fc00060800ed503d468803c080048b0072508004c03c48002a906654002c08030df0033ac809473cb54007e0800b65004608807a02d24401b643d918031608005c9b134a480780803fbf021384803208d99800b8080247f0119288020157ac80004317880007408007e10047f880183fb758001624c174015608119a5002e50820a13865400141a152c003c080f02b00028c801e61a92000240801f0d02b2c88118080893900d2788078041d48008c081018900046080ac0964557000018802a08001d3042ef4820c0800c3108476c80f61b7450006002a670007c,
  0x8003b307371c800e8b2808009608cc72500001c800604e160004e17e114000442a5e4000208077710013b880220800be9736584800e082f8150002188012797cb4002a68482000a8085dc9700019080ac0813c790008288272153e2c05dc3ea8540028028c74000c0800a9302360480540825d7b00098480625fed18002a3653cc001204ff30000601fb74001609af38003e081545d000394804e0801a2d00140080160809ea1004554802408a55d50000248006046f8000444b0e18003c080007f08004d5028e810010d082a0005008a95670000408028080003b08003f50c10b100680e5960004808003e508cdb080184a1ca0000404a028002608014e71e8764800cd3cd84006404020c008408bcc5900002480385c8dfc004608000116230b8802011a898006a081de1500081c81f81c1994027601edc8051604a274001e,
  0x80064d00c6488002555e8402580800cf700181c80c008483dd00028480820800529d7fb2080240803161097e78802c080926b001c008060495340001c08004c1125d788048b85a38001e08005650029f48032106aa800940801ca5006e7080722f1dbc000861105c002a358258000c17dd90043e7d1f7c014a080006b08000b31cf3410028399f90002a08007cf04890c80660800e95007c50803c0800f2500a698803202d9a400420b5a90000a080070900855c800c08564fb00006c80024baf4000c4080018504acb8820a0825b5b00026482220800c6d3a51208042035f0400262b7f30001260c214000cbbc3c4007e09c650d000008800c08008bf31cf40803a53f2d40048425d24022a08002ab015118832e6ae36c003c0800f472c5be48014102a3c002e0800337008cd0806ecd0aec009a0800167080020b05b381002a486624001e080031d015270801e,
  0x80002f08001390564790026080095910d0fc80660800fb33232f0800a080f455000384800e080f8ff0003a080401c5c600050020c80002808019a3002d90802a080655300198c801813c5fc00360804513001ec080060337a400060324d8006208e8bc002e0cf0180038090da8000a0e397c001404469c00cc5ba17c00d208010690eaca084b4662bf8000207cccc04b408006cd0aad54800e5abd5000220801ad5012aa4801a08a9357000088802808008ef08b7e8802c05f330001c743178001e080715f005eec800e207280001c7b19680002080021d0172c48030080189d03689c806a8028f000660800047bfd36c80d208011d10014a0802623252c001808006df0f0464801c1e9eac000815aae400d8080e86900187c80640886ec90000e4804408127c90000ec80100fe15400ce08227fb0009a0801008013af14550080b4080079f043e1881e0,
  0xd82c4078e0aec08000c0803d2d002060802808103f90008d0801e080092f01f5b4801806572400020800e7d0f37a0801608017d5006e1c80149261a4001208004cf963688801c626a30000e1afeac001208016af036650801608061cd01c284806208019b11237c08082080001fd0d16c8032080134900bab88030080144d001c2880061f795c00240808003001504802808012532a725480b4375384014c05177c00a013f2fc01ac0760fc000a73ae38003e08134ff002adc8010049cec006870a5ac000c12383c001e8b9b6800580800bcb00be0881640804e530028908028080059902052081f80802ba501a010836804b220003612612400164b1e7800180805a01001b7880740801d9f010db080160806c9b00435c8056102748011e02b704014a03b77800c20e2cdc000c0808f7100062c801e043490005a979c6c000a,
  0x1605b80016676df400080801d5d00205c801003e69400860800029080093505ff31000a080017502f5d4802a2b1c58000e1cafb4002e19305000e0080008905c11081560bc49404b0081237f001c0c804002c54400240f030c001e08001df07ab20803e08568610002cc805a0803f3d0358d0802a2a0fd4004208006bb01010880960572ec0022080008b01f5d8801a08005150127dc805e058218004e08f8bc00260800709006b30800c086cd67000098800c08010e70018a0802209f0e4002a377aa8001806ebc8003008001c10121c880060383ac003c080002f080014b3083dd002a080001715ca20801e10000b508a8f480986976040052080358f000ab080443108b8005808000df0800455018d09002a08000bf1a8b24803008257b10003fc80540592740042bea988001e3f71f40072021df8008a080e76100020480ce0800c8962765881a8080aea70034388042,
  0x805701028fb8830c09f48d50000108198080189b010300801c9821280012459b6400542a306c00a208068d700d578801287fd44006c080da7b00092480081b931c003408d83e900003c801203ca20001a14050c003a0800f075e7598802ab20374009208750001da0800cb302c8848328081a2eb000204803808115d9000224800c0db1640070080018d080020902ed7d000c242514001e08000654b5040801e0800f29005db48012ae6420007e0279240068080157d003e5c808a03d4000028080059f012ed08372098e0f900000c802a085518002c08012530014208004080015d080028302dbe9000208024cd0442e4802e0800233396e5880020862a53000224805a083738d000100803a48f42c018608021c7025f80806e08001759050ec81f2073f4000fc0800b6f2a7a38819008004631bfcd88018080077913c4588026081903d0000bc80060800d2b001a20800a080134500476480146b701c0036,
  0x83728b0001d08328080062300f78080200800257232dc0801006daa0003801cf10004004b810003e0850891000064814867f374021c13b02400320a235800420c0477900000480467ec798000e85a1d400e203c3a8009c0800ec32f3460803c08027b309b118800e0808413007154801c08002b36fd71c802a01d04000bc0811545002128801257ffbc002a070d30004c1ac1a8012e0aa8fc00d266f5a80108bf54a800f00814ddd00159880d8053728017e08009250dac9480440608ec0070d5b0ac0014a435ac02580804f1900041c803408e365d000054805008016a9000c04804c080021d00af14803608002570fd3b0803c08000ef076668806c080017f013080806c085ea8f0000788030ad8d5801220800ed105c6bc81560800371075d288016095e1a300000c80020800161850b98806c095b90002a0c62d400040b337c0056,
  0x481c801b0080e963000618802a0801cb700fc3c800c0b9c7c001a029ab8001c0271e000381c3750001ed0fedc00181b5c84002ecd2c48001408006110f1fc0807e0dd824002a0806ff70015b083520410040042099fa8000e06de8c006a3c02b8002408006fb00a170800e082c875000b0c804c080180706971481022da6980014874750000608002dd007394801e2f4178002a08326210002448094097e73500002482ae0803feb0068f08024080010d069118801c2590b0007a080033b0d7a1481025cbeb8054c0800d87029c8080280800d8b0dee70801e080033501751480260803379010228800655c2ac001608415970000f0801e5292fc003c5d47c40032095ccc100002880a008d88800029f521c000a08000d308001370b9101003c08016d3023f58805a0ea744003008de64004a080071f00c56080c402e51801c4,
  0xb2fb00180159b7002d21d7acc003008003cb0069d480160834b5b000780802a080202d0008c480200ac604000a031068001208849a7000024804e080029300bbf8801e01aacc0032080092f047068802a091b52b00001c803008005a7011c74809a080013301cbf080540801ad5012288802a080153703e904800e080010700dbb880d00800de7009978804e54a59c01100579bc006001e9dc01da01fd0801ce0800b5706637c81d4943b7c022808000c108001b10d732d000408000c703945c8036084f4bf0002a080c6080039700a35c801e080058100c918801808001991211e8803c08000bf01a850801a0801db30245cc801e08193fd001540801c0802cff013698807808020ef001128805c08000b34a92a0802805361001a4081760300160880cc08ca81100009080560800185080029501bdb5005e0800bfb1ba128803208004eb22a3d4800a081c9ab0001508026080123101e29c806c042554019c08001510800313011ed502e408038470031dc806a,
  0x80061f00efc4806e0831bf70003708076dcb20400500806bbd001d0c80240bad1c00220835aaf000828802a080004308fa0c80ea950df003302e293002760c35dc00080da7bc000664a638002408004fd010ae0800c0860037000218801006da28000208003a1008b248004253a7c0026081239d00247080120801eef000cbc8022cb04d800aa2bc0c400fa0801645002fa080740b5d38001c116f40008626118402a4080759d001b3c80560800c73015dc0802408008cb03e28880340800fe907aeb0818c01e828000206f5a4035a0803d73000f40808e0cde240026080134306536880d8080e2c9000298801805e4a8007808009356f587880060800167124784805e3ea9c00014080380500105880221bcf0c003c0808aa300c3e4808c100006106d814801c08001a301fe3c803608000650f19e0803008c340002617b27c0004080f40d00027c801e,
  0x80279d04297c800a08006070cb538803c083c8470000c0805401fb180024080501b004ad0801e0850a590003548020085057b000064805e092281f0000188522080125f0393cc81d016787c0010191394000608108cd00262880180801a7b01bd3880922c1a2400a00802e190152c481441000115017c1c801402908c00240d3bf4002e08016c30817e080142f8438003c080003b04ba00803059f260004c080076da974488024081f921000b4080620801a2100098c801e080e1430001c08042356854004e0874b75000020800608649c300004c805a08012fd0111a080100801e2f0009c08060028500006c081123f001de8824008000c70800107045d9901ee05ddb4033a297468004490775000a26295c4007e180fb001184e1920002a080384b0110c4801e0d12b000080800c895c06c0802ac3a6ac0030095c649000014810e08086b30027108012080bd9500056c80280800d2b00c9848048,
  0x801da70f86d080320f6eec00160816a0900030080120806869009e4c804208001150a7c58800607bfe400266b140000060806fb5008ce48018080ce4d003f4c80240565b40118087c7e1000024802008003d7004114802808009fd2e12ec804a025ee8035a3b1f2c00fa08058f100cd80804417f8b800040800101111ab0802652c3f402820800ac100196080720806bff00718c821c08035c301cf4c804616aec8001e082301b00015c803c0800b7b020ebc80360800d1f623598802a08001c101635c8026080320900068880a21cfb44001e0800f0b057b18800409aa70002a080569b0041dc80180800167080055d01b295003c0800eb9011f4c80801234fc001c08437db0003fc80300803f3700050480b60ab6d000e86cafe0003208068d10166b4809608033ad00227080be0803cdf01233c80384fc9cc009c02293c0064080052f005ae480300ae5940168080161303a16480121185f00062,
  0x800eb100e394804eb6a348000e0802149000b9c801c0801433243f9c808c3ea9a401a208001a59b8f68812e9a3a6c031802f28400120800ef9003818803a0800bdd002964800e022f180016087cb4001804bf5400180841b070002ac80120806c5b000ca8800c52d4c0002a080081531b50480c60274e0016e08001e70fc8f480ec086511d0000ac808a080011b56207881e0084e9d1000298808408015972678508022080005309af1480025f6d3800284b8a48001e912774003608031ed0053d0802c0806839004378821c10001b705df8080224fa5d400420800a130050b8800615c15c003c082f3d500009c805a0800049082080807e19a154001e08002cf082fc8807a02a604006c096352b000014807892fb9400340800c4103e8748116080003b05b79880d60803ec905ea64801804b8dc04ac080e2f3000e3c815a0800f4726aed0806e0801b470008fc804004bbdc0012,
  0x8137b900025c803a1fb76800c80801a110724b8807e1ee93c00160802ac50030c0805408003cb035508800608000c10521ac806c082b9c3000714803e0830b3f000208800c0807e730061a081e00800a49906fe0828808007730306b08004080002b080002f5e02a900540800d3d0017a0800c08d1f800c8411fb800fa0802f7d016a94801803270c003208001cd013030806a0801639098634800c02cb2c000208025d907a98081364fbbac010a08004cd3368008208552990000c2d12d8002008002bd01215880940800653011d30801a0804a3900655c8040080017b0ccfcc802a08009a309aed883560cb919d00000480cc34d89402c44c5dc4001608000a7283dd08038d7c500000c55ead8000403792000381af1d0002ac37d0c007008005b335478c801a185b7800040803e330009008014082d8710000588046080e557004aac8024080002b07911c8002080009d080013d4d9001006a05f8bc000c,
  0x2fa290011807cb60002608382ff00063480460803ca7027c48807491d1a0008408058ab0259188004080040738c6d08026db1cb4000601dac80022080008b080021d19371d007802c5d400980803497004a84813008001f3011334818c10d8d405fa08009771e15788006080072701a43c800802d91c00cc08f9a40100aefef4000c08034af0011948008080e7dd001c6c801001bbc4007e0800151324c9080084d0420001808007550c0a90804e080101f1758a480660319d80042082becd00013c8024ac714400062df9100058080042711f7008048080008308004090ac71101400801e49007850807008000ef120ab0821e08026ef01b99480420bc4d0007804e7a00142436a6401b808075d1003ff4806a08009fd029e088006273b4c0008035edc002e01eba000240ff6d8004a080b26d00532c828e20c198006601dd04005e0800fb5310020801a,
  0x8018b90025d480440802b27003314803409b0040026081172f000e7881cc01bed001400801c131dea3080ba2e26140432057a78008e1459bc013e08006df011640807a08280d9000124801c513ffc00260c94780070082d5e70002e880240697e0001e08005ab012f9c800c11871c0020081230d00019c8060194e3c001811b94c00c4099bac003808006d3092c4481900806a2b001d7c813a0807b1d0004f0866c30df28006c08001cd0257608004ac61280006080159b00d14c805003875c00ac01a55c003c09141c006c13fb3c000e08000c77a8108801008066f501e168803605f34c00240802e7f003f0c800e080050909e428801e371df4003608290bf0001f080280800161011880801828e0f000323b66b40052371f28006e03ec0c001c022cec00483cc084001e080009708005170184c90018080008b08002bd0238090074,
  0x6d5940012080043f27cec880b89a2d0800e60802d070480048036080005328ee0080401a7a8000380802c35000970803c039848002e08166af001e9c8056080970f005d70801c99bc28005402dc90001a0800059085ef4801e080099b6bcfc0801608001b1012c3c80188c796c00801446c40016024a3800360804eb5000b3480d8080748900d6a480d8080032b06c354802a0804c730004c8866e0809037000b3c815422c26c00560604e800240800bcb05456080221b041400261435d0001e01e194001e652b08002a08003fb47e3f4803c08e7e4005463f92c002a022e70000c04eba80078451df801000d4118001e37b1ec001a080112d004ca8806a47679c001263cd200018a880700048080004f0800337033d21001212e5a4004e060ea0000e29612c00400a058c700000c801447711c004c,
  0x6556c000608001f7009dd0804608036110008ac802a084e4f7000030807a85e5fc007e0800cfb0096a081fe216b3c0160ab9c54010a0800e2703329084f205e534000a0bdb8800360800959089a0c800c087c31500003c8014080015b00da5c80160800f671d7f00801a080594d00b81c8022080c72d001218804408002a548760080280474f00084033288000c09bdf0001e0804dc900474c8044027f9400780807879018f04801c18333c0018080038f00f2ac80300800577027744808c15603400ac08385750000cc803681b838001408088210001f080a2080010f3857d481720800c310847388008080e2fd000f8880220477cc006ed65f0800641e9b100012366294001208003554dcdd880ae08001b7080085d0091ed0188080501b0003ec807c08112e500168c811032648c019e33f23803700800685011898802401af4000120802a25014e5c805008011150cf49c8018,
  0x2f6e6c001e0a1bd0002a0800047080050908b5d500a00802ea3000ffc802a09b1d8004a0806d7f004a2c809c9cacc4002e0800017080006526d901007a0610340024080163d1cb1e48024080008b0229c4803a080b599001ea880080732580030080cd090008a8800a66bba40014102634005a08024a1000778802a082d9370008848058080061f02fcdc801a402a700024024838005a0a0c1ad000014801e08001a5009e98800c614c6003f4080033501a62884aac5fed40032794180000c08013870255f8806408000492ca7e0802c1d9ee80004080010108005fb00fe41000e080042d003cf48058085ffa100003c800e081858100009880300801e2502a998800c1ce460003a08085b700045c8026080e28700032080120c6d24002eb371e000180809fc700e730800c08003051d49a88110080a9bb0008c88006080076d01384c8016080002f101d0080440800f17004c78801e6b710400280811357001f148038,
  0x8003c70bc124805a080100300ccd8802c3b8c9000040891a09000108800e08009ad005584803c0803661000914800a0cd860002a61e1740030080386f01920c80020a04080054080def5002c80837208016d302641c85760801505074c3080a208004190670ac8012be95c8004c7dc01000961a2dc4001208002e308004eb005221005a08004b1d794b48024085f2d900006c80600802e1f03e934800608040df01b198801e31d2ec003c044fac0036247c680026a3cffc00100eebfc001a043928004002e968000e1ffba4001e080007f125500800a085430b000354804e14c0d0002a082bb2b00009c813822022400121d3928000208046c7043f04801208053810002c0802a2e130c00c4084038700038481bc080877f012eac8032080042718fab8802259bbfc0252080035500732082a004c1a00074066418005213ed5c0006036168003e,
  0x80169f06da3c80280800c890087e480b01757fc0024080024b00749c80400801b830131948068080244d000814807008110150002ac80e4038b8c00200b92387000004801849eeb40004080164f0038ac805a08002693f798080aa039acc0088080cca300180c803e6726e0060c03fa58003408086c50001e0803c08000c508005cf02c53900200805fcf000ff8807008002d7080033d005dd9009e0808f9f00154c804217e1d8002202ba7c001a1577b0001e0f5074000a0800cb907950080b00804787028ea08072080155f00210480d60800f6b006690801e0740c4002a0800a490b148080302bfda000c02a59a00008080004f064df080ac080078d0a429882f6080031309ce8480a008000bf08000c7030985025e2367f000f208002930175348046080023901c7a0801408050ef0013d880cc25fa600018093cf9d00001080340800989004c68806e10b29c001e080045d02035080940800e590051a8805a04ac1c00fc,
  0x44f14007e3798700058080013908003d1017f4100ba1a5f8c0164080006102a76c800a13da900024027948002a08000c70cacd4810a080019102d2c0816008000b5023280820a080189d01bb6480602bb3cc02cc20933c0006081b3ef0001b8802a0cd3243000004805808023530006cc804a6460f000d80800445ac9cc08028080017f1cf2f0806211a1640084060964001808001912ae4f4800408007094e2784805cbb7aec008408121d900137c81f60a3140002c3871b80066080199700107c801602b8f000200807663006530804e0c95bc014a080a12900040080fa0808477002bec804814e50c00180800125805e54803604c9e0003c0302e800a8083a5e9000078800e8a39440094080030145ca7481d4080478900998481b807a8dc0046086067f0000f08008435920003627bfa400941cd70c02486ffac4000a69ebf80026,
  0xc1741400480800527034f54804608249950000a8801ecb157c001804d664003608029ed009e4080020881fc10000348022080188f001b7880420808bf70002f480060b0748004a8269fc001c080011b01c734802a080d4a500058880240800a6f0f3c00800c03f8280042080560b007464802a080067f2d3b10800e08007ed13b0ec8006032f78003003c6c800d2080232908fce4805a080011b080024b00d911028e44adc403ae083620b000218800408149db000b10800c080c2d5008598805a0809a9100308480120246c0001e0807f3d00036c80180800b7b004af4801a08009f7038920804608003a10726e48048080095f07b0848068ca1d64005a49c580000a1a6c640030029e74000c29913c001e080e9d7000198803c08004a30180c0801201c02c005a083a42f0000d8800208009070ae33480360859ea500012880280800ffb220878804a03c81400285651dc001a0815e9f0001f080d2,
  0x8006d3036e388036282d1c00ba0800e8f019eb88040080f47f001c38800c08002b3043da08036080155f0024fc80d2236df0005608173d7001874807621baa801b8080067f565e588018bd37a80094197490016a080d57700289c81a27817e8000e0856b150003148042043b9800589dc158002008006df00bd3880827bba9c02a20800a21005e4080040800823093078804a08002f9466bf4808e080832d000408800825ade800100800e9b004b4880aa0803c890429a4804c0800869030d5c800608002590800329007da10080607720002e0823e430000cc801e0800509003eb88030080bf89005e688002080186702404c804208013c301a360809a08022a30023948042059448003618c624000e08012230ac060802a080189b0cb9e4808a9ef93805dc7a9200004605dc2400020976300052080076dc89ebc80ec26d32c00880800095182e2c818208016e1000aa081260801e6d10d7c48030,
  0x80050300936c81f40800c8903e1ac805a08005fb0350488018075958001c02a84000980879d9b000070805a0801b4705ba848042080425501ea28801e08002c5a589bc800a08005170cfbe88026021314008208008bf002958801e080378d0142d480380c8efb900000480040800853496cec80360aa86800140802c93023fb0811808000c7689f4081ec167a18036208005bf08e2ec846e080b91500015880100846f2500016880a2079164000801ce1c00045b2a1400060800ae57f7c40801208001d319b294802c0800175080024107fc85000c08001cd01a41c800abd9468004a30b00c000c0800d2d00be64805802520c004a0802a1d0b2e88807e08047a5001fe480160808cad00348080c0080ac6300450080320800dc700211481d8080393d0179ac81d008559f70000a481ae0801dd704cf50802c08030010812f8808808573a10000d8810e0800089bee744823c08000c503604c801c03543c00360801537012db0805a08003350a3d348002,
  0x8008f5017c1480700904e8500005480606aaba40006080538f006c90800e74d7e4004079a18400aa08154d50001c080ee54e21400020905ea1000020803c540c580016081c45f00039c8014076a54003c08188090000ec81fc08000c1c31b8480e481fb64000209777800065b03dc002413117400060800905044cc88028080b4490052f8805a080025f0ce7fc805408565c02420875980580080125306baa8800208020b9000afc805208010fd229620803008132cb0015c0801208004279c54b4801411c434001c080085d2ed8148056820bd00030081626b0000d0803a0802813002ea4802a33fa3800801a33f8002a080110504cd0c803c0801475042afc80881f488c0050080429d041bfc80640801c33032f94803e080545f002dc880481ef178001c08000e901ad60c03002eb00003e38406400520800bfb0015608012080114706c534813401e61402c8,
  0x8002c50bc30480f2080024100a9008070080246b02796081b20854cb5000034813c0801e7100aa1c81026b37c00020080007f12280081c61d703c005a01c4400048080002906ff9080121f94f4000e08006df242270801002db7000385e0720006c0674c800e4236a4000340800191aef73880480804831005328803208043eb00c01480240800139111034803611bdf0016e2a790c017a32dda000a20800611206d048172728418000c0523e0002a0800d5502bb0c8018080003b3a217480fc0800443003cb4803e0844ae5000298800c0802a13069a70829a08007db00599c806601b13000160804e370186e480244c7034003e0800419006a60802e3ec34c003c0806e750050f4804801b42c002a043a88005a08e2e2b000024800808010030015a480942aaa4c003c093fb4000e1073380084080a3e1006da08208bfb59001d46443280026,
  0x51c0580012080759d0004cc800a04b540009e04b334003c080085d00f49c80781b2d940084080c1150007dc80f008003f102db0c8048080164f00c4c4802208003970833a0801808f0d0006c080055d0c631880a20800e0928e99c807a063820007e29a7340028d6d9f4004a085fe99000040806a558c3c00c2106d9800880800f1703aae883b6080010f7e4fdc81d808042e3013aac805602ac5000a6871f44001802ac84011c080577700d33480100211a4004a0802fcf000908801c0467d000b60801ae3000b8c804e081fd2d0014c8800a136a640026db6f88002a03c514008a0800025a965208016080046937b504802a1709a00012087834012001b354003ea81c40001808196d5000d1080e40806b05001be8801c1a9cd0000c080017508004d500cc19003e080373f007b94810008229210000b48096080029302445080320801a05000fdc8244,
  0x2f377c004c031e6c002c58f894001005be6c0008024f5c001c080030500a8848242092302b0000388022992f7c009e0803071000a2880c0953398008808009590f5a1881a40803d43001b0080900235e000fc08001334582f880440fc3e0001c71824800a402b5e000d0080004f08000a7117b41002408003f531642880360f34ec00bc080010d067804801c03a6bc002c13facc0078268844003001ff7c0022080042d08008db003e1100b00808e8d00d75081480b6a000246dcd6c400080da284002a0806a67004970800c211e3800100801529049f688038123e98003c0807cd50015b080c6047d04013c0800175019bfc8096092dc00038080387d0045d08012d3eb74001c2da08c006e08011d7007af880ae08a475300005c806a08002a500afc881980f90a8012c080004904bc60800c080d09f000168802008009a9001a088048,
  0x81afe9000e58853a0ef0c40002080013933f880807e0804bdd000404803c0800b3f00164c805208089ff000348800e08003f1087ac4800a023f5800628a1c9c004c0802f27000864801a05d9c80012036274000a29fc100026083b2c900017c801c080010d34a6c48032041d58003608683b3000034800c02439400460800a9f3fb5c8802c08042d3000b2080dc080015d015ac8801e0801367000d7480560802273003080803c08012b3424388810223431400c608002952209e8803a083bd4f00023480380800a39040a84803c05333c004608003b901d190806808126d7002a4080640800239103818800ed45eec011e08016390028e081b00800107139d40834a02cb94017897eeac001e0801a05003a808024080016f0820f8804a6cbedc00162df7f8006e49bca4001635d87000b40806e9f0004f8817046f9d8005a8a3af40022080006d0800095084ff10032451cfc00cc,
  0x802c0f000f4080240807039012368801e09f95c00520806b870006d880b00a42d7d00000880d808204a1000cb8803cbe637000240800649030f98805e075444003813a6140078082272d00008c8046352aa0006608011c305cc9481280862fc003630fdd80508080051505f89880aa0800bcb027f7480046954840080080078d12928c808408564bf000194804c0804ac500cc24802a080078b03fdf8800608855bf0000248018081c58b001d94805a0800dc9003df8803045d878008401fe6000c6080067f067d04806e080f5b100020880ea1bdd240010020b5c0020b524cc00100808c17005bd4807807ca0400922ac19000820934bdf000024801208033f10040f8801a0800f43003b3c800c081f2f500184c8058481224000273b928001e2c7bbc000c032b1c001c08008515c4c84802c44425c000a0806d250003f0801a0801d4b001ff480286f587402fa,
  0x80010d06ac0080660806673003b74800a01ffe0005a0805ba300cb3480202992fc00700800dab03104481b2082503700090880c0a6826800160fcad40006034050003208013ed0022e4804607524000d40770d80082085f66b0000b480080801f0f02983c802e028e7800bc080189d2076d080e808003c72ac1e0806eb71f340010098ea400b608003a92eb86881c0039dc800260823bf70011d480fa09b6733000018803805b9a801120801e0b0377dc8068718dd4029e0330d8001e08053870003b4800808069df000794803601dc6001785db5b0001208041f900417c801a080c64f000db8817808655b7000168806c03a410005c03581800343d09b000480801471000c60801408004490d0c588018027778002a02a92c0022080361102d8d0803c0805c2f000798806c9532e0005c2602e8003c03ffb0000405e0c80074,
  0xbd078004236c5ac0024bd135c00129af7e80036c926dc000c06fc9c000e080325d0080d880ca51462c002a2b5a50011607114c01da082f61700083080ea021cd400280803d9700822c80184b884400060800025080010114f491017c14ac3800544269b0027cb0732800fc12f9800022080307d001104802c080539902921c8118db9c9c000e0803b8101eaa8800c0803341022a80801e0800e2100c3ac802808462400f6080003b080017f9a9819003026c56800140800119abed80800a087a8bb000054800e0801df906eef080340800b65163068802415c660002a01b054002a02ed2800420801345001554804a4946600088080010f0813308030083ff53000210805a0a479c00b40809d15001aac816e080028d052638808008292b500081880640b90d000aa0812dbb000c34806c08005cf00a03c803449017c03c2137ac800cc,
  0x38b0bc02d20808bf7007f1080940c38e804aa0805eb7000c54801801a19c00aaa3d5d00028080169f014700804a5393fc001008000c5623844802a08007eb0083b88002080028107e7cc802a081c1ad0001a08030120140003c3cdc880034080017b065520800e080015d080085900e865002208001c10d1a00802a08000c7012ccc801429b9840010080281b000924802a0802f570005708078ac1820001208002b301101c801208508ab0001f8800602906400080801c55122f5480a8080018571c1a48054081dfe10000c4800408021a100141c80142dde7c006409e855100000c8048080008304430480a40800acf13c4cc80ba0800329a67480813e085028b00007c831204072004f20800f0702542c8016085c3ab00009080082899c0000c08003a112c26880340805e49002f40801e08590cb00008480b4080002908000fb0b7bad00069ff33000081278800028082c09b000390805c08007c9031718804e0803bb7004264800a,
  0x1c1cd800940800133075a80802a08000c5017e148056080118321a580863c02342800ea622ea4001e0805585016fe8804c9d2660004463eee8017e2fda2c001408003f50ca034801e069658008806b8c80014080003d17ee40805e10839c007e0802309037758800c08001015a351080080d3360001e085f8a90000dc8030035d14009a01dd90003c02deb8001e033954006c99fb4c023a3419d0017c045e48045aba3e4c00e00801b91000d24801808009f500fdc480460948d8d000018804802e698009c1d772000300802231006b40802008004192d9b00801e03401c000a86673000201b3c10000c0801b2300212880187b5c08000c08001c14876f0802aa6d0d4002408008a50097ac8028649a1c00605765dc004a082c5a50000b08018080085d0770e0802a0afe1c01720809161010a2880ba,
  0xfeafc00205c3744000a08000431d8800803c080b3cb0034f8801e5a9b64000e0acc3000280803b450458a08060080028107e72080080811d11002510801608002cf00b784801408061390015f4804807af24000c3f7e2c013c0868f5d00003c80c259d44800ea08009a31d1554803609c2d550000088016089e0330000e4800608044830212a0801e0823f9300012c8030096b94067443ee3c0016235fb00002120c1c0018db0f7c0046635670003c08003d7017aa8803c080010fa50cc0803ed0e5bc003408004c702694c80142033a4003c24710c0024041aa40034080c989001a7c804402d57400160802e6f003d68802c080042d04b400800a0801607023ea48096080556300f540817029692000a20411ec001834a77c0022080022d08003fb00cbb90012080122b0272048066080d195003bb8800c0800f6b009a20804e08005d5240a5c80601ed974000e,
  0x3d10700096082b8830000548066057108001a058cdc003a5614b00006080199301608c802442104400360801849006b7080420804fdb0014dc800c02c61c005a8afd200098a1e5b0019846250002045085080028080a295005628820c07c1900118080a0c9007ce0802401e9a8007803af68002a08079cd009ccc808a082def30000c08054847ae800240800dc76ef4f08006080018d00a3ec805a4a0910009008006fd93e5b080200802e190009b0801808355ff000380803a0801bd701ddfc8078080087121d29c8038080417b001dbc80100806d7f004b0c800e08000672503108024252e180036c23bb400a206b46800b404d210005808000df080022d01eae10096065d0c02d2043c100310c9f5d0001a367d9c003408008c38dc0e48002469990001c0801181001ae880d40a74559000010800a18d86c00aa08033ad016b58809a,
  0x8ea3c40020080c145001bbc8012083114d000160805214e344001e0807f13006cc0803c083747b000168801e0b0ff400020806e17001538800a094b28b00000c804e080285d0051188002035c24001c0803079040524800c082ae2f000264805c0ad98c006a080023b00a1b8800e080038f005c0c801c08024d7004404807a44a4900060085d9000340815daf000198802a1cd1fc001e1aa948003c080128f11e38080323faa6c01960800053309d5080a8080a577005a6081a0443d20063c081b803000848801608029870021248006195b70000c0800a81dc68d8801e0800cf70685ec800c10470c0006080028104171880500800a391a3c7880a630c9cc001e08010c901aa308026080229d07780c801c647d3c001e080015d17769080262f455c000c02083c002a0560c8007e85783c002e0800cb5034ec0806e080112d00d094807e080026b0070a880a086cb08000c,
  0x3d7d000783ea42002900800043a9720080d219d8c4000477774400086c460c007614d4380066087021d00003c80080802e25003074802a0246f8001c0805e0d00c8d0802a0ad64c00de080062b2ca8a0802a08022250028a48006056b80001880d5d00054080007108002a5020ef9000e09c3cf100001c8046037200006e08010b1272e3480480811cb9000754805808082cf00b73c80060a6098006602bfd40336080317f0016e0803c899ad8002606133c0022080fbc3002b088024080006b02c79080c8080014b08001610b3ec10028080050b7999b0808a0cf57c002c080086901e8e48082080045d303f00800c5c1a68000e08027c1010904807e693790008a8a928c003c080042700b76480de0805fc500209880286bf3b800140764f00006b5b65c00340b148c0146d1149003ae080008902ecac83ded73a98001c048240001e,
  0x840ba9000324818208a83a700007080187845200070061f80003c08019a3007ff8801e05d444001e15d290004e085c3a1000084803678a638015e088772d0000448082089dc370000a8802a01a4fc00f00973f6b000024802601d108004c3e2b90060008006ad00c63080428670cc00322db338000c0d7a10001208191e1000244805a0804819005ca8804804be48002e0800fb308d06c80c0092bbc001408027e301f144801803719c00101246d400482b887c00380572bc007808062650042d480360e09f8002e081d08f0004d4808c0c2dd40016080097142835880080a9a373000008800c080349d011710804e0349e4010633358800bc0ea31002cadd338c00480b84a40012c5e1d8003008028f7087988813008069290065e8801a08071cb018f4c81920800e950083b08010080139d123e708048080ae8b00a3208048,
  0x84f8e50001f880120800eed0107ac801e080006508000e9293ad9000e08040a90352cc803c0bf1a27000004804c2c4f8400c2080134901cb2880040802beb02c670801408019b1087148802a086f011000104800a85b4200032081d059000dac808a08007bb08007c9002679007889c968006006bde800e2080087100c42c80d20802615014af082660839c9b00004c8118080a3af00027c801a643ca0003a0466d400026af9780036040dec002208004a9013a28800208000e90159dc80820816a5f0000f0800e081c171000314808a08000fb080015b030c81004c0803067005778802008020650b56588034080a4ef005ac080069eeaac0014080e90b00022c80b408046cf00061480a202206001c208111970046dc817a30ed8801320800c310019ac81e601dc6800340800655004d1080c01c9890000808000ef02ce408046083a9ab00018c8008080ff7f0031c4808e076e480008080582b001b08805808001d3024df880141947200046,
  0x85ea9f000258800e14b634000a0bb248006e080023b00c82c802408011150097cc803001d5cc003408000610b4c6c801e01a5e0007808303050000f0802ca0d5780022080010708001af1513a5001a0801025043a20807e085efc100006480724316c000b8084eb9b0001b08228080018506018080e60802969001874801e55e99800041c6170036c50377800440b7bf0000408007eb003fd88006025d4c000e08011a10086e080120802f750106e4803601cbd0000a081497b00023480bc08002f5080065300a3c500b20800071a8606080200444a0026808032ed044f1081e0bec1d0003617ca2400423b12a0016a08471650002e48054083827300022c808a080006d42ac9080120bfc84000a028a28002608014211c273c827a083e6230002e88002080260b0c3dc480060537c8000a099174005018a6dc00ae0bbc48009445eeb003720800805056ea48012,
  0xa3954004249fc88000603154c0040666cfc00120d88e8006608020650017f480180971c4100000c800e0806caf0013d080760800f95004b3c8032625ca000480806b930150b0803a080000b1e47f4803cd38c54015e08077410039588034080006b073800805a08092bf007b6c82a8081432300013482680801a7b003d5c8176080139309adc0804c0800f17002fb8807a0e9444001221fcb0000a0801e8f04b864803e080470f002800809a080d46300026480aa080017525968880a808003f1019c7880600218a8007c0800aa90347d080120806a75000654800e08021e50200b0802e0803d6f000ce48078080010102a3b480260804ed1001768823a0801273002e6480a2025120000a0b4fb40036025b60001e0345b40060086194b00003c8084a5cb7c00440800821570bd4819255af90007608ddec000c063a8c01c808007370079448320c65d9400228956680030,
  0x80013d08003a9029de100be0b15c4004427b894003408006df0037d4806c08008f900c62480080813d050000dc801815efd4002e0807a93000780805a0801d3501f734800850f54c025c045bac0404345b0c030414bd340060084d4350000e4801e08192e50001988036080139d00dfa4802a7918680024180ab0003c080032b014d48800c056760001a080c1cd002a64801e080040708ca1080280800e9500c720801e08047fb0023c4800e18b7c8003c0847c8d0000b080b20818c4900083480020801c27001208811a1693fc001e904a780040688fc8002a759b1c00200ed7b4000a081db00014297b78007808885fb0000388030080655300b15880c07fe938000c080ae130001c083d00801bd700366082d89fa2d002160968b4000c0e27bc00240804adb00049c80ee080006b05ebd8800c38000035e2d1080260c3d8e10000048064080904300843c8050,
  0xb64c0c005a0800425015c4880080534980022088092300002480060805455000a98811408000a303bf708006080035f1b1b248044736b5c00640802ac50017dc83ce080264b00065880120805d170003ac800a08000fb1e4ce0801408002ab00539880043c8fd0000608000a70800151037a6500120800293ba1ec0800e0800757004054801c080688701b8dc803620e800007808009c700de90809c7e2fe80026086bc690000ac801810b604016808015cd002bf480160800c2f00132080968366dc0032086625700007081da082c96f00007483305c63440210085edc01fe03ce20001606db84002c0b3264000c03596c001c08285ad00009c80060802d6101bcc0801864c290001e08042f1006894803608010c102fb38800c02a87000745c2ad8001c084c6ab000030800c0820cc50009d8800c235380000c080a2310004f8804208059db011cc4802a392490006c08006a1094638802c,
  0x800c110d5ee4800a04fbf001fe08000fb08003fd0113650108080103d052e9c804a085c0050000b0805a08005c904c40c80180bcef400160800a630246c080145f75d801fc17ef2002240c825800580829011000768805c0803e1d0064f08030080163d003c10801e0801bd9114ea48016310a8800780a76e80078481f980068031978000608025cd007ea4808e052c5000120800427004ac4808a031b48002a17979c000c08143e100078c8038184f1c0018392a5c003cd0f76c001208005bf00ae10800c235df8002802509800f2091b5c00f60800443003b388078049c7801a401d38002880800fa1134410807e080089f30a8dc82520801ff30076d0802a2a718c00520804c0100af38806e25ffac002ab82808001c080189b02019080063d7d0c0072080a6bb0001808006080001720f874804808000b5a8fa5c810e01fba8001e,
  0x7e2ef8001e1039d40048210504001416a05c00e405a884018412033c005a028890002a0814395000ce4826a080067902881880687cd0680318450bd8019008370430007388042080001745135c800808026c9044524804208042070344f080220802e6f0034ec806e082f9930000d0800c08203b300039880ac08009773d08c080121b59f400320ac82800280816987001158800c080c953000150805062cad0000605886400040aa20b100000c8012199c6801560800dc701e6e4802608126f7000280810c08077b900bda886ce0887dab00006480180805dd70175dc80180291340064080010100f1d48048066fe4004a080009d1c078080900800829042a60802a0803661007fe4804609d080004e0813eef0002ac803608001e7052098801e04f4640026236b30013008070870008d08042ae801c00269d03400064080016f0d91b88050042448002a,
  0x700f803000513780024080017b00b7008054080806500d5d88056082c0ef00010c8054031cfc00060c065800400804ffd000cd8809c0811705000540801e963fe4000e124108000c080067939afd0819208010a501b62c807e08016070085f0800a08008275bec3c80861f75f000480fd900001202c944009402673c003608034f10037f8812808001990142a8805808006b900e98880180314280044080127d001bd08066083b09300043c804208005cf9454c080542eee9800a817edc8026acb9dd402aa080064d0ca260806643a76c007a0812143000760800a54fa44001856d06c00660800065023550829c080032903c068801008041f90178988008810c0800be671bbc003c3d01dc002613d69800deb36d64001c08000b3b02ee480360aac88001a08013c316fabc806c08006c54b9d54807e08000ef0ee640804c,
]

theorem S0 : RSFrame.seg 52999853000000 52999853998504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400514510000510500114514514114100514510414514514514410514114014454554155514555144014545555155554555155514505154115554555551554555555515545555555554555555555515555555555555554555555545545555555555555555555555555555555555154555555555555555555555515555545514554555555555555555155555555555555555555555555555555555555555555555555555515555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999852991808 0x0 D0 7594 = true := by decide +kernel

theorem F : RSFrame.finOK 52999853000000 52999854000000 52999853998504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400514510000510500114514514114100514510414514514514410514114014454554155514555144014545555155554555155514505154115554555551554555555515545555555554555555555515555555555555554555555545545555555555555555555555555555555555154555555555555555555555515555545514554555555555555555155555555555555555555555555555555555555555555555555555515555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999853 * 1000000 ≤ n → n < 52999854 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999853000000 52999852991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999853 <= b) (hhi : b < 52999854) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999853 52999854 RSData.cov b hb hlo hhi
