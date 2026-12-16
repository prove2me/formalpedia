-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065146
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:32:30.181644+00:00
-- url     : https://prove2.me/submissions/7e6eda66-2478-424f-bb69-90de823f3ef1

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065146. Every even n in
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
  0x80ad650002ac80187e4b2400200803e0f003a0c80300de5fc011a051d88000c2441000016033594006e0807fb5000628802e100063d024c84810418000172cc4dc81425ccd9000380216a000a00802fdb002fa0800c04fe48010408008f51a89c085fe0806e03014cc4804208024b50012c0808697d9ec0004080110505c19c8054a5b6f400060bec68000638d15c00924447d8000c0800af13d1b9080ba876ab40024412b14003c08002dd005a1c801e08011c5006ec0802e0801d41002db48002080032b08005fb007a61001614e7ac00260802501085b5880a210cff4005408a85ad0000ac805e080089b145ec08020791d80000a4f832400320854bb70002d880360805f0901f364802e0795c000ba0800b1b1b56ac802a08001c908002e3047c2900209f822800041adc30002a08042970204cc80020803cdf0007d880100802da900f198802c08002a101f9609634,
  0xce488002ea2546c00f6080002508000f1cf6fc1001e0801051424e2480200807a57000614802e461ef8001e0802a4f032124800608020ab010da08024020b98003c08000ad080013d1c99e1011a01cac4010a169d68007e08023270219ac816e08890270001408004080184901189880240818467001d108054569ec8001e08298c0008c26d2c007007721400e003cdc4000408050450061a480140800c6d00cf7480760801a4d006540804e0803ec903957c800608031910057d880180800ffd0c2f5880361efbac006c01efb4003c0803ee7025b0c802609adf19000020805208002830288fc802c08056d50128b4800a05ff10007e0bd02400ea247080009c08001eb42d7b8825a27353c04c00807321006894809040872c00c80803bb70005548006386908003612b414001c031254001808007c3004c5c800e08054370012b8804c08021e5000990800ece5dcc004c,
  0x47fc8000a08001cf0718d480381c0d3c00280805d310003cc805a08007cd05eda08006080e525002cc480fc08012b3004cbc802a0804f6301c338802c08010f3005090804c0800c0b27b238806c081ba01000a8080620801b370078dc80040808747000e348050080006d031fdcc00a08001af051000807208018710028d480860bc2d000a016fef000d4080b9a100aec880b26956c40030163bcc02e402d7e4003c080079f582604801c0800f954c1dfc803208058a3000d78802806e3280014081da3b0000b0808e0801d5d05913c8068067de403a6457548008408013670dc9b0800861e4c000469cd6a4001467ac54007c48bb4400262bd3d800340801273142560801e080059f02e4ac8002080a0990005e0801808038d7000430800ccb26b8003608001251f5934807c06759c0056521a080046032bbc05425a7c88000c087a52500002080302eacc0015c,
  0x8008db00aadc80860800d69009a90807e080279500c6d4800c080bc030012c4804635763000805700d0000c08000c508003a906b58900461d985c02f47d4f6c011408015410f9d8c80440814fe700074c801e0808f830032f8805a1ff7cc001608175a30000a883e408011e748d9b0804a080033d00a2148030043624002a08085a3005338803a01fd94000c08011a700b19c80080802195013244802e0803f410005108086a015ac0042080006703da208036063544000c08003c7003acc804213eb3800180941c80010080349d0018d88068657e18003c25cf400012080a795000a84802a08032cb0034e88006045b8c0016080028d0083d0816e038034001a0fef8000f633700c03ae0807217000f98800a08002d7080043f009d5d006008001d30998648074080071f0dc3f4802e08001a500c8a0800c078d08001a0800e0900139480663528e803cc08016db150530800a029f94001a,
  0x824ffd0001bc8036081284d003420863056f4c000060802a6b08ba94803c08863c90000fc802a0803ca7002418802c08038d5006bf080608309500154080065b57d488801808002819922688026080595d0005748046c9c72000380800f17004a5080062a80fc001e7daa88009c0807f39000410806601ca14012c080366d0211ac80660804ed7004fc0804c15448800da083cc1d000094800c645d8400300800b15005584806a025458009c0800241080028301a6d10086027884046008016f700f90c803c0800097080014b01a3f5001a0800ce50081888058080296500604880180d16880020080236b000c38807e08000fb02c1dc800a08003a10770888002080037700969480304ffa2400580c822c03981049fc0010b4a5840006080163d0034f8801e08363370000b480440affcc00361a4b3800160800125080026905f9950042085177b000078806e09d454008aa9dd3800d60801a8701860c8030,
  0x32c58003c1220a0005c22d168008e086a56b000024801e0800bc300dcb08008040580003c080c17b000e988012046ba4001c08005cf00e28c8038646ed4001c0bfd84005a08031db065df0806016bc30007408d6c3900003880460800e751943ac802c26a1640042080d2fd0064c0801c049fc8000219f6640096803ed800a00473b8046e0800a39c8d7a484be0829909000d40801208006831eab2c801e0800755002c60800a08000ef01b60c802c02534c006008065c500071c806c463bac000602e6900010100000d3a20f08008080119b0104e080360891ead0000f480302b6894000a8bfec00008080299b0024b080a2082301b000dac808208000890800313096169001eaae3bc000c080a27d00e154802408299650004bc801e0f4890004a082d86f0005bc808e1058a0001a080094900233c808a081b217000cc880d608031c300971480c8d55d4c00e8,
  0x800617178554800c084005d00036c80420801b2f005ad8802c02411000480e87e0000a3e9c4c005a0800f5b02ae8880322b83a4002e03c258001e0800029233994800e08002d708007bb0068c100f4019ab8004a08082cf002f24810c0801931032064808a08005510050b8817661173400dc1b254405a0082004d0014f480260801faf029e788004038160002c080139f024fe880180800b8d067d78805208005b384366c80a402b4cc001630ffc0000c558a3800200801297000f68803c097439d00001080c604a674000c03f92c000a083cf67000048802648124c0066082ae470008e080c40800d2b0018d8800c0804223004080800808034630018b081a2080189b0b7edc850c0800281006644803c294d0c000c0803f670044bc80643c3054003e08006fd0145c0806a068574003e080d9730013708034080c1e7009558801a69f76c00be6f5a1801b805f8e80028,
  0x800137039720800c0259c8007408010c9003ca08034080001f423cd88012082d1ff000384801801a994006208009f708a6a08082080341b00165c802402199c000c3d8bdc002a083ce5f000048837a06100c00e22290b00006080016f012204800623b428001e08016bd000ce48030081e3b5000c3c801408185690007f4814a39bbc000e858a2500008065aa000a01a74e0018c08051cb0367c88026090c5c00660817b7f0001f0802408007cf004cb88028081dc89000078801e27a3bc006c057b64001e08002dd9378788140080f0d9002258800408017d5188a00801a0800aa90016cc8016080109d00b220800e06413c001208003cb833120802a080102537b97480760803085017ee0859c080050b003c9880c0080348104ab28807608014e304916480b00802c6900f13480060814705002cb08036104ddc0010080236b00774c803c0808fb7000f3c804a5689280024648bb00046,
  0x80156501e02c80b2080006b08000890374110036080035b027954800e623c780018a3e7e8000c080028d0b4d40803608193ff00034c8024080f6050004fc80b828bd4400240810391000bdc805403b79c00d208001c106157885cc2259b000600800301009bb08022a5924c005a080161900f9188020082665d000088802e080280700c1d480080816d350003a48040082925d000174803e08001bb080030505e5510132084af95000064807c0801f5100207c8050109cc4013610002cf0428b8800607a4cc000808096d100041c806002a5a400106dfc2c000c08780d300008480e40801b230ae6b4800209f429f000008808232fed40050080028dd2245c80f00b35340048081c9f9000afc805e08000c7080025905a9190048080085f02ec98809834908800a20805399001dbc807e0802029004c1881fe0804c7f00f8fc846e0809355000ce080a8080762d018370800c033e98000402a330001eb51d9c00d2c556500018,
  0x8003fd00f80480180836ac000c0800a971d4624804e080056500cbd080ae361be403aa0800b230068608108130690040e080619302203c8030689fd4000408345f5000054805a08030fb0126488012081ada300087c80320857e87000250804c080d06f0042d8805a086eec0018118cd40008dc23dc004e100002b253b28807e040e14004c0800e27059c7c80688cdfa4002210d5800096056514004208092750007b0804216407c0026082425d000b00804608091db0012e4839256bf700046a4ff640008080005308000950c405503220383700026086b6e700008c800acf1c50001808001a508a720809e137e4c007047652c003808017d50025e4805e082b01f0003d880240801c99019050804a062f3c004e080413f004220802e0800dd50a47b4800e080d369003c0880ac1071f0008a01d694002a080246700b8088068100003b43ef28825008000473962288002,
  0x73058003c081da4d000080811801fb9001200806f4d005eb082ee08013d91fd0c483380802c7700758c801846078c00100801ba7001c14800e080329f04d33880280801fbb00202880963493d400180571bc0024080007f08000b389510500060b7b2800140b7fb00012a39da4005208025d906de18800e07708c00180800071036034806c08003051041f4800a072e70003c08003e547d2b8803c080022d00fb408086ab11ec00780802e3907ecdc80b8170ab4003e0800ad9240298c0220805c1d002a0c8080d783b402aa080007107a34080327e586c019e06bf6003ba0807baf006334801c0805b4b000834801e08000b3080011b0ad3b9000c08007c90653a0802612ef6c0016029c8800260340e4008208009d91ef52880320807f3d0001cc807c76e30c001808011c502cb2c80320800281005a58801008008dbb977c88042025ddc005c06a454005a08002870161688052,
  0x801391045a6080b20800b03004d048146905e9004b00801bf700275080040802ed300cb8880186e16d8000c021f00003008012af140220805a08004bd0d3674806c07a9040008107c0c0006039fe8002e08000f1026124806e08002230a6cc0808a0b2ed4000408046810017048038040fcc003c080043f019954803c2350c40022080f341001b0080600800185080060d0174c100a4050098003008000c7080029303a3b900940800925262ad08138080004f20670081440800737131f5884d401fb300192038c1c0042776358003201d2c400060802bfd003e388024080c59b000410805e0818587000aa4802c08053410002cc80180800e9b114f1c80280431c40006085e90002c08045bb013a98801208159c1000f64805e48a4e8000608016d300335481d608006c556086080b2080028d005a248002080107b002788800a08000c170fa9480720802c93003a8080240800af30590888008965a680018,
  0x811f39002dc0804222b4a4005012395c0006080249b03aaf0806a524d24006208008db001ef8808e073e9c0072080035b0061c8801e7d74d4002608000c5062ef08016080094f0fc114809003f03c008c01d08c01621b9e38003408512b30001208008045070003a56c99400300d1f7c00480800409029f048066351720006074d120002403dc380030080a5dd000318803c0800a390444c0802408026dd0026b880180803d0d00a0f881140985e0019428eff80222088682700007480b4047b2401140807439014404806a7066b0006608017b300144c8008080c3b50011bc809408003cb01ffd480566e0020004c080009505ee48801801a14800560b516c00181da37401b6082e1db00071081ec0865d0d0002188022c4aa0c00020802605020f30800408274f1000108807e12e184001ec24cf000ae024d5c001a,
  0x871ed90000cc80140801b4100496c802e0802b7b0013b0804a0812b3f0005a480188f4e3c002809bbd4000e08b6c9300008080100801e4900fea08108080202d04b210800c042d680024080187d0080708084057e880062082a71b00067c81e0327d64012606479804d40801af301c570806c0815c7d000ff8802208009eb011fdc80380801837000dc4800c08002590800313011225008e080058f003a508012081133b00012c80fe43b190004608024c5008274800801a78c00580a1d9c005a035f70000e082e6910001ac8028080317300fef4801e0800c2503d57880120801c8d00f93c802a023f7000360f4fa4007808110c5002d5480600801c730fa9148008023e64004c080144d07302c812c082d697000714802406006c003c16cd04012608003f10054a8803608080bd00e244835c0292cc026408023e300a8c481aa081b3850000c8804e02868400a60800641323e20801e09019ff0000548012,
  0x5f86e400ee0800e0902e7a08038080649f002bd080540806803009758800659c71c00240827c790001948102095cf000a249b17c018a039ca80056080556f01bb44805e0dc2900036019fa40056082fd89000088805208013570166d4831a01c940031e0800871001db4804c0801475002a8480200800647002b0c803c09b283100001480580800d8b00672c807a0806703001450803ca1dda80016080592100027c800c2409cc004e57a51800204b4348000a08099cb00258c8012041f400038068f90005e05f6ac00380dbb44005e0802bf9003af8808a08b086900003c811a080012577cee0809208007cd008254827c499e640396080023300a2e8801250a8fc000408002f508006d900a825006222200800582da1b80014080748d002170822e08db8bf00001c800a08002dd08003290241e1002008035d501b9e0802808013df0e2590804e174744005408071c30059f4800c,
  0x92f1a300000c80b6216a18002e080022300b34c803e10db70001c0b1468003c08000c764b5408062462dcc000a08023bf00ab788036080042d00de84803cbafa8c006012b61c00200800257015cd480040801c99000b1c804e106fe0000c08009850164e8809210ab1c01d8080ebab004f14803c08100c00248c8e54001a082091b000100800608906fb00010480ea076ee0009406d548028a5c9e540076080009d08003290424c9002a0800d2b00948c801a027310008808013d904ffe08008033010001c20ef68003c0ccf60003e546554007803ef9c010c08266a500021c800e0a360000940801a05026a78800c0800fe9002340805008001b10e3fe080040802803008268802aa5189c04582e1f14006a0da940004208003c7025974801e080681700fa80800e0800ae5049bac8036080096b0178e880ac08003011cbea080140800fbb04cc58801e,
  0x3e8f40004080285d00dbe48002093ec0002201b2dc00243e03f4002408080d70039e48020023aec0030080013914341c80d6067fe0005008003b93f1d00801c08028bd0ca728801e74f22c039883a3dc034017cd24008a0801d9f015318801a0800727018064800a0800233277c80803c04f4b80060080006b08000c52e546900d8080006728ba68803e4772a4006606be1000580800acf020ca0803e4fc4bc000408002a1080040900a4f500240800b8959df3c80bc0241f4000c97a06c001008036e9011f948086026828001e1af224000602d05000a80800241007280800c20b5e8004e080109d00e53c802e180001d2b7610801a08006411802cc8082080050300421880200f36c80066080011b0455b485c214c2f80048083cbdd000078800e08000e3029654804208018710109288064080016700f2d081b2100264005405b4ec005e043cf8005a,
  0x802d1f00aa2c80060800ffb000ed8804e5a450400fc4afc2c008a0809283001a5082f80800da30039c080200803b81000500801c0800d8501249880143c6da0000a33e21400420801af3003a38810a082a9f70001f4800a08017b9002b20803c0a183800a40800ae50c5c20803a0e5e9c01b802e154017a03234801fe11ceac000c2772bc000a029b20000cbd5d4800780417d8003063dba8001a6a260400367f5ce8003408009a306e790807209a404002a08000b501aa1880140800097080010101eb91044a62144c000408d9081000054802a08014d50a43a080121efd8c004298b6c8000e75fb2400520923ee70000188006080003d2e0d4c808004d88400be0829f6900015080c0085c1af0000f083ea08038410714cc8032080269f049df8807808077b30115b8801c01b9900026080109101b3ec800a08003a908006830073b1002c0802f110023a88006,
  0x806ddb0119ac802608009430cfa58803405754000060803b1b069d2c8042080077908007bb0033310018080586f00a38080060801a2d0f315c80180800dd3396414800208058c70008c0802a0804c0101743480065f9a200018076ab000280800d2d63c7e08030080030500b400804e08015430566648014082737f000cd4803c060b3c009008005950800737004ab5010048f12c01140801f8500ab9c8302080061f20562881f005386801d411db1001ee0c005bb00000480421038700004084635b000048802408108af0006c08006080230900831c801a080c989002300800c035ac8004e08009c700f334805e08004cd05739080080800101021c8080a808ab323000050801808000df011000802e01ae14003027addc00420802db305ea40807808023c501539080140d27b80094532980010a0800b2902b36c80905db92c038e6a8b70002002d79000c40da688006e08038d5025b5c803a5dac08001a,
  0x8001370246848054097fa85000024802c0800f5b0920248006051dd00004343038002a91da3c00541a247c0002086bf2700002880220f593400260801471077dc880e2080247f0017dc804a01b40000160800907013bfc8018080496d0005f480b60caeb8001c1eba000020020440001e080223100152c805e0800f310095b8801ed73db400a408006bb0096a4800a0439b002fc168ec801426cdbfc01521bee90010e01fb0401b03be45c01ae08066470060788050080219702333880100262c8001474ad10002808000f11c02008008197050000ad625dc00920800d210986a8807c072fc0001e08067130145ec8014083b7f700046c802a031ee8000c079010004622a064002a08097cd000270806c0b8368005a080d64300081c844c26ff5405d008007ed009d94803a080119b01e2288054ca1af0001e,
  0x83b455000190804e02cddc004cc41424001201b1c8007a0321dc004c2a141c007a08024d901e2688010085d5800380ad2e800b23e3d54007e0802cdb007848805a080100347cc04816e0d849805be081320b00015c803012db3c002008006a10056bc803608002e72f3090803c080229100a2c8804859efe8002a78c23c003a0806df7013ce0803208df2c002808012b90515f4803008004bd22de44807a0802e25000e38801e04b44c0018082451b00019c8030a44dac00a808523b70000dc802808190f7000564805c5efbac000613f8c8001e08249fb000a84803408000ef080014b2dc06d00182848ec0026080312700744880580800071080011b0748390012080122b044e2c80aa763ca000ac05da9800621099ac0484533d6c010a080109d0021e8841223af24003e0379780006080108700526c80341d8b9c00020800db7002930800a,
  0xba0ac8006201b224008e08000a70e074880b008006fb0998488052084842500003c801409d4a40018080121d3a48f4803c0805a0d00b09c802202c280017c080aaab0003c885f40aa7200264081ce7f0000e880e408038cf00bb10801208007cd001e8c80167e83400026080648d002d8c80044a4144001208009f5002838805602630c0004081978700230480080802a73036a9c80460800b110070f8801e08000df8698a480120818f6d000a68801e23a75c001a0823099000808802208658db00006c800cb31a8c002a0800d13083c88807e035184000c02b23c00a808251090002648278a4d79c00820803cb5003a20802c0802719002ea8802e52f404007808d1bc00300650dc0002033b08003c0803821013ba080b402a9680012020a0402142157b4017c889ce4008405a46c017e08277f7000b70801a0dd504005e080e07b001b008038,
  0x7db5c007e08000a710f950801241d33c00140803d0300f5a48010080401b00f1bc8006080036d03cac8806297e1b4001608024cb0055c88078021408008c01b760046023d2a0001408043f90044488022140a9c010492b424003a18c228000c08000a3017d6080500800bdd0016c0801e0803f370092ec80a8080378d0004f4800c043c040076080197900699080200800115073c708040081f2cb000090801808004a323e8c080200805a9d006100807c035aa8001a700a9c00580806ff70002dc806c0277a400029ba0680010080056515ac0880480520f8005ca80ee006d60834705000054800208034f1026fb0804609c2b2f00000c806ec7c2b8002808020ff0904c880cc200fa0000c08000c568f808807a080bb97000214802a0800199040180804208046cf00125c80540800aa9004544801c08004eb018714802401e624005a081849f000c60803c3ac5d80018,
  0x803b2100135481b608002d703ac18813c0800ed50028b080180802f4d0044a08012080128f16a10c806e080ffa7004ba0802a08018df001f0c808e08000531c26f0801e0359f4001e961c680068080acbd0050d880166e733c000e0807c19002020803a02c9dc02b80cb69401ee080011b00d5e0805a090454003008004eb00682480760c87600018160650000809c220012637c4d400100800bdd01b06c806208001d35bf690806604ff4c009a0805a2900b1f08092080015b021dcc802808023270265d4807a080044929859881420926c40012763aa00008080326b06c0708034085862b0001f8802014ffd800ea2272cc00fcb2744c05d601cf10001208091c900ea6480820802717003b58801e08f6ac0006c1ca4000660310ec000e0800b0321587880cc100000b080002f4cf24100548c259800763a5cb400365631c00030080059960a920802a,
  0x802405002db88004023a300014081cc4f000148801c080018d07adf0801e01fa0400020801e2b0488b0807008357ad0003f08060199a1000020b2004002e0801a2d0b89b0802a59dbac000208501bf000308807e0f543401e60fe77002100283f00030124f30002808008e11708e080860819a3f0000a480100802897032514801e080157f014b68803c080065318bdc0803e0808587001264802e0830b9f0001f883061399ec000801a7340078080062b22c7848034080391d001c4480321d8ff0001c035d180002083f7010002b4802a18418000fa08004930937a480900c057c000c1ea9ec003e76b5a800161b31140204080017f080026b024a2d026a08003370065d0814a0849e5900035480245d98040014183f64001808000b308002f50cdf1d003c0803f7d0003dc8006ca94680006094cdf700001480300b9bdc00400800a5707cb9c807a03deb801c2,
  0x928a70005a01ef0c000208000d3ce7f5880540801e2500adb0815406feb800de08012c1012174803608001cd080024b02c76100185c9d9000b008008f50035b0800a0801183003c0c824802b334001e080079d0168b0800c0802665025af8801c0804ce10008a0803c66f4f80074323c8000360801e49001814803408003c7036b64801408018b90150a4804808018d9045c8c81500b59040246349928000411b44000080802e970381b080e8082411f00066080080800a31b532d0805208052a501142480ba08000d307a418802c0a66600022087aaf500009c80c8037e940028080da5d0044f4801e0ae90000421b0804004208006790091c881561eb3dc00600800551148cec80f2d5ca28001e05e45c00be0808ff9000a5080085466a0000c0801e4f0fe21881b60802db500264483d008021130b6c7c802408007e1006234800e1d13280030873008000a0a1283300000c8056,
  0x2780dc000802c0740064083eda3000294802a29a750002a081a8e100051c804e0284400026488e4c001c080051b00d71c803c0280a40090455cac05e40803ec500337c80161f089000440800083041de8802a0801e6d0007ac803c084cb1900005c80b25db808003208174b500010480340ef724002408002f508008f5005f4d005476395c005608006410134b08082080017b080062b01545d0282080002b074478800c0ccc3000120801537005ba48008080b61b0002fc802e0800025060a20803c08008bf0029e8804408000d305b160803c2d13a8004c75ddd0003e01f7d40018080244103418c806c081d6ed0000a4804e08011d701013080721a94a40042080496300075884cc080067f8de790801412e2a80054082b693000160801608006110072fc803c1f2a14006c0ef3ac0012b46540006e132f7c0004085d08f00009c808c093036d00002c80060801c090509388034,
  0x802d1d00396080c6d0257c00380805ed9000584804c08000b3a59dd480268d1b8003fa082f3030009248032156e18006c08003550075b080220805435027ad480ce0835ac70000b0830608053f300077c8172080144d253080800208b0c210000c4802273270800380831f4f000608802208fff4000608073810034988018806ec800921111cc0060027fec0034081ab3300063c800c0813751002de4809c06e6f4000e08019c7000a1080100810ccd0000f0801e080174100666c8050080189d001cfc802a1281400070a93320003c36a578002408028d9018ba080120802ddf08088c80de080033b05d840821e0c0851d00000481840800d8500d5fc806e08001cf0316a081260807a1100389c801c08009f700216c80080800833071d04808208000e308000e91441c90078081b56900016880d22cb26c0068080060787b08c81e40800c2f22b1ec802425afc4002c4458140078022094009c08002cf39b1d4801c,
  0x10ee70005009d384f000010803c24fcf8001e0812bc007008005fb011274806e08004cd018c40805403a85800dccd332002de3f76dc001692aa68003c080008310d8808012080050b08e1dc800e0802077000bc08042081a96b0014d48024a9cc04004602bd28003803dbf8000402ed70003858000029e0ae8c028423330003e0800623003f14803a0808b570003c08026080319100101c80a2c47ed0003c5ff8e8022603384c00aa0800871001c488316050eec000c0848f400300800f4d1e7a94802c0867321000034800a0801511102c48808c080474d044b708364027be80044080020b01b3a08004080009d19f99880325f2a3c0022080c92f0033f0803208cb4c000602d380000426f0580014116f50002408001cf00a5388036082db40046074c100018080624b007b608014080341b00087880949417900018,
  0x8193df000134806097868c002a1979a8000c01cfa0004e15049c000c02c22400180802e850030a4804017786400062d2910000212131c00280f9dbc000e085d7db000100807c080206908ad08801e0344340038a2a714006a6f15a800e438d5400138080015122a1f08134084411900003882a42f6ee000aa08641400a8086047500004c804c084a3890000e483ea08c190000808060bf000380800c0829ac1000d48803c080079f00e5108018080729b005ec080300800ed10093a0800a0431f400140800ffb02ad9c800601ec28000c080042506c200804608000490379748030095136f00000c8024080b1070018fc80240800c77032fdc805c4f882c00760800115034da0817408004d50123a8837a08096a10002a480a606e8f8002a080015b0ae3e48014082bc2b000244803005119c000a080164f121608801401e3a00024805b980004,
  0x80127d0430d48048025a940008024154005e092d50b00003080080802f4b00064080fc080163906c9e8825e080028102c2e4816808763bb00002c818c080026b08006fd00c41d000631ab28007808003f10ddf6880220f3e4c004e080465d01c2d88044039bc000480b0ab0002e04f35c001e0800d8b392a4880600800c8348838880780800059080045d0c7519013408050530051808030080160f0037a0804813ea100084028a18000408008bd230e808024c6b778007408043b500785080ac080055705f298800202aacc006008003ad0aae9c8016080002f97b1088012068b8c006e0801ec108e418801c0803f0b001110803e0800ffd053e1c8112082151700015082b8080016f04ca40836806e470001e0800989d43bfc804e1a9e88002208007cf34b2c480120a70100098080acd9002180805a0815205000404803c08008bf0464b4810208091030001f0803c130bf8005a0801f9900538c800a024c300002,
  0x801a1705fa3880a80800161080028d01e9390252119044002819fd640068082c6b70001e48016080005308000e9701689002a378dec001a35c77000b8080002b6aae80806c79ab0800120810639002e44802a080149933801080120803ba5000bc4801a647c0800285f46d80030080792b0115c8800604316400140c2974000a3b6160004208024fb00af2c803007148400480f603c002c306c8c005222c590000c1510c800dab109f400cc080cfd1000274863003eb1c0042080bfb9000d2880240816e430000a08046080046370f22481c2080201b0022b08020080038b0123b080240802a89011408806a0a25f9500000c80060805245008778808614000c00182ee944004c15531c000e0790a8000a04f134001e4a58d8009808007cd6a4528804008013eb098b088024246f3000bc32bfe800246c85100018528ec0000a,
  0x81a25100171c8018080161b17877c80380800449047c6c813e08182b1001ac881f21a1b84001c185d9c00060801bbf00fed0802c080619300d4d88006080120d002014800410d8d40018080007f114dbc806c15dca400a40801091023c0c80d80803373001e8c80520800d872f50e0801a08001850327148054080363b06622c800a08020ab0008d0801ea5c93c0006080010f9466388006080026b0642b4803c080105100858c8068080e7c50053248090db118c047408011591a134c810605fe800294080005909ac08801a0800c0700274c80124e7600007c6c7548001e0c1014003c0800d4f022be48030080cab50010a4802a023160000c1116a8000807c598002a08b624007c08000b302c10c80fc08001a503fffc803c065e14001408039b300ac1c8022080cac9002bb0804408005db0041a880480811b2d0002988018219e4800840800043080028304330100160800dd301efcc811618008804f8,
  0xd6b5400062100b04001208dda1f000028800c08004490282408096083b78300010c80160801bf70073f880300c961800b607f16c000408007d3003abc814401c3bc004220ad08000e3a1e5400060801b47057b60800c0809ded0005c8800c2397d0002808002a502a420805c08001990800511008fc900181142a800884788780008b443d800be357da4002608113b700055081a408001df03e3788492080013d080016102948d0160099c20d00002480843f975c0024059cf40008084462700032c8034112c2c0048027e1c001a080d6bd000f3880ba0848bb300047c80107f0224003c16191c004e0805c2900237080c208117c00520be4b8000808058b50237c8803408017f500abf0800608018130681b4803e080033b00443880820fdb5400b40805cc90040a481a408005510100ec80020800f1700be7080180800f95001de0805a08f45c037208011f5329d08818a,
  0x15080000280800ae50047708032080caed005d8c806a08003590870788032080014b34943c806408001d308004a301eb7d00020800d8b0013b88052025dc40032080083f0037c08172080133700153c806e080041b01d18082ca9dbf8c03f60800c7308f500802e0800b2d037cec8074075f7c001c037644001237dca00048080025708002b301d431001208041b7003c3c801202eb78001e080277f02d68480180b25e40014080955d000764807e08031190010a88024ca5f10004c724908003e03d604004208011e70178d880ca08006a1008f348036081907b000a08803052d0e8004204bbac016a128720000a022d1c0066080001d08002e30d5781003e6177940096080073700d2e8802208021fb023cf4804891e90c008a06d410012843ea600586cace24007843eb04002009601400520204c0001a087f41b00016c801008002a1028f5c80504770bc0046,
  0x80249b00de9080180801849001140804e08025cf02268c800e0267f8000a080134f0919a4805a2b8fc0002cbc28f8008408003cbcb8d608474080013909fad880a208021a1002c3c81fe080631d0037e88142080946300023480120800d031b6e7080e4073fc80018080051b018d38806c02d0c0001e1a7a140074080014b0298cc8052081e43100007880620881469000124801601c6380026080013308001a500fca500060800373073ed0802808006830d602080300800b03630180807a15bb64005802aeac00480800f590033e480260a1000001c1901b8001808033ad0008288014066d10002e080524b01aff480780811ed9000834808c4577d40528028654041a08011c300719880280800fbb069078800c0800907019c20801a199ba4001008031ff00246c801e034b900018035ee0001408002c51b2d288016080170f0142448036a760a000380800c0b0176b08016080028701f8cc8002,
  0x8085a9002ff480087c5fa40034080634100510c80300823c2d000264803e0802c2f045730805a080c109000be480180801d71007ccc801e0e4f50001e857b4c000606de0800064f59d4003a175d5801c20801ab9018fcc81e2080078d09a4c083d602de04003e08163810004a880060800fa70a87b480820c0468004a235394011e08007730053e8808a0eca0c005634934800ba1ce92c004608001df08004090125e90020676c5800463c00cc00302376fc000208009432ad858811a08125b9001a8480c4080286700cf6c8008080062b03bbcc8070409d7c011a03058801be0801609024cdc80400c831c000801b47c00be0e11e0008408002bd006228800608340c003e0319700090083818900007080c625dbac02b0080230304239c80c074d0fc0020133e64001806550c00420647b00126080c3ef0033d4800a,
  0x824ef9000314802893c75c000e0cf098002a0800d850057bc809a0802795002cd08024080332b040b78805c6c365000348d1de8001a099aac002a08006a1007720800608212db0000f480180bafbc0042081a1cd000260806a4e4e9c00500675dc00420800283083f1880cc08031d5000d10855003915000921a82a4000c2e021400065a339800a2080194509b92481200477a40010038dcc00120352e000f0080fe030006c080303d13a0008401efd8000608017bf00336c80480800ed1004efc803e03d4c0001e08001f301262c80de080838f000e088006080010f031f9c800408005fb0026c48018080031d00ecdc804a0805e75000350802808019930de420801a08002230865348040afa304007e01c1700372080c8dd000d5c8480080539f0043ec80bc080065b00436c803608001bb08002bd01ad9900ae10e4ac0040083421d000084806c06bc4c0018,
  0x8002d7056904809e0801a110138a082588e26700124640e180006226cbc0030569b8c000c2459dc00a20813969000120800208000f10264048054178db4000a08a420007a080dc9900337c812a0802bfd00238881be081390d0038fc8006080206300073081c00801a350251d080ec080043f029b288042080f6ad00071c81980807c370005748040033ccc007a01fa50007c227c5800061287cc016e0811cb90040b0804a97af24001ea536a000220809cc1001f44802008001a5100ff4c02835d5040012081b13d001db880c8082060b001138805e0b220c016e85f0800048080289f0d02f08032a0420401a2080642b00a3c8839008012cd001d888002080019104651c80340807e0100057c80c20802947047e8880340867de10000f0801408005c90ac288808408c2b750000208052038afc00180414b40048080013914526c80c60801727003c308038080049d0038c0801e,
  0x8084650022a080ea0589fc001008003c7052aac800c084d38900003c80020807f3d000850802a0222c4000603b65000120802a1d000a94805a287278000c080006508000a307dc81001e080cce5003e6c801e080010708e50880341f97a000848070d80342080b59900b8bc81140804e170005c4811408000a30472d482a0080405d02420480ba0803631015b10806608007eb04c2fc80682bcfe400a8080ba170005d48012080def5000500803c08023f30760e8805808000fb028cc8801409276f7000010805a05d464005e08010b103d8c0802051f800003a2aeb5c005608005adafc7e0800c44b9e8005409dd20007608040b705435480a208002b351de30813a6e983c01e6c65ad00060248e7000460822f0900012c822a081ec5f000130813c08003c7009948804a080cf7d0034048012b46e60001c08012df2035c8802a080011905d54c80122fbc500030088c3dd00003080020803b030038a480b8,
  0x8017cb00cb58801e6f720c000808164f50001cc8012080f2f9000158800c0d86d0003a0809f37006d8c80560867f7b000110806c4bc29801320800e713db02c856e080933b000678802a0801b7f01773c80b4babae400ae08006c5016ec08030174ae0003e3e5a5c001e05f3a8002e080016717163c802c1c7264000608011ef024a188016022c5c00a808002770066e4805c36f64400460568f8001456c38001980801f75020210802223559c0062080906d00a238801208003c700cddc806403357c00b633bb30001c080029509b4d8808408439ab000330808004d350002a02bf1c002a053f08004c483870001e080015104a22c8642bcfe50004208006f106e16c803c08020470989ac803e08006ad00aca8801c0800185c957008036080236b04278c801404274c008a080050ba2c6c880040576f002e82b57800014033698003c,
  0x800af3003378801a0806601001fcc804608088cf00025880180a54f8004e0952a9b000024801408092b9007aa4803c689d5c00280804bb5034a4c803c20af0c00780801ec5039bf4805c08235b100061c8030080058f0b9fbc802408026c900b51c800c08001a301363c801e080037300767080360825f7500077c804007d34c00320800727240d0080543040e8000a0370ec001e127038007a0804d2f0257b4801c080045d02784c84ce0803347065dc082220f117c007821fdec00780800943026004801a05790800d8105838004808010250f9cf88024080161b012a6080100800c412fd5408008081b1c3000110802a080202700dde4801808876d300012480de048a30000a0801e0b0008348020025a5c00880800ec30045e4800e0800d2b007d90800c03b9c800600800b5d00d7c8801808031ed001f58802e0800191040efc802c10a864001257835000a80583400036ae60a401de,
  0x80060d04df58800e0801c55006fec80100800fd9340f44801408222830000dc8082304bc0008c080003504611881560804dfb00799485d0080931f00026c817a8ed588004c0800a13263d908012d71bac0012a381f8003202e234004601d62800620801f7b0ba51480181b98a4001c0801cf903744c80126ac698001e10877400b0040f64003a080036d071358801a080dbcd00013481000815cf1000264801a08001b11103f0807c0802291000c78803008008151a4108803e08489c000408363d30000e4800c080ec1b0001a4803c0801d3f004614802a80b590000608010690096fc803e08170d50000c8823824cc4804ee080940900512c80900806949000464805e4e762000540b5f9800141e4f70001c080443b000708800c0803119020f40807e0671dc0048674c4c004e08003b90815b8801e080157d00ec948020100002955648c80700800f4751f534801402cb540016,
  0x8004fd187538871a1f972c0010080704f0043a4801a08062a500e5f080248cacf8001c080a5c50038d0801808592c10002a08006080c365002844801a0800acf0c00a08024b3d238005208016cf00312c809c58dfc4000c0801a2d000bf48020238e4c00763c589800082bfad8002e08005110042248006b0ff4000c0083460d0000c08014185ca8002e021a2c0072080263f0d13e8800808219a10000c8800c125cb0006a01b9e4004244c68800540838aa70001508252032b5c01fe5b251003540c05e8001e0836e990001d480240a5fb4003208000f15bbd0080a0045240007a08081590005748048080aa710033ac801808024fb00200c8072080009d016c7880123df93c00700813391002c1c80420806a07001560800c04db98002c080460301e950801e0802c170006648018083044300016c802a0800a5703bbf080280819cc90014a08014080c7570024688028,
  0x801871000a648072085547700013080100800a8102dc30801436b16800122d1a9c00520800b23209400803008100970001208122d6399c024a53f898001a790234003403c09c005c5873240036027958008408000df080044501ae01008a080425500368c809c080033502b10c80dc8915f4006ca5618c0002084853b00016080f43552d80048096d980020084171f0000f8803a17e9a4003c0ef5ec00980a7aa4000c055174001208008e1015e3081d8080040f0b9160828a01a594005e08057d3001650802a02b5fc0188080089bb89a6c809608010c1003a0081c0171d800020080336b0537408046080775f00140480260802077000898805a6700840040080023309e544801816e384001854e3c40050081c5dd00089c800608036cd005df8809a3c0d7400260809d9f0007a88004080571f00042080183218700068088603f0000208084,
  0x76b4800aa125fe4003c08023090094cc800608005510072b08022080045d004c5c80260805dc7000400806a0811b3700060c80d2412ea8029608015f700508c80c00800955001a8482881f43d4017e08002a1119f10809c08073e50008288056053c0c001c08001c100f96c804408000bf08003d101c4e5000a03ee68006208009fd03a4fc8046082a9e90000d8801e08bff150000548006cf438000300506a0001e0650ac00569d5ad800720800b89011adc804208001390bd070801e105b2c001606c5e8013802182800980e86a80006772b4400fa2e0c9800260d1f8c01380a74a400a8652fcc0010244f4400060a45b000c018ba9005d80805281001f60800a080139300aee480026b56e8000a154014005c02d89c0070130e54000e08003b9217a8081ea0801d7b009b94800608024df00576080545e0c980002,
  0x564ac002e079428027e0514ac00400803a310214a4801e08008bda77ae08008080016700ee70801808003fb005c60804c08021c10355988138091cc8033603a6bc028431f00c00160968e800140801051001130801e0802f7d01796c8036088da8000a0a3d82900000c800808016af1519e480302c0e84001c08f25b1000024800208018c71975a8809023c7f8001e0765140040080016102451c808c06fa6c006051f6ec001c08077030004a4802003b2ac01547dcc340032080486d0147b080c4504d08002c30f83000b2080159102b53c80ba08185950002888450080201b002fe8800c08006df05afc0807408001750b1508800c0800ceb001dc08010433b600042704e2c00120802a5500fc7880aa058b1c001c080057700558c800e01a3f0010247713c001031811400560805fd5000e0080062b23d400ca082aacf00012080fc,
  0x2df20001c08001af01c908800817e6d8000c08074e700cd00805435dc8800be0800e3500890480aa0813c790008388360090f0800160803cf7033324804a036c8800060c8c6c001c5cb5b40086080008908000e301a909001008021af002598802a85f23c001808003fd4ff53c801208018fd02f5b080240800c6100f19880a2876cfc00180a02fc001a700000299b0d8c064bd2bf800120a3509700000c807e0801a03000d6880620807a7d00452c801c17b434005a7cc248002c080314b00ab70811e03582c0030837c84002a0800bb9001fe0807a9f0df400e808059e900039c8678080121f0010a48008042a3c001e1564a0002a56a16c002a6ac268004613137c00063f8460000c049098008608006fd00280480d8062f84000c08009a90065748012080267b000910805a0800dcd00625c801c0842d4b00009c802408006a30022448014,
  0x42cd44002408001b702d384802a0800bcb17b6f880740b5b4000aebc0c74029a74221005160803aeb00148c803408004257a7aa4801e16a82000428aaa1c0006145530007208028d5017a3c8014081c8c1000304808e08059ff004b788012080b6db0006b48068080096b0157e48016081692b002a1880080b12d630000088006064c0c002408003df02488c809a0a143000365861940012080013d0961e0801805b6b000680802359000e20804008000a71b3f60803c081497b0005e8806602d5ac00500aa77c0010080316d08f37c801e6a22a0004808b2d7500003080e4021c78010e080413b029bbc807209973800120800959bf675480320800175013cc0802a0800f29009e44807e04c27000820801f6705aec48014080229d00858480160800e09014fb885007f2728011a172d14009408147bf0000cc800c0801db7005e5c803621e4d8002a08fbb5b00003c8002,
  0x801b3704e744802008004a903da748012080a459000a40800a08001c110c77c80060800d8525f02080602ab7600050bfdd400072080085312afc4801802b5bc001208176a7000208803408395390004e0800808aeb33000050826e0804c0f000d2c850c0273a40036ac7810003401a478002a08008ad00f7d4800207cc100004ac9bd8003608490cd0000548038138cac001008aa2c00ec45dd8c00525d7e30005c08001a3009fb88012083488f00028c80343a8474007e08005ab28e51080180c3600001a4dcdbc00460801ec502c4c0805009fe20003a0807885011eec8024080040f0bf72481200800eb9002cf48210080065501cf5c81b809609af000014804608003b300d81880021eb83c000a0800bdd2ccdf0801a08016750022dc80288158a4003cba0b040006081485b000768801a12d414004802bfcc000c080e869000404800a080fa3f0001f8805a,
  0x801d7117e78c81d2080000b27600080181907100026080a53b0002d480240800151080019105aecd000c08001e70256fc80040d30ec001a173888001c0a1d9001500bbc50009e0800b991129c480a20802629003eb0824c0813ad70032d880783878d8002ea0b1d400d213597800200800d1312f728803a0804091000d8c804a08008db021ec0804e08055e70306ec82500631bc00b66b8b08006c37fe40003408275750002b88006080035f00b1e480540a8363100000c80960802beb00943880545e8c90002a080157f001b6c803208002814f19d8800a0800e9b05d174809e2ab968000c045b5000be080060d2e78a4800803426403b8081801300047482f0044f2c000a0800e211a1cc0802a0801dc500168c802c659fd4003c0255640016266f10015e01f52c00763338e8010406f5c000160800af3017f3480a208069d3007a1080300800b990426308066,
  0x80083f001e1880020801d3f03699480225a879000540944887000018800c0800139080049301c351000e03dd440022045b7000300285f0000803f400004808004cd0205308052080136909d0a4802408090e900093c800208002f56fce80800c080247f0cdaf880a208095e900201480cc0806b1100029c82bc8a3f6c004a080d84d0006808030b573e001680801e010009108072080a1ed0001dc8004083f94100018c801402320c000a0801b55005478800608005d501be34806e0811cff0007c0805a06964c006c083834d00020c83308a24f400042f5434000c0cbacc0026080048101c508801c0800209bef4108098b95b800010080204d019c20801e080071f0f32ac80420800cb30192608032044abc03d0178f2c000e080028388b2808064080db1d002f88808c0803f590437e0801cbd4938002a08005db02bc5c80181cf164006008055b1008814806008117670006cc804a03bdb00096,
  0x8063c50069f88064027360033005d78003ec03e1c801d2080dded003bac801a61ecd0001c1820e8002003ef3800880803edb0030488012c19e0c002a0800577019230808c08003fb080060d004cb9006608003e508009890041d5002a1021e800220806241015024806e3b1a480034080033d023910802c0a399bf000008800408018f501965080600610b000063a652400120800a97170dc080aa02b654000c0802b9900088480180809ebf001f848036175ee8022808004931563288018080006d0610d8806a0809da900b96485540468bc004608000fb098f7080304c91d0005a12660c014a318708010e08010f3004ee480a2080115f001a28800808093c7000908804e0805eaf0194ec801e08002a51214c0800a0a125c002608019c7006620800a080037308301c80868440c000c606b864003c0812701001c0c80721e0238004e02967400e20307080450,
  0x816165001e54820a0800ae70044708260080d1870048b0802815816000020800425003b7480300801efd000944808e25ba2000260805441003514800408000fb0800257011785005008033cb008b8480960675400240ad17c00136080109342627c80022f26f0003423788800266b3adc008e0809e33000300800616952400060805b3d002a788012080016f0af47c80140815e210029fc80064e9290005228637400e028498c00826eca7800680801d990c734880e883362800aa08359cf0000dc843208150430002f080b408afb41000058800a0803c1100eafc800601984800ae9dd04c00260805413008ce0802808b875f0000308078080010101aca08044384cf8001c080013d02b920801801d730009833c44000d82e9190000a08050a1012f84803c08003f500837c800208001d300bc00801c19e498004e15b6c4001408092c5003b0c8082d2ae00002c,
  0x802a6d009ac880440800fad009f70803008005570055f0803008139bd000f10819e4f81f4004608290bf00064880480800a49005478805403b73000ba0820ab300144c800e0800ddb0081e080fc0801a6b00d048807009d28bb000018804226b05c001a2aaeb0007e08000650ae5ec80340800a210086ac8020080b56f000ecc80300b533c0024034e64000a025110000c2cb2a8007a11e6b4005808053f503177c80300227dc000e080a175000db8805807f5a8025239dd4c013434931c008439fefc018c080205f079054816c088179d00011480320800287137d208004272d78004244247c000e04da380084080056500cdf08064080cfef002e68810808002c5008d48802403cc3000080653c00010080004f08001610c6ea1003803769000042219e800e60801b370009dc8088087e1a900003c80980800a81001afc8012104ca800120843ecb00014c8028,
  0x896dbd0000c4800c09b0917000014804008085a300d9d48012b5710000120800eb105984480d2080112d05863880024b135400700800043bfa00c80aac84d0000464c521c001a5d1c4000b20803299004a0481fa08008dd05d9c8809044b4f801ba08039bf000564803208001df0095b0803408007451c88e8801289c84400181921140008080025773228480342a7e6c01f21ef6d80026080b4950006f4821c0f5f14013e0816f9f0008188022080006104caac80d803a79400e028847c003a08001bb00be50806808011050036e0807e03a96c008a080c27d003f508034041d4801b808000610844b881ba080035f93174c800c0bced400080801c8b00286c801c0806c40008080041b080047f010275004c04947c001408001a3014abc802e395aa80018080dbaf007098805408040a3000ea080563545a40306029a2800600e4e98025c08001070800137179a91009c,
  0x8000a701a7c08014cc80f800be08080210007bc817c080dcbd0001f480a2080074b0085a0833099148001740c9ce80168116f98002a16c0fc000a08000b3080017f03b221004214895c007413d2640022083385f00009080240827563000288809c080125f0011d0803c080032b03bda880360800b5d065b2c80120b51b8001e638ff4002408012d101023c802a5f7030001e08b106b00003c807201ee70005a1362cc007203db1800d850d70800e0080a1ad00540880341c32c0002c08be28005408544db0000408028080177b07b4b08042080abc50091bc802c08cfcc0024d04d7c002808008cb20d51c835c35d4040292084126f00006080f831d530000a84ce34005008088a50001cc80589b7714001e049b9000380800223012e60800a08000950217d480120802a0101d388838608ab0d300005c80300809dc3000734805808156fb00300c8008,
  0x8677630000d4828e0801327000bc082b80a29c6700001080820805f95000bdc8086080004f080085d0349c1001804ac50001c313ff80080082353d0000e88004081032b0018308008080014b0292c0801608004d50036848024afb33c00a208001513b3508804e3fd79400060800ab502eda080440808cad0027b88052080079d015bdc80f0a95c3c00080a4594001c08029a70007bc801e0803217000690805408004bd0506e88006083abcb0003fc803e33e6600030085202d000140803601f36c021008018fd021e0c8250080026507602c80080801e8f077374821a041af0019808001a300912080548e300800600800b8d0049f8804801bdc8008608b602d000034802410fcfc005a0a38e000400810dd10001208050080375d047d80803c041d580082080087102cebc8008132cec002408006d3039ca48028101e74005406d67400c608003c7209dd8804a082390f000b9c800a08001f7080059300af810060,
  0xdb3a04003a19a190005c04ed88001008032cf02b42880c00806f79009b288080051638007008002cf027fd8802a26cc0400d2080011b072ae0805001fd00065a0aa404017402fa94000a0fda7000540801885001de8801a08048e500445c8046082894b0009d8805408001eb0078c08038080321d0043d0800475c408001a080d3eb0003ac80121314500018144ac0002e0813c99000504800c0800a7b07c68c801e061530000e4e29a4000a08026590c79e080181b753000020800125012e6c807608115ff0006c0803e6344e40028080e171000c6c802601e45800522fca9c000c49e27c001a080028d080037101bfc9000a080169f00825c802a08000c1037f50802c03764802b608012710027fc8014065e84000407089c00600801f750a27bc8096080201d12ed90801e1373640048081436f0004ec801e08001a300bbf8808047fbd80006,
  0x80004982ea38800e1ccf54006c4c7cbc00fc0808a0b000574821a0ae01800de0803463000cb4821c0800d0138f9f480e007c1d4000602e228001e081177100184480360803d9101a1208018a64f30001208036e9035d7c80a0080008b0d08548078443e1401f208125b9001de8802c08001192bb46080de0801085014dbc810c080152b00c81c8026080009501b800c03a11859c0128023e7c0006953350006434be58004a02fa1400ee0d3de8001a08004fd00493c802a041690011808001c12ec5c0821208000e91688fc814e0bc88000bc04fc28001660b3340044758534001c041ab40018080963100036c8018020d84008c29bedc02a00fa30c0094083c8bd00027c814c0805f5d0013c480340a3374900000c802a2af2580050080275f000b788036198b3c006a080163916aa1880260e1554001c0349a40020,
  0x2ad28003c08004c7003250800c08001b1080026b01445901fc0800a63277e00817c0800d6906515881420803775000bc480422d480000203dbbc0001e0cd4ec009a05af300024080008908000d395c569009608005510353f4809695817000140800097043cd880ac16da3000320be8dd50000048066080ae49000700802204f92c00900800f0d00537c80200f253c004c08059db0006cc8020080c02900442c802408164650000ac8040080089f2e076480025470a8003c16bc4000360800c0b04bd54803608000c108001f7017f0900d899d25801903881b801aa02cd24012608ec0050000188122080134f0017e481740800a6f01a414808e0960e89000030823008e66e1000010803a0800c9d8c26d48054058fbc005408004d50288b4800e084190001e08e0695000034800c081f1c001e12a1e0001e03ace4001e08012c1002e48802e080075500477c80860cd700002808026050008108024,
  0x805189022bd880060807087000bf4800808038cf04934c809c039bbc000a0800115080012533a7a10068080529d000df0814406125800780802b7b01be08803c2f12e00088080018502e0508110080350902b7f0825001e210009217c50c0088080021d011a24801ab6feb8007008006f10061688008080125330c1b880c008021e90fcea880d008040a90036d880120800e57001b2480b018818c00100800517076ee4800e095af80058069f480066080067f02a99c803028095c003e08002f90059c0815a0800af10411cc814028eca4001e19145000a80e2300000a0803c010003e4810e3529500408080021dd9ecc08084080089b0127688020080605f0035a88030080c7bb002de8804e080336704f27c80be98fd0000146f5d3800700264d8002a080026b01d36480a8080006db76744807e0592f8001a080490d00165480365d71780124080002f438c3081e83897e0000c,
  0x492cc037a01b110004e080154910d5b4807e0800b5d8ce1f8800c0834a000460803afd01890c802008080030002fc82b030ff0c000208f2357000010800c08220610003c8800a08006a3a91544803007491c003808187f70000f48022080690d0025b080da08060cd000dfc803c0800e950187cc800a0801a3f01491080540238c8003204c024004601dd180006495174004e08000b308001f706915100186bab400188205810005e063c6c0090080046905bca4812831cb7c0592027960004e080321d007e0c805c08917590000348006080491f000c808028038c7000360576cc001408017ff08f5cc802808001852d7074801856b944004a080c205000568800c0780100028080042d007b60809e08f924001c0e89a400e61e56e0007604a16c002005d7dc009a08096a7000180804a0804bdd00e87c818a03175800080813ba30000c88040,
  0x16cae000283a55d0003e7a9824003021f4c4003408009a9aebc1c80020215f800f008005770eaf0882467183cc0046063270004a081174f0004b4807c0a6a8ad00000c80325df2e000160802c9301d43c801a257740000c0801ef70019d8801c080020b00e79080120805e1300039c814487848400aa01b6100042080a913000c5c802808071690036e4800c0804d590078b4805408013930a598480bc0c15b3d000004801c02d0b4002c08000c512896c80409c2ea40056080c41f004558802808000a30417188044736b10001008015c100fb10811cb9f558024a03b00400ea080023900bb5080c00bb6500054080e6e90012a880200488c800a00812c1f000168802c71869000100800a8b0676b080c808155fb0003208102022d24011202989800020852ec1000034803c9fe1ac0012083f80f00047880121b2f9c00467d95380072,
  0x8012230a6428807808015b50b79a8813e055c8c00200a2495700001480340ba8f40150167ba4025a08189d7000230800a08567490000b4800228628800069f7724002208039010068288032080097153f7d480160807973002ce88068d5e9c800240801949002ba080281dd3300024080060709670880480d906800740809947001e7081b4180003b11ddf8801a077a74005a080e4d3004d8082884233b002040806cfd00834880300412e800060801a230095a4802819da9c001e03af500002044a5c001c0a8320100000c80cc5dff9c00a2b0f9b8006c080fd55000480800c3eb878004a03b9ec004608007570028f8802a08ad2c01f411a044001e0e0dd0004e0800653106ad4805e020388003c08000fb08002ef05c701004210c68c00b4080062f0325ec803e080035500458881300800f0d001b18810a09112f900001480be08000673cd8188404,
  0x80028d061574804e44ebf80028249a38007a77525c047e8ffa18000e081ce8b0000ec80902790ec004c080475d0037d4800c05beb4009e65e1200082086f55700017480aa063958006609bc659000014803402ba640032080078b007690800a1a390401b808414f700004c8052080023b007c088018100001f382ab880540763b00006080747b0004bc807e18cc7800560800185065734801c2bbedc008c5adb1c0028093f75300000c839e058960021ca301780040588e88002a0219e4000c01a31c0134080002f5dc0dc808408493400066d1200000a08042e30005348020080045d023dd4804e08004fd02dc10801014e3b000780800755903c0080900feb2000a208001b71ceef4803208023590009388030080034700a80880240a5100300001080104b22b0001e31761c0026037b0801ce5c79d400fa,
  0x678d200038080067f08b55080605cf3300054082bb6100050880606b1d880132080074f0870dc82d408001df080038f02a9e5015e041a80013e061ba4000a08071ad000570807e209364000c030e1c00aa080ca69008278817a080125f00101c80160800595377418804a0801709000aac80220803dcf001290802a1f557c004403791c001e0825fc90000b8816e08001fd01526c802808079a3001b848018082f3bd0000cc800c0857bef00003c809008001b1080028102706d000601a298015c08bda0001407dd58007001b918008c680000277a736c25008001192b482083000699600066455334002a083af0d0000c0805008011ef033820807806a150000a659f1c000e080027700ec80801e02818400280800b51015c9c807ab69900001e2281ac009a231d500152029fb40138473d8c007c080178d213f0c805a080064101ff508048123cc0000e,
  0xa3c680036036e7c008a080151101e07880f804d1080186080029302b294805201f51800900801843236fe880d85a81d8004ec2dc54025a5e28380094080158f042480804a01fb14021c080095501820c802808028d50007748048019c2c0014273cd400ea080f13700026880100800f0b007db880321b14ec005e08001616e66888086028a7400105fe41c004204f81800e0081afa7001ef880b40693400004963e280050030f2801140801bbf02401080040310c8001e096cd9500000c801e050790005a0800989028b84808c087d93500004c80d00aea7400fc082afa900009c80600800d8d04e03c80f20806be1002698810209a744025e08a45270000b8807c6e2c50003c6171a800420633cc00067c5498003c080e869004fb0802a080181300dd34802408005f30b5344807a0801645006d60807007d04000f0,
  0x8091c90048cc84280245740612956068000a08011c502250c802a08004bd0a89c0801458d85800280807277001e48804e0800517086f34801ec37d70002482d7a800380800283029fc8800408000a761a790801a0d3aec000a13cc0800389210f80004081e45500009080120807b7100069c801408004fd17ca44802405f3e4002e080029515300080300fbe20005c4d23d8001008003cb15bd78801e0b5cd400140698fc003608036230322b88046080c0d90087fc8030080078b02b79480300810e0700012c801223c688003c0804223000b108090080afcf0011108102080015105a654810e0800f29010b30817662132c01e419ecfc01fa080033d00cf88803608031f701badc80640803be301902c803808416650002cc8018080169705e5bc802201acd0005008001e701d570806401cde8001a1b49ac000a08004cd3a59608002699934002a0811b370008d88010,
  0x54da800c008004c1028b38801e08006d302e6ac818606fac001fc0807f3100c288800c0f9e1000126b06340068083ccc002808508ab00036c80320800b99061588801c08682c30000308008081967b00014080d00801933000f60802429df7801320801b41035cdc851808018ad0046e4801808002cf0e51ec8084080063d199de4804091ac6400140803dab000c2c801201fb400150040820003c0356a8007e4eda5c00226a49e8003209a1c5500001c80426fbf00004c080006d02203880322a8384008208000a71ec300801409ad08002208e8b8500002480900823cf500006c800208019a9075df0801e080029301c5d4800c080134f00117480840803d750004ac80040800949723ec4800608002690cea008012080d6030008f48038080022d080031d008f3d001e08158050000b080169d991400849efacc00141cfcac000a0809085000540802a062b44003c0803e0f001104812c,
  0x80006508001190fcf79001e048f3c007e02184001380800f174cec908038182aa001ae0804bbf00060c80ce01cc88003a0c8e5c003e20c1b8000408003a100fab0802c0808483002228806008001fd0a26f880d80d917800a6080004304194c824e080db6700064081fc080402b00d5d8808c041b700004043248007e084da1100005480669face000840809463009888800208035bf0005a480360800a610521a8801e08032a700aaec8040081ae8d00170480080804d65008a5c803067dc74002e03d56000080801ab10717108034080027704339880e63bfeb4029e080130d02d8a081c80818bef000870804a08003ad06b6ec81de080dbc7000180802a08001cf00ce4c806221b548005202d5c40078cc8b14004a17e0c000223f054c001a0802501016fd880240805341000580809408003fb004cf8805c0800c890062e08042080f86f0001f480ca2a8f8800120800acf0017ac806e,
  0x22794008a08001b7019b30803204000c000a06e23800021da364002202b7100006080098519b3cc80b42c538c003608d8cb500003080900809e23002790806e2123e400a0080cd9300066c806c082951b00012c800e08006fd014a20800a0d605c000808013df01a71c806c4791040016080102100e3e8801e084e4010002c481ce0801273003ba0827c080036d2b92d880f0085ad0d00007880a808476a50000d88098bfe11800340394200014a6f2c800460806839000eac815c081a07d000294819408043af006a24806a2ab59800021427d4001e083e2c70003b8800a08058c1004fd4801208001d300d200808c080475104c388803a080023b01d2d4802c11bf4c001e0800df3002b608034188bc80074adeb70005a080022d080026501106d012c08009a30172dc81fe01be1801ea08009070e202c80f80800167010c248052080b1070001e0800c447b280002082693900010c8046,
  0x612b800060801fff001364802e080023b2952c081100ed6a000f6080131910355c80ae081b679001c58821419f0b001ee6d5544000a08001a337044080860f17e4000a091f200020067be0000407b2e8009208077cf0003dc802e63dc38002008589e1000068800c08000a708005d1024801005e0802bbd0847d48020080002b09838c8016082e9670007c880740806f2f0140b08010083555b000090808c080705700a658801e0a5f1c005e08001af034d40804208014750024e4805aa3e048003c3acc50002419ac5800f81481180318080c03b0066f88348080068500507880160803e290103148296080160f001ac080102c7ea000180800407005d30805a149bbc0038036484000a0808b5d0017e8802a0999e9100000c801e080112d141fa880b4080205f00d14080381a9c9000240800fd1025978800404a2800006049f2c004e08001a50101e8800608020fb04d49c8024,
  0x4cc4780018080036d00bb788022045f6c00301c55ac002a3e2e90001a2769ac00220801c73002298801e530e7400069926d0002c0bf9a80064053eb00012084588d0000b4803016611c0014056164000c08003ad0f18c48090080134304c63480f406d7c400420800eb76af9208006037dac00780803b5f020724804a0340f0006a7d4f9c015c0808c1700089486789b1444004e08005ab4f75c8800208696a100011c804e08001914836f8802a080380b00090480060b39980028080c0d7000348801e3d3ca4004807635c000808002dd058e94802a081b163000368801255486c0018a018b40022086fa0001a08054910057f480180800bc30db4c4802e080010d080049303b0a1006e0857a9d00013480421967c00012061f04008e100003d03fc00800e0aab64008a0801e130011f081cc080bae300019883000677280008,
  0x89a57d00003880b2432bdc000e080465d0031b880940800f0b0324c0800648b34c004a032260001e0801d9f03926c801004f47c003608004d503de18829a0ba1a400d208002d737ae80805012b7200022029e440008121f9c002202d048004a1121e40078100007f08000a702212d00540593a401aa080091d00198882b60800d6901aeec813808000c71505948044043924003c0416bc002a0800e210013b880240802dc7000cd0801c1b5808000246c0e40016a47a08001408001f70244c0805a0800e7d14ebac804c26411400243846b4001a08010e7223198801208087a9008adc8022080042712087080e608079730007cc844a0803e0f0007d0803404db08003008f1d80068080930b000ec8801c0801b0500c660803008000950447008206660e8c038a08000250f5fe0800a0800e75080544801e090810003203b0b40040080298f002d6c801a,
  0x800e09001dcc816ea23740002a080bd8b00503c801808085eb000b44801c6b7d8c0044095426d0000148012080b015000808803c2968600052b4dd7c006c080007134beac809cac908c0024039954003204150000b4036538031e753e6c00100801271018d7480066d1550001208001150c9fb48014c777f40022080061f0d36e0800608002a50d94dc80f014e914001a0800a6101b680801e09abac0024080b9a700132480ca08006df01495880a2a81fd4028a021170019e081d1fb000134805e0575e8002a08011e700113480060d54f8006201dedc003c6f4d3c002e0801aff004320800608005cb009d44813e091c1c7000018801e0801de1011694800c0804dcf002d3c80022363c000c48ac8b8000208006232f3834800c080206504601c804c074d6c00a2143340023c368188002a04fb4c001c51137400aa,
  0x8001f7036e9c80100805341009dec802a08012fd001b30804413db1800460801607255354800cc2d0e40020089c23b00004c801c084d64b00021c80780806ca900b3c480660803541000e70802608016c3000bcc8022056ac00062bd049c0010080078d002994823609d6f000a0588570003810000430e2040807c080146f02a34880060855bf700003c800c0805c4b000e7c8038080346902819c804603c108000c08043e7006630800c06a998002002e5f8003a0e4024012c0800e1d001d64806e06c3d000760800e270e363480980801181001b0480700800d210019ec805602ad78001e01b5e400300801f49000acc80223ef808013208024d90029ac801e04c7b800180a8648009e2d706c00d6080008b0800107094d1101202c20b002401161f0002a08032b30041dc80020782c8004e11df64000412c7d4001e0804be501fc68806807832803f6,
  0x1ff17c01be080023b021568805ece78dc000c08033fd0007d4801208003590fc540804408000d304e09883a008009550034988002852604002a0800c770484608052083344300006c800e080101f29f8a0802e08015bb00440480f808146e9000434801006a49400480800755247b9c8020049aec0078080d085000ac4800c0802b8d00082480042dd4ac005a04bc60005414be48001e08003471f84448006080006d051ab080200800b8d0016d08066080202d0580dc81ec084c90d0002d482709da6540004080f0f700024c80125e4700002c0800eef04e8c8830c080253100c9d0810e34eab4024c04370c001208022210287f8803aa7ddec0024340fd400120533e8002630c17c0034080003d09318c802a08111fb0014108024b06328002a0800c5f01125c8024080128f02627480021219e800220800eb1006b04803c080124700678c80120805c2900a728802a08003fb0076bc8008,
  0x8003b300ddd080840b1e8800e03029980004080393d00180080f8085ab5d000050812c0213b800de0b387c00c401a0340050180000b4e2eac81621a64d0002e04eb04006602cda800ea06386401460800ed12545b8804608091db0003fc80080ae494002e0930e0d00003080aaa6454c001c0800c3105ad74805a412770002a08d4e57000024805608396bf00005080f4050958029a0805bd5000474812c0801dc503753c8050080161b0033f4806c0800e3b03787c80f00800577008fb4817223b32000ae08008bd001a4c8008080187f000c1c800c24a45c000a045be80006080224f00315c80c0080007f08006cd01d6dd00140843d8f00017c800c0329d40046080343704b2708050080013902b810800620a4e4000c0834c310007e4804e080321503d93081360800a392d9b04802c108f2c004e0820ad30009b080040804f3f017aa8804a03a8c401cc0d16ac0144,
  0x80a175001c2080a40808f2300440880e271558401f808450b900023480e43f50c400140803d6f0381d4807608004c71d8c388008043798000c01b3a0003c032ca8001c080860f000bd08006080a5d3001c2c806208002e3022ca080b45eafa80034080ae71004050802c0804a390004e8804608a3031000024821e0808ec700415081380801acf026180811808008ddd0797080446740a801540809ea1003660830e1e07cc006c0800529377f6c80c60801fe7002ae08046080046925125c802a100000bc597c0805a0800959331044804401e9a400420815f43000e00800a602004002601a020002e2e542c00900803ad5008cc4806008026d50011c480d8a7b31404140805e07002d0c800208001070676d880480e6fa8002e0815ba500014480381fc4fc00220af33802a20824ed5000214803415477c0012080005308001e7149ce90020081ba130000b8804e0812c1d00091c807e14554000b8,
  0x80074f66a67c8024086d99f00010c80340800de7001c5c80c00868dbf00014480ec08023e3013e7480540803d03001bc4801008d17ad000084806608034f10035e8800c08005e75531d080140803f670188c880a208003b30421c4801208003d108004bd00b74100160807b1700399c80361393380078189e880212adb2940066109e880076080036d016f14805ad29048005a29ffdc0096275d7800de01c23c008c08211250001f4806c025afc0466139f5000140802f7d0006e8802e08002571524e48032080170f0bb288804e0804c7f0005d4800a080006d03643880142dca90002e03eab4001408008ef10865c80100800089267a8c804e0800503112ad0802c080033520c93880a8080009d205468801c0800eb1086c70800c824da800480803ebd0015a8803e149dd4016608001b70b3d00806e0822883000acc812a08001d3a09650808c080250700eb78820808005db09be3880f8084e78000c08297cd0000a080a0,
  0x800a61009d20810a0803437016bc4801e080a0d900c8908024080283f0019d882ce080968f003dd4807ac8f128003008366c10000b880e80800137082c388036080045501db2c803604c65000d20a02dd100000c80120c58c8005a08000b5259af4800e08129830000e8802408000df0f27b0807008001390b6430808a0800cf704fe8480260297b0006408002ab597708803c0800757498cf08038080049d08005a70034a100dc02665802125c9d1c003608068c5015368805a1b62ec005e6390180212a6b31c02c8d9776c01b80800e7d10df2c802401ed8400161d16f0003808030ef03a4e0801608647dd00003c800c0e2a94000227ffc800300cd468005a0823c830002248010099b34000e08654d1000088806a070344001804f3ec00624b9380003c41fed80030a63d1804c0080085955b0488006024b1c0002930218007046c63800da,
  0x80c7070052f880de09f2ac00125be348000e4a249c0006085e5ef0000a0801808e94d700001080362cd8fc007e080004708000ef047229003a1f21a400260d9288000c0805b67001b7080060800a61015c4480825cbc2000248b4d4800740825e37000370801e080152b222b6c80280802c0f0070bc81160a583f1000008804214714c0078050da4019e08007db06f2a882dc08b1f00120081bfef000f7080040800f590c5658804408001b101ea00806c13ebf8004c0829497000330805007af5001c8037460009408021730028088014290d50000c4d4ec80034080008b08000a701dc71001a3d408400160609f0010e0801f7b0314ac802a0807b2b000240806c08020c3000708802a43716c001208020e3000a5080120802c0900078c80027230f8000a080147503c8348054080564b0082d4807e04ecf00180080079f004f5083384785a0003603e05c000a,
  0x15a4580206adf4a400280800d0f036d5c803e54535000be09098af00002481400221bc01960287580002d24cb40042263060000c9dedd8000408005cf0138c080440802653000a48801c08000e308003c706900100120801541000edc80780807cf7005afc82160800071c47c408012093d8c0014080199300c4f4803c1c5764003a0812e2f000138802c37cd300484080f5db001fc8802c080028d07d0b0800c0856bbd0003288012045af4008e06262800e05213f801ae5caf0c001410afb4002a9890e0000408007c30129d8803c1e2820002c0801843055c78800c08000d30800119017ed1000a03d20c001e08001b70800295011b2100120b888400380800a970110cc8036082820b0000e0805e3e499c0080151e040228060e6c0232724ef00132080d6c3001e3c8224089e281000044800408007270037a4800608000e3080016f031ad100661f172401fe,
  0x80d5df00028880209118d800dc01f4a0006209110b900004c819e08a9a0011e0806f7900048c8296131e88033c0acd800034080006bc813d8800e0263e40040879714009203e338001006ad8800180802af10005b8807208000fb08002510c08f500360800071080007f038959004e08030a301b6fc80364015b0001e082393b00122480322d01100028080009d07d94080260411bc002e0804c010317e8800654a044024ea0a7b0001012b3d00086082e343000134801e08004b10120088082080132d0f67448026180002b34bab880b408002d70118708294028738004601bffc001e080152b000de08030080005308000b320b201002a02c5a4005c01d87c005e32a6d8004a08007cd00d904801c080486b0096b4809625a1c000aa899b6c008a05b5e801aed6d1e400960800fd90930f0801408a4cab000058801608026cb0137f4811c08006076d952c81ae,
  0x8021c7005d74803c0bfb96f000004802408016f9029edc80160804f910004088032080062b10fc948006726478003607cdcc002e8cd7b0002c08152f3000a18802a155ec400240c1afc00be080011b019140800c08021f5009318800808a91e3000028801653529c001a1ad758008e8cd78c008001bebc002a886af8007808005991ce9688228d73eb806420801d9501fc3c801c2219f4000201d4580054044da000220f49bc006c039e0400260819d590000b8802a0801db70386bc802221afe000060bc82c001437fd84001c0800977030abc806008004455f8824804208002510444308012080082700e214800cafce540048080acf100a854801e0809c670002b88060080013d08b698802c08011a749e1d0801208024af0007e4803408022b703531c80120800f170014a0802a0800eef0042248030080064100a2e4801408002c50da3a4801c514554005a,
  0x70fa400ba339e880008c8357800520800b11016cec80f803781400040801ad50009fc8024080356f03c48c8048080b1a900297c801427176c003c08032590098e480b8db93b400c262e780002e080009d080010d071fc5001a0809b4500a4b087b60800d4f079e74809c0802f2902123c8036080b07d000760804002cfa000020ccd6c002a080380b001768800a402e940002080949f002830804c080032b006798800c087ecb90000c0805c07af780064080074523b5c08038080006708000e50340d1001c064cc80048485aa8003008032f9001b1880ae052a4c0006080aac5001ec080841c5318000208045f500041c80ba1393c000340800371004d58801208efa4100002480480f1644000203c16000d008002ef056b8082e82e2ab005fa0805ba300330c80ba080a3e7000348801e080205101b4a4803208023a7002be880040485a00056230adc003c027d6c0054,
  0x42b6400921473a001da0bea440030080554f0008bc80460806415021180802625498c00cc15889c005408b90b700001c800a08000b501f7a080720803ba500204c803801d33c001e08027950cbf50816c0800fb3001458805a0800cf70b93c4841a1aab100038080c6cb004be08028080067f00675080422c7654007408004fd008854802208011390491a0804a08044f90120a4805216de38006e08023ad04775c80220802221000798801e08018490980dc802608001d305ca4080100805d5b00de6082c043dce00006036794002e082b951000138809c0800265030c008014080017b080022305084900900802309001148801219ca2c0016095e6800060802ce301b33c8062357278002231afdc005076831c019208053f3001b1080e4080040f4065e8818c0800107080026b033dd100a2099a42f0000148052080348b04b288804206efac003c08010394e8b74802c30165400060810505004f18802e,
  0x216d340064021dd4011c03c9f4008e2f7e8800120806283000c9c802a080049d00bfd0801e04179c00da08001b17f1e40807008019b100d920803642d83c0014144cdc0010350bbc000e034d9000960803e0f0007c48034080cdfd00281480620800e8f0014d8803c08bac000100816033002fa0804e4d80ec036803fbb40364080015105589c800608001af06d7a0800e0a043c0006751e380004912ff0006e0807ed30001dc803004e3a4005a080060705bcc08036080970f00448c80960b33053000008807c0806719000270800c0801693066eb8800816a1b8003c0800161cb75b0805e0800c738d1d4c801e08096a10086e881500800b9b20c598800c5065e00054080a8290018a880080b9eb80030040ad8000436d140000e0801609101924804c080092b1f9b6c818696ea0001fe08018b900239480ce0536d800d601d70c003c,
  0xd43e8008483865000680820af5000080807608008e12548a480120802eb1003b10801e08059e90022ec800c02e8840012080017f009858803e23f2dc003c080130d000bec8102081daeb00050080400811bf1001f8081e85263d0003a080705101d04c803e037c40001615429c008cd8ebfc021608083ed0004908114081bc61000098836608011c300430c8004b038d4000609d4607000018801808006550024d8802408001cf00999080060dbe3400a80ab564002002c72c0076080298700244880180800e1700d668801205e95c000809c5d400100800067c2cafc803008004458397cc80260803d79000c08817e32220c011008003a904e284803a10783800020800101b86fc48006080658f002288805a08239170001f4803a0800199080033d019831000c0986e80020080429700744880825cd3b4000c8e49ac00cc0802ff5005d6c80fe0802627077f18810274d22c0300,
  0x801025089ca4811208059ff019530800833a900001e08051cb00977c803c080e4f5006374808e509a90000c0207480068085628006a08002f5047b5c821c080078d604344806004ef0c032424eea400543f98c4000208010f300f39880e80a5a68000204747400420809d2700c49080be0b0f7c00020d2c70003008e3aa900005080480800119011d40800608028bd03b6e480041ce87c009e08001fd09a15080b234190400c01a5194010803de0c002665b4f0000c080b381000338803c25a920013c0800c6d05476882300809ab700246880ae0800c73051f5c82e808001c908bea48078082e3fd0003ec806a07d0580006080020b261204800208001a5080070900c9e94012080b0e10001f4807c080004f403c4480445b8f64001208075eb0050008046080041900ca44807a0801ac9003b80804c3e66e8000608004a9205704831408001919a56d4801090b9dc001e,
  0x80010f01c9f480600800e1d096b6c805408002230e032480f60803be301cdb081308406f00050080019100bab085e8080c92f000da080129aca14000a08329110000d880440800dab0103608084732ea8000a080024b03153c801a040e10002464c2b8000609a0537000014808208001cd5d9af880180bc1a8000608006f700218480120b9aa800200596c8004608008ef10ebf4800ed89a70001209bfb3500001c8034088c5f70000e4802408009d90ead4480020800e7d6e7ed8805828fcf80018a3eb580024080015b08001b700fff100140800a391d7518801801b1b8002466f490001c0cfc18002c0800a9f068e00803a199d9401b60da2e0000e9cfecc0024080051b2e5a3c800c085a28d0000dc83a01d715c01be429838004c080021d952ef080686bf180001e080243d032434802809990c002408003cb35a804800c024f6c009e0868d730000c88012,
  0x8010af00e0408002080042502a404803022822c00163c6630001e0803023002d3c80262db1c8000c06ac70006c08002dd948fe8804c141de000420ae9840020080a05b00028c80240800b9b07861c81ce8010880396085d86500012480a0080024b00f2ac802c25ef34001208003291670b080460800a134f770c80a20802345074ac0805008093e500ca6080a60800f4704f80c80a208005fb01fef0802c080049d29bbf880100800f0d003048803c080501d02ca60800c4a8fc80050080085f792158810e0801471000db4800a08893650000a88014080038f0b0c50808408015170738c883be08063c500b72480981389940280080393d0018cc819e68e1a0008c4232f800520802965000e4c80b40f50dc001e080010f04bb4080540803bb901fcc880264224740006081127f0041c0802a330b6c00160800185055a4080022f36e40012020078002ed970ac004808000353ae86480d4,
  0x8007c946d2648138d683d4000a1cfaa00264080ff2b000a38800e0ee3b400b408a275500002c802a3675400058080178d004590803e14a85c014a0800f0b2eb0808004080341b004db8805608014330407a48016080119b0421e0805aa2789c003208123230032f8800605c36c0022080224b03e958803e0862e130000bc80220abca800140718d000be173b8c02dc0801faf03779480bc0de93400ca040dd000f203c824009614750000b4434858001c2e04a0002c0aab28001008025010016f880c0072708005001f46800d80801e890010a88006080094f00727c801024fb94002a070fc800b0042058007e0746540082089801b00001881980b1c48022208000d3062634810e080c09b001578804a080004308002c50a450d0048103d5401cc0803b7b04cd7c813207b228006609a51dd00000c805006785c002e,
  0xbe92c00200513c4000a080034708004a3005c59000c028bf000260b70ac00a208034ff009e60801e0e21b400a85206fc0004086d8770001bc809048b18400660800fd3002760808008000c5077da0800a0728640054084f0c00aa4852900064b4e328015c080000d97fd1080e408046cf01b6d880180802a6b03c5588264080cb3b0024f08090080335f03d9b0802c08000d3025d18801e08023c9045284802a0806b23000278804608cb8c004e081a1c5000f60805c0801c99002578800613c1e400786abbfc019c22a46c00f212e870006c41aec8003c05e1c000de119b0400b408035c30005bc80c60805afd00e93080b208088f30010a48032c9f60800340812dd50017a0803808004a300421080520536c400204daed40448080f18d00027c801a0aff5e1000008800a0805c05020d5480425138d000a8056820001808005a704c7108026,
  0x8001cf3702d4801051b46c0014080092300307c80164d1660003008004ff0360008006043cbc0044d606540088080065b0194f4812c082a87500015c805008001390276c4810601a388004a2bfc0c001208fbd35000020800a0804fbb00636c801a15d2980064080157f0185d0802a907f2c0014093cc40016080015b0dfe7880500fcb680048afc078003a021dbc002608010a30052a88348080481d001838804601d664006c1de89c015808021b5003154819c080094907f1dc8078b20c2c001408002f5009a34801209e4e000b208012af0510cc80440806a3d009374805e0801ba700fb5880b601c16c0076080023308002ab01a0a1005c0808d230064d8803608008ddbe71dc803c0824b65000e2c81302d46ec0012080003b080079d04ac41007208030b903ab3c8794080026502261c805a44a4000042aa22c4000c043e14003a08000f1010d108018084370f0000c08072,
  0x3ea8b800540813f990003f0801a08002c502163480908ed2cc02b808006b907f3c4801608015251089c0812608006c501a12480a4084d8e700007c815a0bacd8008a080bfcf0003e4800608028d50196f8801e13a9dc000e19400000166e07cc00065c06e800440b8b40001e08a1edf00005c80160806ff10048a880a80800859856a28802a080051505c01c80681ef574023a080120d05b3f080220f79bc003e08004cf0244f08058080065300318080020559c4003a03ae48000c0ac7100044c24e1800165a783c00120800059080042506f1c900a40800cf10c48d08012c410bc000c08067190004fc801c0800c0b004bb4801e080001d09ff60801208041b701160480368bf6b000c0024c9000060ac38c002a0800d87002e50809c0800b57129c18861a08001b70b368c800a084f30001e671a9c000808029ab00477480400802a55000ad4809c08004a30117cc802c,
  0x80351d0015bc81b617f5e801b6080959f00124480960800493003b908010080011538b230800808079ff00086080461bec4c002a04a340001208037d5001704802a080000d1302788030080055d07a0888048080f1af0004f8801a0801efd01b74c80280807e01006414800c080c3710004a4808a08016ed1182a8811008012fd001f88842608009fd09e29c801004149c000c0801369000d74803c0884c4001eb1dfb00008027ec0003a080069d25da9c801e15b1f000184481a0001a40936c0048080151707ae0480040a6cbc0024a8d11c001208517a9000228800c080030101347080200800269080033d00d4b1000a080023904ff5c807a08001c90d7008801c08001c133b5508048c7b90000e6084b74300005c81480800dd30070a480268e6318030608014cb00f0ec819608002f9840120803213e32c000a080850d0044e880361504740036080037700c69080200803b5f021c50800c5e6df80010,
  0x803a6d0018ec8004084f55900009c800647c52000ae1344cc000802a4fc00d20541d0030074f63004320801e71003574803c90a25c0046080612d00028880180310c8000e07056400ac05d90c0042080044509b2808020080021d14f5c080120800f0d00687480580800e4b002f64803608006553e3100802a054bf400aa036e08001c08000bfbe21e080060806b0500032480860803ea1003028808808000a3276c78803c080166d06a980800208008718c65cc801608003fb0094508026080bd410041b480040800481007674806208028d90152d88058100002509a3f8805a08028db00be8c804e081a23f000a08800c0b5c2000124b3b9400840530ac0066247308001e01d0dc006e115d3000820667d4006e4f4090017a691edc00c0080332f0066ec81fc08008e90099fc8036080015db36e98807e087faa70000b480480800fad4f4c7c807a0982780102,
  0x803a03014ea48002ce46700010080010108001af01f3b100a49fb0d8016e080017506d27c808e0800ce5003990801408007f7001dc880640800cbb6ac0e080060800f4311a2f4802a01ef00002a0805dd30003b480126a6ff8001e080042501b7748002084d63f000038801008010870070c8801e080444b02091c80360810ed900378080020800511083ce4806a08002b30138a8800808001190241d88036262f24001c0800cfb4cc32c8032aa54b00004099ac800440800dd5005b00807e08002090f72ac81ce080024b1a7598821ab8869c0164749bdc0472083af97000048800c2c81d000122db6c400560aff6000040800469031ae880120800985042f54801e080059f3ddad8807806259800264888e4001631803000147d92b8000408598070000608008022b70009610f33c00520800335398f408036080a0c9002304802401c77c000e73fe5000d80861a0f0000408006,
  0x5a566800a80803f65012c0880900810ca90000f8801c08023e3053070804808001018c19c0802a1c8d4400060f582000a208016452865e4805608a287b0000708048080a1870024e0800408038d7001db8805403ee50002a6e1b1c003c080068500828c801e2759e80032080071f470a2c8028083b32f00003c810824416401b637627800147f1e7000e20800ef91bed84800e05f5900028080020b395ca080740812371001288804809bf7800480488f8009604416400100fd68c0228339e4c00e608004b1369a7080fa0a7094025a08016250432b880060809161002164800a080538f001f988054322d40001e57ee74002a08025ab01e33080501079f0001804a2a00018076b70002a080048b1c478c800a0801a2f1a4cd880f8227c7800a807e60805801f3bd8000c1b0990002a09ab8e900000c800c01e6fc00a8,
  0x37765c01fe0800a6307c17882b0362e0800420809cfd0026f4800e0800a210027c8800a17426400140ddd7c00167a4bd0003c0802add00205880080800293008fc88018080bb5b0015c880600800ce50291b880160bd27c006e0800ab5002ad080ae3454fc02f80805789003d8c80860800c250a01c8804608010fd000f6c801808053950004a4804208012c101912880e602b70c012c0d1734007208019ab017a508274080096b01cf9880360800d1f0020f4800825f39c000a082eb6d0001388008080961f001b5880342342a000320b23fc001605f0d00254080083f005f788096080049302312c8004afae2c001217571000b0080283f030f1080280807fc900e5e08054bb0068000c0805047002ca0802608051a3000b9c804c407a24003c3ac0bc00180e886c00f07811ac01e20803bcb01d9b080d8067c0000a849ba9002580801f3900ee008084,
  0x8079ab00d44880127c8c04001c0800943013fec801871da4400862f42900084229fe8002a4b7964008e080c685000588800e0802e9700d574801e1355000028350370002078ded000900800a3113a9f081ae40fadc00d20800b93005670804a08015431a91bc80e810458c020a0f5aa8004208001991ec5f48092080baa1005a108030063df00172080a5f7001314810a0aad92500000880608f46b8007208870c100007481600807361000dd4804a196be000880e673000ea0802c81002f6480b046855c00340800ceb0683c4810a0806745020fe08024080e837000188800a0457ec003c35a3b4004208017c9022e48800e0867d9300003480ba08070c700c5f880ee08096d300039c8072083f209000198834a071fa4000a080024b71673080300809b930033f08030342e70004a08006ad09403c805e0800427017040801456a458005a0879c030001848048,
  0x80002b1e3c00805c26af580030080160912d83880e81f7208002408011393128708060081624f00075080ae39bba40002a2f2b0002280f43c005608017e900bcc0800c080afa300017880644f90e000325851040058058ee400260802ea506f580800c22c388013803258800460800f4f00345c82762fd18000a2080265900519c809e07930000d00801a2300ea6080840801d87054b5882cc08001a50f094081a80a3410004208000f108004a902894500429f6b28002c1cab70004202e0dc00c40407f4003e0804ce702d328800c08001b10f0110801c025c080014148b70001c084989b000168800808000d301e30880183fef1800302663f80094081834300015080481e438001ca080013701f5bc807e498e3002e00eb5f001620800bb7001e54828e08029a10a3170804a08007cd07e26c80100803263000dec80020825c630007a88018,
  0x73a61c00324a1c9800480846ad10000c880b40800eed5e0f108034020bf8006208001511f09dc80b2024a80000c08001c100bb08811c080110b003b9080300801a350e2eb080be08001bb07dd9c809c086b22d00011480b403bacc000c081d449000c6c802c0814225003554806c0394e401020826017000d48804e0826fc0064089e44002402f61c002c0e51740046080082100ae4880720879e4004208a33b7000030805608006a300f574801e07ea48027c080139100a91083960801a69000e8c805e04ae380024080037100fba0804208042f100e3648012087d2810000488024080052faf55d081b0245a90005c08439d9000338804e07fc9c004608012bf0842108054665748002408000c50297c0802008009a9c9fb00802e0804229003d5c802c236f0c00340800d3f0049ec809020094c00f20fb8600324080eec9002ed8801e0a6e2c00220802209013ed8800c,
  0x2c4c10002e1490340024084655900047480d408002691144fc800c08073df000e14803c54e8dc0006083a8790000c880340800301c0e76080807459a000160c273c00660857ac70001388012a1b89c0008080107903235c80660800265009fb8800602018c00840803a1300042480900801d870717ec8114080150b00c3dc8028080571f02c664820658081000286571e000e008016971fb1a081200800a7f0335e08022081b883000144801aa67f98037c0801ead00129080120805cd10015cc8008733ce4000a02f20800060a8133f00000c80680805d31021fbc811e080a9310001b082160806ceb00225c801808000950c8394800208009550048b080b40aab251000008802808434870000a88014080159b052cd0805403d9a8017e080082301b9cc81020800e95001a888074080f0c5000200803008025bd0900a0809c0944b1d000038802808006850079f8802c0808d9b005240830002bac00124083756d0000488006,
  0xbd95d3000004801003cbdc00620868003000220805a0801567000a4c808a3291280012263354002208001a5097470801a08058a30025fc8072574858002e0800ad9064efc801e082124d00024080aa08008db0db07c80b808000a3088d04806e0201a0005a01a264006c080235900125c80a8080c31700083c804002516401c24ac3400120084a8000a4080e09f0003588418080010f080029500fdf9002a04758c001408038b700781c808238d9780024170340002a08001012f472c8056081d4e9000bc0800c080308503351880161036a4003c080006b08000c107b83500440362cc00641a3c04000803321400347258bc000e03b6e000a008ac691000060800e313124005208014750014a0803221ba74003008c42b900004480060c8170006008043070480d080180800a8b0021a080780802b3f01961081e4080103900dc988456cfaefc02be08002dd0717008008,
  0x5a4ec001e0801c33001e00800e08008dd510a3480600b845c001e080092500291880340800fa305748080a8597db000207c6430004213fa44002a08015c1086308800a0eb104000e026f08000614774c000c50561c012a0829c290000f0800208186b300028c82d008396e900005c83a80e28dc02a0095f9c005a080009508000e9025c89000c703090002e087b23b00014480060803cb500c9d88030d0ec78002a2d324c0008080b08d00121c801080331c0014081c369000a8480100801367003834801205cfe8004e08013ed1568dc80ae08075a1003240801866141000064f539c002c08161b30000c480340800269018f9c80e4080028d080031301062d003e0802f6f0101808028080005379365080481ab020006e5b478c00a61b35e8010804d65802b442b50001d24be48400ea0866e8005a48e21400060964380062,
  0x12804c00060800a3100f0f0805a8c526c000c080150b004f14800c82833c002c080071313b524805e0800f95002748809c080080501794080e60802923000824800a3468600072459abc0098080114514e30480908d1aa4002208000d308002e70717a905f61a2e5c0022198be800240801aa7019c5080560837fc900007c8010100001d15140480200807a0f0002fc801c080b6ed00756c80082eb4ac0004dbe9dc001a0801cb50612e080040806f650004f8804e08a797500003c80fe0dbf40005e3102b4009611f20800e02a70e8003c0858feb0001a08030080565f01b440800408017d50efb688018080148d046a88800c0d2690000e09bc5400b20a6d7003ea034d1c04c21ef678001408024d90f1bb08030080103f00127080d20774ac000408027ef004d64806ec357e8003a0805e1300d284804208003e5005a30801808001dfacf020800204567c0010,
  0x35a06c006c02214c00d4093c2b9000034816c080e98f0007ec806e5852c001a408074150024e8828008002a5054a08804a0803413001bf48006080085902cfc880b8b5453800300800373360ee88054080116900f360800e0800329042e848042311bc0007c081e797000a6880d804132800ea0802a83004b8480185eb2f4007408026d5010de4805e0802c87011550800c088e8c70000a8801408001f70cd390802e080051708006c500549d004a080016f012440801258b26c001e0800ffd0031a0806008001e7023120809a0dd5ec02000bee94043e09f830021c0803929000c08803a0806d730005348036080008b0f0cd8802a08031b104a37c801408022030ba38c8012035c98002e08013af3cac74801808007db0d15bc80f2063068009a0199d40072080038b024a50800c080568d00c97880440800f4d00137080244b7ee800180800b7b8b4d088016093c70900000c804a0800cb30176488004026490002a,
  0x6b48ac00660809ce90003f082660819963000dc48016081ada30021488050036a8806160801b2300807c80500800fb5022d3c802808007e100ba0c800208013af001978804008000ef080016f03a8a90032080462500069480060800139021ea8800408004fd01722080500800233117d00800a96f93c001408020110a1cb4801008000c1080010d022c2d001e082fc93000078800e199c4c001e03173000b8246de000388e72d0001c0800c9d001a28803e080163d002264803a0bec38000204c1840072272260008e0800b23037c44822808017a5061fec8008415f3c01860800fa317d748802a08175e5000274800a7d9070007e080136d0162b4811a080002f2c2e0080fc28c03803e6080044504b88480a0080026b5a67d480027cc61800100ae2880024080572300c150800808279f1000880802408024b50affb8800623b6840036080023901dfc0801608001fd5d4d64802082505c000a08001b100bac08066,
  0xc1dd480036273bc400b408baf4d000054800c080005313914c802a3caf3800780802a4f033dc88006d345bc003e080097100e920800a0800a39001f2c802008139c9002d1c801e06227000a00800049d889d0802abf247c0044081ac150001e4814205607000240800f590169688084080438b01956080d20800419007494801e081626b0003008074080179f188948801608078590016bc8014067264000a085aeb90002d0800c06d4580024036030008c0800d8700c808800a08001f740ef24801e08fa405000018800c0800ddb00a410801e081d72b0014648050080713300085c805208017e901af7080a80804b25031b00801808001f308002ef02d9f1000e080d34300072480a004bfe4002a080007f2d852080080818b0002e0806f830008f4801eb11b48001208007c900defc807808023c502ebfc80061b83b80048080008908000950faa2900bc08018c101ba9080406da4f0000208a300900003480460802b55004bc08012,
  0x4e6c0c006c04aa0c0006080240b10ce18802408000d3011250802c080178d100498805424f550002e101cf4001a0417e000400800e57006f60804801c4d0008435b75800380801f1b00a8b880160848adb0001a48014080028103604c80c0080283d0136ac810e6a4f38012c0806d0f0007108028080248503f3c0802a081161700042c802c080038b2e724c808293d4d00018083383f000060801e0801279031b0c801204b00000aa0816cc10000dc800408055d900072c80c66b1e2801ac08014b71f784081020801843040904806a3ff46800504c2d2800403f0f780066080a5df0001a4802c93d22c002801c47c003608032b300e598800608034450014348038222e3c00dc02dd5c00840804dcf00036c800661a8200024031488007408000e5080017b037ff1031e080032b0060bc8046081c05500097880384b503800be04f0a4002c0eb48400a6,
  0x854e5100008c80ea04c370005a080b45b000ddc80ba090f8805b608062d700054c801201fab8002c1f2560003002bd8000160323f400ae08030cb00076880060806fbf00582c800e08003df417e30800408003d700ac6880780427c8013808001b708001bb0578e9000e1e60c400405d8f4c00f20f9d78013c0801ea103741080020802b7b000cec80060810c3d000b2080ae06dbd4002e0804d650054a8800e080d531003004802a0804627009418803c08003a10367c080f4cae2b8039249f2f4003408017b90342cc80b0152f840016028bc0002401ba380042080033d5000f4801e3bb638001e0803d430170f480ce030b60012a82518c001a10f3e801c008003df1d84588002080ce510037c4803c0800623010334803008000df0a17bc801cc9fa2c00c0080079f0249e4806e0802d0700201881d4080007101f7c080c6080800f00117483a20800dd5004a90806a,
  0x801b731bac38802a03df44019a08063c100353085e20a0684001e522c50000a800a5400380630040058081fca3000594800c08000b50752dc80608074ec001808006650345fc804a040520014a0820e0d00019481b4581cc4005019a2fc0010092ff400300816237000bdc804263ffc0003601f974000c080092b0993cc806608018ad07f77080080800b47039260801e67226c000a085890005a0802e030193d480620bf138000a12aa7c004808000d3add39c808a080006104f3e0801e08943490000cc85c0c0fbd4000a16afd00018175c200050ac73c00006d6ae0c00221c40100030053cd000080296800186180001d0a3ebc802a05746000a602b0bc000c2a678c003c080090711fae480201189fc002a0800859002890803016813000580800529056d60800c1cf6f80062,
  0x835a73000078800c0800239040a408044080014b6872988004c5853000443809680034080010101bfc082e208086a50094ec8044023f8c001e0801aab000d48802808108b3000e8880e037f94803d0080003d0800061061009003c0800eb715d83080327db34c004602a120000202848c002e080015d054cc0801472aac80024023f900022cf29c400f014d9cc006886962c004e08002810148c08078100002b08000a313993100ae03626c00460800dab199668815854d6b801c608004cf005094805608000e3080037101030101ae2af48c003e08019791e41c8800c0800493004e508064032dd800440800b237b37c080461b16ec003ed2fad800d2288824000a032700008a01d6dc01080755c4007408f53bd00001481de080007108001c9025999000e04483400300e41c4000a506a18002601c18c000a0801777004c98801a0802ba5004cb4802e,
  0x13c30c000c95d0dc007e080214f000b90800a0808bd500747c802a080051150cda8802a049cec001e0815197000948802c0809bf900b00080701813200174080189b009bb8813407a3f0001e0800061046ec480340806c7d0003cc80501ca89400be40761000140cd738001605762400440801c190b47ac80760864d15000258828e080035900eb44801406344c00241457e40034080c93d002ff48066080e2d90069a8828e76f044001812d6d4002611f5d0000c080294707ceb8800c0800ffb06044080222d8904038655d6b0001208003f5004ea48018080080505f11c801e08007550bab20805a08629a50000f4800cbac34c00360813a1700042880180298e8004e0a4894001c08dd2c002c053744005208025430487c8803008053fb01c2a88092080d1e300133c81e0083418f0000d4808801d1fc00240800e8704b6cc800e080556f0004f0804c,
  0x800cbb15eec880180800a9700b268808a01f914000c08245890005c4800c90a0a40018113094007a08001df080027701a36101c0080e159005ca081e65ac3cc000e031318004808019a3006ba8801602049c001e2bb90000560808f5900025c80100801d4b010b0c8018021d1400060864d8003c1dd480003c080a39f0059e881286641f800be080058f1b70748026019d30005a081378d0007348022080080f07d32880aa04a404007608005510800577004e49003c0800065033cc08062045aac0042027a1801665c99c4010a0808dc5008a588084084170002a0803a1f003e5c80c608000bf03601080120808951001dbc80700800161080025f05c79d001e36e6100036080091dc4707c804444f3bc006c080611b0079048138114184035a080138b00aa00807008000a31634a08084080095f032ce88006073d340078962ae4000c08029a7008b14802408000f1080062302163d002c,
  0x71ee4004609eac0000c08013d9042a38804e081a8630004748044082c91500010c802e02f89800420804bdf000dd48066080b6590015a881160850f030001cc842c0e7f8c00ac070f440302266fd800120807fed00619c800a080157d00a74080860808ef7000364808208004cda16c70800c083dce7000048809c741c60007a080065b004ff4800c0f07c4002e0801c4b0011588080080b821003b6880100c7e78001a01dbdc003a9597300024080009d080013d024769001e0804a03017a6c801e082f2810003908018080016708acc0807207917c001a0ec82800420803e8102a84480402cbca400ccc63384020040294c00ba080009d080025f071a990094088bc6900003080a40806fd7004b08812c080152b0c377080de0805ed900099484386d561c00180d10d4001004c9a4001e080033b02e69880260c883e9000004802408001f7011b04802e02d2880014080676f0020008004,
  0x5829c00181a358c00d808000e307c5cc8168082cff50003b483ea0801f7b013f3881d64d266401426ef3280122082bd7d000b148034628584000808049df002fcc8006080da1d0004908046038d5400420805c1d02c8e0804a080801500b70480060800e5d18d540803603d90c002ed15de8004a5a69ac001608063670008e880080d43f80042080d2a300011c80040804d6b000894800e2d3400000a0a496400628481b8019008005ad00fbb880900bbe48004408008f500e1e0839008001f70ae040845608029ed0010c480d208010fd010c90801c44812800060813a2d00147c801e0802a5f000b10803e0c4dec001c165264003e08000ad080010f1a0cc10004080e7df0001f8803825ce98007008173c90000a8801e0470ac006e096250000615b20400360800a8004c080f679000cc080022d8584003a04c698002a1df5ec0014,
  0xb4d890000207ef1c003c08000ad3298ac80a8080e9e700332c800c60793400060803db5001f00800607bd24005a29d1400006030a0c00480800fd9018e9c802829d2ac000608007cf069df8802407c5000024080013952e018807235d3e401da08001af01026083d404499800de020ef40028080089bb4cef480180800dd509b8ec8014080ddc5000394800a082739d000600806e081e4c1000d1c802e29d94800a40800eb7035d80801252a80402f8080dd2300081c80141bfeec007e04c8b800041000035723fc0806c08000bf08001513aea0900320800f7f00125c80401aa6cc00240801549060c0c800e0807685000ca080220802f57002cdc80240806f8f0129fc8050080148d091c3c80780595f40006264698000a08003a90042cc800e083ddf90000888010816ac8001e0806997003804800e080dcdf000490809603109400b4a9c304007202b3480136,
  0x83b233000044811808089db004ecc800608002d70da83880140800805010cd080040808c3900058880621fa6e4008a0242f0001e0803b1102e1fc80460800377068e388054080008308000c13cf4810218c47ef0001696e2a4001803a43400ba08002e37c218080ea08004c704bf0c808c0801471001a24807e080e933000e388052b1cf6c0048040944001e08091ed008208802c0f66b00078080018d00d6a080e80b3970014001e55001480a5900004808e710012e29a13c00ba080033511d9a082162d523401f0086a31300008480022d8c500028052440002c0802f4d013cd880361c05640016083942d0004b0800e08009d9b6000c80280432fc004e952c6800960800551002ba48006070b300054081ee35000a38801484154000d8293b30000a08024850016a481dc02bef40172492a2001d6080071fa0304c84180804bd90024e4808a,
  0x38c10c009c03ed54001808028bd023bd4802408128890019d480680524ec00160b8e48000e08ec6f500002c811e08002a1833e208012080052f093fb481bc7eb04c002a08160b1000750810208054c503590484e808058ff0128bc809a080085d15ceb88050393a18001c08838570000f0805a187eb4000219e248006c20000073a354080b40801cb500be78803c08007519f11e0801808008330055d080100803659000690800e3c1dd40022024990003e0d8c5c007c9d2834025e0805a01009d80804a074854001c08012af00e9648002b2e2500058080201b15990080120491c4002628b7f0000a5a2a8400662b6290004a14bd2c000a0f8a780018080031d244d5880a4bac710007804906000580813381002df0802c08075800120800f0700160480b208001fd02f490800808003c7649a008072080033500edd483660800ab5022eb0810e,
  0xcd61c00c00859b5d0000dc803a08009850156d8805c08002bd909070878c080021d080070900821900242e59b000280899b090000608038da0830008808011c500aaa0800cbd0048003806e068006408007f71263f08006091a343000024800849300c003408002e7004d64803004f17c00a2300fd80012042e04001a080007f08005db026a11003c0800175011588803c327820003c080022d08003ad027fc9004808019db000de880040ef130001208002a10ce94c8026080794b0096a081380863b15000170800a5793540042448008000208009ef003a848012023e300016032b2c00780806d25000a1484103ce11404624e4570002a082ef33000a1c80100ea4d4000e057e20001e0808ac10003dc803c0804fa50002cc801208002950061e8803c08000c108001df01e0d1004c08006f7035bc8803e24e26c0004080098f2095d4803202fa10009a080f50b0003cc802a08018eb1909388012,
  0x801db30009e0800408007bb019bd8802ac8700c000e0feff80006081c3400541cab3400b4080023304d4ec81b005295401de02c8b000d808002334656c083420816ecd000d74811a080dc310055c880c0080007108000b30b0f29008a0933b40002026c900030080103d00163080400805419006e70804404c71800663dea84000638ce300040080317f000bd08012082bd890005c4803e080064d00a1b0806a62cc9401a6174910001608034ff003a148014080a0c900088c801201ab28002408000c1269db0802208005931032e480080364ac006c0815bb10000c481ec080635f00256c830c080e243000bcc80e80801127002bbc804e080042500b47880120800761003324803644ff88015c0547e000c808016bd004ab0806c0800551316858802201c44c005c044e9c004671c0700060080051100f4b0808008000fb22e2b0802871df60000e1041740024,
  0x376d0800182cba0802d603950c019882fd9c02b8307394019e0800e093670d080d80808ab50002c0801605a6540030179ed4007a080384b031240804008001b73e334080600800083033900800e01c2ec00106bb9440018080166f00117c80cc080ad4500c444800608002bd08009a900507100140808699005ff880460892bf7000024801e0800013363000801e01f13400180801f4b00420c805c9b574400ca0800a1f0120d8801e07122c004404278400701a7fb40044087a53300008c80a008014e30047f48120261ad4018c099c6c02f405f85c017c08003b900e114802a02b630007008099ad00dd1080120802fdb00060c803808820790000a4803c4555b400180804229023b9480060803ec9050408801e2f356c004008006ad004be480d4080002508001bb1637d5003c08002a108003d1005cfd00780482b400760807e3500579080b40800c11011da8806c08013490114908008,
  0x8000490c0448800c73c9400066080109302f7a480de0307e800640800b3f07569080560800a3d003fd4801c124eb4002c8f6a8c001cbbbf0c0200081b697001084800c5a99a400400809397000204801a05e8b0004c08003b906fb58800e08908150000d480ee077be0018c08001610e7b2884b65b206c006c080057711382c800808003b30811b4803001b8cc00480800a1f018c7c805208011ab00a26080080803b53008a7080040801b9d013c9880ba2bc08c006c066ec4002a080da3f000168800e0b7391f000004804608000a7092c40804a08004eb32e3fc800c08075b901537480360801faf06fbc8800a080a6c100053480320773f00028080010f080015b17d4e1000e17225c005a0a36b130000108018488a20003405a288003c0808bff002a008080081012d000100816e080669b00b6a480060800aed0018e8801e094a3c00100832fed0001a4801e1d6280001808095bd0002708014,
  0x801a030011ac801208001d35ac198803e04ca140048c88fcc001e02b780001808039b30009d0802417c588005e097ab3f00000c8050080195101b68c800c080644300035c802a2a02c00012080001f080354802807b2dc00723199c80018080060720dc48807208814c006208142630032f0805208003d101dbbc812801dd14000c08e3cd1000064801e08031430135388064080003d096f0080bc0834b8002e0f80c400240f4d94003208003350a7f8080580801e8f003e70809008005ad1aefb0803e13d98c0012082d1970001d0802ab136ec0010080244d009c54812602aff0005608167ad00157c83dc043b24003c080607301743c81b00874ec027608276fb000168807208003a90069cc800e056a880034180000d2187c0808408000fb0136f8800808618d9000118802a196bec0012cce9300040022d10001a08020b90079cc800408a4c89000054800e,
  0x86f359000030807a0bffa4010e0804e530029e08004212bf80006080004708000e512cdd500082c16ec001802791c0016083e129000060807201f08c0032081a7a90000e8804208039bf0012dc800a022e0000d21bc95402a208078d900042883ee20daa40036094770007a08006d3006e8c8012105ae8004c0801c8d00c96080120398ac005001aa5c00d008004ff563a9c8012080016708001a5051ee90018087803d0000a8800cd058d0001a050c6c003c16abfc00661ab3d80030080044f1289788070080107900385880388c0378000a08003010085748050ccb0ec000408209dd000114800c0a611c100000c80e00800fef025a2c800a0802d490184808018080afab005c708024080c81d00013880a222509c000c0809d6100ec34803c0800d2d003774803825244c001801c9fc002e04ff08001a02749c00640800035080004904f195081e389800000a,
  0x4346e00076080305b0096cc8002019b1000d0080042d51975081680800061080006716554100262e2bec002a08030d70007a0800605713c005406ecd40124080164f00194480ae0800cb30ec50880180892fed000108806201d18c004e045e38008408009ad0025d080120e0be4007877fbe4007e0800a3d04ece08100080bbb100096080628788340018080044f00548c80120ec6f80084083500001c9ab258002669be7c00600afa6c000a030858001809ba4110000188096080130d002fac805c0803c1100094c81fe08001750359f8819208018c1009af482e60800185c507188170c0bc4800060818235000314806a08001b104aa188008059048002e0809e5f00159c801808013d513f5e4800c3b78dc00240cd3d4003c0806ff7001a04805408018a700441c803208001e7009908803a0800ed100ab0c80060ef1d800061a418c002408021c704ce3c8012,
  0x8007bb0e220c805c0800ae7036e8c80a60804dcf00b16080200801633044a208064664c980002080303b00846480a07e1adc00b6082e1bd000068809641b18c036020558c00043c810c0032081c549000310800a0806d39003d7480bc0805c6f00d37c80dc1cc35c000208098c30018b8816e083e76b00004481f80800edb04939c80420a7055f00000880160d9ecc008a08fdd3300001880180819f750011b880843a9a40003675bab4007e08006850081788018041e98000608086ef0007748006080217309a0b0801e9d676400480800d790099b4806e036cf8004c03e910000c4297f80018cb46a800060802c77003b4c8012081ec4f0002e8802c01fd80003a0614f4002697d6c002bc0875dc700010880a4080227f016900801c0802da90047b8806e0803cdf01502c801c0801bd9004cd4800273efb0002808013453efee081860806da500b52c82dc08165050000e4803e,
  0x80040f009be0809c2a4e0800060803437009e84802808e31a300003c806808010a306163c83120804ed100f118805408480a900013080240806c97000398807c08102df000210801e0800b47004f448012080a7bf00135080a8080028100f000805068236000a00801faf1690e082c42ab208009c0800abd4ed7a080301953000078082537b00015080260373ac00e8ce928c00143ce534002e080023309d41080060372cc000e0801ecb001e38805a0806bff0009048006080050b0ceb78823809ebf8001e39e31c021ecacbe0001e0893da90000bc8006080016f0e0858801c316560004803cc30006e0822a750001cc80308d70f400ba0ecf6000600803f6505b220803008fec0017204713c00cc13f4640132080146b0089a0803214537c0172080f0670010c88060080f9770001f88044341bf0000603cbb4002833663c002c0803fad05ea0c801c,
  0x809e53000544803001e1340060020ce400280800e4b0015e4800208005cb01603080b20cb4fc005c080002b4da10c82aa0800a7f001ce0801e16c8fc002408006c500be4480e08a1e8c002a32f1f8000408000b3080023b087d810020080555b00064080220803cdd00cf8480504ecac4004c080022303ddc4804a080b0e1000610801808006cd0eb400801e0e2ba40042304340004008045bb0023408048d8b85000c80aad2000f008073c9001040808ab41604000a081fb0b000d08803e08003052ca2a4801608018df03d6b0806cbf3088000eafe3ac013c08000ad01dc7c82420801229027d00847e0801ab10108e4801e080c6dd000b8880420814be700063c801e02731800501fca0800b408120f5001f00804c08000c50fc828801e080f6df004e84804e08568a50000908054070ae8007e082aedd0000e48072080004308000fb2e9c99001a0803079005624800c080090542cd7c803408008ad53ccc4801a,
  0x2d93ec057c3b5d1400960800959032fb080168aecdc009608013930076f8804208009ad01a9dc803e080a7b1000b48801008818a500004880180802d3b0015488020080009515a8288028aa14680006080349100c24c8066053580002a08012df003b64806005832c000e0804f490038f080280855000032080374500fcac8046080c77f0003908018a05c6000360dea2c0060041b5c002c736c940046499bf00030080393d063c90800c0800e5700cd9880200829a3700009880280800e95001f388050a4619800128ac934001c2ee5dc015645606000b6085664014a07e2e00358099750003e549104004806121c0004bfb974002a08194e900016880300834c6d00010880b02e6858004008010af0414488014080894d000520800a0820345000444801477f17c010608009772ac76880f00800d3f244668804808003373ec20880f2,
  0x8005ab003f988018080086901338880220274a4000e081a1d30000b8800a08178e700024c80e4258ce4004e116a30003e0800d79002e04800a080004f4a57408012238b0c006e0801de10028c080900804043001e20804c080201d0232c8800202df8c005808010a3007cbc806008067ab0005f4807809721f3000024805a0824e8100009080c6258e1c00b010ae040154080b85500384c81f40802b6d00f8548060080028101f8dc839c08a423d0000ac81000850fab00005480441f897c0012819f700046030d2c000e08cf98009a3b208c003679174800143423200042084289b00023c805459006c000a080a355001da0803008000c7033540806e37922c00b80800bb9145284803008003f100c78c8042030db0002a2e269c002a083e68004410072001360723e401760835c1100005880100800a31003f4880140800ddb057940801e0b183c00a8,
  0x67a9dc0050080610f00cc9480040fcb0400081e80d4002a08006df944cf0800a01b1bc00020803775002e58800631757c001608cf87100006080c808013f302711080f00806367000b30801c176088000208db1400780803ba5001ef480840820d47000094804e0800883066c2080a008569bf00006080785f439000b4080be2700058880fc0801c3301bff082de08112550036f48016080025108002590091c900fe08007cf280544801e06e890005e02643c014003944c0048080b6a50009c4805208000490c270080300801ead09042080320800c0b004d6c80120a7bd800d20801ac900a81c820408008bd08948c8022080009508000c502611900060e74a400300801dc50fbeec800c01c7c400381019cc002a03862000120800dd300399485dc2e0aa4001c0801edd0009e480061acf40001e1f9404001e056f58001ad03414000a081600001208002510672cc8002,
  0x8004a3009428802a08ae3c0030080177b009aac80700827b9900006c80960801afb18e62880145af9a000180800a9700155080180c368000062826440084589a4400160516c00032084ce49000074804c6bcf3400540800655008ff480f0081e39b000264805c100039716aaac80ee019e18038608099cb001e74800425428c0014049bbc00fc0802e9d03415c80fa0800025368d008020c1d0c0000a08004fd0080f4800c02f13c001a080008b08000e903b92100120836b210000c480c00801619000d8480300276ec0286623fd00008080102100a1c0801208004431982b4800a08001a300a398807203411c0036097f08001a1c5554001c7e8a5400480a00d5300000c8008080ca9d00259c814a080d32b002a38802e4b540c0006c2d750002612d9e40046082549900019881920960cbd00000c80260800e3b004a7880660811b37001724826808040670547a48288,
  0x1a848007e0812211000c74809c0809bb10002e48130080107b24020480d21134c003bc08cdf9d00002880280800e21002f588020080009508004a9075e7900280800de74f00c8808a2608a400c0080344500e0048074b4a8bc000c082744900060480120a646670000108028d271a000182d67b00002080162500ed74801e02a910005e3bbc740032080cae5001e70802aa904d40036081286b003830805a042d84012a08002230695e880d408146000a60808ab50001a480140802d43081f4c80780848ccb00008c80fa0801a2d001ab88414b4b2e000b00801421008c00803c0800407023668800a08001cd00c33c800e1867b8005808010f1004ae8801419e0800016080042d89279480601ab5e40012080016104473080600802333000810801408496eb000088803c08167890004d0802e0b83bc0008080022d080040f0122cd00900800a7505b574806003ded401785ae00401da8b33e0002c,
  0x2a502800ae082364100072c80020800223007f588012074834007208017330026e080a20803c89000c648274db3a1400f6362d4800c223f144004215c8c0001e6bdb9c000408008db06918c8080033c5c0004080429104b5f48330130d94022e59a3780054023a30000213e1fc0018080a1fb0004cc80e208fd1ff000018801a0e1334003c7088d40018080955f0088b4807e0840cbb000140802a94283c006c081721b0023148012080187d00115080421ef19400d60800b3f002c408002080cf7d0009ec80169081f0000c080055102b69880080800e6b004ec8801c0800c890393f0800e08fe2d500005c80304230dc001e08019c7002ea880300e8dc80058080214901d6b880980800bc3097b0880300813d930000b880ca08008c30221dc8098080c95f00443c807e72d17800220f225c021815b71c002e04b4c800320800283008a048036,
  0xe3364002a05e5c0005008000e9080018d0abaa1005abc846c00a808001f708003550089bd0124080026503228c813e080041b1a98988030080044f005c28809808000b5073ac880360246c4017808023f30060cc81ec61638c00561777b800061aa97c0046194af00038080124700c76080764739f4002408001cf18e8bc80560800a75175c0080120829f17000454800c0800fd301c0fc801205192000b81efdb000960ea78c002a0c165000f8086209f000040801c34c2180030110838026601d4ec010e080065500e5c08264082ffc5000308815c08000b3028940800c619be8002813c1e8003ca23a2000360f018c00143ba65c002206805800300837b1f000618801802f1d8032629917c00a208005f30916d880100804717001038806666a0440012080020b449bc8802a01fcd4008409cf8400ce08368690001a0804c,
  0x34305c0012128c100020080bbc9000c108024080004908004c709b849004887bf98001c081f2bf0012c080080818a87000110802e0805491001fd4801408038e1045e6c806a082c18f000348800c0803ab701ecc0802a36e724001408001f7121ebc800608000d3533ba88142080c7bb0004bc802660e168000a58b024006602713802ba08c40d3000014805403e4ec0018080011909b9b480d60d96b00084118bd80012080004f2a8a2480b60801931051398809c080092b0feec080fa1231bc004a5be53802f2a8881400a408003d10424548030080281f01b47c800a08005e7017fe88096080377500198c806870864400d00800be902accc800608152f3000750800608068c50013bc806202f6e0001e82b6f4017e0805563029e9881940800cb333ca40806a0844d0b00045c80626e5568008801e8880018076c98016e080e25b0004d4805c08000bf4e884c801e080871d0007a88082,
  0x257114016c08007cd6002dc80c20e7c1000240802513009248801208001fd00b704800a08c7775000030802008093190001d080ee080280700a644802608000711437c88040086ec470001f880500802629026ed880060800ceb026674800408006a100b10c801a080027700a7808052019d4c000c081a9a100078c806e08016330021b8801029353800549847e0059a08016d3041784811c0ce4bc00660800301080045d014bd9001039bc28000e0800b15006424800a081041b000228801aa5ce54000a08010210573f08026034b1c00180d8cdc001c08074390003fc80aa024068003c080044302ca108016080296900384c80147b95cc0024da20f400161aab58000e0801d4b05248480548011f4002a0ac3f000280659a0003008176270000c0805608a44d1000034816203f71001da0810e770017bc80ac93fa8c0026088ce5700003885260806c910017ac817a081b7cd0001088042,
  0x5cb1c400ae0802e570020888032020d4400ba08004cf0092908028078f0002ac02ae88002c08014d500cf70802e0801d09001224801a08009d94a9d408018080033701691080060800653002a4480120801d35013460809604a4c400104d5a4c0008080010d0caf54805808003c702d12c800e0369680028131b0800441c68e0003a080118300468c81940791b4001008005110ad30481020800fb500216080c85d7d9006000220900012bfd9f4001659fdc0001e050f7c0026071ee8000a0824b470000e4802055d954000a0811ae500363080540db07800fe084483f0002148048081b4f10010ac800ac03f180030080286702e4b880020bbcb40006080007f4a12f8803a11d1ec003c11f73c008c07544c0160080268f021444808c92188c004002b164012c0800c9106a95c839c30219c005a06190801a6,
  0x25d3c002803788402ee08021dd0296588084045c3000500b995000104ed890000e0f26140012056bd0001608039a7000444803ece0ed8002406bbc0003c08018f5006248801808045bb0313b880120a15dc015a0801b2308cc40801a82537c01da0b3008001e04808c0064080091d00381c800c01bc24005c0803f910034548052577620007e080f22300012c80d401c77402b20d58d8033c0470e00004080161b001038801e080a9fd0008c4805013cda40046080099b0c087080426965f40012080009d044dd880060800419247adc804e080130d0417608062080194901b094802808a9d2f00003c80300803bff009bc480e00835a010000d480fa08ab1d300001880500a0d69d00000880704461a8001a080417701241c803a0e55300002080e6d50027ec808208008bf06bf58800e0216a400760417c000483ba5d002d6,
  0x802e2d0009fc805c080dae9004804802408000c110deac802804734c002a66ad40006e0825ec000a019710004e08003e528e81c800ca70ab4000c08011ef0224948012831360000c50f0b8001e09ba24003608ba413000060808605bab400e86edbdc004409fab4006009bb9c016c080013900cffc806c29679c0018600b3400540234e403124779f003a801fe00002c086c17b0001488018a648880052080038b0109148020801a64001e080018521c86880de0807d4500028c8012481f88001c44e44000201b0a00001208acdc001c02e4940060080411500f87c8044080223900655c804c5bff740020073654003008007cd012cd4802408039830099dc80780803481001b04802210ab6800140800d8717ac80803601ce14005a080035b0067a0810608026ef0005f4833025b53400c8,
  0x80bc8f000a008070080021d03d1a0809c09bae17000018801e08008511a5a948014030d64002401e4dc015009057400040812c47000b34800630e32800620e2b8c002207b780001a0dfa6c00461b6b40016e080321500075c8018080602300ddc4802c080cea7001b74800c3cca0c006408006c5083454864e06156000500804c01001dc0800c0a90880012080134907ef5c80785b7dbc00180fac640084146894001c08040f704260c804808000b5080042506780d008008038c906d7fc80e20801a7b035af08048080d7b3000b40800e14e324004002991c000208048e500a460801e02641c002ab28670002808003050e2ec081681b85b001be0caeab3000004812c03cae40384080b8c7000a0c80905e52bc00240804fb700056c800a081133300130880fe0865a970001c4801e7f8160000608003f504e22c8040206d9c000605c1d80072,
  0x800b7b0afbb480544d112c01409f3c04029a084055f00006880f60809985001acc806c14d634011208002ab08004b100ed6101641ce24800c00803745048a5881ce0a0b5c009622fe50001c0800a610090d8802a080080f24f0fc802a053a90001a083ea7f00008c803a098f30700001880660824dcf000384800c0800e4b06b484801e0892c8000c155c100030024c30009e08008bf0026d48058080016f012684802a0818c01001d1080300800b2973d6d0821820a1a0011e1fe99c000808048590397f480180804eb3002f0c803a0800049065130800c081da19000fa880246f2010002a2841b40068084085b00004480220844f5d00019880fc0800cfb03b1f08392080afa300031480120800f4d0048888094080075172600080300800119015a208074080015d67bb98803a080051b033c6c805608009a98037c8801008de31700001880265b901c00b208018d902302880aa081e287000604811a2ff7400120,
  0x8009a363d6d48032204a90000a04581c0068061f84021c0816903001f4c80c60800ab5016f1881721797b4002608000971111888082080526d000a14800e4aad780024080015b08001fd011031000408001390242588050171d48000419b8a00090080051700bac0801a0a89ac000a08006f10083e8803c080046900840080a2080428504770c82b40800d8b0050e4803008004bd869534801208002ab0060b080a6080c7e100051c82040800acf0148d480f008000a3080015d1c2f3d02bec8cd6000263e5a44004e0816bd30000b8809c08004ff00f200802808a9f00086ceb414000c03ffac005411ad84002e080051b00e8f8800e08000a3119014801c0803c0103de9c803c080156b0360b4822e14fbe000de4a7f9c006608018eb14efc880180800e57008e688074080f2ff00094080243f48c8003c080003b15d600805e2d024c00383a9e2c000401f95c00621904f80052,
  0x8004b15c57888008080b9ef007f488036080065b0229cc801608001f34dd8d0817a02b0a401346970940022080061100ce7080500a6fd00058072720008008007730163a0803c08004e1014ac88030054cc8004008c1c21000048803002aeb800e408014cb013020800c0817ff9000f78800e10e164001c08118c7000aec82a809142c00ca08468e5000210810a081ad11001d24807c08011fb05790c800e080b53f0009e880340800be900dd40804a03b88400ee504810001e08058d501a36481042e21f402fa40ec0800360800ef92fd9d4805208005990444a88020080340f0793788016081f69300158480c80fe05c001008000650651e480301ce48c001808016f901794c800c08071ad010a94804208003350120c08036080077301be1c8038128c0c00b80b3ff402cc0800b930377e4803c0801517055dfc8036290c78006a08000bf08000df025ced0008088204004608006b9002cb8802a,
  0x43ed800c008011a716789880ae08003010717e48188080692900d46c80a207e538001002cbf800a408000a70b12c0804c0800e4b001b4882d2080417b000adc801808000b5080010f2ee0d50006080016100d408805806e80800aa0bf80400100801bd10619ec80240384b4000ed50740005e080040f069204800e0800f67005998807808007cd003ff88070039858004e080033b0b798483d2080821f00ac08803e08d5d07000074802a080259d0056988024080075700eec0804e023f84002408002ab0ab434809a080065b123648801a21cb14000408027c1001fd4810e1b0f9002d225691c002806be2c003e080002f08000b506c821402409e002b000008809c08016af00502080040db978001e0805a5b01140c801810068c00200801a4d00500c800608002950399e08054080032b13f3188096168524004208000c50e5718801c08013f907b3f08066080006d05a3fc816a31573002e0080029304557080fc,
  0xa486a4003608ad915000018826008137c5003638804e7e0044002403964c00365bf1d80010080a1fb007758801e40e4a4001a1b5738003a0802a2f0082ec80c8080080500b5dc801020037c001a2ef90000840a11f39000008803c472280005a0a285c03a8081e2a10002cc80cc08001af00d894813808097a500089c804e0835d8003c0327a0000a080e6c5002bbc801208030230093a8801e08100f1000294801e080ef630000f080480804d65007c208006080495500af7480060ab16800c20800949d0b1cc8096114898018a5a53f4000608087c70146e8804a0ad6fc01140c952400f60812193000310807c66d728009003ce28006008004e10f25c880ec0801997075460807612488400304a6b2c007843fe54000e08015cd002368804608008f5002334806ccc5bec02ae08008590102c880180809cbb000518806a0800a7500537c8036,
  0x8001010800397013249005608000b5080020b1078cd0040080013908003fd00f5c500421a83f800120745740002080215b001450804e0807fc9000ed4801e2240d8014e0232740024083bbf1000114800e021178020805b78800740ad56001ec05a988019c080023b0927f080800442f0003408023bf0766c8801208000973e3d84814a080004908000710af231000e08000b3080015106ed1500220801a170039f0802a080dd8700012c80200203a4006a08004270607388110898b68006c0802719000bf0811e03042c0162080061f929790802a080004708000ef757c2d00360803f59007a108042081dcd5000c6c80025c6d28003c08003a900c6b0803c01b188008a0800f1705a49c80f408008ef030f548240080006b08004bd0390e500fc234c9c00da06c890003008046d500043080360801b6b0060348096080006174a7d880a6080009d02804481e604dc400014564c980076080647500183c801a08019ed000b088006c9544c0004,
  0x92e0c007e0804297047878830c0801a2100b990829a0801cf300094c80220808dd900349880a8080474d0005b880246be6e0000c08000a308716880300199680054027000003e0a1d5c0012147860001cab547800360a5ccc005a080029301e2288018134658001408030cb01ea10802e3619140018084edc006008092a1003d7480300214a4002a08001610e577080900800061051f30800c026fe8006e64292c000a08006a102ee788026d82a8c0016080051700ba9080543ba7c8005408042f10045c0801e60b0dc0006080fe410003a880a408b190010808002d7007ba080e4213b08000a01e03c002a09837000740808ecf0001d8808208005f34e48548050035aa4002a02431000d208017a5001a5482e2478328000422a3a000a809321000080802fdb0011c0801e0807159000764811807b0cc0006,
  0x8015290020a0804e0800269007314801808004077868f48042083b1130000f0802a080163300129c805c02a104000a1bad70008008088a5000250801003f5d0000e080024b0e3d4c80240298ac008e28cad000086cf500009608201bf00013c80040802d650043a480142e6aa4006035ffcc005208003b9038f40801411721800286c15d800120fc5dc00540b3cc4002409a9bc001a08007bb05b480803a0814f4500063c803e08005fb0035b0809a081819d00035484bc080109135c67c83601e432c001e08005cf002da88008041ea8001295f894006c156c140040080008308000a704020d008c080245f0b4ed480ba180e5000360800f4300f11c804608000b50800107027a69001214d1740014064d0c001201a498006a0805fc50108e4801208009553032d0806008b09cf000090803e1186f401ec08002a10800481008c6d00462252100024080258d049de88122,
  0x47d2d805980c0d0800180982b0f00001880424a82cc0024080008902b5fc800e0808003000e0080122b6c240042080049d00455880340845b630000f080080801a2f0978208034b14068001e080021d06cb4c8044080235100186480ba112e40003008691b1000220806a061014010a080023b080025703cc69001079d1780044abacd000060800c950209e48004080f5470041f4801a1a0d98004c08001bb0b57708018043ec00006034fbc00306214bc032cbde6ec05f80a5aec000208a95b90000288034,
]

theorem S0 : RSFrame.seg 52065146000000 52065146997032 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400145540051051550115450415451011555555455451451551554515555554555555555551554414555554555554551555551555555515555515555555555555551555555555555551555555555555554455555555555555555554515555555555555555555555555555555555551555555455555555555555515555555555551555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065145991808 0x0 D0 7576 = true := by decide +kernel

theorem F : RSFrame.finOK 52065146000000 52065147000000 52065146997032 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400145540051051550115450415451011555555455451451551554515555554555555555551554414555554555554551555551555555515555515555555555555551555555555555551555555555555554455555555555555555554515555555555555555555555555555555555551555555455555555555555515555555555551555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065146 * 1000000 ≤ n → n < 52065147 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065146000000 52065145991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065146 <= b) (hhi : b < 52065147) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065146 52065147 RSData.cov b hb hlo hhi
