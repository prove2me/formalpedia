-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065336
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:58:10.835613+00:00
-- url     : https://prove2.me/submissions/3995a200-bee3-40d1-aea0-7068a7a10eb6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065336. Every even n in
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
  0xaa768c007e0289e80006321efc005e0411f000420825a470007ec8030080043f01cf14801ea548900114081439f001008800268afc4006c0800b8d2997c4804808002950136dc800cc4b424000a02037000200801bbf04bc50804608027d10232148044032d1c003a0b6b9800480800251136188800c080006134c440850608013871719d481b60801bd1032ea88046050a2401d0b98e14003408001a50800295017905001408047cb0011a480227b4488005c01b0d0002208000c508002d705844d00120800241063828802004b958004008001df1c0d58802c09308e30000108010138090000c080013d0254b8804a778c0c00d2ba5260002415f298008a05f95400162fb548000e0800071035324800a080076d0087a8806008000f1080027701e8e9006c08d21e7000030804a08001cd0f8f8c8046052470000208002090e35f48004080041b021834807808019a3001ddc95de,
  0x80045d0cd3208014063d58000c03a8a000e8bc2890000608490fd00003c806608009c722ea68800c0800427080065300732100f8080033b00ecb08096080052f1359a4804c0802e39043ee4809c3db3e4059a08023c90066008066080006d14975480188e674c00060801b91007b48802c13cfa0001887d0900018026bc000300800265241120801c08017e90088f880900800bdd025248809e35947c005a085200700039880e8080701f001db880922faefc008e84ffa801f80f244801680800bcb4eded8804a8f5984000608057070003f880300800cb50021b8806008002f9004ef8800a02282400b6080540d020a5880940800d79138d2080065fc9dc0008082109700049480420a57c0000a08003cb3d54a4801808002ef0089dc8006353550000e04306400480808dad00086c801202c020002a23a22400a0080491901ef8480262840c0053208012cd000cfc8104,
  0x80e2c10004208032136dbc006a0e36e8008cd36d500054080148d005d688046084f1ab00005480620801349265d38801c1ff0e0003e5492ec00ca088e300054080130d07d7d883f20801d3503d064828e0800dc7493d68801c080157f00c7b080320800a1f00247c80220c6ac800187a76a8002a08011830d8a2c800c08039eb008e748026123c20000a9b97cc002008598db00028480280809cbf003d44804ec804600012097254005c080b3c50005148064080199300477c8018b0ff34002c08021e500079c80280800377006354804a08011e7009250835408040f90039e880cc08000f101573080106a2f3000300519900008100002b8da400801e080443f046ce4805e08001eb0423188032082930f0001648004080102100437480540803ff1000e7c804e2fccb800360800b570024e480ce085f0950000508064080489b000348800248710c009c0802a8b000614800a0801279014e08800c,
  0x20150006a081519700015c801402e15c001801fcc400b404e974006408083b900020480600800047113094835a08009230f9de080a8080139d1eaf50806201cc24000697ffc000120800b9b52e71c85502448540030080f7510031ec805002092c002a03c4e8001e080065515493c8034080160900168c803208009f5006460802e0d6b3c001806ea0c000e73dd080004083df000080818f550000a0801c081f2d70004c8805c811cd0002a03e00c00c6080006b030890817a0801253012c0483a604d550003e17303c00b208047b1046e30801a05c674006a2279580018157c08000c26a66000540311e8001a080aa8100042482640806965000664801608001a31256d08036081b601000114803e080021d08002e301dc19003a0aa52c002408159010002f480500814b4b00220c802e0800053080010d69be5100661e16a4003801d57c006a,
  0x8054710006b080dc08058730048d8800c14e380002a089b18300002480080800761009394800a0807af90039a880a208020fb008d0c80740800f53001ef482fa089f91900002882aa080d7830001ec803208020a100d3d0810201d2cc021008003df15fbfc802a0803457000a78800408c5575000030801e0800cb30404dc8006032208002c263a1000305612500028080013d080068301ba2100421f206c00841659540014186dac001208009d90034b8803408003d70c3d208012060c6c000622875000302ce7d0006e051454000a080132d1747e08008c92c500022080ebd50002ac80ae0800e1d041f70811c080061703561883f40813dcf000b1080f608006d900747c80ea933f3000cc08fad51000018802c3266e0005208000c507a4b480cc0801fa500bf648002080067902fda080d0146340003608c056f00009c802603d79800040800907012d80800e0c38a450000048004080221b002a548056,
  0x8001910703648028c0dadc002c80482c036408001852cd8c483b6080bf8d0004a0811a08e5f401480801471002a3c807a080046902de08804008003d10dab98800e88e77c001008407e700009c802470338c004201f0e0000808005f3005db0801e0800de700109c80701848cc004408008db577d8c809c05998c007682d568001e0800a1301f92c80060a47000024080568f0252a88006080c6cd0007bc800201eaa800ca04a09400600891db900003c8140078104016208035a10085d080461b2fac05e20807663001a40800c06b3b80020082a41f000098809c071390000a08000ad08001150c69e50020a51dcc0088080473902ebcc805608000d3028a60801c08017d5080b988024080094d0044a0807808070190017d0803653f9ac0056080276b0060888018136bf8006c01d29000047ccae8004208037a900279c8002cb330000ca08051a1005094800e,
  0x1f5b4001a080092500b6f88028080085d0061f8800208001250621f4801608002cf08003b900b7d9001408002690200e0802808009850133b0803008009ad1aead08020d61ef0000608001c90082dc801e0221c8001c0801145004ad0800c3d0f68001e0800eb700396c8026083e1470000b08046080a6c900dcbc803e080205f00cff880160800239006dd4802008023f3002fcc806431931401c80808963001eb482ee080042d02c71883ce2e303c000608034c9004240801842823000220801f9d002ff480184157f4009e0842e1500032080a257212c005801e8ac00a208288490003188002080109100293c801008319d5000654802c39eccc0018081741d00200c800c081da190001cc801208012970022c0802e03336c0032080006b1ef0808028081e04d000090800e66e5e4000c0801b2f015d4c805808004630450cc80540803d33045f3c801208008bd07d280800c02c7780096080041b00411c801e08000956510008062,
  0x1851fc00240827fe3000ce4801406917c00187cc6cc00820808bff00144080180805abb001ad081620800773002fac804e08190c10000f08030080003b08000a32e9471000c0800d790f64c88014021a70009408003590377e8803604dcac0030a135740102c3757801a006b52802fe0800c0b010a04806e3c5c800058943830007e08076690051e480623d3cd000e8080004f03d7408030082b1cf000420801a103474000a080027709af68801a4ed8ac0012078340000c8f95b8000403b460004808005650e943080020ef3540030a5305c0004020b440054092b84f00000c807808006f10202bc802c0801597021e7480a6033198008408000efc35820804408022a301883880d6093ce4005c084cdbd000164801008001b700f12c81868d12d804d607e034021609479000ac0258d8009c0805d950079e080020bf9e40070,
  0x80480b0006b480060801609006b708036022d04002a0302d000380f80c0000408001cd00dd88804208bb70500003c802c0823f8d00037c81981366c4007e08010214dd9d0800a0800509717eac801a2be9c8005808007c3005298801a0821eab000544802a746ad0004008672a3000030805408033350092e88006080060d031cd480268841500016107a9c008c08059f5000374810e02a13001ae0fd52400ae02ec08002a0801ead000c6c80e410a424002001c5ac006c08032d10009dc8100080909b0013bc804e032fb8006c0815a990000f08020080120d011090800a0630fc0014050c24000a085c317000060801208503b9000294805c081039f004a54800602130802220df06c01f208370c700011081925c468c01d42ba1940030080004f08002e707475d01860800fa70ab0688028080002508002093c8fe90002080040f1346cc8028a0dff40026081a7590002a88022,
  0x4e23b80038153d580016db36e4000c4a9c4c002c02bd6c003408015430129e480c011de7c0012019e60002c068f680010068cb8001e8fb344015818d12c02160b4110001602342400980d570c004e08020b900f488800c08275ef000200800636d8ec002808000c722875c802c1053d402da14e1580042080037301a454800e080052701a7b8805808496cd000258830c080064d194d3080a8080058103b3a0803c08019cf0009a880500a87a8001037d208006e9c5ac40010080f8d100021c800c2121b4006002477400200992d5100001480cc01c33400129ecbd80010b362c800360800251349164803e0cfeb0001cb06fe8004e0800295029bbc8002080088308ea18806c08009e3277360803a07d484011015b22402dc6ef42c00c008fa9d900002c82b84280ec0034,
  0x48d700120075370000610249c00160800c2f006a68801e2e7ebc0012080078daf3a28801e08069e5008064800e08c4075000040800a02b2cc002409c762f00000c801e37792800905e1dd8003801b2c8004601f59c001808030bf015d8c80bc15babc00b831b1ec00440826405000074820e18fb1000cc08000c104039880c80820cc5000148803c027bb0000c08003c7481bb880d0032418004e0805d6500029480620a3cd1300000880b40811f050001d08376087682f00006c8012084c66d00012080c808000611b43708048099380004e0801c4500895c806608000bf80c1e880100ab1f800366372e40050aa98cc003c0814b3300032c802208011a7008010802408003fb036978810e082d4610001ec831a3ec0c8002e1ebb14001e08000490ac2008024027fd8000c08000e9157aa080622321d400120804e050249e8807c080020b54d7408084,
  0x281ec002e5244d800b43b8aa0006e08039eb004f8480420806fd700064080300807e7100fda080107d61c00092080015b0107d4803a377fb80006093aecd00002480420820897000348801e0803cdd01c3a480620834c2b0000988286080074f004104804408034a50007ac81183f7eb401ac376c84000a0803299015d38809e1a4ff400d61b3180002a1b255c01fe0803b5f009930811c16c7c800400584b8004e0a67ac002a0801c4b0ac9f8801e0816249000d7480266c3e00000a08006072e3bb4803208038650256488030080102b009e08800408053e9033c60803c0800e1d01c6c8804408376c3000320803c619018007c626430015e0802b97007ad4801c06125400380801e010f36bc8010080148d022fd4801ac59d3800302498a8002a0800d2d02fe04806c0dd014009a080a41d0020e881cac1046c00f0110b84012c08b5ce5000014837e,
  0x800d55259240800c0800e3b006ff8803a08004d562547c800c01db4400ba081a0e10003488026080250701720c801808004fd011b04801c9962f4000805e624009c14759c00e408017f3026aa48468080063d008c8c81080800ffd00a5f48342080017b009b8080180253900058080003d2daaa080127510440018728f640006028ec0002008003d100be0080820813f0d0017348018081b00b000504803208ea6800940800b9902b44080060791c400141494dc0046080019908006d3011e8100480249f0000882e3e000f408e68870000188050370c8800280808e7f001d588146719e9c003408001cf573a14812c0806779000384812e101d20019608226b100011482b208000b308000e30798f10002307e7400ae084d10000605206c009408005cf005b4480869477b000640268c8005c0806a910011f0806c08058a3002de8800608030a902fd04806a081a1e3000468804a,
  0x80075700661c801c1e02c40006080006b0400f880062a84240048080050b02757c80120640c800660a5cba700000c802a080684d012b58807eb64fcc010e0802e5b00267082a015af50034a347674009c080062f0030ac808a08093730039b08060519df00006082bb6b0000648096020dc8009408026ef0005d0800c0f79680036065c04000e03d210006609211030000148012251a40004235bedc002e0811fcf0001e08072022b54001a08000c508001150d3799000a080004f08004b10438b50020080fccd00073c802a08004931c8ee0800a154f5c001208008e1005e98805c2b05d0015c08006ad4daa488082080017b0154a4818e5e8878003c081a73b0006e0814e08b978b00005482e805697c0032080007f080009520f0f10064080385f000e58800636a374012c0828b8f00026480240e63ac005a332b38000e0809d5b00f25480540802fab000824802e08000f10119888044,
  0x10777c00fa08007098a1638801e7acc4c0098080004308002e704513d00c60f5c60039c0f6218000a69c93c003c0800fb52f8bb48008168a64006454d0bc024602cce8009e08159b30000dc8012086c4d9000038800408031ed00063080560b303c00460c9bb80006173ae4005a721ae800060816d27001a7c81983994bc004a0857a690000e880b20aae74000e0803d6f002a2880541195a00072080668b001714853402843c021001df6c001c023dfc002a0800617009af88006080d42f0002c4800601edb00074241058000c0801ae30c2d1080480854af30001c0800608071c3000974803413698c00780801609001efc804e05ab40002a08013ed00522c8060052f8c00500747f401c20291c80004ae1e000002080fa130021dc802408009591e669480042bb6e4005403945c000c08032a70030848050,
  0x801849005d1880a80802ff9082488801208025f7031d048002038c20000c0972b80012080193300869c803404eef400d20412c8005a08054e9001254805c080014b314ce48004080a55b0003cc80020801c4b01f22080540800dc711c42880d80ac6e800a2080034703d42480660804f190020d8804e051b2c0048080133700195480300c0efc000c019d3c000605d68800b2080033700ba6c80b67abfe8003a08010a500e214806e3342b800600831e2b00005882340800265080058f00ab81004808021e90ec2708028080002f080010107f2610018080454901ff508090080003d080078b060391004a202dfc00420800b93007b2881600800e3500a938828e05fe44006808009eb01047480520201480078090a380014080134324dd3080d66db17401be0802821001388800c080546d0048b08042176594004608005db068280806036bf4000182d8df0000e0803ec302c714800c0f7c1c0108,
  0xa25fa4000408001d308b8cc801a02ea50007801fe40006a0800761075b348014045e0c000408001a30ef244801208004b1049ab8802408092b90053d0801e081cc79001944801479678c002e01cbf000060800cb3005e74804e08001f3013e1880021e65540438cb553405d6234578001208012df0246a4803408000f1031c14801817d12c0014080f0a3002764802208c160000c083791300004880240810ccd000b40801201e93c000e0806f7d000380804c0802fc300793880603ef4a800540801ebb159a808014051d2800060800e2f037afc80040800277080028701104d00204bd5340016112bd8002408020290193b080ae080254f000e04804e080234501f9c8800c229680000631e4a400380808ad10001c4803a10ebd000021d3b64001c176acc002404ce240002157d180046080019116650c83f008010fd0287ac8336080017f9d0ad0800c,
  0x84e1bb0000cc8054039ce4000e1e33980028022158000608044d7009a2c807e0802e79001a10805a0806109000e64802c080224b0064f48004032f34005c050a2c000403929400420debb800920802f75000b2c837208001a5080036d0172d100f001e35004cedb647c00d8080b40d0082e48006081d023000478800459ba70000c0800e5713ae98800c0802ccf04fc8080080800e4b030d908022080010f0712d480240bbddc0066082e97b00088880840448500036019b9c001e0f14e800140331c000480807225000230808a086a6b1000044802e1cc44001d00ad0e0002208a4ec000620349000368bc8fc01160800ceb01c4a880fc2ddc40002a0804a5700998c807c082a1210001748038113ccc006a0e21d0005406b92800420802ec300a26c831a1bee7001f20808e7900387480644de8840024080071f01be948038,
  0x812f35000648809c2db4c00006080cbd500030c808c081aa2f000244803a05faa80096022c740032042718003c981fa00010080085f671400829466d7e802903035180028b3f17800265af364006a30148800a40801a931c6900824a0805aa30069e480080804417000eb4802e944a00003e08001df0bae8c8012080006148f4a0804208008510a2ed480460807dcb00561080420803e23010c5c800e08009070035308060510590008e773fac00668f323800260801433006f8c807608003e500a5f080082cc740002233405c006e0d5ce0001208048310076848016080116f1d913080440805563006d88801236df84001e080179f030d78807c08001fd0a9c50812808025cf002d208240b87920043c6feb0800980bdcb80048081343500012880a8305ea8003604634c001cbcd83400423a5090003c0800fa705a0488006,
  0x82d96d00016c803002ee7400240800455011f8c80180800a4934d414802a080144500753880760dce8400080f736400cc080007f08001b704a21d00b20811c03000a80804897155000600acad000200817071000f70800c0801241004a18803c08018490af8e08024084bc5b00011880ae0802fdd01040c80cc08006a33af84480d6067b480110080a58500119880d6ab61ec0146071920009a086319d000024808674dbe00028053af000122e54140048080e07b0003b4800c3848f40014c24a4c003c082865d00011c803a03e9d000321b47740060dc08dc007e0801181004cf080a60803d6f0006cc812e08002dd10ddc8845c0de8b0005e0851c3100009c80560b0e2c10000088028080063d0da4188074081d4b900089081aa080362300bd4c801c080f92500393c8032ca1060007c080ff1d0007c880140800617051f80804672c2c4006c080374500111c800853614c000a,
  0x838c5400040817681000aec803608000830800097020c59000e093b3a900001c801e0267e00064071e98002ac03c24008c0695d4006c20000079a82bc80120800a130018b080cac21ccc00083c0dac0108080e07100013c80900814ae9001744803c632e9400160838393000528807808004c700bfb8834a08045f701fffc850a0806779000da0801008014711d3880801434565800060255c4006a08004190090d8801e08055b10005dc8054080111504a7e4802c080158f04a8f4800a3cf048000608004a919899c801e0b1de0003605cf0400de05b42800184c25b8010e08022bd02e92c801408006cd20a9c4802401d90c000a028758001409754000040aebe800080800a8b004ef880060983a4005208002ef01fab8846e080be5b001794840e5ac60000506eff60002850b6b000060801c990a10ac80180772ec0060080169706c8c48038,
  0x80b2fd0005a88126370d24003a280ed80012369e4c003c05d4ec00185860bc001203fb88001808011a508adc8804e080582d02e944830841ab6c006608004d5008d40807008031ff014ee0806c0803b9b0056b880020813e31000a048010080038f481014800c060aa4003208001c901853880585eab9800d408f1f5700005083960d46ec00840859fa70001cc801c0233f400182ae0c4000c34faac00240800a490029f48018080035b036f54801a341930006408187b70001688026083398b0000ec805a569608004009ac38004e03878400320800d87051b0880a802c1e800340800cc70f0a50803c61c21800b403fed0000e03be4c03ca13e06000c21fd924004c0800c95178cbc807e14656800080800281039298826e08028670d14fc813a0de86800045282a0000cd702f8006c1925700002,
  0x1e74b800300802a65033678800208110810001cc801c080009507b12c806e033640006604e28c0066080043f0217a880ac080228502529080ea082fbd300006c80ba478608005a08114bb000c9c820c08023e30715048040080064703f84c80080815d2500071c80360801da700a0c08024081753d0006b880e40808891002f90820808013ff0029a0804a051e9c00340b561400120bfd0000500800cfb00c1a080a008035a10146a080ec08054e900078880ac05b950012e080205102045c81480800059080021d169e3d009603cca80002052aec000a8571c0002a0552b4003819b25c03ae673f60004608727a3000114800c283bb4000801b86c000a02a6d8002008008dd0083f880240801381005230801608021b30d25ac803e08005d13f06b88028080606b000318810a0808fe100599c810c026a6c00fe06a19000b433ed28000a0804b4300044480660a33f80068,
  0x7d508400600800257026a3481d405db5c002e08001fd075b40804e02e9d4002a08020b1001110801a08009ef044ffc800cb6c414007608205bd00061882824a6a9c02584d6de4008008006a1260b4c8028279264002c0800b5d0051ec80e264dd180044022a500072081406500196c8064691bfc000608085870006d880500802719048478800608005c9352edc801c08000c508003a90644f5002a081489f000c00841a0f6e34009c0800de700cd14802a080283f0d4f408002080017b00a09480900801837005f2c80360d3eb0003a0802e03006cfc80505588cc000c08327d7000214801c08090370025bc806c080070906e31c80486bdce4000880f15c00181399c4004261e3e0011208008150032ac80200bac1400880800e5d000fb4800c128db4003208012d100719081de08007f700e40c81160809ef5000458817e0800e4b00e4fc80fe080033709685080420822391000604800a,
  0x64ece000d212f50c001808000b501595c81fc2c070c0042080010d16a9d080aa0abdcc00341cf05c027e08002390127e881fe12c9ac01c20678c800060800f1740a9748094080022d5789dc800802d3d4002a081dfc3000b0080120e522c001c2309640024093920b00000c816e0800679008e80802a080ded7003c9c802a0800ae5005c28800e9178040016080010f0220b0808a0802f2900705c805c0803b21044a3480d2080030508003ad00cb21000a08ae1c006e3c55f0007008016ed03e6d080140b4448009682223c05f20800097540a98807e9aa31c002a0824d7b0000d880080800751be9768800402f0700024083582100007880260ca4840004b11014001a2e4ae000240284480072047aec0024c0ab4400d60800e5705cc40801e08068c50002dc80780801279014c4c81b208017d50103f080d00803d430091508008080d481001580807e,
  0x8015290335d4800a080002b0800191540001001a08003f100c8fc803002df34000c17ce9400f01077bc0648083478100019c8012080093502f44080520837dbf000174801e23f760000cd3a8c8000e04daa4000a01b5b8000e47ec840096080094ddb7190802e080009702b7f4803c03534c000208008bf908fa88046080155f001374803c2318c4006c01f01400360800cb300123080260801115001324803a01e9f002720e199400be3c315000180b712000720805fc501ae7480060eefb0000608792650000cc804408092c50001dc80b4a97a5c00f0080008b08003fb0284550066080371b02eb98859e43fc14000c06e6ac002c08055f3002f5c801e02e760001e026e24003423d4bc003024b25c003e1505e000281c9350002a0806f83002b448002080489b017fa880faab4bfc003208007e10032208022020e14003e,
  0x740d800121284dc00d251b71003780801025009f80812c0802a9d0019e8802e0a6a08f00000c801a080138b007b98801c08031d500eee08018489e1000244e1428007e029124000808001fd015fd4802e080015108001c107ae8100380dc1b000a803c740002806303000060825709000bac803c08005ab005bec80cc08033ad00c17480800800ec301a054809a09eee00104080046978fad8822ca7c4c00020080310900ea80805208010e7045cb484c208135590001c8801a08023bf007a8c800a0854f4f000030802a5498f400320800985027b78805a08d1881000014800a2ff0d0004408091f3001df880ba94760c00a006cd44001409296c00400808a4900b19c80140812d0d001abc803408051a3000d5c805c08005c90085b4800c08014b1000e84802808001d300876c80320760280112080655f01611c802c080766900d6fc800a01d7a8014002ee88002e08002cf0800679009e95008c,
  0x3e13e000400800b9311f4608018080becf000cf0800608000e308004ff013b0d002408029e9051fcc8084083b5d90001bc817c08000950636d480e208001850271088108090bd99000048805c08005db002bf08076769194000858a534008a08009d90029c0806408ec1e30000188020080296500f7a88124080108704cdd08282080106902e97480e608037f1016fa0802402b9a80028080015dd37868802a08050470044dc800888c3cc0112081c7450012008006280884006e0858a1d000028804608000295177dc80440872c4900013481f6080006d0a2dc881e208202bb0000748010080c7a5002604802a08001a51793a0800801d810000a08f40c0092080037701c768804e083c0cb000374802e149460000e0b950c04623962c000241cbd58000a0800d0f005dfc80180805fbd0002ac804e17cad8004e0c3474002a0edac800d805a8b80006292314002c176fb4001e08016bd0a39d88090,
  0x2ab3f001441b0fe8011408001bb0800251082f4100960248cc009a0830e9f00012080600b9ee000380801837005a1080a808011c52c102081f008000a308001cf05a181004208004d500fa2c80b408003b9080074f005005001eb4b1d8012c08040a3000600803208001ebce579c80300801343000ca48016080167500183080c608006cd00246c81387a0f6400240806ee3001644804408287e10001848004c28734002608002dd0086b080220363fc006e0800cf1045eb08328023e800002aaf92c0010080007f08006ad0260ad001e0814da30005a08044887d98003c08010a301fba0801e0810a410023e4800a0804111001d7080600800ae73c8b508056080ac9d00233c807208001a5258b8081da01a60c01960773a000e00877a00246080b37d004f24805808006b90179ac80060803b7b003708804e2000007280fa4800601ad90003672f8dc004208002096a110080180807b550008108032029ec4005a116018006c,
  0x8001cd080020908b17100c2cf8d14004c01aafc006008009a900b2d4813a0802051045aa080f608010c901528480820801517001ef0803602ec44001a4006f0001e0811bd50043e4801c1920fc0042369738003c63daa0003c08010790a9788804408008bf0de0a08088694ad0002c0806d3f000aa8809602d64c003acaa7d80012b3bc8c000209011fb00005083420803d7500104c80b40844d5b000304829a08007370140f082aa4ba734005c01ad940058030d440006086f9e5000048803202dc7c003c084dde50000d48010045294000608002390387c0802a25f2b4009c59313c0072087d4e9000030800c0800755083208801e080063d005afc800e0801cc900bf60805208008e9074cac804a0521780040095d18003c9e60d0002408077a70006a8801e08034c008a080047f05b78880c82e3c5800761d49e400da4a9918003c,
  0x8d9ba1000020802e0fe8ec00d8431dfc003608067ab001998809c08003b30063f080620cf41c0066077360013cb4a2a8006608000ef05682c804e08037c9014a00803c08052a500caf880b60818c6b0012bc808acacd0800c608051a1018ebc835e5f49c0001412e3c8001c080003b08000c706576100240bb6f80054085d100038080f82d0017008012080016f00d2c4813e080f0d90055a08072080b7290008e482583e558c0012080326b002c6880102316d8007801c158003c6b7360000608051df0004d4804a11818000420800f7f012acc802217aaf8002a080166d00560480685ca5ec0042080031d016030800a0b214c002a080e7c5001578803c08000e36a14f0803c1446d800ce08000490597d483e201ab38001208005cb004704800c099b65f00000c80420d16b8007e080010d08001cf1001c5010208005950d05d8804405b81000a808271090004c08088,
  0x80002908004c70e8ad1005a0802e2501a4b480120803565001d588018080041904dec880120810e8b00021c808cb9f12c000a01d628000c0803f79012c60802402d55801881fe66802ee08004fd13bd8484a4bfbe1c00aed35cf8004601a6dc000c0806b270040a4801e0810bf50001c88032080010f242a64805e3680e8000e02fb24001c4ca9dc003008005950097d480060800371386868801a08002330095ec8046525be80036080006d02c5bc801401ba8400120971293000010801c08006490cfa08800e0385ac003a0907c15000018800608007276d78bc809c13a63402060338f801aa080073712826c801608030cb019758805a0814ddd000b04801409052400340f74dc000208003df0242f0809402665800240800827012e4080780800503002cd0801e158f64000c27782400ae08062fb004320801e0808f8d001ecc803c0807759001efc80145d89e40012,
  0x1f4c40056080030500c550804c0800c91007a58809e080098901c5c48022373c08006c12ed00000c4a059804c4040660006443102802fa08013c30024fc81320801e6d00654080300580e0000208bb1b300001480660853ef90000d0808a09fb8c000c080f87b003bcc80120801085001540800a080b2c3001af480149edd4c006c083de85000134808802fa540018080a5850002dc80145796d40036080946d0019488010080024b4fc2a88036080091d001d7c8080819fac004e0801a7b002bd080400801d230e3f7080420e157c00c8087044011408036bb0006c4821c0801b590145cc833c082a16f0002cc81e608046c701c358800aa35e4c00d8041cdc0126b7ac98001e081538b00018c8060080024108002b302d93d00081bca64000694ff30000640c0dc00045d1a04002a080160709e1d8803c08000d3080019911d2d1002c0819b350001a8808208000b308001df081a5d0042,
  0x853f5d00015880e8966d3800ea080008b02b6a480300f5094003c06108c003c195fe400560ecde80010650958005408086b7000600801a0804b4300a414807e0f9f1000e40fa658000408000a312a50080380800c1100a7f08510ae1db0031e041f840016080121d003f78800873cd6800160800d0f09f48c80720a24f8001e04c08c00de01ce3000d208155dd0000b48026083e9710001008016080002b05d174805a8b39e00072626a6c001210000677b787880080811519001c4880121ded5c00100802b6d02ea9480320800d8d02af2080640800047080017b0a2229003815aa68005216baec001e080049d018e58800c08050b7001a1080c6080015d0224f4801221c780000c080157f0a0ae8809e4382bc0004080019112fc6c806c0833ab700014480200800985123244803008003a10b8b048010080d1b1000114801e11d030003e145924001c,
  0x80025702bc388002080040f2589c4800c01b3a4003a0820d71000078800c086324d00015080422d788400b00823f930000a4803a0801003001ea880200804a39021a28807609bda3300000c800c792c9c00060802be700c7388084080a6cf000ae080a20801c8b00986480500fe494020e080085f4f5ba082fa0ea99c010e0800da31778d0800841258000126c54c400240844f7d000034802208799250000908042087eb9b000054800e080076d18337080c00801d3f1354708004080368b000498801e0d548c00380800d7900e0ec806c06fe54002e08040b1002b38805608404f300026c800c35932c00645aa5e4007e08013270741c08182095f68900002c80f437b95400140852ccf00002c81e6080100f0c7ee082eeda06d4016e081095d000488800c080026b0e7af0802e080006b080007f157d65000c10cee400182afaa4004e0800d550469508008080060d9482c0802a01ec4c000608005f3080067f002561003c,
  0xba3d8002602d9f400060802e1900ba20805a361fe402d408005cb25ac94802c0800c9d0deb3c800c080c4330077548036b18cc8000c05ab90000a080029301a3c48180080052f57543c80cc027abc00ec044f54018695a340014ab94ebc005eb090d000140b733800040802eeb0252c080a808575b90000f0805c0800cc73be37880240800ae70148f080163dfe3c00aa05bbd00082509f4c0086c958a000400801d99002a60801808001d33a77908146068dc4037201e8c00016081689d000d74800c080503f002d6c800601c890002608030cb0037e48022127b6000780e2a7000500801ca30092b0802403fc38004006db48004e2a90cc003608003131b4b0080362a612c01be0801c3d059a58803a0823df5000084801208001b1a24680803e724aa4007863f91400282464ec014008031450013dc80a6,
  0x41892000080801c130049d0803c0801d410212f8802e01bb94004a09dd68001208ab09100008c809644f9f8003c08000ef28cb208036080033501ffe48030080a5c1005ee4803408002cf03fd74806c59f7e4003e08000c733bbb8816e081244f002bfc80160232b00060a4e29000660801b590025bc81ca088bcf30000d081c20800293414cec824008003e50aea34812c4ef79c004e048568001c080f67f001a40800201c30c002e05aae0003c0c28c8005c01be90000a02d6cc000c08000c1080034701ad5500146cf6640196080238f00ad10805619ba0c00460810ba9000fd8816205bfec005a08006b900c600804a01ae24002e0806bff0050d080a2082963300012c80de0807c67007110807e081ee950002ac812e0281680070080088301cf3881fe080a7bf002e5c80e404617c00260815a570002988066100001308001911689c5003c55021c00127942600034,
  0xa0dac0002a087e7d5000174801e03501000200800a39a3b230804e68560c00481639dc0036177628001808049550010d88006135db4000402ecec003208019cf01651080488f7220007c0809f53005808800e036a0c003a0835cef0004388014cff71000120804223026c6c804655b840010a080004907bba4862a080205f01478880162faa5c003c08016d90031a480240806d2500c15c800e080cdd9000610803605498c000c05693c000a1c3ab8001201d97c011005e394005a0800bdd0035c0803c08000c10ad40880d2087f8c0034080050908e68c8012080c5a10012488012080468102a48c808c080015d01f76c802e88a580016e080ddbf00387c81e206f16000942733780090080040f0150488128019d48034008bae2f000018804e08073e5000b048018080058fc8804480440c92d5d0000048064355f7400200803bb7000b9c8046,
  0x8248390003588096232a14006a414ee80086024f64001e75db20005ed56c2400020a4560005e0457d400243d9f8c00960800ed5268770801e080082900ce7c802a1ee8200056c6f59c003408527c50001a4800e08000170fec3080723a2d1c006417f54401d608295b7000088802a0fea4c003a080001f09cc308092196474007e08001cf2c37b080280a60e001d610502c01b6135338003c08014cb00191082f218b13c005a08001cf089448803208020ed002be4802808dd9ef00002480200228c4001c080006d051c248006080090702a3c0800208071330002bc803c07df8c0034080020900d1ac806e141d000010083728b0007e0803e08003e506f73480040800065080025f04b5ad003c08020a10439d482043fa8cc004a08073ab002668809aa0ea2c02f002abd401ea080271700b220815e5fe98400f4ba9f9c007e,
  0x80040f1bf7d480321e335000c6080033d0075948276083006d000118801c080005903b8e080840ae58801d608000e3083d4c8252080a283006d5880284a2a880018080023300f228809c080dc750068708008080005930ed80800a07a19c003008008211284b480120801ca30021a8802c043ab0000a0801bc50cd04480960800335c62670805c0419680030081af69000568801c0800c2f002d0080ae080013d08001a502420500081eb5b4000a1360800050080029507bb20802862229000300a50f0009087e85000ae03a44c003c08002cf1facdc8038080025921517c80881a816400a4081cb070000f48028083111b0002648008080088300325c80303793e400467bf6d8003c08001af01aa9081c4080022d076bf8808e19d1fc03f60800fb30262208032080919900022c80600cc42400600800b6500de448250109c1400320f8f38000a08013691189a480200801a5112838c801e,
  0x8006d9006674803a954c0000301abe60008c08144ad001d9880283d73e800ec08012d10057e080040800f670093788108080155f093a9880ce08008f506fc64804c080b8070001d4813e080dff100127880d249d40c00321e9a30001c0807a9b000bb88068024398005e2e5e7c0194080c25300153484a8babff4002c0800acf75be54805401f4d4002a0800af30ea800804c03667800441584e0000c231bf8001c081897d000630801a08084a900be34800a08005d1008478804a08005db699b6c803403fda4001e09abf002120800fb3037384801c04e9cc0024080487900831c801408da9c009408002a500b19c81bec60320033408004450208388122079ec400a651640800240807c490001e0803e89102c007e02e588000608051a7002ca4802e0800397093a8080201ac9c00010494fa0000c085fb75000078800248fa4c0028,
  0x123fa0007e0803b230005cc802229f6a0003e080704f00cb0c800c08004c1008344801208008290525f88058080017f03f168801e03f95402d6aaa9f0005008016e103fcb08006080ea71002bfc802a03cb30001c0801f99017e088008119998002a080112d00652c816c04c4f4008ada89980380080b53f00014880482b2a280052080033b0171e4800cc69744000e080103d16cea08006b16f1400dc626d24011608f0b00058036240002002f200001c470ec8008a080002f08002390760bd4002349630003a0410f4002008133c700193c800a56a5b800680804903025d08806408001a501959081342d2d88002e5acad4001a7aca58003c082484b000920819608001af01f5548248ce8f1c011808002f58d558c803208007bb00281080420836e7b0006a483340800133bdbdfc803e02013800249c3ee000103f8c400026,
  0x40d328001808000350c19988170a42c5804082f526800d059569800060d1b7400d2080371b012978800208b9d5b000014804637ad48008002c60800065126b4004608000fb060ff0803608b13ef000024805ab2df7000180804b6501a58080444b3188001886ff9801a8080038f010038804a08004495c09e4802e0800a6101f788800e080095f00c784809c08001371c700c81140800f950019f4801c428154004e080cb0500061881a61fe544001008009350b954480200801bd9001e64804e0801c4b02fb1080e29e601c006c08885e30000cc8026021db8007809468800fab11a34000c0800577231ad48008080030504df448028236a54038c7182a4020448b774000408004c700ed54802a08000111d5dd08098080004f080038f07c401001208007790b65e480306b22bc004052dc7c00380811c03001abc802808000c5080013901905d006655ff500008,
  0x6de8400cc46524c0078026dfc003015524404765dc658037008171b9000af8803c080005318b100801e135b34004e080850d008388800608001cf50d15c800e0800065049a00800c474f58009c0800b51001e50803c08088f300269880301f6e08001e081250300016c802a0800ab5001928800c0950fe90000108012d2ae4c0064080013903d644802c0800755a69a9c811e080006508003131729b1003c04b6180198080f80b0004f8814a0802185012b348144a0932c0060085eb8900006c82e8082bd1700005481500800833567b94806e08011ab2f66e080040812c1d000cd8801a08039250039dc80060802d1d0047c880ae0800119589d9c80068c17d0001846d900001008000c504ad6080080803161067210806c1102d8005a07e3c4002863683400a227cff00008080101f0074e08066a13e6400e40817fb300105480046331a400e60806ef300149882100709580058,
  0x80006d08a5c0807c0e0fb8006843a99801260f425c038e0f74d0021e080062323c09c804c03bb8c000ea256e000182c149000ac08006bb004f38800c080265304e9008182d95d9400700800185080059f01e8ad00200806b57005c8480240444f4002e08000d3033b888056082c94004608007735db10080481181700042080066500231c8048081a02f000a148008080677900025c801008008533ff684805a09072010000488026081ee570000c483fa082fb0f00025880f20801ad50be82c801208013af125e3080220802d7103846c80aa0827bb3000ec882caccb1d4003c08002f5103ce48054080032b54028c8016080060d205c0880740805e85003f708028080904f007080802a08004c7058fa48032d684d80024080aa170018808006ad9af4004c0804fa901d8bc803608f60f100003080180800a85046740806e0805bb100045480166556080066080904300b394802a08020c50184388042080fb1700092480b4,
  0x800b230246dc805822b414000607c9680074080003d080028303eba100427969540030080fdf3004fe480b408006fb026d5c800a046080020008002cf9c248082a60d807400d21f675000484800002996524c030056020015a082830f000a2c808011e0e4004e34021002d4753cd80014069b80001c0afcc80006080008b042b04800256529800220210b4004e08094c300085880506fa318003a08034010035ac800e024508001c0800ed100273080f671595c0036080101f0be1e880a208056f302462483c80804f810019f4815c9c94c4000a08192d30009d88126182b7400920800043048ff8804e08003fd0045ac8004080bf8700330c800208002330679a0806006ffe0010c106578013a09d24400600254fc00ac081bd510001a4800e322360003a080188f041e5c806008002771eae5480600967d0b00000c8054cfbdfc0002,
  0x100ef400060820c09000110800aa4442c001846a37c0072080e2d9000288806e08043250021c480300802d07007e2c801e080045502b930800a494544002c1c03ac000a080062300f6f0802c1ed3d80306076e1400ee080004713a5b082642731680050273fc800580801c730009d8815c080cedd00330081e20813b950003ac807c0803acd000f0c8062086a771000080800c8b04a80046080010101731c8006bab850002608162c5003104800c080a7150003d4807c080020900c6b480c851a994002e0812a2d0005288012019df400140800493007d84805208001a59b20f8809808ae6803940228c000180800035080005942957100800f73f000e80800313005c408048cd2ed000388b4fc0000c08030cb0049d88048257c0804481baa5800080800cb9046928800408628a5000150802a08010f111a8948054088229d00005480180269f400120800acf01cb60800e,
  0x5816c006a24e1a8007a08019791c933c8040488f7c003c080008325bd14804202d5280084079b60007e08044650340a480960816abd0001988024080214101e27080300841ea3000090804208032d1000684807406c724002e08000e308001191b1ae9004ed1c88c009008007550023048062682c4800d00ade68014a0286ec06c8080ae710002fc8064085b16300015c80122ca6a8001a080cd1500127c800c0804fd90004c4800c080063d0034cc801608017bf00a458802c25ae1000160800b650249b480aa08032630005508004080041b08007ed004099001808025cf003b58800c3ba0600014080016f0ffed880460807f63001c5c802a08014bd0016c8807888b1380038080b1d300a5988042d05754002216a970000e08005d56b29cc80c61faa6800a208001eb029294855008011a700bea480120806da5000780800e08003590048ec80100e379c039c0c9f3c003008006ad01f5848038,
  0x800bb9a2c2a8802e037974026a21c738001453ddf000420803ee1000a2480040800bdd00633c805008000b5080011b03527d014e3fda5804407725680082080c1450012fc80de08007c904c09880740842f4300044080062e8404004629e068004410ae60005a0802f8101901c803404101c00560800c2f039c38805a1495c4001804adac0012194030000a0204e40060b49684000c20ae0400120800679a3b840800e083792b0000d4803c06254c005a080085d1e531880100800dd500328881be08068e100092c812601993000280800ffb219fc083c2080e1c100042480ea0800641055c1880c60813d0500012480160800f95003ab0804480fde80010bcb06800025a8174001c082910100039c8066080276b0186008008085505d0000b0806a05529c00140800869016a0c80040800257049d1c80860800167015920801630c3cc00362ec608000e,
  0x8017d50148f8801a0552bc002a0806d0d000d408046080031308003ad0204b500300803a5b016a1c804a9259c00006035f0c0022049470000808077810169a0801c080139d274458801208065c500291c80064479a80024080015d051db0800808001a5026e6080d2080cb6500344c806008084e3001b148060080357d00bdc4813e0804b2501b400845c01a00800123e57a4000a0859ce1000030802a0800eb900a5848024080035b0efa24802c03dc3c00280858a6f0000548122080123100128882e2080d5df00217c8016080160f018fa8806c081e29f000240804e113c940018080310308d7bc800e22aed8002e322fec000605dcf0001e532e24002a080001d08000ef587a61004810aaf0003808113cf000460804608021c10cc27c801e0eb75800200723c800c40828fc700039080e60816d77000304802202e5c0002449beb8000ca0c6200012019e6c00069ea8d00014,
  0xa4260000608077f3000a6c800c23fe2400580800125080044901a9f5001408002f501af74801608001610aedf880860803571004dfc800608000bf0e5060800408005770031088038341db8003008024f70dd218804008a6bd700001880c8820df8005a08251e9000344810257a580007208002bd03101c81f0080191b067944812653c490012c0800a9303ded884aa080082306cb7c801e14d1f8001804a1d8000c08008cb024fc0804a20fc54006625cba0000c0bd5980028713e98001e05d024000c08045bb001104800809cecc003a0800d81006720806236a7bc004c0451ec001a1800005af0e1080b4100001f3ab538800c0800af3005f30804e080d9f1001b44804e080011b0280b8802a3451840012019ba00006080119b0815a4801c0800e9513b7a48056019d50006608014e7003124817e080df330054188494080004708000fb0bda0140180800eed0012b080ca0801c8d006b1c83ba,
  0x800139055d34800210001df00bc388012033d4c00a20ab100002a4702e4003c05374c0060d7c42c0012080039700485080400800265010a70802608003c70fe1dc801207d120000615224c000608cea55000028801c0801025001170805c080052f003bd8800a08011590047f4806e080597b02541880040314a0039e080405d005f3c802817eecc02a03935ac00b608dd82100005880ae3947440082080096b596e9880500c0a78004642f5ac007408003a1005e6480d208220c30000708058a400a0001a080919d00a184800408011e70301a4801408007f702ab6c803a08001a3080079f00d5490020080090501a3f880481460a800dc080098508f4008024080041b012228805009cdd800160da784007e221970004222c47c033201dfa800469f573c047c15dfc4003a08451d900051080c008bdd0002a08cf340056080dac3001e108018,
  0x8012df002dc0804239eea40002080299b052238805a080189b0074a480660829d4100026880700802a6b0c81d8801e080260f0129b4802608451ed000110801015f2d000420800115026eec80120803edb0071888066080034708003770064a50024c71c1c00720360f0003008021e50faa7080e40800bc300b838805a08758d10000b4811c080463d000bbc860401aa24001808008cb7692cc801e08033d30053b8802a080095f118794805a0800ce3075a80800e06781c0012076e40001201c73c000c080078d024bfc80163f2d1800240800a99002850803208de005000014802807883400668b16d001c4049018004008044a10021a8804804db9800440865d95000250800c080089f080138803c08000611f41e0800c0aad280058027a3800320801dd7141c348096a10c980214c46aa0027c0800f4d2f026880247367a0001808006070c28b080180320400240080009501b3c0802a,
  0x80281300a25483a808007eb00f5dc80262729900004087d527000048803e0807c070003bc8012064ec8000aab6b9400260800dbd0436e8800c0259d00046206ed4006c02853c00180805ffb0281ac807408000b5b287ac805a081e87d0000a080460810e49003ad4800cba13bc003e08046df04c84080786a297000d6086f2ab0000fc802a08001eb41cdf080209b68d0000c1d84f8001008029f30048a8815205548c000608046d3001fe8803008001d30e5f58805a08034f1032abc8034083a21d0001ec80a87d38ec001a08003d101124880f60802149008044834e3765e0063608006530071d480121dfbd0002808004e10063c08036a6e5c400120e7630001208003df038ab4801a086119900005880103261a800320800029080041b0d82fd0012044d10002808809750000608002663b2c003608008ad00e450800480db88000c08109570000f0801e08000bf08003cb012a5d002a,
  0x8005650bec5484fed56658001c0784b000180800101059e808012080cb350043d4801e0293a00060087de0005c169b5800367502fc011208011a500163880a21c983c002c0800fb30c241c80829270d8008015ddc800420800c5b049bac80420800a57001750803629c24c004c03e304001e0803599000750800808046c9000ca0802408180550000e8804043ea080012080650b004164804e080de4f003ca88090080c2bd006eb881742999d0059a021b3400c0860f4c0002080028306d6a8800a07f3d4001e3de108009e07f7ec001208376370005d880060802683004a5c803c0f57dc00127da080000c08012bf004b98801c0880c2f00003080027de504004037ff7400aa1433a800ba082d49300005c80c408024bb003c3c8020081626b00022480240807a5f0041e4800c080337f0008fc82a01b1d2401cc08001f70d3944800c,
  0x8038cf0454a0804c08002d7492978800e6f5164004238e71800160817d4d0017348080093eec00640803ffd00078c800e220dd80030582c0802ac0cf0a001022ae49404fe080017f1414a0801e0803085067e9480160800565003f78802a0823b61000234804a62deb0000a08054e9005664805a080565d002a18801e025e3c00321b6658002e08001cf01dbec801a11627800120800c910015d48010229a4c001808013bb299acc804211eda0005404390800020ca60c007019185c000c08077c500216c8024192594001298abd00018080010d22446080b40639a8007a080caed002894806403194400360800be10307b0803608074ab000da4810a080110502f9f080ae331a14001c0c7fec000c321b7c003804ab9c00280800f17003e0480360441480024082457d000090809808006d900280080700b26e0021e,
  0x5a3db80034080137b3718208006255174003ea64ed800a208280b7000a0480420800a3903d6108028080001108004190ddd01003e0800a993312ec80221f9d40002c080892d000268805a1ce9dc002a0505a000a00800685c6a020801e080136d000b7c8044022c0c0322059da80144080099b00a0b080080808b0d001a0080240801b0503ec98802a07682c00160802a8901327880b634f63c001c0fc1a40042080008b0e3b50804a035654001c08072ef0132cc802cb8486c00120804e4f0207b8800c0d6850005a02feb4009a0802e39001a58811012f27803a008005771c50a8825829530800a2080159b000c6c803c08000fb080011503fbc5003643d5b0002c08012df065738800c1a0720001e092c06b000014804008057ef0003cc801e028ab800ec08006073bd850802a0823e550000f4800608034c9023a708018080051508d7408078d65cb0004e01ab1c002a,
  0x8070190010f8804a18ba1c000ab08f20006808018f50b927080b4080208900b5a8800a05b29c003e080095faf437880960802417002204803608e90000660800a9f003c8c802a6b4560001008000e30141c08018189d50001a08022e506487c800c083463d00042480180821d3f0011cc802208003df71517080920361f405fe134b5000b00800c5f00589081209d38b0001c2d4f3800021d3ccc001011fafc0018085d7c7000054804208001d32efb008050aebc20005e0f291c009e14fbb8000a96ba54004a08000b51c2d40806ab4cef4002008122ab00203c8010022e6c0020099c8ad000014802201bc78005408012bf052920801a08007090109e4802e16fad000500e6a5000340f24a8001430c0e0001c0802e07031b7880de0524c400c003666c017c089f23f000044851a0804b0d008700816a08006d9af03648012,
  0x4ba1a4013008051cb0013a4800e080f1b7003848809603802400281643ac019a0ca1c8007c0950e990000308330080206509693081e60800e6b01ff7480080801e2b06650c806002a484009c080b8550001c480600802d71094fac806c1b04c4005260798000480802f75000e70803e0801e17017254800a08004a908004b1003121009c0800119012318803e02cdc40016083802f00018080140803c290036c8803c08459290000e0800614f71c004e5e76980018080391d02b748804608003f502b4dc80381c1b94016808049030469fc804013398c006e08222a70005e085024146e4006208003d702273883b860829800360831ced00015c8018c303e4000c0aab43b00000c804405315c0042080a1350010a88004080969d0020a080561000107293dc4804898c7f4004608000c501e8e8800c0802ce30420008062083c6eb0000648030776dc4001e082923300016080360227bc0016,
  0x8026cb04226480240801271019c4480b6247690001c080065b4151b880c61d249400ea79036800240846f75000090800e081cf150019fc805208d8d000080800e3b001a20801202bda400640803983018984800884882400720800107058b80801ec1a344003a08017f5002490804408004eb01da088060cc4208005a334d140036090ab8000408144c10004e0803e25dbe400f0076aa40060080008b02240c875a290af00008080120d057580800c0807b9b001d4880460c719400c6027330000c08013370185b8803e08006236eb1548004080335f0068f4812e01b008003c8d0fe00036559d3c0036080082100b0f880101374d80062084bf3b00038c801c06b81400360806f0d00c780802ca0d48800705ae538000e080694f000f5c803c03b2940046080d261000e58803c081cf3d0002108014080040901d6d880a603465c0014,
  0x1028c4000808797630001048078027e5c001ed6ac18000a0803307002724801e080069d8493d881bc080042712e9d080901c1a9000480212a000269744f4001e08012c1005548807c08011053a8ba0806e09caf9f00001c800c1a30140058098d47500002480120812341000438803221c014002a09aee0003a08022db03b22c85c064c804001e0802c870040f08034080024b0ddb98802c082605d000470822c0800eb1136f08809c0445200008081e50b000ef0800a7bf33c000e08016ed217a20804ca0702800e00803eb900d268804e0cf8b4001c02d804003e7ec9f800760d62e4000e08002f508003df0068f100240800d69008e78802831fff800541a3d900042080a5e3003e648014033224001e0802b270896a88022080049d08004cd00624d00740802a2f008dec81b4080c8ef00309c806e0c0c08009001f67804c00801ab1000d08801e1a0f1c003c,
  0x80ba5f005e808006080139f0fcc54804a080038f13c820801008009c7003e40807408000c10fa2f880360800be1001a5c800a0803347002b6880142e3fd00090080009708002e701fc9100240800029117938803a0255fc007a08002cf4934e080300800b5700f80082321e83c407621af95800120809d270009e4803c109ecc008c8e25d400700805e3900101480360800e591340b8801a08323c00581728e400060219d800200801cb507d9d88012053fe40042080918500b000804208013670188bc8018081f9ed00007c80a8082ca370006d480580b40b400cc081222f003d5c801a0802eb1000c80816605ed4c000608008bf004f98802c0211d0001e080871700095c80420a463000101bf7b000ae02d9e401021e903006420806dcd0033b4800e11299000284d2da000501c4380002a08003fb587adc8012080cd3100036880040800a210de60080620801d9f0b8e348034,
  0x8019c016a08025010033b0813808013af08ff00823e08044c90015fc801e0851689000048808c0a617a5000010802abcfe1c01de0800b473cdfe080c06febe000b4082d74b0005288044932810001808011d1000e8080060804b8500fc74802aa85f20001ead01c4003401c98c0080080085d001c0c80520805e210053b8801e08001cd080029505ac85001a080808d00f05880060d8fec000a08011ab030d38801a08002cf00c1fc804008bb87f000084808608004c70d5ba88082080075103d01480a208024a101464083a2080049d09b67c8026064430045a0801b7f036c0c80200803dc90027d4801e08321c50000808046080a4c300141c801a08000b30a99c0803c073988001c08005e7009450802a08003cb006aa4808408012b504a4b4801a080008302b580801e08004fd06c80c80a2080000b557300c0b4080035f08003df00c2d9003639659c001e0265f0001e20b3ac00060806073000a28804608034f100df5c803e081956b0005208010,
  0x80a72d000430817208005f3015d2c8272080ee0f000b9884aac47864009a08003737acdc080840801fe7003e28804e4915a400060b7870002001a6300102064b8c00662a008000040801145001ae880260c637d1000004801e1f39d0002e01c104007e02fcb8002c08ab2db000040803408005810037c88048080040fafeb58800c01b510001202a48c008c02249c001040431c001a0800b5d005ba080400e8b6000aa080f4df0046fc8052080d4c5002d788354080026508002c5008b81013e03f354038c3a544c01180824e330000cc800208013ff0020a8801801b74800280806b2300280880260739840016171e400006080102b001e3c803e0804c55009458808a080cb53000604800a08011810200d08078080303700096080180806539000e70800e8dd0f4004208000e30a33f080300804219000bf080289178e00198080017b06e730806c09e8c8002a,
  0x8012c100285480ca0826ab900021081ac0aab20d00000885ce080025f00d914807e080c385000f6080780800161020eb0800e083b017000484800c0539bc000c0c23faf00000480289dc0a4006e23e138002e097e47d00000c801a0ba088002e0800fa30ab32480020807a150002c88030b4efd8005808004e10031c8809c5fa18000241034e8001e0463d40062080127d1c2808803408001c1021b1080020808ddf0001fc802a118d08013c01b300012c08009fd006798867a6b48e4000a08011e70017a08050080e14f000100801e0c004c002408904330000ac8040084ab5b000054801a08037ab000f6880640800c6d001500806cb7a998001e080046901deec804e06dbf0001208000d30110c4805608028df0a5080804e051c14006a0800e3b004d708054082b5130000a8801e080041b08007f700450d001a029ee8000622b5cc001c5e39bc002608066610002a8800a080158f0076d48062,
  0x457fa400180808eab00179482940800e7d055b6c81bc0306b402de080158f003f10804608014a1003b94805a3fe910000208009c7005ca4804201f79800120801867172dec800427af5c002a18b628001a06ea64003c06e62c0066119b7000300354d000782172800016086a25f000024804e080002b080016f07ca89004476de10002a080ecb900017c80220df5a800c208001cd05fb9480c4081f2790002f481b6a944600002bf8db40018080078b0138a48036080015ba922808010080474b0220e0807a03f49400d008003b9362dfc828e080c83900363082d203bb9c0046449e80001208b9bc004840ec2400444edd14002804dd54006c080b7d3006f548020042cf4007e08001eb026960801009534000560803acd002f6c801802536c002e08034a50007f8801808000ad0545288038611638003a0800fef0669248068,
  0x8000fb0f2268800203b72c00127b8870008e22f86c000c05a06c0012080060d00589880d221096c000c080e87900513c808ccb20c4005208005576c180080800800aab0349008276080050301c12c81180a23c8b00000c800c092c259000024801808075d1008a6c801a0de2c8000a0807e7900786c803c0801ebb002ab48068030a9c01720800287120438836c08020ed02c7f080a40800b6f009e6880220662f400380805617004d84803608001fd030cf880844df02000a62e089c00488723c4001e0803d1900100880aa164204000c080247904404480c608000ad0b2a5080302e04f0002a02299c002e080020900c0c08048080774b0004b080f80800e8f0a42c0803c205bc800605337080042080e97b000dfc80b8285cfc0006087883500007880140800059475ea0803a08005d10121bc80b6025300005208015d70018cc809c05088c0018080047f00f2f4806c,
  0xa1bb4004211fae80048081d18b0000c8803a021684002a080082100834080121ff14c0014027af400ae03a718001c08001370800139013ce10054080098905b668801e4dada4007e0800f7f5dc780800e0801c3d15800c80b274fa00002a0800175009c848042115c38008c325e1000181bfc20002211a4d4003e0817387000e608408a126f003e80800bf504554080a208023e300aa4c805604a47000280800095080013d2ffd01003602c0f4005607ab48003a08ba8f5000024800c08020270025bc8014797c140018260134001c01db5c00b405b524001aa3f090009a0802ce9013044801208003b3062fe8800808006f71bc32880406f9e58008408089b9001440802c4285a8017805f2c8021808004bd15b78880d60800713c3cbf48032447d2803e2080064d2e076481d6056de8000c080068500f190801808077b90007008004,
  0x800b65058974803013bfe400260802f05004fd8805e0b247c0006030390002a08006b900afec806608001010189f0808c4e2db8009a060eac01560804eb3013f3881889e85e802084b028800421e372c00140810e7f0001648004088daf70001148012061260004a10577c01508b955c034c08044a101059c800e080fe7500072880180802d6100f3088046080545f00078c80ba080019901651880021c6de400580802c9f00c0fc8006080191b001bd880a40836c0002a02103400160519c0002608018b3219044805201fe9000022c695400183d7e3401ce0faf00000408401800720801271002f64804208537a7000150800e475fdc02d001b1640016080023300d548852a0837f400a607420800240228c000301fa0a0000620e9bc008c08001c9080049d0096a50016057f30003e11fd44003c,
  0x8010f3359f8480ae08002e703040080300803605015fe080220803401009ad4801e6fc7e0000603deb400540805afb0031bc8068084b45500041c805e0800fb5019da0800808007bb007b70805a080392501f9b4803a080023900a60880607226e8043808084f100478881f409504fd0000108030098bc29000010800c0806857013d6880060eba3c004006a2b4001208029a707ae08804206fd44007a080079d122e10801c09ca9800900803ca7039228804208a13b300009c805003842c01d80800527c263ac8044080023301658c806408060730008c4801a041bc000041212d8003e39d21c003a039e58003806bb580006084e99b00017c801c0800fa1007704805c080091d1ca5fc801601cdd0003244c5fc02a6080026503e80083c0539a80000408183110003188006083e69900003c8020052c34000c40cf3c002808005cf0ac6ec803808002ab010504801201b6d000a6,
  0x55b6b000ae080312d00c22c82400806fa300a2a480ac08009f7010af4801408008ef033964806608010c1006a88800a0801d7d03c7148012080004f868170802a080049d008a24803cb6e9ec005c32cf0c014a08134090000f881840807321002d3080420801319224934803e08002950afa50800a0803fad03da0480848abc4c004e066be8005a080010101296c805a080028104bc30815c0800a93026bf8816408001df01bf1080100800f2900195080021824d4002a01b1b8006c080d4930011608024139658001608002230f8cdc80a8c11ff400960806409025d108050154070001e08008f9003dc4801608012af0d1e98803c080028307d5508008031a20000c2e1b48002808002e7058cc881380807ef1005448800c08001fd2ab01084b80879d7b00004080460800e5d09d8848032080189d002fb080b2080017f1232348188080f6ad0004e480120802aeb00192880040800aab78c810807e09207c005a4bf0000152,
  0x22b59c009c28a6d4004c06a02c000e081174f000358800a080089f753264802498612400c8116b4c003a024e580036080121f08a98480b008066f500022c811e080045d0800683003c91047c0806b8700b90880d008006cd00d458801e2d31740014080015110230480580c1c74003e0a54d8000a08001b70502bc811a085a22d0000608056089124f00002c802a08000ef01b76080a20800095080033d04d675007e080336b012a6080b808003ad015b708062081272100076c800a08028ed000ac8806602e59c002abe918800da080059547eaa4804e080ca25000a288022052a4c004a08654350000708004af9ba800802356b80040080064d01f9f880685137e8006a08894f1000054820608000290ad438800c08694eb00020080600801105008d408016080697100221480b6124b88004c02355000cc083187d0002e881440f189000c87789a0003c0807e7d010d48802e080128f020a8480fe,
  0x80e1fd00276c807a080eb3f006dd0801008001c908002e301a131002c0800d3d0c9a88809a083f15500009c817c0b30d40006080038b2c8fa0806405d8e80234091e6a500003085a208000e3080013d012e4500d2c8070800164e1c1400129085f8005c2e18c0003a0524f4004a0800257a4d998804e08030fd010724800a080010dc984d880420f74ac000c050154001e03cff0000e080071300b23c802e0819ee90022388026083d529000074806608019931208e08016080c763007a648092125330007e028a440004080012502cb2c800e4d4010005804b780003c08002410542b88014080044516b5208072036afc0154022884001a080020b0c152080340801a9300b8f88546080235900087c826476f88400383ac60400783253ac000408004430c4b84801411fadc0058080004f08003e505f3dd000c0650340062084ea790000688078835c78001618039c00a4,
  0x3470c000a2ae9b8004208011f5010734804a080009d070c00806a06813c01160db70002d6db1804030a0800ec3441cc082b40820d47000088804c08014750ba540800c08084af00145880660826c7b00081c801e079020000e01cbd4000c080009d08003a102cd1d00160806cfd000e40800684f1a40006019968001808007610044b8803808012df00a4188006d9a83c01180b18dc001e4d8b9000360571a4000808006df0022dc80166b9cb8003808029690012988066d791740006080b2130006a0808801cd7001a08bc6d000340800115080033700e1a900780802b27005f88812c08014330ed960809e0a597402be78fd1802820f4b1c007e51efc8000a08039a100210c800e0486880028080658f002dd880244c5ae0000c03c3a800080962055000028807245e60c00280825e7300009c80541050e400326f6d48009a,
  0xd4795801f80808777000d78804e0816bdf0019b480220801df9001368804e080acf7002cf4802a110e0802900800ddb0032c882e808508e5000188800a08080d70001d480080819a6f0005d480520803bb9047ee080240808423002058800808007b50dac6880b809f3267000018800608022b71073dc8072080d6a5005358801e080079f42fda4801280482800322b8d2400640806dc300099c800e08000c701ee00804614646c003608020c5000dc8800c080157d091f5080620800107018aac807c08002cf063e7c80ceaf78d8047a15721c00a80bf68c001608227ff0001c8804e08488e7000144805006e134012412200401d0cac144001006cc54001406b8fc002e08000d3024ea0801208006fd3aec6c801808016930783cc819a1fa55800600800e090033e880160931d400180b4ccc000608000ad05ea10801e0304bc0030080ac370014c48018080007f1acf7c80329c9080002a,
  0x80109d00147880cc0801297006580805e080065b0065948024527ae4009611a1b000260800fb5023d448082080c3d1007e008006a12a9400cc01d0f4001a54fa4800ac0800517004470800833bec000b83123f0006e08036e900109c801e1be9d8000c0435a0002ececa0c002c03aa740036080d4f5008500812c08872c300012881720800b4700dfbc834208000ef216fc0805a08037f100132c8080080045d08005ad003a85000c0801ead0788548046080366d017da8800c08522890003308062086759b000034801e037750001c274638000e8228440010080041b00b61c80140202240174080024108245c8076080007f08001253dcb6100320806b3900178480b208182890000d881c408006532b0610813e08e2dc026e080028d227478800c0800f250017a080200819e310001a0804c46bf1800547e25e0001822bb70000636a6bc002408b387f00003c805c0804ccd00047c8006,
  0x800f43099fc081b22dd34c00ea09dc18007c08002873d4310801208027c100cc9c805c08050b700043480280804177003d14800208007bb2151a0806008006fb1252a0801c0805579001188803c2d9810000e3a90cc007e156a18012c5ad90000220819bb90009fc800802f38c007c0802cdb0074c4805a080022301350080240800c950038b8815e917a1c00f4080025f13e0b4819a0800101080033d017e6101685a229001d2080927d00189c808a4462380054080402102c9108044720e980192061304002e080031302f4d88086122554001608002a52d4b3080360a84a4008635876800340801105007a10802c08ef8801062ce1c4004a0801849006cf8818a027e04007801f404000e03e278009c080e48f000c40805a668c3c005e08023dd0270908042beaf040054d9841400c6083dd8019a0802965003aac8190080219500353481d6,
  0x4ec780008bd129800221366bc01d604809801c2164594038e08006fb030f78803808001cf08002dd01b129001e36f01c001015f00c0054081567700033c803833631c002e08004271711c88072066234014a0806b93002dc080063c9f9c00140800bcb3122fc801e11ce70000a0828fb700038481400802627064ba480fa08002230095888008081646b0001a8800a0803611002d548066080b98900061880360800d1f0180b4809627a44001f40dbae800d602876400c01a537401bc080c49100036c816208001e72a717081441ae6c800320f9304000c08005c90100648006080112713d8a0802a33ef74000608000bf4a6300807813a7700006449f1400b2080e02d0035a0802008047a502d5e0801218652400420800e4b1eff68800408018d7227f70803c080029501acb881e2080824901168c81ae0803b9b0058f8825402a71000d604c9bc0042,
  0x8053ab00117c82d2283a800166080017f012b94813208cc10003608004a901a8bc8032263f80000a0a338c00267d19a00046080050301d7cc803204ebb0001608001df08007cf00c93d0060080cb87009054800e080078d089bd880240801bbf0018e080840806f6500d7c8803c19db60007201e6dc00460808e7f000630801808024f50051c080144c3b08000a0805dd70010bc803e08f64db00002880d00801999149148802c08072110003b08792083dabf00010480e45ba7a400460805b8700fa3880c8081557d00035880d80803f5f040d6880220800067067d64800c08012b91f1b5c801e0d50c00008080b98d001b1080100c4f50001e01ffbc001808077d50001ec803608002090204d8802a08020110045fc80060800f47008598801e032d0c00140800c89006dc4801208038570004d080361c5634006a08002e30192908054ce96e8005c08028db0c45b0802e080014b073cbc8002096fd0001c,
  0x7ed1c00360b6ae2900000880280f748800420804fcf0103a4803823fbcc0016a6ca2800081c0b38000408017e91ae71080120800d4f02430c800808000f1018c7c8108084f7030001ac81c8b15954012072bbac0196080022d00eaf0854e04afbc003a0801f970459c0800e04553c0004080038f00612c804a0a5cc69000008800a0800a9903f564801a08032e9005e40800c1323880016080121d00222c802427420c002a36d620001e08021dd00c8648018080017b080065500fc9d002c08019cf0c610c805e0485a00062162d1c00ea42a8f801120a98540180643a4c00c80756bc0048041bb400420801a89001b80805408039eb03b638806001ce080072086850f0000d4806a0800257037e60817a08000d30800509043af5003601e600003008000df015ea0800871afb0004808000ad08002770b090100dc01fab8011a0c6b1c000c080028d050364806c,
  0x80664701267880184fc998000c07a6a0006002f3a000180800b5d004950801409c7d8001c08023f90012f08050080016703bb10802a08000fb09aad48004080201d00087c8036080806500040880440804c01006d60803410000530692b880240800dd50030f080144ad548005e08006d301fc2c80fc0806689006f24805a0803d91002fa0800608000bf08001671af9dd002a0800d2b00f0c0800608028ed003bac807a080025102594080a20800dab6d2f8c80dc08066b900908481280c778c900000480ba3ebf00001008083cb00fd20802615e63c00280802b3d03975c805608742bd000038801c0804a57006ba080d4080cce9000da8802e080003d08000b5055e9d003608033f1006ff080061d02a400c8080017b1d5de483240898de30000ac81140801565038824805e0e41f8006014a348001e0805341002724804e0802653001a7081ee080ac2700022481fc19e27c003c08011a7047694800c0801d3500291c800c080121f3c29dc807e1dedb8004a,
  0x800b8d0043dc8070080699700666c8036080991f0003d88018080065302b1b880c0080713300061880120802c39003384804808007d301368c80180811221005274806e04736806180807735000238802408043a5026980800a08ad32d0000b4805a0669180020080018d04389880160b0514008008045e30075c48196dab260012e0b43d4001c084c93d00006c8018610f5c004e0800e8744ebc0801e203eec006855130c005a080077315f200800a12f7d400360800815003d80805a0f30cc00e6080006d02c900803c985348000c5042900028080c3830050a0800c0801e2500dfc880660815b15000414808a0e33e8004808004690b893880148b5730002e0df6ec00020804db100473080429b876c000c886bac019e0614f801da0800f0d0048ec80ba08459bf000170859a0805bfd00101c802208003df0067c8804808004930035b8805a042354001a25ca60001c,
  0x885447000038805e0a35e6700000c8018062ba400b60b7bf0004008001af0b72d08048021de0002008004a30036a080ba080017f0af54c807e08005b3163310804c064cf8027008001b101edc880140804d1b029cb0804e08015d700c67480060a9491d00000880babf78e4004008f1fc000259515000360803be1068104802e5596c80270bff77801b608062a500575480380bd0ac000c08008cb00c10c802a0800115062000800a1cca7c003e0911b000100b42d000869706f4001208018671112e0804e61556c001208000a703cc20801082b0c000b00800a6f001ae0812008000e908002650423e100a00802b690013e080b0260300031e067ea4000a08032090279f080bab075c400020cacd80028080003b080078b04675900325da1ec00280ebf8c0026080037700d4c880880806ae100c94882c66a5764004e087b35f0000b08030035cf0004e,
  0x80510b0014dc802a080476f011b50800c02dfd8001e089cfd700006c8038083b9b3000064801624ba60003208d566700001c80340800cc7018b9480060888ec500007880660810aff004af480060800683355bf0803e02498c00340800f5b0064bc80060802195030cc0800603ae3c000649603800187668d8004a080132d0d0e1480462395f801100804223008ea8805a0800e17451eec804608000ef23cf588176213cec025c0805815003774800c081710d0000b4800c080012503639c80c808116ad0039dc80060806467008e1880180800ffd0060c88016080303b003a2c807ec868b000ea0805633002754822e0800119118800815c0801c8d0f5d48803204045c001e0fa4d8003c3994f0001271f5e400360800623003a60804c0800b231aaac880140804d6500c52081380804d330003708340080025908004eb0061b100089a61e0000a0801003001374801e100000d866cd08008078e80008203399c001a,
  0x2e403c003a080055101a250809c084b5dd0001088018083537b000198801e08000e903a3d4801a0757e8003c08004c102f0e0804204eb2400540c5a74000a0800cbb004b608060080067901da608008705970002a09d9cc003a1d770800680801145032e188124054630031a080a9c100023c81aa047d080118080139f00ed4882a20800c0b00d9fc801e11ed18007c08003592fb8c0800608002bd00869480140806b9f008d948046070c8000021814ec001c0841581000054802a019d700054080314500e3b8800608002c500ba548014080d06900260c801208014e70be330800c08008f50269f8803c5e43e0009647e85c0030a03f7c006a080089b042f008036284e14000228c490005a40822400dc39e16c002c0801e3d0041cc800a0800043080007f19f5d9001e087d6f500002480e008005cf0313cc87c82b997c01bc0c421e700000480124390700076,
  0x811a550001508068078760003c0a3e69d000008801e08004c12f824c800608000f100f4a0800a0800df3077b4481b0080059508005f300326501ac2abe4c007cab3bc4000208000a708000ad7f9a390024085ce57000230801e117ac4003a9314a00060080064d0d2a208008080009708004ff02b011006a08082610094bc816e080044f1a75a0824236c6d4004601eb10003808029650178a0802437a428005e37614c00740805abb002e94805a080026b971c008102080223100088c827608002e318b3b080100800097080023302c9d100020ec66c0052080091d0a7c588080093ed0d000028800408000f124d5c08012bac4140006042390000e08d98dd00007480b20e7810023a0981fc003007d6ac0002080417b000898801c0801b31000d80801408033c1012c68809a04e984003e080527300102883b207902c00c20817fcb00094082c2080266500b694800c7fbf3c00120800653003c00805c0800fa10018288012,
  0x80150b01ee648006049f20002c160168004e2ef6f400580817fdd0022ec80a88039c4008408001c1080050b00a6a502480aa534002e02122800020810337000d948076026b38001ea080fc000c08b89b5000024803841188c00220800e5d0268808060a12bc000360812b350000cc80440801a930177dc8030083ccf7000194802884bd9c02821537680008080de59001048802408004cf005240806c0802c6900095880b21c6b3c01ca03b9b00018080025f0093408070083362300036080140804021002f98807e0804a5700139c804008005c96bd60c801e080060d34d400800e080b9f90022e4801008001fd015474801808025f9007464800c0ba32400208ac74c004608003fd22e8d083da08176ad001ea4800a0836e99000798805608012af01efd4802203ba180042b5aa0c003c0805f4700129c80680805c390031b4819608016c3001b0080900800745044b20801a08012290340fc805e,
  0x22dd88007cb79c00000e0874a97000034801c0800bdd024d74803c080197919b48c800c080074568cc6480060800bcf097c5080c02dcf30010e18216c001e08006657e9078804ecda2140002080016f041938801e194f24002a1459a8022c083b7d7000150801a068f1400280800ab50045cc800608004690be6e08018080015b080035904a251009c08000d304c158808c08000670abfe0802208d984003608036bb000b1080540801537005ec8800208890cf000034853a0803e810004d08060080bd0d00355080402a75f00060080018d00a8f080b6080044518e53480180800ffd08cd7480420809d31003a70800408001e7080055d017bf9000602423400c20825c67000088806a0803ec90038f4808a5424300066702894001e0803a7900043880500d15d8003a0802fab00c924805408047b104ab5c808c0aa00c01d481d24c01a208009f723b54880180800ed502c418801202e9140002080137b0a4b708052,
  0xc175e100000480120806d4f00cc108048080fa6d002fe08030aa8c0000580671d001ce0816505001be481680801acf000ce480506f1ae402a0b5540c002e08012790349c88024046ce00008080c3e30002b0801018c210004208000a301af9480620a387d500000880a00800dc700385880b60803c890286c480dc080235900351c80c208038ff035f0080f0331ca000de12b90c000457258c006e279880007619cbe400bcac65d40096049d9000760a09d3500000c802a080001f103bf0801e0800da33018e4801e0c0378002c0512600114081e7b500057880ac08004070112e080b0080028395800081b0080078b020120829401cd1800160800cfb76ea14807eb69070003c18cc7800848b4f7000440c12b8003408008bd009f60802c0802077000fb880a606999c003004ddfc007408003770afa0c80ea08111bf00202080ea0800b4702ff24802a,
  0xa68c3000240bf1a8003008030790203588024823ce0005a08183970001bc801a080025f192d7880120816ed900010c807008002e300c15c8072231ed0001a0830e9f0002e4801e1d9660000a08003f100632480660825e410000c0809203e2e4002803e6dc000e08108230029308166080538100387c80b41b5b5c000e08006bb0027e080f603c71c00820803d21000690800e457454001c3d01c40020080e18300162480b4081456f0004048478153834001a023c50012a09cf240060080025100dbb4805608019a90012d0800a0815faf0023348216080013d08003a901bc310002379984000a3d4c58002608012530106c4801608002a10d05c0806e080f3730005b480220280e0009c0831ee5000438803608003fb008c7c801e0803d3f00abc0801a0265fc006c3cdb7c003c0801aff0172cc81920800a8b02a508814401a3f000c40ef0880018100007f0f7de88062,
  0x8024670016e480940801a93019fbc802a02067000180808ce9000ea0801808a6b430000308006080044f00e58c8044290e6c001e0800409005420801c0800443004f388008395c98008408002772e9eb0803a080152500acec80c0080028304707c80d208351d70001688030080b82700265882c0361cb800060800cb9002b3c808495b85c000a0800ae502625080e41a3a78054207edf4006c0803fad00e3cc80100800f17005c0480020800aa91244688004080d811000ae0801225d00400020800d033e0578807c080006102bf8080063759cc00325833d000a8080140002a02cb340010080022300dd04800c073b9c024cad76cc005002579c003c080244d003b9c8004165504006008003c70061bc80087dc3cc00180806fd700302c80160c3270001e080109d25fe84802c08004c7015ca480064ca7b000780800239108f40854c0840b4d0002a8812602abcc0046,
  0x9e140002a0800b65006acc8022bf06b800140801231001480801e0803dbb00191c801c03bacc00d8080095f006d5c8020180003b1b565c8066073ab000be0803e1d00086480444ee0bc001811972c0022032598014a77dad404bc533e1402dc1533fc006e6a0d08002a13f474001c08072f500033c801208000d3059e98800e08002a100743c800a081ac69000fd88026080818900083c804e41c3f00034588078002a0801b25007b5480080803d1b00745c80a81433a40022030e1000120f504c003e0803367031910804008011d7001d70800608024d70aee4c806801a2640042080044905db50803c080067fd8b42880d80800a139e6b7880be02c8bc01b2b4e5b801800802a730005a88484292680000ead1634002a12ecb0004808267e3000080802408023530041d880b81dc0e8003c019710003cbda7e80026,
  0x8002810b33b8801401e470001228ce04005808195010000cc803cbb86fc002c080933d000fbc804208000fb03c5488070080585b000d9880120346a4001a0817cf3001490801028e51000a808011a70072c0800c078ca8000e02ff0c006c077cfc001c08001cd021174801e25ddc000140842a4b0003988072080467b01077480600800d13004de4800a080003b09b0a08030080269b000c00801a083165700004c818a151b18006608033350339b482fa080150500f10884ce2d5c04004408c65410000148004d85274003c0c70d400260b8348000c025b50002e175ee400260336b8006401ff80001a080033b005d14807c080204d00366c802008002dd05cbfc802a0805f7b0004c080100539a0001a0e5c24005495a85c002a02b390001c080025150d34880900896ae7000048800605c52c003e081937b001450803a080aca9004674806e,
  0x1bfea0006e537e6c0006080843b0009f8808808023ef00b3e8802c1800017d50970802208003c7016ac4800805f654000406da1c00500801d0900af54804208058f9000b9081060234540408149c4c00861dd3f8002e04b33c0474043dac0006ac6458002a08050770267fc8002164200001c01ee28000c03b0d000140804eb3011018806c080025708007ed007e71000a0802629008bd480324d571800960aa4340006055700005e17f514001a080406100cd30800401afe80014080189b1404a0803c1091c8004845419800189ab3f8002807444800320800b479ea71c80222c86b000080800943c87620802a0800829004f3c806c47ad4c000a037aa00048080156b0d76d0800208016f9001da4805a0802b7b005b8880364f7f5c002a080513500197880b40806bbd001e5081f2091217700002c857403402c01b6,
  0x40eac8000624534c007827368400f0c154bc01c40d2cdc00ca080011b08005930252f104280814a0007214caac001042ef0400c8080377f0021c4803475a4f4006e08008530887488028080444b00a938801206ceac001e08007db001f3880a408033b9021950802e029d54003c023844003e5b61c00012082580b000464807e1095e0005808004c703d65080060834d5100050480cc045834002a1840680014076ff000040891463000108800208db44001e061aa80040040d8800a40e03c0000a0801d5d02069480ea0801777016038815e8a5cec00c46a3d0405520802063035250803602322c002605e138004808005cf80d8f8801c2bf8f00002080312d000bd4802408acd2f00006480546c09d40022046788003203e7dc0066082602d0002f8800c080052700fc7080060c03440022,
  0x1436c000220800f950579fc80320a20680138d02e6800d8d5e968021c0800e574793c081f2080353b00050c8016088513f0000f0803c08002a112ec8880180838f51000648800808011a700b2b8800a0e412c0024080010712f6e480061a03d000240ab108000c08000bf6803708012080020b01287c8012051858001e080571300234c808601df20004c0804d330010c880a2086a64300003c83560230180046080017f01ddb48008241c0c00300802ce90006a480ca74ab8800020800ed50bfa1c803003103c038408badc300002c81c8080926b001bec805208004cf0b68c8800c36dfb000203582d00042080298f078d34803a089a67f00001880541b2130000c0800aab001ae8801a080078d05cfbc8004032fac005408168d1000bac806e0801c33175178800c0800a9f005000804065f280001208018a70b1234805a3e48280062488bcc003495e95c002a,
  0x8122c90000f0801414f528001c08002f93fd050809012e5b0006e0803db500bd3480280217bc011a0f9bd0021609bed4000e084047d00009880300806a6702163880365ee6340006080fd970039d0804882c700007006d0e00024080631d0028c8803008005cb0518e88006bd61bc0030b60acc002408005e707956c800608009f70109388012080159b00141c81d4080021d02522480ae039db000a827d2c0009207daac001e08052c70035e0800456c208002008005db097fe88012042484008e08003f504c09880740758500082982074003608000c101fb0081040c47f801180801f4b0014e8829a080220300099c813e0802429005ad8800e0383b4001012243c000e259340005208c260b00002480aa20ca580022225ef400680803383000e3c80a86c283402ac080020909538c80c408000e50156e4802a0807d3b0180908038,
  0x620d7c000491b83400120665a000240bcb98006e0859aad00004c806a2f92c800aa06f77c002e08068c5000d9880143914300004080009d08001851d54b9004a0804e2b02162c802a0804681000fa080900800869016c0083ca080568300072c80244da1d400da05d010000401dd780096080004f02f43c8030081258d00029480c608004cf08dab0806003711000080802fa5008c80804e08000170c09a480120800bf5007cc08040080001f2c604080623ed1cc00460800907026610827e0803b230034cc80787de9cc004811c704000a1b01200008080856f00887080ac119568001208016450126548056046f480046052af4007e080003b0800065094f21001e436c8c0200025ffc02fa080080f001e10804e94a744000c40e17c00583dcbe4002a7ef8b800900804c0f02cb68800c5bd8800048333cf000240cb5c8000c,
  0xc4067d000004804003b43c000208002cf8609c0800427f7c8006208013bb007cac8016d9ace8003c0801db300d5f0801e08c838d000024800e6b1d78003c08021fb000b80804c098774b000018816e08008ad00290480e005aa34002208001990100c8808412b1000032080d1b100240482ca080032b06c5d880d608032150055d4801445598c000a08006bb331c208014080d44b001058804208d1ce100001c80220800e1700d65080200802fc3002d50805a080c77300017c802a080130d006118802e2ad50c020c02f9bc01b408004a30045e4804203e448001e020064004456daac008408a5e4002806852c005a89e2180006080008b0b994c801e0800061080015b06cb11003008004b10413d0802408005950055f8846e0af91400500f907c0034081fcaf0005dc80500770ec00660800d69001c18802a08016132fe87c8060080c9190009ec807808268670001cc807608039eb0004f8803e,
  0x800557003ddc807c3fc534003001b33c0050080101f051914802a161468004208028210deaf4801608003fb00bce8806208025070127ac8016080052712c708800e08011c5002e0c805a080033d00459880400800581002fe8811a029acc0012083fe8d00045080e00824655000e3080a6082acf50002ac842008002770194f4803009577ef00000c803208071cb00034080c00800ad9001b40811e08003f100e2a48116061588010e137b64003c4adfac0028373c74009808cec4001e080083f086fd8803408010af0053a080142ee35800160815eef000d14801408377570000bc8028d531a4001e16c4580062080fd6f002164808e0800cc7004368804473c63001ae081ec4f000ad480f0033d5c010e8adf38026c0800ed5011980812c289f78002805f478003e02c83c002237ccf801dc551f6000642bcff8002c08009711126408010067c20006e,
  0x801b7f0270fc802009ee7dd000014805e08006a10957d8802604f3dc00a2021328003008251d1000c9883960800d87002cec8456080f751000410805e0809b1d00b064802606ed28002e080010108002f903e76d001a080021d00699880a608dd0e900003c804a551a88004c08007eb1447e08054374d18002409fab00084033348001e3831fc00660800233006c608008080048b543ef080121a127400161db980002401c1b8005610bbbc0004080071f00c084804208000efcb3a00804a08004070e6fcc801620bd40000c080cf5f001f98801e62ad8c007e083444b000390801a0c035c003608053f500149081ae08019cf04ba2c804202aab000600804d8d0379b0802c22e0c80006272dec00280800e75002364800e107260008808006df0b103080e00802f830132708504080094d01d518802a080016f02024c8064d9e2ac001846c764001e1a7180000e,
  0x80d96f002f5880ae136c5c02040defe400187fcecc012c0febec0072080041b00b7a8800c239f10002c18f788003cd0b02000ee0a884c0032080003d080049d052961401008005030363c083b00f5f600030080042501bf80801608005ad0128c4800208035ef0034108072cd3c54016008001cd1e0d5c801e447c3000329feb9c0048c9eb3c00de080003505534081d40808dad01289880129da06c00be0801e3d0015188018111738006c0801a7d013ad0806656c6640012080f01d004c808002080158f0020fc801808002873613c4807c08004a900ebec80d203f3f0033e6d8a4c00a0a89834004e080001d07b048c00c080f93b000240804e17c8d400a8080115900755480e60c3ae8002408217e70002c080120815af1002f24800c96e41c002e04dd780090ba082800060800a7ba28fdc80bc081ca47000b14800a06e7f0001e,
  0x2347c00dc497904005a019ff8008c09b181f00001080340808b57013d588012a3dcc4001a070af0028e082bcfd0000d4809a0802add0020a08020025ca0000407b588000c01c5c0004a085eac00c4080096b001a7c81f2080266f00c24080182dee50002008001d30ac9f080041cd418001e0d8eac0042080046902e36880180800bb75c2848804a3cf1b4002a0806b9500025080b808176f500048080c0080013908008e900d20101c4080041921089880240856d0002e2ef6ec008603e7c8002e08030e50171cc804a0841ce7000098809c0805f3b0002e080cc08076f10036e8802e95ab1c028a08007f70144e88012061334017a0615800034d07928001208111eb0004ec80300800bcf01cd4c804a586300007644300400c26b8b7000a6090c54006e0c4568006c0806c97000350812c0800aab016dd8800408004ff004710806c,
  0x7ad6c0032082452f00006880ba08012370013948018080684d00169c803407d9f400060a81b0005a02d4740002266e180024080c13700a090805a166a740006083b1130001f080580802cff003d8080425be9e40014027f340052193c500020080b0bf0017908046d34f4c003e04b4580010080018502ce98807a14fa44000a08090fd003240805a08001750386dc80e60b77c000a6080052700afd480c25268b000b2080062339fbac80263b24c0000608093950009dc8076080009702455882060eac0400b208004431387f884dc419c2000120547f40018080c0bb001bc4801023eefc0014c8215c0040080a283000e1c809e01d10800160e097c001408026c9047f0c804008145d9000c54801e42a72800360800a93050f9480c608000a308000a709894100b41ac77800440800083026a10804208018a706701c80300800ec300a454809c,
  0x2383fc00163f2700001e71b2e40090080bc6f00426c800204d9e000480800c0b2e39f0810203b5c4003c6c7294000a72ee80004405474801063959f4000c1620fc001a080035b006fa0804801b670002a080038f0a9924856e08023350cdfe0801a02084c019c080022d03915c803208003fd0043d080ca0800443027a5c8066080c94100021080188e8a80004a066c64004c08180a30000e4800208006ad18d3f0805a33f43c003c0802737060c34807608a678001a12da74001819e89c000c0800355025544802803eb5c00480491dc000c08069170020f4803c45bd9c000e080003d08000ef99b7d10054134d58000a081b8bf0013448014082954002e080d643000810801408077a70054c88022181d1c000c1130ac003608005a701260080ea0821889000714834e0801c2d023a9085d8080007105de60801c08045110011b8801e,
  0xea1c8002c080186700e69080d201ad1400360802ab9014ea0808e08054fd001f2c800c27a6ec001481cdb4000c8d232402b039c504044004fcf40012074c68007c08a5d0009c08019db2204288048081717700160880902362f80024080b50f005dc080260856ac023e080ada1002bf88006a9eaa400320804555008768800a0816475000144800e42d2c8001c0e4a20000208ee14004816ee0c006008726a70001cc80280801b730350ac800211ec88002821e86800a25282c400060801ad5000d9880a203e61c0008080156b0c1e94801e081c4b3000118808a0832ecd0003bc82400801849004f848012083230002408005cf1357a8807e277e4402680800eb9000f3c801e08000c19d9a40806603acec002a03a1a000fe081a85d00043c82f80774e4005015cf1c00d6411cd8010e08000c508003d70206c50050,
  0x852b550000d0810e042304002e08075a70001f88050081f3eb0002c8800a08003f1004d3483a818510c013408004b1003f748042080004703cf68800408000a70698a08002db0a84004c08028bb0471e4802a0801cf3000db0800208191cb000524801811dd040022081ba39001ea880240800a57a5f510800e0801d750069d480c61bf1e8001613afdc027e08050530038e081720331bc000c080122911931c80140c11b8d000004801019e5dc0014080a0ab0001e4809a105f000044080e7610002f88048033a2800280814a1700097880200d026800a0080916700055880360806377007b5480180803f79002f04830206525800a8080035b03342882d408000b54231808008da3530008e080341b01f7dc800605b06800d4080366b005de080b299a41c00c608b2f0008c08002590371f8803602b70c003a080080f005028800e081f3e500164c802208140dd001a888038196ad80010,
  0x1eaa0003608043e7018b9c80120f70f00034137ad800380873c0f000118803c048f8000180214700036080d81100325480b808002f5004bcc800645a8d8000c080038f018c90812608072d900aac4809c28df34000c080095922e0e480021c1f90005408000bf037b38800409ff0000020629a40004080050325f9d4801a08007b5007c4080060854b9900015480300843e8500039480f412a38c06561457c001ea7695840018024204003e0804465000640802a6aedc4002a460c180006080017516f4a4801e08065f30083908028080017f1e9600801808007c3002430803c141378005408025130f0e70804a08002b31aeabc801205732800303cdd08002408158ad0000d0803a095d54000c0955a400180801a050462848042130590000e3234dc009c18849403160959d0004208006d35a1cd480120804327001098802c,
  0x800013080036d174f01005054e9e0001e2a78dc0046080006708002e7070579002608002cf064f648126080125f00530080e2806c0400020809a8b002c68800a443a24000805f7bc0064c5277c0018080007fbe60d480180802669013e24802427f08400360805a670009788176aa8c6c001c080365904eda48020b23bc4001e01a5e8006a080011504b1ec8108080175d04eec4817c08005653ad314814808005fb003d2c803e0802149027a908186020bdc004c08011450bc94c80320803929000da8802217b464006e080004319d1f880300813f8002801fe78001808690290000a8801a08038dd01610c8022060210001a080410b042554801e083975500014080480cc890004c04f548003c0804e3500f2a081e00f37e0006008029a1072360801a0808909006f2c8012646cb800520926f7100003c802c507f64010047fd9c03de080aae90002d0833608001f30592d48062,
  0x9d10bc0166080001f24630080780aa370003e0f3b14004e083ae1f000118814e080064100474c80360805381002d90808c12c3b801c6080009708001a503d405024ec59470000a080b5fd00044480120800a67722658806c0214e00014c29f780016080044f0156e4810833b07c015e076d8000100800aed2fa120803c0811d770036d88050080003b326d88806c0f847000cc0afaa5500000881a208003590192e4800c4511ac004407934c016608038a700172880320800bc303cdc48036080a3a9004648802a0785e4000608006a114070880340868093000150805602b094000c080224f03ad2c802208027190a324882c0082151700054882e82140e8000c0804d5100052080760800a1f0e9f1c801208006d9005af0803c2499d8001e080112d0175d48066080a7d100b0d08060026cd0005408002dd0104888002151934025e04dd28000c2049d0000a07ab2c001e,
  0x504fc0032099f280078080022d006d48800a0804d9b01acdc801a0ea230001008003970e325080140c6988001208187070011748012039b20009608593f5000244805a0800b290026c0802808001d3080028704cb31000e08018ad139684810c0804b0b00522c811a080d939003b588114080128f1bf120802a080e717002cf4803834481c00480a652c00644cb3b401ce01f0f8057008535fd000378803845c9c8001e0800b51001dec801208075b50004a8803c080dd7d001100802a0e5e5c000408173110001d48014046784002408564c005a0802b69002f808028127b900002080f9a3000164804e08007510072108012535f5400420e34c8001008008c312bda8804a0bef1fd000004800a2ad5600038080170f0009b0800c082487b000158804c1b5a00006e08018070296b48162308c60002a1bf02c006a1e787800480801bd90039188048089ee6d0000488026,
  0x5c5d7800a208325b70001dc800c1e7fac002408044a1000d3480346e7fcc00ba089b68004a08018670095b4800a08003d11697d0801a0801aa70013ac8286080047f1dac30803008005cf007ef085520802363009da480aa180638008a080c22f001354802a019bd0001c026298000808009f51eaa7880960926fad000014802808005110d3c5c8026080078dbd87a0800401ca580038242b580060081a2eb000b08800408a9600014080010f08007b5016d3900700857c9d000078800211f67400480202e400100803d0d005604806c0800dab552654801e0801bc5032070803608030fd006b4c80148fca4c000a02a25800b4102900001a08006231576fc80840802d9d00521c810c08000e901a544879a08006b90306088022080006d080008b27000d009209b31570000108022062cf40096080179f002d60805408018df0021d880085c0878006408012c1002b20800c080020b028f9880121307f4000c,
  0x803c89003f90804a117f7c00f68e8b30006a18db8400e64bcfd0050803aec0000e08037d5002ffc811e15c25800020800ae5673054808e1b85f800b00801079000ff8803c0814f4d00025080220800fd9018504800808008ad0046dc80640801549009aec80320800af308363080128fe73c0018080a4f3000214800608088a5000dd080040409f8003c08000e51dd570802a08002ab0d89fc80ce08009351027a0811808000a72ae6d0801818bac000506048e0001c0800d2b0121c8801e0800053080006b031ee5024c0801db71184c4806c5837dc02760f213003661bf00c0018080a58b005a9c801a0806a3d0034a0807813a63000180801ead0436008042085462b00002c802a0803f6500bd88800408053ff0007e0801208002ef0131048026080024b625390800c02b468002a08001fd013bd4804e0b6c69700000880280800edb04e3a8800c025a40002c0555b80040058f380008,
  0x802813012ad081e60433f402ee0804d2901ce68804808054eb0010188036ab4f94001c23e83c00082eb7c4002809decc00125ff8b0002a0d8dec005a080098f0039a8803e281e54003a08001751b28f8801e098a6c006e06d60000dcd75488006cb7c63000ea04289400660800a8564bc90806008003f500e1f08050080089f01a630808a08395270003748010784b84003c53376c0080080fe690002ec806608006f70048c880ee080018506909c805c081663f00012483c0080a85500025c82ac298004001e08000ef081670806408004c1004a28800cc6d5900002080044901ca9c800c080da7700087480f684aaa80070080340f002dd880420800e6b088d7c80483567cc002a080259d006d208042040fd40036080013904b1b0802a0801af300450c80362cf43000069dd0c400180800a9726748c80fe08042c5000508801e080305b00065c8106,
  0x803a1300156c8008080005902d62c816654eb68001808002d70265f880420802b6d0b5d34839e080015b0a8b98811ec086f40156028380005613e1540072080b8eb0037d0801003ed3000424542e400ced9fc1000040c592800060849b1300012c80260840a87000170803608026d5002a8c803a2157f0000c081b2e90007388048032e0800120b1e34000c5bf53c000808035b7005eb480de0749c0006c080006108000e30d7c49001c0800fb503cc30808c094ef800cc5dbc00003c03d26801aa06b0bc007004f49402964426d802ec0802803070ef0819a41a2cc001608009a901bc90800e57f6a4001608010f11b33488008079f8800160804d3301bfe48002080e90f003bc88034080007f08000c7067801002c034bb80070095e98001e4aa894004e08026ad0abc90805a08226610003248020080b5ff00017c80ee13ab200158,
  0x2fd06c009e0800aa90ff460803a0805a3b000bac802a08013bb090498836678a17c01e008003010800449012d2d023a080001766c858813e0930ab300000c801e27a62000200800da3003520802abbdb9400120800bb9001658806608016cf1c382c801206b648005e0af56c004a040e680028080074b008ad8801a080adcb00362c80120b2640001e64619c007801eff4004e03522800ca08098dd0009b4802a080092b007950800ea81c4c005431759c00a80803f59001c0c80340800ddb00c8f481ca06f400041a08016af1436748066080082302e100822e084454004e08000e504feb880040800de50012008012077394001815867c003208343c10005688094264d200008ab6670003608dc673000044804c0a341c007809f2f400cc08012b534ac1c8026080a699005e48800608003a1269054800a0810ab7001e188024088cb00012bd636c003c,
  0x8d7e00084052878025a988b740024ad680400421e2188007c0417600084061878012e0808861004ea482b2080080523bad8801c14ad2000e60802c590018c480220208b0001808107db002be0801e0800313bf34b481082922cc000c1ebbd400860800821003d1080346fad880062080160700b06c8018084a1850000bc802a39c440002e0800959383c7c80260a2a88003c08157e50000e0800a0801b4104f20c805c0818daf000e7480a208c1d0043e080b4f70001fc81ae08080c90058c88104080c7fd0008b08096080065b02674480d808006cd053c248004058c44002405889c009608ce68006c01d280007e022c140038080277f057994803c080013d014d4c80241c4fbc003c08000f1080024101778d003610d030000a57900c004a067d080064080acf700060080060810d0f001614801208000a7080017b14e711002a08002513f95f48030,
  0x8002cf3749888020146728004008001c9080025f00c13900480800259021a988030963d08006608428b700030c806208005ab00eaf8804629e40401f40801d5d008ac482200aa038900000c80240800043417c84801408014a1054c8c80544499fc001c0596dc0014080061f006acc800c08000b3c11744801262b4c0005208042530005ac80600841945000594801e08021d707c9e0801a0800ddb007604801c08000c50144848080082d39b000b2c80dc44451c026c01cc64010c087193b00002480360800e2f1376a08140080157f072760801ecc1d3c004e08160690002a8803a12945c005c1c75dc012a041da8008c75fbf0000601d15c00be080085fc7e738807e0600cc00080800f0d005a94808e080f60d0007808036030dd401640407a400480845ead00013c802a75ef9800100800061080050b045ee9005a01f89c01100802e030781948048329b9400106aea140012,
  0x1bda00070242040011a7f1ba4003208fd5800d86225c801ce272ac400883ad1fc001a08054910055d8802e0246e4005408fd6c003201b470001c08008337a08f880020889101000044803a23b9800062071da400120716c8007e080094f00386c8510090d6c0022661e1801d00800dd34438e8805e08003e5012dd4800c17b74c00424f5240000208007d3004f048058080010d08001370e937d007a0bfb2800820800d850c6384801e0800757008658803008004cf0087788018080068305eae88102069b940006080476f00262880061101cc005a01a2f8003603e28c0042d72308000e1c687c00060278e0000a080019900e00480540884fd7000084800608023c5001cf880085d1508005a25f62400100adf4c006e9d5e08002808001eb00a068806008016d9025c68802c13e1d00004,
  0x801231003f248006068d00003c99efb8000846ec08000608095e3004dec80240894a5300001c807c080041904a88c801a08040eb001588801e3a3a14005a041d88001c081d4f1000090806e9f12f4002410bcd400ae080028339f370803c47ff4801920800239080032901de6d01cc08001150dcaf4800e08028f702d800803cc13f48002208101a500018c80120803517002760802a9d9944018e041ff000e4bb3a9800780801d23002cf880640802353000c9082d20813b1d0006048004bcd384004208000bf196e00806c080121f0ba3788002080050b152a34800c080163d027a6c8084081538f0002b4801e384dd8006a30000038167bc80300846e4001e0800dc901ec488098a7780801e4080329f0026a080f0a28b8001ca03f80c0046125be0003e01ae0c005808001fd417fcc81040b123c00348382e40012080018509a0e08056152d74002a,
  0x80038f00d9e8805408004551a0ed080340800a610019f88032261604001e019808013c2f85f00104200be8008408cccfd00002085b2080032b080049d00e435001608708b500003080b40802309001728801ad160d4000a084cd03000060800c0805d650017e8806c127b30001a0811cb90002a4804608005a7005c708006080c9cb0086c4805a271b900020019e7000300a573000700800641006b10801a96205c00100b45ac001a02609800c609193c00a2080051744d7e880364dcffc002208032e9001098807234293c0030080064700551480180800a990940148050cb2484006410695c035aa3618800de0801543014094802c088dd6900004c803c1b6c5c0028080017b3568748060086b2c0108080075700270c82fa02faa8006808155f30001e8801e2c228c009c08c853d000064803a08000adcc44408002080d4e100256c802a0ac1f8002e,
  0x87b5450000cc809c699a1402820807a5f019c08812c080044300852081020800097035b14820409b82c009e0800257028598801e56f1dc004e080007108000b5085fc1001e44f9bc007808000a70253b4805a08004c100442080180d63100064b6917800060800f6b0038f4803608020c5003450800e0832f4001604b52800a808008294295e880149f9b30006a044d6c000e07a0c00186080568f00065c81aa08007f70116e08330080006508001b7269301009a0800511004d4c80065dcb40008c865448001e023ec4004614c3a000500800949009ec080f411cec80042292764003601d47800780806227000408801e076fec0006745d10001e069834006c59fc34001815ad1c006608003b91e3420800608057470074f4804e020bc80084080002b098670803c086c7f100007880fc0800c112e6500804e080281b001f2c80200802f290012948006,
  0x8008710311e480ea08000a3080033705606100480b8ab0000a27d56c00200d004c00960804b4900289081540800101081d9882880800eb9106878809807b6c80172259c7402dc1f3b6c00300288e400920b9228001004ac58003c0800e59020430800602d21c002c106b9400120239a8002808007bb005b3880060ffdbc002061b73c00180c751c011432e934001e53bd08008401e130002a0801e25008d5c813e085bf670001a0862408019db001598800a0800e571928f4800e2529b800c41187a000c80801763001bb0803001fc900012c3887c007c117324001e035c8800361dc544002aa51158000c081bea70000c0800c080bd4f0050b8804406566000284a3550001e080039700e9648006080008b01e2e8800608031db01266c80560bce30003c0855f450000c8809a080028d1d7ffc8198,
  0x9006c001416d18c000403f9cc0072089da110000308002305e04001255dfd80046084618300015c80ec40b1240246080a32b000938801c0806a7b004860805a0854dc70002c4816e0802a1d028d10800608054a9001a7c80800810843001a3c80cc07280c004c0802e6f003dbc80780802ba300399c81d602a8f802be03ccbc001608002330e8230803890aee0001608016d9000a148026b3a638007e0e4f4c002e0801ea10478b0803054b010000e4c801c00300816a230000dc8004080018d0610d4804202f05801b2a5106c025e0800c89001bf881240800649021300800c1133280042080135d001dc4815834db24020208362750000908024475d28003c080062b00ed9080120815edb002d8480bc0801433015a5480dc08051c10007bc8032204dd80046080026b039bac804808001b100faec8032081215d002368803c0b6fc0000a01c2cc005c,
  0x803653045cd4801e01bc70001e03447400880808fd5000594804a0804db3000c108040688f50001e0806c8f000ad48044194c5400161c5f0000846f59b8001408003ad5ba230836008002570c9c5080100efa30022408104f900017881a21be87400b408001190184d480f80800dc905fe1c812c04612400181e949c00100818bef001b3c803e0804d05010838801c08199000360766d400021adac00082080197900435c8050022684002e0807a05000b40803008000c5026b20807a33bc2400280803eb9000dd48012080049d298fc880720800a130044c4809e1635c8007804b89801c67e224400c204c43800e20811d35001104807408099cb000eec8012080240b000b9880040801d63014e80801e08012c100a284835005512c010c01df94017408178c300021c800e088d49f0000b8801c1409d0003239030400240852c9f0000ec8010,
  0x8f604d000020803a08006850ea4d480142940dc001206e1a0002a52970c01d4082b0190002ec814a1a1f5000ba03fb44003a13fba800800804e5f0011f880309b68e80006080080f01b86c80b2080c8e30086b8804e081a22d001c5c800e101ae0004e04051c03be687018003004b2880048081e007000348803c08048a102c2e08018b6e4d00080080074529ddf0800a01f32c011087956c00720812efb003428802a08024d90fcbfc805808009590116c4801e08900230000d8802408039eb003f90806c08001d38e2fa881280256d802d608057ef029294803a0a3fc80044084d8d300014080042e4c2800300801dd70274f88020080420500f9f880420225c400a008008270a9d94803e08016d9003208828c5502c0006c080004f03f0a880a8080002925429880900dfff800380238e8003a080ce7b001ac480240b1f24003605c82000aa,
  0x80022301342081180800935070e9080360800a67010e9c803814977c0018080049d009824805808006d90083c480f808011fb0019b481ae080259f0008e882520800c0b004644817c22670c00400805e3100ef1c803c08553c001a77c4e000040414a800023b2aa4000c10000259b3a2c8030081a281001ff480dc08017c9005eec80b408059e301c85480de080215b00198080380828cc3000170802408016a900650880120438f4008208000290800251070aa1001a080162501e5ec8024080102100124c80180807b3b00cdcc802e0800c1130b6e8822208111ad0003fc82c408003df00ccb482d0080041ba5a41c80201863ac00120825def0003c88036083003100082c8046080043f0167d08008039940007879cbb0008e5181e400960806c5f0022f88042080265300066c800e080acd90001e8801008108730001f8803e080009d03244c80046a412400aa04e0d0003a01992c001a06f118000608206fb0001fc804e,
  0x11646c0134087408900002c8354080c893000c1c80521cc27800200800dc90047c8800a0800049080011b4a0635004206dce0014a080e0b900470480500800ef9023b7c808408040bd051f94802429939c00061682b0000a0800bb902bd64801207b82800c008d8f4d0000188018080001d080023b7864f90084080022d03a020802a0800bb700276c80060939000038080cdbb0091d0804606915c00324be2a0016e0800a131e42f4801602a34806e008015b5090368801208000f1ce16ac801c080035b00c924802a08019a30037c8800204e544005808002ef01e654803652c7880036082ac7d00054c801a082f4eb000268800a240fb4007208003ad0119d0801e0800577005304801e52489800600800ae56d9f38806801ccb800240201a000100814c1d000f00801e080043f00f99c80a802988c003808012410017b4801008000bf013e0c8090a8ed84006208001a368cb0080b204bd5c015e,
  0xb8804003c080115f1f369c80480800e6b16c72c807017ed04021e0801b59039d9081540304c800fe50a5e4000a0c0528004202affc0068608ee4007e3f9e4800b8080832900b77880c0080022302fc88805a08005f3036bdc808c080028d0682cc805a6a443800120803c65000dcc804608002cf0062b8800214a3d4029202340000d208022850048cc80380800e950036f480fa7d7c48031a080151f002c6c80540935fef000034801608011fb029af08018080102500d8c0802a080238f026fac806e08000e5080015b011e91002a09d0c8300001c8052080020b080035500970900140b38100028080032901002080500a8080001c081d6f900010880a208083b9003f3c803208048e5000b60800a0801fff03129c800e3353f000062ade64004008043eb00c4ec8182120e60004e18f6d4015c08041e7004fc4801c080ae2300033c80380800e5902e5c48022080566b00036080c20800971002c848058,
  0x802db500577c80340800ce500e30480420800469104a00819808005d5055e3080841de818007a08031db018adc800c1f1444004c0800509016fbc8066082af25000228809e0937c40096083105d00019080e87726e000a806f9f0017a3347c400980802f750012d4802a01f468020e38067c003e0c83c000b8430c5000506ad570002e080ad450070bc80502528e400360801c130009e880642c4180006ebf3c9c000608001bb08003d100cff9005a082ed750004c48030081f1410002d4803408004ff09ae0c8036ca61d0000693d014000e08080cb00191880420800071029a04801e0807c69004948801e225664000c089e8cf00001c8030080166f0c4bbc803052047400d208092c50002b08084318f0800a092650802000807aa10011d880be04dd9c00080805abb00067c8034092d6c001e9f3d6800320800581c638d4801090d5240050,
  0x80029365037080120478ec00140801d9f00f62c804e05c3a8004c3c9ed000440800b99477ab8803c02ad900046078c540006064ae8000e0812d6f000afc800c7ec73400a608001eb08002ef028579004e081157f00048c80cc080178d002694837808053f3030d2c812208000df020d50804e04d444004205b430000a024b7c003c0810aa500057c800608197cf000258802008006550f87088088c4a628005c0800ad90025d080e40357f8000a080141b24f51c80240800b6f031dc480260816c490000e0800c133c78004eba871400de0800f67061150809a080061700504c816e0800cf1490260812008001df22d520803e01d5e40088080007f19aa3c81d0071edc01207460740142901dd000681a3960004c08fed1f000048806808005db00702880180800fa3002ee8801c0d2a50007808002810a55a0806e080139f006694807808003e50147bc805a080551b006860811a,
  0x264e10000616176c00620edc20001c0856d85000258802c080f88d00011080060a55b400360801a51001d488030054698001c033cc0000c019788006008004cf6295388002137f54003a08025f9004a70803c08006d9b8438880f224fc5c02ee0800cc765795885e806d288011a2a703c000a0801ead000f60800e081251d00072480100800595005ea4802c05f56c002a08057d3002788800a0826a4004e2525280042092fc4006c08008230072cc801e0800cb5020730800c32443800122bcfbc00120804e17039990801401c958000a407f04002a0800c2f019680803c0800fd90024d8801e08037f70335c4801a0f1348000408003a9005c7080301fb210002c0800bcb3c12c880580811261000be8806035dc1800a20e919c0168080352d03195c8158492cc406827540e0001408034c900e588802a080386500cf34800a,
  0x8091db002e7880240382f0001e8c645c0058075084001208009eb030c0080360800d210049ec8042b698b0003c0cedd8012003601800e60802735001c6c82b810a44400b2285fa80026035ee400b4ba26ec001608784570001088084019a7000267aa77c001c08000f103e09480120803cdf002d18802a0805d05003c3c80f0080245f06389480620801391001b708162087f1630000d481b6080016f00f500810608009ad0d1814803008032e903fcb4802c0800c2f005cb480944397f400088d127400400806a930117e480560802a970131788028b51f5800140e4f2000221824840006080014b080037300dc5100d208026350006cc805035724403ae32f750001c82057800800800805002f98804c08000e501b7e080720807195000444800c5614a4001e0801df900796880f0080023b995fe8803259275c001c0800a670068dc800e4217900010,
  0x80748d0015fc800608008ad0137e8809008021d700db188012065d24006e01f88800ac0800c918b7bb0802a0801e01001d6480180802a1d0010d4800608008cb00702080540234a8005c024b8000fa6b969400200800b1b0c6e0c800626b94000c4738bb800147b19f000d60c195c059c08b38bb0000ac801208007b5031dc88010080050903b1d8806e08002ef60f9d4802809ea81300000c800e08037a3007f608052080089f52db44805a0e7768003808002f9037bb88004080003508000b3506791003808006b900e920805e0801d7100d0bc800808981a100002c8010080026b13838480ba020e800144080ce7d00079880f60946bbb00000c801e097050001a3b872400280e3c4c0008082258b00095c80b8062874009e0802d61051770801805b4e0004e076484011808009fd00f3cc82e429dacc0006080052f01454080160597cc005c08927c00160814bf30028b0802c,
  0x800241ab7480800c0d7f1800de0f046c00600460b400a2c69bf800122cdfbc00b8226ca400300800089080044303c09d003e2f2ef800960800cc748cb548154019cec064e08a2f230000a88072080f8dd00015c802008182b100011c8006080955d001478801e1712cc00340801e17037d4c805a08032170017408032080147100102480480801df9000d648010080001d3dbc24800c11cfac003008000df08000e54ffc2d002c0814cfb0012148012080421f002158801c27ab0000c609059400020800a21002530805a028dd4008a0f8e2800d201e31400ca08009771abad08020080046300c9b0805a080ef930001e4802a62921800421d30e40048084c02d00004c804231bbb00304084881500007883c2151dfc00160aabc8005a0b76fc003808024850008fc80300801ead0a10d4803611c578000c0800fd9003cd08054068af8007c04b330001e,
  0x8008dd3acd34800c09da82d00000c804e08006a10102c0803c08043a5000e88800202ce6c004c0800f0700a2cc80781a619c005601b8b0006a080013708002bd02a24d0002025948000a2007540062168fa0002808000c7420810800818d60000460800dc9027444800c0800ffb1b4fa4804e08010211ed140802c0809a57008888800c3ef2d0002e0800c4100396c8068330c4400067f51e800a20802a6d08e48c8016d281480014080080f00248080281b5610002c08197c90014f881305067a800122265b4026c0800e4b661a848018034a3c05560800011080008b0f3a21002c0800a7b00a8c880b408030a3000b608022080b91500588c80240840951000054802c0818a4f0022fc807c061adc0006bd1b48000c081f8610001e08032080121f008b4c80588bdb2c000e08052bb00913080ba0800e590021c4804008018fd03eb1480020800773bd7e0880543730d000343156780014,
  0x8002ef064b7080841f3768000a080285b00201c803e8f6ae8004204567c03b80800a7507326c806e08001cf01a1f8807c093870d000030807214106c00060800b653270c0805408016b5013e7880545e13d000420804ce7000ad4805008109d5000ae4807201d4f8002e36a11c004808f526900003c804408058970024d4805421cb8c00facf7c3801f4059030001208390550006048048080079d007a74809402a60c01ca0865d9d00008082680733b0009202f4a400f00801a050019b4801c0820d5900063c801a0800c11001fc080820871c7b0000248078055eb400140803b210006c4806c32d31c005202e3c8001408002e705be80800a0293ac00142da90c000a083f85f00015080361cf71c00c83bcfd4000a0800d2100d0e0800c080071f002e68806c08001a301ff5081f80795c0001a0801acf005aec85c4086594d00007480128f94200076,
  0x6ba44800300810bbb000308828603de9c011a8653080120038c280240080062b021468805408514bd0000308006216084005008005cb003fc4803c08107db00068c801e0801ecb001cd0800601e9ec00f00f4484001e080095f1a3a38801e080b579000b2c800a080100f00313880140800943005ff080700809995006f308008042b800022096ad4000e082fb0d000160805a7dad0401c83c572c027a080008b01d7a88020080014b0800185010bf90352062a84008603ed88001c8892c0004804b5700038130c40001807c9100046080438b01b66c802c0f824c001008002e704a004801a080048b07776881300f5b98001e0a2664900000c8036081f3bb000150800c08007bb0d9a58805a2da35c00c60938277000018806e0e740400520ae768012e0552640264256784000466081c00ba17dfa8004a084278b000574805a,
  0x1eb40004408003a9195178807ca839c0001e080619300161480b4119b740314b517c401721394d0001e080cf19000384803c08003ad0129e48018080080f0044dc801a0800a495c8a78801808030cb001d9880220801efd002ebc807e69163800543fae6001080800097038bb080b0d86af00018170ec0001eae4984000a0801a8903141080a20394bc009e08019a9079030803a028bcc00361951b000c8080357d024f80804c892a88003202c8940648080ee7b0001c48036a86788002a061e340024080010105c1348016027cc0001208090fd00021c8066239850000608003592a94d4800608001eb084498804e080032912a9a4802008002b36417c480460800e7513e2d0805008017331cd39080c6037b4c000c2c9074005a93dc2800100806f3d005c58806631a3dc0030080018502d12c802607f04000160800257050ba4800e,
  0x8054fd0025a8807008080bd0010c8807a08010f1088ffc801e0e72c800a6080042d063c548018044fdc0026080017b12e1d0801c080c8ed001158800c08001b7008ee0802a09f8bed00000c803008159c10024b4805c0803ae100e9548040019e0c0024585114006208005ab11d868806a0807f6d0006e4802a08000ef74cac080200801349004b80804608001a305e9448668a67b5401ce0800b476befa880400809f6d0055f8807a0803f7d0242d4807208af500028080095f002820800e080052f00707c801e08061790051e880100800e5708aac880ae080085d00291c800608000494af40080324875dc00903abea4002a0198e8002208020c30ab8dc808c0b96bc001808050a100761c800408007cd0510e4800221b1d0000a08035d5006d4480142d78c4000408496250001748006145ec000f60800281006d7480180800bdd08b7c48024080028302817c802c0809a250001ac8082080359b02c5808012346bcc004e,
  0xae320003a09756c004208054eb011298801808001cf00c40881ac6e2b20010608044db00ae54800237a99000180805b670111e0802208192d300042c803e0646a0004e080059301858c8016031c08009208011a11807048012086f2e90000d0800a080a65d001044806008000c1080020b0fc9e501c22845f8025e3681fc0378c13bfc0032453fe800063bb5c4001808006070089a480280ebf74006608024af0013b08012080028127a8fc80060814e7500042080080800bc310ceb0800a02aec4000603fb70000608003010800313005a6d005a8fd0300008088a643000020801208027c1003944807201cfd80036c45a1c0066083f3a10000a08018088107d0000b0800a6b2bfc003c194c64003c08002c508400c813a0801633001358851608002873ec16481f8576544003a0800cbb3ee278801408074000d229a0ac0070d36efc00060829dfd0000f08014,
  0x80035f239e488004080024b012d208014080ac93002608801c0800bdd10d5808024021a68002a0d023c004e08017331a17f8806806ca5800ca08006f10052d4838ca869f400060803ea1046cc0800a4bd8fc0002416a680054080041b1753008004043cf80042117bf4008c083224009a08005f3010098830c0802f110850b0819a080122b00d21c8006080010d08002230fa0910040080f9410050108056085c5250000bc801808003b30925848004081e1c0012080282100bfb88008080550d004ef88070073758002c739a0000e208011fb00684c80360800a1300a8f080440800ac102dc988010224508023c080010f3312b080720b01ac00e4080820700839c80ca08002ab16b0f0804aa096f401d808024cd00300c8020080771b00056c800c08012df000bb48010104c9400540745ec0344080986f00cf1c814205880000480d70100014080bc450010a88004133d4000b0,
  0x11c40000ce0800b7b0f0494801008001338330c4800c02a264002039928c0012b93758001c2f5710005008051cb00ca3080663e2bbc005808005270e667c82580800425021ad485ae02f4c800041001a0001a02567c004e13a0f0001c033b5800080801d0901320880900821d33001208800c159a90000a1590e400ae080016f0196208056418f6c013cc4b6fc000c940104003c0800b15008a5480320645880034080023300e8e08008080010708001b7046311001c08037df0009d8803008002ab3218588032081756d00047c804c08005cb00bb1480ce0812ce5000aa084b408000df015fd880389056c8000c0edeb0001c0800b65008d18800e080047f08004ff00740d00121d8888000608c5e402cabccea8000a084a5990002dc804e0801f851357688012112a640086123058001675d65c000e6eebd001e408039e503dcf88080,
  0x3012e403bc080204d0406e4800a08185b10001b0803c0802afb00d668804833cf4801b20801675000fbc80060d9cd8002ac133fc0066126c080096066b8c00040800fa103d2cc803e0803d19023ca880126a0d3c003c080e7490001dc807e02f47000228c3ff4005a3cc048008c08006fd008620801008001b1058ec0801801f650002c18ae5800823f0aa40002080127d26abf0804614cafc00600edf6c003208000530abe00c02a8d443c00160800a7b001c80801e0996385000024851e039fb801e60201d4023808362110000e4800c08035c300102c8026080040f006098801ea3f8ec003408045af00128480300361a400c8059314000402c73c002a09e148001e08009c7003654803602037000a4364b580024080137b29e240800a0874c2300009c8020abf2840028083cf070005dc802c02bc540022,
  0x80177704c56c801e519390014a0800595011b2c80420235c802b408146990002908046138d74000c5749a4002c085b93f00002c801e080fc59003ed88034087c30000c73d50800140800a8b1c0f1080060801b7f02f4948024241894003008071d1000434803c85993c002e08001251f1d4880240801e3d021ae0809e7bac4c01d8081cba9000b648162086c109000030802408035ef003dc880c808010af005828801808403ab0000b8801ebf993c014a72ea3800360807f190143cc804208003fd03bde8804217f9ec006a51bdf004620800b03264f2480600803d9d0085bc808cb9a43c004c0801511002154801408b9c0f00002c80728d5e300022086d267000114803c0800ab520a8f4806205a190001e2e79bc001803ebdc00120802fc3000b808010080c205005220801808045f500bbb080260808ce300058c8018039214005e2ebee801760589840118,
  0x80a9df0016a8804016b16800140801e0100115080420813f490008fc80220809f7d0004f8805a02a54c0014080108520d574801808048e50031b4800a081a173000138802c0800727006550802408057af000c88800604e68c000a0e41680038021f98000a0803ba5000b0480a21f53c0001e080658f0021e4805c184fc40210102a94017a083849700020881f8038b7801e0084b1ab000038801002668800320803a150004c480c00802141000ff4815a1050f000240bd8e80042080118d0302dc809819f144004208065e30118708010080165500ad10802c080386f000ba880222d4a9400120802089070cb080140800cf7263f1880280802b3302a46880360806c9b0002648018a97c1c002c08127250001dc800c0800b57330afc80400824cef00006c838608003f50118a0817e0801b37000a5c817008003b301014480400800d0114b77c80060402180018081e589000b88801a08035a1040f9c8004,
  0x38053c001e18f020001c08012fd0062e8800e04059400362ad6a0000a100002908000e50c78550014080468d02d904803408000bf22502480803c9cac00540806ff500022480942b9cec000c0801ce1000ffc803209283000100332d000ce04826c003a08000ef0141c0806e316a2c0024af211c042a080014b020f88809e0859d110000748136080160705df6082a608004b16cca14800e03a5380024080035b00e6f08076080869900132c80780801981007e6c805408026c9094cd48002080b1a9008d38802409d3a0003a05ed34001e08005ad270db0800e05cf8c000a70284000264f7374001c08003a9184d348038032a1c000a08015cd003978803c080064d1545c08008a06d3000b4921cf801d2089b693000024820c0801357001354800c0bbfc40024021584001e214fd000a008002771835d081fe080022dc0c8948426080008b024fd88008,
  0x1f449c001408010790020bc80d208006f100aa508022cc0e6400e0412e74002a0801ea1005848801e19c954001c08001370151a480aa0804c57000e90800402af480008053548004811b718002801eb88001e01a40c02c40235140264413ae4003208022ed02d9f8801c080397d00cb708098085cc1b0001a081f003c900010413518800481373d800760672fc01380a6af400623671c8007008004ff0800869003a990014608740001612699c00020800511007e508006039274001602fad8003215986c00601f6834000c08072ef00b2fc80040c009c006c08028c100086481860801cc900387081e0144e1000da4b9394026e080074b0025e081e80809efb002f308064080ae6b000618802a2b29b4001a20ac4000240801eef0050d8801228631c00064ca288000c03ee90002a,
  0x8007bb36e3fc806a11d5b8006008030df001338801203d224000e08006d30fa6d8803c0930519000010802a0813d5700022c806003c3ac00a808003719923cc802a0808e7300c058805808029a70011288024080033d090b408006080091d25902c803c08002f902cc04804a0801f01007c78802808004d500349880b4084fc3300009080ae03cf9c00fe08448af000158803a1f197c00b422eda4044a08002a106a548801e0800ce54df9ac800208071c30007a88046d6ccd400660800b9337017081dc0bf8a8001e0b88dc0042080457d0006e88088080fcfb0007f8806611378400260800bcb1103f080123d3ef4004808057010009c48076d48e90002044ea300048080068300328080247a0908000a08026290009e4800610e588006276cf9c01c802239c022242778001da0807f8d00410c80641d89bc0018080083318240c8008055bf400b802319c009c,
  0x80417702473484128dc8e8000206bfec001c10001851bb484801e086e500008080005308000e3b624c1002808ceb0001e0804c9900f47480c208c99000a80ffca0003a52b444000e08002ab00c550800409a668001a080089b0085dc809a23b56000021954c400a803d49c000c01fcac004e046e68000a05027400600593c4003608051e300cd9882840803f410056b08010081190b000b1080320b7ee05000004800c08023c500c3dc8016080029320b968805c08026c9000bf08090083c900024057d58001e080392901a9bc801008002b3005d84812c456d5c02600804f7b00821c801001c08c034408311c005e08001d303cb70805a54a1ac002c0812d9d0000c48070a0431c00180802813001dac80fea08538002237eb7c002408039a70127748032b6a89800ac08008234cfef0800808006ad05d1a08084088fb8004e,
  0x30b64002a5d9d5000780800059080014b474001006814d0d003c6080103f0b3ccc80280d11b40018840234001e0801ca5079098805436d140000208046330105a4801608012790036f08056085731300002c801008217030000fc803802d26c0028030f8400120d78e0001e375984004286b9e0002601a6fc00761a830800120800a9900ec4c8074080194506a76c80400802db300611480b608003cb2930b0813e9c16f40208043c14004a04f25000761cd25c01b2080015d043c0081f00aafa0001808001a504941080540645d800020800101010324802a0888d000660809e3b00ac54806a08016cf00555080020803d85003874803a08000a30270d880180348a800f80805003000368806608cfd5d00001c802e029a9000300800f6700957080028dacac004e0a5d729000010807e0c2834005801c89c01a0080023b00a90c82dc,
  0x557988006c08002ef011c10814a06741c043a0802ecd004d68835201f3bc0056224bb800240a519cf0000108004c74d78001a082f28b000764802808027c50050c48072080074f69a38080540801b6b01a2f880d208008e938457c80320807b2b000250802e10335c003208001cf2dd2d0804624e43c000208009fd028280805408000952059d8803c4a986000240808a77000d48801e0801ce10019dc8120080011b0800191017045000408696b500006c8032093afdb0000108082080486b003aec807e06b1f000d46d067800180801b7f1889d880100832ec1000168801208095b9001854801ace9fe0002202ef44003e08003a910b9e0807c08038d701d3e88042080024b00774c803e1173c8002a0801b47153f5c8010099f0c002c10a68c00820800ec31be32881460490ac005408996c700001c803c08002b302ef0c806c0446140372080ff4d0015708022080675b01eabc801a09dce8009a,
  0x1327d4000c0800dff07b8dc806008040a9002244805c08149b100161c8868080006702e5e4801e0800685004728801a06e614000a745ce0007208c57400480515ac00442866b400060a1aa77000008800608373990000f480220807db7012348807e080027700afd48032351dd8001008268b5000528800e05a8cc00040829b790002dc802ab6f0d0002610e0f40016080011b08001a30236b9002a08059bd014f4c802657e6f800123af834000669b99801da416a44067e1a13c801b6090fb7900003480488eb5d4002a086278003a0800fbb2fddd4800e1891b8001008008c30071e880a20823561001074801405aed4000a0644b8003010afb8003008007bb00aab880240800265c41cd0806c08001b704d268802001d8d8005e02654400145a6bec003408000b30e883c804a0801a3f001a98801c21e6a000300800ddb1b9180800c,
  0x8098bf000270806008002f95dda1080a22800005312ffc80501785a4000409885c002c02269c000c081e3a90001cc8036080b269000838802e4e339c01260802a6b009a8080180800f07002c70800e0c5d1c00482d7a8c001c081560500027c80260800233010ae0800c080330700051880e203a0ec00360802ab9000d08800808000b508000c702fd29008207ce84005cbd36bc007e01af50018a080169f001314829602e2d0001c240e88001e08065e3001ca4834a0805449018368813602d90c0026080e4eb005ab080120800977003304801e08005270eeb1080940806dc3003978800e080861700027480280814ec004208014cb005bf88014b96ed0002408108a70029f8806c08003ad003dd0809c0801625000db880ca8c24f400200f94cc000c0a28bc0076169d40002608004d5063a2480480801e070072dc803a080013325a2b08008044c200046080669b00aa7c8048,
  0x82366f000c18803e08036e901589c801e080085301bbc0800a080116300da3480845f83bc00120800061080017b5c8c810078082af6b0000f08014180000b784da880667661bc001e033a60015008001fd0743c08046080067fb12a0c800e44f698001c08000c7213ea0801e052c74003601d77800420805beb00b52c803e08201770007e880242f6a100028487aa0002a08013c301e384814a046848006286d5cc00be0800329004fc8803206f224061e04a8e8004c08001eb3f9e4080200801af301b2008028,
]

theorem S0 : RSFrame.seg 52065336000000 52065336997696 0x410400000110500114100114154550455515455554505145504005154555555515545554515505115545514551555515555554514545115415554551545514555154554555555555455554515555544555555555555555555555555515505555554555555455551555554555555154555555555154555555555555555515555545555555554555555554555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065335991808 0x0 D0 7575 = true := by decide +kernel

theorem F : RSFrame.finOK 52065336000000 52065337000000 52065336997696 0x410400000110500114100114154550455515455554505145504005154555555515545554515505115545514551555515555554514545115415554551545514555154554555555555455554515555544555555555555555555555555515505555554555555455551555554555555154555555555154555555555555555515555545555555554555555554555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065336 * 1000000 ≤ n → n < 52065337 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065336000000 52065335991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065336 <= b) (hhi : b < 52065337) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065336 52065337 RSData.cov b hb hlo hhi
