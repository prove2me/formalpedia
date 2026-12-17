-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065308
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:53:48.75681+00:00
-- url     : https://prove2.me/submissions/4a6e5ef7-4ba6-407b-8ebd-b4dd8da4eeae

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065308. Every even n in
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
  0x806b2d0003288090147e080036086ee4b000044802408010af000f4480640bf6640050a873c4001e1597a0001e08002576891a4807239d600000a03900c000c080042d0050f48086080062b15d8b8805e080158f000ccc807424759400dc967a34000e0800bc36e30b080ee080114503816c80142599dc009a080031d0800493006409005a0805789006a8c800e08716b10000e880a0474a080086033dcc051a081133b0000d8802008005cb048698803c1b427001600808d790088508146080159b12313480280372fc003e08008db1b6728802208005a702be0c800808002a501321c80120bc480004e214e74007808013c3000f1c80600805dad00098c805a080055702a68080580800827448230800c0801ad5002e3880382226080028080008305c8c880780800095161778804e5a926400063f65a0001e0db42c001208002b3010500803c05bf0800140a77201634,
  0x660078000608139eb00021c802044889400705fc15400080c15f9d000004801e5d10c0000608004070291c4806a0802bcd000660808c08004a301db488118120198002c080b98d0001c0804856cc5000be080768500191482880800b6f19499484b6080300d0538f8802c08011f50246a0805e12a1f400c6080035500bfb880663e130c0062346778000c0802285000bb0800a1e9dec0020080040f009e8c801806c5b400ba0800d3d38f5e88036d696b400880b6a24000e0800abd002c2080240276e8001830006800b4080102b3689808022d52e5c00264bbdb0001eb95064003a0204c0002030ca00013008009f700d860838c046808007e724ccc000c08036af00053c804008006c542f534800608072a3000258800c0825add0003f0801a31b10c0052080079f051a6881c202cc7c01a608026cb02cf788034080009708000bf0363c10014,
  0x8082f100024c8014ab4754009a7467480050053ed8001609b95bf00000c802608018d70df0f0800c02dd28003a080796700276c8008023a6400c6bf7f08003408000610800251058f2100200f0d60004802b910004008001cf053af0802c13958800a608fbc1500002481f80224940012080008959fe988026724f04004602154000020bfc84001e08006df003200803a20ab64001808007e10e1cfc80f00801d3900bdcc83b43ddd6c022808091bd000f0c80141605ac0012080d565000118800a08001e70800265067b9d00bc743374000c02757400ae46ab5800120814def00220c800608113650001588028080152b008fb880d40342b000b20a01dc005649c7c00028080092f00633080781695000012b29a340002099ce800cc08003550089c080180811ddd000170800c12eed8002808009ad163068807245f75c0006,
  0x48dad400180800f5b1ab69c814a0800d01001b888006642604002e10284000120801bef0055bc80420800a750f01c881460474140064262884001208017e1000ea0803602cba40030079cd4003e056e8800820814f530000cc802408002e301182c802a344b0800f80800257a83cc88084080038f06b6c080de83c044026e197b6801b20812be900079c80160800679053ef8803c080116908dea0802c0800a4902dd58806a04de2c004e0cf43800a4c86f50022e07dbcc01f618bbc8001208000a327eebc8018070854001e0ef4a80014080267b03fb90801ec85b34005473150c001608008cb003480802a08001a31636bc800c1eebd4006e021f380006127a3c00120800463040e588016080007f0f8a8480c0080019102418c802a09bc5350000188096618b1c014a08004d587406880b408004bd0ad2e0842ec3f8140130,
  0x5725c00166080044f01812c80a2080114500e73080062f1da40062140360002409bc68003a0d5c6c0006850008002c08001e7bb534080301243a00012111c7c00420800a3d0a4b58803c1184c0001e0804735000d6c800608007450495e8804808069f7005158803006416800128caca4002a06a4f000040599b8000804538800b46abb9000c646f58c04ba08061c7005af0801208046f90004bc807408476bd000134801288bc2002140807b77001ff8808608026f5000b14804008b71c0044080ac93003c64801c0800a5700513c8042c4ef1800265c13ec0016081bfa7000390806e08016f904a6448028879fe40036080153700a63880740801ac900b99080960cd3e400b81777a4015e08c120d000038816c2e5e4000d408577630001d882700800191319bb8800a36d2fc003c08df84011c08029ed019aec8084,
  0x475f40012080164f0518e08016772af4017602bce8006a08005d10b5cd48036081d86d0007988036978ce40006c0e250000e69f434000c0803b7100411480540ecf0c023a0801d8900184085c8080690b00657080ba084885900012c80300801de1014e14800215eed8000c0801a93000d40800c07b788004640be94002c03a0f40042094f4000041781e800b612ca64000a0800c5f002c888012080006108000670f3e4d001a599da000d80804e3500b1d080c0080ae230047f080108c0610000e08969f700002c801c08ac2ad0000b480aa0303b801720801fff00d6748072080004708002b3130fe101b22bd35c011e083181900018081c8115ad002de088195500007c8012270bb00012080004f123a7c808205e3f8002a02bc74001e0800b89002598803e08009fd261ebc803a0800c7702c568801408003591a1d4080a03f9f0000088057f00018,
  0x1a41e8002e090120700003c802a05dac800240802bbd010fb0800e081dd97000134802a0800e1702de2080100800cb5001680804812171000060bafe4004210000612f4a208030080166f000c0080600801139027cc0808c0816c87000158809a0a04ac008438ffc4009c0802b2700998482ca08013eb01eba083c004bea00038080061f014c30812ab7dd0400ec1fb8fc0018083190f000304801812535c000a01f8f00002203804004e0810015003850801e0fb254005208000a7c168f08036080280300366c80140800823167a148040082f8cf0000e4805a01a32800321617d4002a0e39b000120d55ec006c08030850007948040424dc4004e41ac1800fc080cf9b0019808350080010d01a8a0834660c174006c4f4f6401bc0803ca7001ecc800208002ab0209008010064e60000e08010c905806c8012080125f05f4208024831608002a,
  0x803fe904e1e48054080036d017af48022a03da00014d985f800460800d791aa4a480142cb3040024080014b00eb0480160d3d10000208000c702bd6c80060800757075e00800c5e2f68002a5a62cc004808002a100884c8058194bbc0008053264003a0804d51001290800e0859177000044807e019e28009a080a7b90001ec8044080158f01e0dc806c08000c505deec802e0801e4f003858808c080b71300733080069efdf40012080134322e08080b408007550be408801e0809d55001e4c8006080a11b002d70805e0800e7100141c80186908940006080e275004ea8801e08020c50010d4802a0800c8906e3e880cc08018d1000bd0804a0f3ecc0156080acab00019082a00801bbf0007f081f20803d730188bc830c080014b01249480720d853000b4029008001e27808c002e046d700026482584001608000c7019758801208018350a506c80201802a400160800e3b2835a88020,
  0x8002a517a1988096838f4400560809f43000380801809f4fcf00001080340816d33000168804a0823a3100111480540aa4bc00661f9960000c081adc1000788808a08058c1001d9c817e12bdd8005a0806caf0003cc80f221da60004e04d2e4000608218c50002188066080222b01e62c801c080035505e7ac803c023dcc00ec035d5c04d2080008907de8080ae08054110053f4802408cb03b000024805c08011392cff2480040800095080010111bd650050086e9c0058080007f0de6b4801a2f20b80048404098000c08038d7003cd0801c0800013080006b28bf1900200800e4b002888803a115cec000e0800607058ce8804e080044f00644c8088080024101ad0c818c08015bb0010bc804a0800907195490800601f844002491c904000c08003d108004090040b5001e020f9800760800e17031254805a08005db292db881e0080169f0177788032652da4003a080bd590001b0857c082e001000288805a0804e3700d4c4805c,
  0x82aa9d0001e4804c0248f4007208000670800709030601007808284b7000150802602bcb4001e0803a4b007be880300bcc3800700800427080085f004e49003230d874003a08603d900015080ae08001df080030104dcf5013208008a52feb90802a0807187002454800e08011d70014c08060080041b1065808012b0cb64002a0803c970310d88028080dfc300016882100800449221a1883c2af3d54016808013d5129a6c801c0800dcd03a8e4815e32fe30001648bb7400200803feb0034b480b208000530800071037c810020080277f001b408042080631d0104a4800a131c8800aa0803d7503566c80608e430c00102628fc0036c7bb5800a408c214d000040800408004070f82088014142370004822780000640800c0b3e2938815808000c13e14d881ea0809ea100024c81bc080658d0006248174080024b01875c829a080375d045f6080120414fc005608267c50000b080068f5ebc006408165b500012c80020808a7700db688010,
  0x800f6b001774802e080163d00f8b8800209c215d000014801c1061f4000c08004e107dd0c801808a18c005017231c0078080179f00370480040805cd1006b64803e089abc50000a080f402fe3801d608062d700092c836cc32ddc00280805171000ce4800201a260001003d140000c08003770421f8809641b554006628d670001e038a0c00060802fe702c1d88020179198007208018b3003f2c80a60f0d9800a408006fb13bc5080c6080004908000ad586a2d007608019fd0f09d8803e083fea70001ac81cc08045050004d480502650b400d07a7b64006c080018505130c80c2080260b0007e88012825dfc007c081f6070006e4801a08008593679788022757c1400aa08041110012e080dc0802fdd06aff88338021668017e02fc4c004e08bc82b00006080021c0f3400180801079002534809008026810046fc80460800017144300807201ce3c000c08001a508001bb123e350044,
  0x80009d08003ad07698100cc08ca1bd00004881a008020ed0c2128853e020c94000608023bf004260801408021e9009c5880408908f8000c12b220004a08003fb00486480286e4f3c000608001f7080025f04be71001466ae58002408004430aaf00803a08016f700390c800c08000350800049084ef500324091b000a80801c4f06664080ca08d00e500003c8014229ebc016008004cdbd5124804208003f50858c0804808223bd0000f080180800035080008bb82f01006e08013ed11d2a480d20800fd3002780803c9830080004097800002408000ef0711a880920f9a9c006c05726c0600081ac5f0004ac8012104998000a621f54001208001190800407012de1000208005cf1acf248010080892300156c800c147f6c00080802c770b111c8034080010123661c8050176204000a0800db7025968803c080011b080020901e78100180806c19000f3080ec08015f7006ba8802201e3e4009e0801cf900b0c882460801b4717696c8046080001331bde08026,
  0x637f080410080d481000158807c09e880000e5a434c0046092a78006e080008b08001b101bcd50012109bb800780800c11005168803a3cc024009008006fd00a2b4800c0831b8b0000cc804a45263800663d4e4c000a039be8000e0801ec10093a480302731c4006608024b5009c80810c03e1180078dc2c48010403f3d000840c2ff80040091394d000048805cc4e230001c080a0b7003bb880c20806f8f002e64802a081564f000fe080900800047110e0083ca08002b300d914803e08003cb004e70801e0fc1340030163f1c00de0800493074b588016cc1c2c000808002d707849c802a0800a1fa30d78801c08017bf007170808451c55800124443b4000e0803a1f002018804e01d2fc0048c90c2c009a0800be13e0fb8801e04f6d400c29d2c2800842d5ae0016802147000640800d8101381880180805d550003a8800c,
  0x3af90000a58eeac002a691788003208199930000c481b6cc8518000a01f1c4001a391eb00046300f6c003822657c004e1a3c380052080220f00126c804e465cd800c6080035f00ea9c80660804ad50022e0852a2c8124001c082df8300018c801e08049df0131e880060802b9901001480060282c0001e08005ab00600c803c0824d7b000084802c747a6c00489f96c40036080348b00d16880a608119390012fc8002062a3800520802a4f008544801e969c78001e08006fb002c9480125bf728008c1093f000ca2a05f400360395700060d01c7001860b5c8c0008080026b07e4cc80700800907004fa4800e3cdbf8004c08018eb015c60803824a8b0003008466330000b08048afeec0000a08001f7015d74800e3b3450001e14e12c0024da36e4007808005e704345480dc080007132fe748126,
  0x800d6907b654808a08003c7026b5080600578d0005a0f1bcc002019fe4c000408001e704a004803c0811f59004734813408a6d3b00001c801e022ac8001c0800a4902814080cc0802add02638881ca033ea404600800f7f3ff3b482580802881018b7c803208002e349cac0801e053d44007008003350f276c8014080384100aa74802e0806ae701fc20800e04c7a4001e0205e8003c2d8bf000280fb5800018080084124a4d0800201cdcc007c080b6a5001344809e275468002a04a5ac001820860c003408d18a900003c80860800125187ba0810cb974c800ec08001f708002c5019131007008003fd01c4d080d40e5f58009c08036f70146508232080875b00029480140801fbb108efc801c0802969008a9c8098080a45700026c80040801f670102e4803c080041b211c5c810a1130c802940800d6911e7c08018029ed0008208134c30009e48014043fcc001c04b864006e,
  0x20970c002a0801625003e888038094e98005408083d700a9f0801c08013d902dca8802a08002bd00f7d4803e10b74800d204175c002261d100014c069fc801c20815aab00094c801808111a30000ec868a7ff960001008001f30148808006a9ac7c000c086116900018c800608003050f8c70802a080013313b99c800e0800ae5109f60801c1ca8f8000c3f7cb000b401edc8000808006fd02b208800c05770000220809f53000bc48066034170001e0d3c5c006e3eb4f800220913440132069a5000020466840042119b880004019860003ed7838400780801d7500149c802e03cf78001e14f3ac02be445ce0018e080020900f5b4853e0691980008080004705c0a8802a0800fd10015d4800601cc880016081e031000744803e080016700cf50801c080088302f148808608297d7000464801e08001a303b8708046,
  0x805bd50025888010080019105377880020421dc004808009ef013e8c80100804bad002094804a63d79000220810c3d0006b4804a0818dcf001258800a0806be101068c80624f2fe000340900a80002080130700197c80100a9344000c080082302283c82363667f002b80239e0022c0aaf28005c1917b0000a0800283077eec800c135da400420292200018aac31000140e57f8002808004a900691880300805dc7012bb8836208002d703e05c802a080455300e38080180800883003d108030914b90003a547194001808001c90086348030125ea40026036920001c3aed0800c20848e4008a295bd002ce0691740024080210d001bfc804e027b70002a08005150188f4805a0965083000018802c2fedf00022bcce140030080134900b9dc80080802fc30009a4800c01f9b4003a02a810000c08000a301e9d8801e,
  0x2829e4002a0800977102ca880960ba24c00c2080089b00b788800c080254309cd60803608069bb00121c80a05fd8c4017a75f180001a080002906fadc803c0b83dc0016080036d5cb72880026e3aa4001e873b08006408fccb900006080ce313fc4003c01ba0404a80800c11014064808a15dde8002a7de704002a485e8000420773640014080157d02f36c80a208025e10104508048080006d042a0080e2080470f02f04c800e04b560000639bbdc001e0222080010080001d08000c55c1fa9000e04949c008e61c380004a2bc5f4005408150a3001eec80240800067080042d07506500e402cc5c004e0801a2f005258807c0805539000ba0804a080022307a96c80040890f4006e08022750185788028080061f31b018808c59bfc0003c05961801ba0800a3900162c80ae080013d0cf3d8828a956b24049c080017f00c7d4801808031ff0057cc8002,
  0x225240012b5b09000c80800ad9016c00813208186d9000164805408c044001e08067c1000268803c08239870004c082520868fc300007c820a08010a5091dd88472080089b0115748006113298002a080023300a17c80ae3b2578001e08018350480fc8036531540002408058a3023d78804208039830006cc8008080114738ec2480541903940006078c50000a084570d00009c802408008bf0236c48080080285100113c80ee3efaa8005408069290009f080080308c000300801b65000aa080040800bf50cfb88802c35d20000284205d000660a6644023c06619400dc08000e5058734820a0892279000060817a0f2d6c00f8360fc4003401effc000608008ef002d1880020802905001b94805e080597b000f1881220802e070029fc800408003fb951d1480380df41400040559bc000208436f10001408012051fdc00061264300024080201b005b188106,
  0x353a40028081827b00012c809608001df08a48081166c544c00100800de50c26c4806e0bfeb8001208000fb080017b0216f50006b42e880088118368023001b18800d6080085d0056c481aa2ffb6802e4614210019008017f5002910801a035ad400180802755045e14800408013271346f480b653b9e800160808a6d000b4c801e08062dd002d90804408001af00d1388018256358009408014b10a5f308044080041b058d188094080014b00d50080b608005cf02ad64804008001a3080044300ae3d008a080378d02a600803e156a0c0078040c34003c28b5bc004e080283f000680806a0800aab1916f48084080038b121d9480f2084eab50001c0811a0809d1500019c840c080006d08433c80261e320800220ec28c00240b373c002405cc64001a0dcbe0001e779a5c00221000191017be0804a759bcc00162486a0002a23676c003c0803ae5000d748030,
  0xbc76000a8080039700465080507bfd90030608002f55d8834805808011ef085b8480240804b6d03222c801804e27c000c53e2e40008087c16f000044803c08032e9007e74808208024d70376988066082e50100006c808a953928014c1a7220010008172990001e082e82d08d0005008116c3001f1080124656ac0024080028d00db94806481c30c00388007a400360803c0d0081208090081091b001580808e04ad8400ae0eab58005c080038f0d7410800a5c1cb4002a080075700eb9880440c76a0008e1a98ec00020ce8c000d60802d430a75ec802062e95400160803e3300a518802408007bb22f7a0802c0596d800a6080268f0049a480c298076801420c870c008608062830227c88108081e4f90004a88210189368000c08c806b000020801608001250271d481140eab64003601aa60004e03864c0012306f600032,
  0x827af9000dd4806e080024101b17080040803929000b28802630a3fc003c4540b40012080042503bd80800a08089db00396c8012034a2800ae432cfc010e16347000564184d4002a080022304ef70805ea0c554015208006a1010ed08466ca70f4004a0943f000c00804339009c50809a0800265011a54803c08833ef0000cc800208009fd03e260800408030bf029c88800851ad180046080445100db6c807821aefc006e084e2090001d0802a080075100443c8028080006b5a9e1c803808059ed00b84c8022bd82f800141103b0009a7d10e4001a080972b002fc8837602fae401b6486f90003888da40001008011450c4fe080080801ecb01b4308018080044907aba0801208245dd00008c805e331c80000808028490010d080284ae3200020080166f2b69a0803608014b1000fec80520801367003750804a080139d0291f4806cbb9c54007e0bbe080004,
  0x80035907c830806208f6cf1000034800cc43cf4000c0f3f7c001c32678400027405a000580d4a30015608079b10024848326080007102fa28802e16e87c000806659c008a08070e5001658803a0df55400322cfd2001f00800b990066c080c20805bf1007334803c0808ec700023c800a080d4f500033080740762e800400800115080035b0388f9003e43b8a4001c0800eb900105c800e0800409b0d1a8803c10570000480778700060080e833000cd0800408029ab01da78800609351c0032d4f828002a08001eb128e7c802e0cc078000608016f9003ec48072065e08000c0800ae5025080804e01a54400180801d630080f4817cd5fd6c0454122064002a08001b7080037701bfc1000c03367800b40802fa5004440809608010250085bc8012080002544dc30806e0803383053b6c813ccd002c016a0801837258b68801802985800180ac3d8008e,
  0x1692c0002c01c2e8009a01c6bc00023a6330005e03be4401620800647037b3081be08077350054bc80ae08000df0adf1880604337480046080033b08003f500c66d003c1c5d4400cc080283101193480a40806b8900025480580803a87001f2c802004c60400f0019c64006c02ac4c00dc0802fc306a644803e0802d4d017b28801c080078b11e8608026392734007c6d659c000c0800bcf015654802404bbf4006e0240e0000a080016102ad14800e72593002f40805671000a28809a080078d27bf048186039f180158c79d480006080038b00de4c80462bd580003208000a708000e9037d8d001008005090062ac804e0800e8709c5a08050979fc0002a02e3c4006408021a1007f4480020314600028035b500006084345d00009c8278080018508001cf0b11ad00842b1474006408016db05ff4c80de080088300b4d8801a22027c014808004c1108804811a,
  0x80263503cbd0806e6e923c00181c7c2400340800b8d566e2c808405ff7c0416080118d003c08801008019a300685880e4517800001448e308006c0800ab5040100800a7949c40002082f9e30001288006044ce4006608006b900c710807008023030b7ab0801e36b0040026080241710ec0880d245de2c005a45f3d001860c66c4003a080020b08361080840c3ac8002a020f0401b804f57c000c105ba4001831ab7c002ab80678000a034f4400660800f6700c708812840da3802bec6faac000a05cd7800ae17d21c0042080019108002c507c5d900027b2c0c00a61418280014080254f001a3080420800035048afc802208a1533000048801801bd68007a0800493008834801008000e5035d54807a0808f59004c30801e888dcc001c094d7c00decaafa0026c49ff88013ec5f83c0046,
  0x80e42b0020b880e0081ea6f000d8880de374ac40018cdabfc00580802e190b487c805610bc8000c47ac38800b005a48800580800313017bf88002080526d00a0b4800a080da5d0004b0804e080081500239480364518a8042e0d3774002a0800dc70096e8802e1fd844001808103370000e4805a6b4e5801d00800119080055101b3b9007c16d9400032082b9ab00010c802408069d300ef3c80180801d39001bac801208233fb000140806c080a58b00018880460802e3f015c2480a40cb1f49000004815a08002950fcba080980800935018470813e1aa094000a12d9e000545528880026080f75100376480400465cc0006080005920fb20806e08009c7128dec8262200000530600080aac21dfc003409633c003c080165505520c8056080076d86bee0802e080b01b000264800e08051790058a880cc5c0a70000c080335f0024e880040804eb3000ab082d2080b66f00134c805865b7ac0006,
  0x801253006174807e080001108002bd29d60100aa080214f0006a48040091bde700002480ba0800aab8a7de880b4724890002c0811d65001f48807e024be400b4372cec02a6380f7800e80224e8002008152bf000c98804808f6ee700005880760800e8f004e24803c01c3d4006c01b8dc0066080215f0157e0801208000ad08000fb41b195016a03a0d8011a0d88cc0018229b440004080026b009c3c80060800959019290805c2de2b8003448b730000659aad4002a080059904f470800e09df3c007c0802753002844800cb0e3d4002a080d2fb000570804808004077b612081d662c594048c09d49c00229145c800841b8df00024534eb8004e080010f055f2c80020800ec30011f8801e080296f000ba480160808ab50084c080203037000018050650007009bcd0012c08008410a4f88805008000a361f238800a02009400549e26bc005a,
  0x8007e14cb28080040810673003648802608003ad022c04830c13a11401f20802813000890810821bde0001008005ad00810080b4099978001e0800fd320919c803608007bb005670803012bb50002a0ac3a400023cd858004c080052f0974a0807808001c90e79f0804e0800b57094adc800c0806085000294806c106ee40068096ed401688a0ed4007e0421d80034083f9bf0005a0800c081012f000468807e177b34002a0802849014d488002082cfd70002fc806a081543f000360802408001cfaf5978800e080031d0301048034307f8c004a080013d461f80802808004a900cc30806204c8640048098efe700001c805e080025f1f4ee0801814d870023602417c015667fc280292080189b2407bc810a0b7be0016c0801d7b002b08800c080013d0771f0804e232c5c00180800ce30015b4808c2575cc004e08001750da110801212a454004203b2880046,
  0x4bef8400105a20f4005ca4d79c00302d19ac000a022668000e080083f3d7f9c800a77df18006211d6a400369c16a8004c080003b567c00804e084ccdf0002048078080065b03e9ac83744c2d640046d78b000008080075701cd908082b2c794004e080038b2c1f9080de080103900a08c801e08004431149788492461b44000829d734001002fcac000ed758f8000c080006d0217f0803617a98c00040803325043674800208048a1034e6880b40895a8f000050805202991c00440802fdb0028dc80126288a0002410dcf80024080035fabb350807017a6f00014080065b0c11f88006169b1400101d8aac000ea8f8c000105488e0029c0803d0300a5f8806c08001b703a57080a80803139010340802a112aec005a0800557100f18802a0807441003adc80b4080006d0240d4802808001330208bc80480d18a4000e,
  0x8012c11315c4801608000c7080014b0e8159000e080337f000a04800a112d88000e443c9c001e08001372c3c00808208001f77642bc807a19a2180004080030500a20080d29c7404000c1ad18c009802054c004e080c4f10003e880781e0d4802140638a0000c0800d1f002ef8801e0808d40014086dc1500007c805a358ab0008801b4e0000e0c3e86900000480b80803feb000f6c8006224b98002608016e101cf3c805201d928045c211920013408193db00014880720800529d99fac8030d8007c001615f348002a04058400ba0477c00020113200004ed8ca8400480802e57004a84802e220cc800360f975c0002162b38022608017a500bb1481dc080139300e36c8012080010f8bebe0800a080e84b000c548090108b1c008a08000b503c4388294354b7000e60808baf00085c80ea04487000b208002c501cd948014,
  0x53360401ca2a398003480808eff0049908016030b1c007408016e501142c801202b4380028080036d006e8880ec09b65000040800a935e699880363ff30c002008015651c214c804c08001190af104802c08000ad3d367c80220801a69073638803c084d3210001b0807e08006a11a4eac8236080205f00075881da09d4d4003a081f8b900012080b408005ad0277f8805a01dbbc0042022800001e0b98a4000e081693f0007d88010080042500460880180995cc5000018805605bf0c0084597eb400040800eb70030e4801204b4c8001e080079d0029dc804e0800f0d009060802669bcbc008e7eed4800f224ac1c018c01c06400be08014a101ddc080540855b070000a8807e5c1f54007e020520003808004633082708012638e64000a080028300bef8801428fed000d808024cb0034a0827008000c708001b10d5a410082929e140018d5504c026c,
  0x80024b009e3480300800f0b3537b4801e0800599045ea080020810c87000c94803008008f9037ffc800608010c127a030805808051a3000cc0802a080ee6300011480260800493005ae0803c0399c8001e780f3400280595bc004e03a200001808002e302c4f080060806ca10030848014080b0e90005b4800a080008307d4d8802a080017f08002ef0294850044080170f009704804e08101ff005b1080ca09027c02704c92fc057608000bf019770801a13e3ec00600804eb30004b4802e0806251001c2080d22ab30400140222a4000408007550da97c80503cb7440012080122b048b18808857dd88000240c93c00520800d8101c8f080200805dc7005ef0800a08159e30009fc801408014990028ac80b8080281b01d9f4803208018c70028c08036080206500118c80d808010a30014fc80f008050e30028c48178208bb40026115388001208eef40070813dbc006008121eb0000fc801818ff0c00c0,
  0x86a6b1000024800e0800ed50a57008060080422f007ac0804263d364000c7e85ac003008032b300c0448040a2decc00141a6284001204bae8001c06c0c0003208034f101c214803c0825da7000104802a058a50003a08000471f5e64802011b844005808004fd010824806e01ccf0001c08003f102ec388038095168004e052c1c00d2026d28015a08042b5001f44830247fcb0014a08005f30026bc815608da2e70000508012072a3c00be020e5000de0803e2901c3a4805a0816f610023a0801e019c4400141717cc00660800119053330800a08003a9032ff4806208032a700f758801e0804c6100094c8070081140b00285c8002080074503ed5880dc08004ff00b10080240a2648003018b8f80024080152b336e70801a0aa17c00dc20097c00f2080510b004f4080a21dcc2c02c4690b8c0274080002f0553d482de14d950006a,
  0x80259300807c80a408018b301165480a20803c890038f08114080049395f2b880281c9f08003e18facc0034a67e8c00120803259010e3080201d4730006c08008bd021248801c080384b02f1c080868ca314001e080023900cf888010301218002c08001fd08002f900c101056208d4440006081e2f5000c9080b678e4ac008e080b3a5009f4880f605c19c01be08ab0e3000040805402bf18003c1a92a0002a08013bb053084802a140f680012020684001838b04c00043bf67c000e5000002912340c06617650400ee08018130076088030080076d0b6d78801e0800425bf93ac803004f50c00200800cf1058034800a41bc98026c01e7d000f408028310135a8803804715800540d405000600800035080009709119101480820593000420818c08000590408488210a623d801021bc984005c264afc00841c31d4003c135fbc0028,
  0x801e2501f640801002916005f0086c04f000040802e0800359151a94801809e183500000c803c08013ff0dc11c80d2082cbcf0008888060080e663000f78800e080029308003df00d61d0036072f700042bb103c00d208004cd0ca6588012ad1f6400840806b8700028c805408ae13d00005c805208003f1221eb080aa322f940058080061707eb64804a0800da3004e58804208009c700383c805a083e7e30003e080280a209000200801849207650801201b7f4001808584330000c4800c05446400580c75e401c804328400020807385000e60805a0800bf5007954801c35ad14006804a17c0046080006b080009d03ad89002008000c507383880ea0812db70034b480700800b1b045f2484f43c197c000a08001fd04f098804224ecac001853bf1400360802813016cf8801a080008b080025701ba3d003408000d301a00480a202da98005097cc18012a08013af0147e48032080108713d99080041188a80036,
  0x8002a10066b4803e3b1b18005408089b9001a00801826e93000f00a105000e808147070001e0806e0801b59006004801ec118a8001608008ad907f14802a4e6bb8002681c9a4002808002a5005f7c800c2a942c000804e88c00280803941030c24803e0204c8000a08005991bd1c4810a0e7590001202149c00708e9be4002c0896f530000ac80f60800805003cc8859e093420300000c804808005fb77ccac801e08000ad0800445025f8100120802fb301fbcc802a030e5800c8080b88500773880a8086618003401eb40002c0800f175563588064080ea890002a080960c8e8c00629f05f0007e0800b11041b948034080e25b00030c80fc0800557003fcc806e06c33800240805d0b000ef080ae0802e390147a4806a0800107094800820038a4000012bab66c0004085623f000054801408a1f710000a4800a022c3800a2083bd290006b4802406c0840026,
  0x9e06c01b008000c7231a5480cc33d5940018080147100145c80400338f4005a1dcc8800021b4334002208091bd0064e0800208001198f9cec80040830c4900014480960850aad000108809208003ad123e8c801c0800a49005754811a03e9b800c803810802700802bcd00d89880220800b5d0063e48014080c6dd000ff48024080014b0b1bbc800a080142101062080060806d39000294801208007ed072630800c08000c702a7388014080030503241080760804fff01c3bc801e03eb6800600806e9500820880c2c11d140016b6c26802a008001d301e2e88120080233505a438804408001af00daf080543beda8006603ab340006027dd0005e0801c4f002e5c80080b5634000a080505302b0b0803c01bd38001208026c9000ec480aa08005770044c0811a05473c040608070c30006008032064cfc002a334048006c966790001c08000352c2ba8804a08021af0006948040,
  0x3729400363d59580004065820001a324f140054080009d08001250bccfd004cb9f094005a08016752d2718801a080031d04f9ac802205a0c000324d9cbc001cd6001400620a942003de080da7b001d74816208003ad0043608004080112d010ed8800c08023ef0056408090080a5a7002fa0802408002cf03dba8805a08003a9005f6480120815d93003000807404e298003a08a819300009c80b014bb5c008408043390033a481129adbc800c60d31c4003814c9ec01860815443000290801e0800eed003e1480400801229001a64800808001330a240480520d6fe0002408033730006d88006031d7c0056080065b004a6080048bccc80044080006708004eb095ff10064479ec800aa08006492196748046084fe790001388066080564b008bbc817a76561800480236880152080217d002204801c081136b0001a4802c081984f000c6481000ed684011064d7440240,
  0x6a7338002a080114519189480046220a40002275678001c08004bd0c68a08054080025101ba68803e080f86f000f448028630054005a08015f73133f8804a4e6334002a08000c1069eb0802807da00005c08042730094d8817e03185403620801d63057058801c7a6fd0000608004937f52ac8036080103d0015488018080037104de3880f87723d801840802d0702829080c0192b7001ec0835ce70001388006047a0c005c1720b400ae0806a910152a880120b2bd4000680f878000c4c4a5000181ab54000186ac4f00040080259706c150802a0803e23002fac81aa08004c701f158826a081da7d000264806e07dd38004216fb4c00220829d410002708038081ebbf0000808028479b5000144d5798004e08003a90045d4800a08558550000d8815638a684026048724c00603925fc001608000e5491100813ada665c009c,
  0x98ecac001c41bc74001e0809031000df88078080083f00c4c8801a08057af004a14801e5a1828003c0829afd000df081c8619360003004f9400034080258d001338800c5082c00030080006d4b9ba08014059b28001608006fb004cd480060800fbb045a8080420803b5f003b1c80780806ac005a051e580030085de8003e080609d00edd480ae09cb6000460800a6702331c81a008068ff01067c80ae03d648020e1c3a340044a80274001609ce7a300001880360a936b300000c8114072834000e082f965000388805a080061702064480100805b8702b734807e08e342b00007880261a9504003608176f5000850801208011d70161848070247a7c008a0800059080006503cca90120080cfd1000378803c08013c32540a081ce080064900434480500800c9509c02c801e0808a790122c8807608017c90398c480c00801ead00675c80020a1468003c1a38c003c60535e4019e,
  0x4de50001413b608002a080244d0c6d3c801e08002f9210988804c1955a0003e0804eaf03a774804c08008dd00c4d4802a08017b9002e68829c038380032a095884000408002e3028464800c73e80400060802da1003c00804e08440a1000054802a0806c2b003b108012099e9c700002480724e6798003e083f85f00005c8006080094908b880807866ba70003a08002518bd2d4802a08001e702a0a8801e08999910000b4801208388b7000048800681cbf4005abe4d78001406a580004008000470912008056199b7c010208080650002b081381371a0002e06129c001866210c0120080f8d7000a748014085cc4017e75e7f0000e08037d50176cc801608007ed01b468809608680770000b480e008004c1074fb4801c067f2c0020ad5784004602bc380036235e3c024e040030001e08002a104c76c80cc08230a700031481c80943640228,
  0x897f4001008fb00300003c804808151b50002048156089f31f00001880f0080004904c698801a7f727c008408135a9000b5c8016080037725a5e0809e02cef403ae74dd8803240d4fc000100839d750002a08018057930007808006530277808002080004f06a6948016080011b0800551025a71006285357c003c080d54900067c800a26f70000020ab71c000c08014b70022e4801009e82c004e268b78005a08008bd3e931c804808003df0093e4800c0801387002c9480f6ca40a000140832563000718806a080032903a9a4812008117910011ac81e808001e701183c8262ab7e30002c08001f708002d70112b9001c08008c309fa808006080c9cb00849c8006080df2b000a38801e08cfac700006c801257aed801040812373002600805808005091ca2508110080010d017bd080fa3099b4007a08021e506f54882222a8e4c008a097c8f300001080040e2218001a01b13c000a052aa00018,
  0x81244b000564800808013bb008734806a2b248000bc0805c7d0006f880661f6bc40010080035962d84c800807393c002e0800a7b0c4f50803609644ef00000c8020039814003408415db00015c800803dd740022082c9800442a9dc0003a13e264002002e15c001c08022bd0031ec809e08389b3000098804253f29c00420804ea10005508082db3e040050081792900017c80300803d03000e44802402cd4c0072555b60018005a76000fc100d98043c0fe5500302094bc5500002c8036080fd9f001d8080760804223000dd480028f43100034080121f00d938801218062400440800cb500454c804e04aaa0001008017ff0312c0802c0801a2f000ea88034080026908f70080661b7a04007a1f924000120801c2d040da480a8080399b037564806c080078b0044748066080285b000c08801c080004f4fc7d0800c080017f080023300aed9001e080003d943374802c,
  0x8061cd000b18801808007c35c1d7880280800e8735a7388012479c3400120808ecf001b30800e2d48a400e40813265000494808e69ac50024e08329990000c480ae85875800704a66b804b00800761025ff8809e034804006a0801f9700fa0880d248252c008a08d3529000030801e6077040020a235240006046d9800120805cf9001864802a4587b00012080b4bf0001ac80101ec2f400300800a634b49a48030359b5c002a080279b093fd880020900ac0012180850006a08020a10710dc805c0835e250001f4803a08006790418b080f0085bf00020081f3e5000550800a1d8fbc00180801471000f24802c4717e4001008125a10012e4808a06786000560801e1701d1bc8034080274d029f7c80cc080041b00de8484fa08001d351610082685b767001088a6360000c080f02b0018d8801e76e51c000c4f449c001a0800517078880808e,
  0x2f25c00722c27d0035408006470058988212092e64008a1f8050004005a6f0002a0800751013c44801e08003e5003d8080147f60880024250c1000046d9428003801eed8000a41c1fc00625d8bc0006a054b7c001a0802141002558800c7f78a0007e0802b6d0015648010080010d080017f10758d005a704070005a03b2d400060801b25004470805008001b10181f08072612d3c001c0d0f4400c00879001000174800608010510127c880200800a7b001d788016080f99d00174c80aa080139d0f0688800a358b0c008a0801fe700246080b0086f7a50000808202080156515a1c4847c5fbc340004b690640006085927b0002d0805c08000e5069e78812008054130124a880e408008c300d450801613338c0002080024b00a18080d00806df7000960801808009eb08805080240800ae78b2888802011c138000a0800a850b448c80148afba4008a,
  0x80133709df548046066e88003c0216f0007e088971700002481ec084e14b00003c81ce080b0e90006c0802001a5000006080040f07f9548130080023304a274802c08006a30022e4802e58a220009208028d5044da4834801faa4004608b560002c08050a1008a688004c7a1c0000c8ad9c8008a35aa8c003c09a2240072ab5e6800081f5068003c1d0e70005408002ef74f63880460803c4f00188481d0080195b0316248348080016700b5dc80e80c5184004a08222830000e8807c55eed0003c08023590006a8800c0800059040560809608009d90b8d1c80020801069081410800c75e938002402c8d000ae085b5c00107e039c0002a9c190002808004eb2b3080806e08043f900110c80b40800e5d002d3481fc0809e27000834801208001b708dc6081320801381001d048008385ebc00420803229002b788016080b6830001a48036080d62d0006f0801e,
  0x906ecc00040801d41004674801208000d308001eb014eb100e0087fe7f00007080f4049248052804ed0800f61ab11c0006031ce0004a08001c1011f8c801054d0bc005c10ed9400421cccf000521ef8ac00300815b770004d4806608000e5080014b1a4d2100362d62dc00560e184800043135c0001470e178004c0800ad90a848080780800e0902c1f080d20800c0b7232c4804e285c90001a02716c0018a2f37c00721828480058a1812800024264940030080674501cda4801e1066e8003c0807a7d0026c080460802e85025314813a08027a70061c08096080a74d00db7c802e08005cb284ad880c8032ed8006c0809b2700035085100800c6d20a1d080060801f9705b32480160803f0b0358988014080043f007630800a081087d00015c80120803aa5021e58802008cab80012022934001608001eb0628988056080023b31931c80284498bc002c,
  0x8e554c004a0ae6e8000a8a1b24001e0800bb7005da880080801d69023cf88022509004000e0806c9700ec4881003d2768003c080026b07a010800e08005fb09f19c807e0862b630000b8809608022630023cc84d80596f4004a01f8b801300800d3d009e288080524338002a08005ab06385480a8a9ff2400280800e8f03609c8036080059f0076088006030ffc00020801a7b00164880840800409021cb0808a080722f00316c807e085b200022080152b0385d4807e0801541059820800206898400280779ac007808005d10187a4803205aa78025c081b8330009c083620805e75006af480fc08004c100e2e4801c118adc000808025f70007ac8010080010d08003df05ae950054020ab4000e02ccd8000a265f44009e08006fb022ee880f0080c047002af8807c080086903afb0806e019bdc00720801ad5044b70800a0819247000f24801e2c41e0002cb6b5580006,
  0x3502c001e263e88000a0883ab90000248050cc4bdc007e0801127030fe8803a1cf4ac00560dbb0802d608058f1000fdc83600d0e14001c080082714ee6c801e08745a300004880600801bd900b418803e0800f4700c38c801e1cb010001e40b7e4007c0806a690118d4804208003050e71f8808a0803e8100147c801a2a1d30002e4d970c000c08001c908002bd0290dd001a0cca28000a08002ef2556b4806002015400320aaa1003060804091000544800a0815647000270800c061c38005402a2700006081c7c90005dc80203836a4007e11a2a8002a4865fc00160800bdd0013088006079e54000605bd7000f6080250110a43c853050e864007808063d90002548010083777700024c80600d95e4004a080018508002b3082181005e110a0c005a321510000208327bb00006480ac0819b4013e0801ae3012138803203f9bc001c,
  0x1d23b0002c0802159096ae8827016002801600800b2911f41883ce08013f9002c2c80d6080d24700015080421ad99c005a1042c800120800925018cfc80240801aad009e7c80021033a8000c08327e3000070803087bbd00004080015b0800257016db9002631844c00a844f444000478149400060823bf1000078802a08002dd00c474815e02a6b800162cef2c0038086018b0000648066db6d40002a0800053034dcc80d002588400120800fe9066828805008402550000c880300807e670047488028037c980018080043f3bede880ba081f6ab00156c802c08001250186c481a208002f53d5a6882460a122c001e08046b1023430834e080f20f00014480b6080259f0805e8803063d898000a0800257ad6244800608cc7e1000018802c01a4700034020c88003e019de400600800c6d01d3cc80100806e77019fec80c22190b8005205aec4002a0875d0003e,
  0x9f0348000c080031301d3d080185acf0000120a60440032034e980052078a440030080018d00c30c803c0804bbb0093b480120802a8b00a398801e1abb840068701dec005e080049303b4f0813259b74c011602b2800012b4ff14001c9e41ec000c0800b51343adc800c0c3d74006c124b0c007a02630800c0d42d7800540801d7b001600802a343c94004804aa7c00ee2538c003d8a59bd0027c08000a7019ed880483f592800621ec6ac0048080027733cac480300800a8b088c84800c080511101ff64801e080033b0f9800804608005d1012c0c80da08009a354de408048024d70006a0469440068037d6c001e08000b50b46d080060800c115235448040080032b05d72c800c09562b900000c80360800133080025f0ce6410002075c4c002a8a6ff8001201c69c00ac6c081c003e08295990002508010,
  0x8010f10029cc804601ea500018588d80001a43e2fc003a297c1800200801f51054cb880160802b6900831c802a08a0883000018807201b8040056061a980004480d8000060800d0f012834801a082b693000140802a0800d5551a90c8006471e6000a2080654d00b9b4805a08014cb0011a8801204c1d40022080268304fc80803211e19c00ac06d284002c080159b013fe480842cba3c016c0802da109cd5c812808006230288ac813e0813ba3001b4085a62f1c1c004e08254c9000188800a77256c003c08688750000548006080376102e140801a080e819006f1480100800137016b848008369f7c000a0812c49003a38809c8ae97000ba3774cc0002086e8c70000888016080045500ffe480780800293080062b005c65002605147000e80801aa703bb2080541e81a8011c019d0000c0055480012601aee404d402b90c001cbc50740006,
  0x8004a900f03c8002080b8cd00b5a0800c0803d8500d35880360804d8d00175480822c3bc800a20800ed53c21fc802c678f8c009c080329f000d84801e020d280214080010d0377a085760800371008304803609f5e8001a0803cdd01bdb480ae1b0118000408004090a1c10807453a928000a22131c00120824a4b0003f080142fafe80024728f6000d808012b912d37080760800287287dfc81ac0802923011ddc804e0800abd025b508004080011901c518803e02a73400223edf48003201a804014402cb54001e085bff70000e080100804d05001c80805008001cd137e60807eb58cdc004008f1b400d80337bc003c08010fd0036b480320806cc700357880540800e2110463080160a896c005008005a703235c802a08003f100f650803a02f01c04fe3d602003da0b9a3e5000004804c08012d10031748036029c28000e084a7350003a48018080406d00088c8030,
  0x812c8f0009c4801c5d2f4c00720803143000a98801403d6f000580800049089b208018080018d0984308006691e3c00ae23a01800560805b87015dc480ee0800bdd0051008038080035f00c43084ae244d9400300806c310069b4801408e44c3000064802a076dc8003008000b51154188034171db0023a0803419004e9c801a080b3030002d88036043cdc009497d04c00a408015c5003f04801e08016eb02c4b080d208002ab080032b01b885001c0802e79000f2480261489a8000a0802a4f04527c8014080004708000c729354d4058081b77b00144c8006080229d0008d0800608003291a0bbc803208029a7004c40805408000a7080069d01b179004c08016451d970081f46d9c28042608db8a100003482bc080015b075e9480120800607003930806c0a95180024080233504f4d0803602eddc007a499d50007c08026c3003eb880c20c2f8400040801ac90302c480143dd6a4002a0da710002e2c1b7c0078,
  0x807b5f00f5088016082501b0001a4800c01d8ec00480801b83000ad4801474b78c0012080060d003388802a0301cc00229faa400002080279509d904808e08005cf0136e08030080008b11454080860807f6100070c80040804cf300741c805c0800223016ea480520d5ab0001e178cbc008a08000bf080010d0f708100080ca9f000cc0caac8001c1301a0005c08009fd1a40e880e4519e60006408000df01bcd8802a0981b7100000c8008080396b0013c480768153880032100004f574754803608008cb056d6881980800acf00cd78850835431800065176d4002c1a4fec00543c302c0052104958001808002bd09d9f8801e78d074004adbd61800160388a400a804ba74001e080098904cad08078420f6000a80800c5b00681080620806037003824802405962c009602d6e800180800443149be8828e03c16c00240cb6e40138,
  0x6a3f8004aadd904000a29bb900008088379b0000a0805a0879d53000064801c0801f9d01d1e480380800305080050900578d00a00802c17000f54804e082fca700010880080800427024428804e0843e7f000094802808006fd005fac804a37758800a80ef768016223665c021a080238303c630821e048efc00c402f09400627334c8006a08ac6670000548042080325d02c970802608028310026bc802e0801039010e4880120802a97003c0c804817f24400f8c417d40016082303b00079880d808013870c46f880300804e9100907880f0023aa8006604cb6c002cad242c002830f294004a08001e70c7b80802a0800259101d148096080a033005000800a0609b400260814dcd0003e0800408055b10004c8801a026c2c0018039e14000611e648000c099bb0003a08027350089f4801808007bb01869c815c060b1c02660800ce50b43f8816e35ecc4044a,
  0x535500086180ecc001c23ebb4000ca65534001408032b30154c4801e0807e470080b0802e31b00c003209a910000a080a3790002f4802008010790070e4804808011f500159480247ec4fc007e146cc8001e080038b080085f0054d500100800ae70121ec80540802b3d000da483622540e00354080161b1a8408806c0800ffb084b20802a22030c00240804111005c848048080d53700823c81f878f5fc00121218e0004e08002cf01ca0c8034915084008a083eda30000788066080be6f000bc4800c01e3540006034968000e080d20d000c7c8076080004919b7b0800c045ca800380800dcd02dc08803abf45f4008408001fd7c502480de117ff002047f2d38039c080058103d9b080560811e930000f4804208038e30004a0806012f52000ca09407401988b5a7400c0080044f00d83c800208041ab00ed388012274474002408003ad02bf64800a,
  0x31da6c00a4193bac00120805d41000268801c5bb210003c08006fb00c918802608015f707b1f4808e080006d205530800c03d3c800d25a390c003e1f28c8004080e4e8000208001fd0497b480160804ccd0207488014080050385c88085920800d1f00303c82d6080d3eb0008108012080c27d004e24804e08000b5080028312fcf10014093a99b00002880720800ed5172f54800a1edbf0004408050fb0027c880240800133045e008004080035b18982880060800b7b0031a480743855940022c315c0000219ba040018cbd66400540227d40016080063d8563088030080a6df000c48802008001eb013588800c0807e01001d0080a6080224b003ce48048080563f00af14801408069a30011e480360a1a500018090f297000020808208005810fa0448018080006111febc8038253694009a0802c69028b7880fc344610073e0800745022f2c803609b1db7000018804e080730d0023dc80f2087c265000038804c,
  0x800c5b005f8c8036080013900d00080dc08e9c8032a1f869c00120801a2301317080264ebca4018a0813847000bd0825208043390024b481da03d9f800260b8bdc0012080067f0033e880420803b5304bdf480120888c5d00010080460259bc00084a0704001617a64800422a7014001e0801f9101e378800c080064d014fa0800e32cf1400c48902740020080214f055d2c800c08083d5001e1c806011515c00540807e6b00296c80240800c612d1e1480340804dfb0005ac81040800aa97008348148080061101370484b21eddf0006413f0980038080040f017768808208895e7000024803802df4c004c0802c590013748026080501d00acc0800408000d3080038f016c69005008045d903764880f0dc2d8800286dc5d8000c0800c77694b3080561300c4002208035d5009a20800e0800359005a34804207e8c0000a0805cf900041480ae082e729000570803c0808c8f00364880a2,
  0x8016d9071860800a081fe3b0008dc80120800bcf20bbd880180801f75005358803608067c10003548072080011b0161b88002d32b3c00420f15e0002aa1d38c006a12b65800de3800003531de480e0484f4c009c41de44016c080ab73001e9c8024080058f009f2480de32bde80012080963d00ab54800c080082100fa5c801402e484001c0817eb50017348120080e0030000fc803e080091d1b995080d2afdf0c00ca29a1c8003c04ad60006e08034810009f4811a0f5450004e08030c7007acc82b201edf000060abd1c0052019aa0006c08001cd1c0038801eaaa534007a080037102e5b8804e24945400c408019450dfe9c8032081b295001ff0805808000e308001cf00fa210272291c2c005407525c001c2968140054a4943c000e3ce8b8000c082cdf50005008040080035b0f198080c20809efb005e9480280d9df4000c0823cf50001a48014,
  0x30240000c08008050144d88014080d891003e808028609c30005a68d684004e04b360021608027c5011dfc809e061cd801ea0802a6b001284800e0c533800d20f0cd400b8080010701de44805c0800239080042700efed004008068e10121bc80e0080152b156c2c80e20802485035e3881580802a5f084f688174080e83d00406080187f3b70002208038e300054c80860801609005da0800c0800095080015d03d989003c08006d30c0430807208a98550000ac80160ba900000c223638003e02294c001e4441f0004213ad4400709d319400060803991000840801a119b3400400a2d25500000c800c09f6b4011a08018eb0080408132080048b0d65b4814608021410e9530800408004550141a8802408004d505bc8081e00651c0006e125e24001208004c7adaa4080480801733001eb081da16fdec034824839c000c0812a3700067c807208006f700763080a00805d79010e908008,
  0x80003508002e7051f0100080801ad7037190802a46338400100804fdb0020c4802c0807d390002b4803033a2d40016239fb800140809e230029f08012021304001c270e4c000e237578002a0801edd00200c8004c283a4000c08013490d89b4800e021aa800040835bed0001208050087354f000040800a08000c51e0b3480ae080700f008910802a519fe4005a0804111000d388024b8bf00002a08050c90002dc80420802b6d003d08806845add80214080052900c4b08054080038f0b8068807a0800d6912550c8046080326f013d588048080017b00a308807a08017b90272d4800a08006bb35be30804208b482d00003c83a48820f400ee08000e50a72388288080214f06efe880182246b8000698df9c003cd3c104000208040870334008012080673f001c3c803c080872f00056c800c085d2c003a07624800200800ae704e72880301c96a8021620f76400a2080037709c3088004,
  0x8114610004d0803a08005510033cc80a8080394100045c818247e4a800760aeb7c00780803055001c7480a2282ca8002601a41c001c0802bf30132cc8096080aec50006188008046448002a8c74cc006c02404c001e0800d8d001240803407fb48000e044d5c002802c9f4005008000ad1fb6a4820e41091003b4089bbd50000188090081638b000b288026028514001203206802bc08001670231c0800e24785c001204d80000400b3e8000561664e4003c08020ab07e824800c11590c009608002e302292880160800a6f00261c803208003013782388012068b7c001c23a7bc004e06ebb0004a08352c1000434801608ca6a9000090801804d2e0003601dd54005a0baa800042080fd9f0029c48098893f3c013008000c10a7b1481760800b510e6080807e0c1c5bd00000484e608018df008a68819e08b282f00004c80be,
  0xc00c6c000c0a6f2c003c0940a1f00003c802a0801c5500840080060800a850097bc80f6080143b0039d880120800067080011b0b5bcd00380805afb00167c802e0802afb000b28801808000c74a34a8c01808005273ecbf880120806e33016fbc802c3da7f400f6177230028eb2ab04018408040df001df4800608001f300ace0805614c144006ad9a3a0000c01a3b8001a8f9974006401c704026608017cb164b4080421522840018175b94003c081867900061480165c6928001a080020902f4a480a20807f870020508042080107b0903c4800409c26400123fa5c00084082a72b0003188008080195b0bd08880220354fc001208002ab03ec40800808111170036b080460802d430115448014080033701ad7480ac0800b8d00de3c80aa08130c10004f080242a0da800340a992003000800a998d05a081a62f4af400cc03a8bc005808000ef03db5480d20801b310126a8808c,
  0x8000df063600807208011473fe31c805605113000580dbfc0000c6f5bf801b02a2bf8001a2488dc00d23854300040100002946e750801a2e9d54002a1673f800160812eed000f9c803e080028d00d24080180801e89002d108022080019900aca484ce4000003968330c1fe0591fc003822265c004208033ad0910c0808a08033f1000c04803a08003dfaf0488801434b4d00058080010729c2e0803207de34000a780588000c08001df0b7b108008080b8f90022c0802a1ce094002a5a2908001c360ba0008c1a15a8001c021db0000e08014d50021bc810c0dc26c0002114bd8002a08165410006dc803c03292c003c08039af0150948100080442300a26c819a5104a000c00faf600222410e6c02ca08044bf009fe880e208002f5037464802c081f6f9000124807e44ea50000c01a1080016080007108160c8024,
  0xd021ac002e080298f00bb80801e0a698c002a080045d0634b0801a0809f890034dc806664f550001c0b53f8002a080917b005064801808049df00bd0c80380813c69001bbc814269c84000c61ec2c4005a080009708000a317d90100aa0802ba900080c8030081de15001a0c8040080619300390c871408001990849e4801208006650b688080a2080166f00386480060819a1b0000f0800810dc2000060ad7940046505038000805eb6800060811ca5000cac8018080296f0a75c4809408654ad00003c803e74f318001e0801c1304012c801e05a3a0004208107c000613697000426ce954009008019ab0046e481720ac30800c8080276b001a08800a0800eb7004314803031faf40038082711f000074800c08057610026d4806c080041b0057c482dc44643403cc1334fc00760f66a8001e020b5c00300818bad0001d48038b8dc8400189904b40016,
  0x721e7400521e1aa0002a170784003806f61c003a0dd808001a5fcd5c0040080071f004d348006080008901e828807e08016e520ac9c817653a88001de08058bd00333c81ac080142100d19c80cc13d0fc03dc66b61c0012080cd63000258801e080022300c51c8050026624002a08008f510a57880120812e69000104809a424dd0000808079f301922080060ac67c002466ead4003c08021c70008748028261e1c002c5ef2ec000a1b2208005c02dbe000223e223c00121b8b38005c0802ce3008b00804208015d7003d7c80461d3490027e14947c00ae08022db01f35883724dd0d4005e062988000c0800043221820802c02bb2802f2455544001816bec400060810523000378802a1784dc004a0800e9b4f6a8080047d64180020d2566800180817f09001288804c080594d002670804a,
  0xa9b800042080213503dc6c80640543b4000208016f7001e50805207131c0026427fc0005803ed300032431164005e080109300dd1080b00800a3d00f490816c080075500e658814c08007092ea32080f40801e4909e14880b408000ef433ad080ce132604002e0801d410009d88212062bc4000408000a708000c505e225003c02249400064012080002080098f897b74805801b24c00020800653080071f003311005a08002e700649c80b40801a8901c1b480240800869740e34801807b734002e25890000382e84d0005a08001e7057c94800a0801229007ae88026080019106e5848222d79ca805ac080033709e0208004080044f004008801a89e324005a15289000220801c8d1bc9e48006081f3a90010e0800e191834000a0800209080031d03bf71001401af080040080c70d003528801a0801e6d0645048004080576d00087c800e2673d000be0b8af4008c0800f67042164806c,
  0x1e05d8003c08004250047c0801e080028103e78c803a08010914bf2d0807803d0e0003caa0d48001e0800a1f18d83c806e01eb9000b236b28c033e08011c30078b0832e087adad000024809c022824000608000fb080013907d791003cc59d780036067a04003808016cf01069c8018253aa4005e392df000200f3a30003c06c448008228fd6400420800097046230800e080006d0417ec8054030adc00180800d81002f8c80480800f5314f9d4821a080254b0011e8804808001af0800611008e3900e0173638003c08274c90001f0808208b7cc100005480660832d4f0003c0808c03e0f8000a0800329b5df4c8068080035b483aac814ab41210027c080cdc10086d880fa0b2fd4000c2f832c00480e2a640024204b94003601df28004a110d44011402e6ac0118080024100c45c805608050c901b2b080362008fc00764457b8017c,
  0x7470280034b4cfc00080865fc00058082491f000a508018080045d121e60803808000670800313029271016092dff000668900c400540801c990035048074067f6c00e20d593001b20802333010e1c829e0807e7300f1b080f6080006508000bf07b44500a20ca1400062080c31100841c807208009232165688010080033700a848804808002ab022188801e16e594003e0802beb00439080360846ec10000ac8004080161300752480060803455000b10800e0800b2391663c808a08000ad10018080480800125080018d0203b1004c0800151080031304dfe9002c0802065000e00815a0808957000b4c82b40802e3300051480c0080a2290003a483ca0800133080016f015b71001e266cac011002c3d400220800d3f002f7080d4080035b189278800a082d3d70001a4803c082d0bf00021c8008081bd25000d54808e08001f308002dd027c91003e09a174001c080ae67000e4c8014080598901d18c80040209c400440800e6b002974800a08003b9003c308056081831f00149c8036,
  0x270a5c000208001eb04ebb0804813810001b409c656700001881f807e37803c6a1fe2c0132080029520545880060800a75073e9c802c630a0c001cdc2dec000c87b544007e08170db0025f880020800fef0031f4800c080099b01ce5c8006094ca0000c589e5800461784c40002080768b0001e880720801ef7159b3c800c15aaa4006c0801115004174800c020224003a08035bf004bd8802c02f780003c10001fd0094288034080108703c360831208008bd0099fc8116080022301f3308018080062fadafa0818c0802b6f0313b880b8080035f69181881dc964d600024081f9d900033880123b7b140030200001119f424807608038d5000648801a29ddf40058080ba55000ad480200800f47001b64804072468c000e0800773602dc880160800355005934802408016bd23580c804408014b1000afc804c032274005408256ff00110480180800071078da4809c2c6d54000e,
  0x22b48016e080022d069eac806c08001150800167049105003ca839e404fe08002411c24b0802c029998002218858c00240800151049c5c802c08041b70023548036023eb8003a0801229001554800c08046f90004a480080fa7e40018080029508002a502392d00724c04d800de02a74c005e08000bf60f00080ae08144850000e4800208074ab0059608018080025f01a1b08054057638000c1c7230001e08024cd002224802a0c7b20004808015d7000d108136950f7c037e08018d9072e888374080327b0031c0805808023d502571080020856c2300002c8012080026501ea78804e0811989000a84800a5ed1d800fc24dec00062080017f01b04c800a01f188000208037df001e8c8070046044000677eba800aa1b502c00360820e2b0002188012084835900008c801201c4b0006066ccb000b202bd64003801efa40052358518000e080b1050060bc8004,
  0x84b0c5000294803c0800293152afc80662535c0008401bc18001e0805945000714802c0813f550000c4802e07fcc8004208a5340062149e000010080292105d120836c527628000208138430000f4803c084831300025c80ba0f5f38000c04e700000c0256a8000a080975b00c11480a80aca1c0002080236b062380800c087f3800400f6d680024100002bd3d0a0804a843fac003408011fb006dec805408001b101077c800e0802f09002e60809008000bf19ed40808e0803229051f9c8116080091d0d3078810c438d20015c3f529803a86806e80044080ada50012d0800c167d3800460a6cec00060d0b60006808017bf00f97080780801d4100aa6080549130b8001e08021b5007fc4802408000b3080033b08d945001c02e9d4000c8ceddc001aa831d000580816ae3001500814c143a9800ac8c3790014608006410057ec8046,
  0x9cbdc000609a4e8002a050f94000805788c004619c69800205dcd28005a0800527017dc480580f97a4003c08084f10005dc8008026fa400103480fc005408007c302ce4480ec32393c00c408041cb02790c826a06bf4001e608095b70049ec80900230c4009021c0e4030002d30c000808005a701376c800608001c1020668803a1fe93c0002ca1aa00012092f8e900002c804208002d701c3588006705674005401e1dc00067f9d480018057de800ac0806f7d0004b0806c1132c80014080016708001fd04fa3100b40803daf0037d8800a68415c001a01fe80004e08007c9001f24800a1221f0018203133400100800a93005f04805608000610800065059b01008408056390015e8814808007d3044a48800e23e8ac005a08013f9000e788030080063d1944f8802a080206300103481fe08000ad08001850236d90382021abc0030,
  0x8010b127c62c806a08015d70b731880da198d340040080064d00357c80260800a670b1ff8800408015cd1c71c0807e5eca7c00989c169c00160800aed0025c8800808007cd01955880522c7594001a1dfd8000480801b6b01169082380803565027d808422080033508003b901bf0500367fa89000a208009d916e50c8096460660001003f0c0000c107838000c0864fd500015080f00801fe70010508026083fa6d0002b480060514b8011808024cd00b5f88018080615500f76880600802e7f076ba880c80801b2502f7f88016070fbc00480807f330001d4801a0800fef01d1f8800a08001010d0e84802439c44400260807211004a30802a0806e1500534480421f04c800e82722f803440810e17000ce0804808010730039d0802a08018e500160c83ae10a5600036632f84002e0320e80038081882700075880a0a2a4b800300802d4300af98809c4f99b00092080e9d70017d48004,
  0x48af00010080dc3f000630802021fa70001266835400ca0cea1800f8882218000a080335b024bc4801a08010af0b21208042117574003cb74f94003c02a1340208d9e7d400c2bc5918002e080023314625c806e0800251236ae080403e8c20010a08f53401301aa2640344080586d004de4804e263458000603c56c000a0801a4d014fb88038080028d2adac88030080015b07dc1880360377ec000a08009e303016880121dd684002a08006d30022e0813208000d301770c8162080079d33fb8880440800ab5664130800a0651e4001408010c1013f9c806c0801e0700277c804608002c506a8f080740802e01000b3880b408016db12244080040757f80068028ef800ca0800e27007c8c852e6937c800621cda34004818cbbc006c08009a30299e4801608207f50010e0800e0806e2900037480222052c000600813915003a808032,
  0x64e3c002405b5cc005a0801fb5038c7080324354f400220805ca70006d8806c0820c77001410815208013490236cc8216080007108001a51a084102040c3f2801f808019b51a03a8801e02ce3c0004027cfc00ea08000670f615080301549b0000c080021d48fdf8815e0801795010834801204c388006c080205f0198808006091c4c000427f8dc002a080025908002f90075a900364b9f3c000606dce000bc32b7c8004038c658002002778800100800b7b00aed8801e080f8c90003848084055464003c0801c4f0bfcf4802a8325180096081b57d00066c8006080f44b000f00800c13840800060892bbd000084802403aeb4001e08001af057d98803c143d60003008000f101038080b02c446000180800a21007430855c6a46580018a5faf8002c08017b307cb708060080063d226cf080c40800757006eb88036080022d26520c806608000e52359b08020,
  0x159da0000408df48006008001cd013458818c08013192a60c081ec6344e8001409f1c0006a08162350001d4801a08131e3002de8809c02eb8000e8080013700e730842c080089b134e0880c00800f950168d8800c06dbc0001408cd280036ab767c002a080259d000c088012064ea4011e08001c900d7b88014111710003608021dd008864802a235550007608141290038ac802a1529d000680800b23051e80806008016ed011e4080040800e9b001308800e4593d4007c045e7c01041837cc00be08560ed0002a080aa081081100012481ae44c3d00060080085f346cb081220858f81000034803c01a29c009c0802065000814803604721002500b26b0000c080364f00046880600805747009438807a0803341036664800a4a763000200a6cb7500001080068d6cf4007c080629f02598c8020080d157002744802e08000e9080014b13a3d1003008013570010b08042,
  0x2a828005a432e34001e856f3801340811d0010e5fe9f401ba08000830800443059e21004848cb70002a08000890c792c801a0806fa300066880d0080083f0064f8818804305800cc072500015001c8e000a00800095045060800c08000b30484f8803c19aa3000d404a068004605d6cc0006081adc70000f0805c5fc8e8001c0802fe700096080442dc658019208031a9000a6482140801981042a1480c608000432db4008020051ac0002e1486a4006603937800e6080aa1500017c802232b818007e08019a903f87c802013918c004602fdc001a0020c80008495873800a24976fc0132084722d0000b082440816997000b88800c080aa57000690800202604400420316480070042c48001e0a73dc003e08012fd0023b0802aacaf0c005e3c1b000048105db0004481f4b80024,
  0xddbcc0018582764002e0800259015d2080260815a55000344801e080a4e10006f88016080f7a50007d480120800e7500358880a80800fb51248788002081ca7100038c80280800151026814803008047a500774c801e083111b000618800c15f5100012080199301e8ac800e083cc47000170800a37437c0050080114502e8d4804e0800b2d002860808808020650bca90806e4c9444001e738a180174080007f021f70800a08033670121ec8020a3790c002e080156500f42080920803e2f045154804c60f6e4040a080c5a10017508456a0a1d40010081f29500012c801e0801247002e6880020c8ef17000004802e080059f5cb7b88090336a68000208001b1008594800408012cd004284801802d324001a17ab98000408005092b119080480808d910006c080920f611c004e080010f05b480804003f00000c808001cfc3aa30803422e828000e726934002a080023b6391d8801c08013ed3a3620800c,
  0x28f9801a608000ef00ee84803a08a3f31000018800c0800199080042d016711004408000a3b2f658800a080074f14ac0c81a41a676c002c080028109f6a4800c080187f023f9c80c420e2840018080dff3000ef48018080715d014bec806e080ca750047f8803408138ef0004b0800e080025908004a900c3d5001e080378d000d1880244c6a3000300801a3f0b00f080528993c40012bffb38001408000e901514080400801c81000fc08704163e08002808378f1000558804808015f71376588008068488001e08005d513fab4800ca0dad4003c01cb74000c08004d5006adc80960d7cc800e2814fa400aa04db60001027c7800012080cb05001d1c8024225384001e068478000c150540004425c168005408008adbde9b0800c0802ec10015c8802208001610dd1548066080009d1235b880320807d77000dac803608022f7009e08803a0806d99005b8c8116080087100516880a00801591058ea88806,
  0x1a05a401940800a750021c481c60801597078198800e081d2d9001a6c809443a79c01580801c2d187a8c81da138d90002808001f30e16c0800e080038f02fe9c80c008018eb0fffac805808c2e3f000054800620f988000e090e4400a0080157d00cb048020aeeb7c007c3767dc001489a11c0034067ee4001805e4040038087e74000c081b83300014c808201a4a803b434ab2001b20816eaf0000a4800a080050983f68882ca0801e8f00672c803e27f12801720842a5500003c8068080abf1000574800402cafc00200804a4500f80c8034021684007404904c0022055c98006c0800083298650801410b058001e08057af01165c800c0337dc001e081daeb000508803c08008690a2e0081060822fb700078c80ce08003a1005ca8842c0803f7d03aa0080225004b40012300000393000880300800fd10c079880363e883c007a0800b03001d6881a8,
  0x3aa7000f20805179004d2c801cb76d4400180801aab0175bc802c26cf74006a0800137c9ee08803c0f5ee0001a0e63d400400895663000084803608003cb00a980800645062400060800a13002e688012082315f00084c80140809f910008b4800c08005e70116d48352080228703b6a0804408031ed0014f8801019ebb800060800347013d1c803c08039cd000b04800238fdd00016163be4001e0800f6704bc1880543ff420033008007eb0ecdc0802608005150fb59c801c08011ab01bfe48080080214900331c800c0800679004574800a080023902da50805c074528002423d530007c080116f0011e880f81fa6a800181a325800d208011a10013b48004080158f01074c806e6323f0002a02542c00401816bc00141b1f7c004c08061cd01d57480960c4590003c08000e50129a880021b3c4c001e18000131e1eb88096080059f0299d48106080011b080064900da4101aa,
  0x800175018ff0804e080285d014b5c805c023ca4003001beb4005a11d8380028186cd8001204fe84005a03606000124cb5ac000c08028db013614803608002dd0e7a98801a08020510009c48034081027d00314480382013bc0118080024bab9c848068089295100004c804e08008151283b0805a6bda6400cc08023530077448120269fd4034e087268b0000b88052080008b12339c80bc1c7d1400225650c800784739b800127ba494005a080007f36894081da56436c006e08026c30fea508012081135900028c800c080451300ba5c8094080b8bd0005f4812802507c000a08aa92d000018802c50f8100028083a67f00024080422410a400780800581009d2c801e02019000240d597800501d0a6800783d8e18008ab88c7c00de09c6be900000884200805b97004bc8800c0809589001f108088080001f0800067341a01005a99cbc400de,
  0x8cd313000014801e082c1530001b88054c149c00078082b7dd000070800a3fc06c004201ab08000e08113330002b480601342b4000a08079f70009d880f0297f48004403eba001060800c9d00191481b6080025708003b90119890002122a64002a29e030001e080108721502c80520af590001a080011b01a374800c0c86841000004801e0800ffd1970d8800c0844437000110802208002f5019d9480a2080098f0485588044126b800078080406700f310812c4bc988010671343c03b631f4c00064080be8b000168800c023d60002a177bdc00320db388001008046e50137b8801808001c1116a18805a0b4da4001a8e2dd0003496e898005c08132e90006708018080003d08abe080180801231196df0809608020ff06aa7480660b16f801d28d6864004a2cef400010566b20000c0802ea502e30880800a296800e401a3c00628,
  0x80dc61000c80801e080139d03affc802a080143b02eb50801608000b5016c8c80a401ca240034053afc005438ab7c00120bf088038a080123100746480b003a2ac012a080016109438082b868b530007a29311400340800b990116c480065cfc58002008000432157288034080a43b000600802008001af0c04c080b405951800040823b3f000c9080061946ac00720802a97003ba0800203d7d4005408002cfab155c800687a988000c0800cc70015d080f0240eb0000c02855800183f78880018022e5800481fa468007208015250b5b148036aae198000c08021dd033940809c080002b11b0e8835e080174100600c806e408fb00010749b50003608001bb70caf48048080ed07002fac816808000c108001cf03387d02ee3c4db80068710fa8003608fa4cf00001c800c0d0a240030458734000601da680070081381d001c988032,
  0x800101403ecc800228d51800480f7108007c08460010001208078080657d001fb0803e1fcebc00fc08240e90000d483e40daddc0036dc2e78001624747c000e1e0bc0000a9f70d400660800fe900bd60801203333c004803c7bc0246061ce0001a08005a7d9ea0c8060389c3c0024021674000a100003d19f410833e0818d570000dc80be2320f800840879fa50000308012080095fca7b8c8012080051125b7f8801a0806ddb000a1c804608000ef080055d02f5390054a65a200048080201d00375082f6d284ec006a08002e71d7ed080547c0608000e080605302030c801e0278f0004e0800f4f47377c80700e4f24001210fef000140809917003868805aca871c012c0800295aab00481260588b002d00800565364df080040801a6b139128807e1543ec0026080771b00184080760808461001734803c06bae4003c0838e030005dc8032,
  0x20514c00dac93748004613a10c00440807d3f001004806c01d2b4008e080016f572d3082fc59baa8001208002e701a9248082080025f10ac10806008000a7080028d06d17100200800b23028cd0800427fa6802e826f898018c0454e0001299af8c004408f7d83000014801e35f9f8007820b6d8003c05d9d0001608016f713805480020800b1b088e208028080130d0062d0800e0bc679f0000048036080017f6a21b88024080069d0068808018080077304cc10802a0800097080010701d66d004c082eec10000b4802a08cfc490000308042080189d03660c80ce0bdc700108050f6002f808008050163b0801a0833439000404808a08047dd006ad8804c17c4300002067a8400ae8c4f70017a0803f3d00a7d483e80e3f640008080143313f394802204741800180804dd7005508800c4065f0006808b91d70000808010080425b00f1e0801e10e56400120800223080023b010801002a,
  0x800b9906b29c803a080774b0003f0808408004c10048a88044832f4001aa9aaec401000800a7f00dd7c823c08035ef001ce4801602e3f8004a081b893000bfc806409e744100000c80366334800074080276d066c5883c4b08890001a61602400720a7ac370000088030080040f05ab18800a080010710809c80200800b0301496c804e06aa180052080046901a5448006065da80078080332500103880243c39c0000608004cd00936c803c0800481652fd480c0080ddcf00015c8014080b17f0002ec802a0812815000340809cd50d18018608003b9011d64801601a850002a0817e8b0005c480800c2d8c02140802b2700456c804406463401f204a678012c0801645004f1081540800185107868801255adcc0072080020b35586080621ca0fc00160800da31c6350800c4607e8013408173c90001f080240804d2f01e8f8805441e180002816a8b0005a01fa340048,
  0x2f27f400181b5e8c003002256c002a0800053080038f05f011001e06db240060080013d041fdc800249fe70000c081479d000718803a080128f01413c808c39e69c0010080748d0005c480480800aabc5f5bc802a0b1e5800960800a6101aed4805a08003df04a418808a3f0624003208480a7000050805808005c906444080360800727d0f3ec800295b6f000603ebed0001e081736b0000dc80460808d2900043880360800cfb1e7d1c801a08005e700327880a2a60cf4004e1bf8c8001c024ff000200800bc3012250802808000a308000c71d62810018080069d0f3ff0803608106910010ec857008020a1047d9c823c08007e18b40ecc01e08decc5000010801c048288002618cb9c002a080096b1710888016080586d00159c810a080ecc900017881123d27d40044a04a4c00cc6fb9bc006a0803a670041a0800c201b58000208037c90005cc803c08012470f9ba4802208004073563288002,
  0x8331070001248046100000d93b0b880440800e950f6a60804205c21c00280825efb0008f480020800b5d0eca68808e02e884003e0997cb700001080dc01dc580062080aa950010fc802e7530480092080398305f2c480820dae5001441fb1f8066e1ebd440064080094d0110048030082550b000114807a0802af100191080180af5800046080064700ff54801e080564d010db8800e04663c003a0fdbd80018080103f001a588006080b269005c9480800806fcb00356c80a242b28800641ca520003229e3fc00040f1a4c0026080e143000698802e0811dad001a94800c4696140020d2649c001c02603400020800469037d08801c0800b513b1f00805008001f31730e0800a7e4e2401768f85200030022f00015c0b24a8003c030890001c027e88002008339ad000208846259e2f4036c08009f70f7f24800c01deac0028,
  0x8010732448d8800c0801597002d60801e3c2f34009c0800db700713480ea080cc8b00028880060802c2f09306c84fe08003ad4a00d0803e08058f900472c803c080008301e064801e080033500712080be11c66400da08021e90060d0802808002f90184e0800608007eb051804802c04cd14002a0bde480028080109d007d28831804cd5800380aafef3000008801e0800be18598a480060808a0b0004f0801e04c33400540819817001ebc80de080470501ced080720800af3bf500c80420891abf00002880160805abb01164c808a080011901bfa880a40806ca1004720801203cafc001e08013ed249700808461d798009c669040018a35e89c00180302040092080082700d4c8801c08004eb0bf16080605b99200114143238013e66bc0403fe08001d30cb6c0800408000b3078828800e08001c10800493016755003401cfbc009611b1b800740800641035660800a0808c8f011814802003397c000c,
  0x80021d08008150082dd00e405e07c009a08000e913200080b6080099b00dbd482e0080096b68d2c4815e0801a3f12d6a882700e2868007e083cfc00300318ac0004080569b027504801e080078da919588182081e865000274800a080032908004fd006a81001401e838009c0801b31017e6080040f01f8001e08043a9026d0c802a06b6e8005440e420003808002f909a790801802a340004645a92c001808087c70014f480a202db4000cc080455300073880180800e09001698803c072300029024ae2001fc2257380048021f78021266136c016e08019fd000cf8803008a1e7900009880180802b9901aca88016080016700dc2c801a3831c8001204b87400180a959400a8080026911c7f4808a0800259178f7080660286f4000a08000250800337080071001208b3ec1000054802c05cc44001c080259d038cac80c61388700092284a1c001c080ebb1006d2c801e,
  0x9fc70004c080015badd91881f204733403e0045a0c00584d8764001aacb650005a445aa40006095517d0000108010080012508001390130b1000201c9dc0084054634004604ec480014080299b00529080223acc5c00143b3714006606e3980046080017b01ca348086080b9ef005a208030081da610010c0804c080495500079881440a3e60009e44695c016c084d31100033c8006100002f06180085b80800a3d0021f080260800c6101fffc80600809d1500154c805a08002d731a03080060845eb90003148012d941a000420800f95001cdc804c0800c890188f480380805fc500e81c800c08001a309e0a4803408146f500069c802c0802fa501b1c480220804e5300dd8880323ebe2c003a03a3e0007a057a3400460800265745aa0806c096e880044080476f002ec080360802831001a0c80120805ced000410803608077e10023448006080f88d005b18801216555c000c,
  0x800e7101ce58802808000bf4595e880a4b0b9d00076080048105991c801a0854ef30000708070022dd000960800757b06d3c801807800c00120800647002790808042adb00030080ce4d007a5080100804393003c30803208002090be90c802208012730097f880f27226e4004608000fb051798809608004eb003534816a084226900008883ea08011a7251ddc804e79d4680282080009d08001f30d0f3d004608526af0000488014081a4ad000d10800608013ff1ed53480044a28e40008042c4400c608f9800090080025904ee20802e0dc014003c0800d2d0c17dc8048157974002a0801a89050b08803c02ab10003205455c003a2d883800125b908c00300238bc007808beebb00002480200800139114a0480a00800eb1018ccc8036080509f000b28801814e2480006083ba4f0006b4801805e89c0056080038b01fe20804613440c00ba080112d00456082ba08370d50000d4801e,
  0x800d130107ac803059ee0c00066088980014350e70000a472d4c00080239bc008a5e3288053ea337f40150771e1c01280eda3c00e403c464001615b98800260800c6d0309ac807608012af0394e080080801337003830800a08044d70043a4802008006a32a86cc8012044f7800422d2f2400820962ebf00003080aaa66cdc00466fa41000320824e81000acc803025b3ac00062b95a00052061a1c000810d02c002208006b90022f880480801aff0085c880ea01a79c009608018eb005418804801d9e8020a8e413c001a080315d012d00866408004fd005fb8801e08169d3000ad4804a082bebb00041880420800283170504805a0801e4d001bb080120818f95000224801e080263f0017b080120567d4001608005a700378080204d0fc00012080063d00f094801e1611200012043fe400300811abf0014a4802a,
  0xbf9e8009608011ef1fe81c801208003a108003ad01207900320c1ca110000048382080e74900087080860801f010045ac81da0800f0b0317b08066080051514ae9c80400806ceb00033c804208016bd02cc408018080085d064ef081c808ef80006c0b71680006080d91b006354803008052c90034a4800892c174001608000b3107400801231fac4008001e29c00a209f088000c153f8000b20800871001be4800c6fb25c003c90039c00620e9ea8006c08018d7016eb080222bb054045e080033d00587083d808001cdd954c08006080132d000c44800411172c00420266880012080e6ef000414802a080002f08000970ba451005008008bf98f990801c4de1e8005408005e705337080240800737173cb88074505a80001e0800fb30077cc80a88d189400c6c582f800520fdd1c002a08014450023d0804e0803f0d00798c800c5d318c00064fa1f0001808001af851580807e,
  0x821265000118803408b48dd000030802408055b70002e8805c080044900a69080d619c23c01d0039d9c015a0803235049bf0801209b28c000608016b5040bc080b60800fbb00233c805819e66c010e080c25d00820881ec0eb5f000c23429f40022080048b00d9988020080003d039c38800a080045d02295c8062d85e3000100801459000db08024080052700976881ac48ae70002a03cf14005e080005308000e3072481000889f3300060093a4cd000010802a07a83c00589992dc011013a90c002a0212d802ee08002cf0f529c8174080cae500108480100800c6103d11c8018080c919000354800e0808c9f002c988022a0c61400800800a7f03fe6c801cb8f4940018437bbc00607d50740042558768002462061000500804c210050f080760801afb00854480146e7604002a7f8028005204793400d40806da5002dbc80f608065390013108004,
  0x8024d700d404806e02abf000460801d390f2c94803c0442ec0146080748d01a56084e61aa634001608002ef0800515005d49000834c9d8003c0910ad900002080060800355007fb4800408198bf000894800e0914557000010801608017cb04cb84800e08001cd013eb88028080037308003a900d609000c6d30800018125f10000608b34b500003c8054643d1c005647d6500012557ee402d00800c9d002794815a6f99a80018080020900cb88801e0910b670000248048991fec000c04f31400140821923000074801208077b300c3c88136076b24019408083690035b480d02607e4007e02b4b800ae08043f902a84c8006080051117658080320802d4d00064c800c99505c001805526400ae37c01800b4080ae610008f0807c02b1b800aa0806e3300d93c80b2095e20016a064ffc021c02f384001c03e904000812dc9c010e0a387d5000010800c,
  0x3572e8001e0802f11005484801208000a3139818806e080038b00698c83be2acc00005cb64248000c09dc3ef000010802e081819700015c80a40800eef007b4c80a80b282c012612acd00010080032b4fcd10802a03b73c001408002ab040a14801c24282c000c080161b003d74808ca5f494001e0800b6f0117508070109110009e032a040196080403f0016c880481bfcd8003608006791679648056080008361d1408078080930b0005f0801c085ff4700004885061d2bd40006080266f0255808058080f4850028b080720800371005a6c805629684000240801471006398801e08000356b6f5480a80804df90039a4802ebba5b00002124cc4001c08005cb211914802a0804eb3006180807a08001eb0149bc805808174010000b480b4080094d00648c808a08000f10329a0801808a2e4b00009081fa0800515b286ac80ac080fccd00558c8212300340000c08043ed006a8880280639d80006,
  0x803d750003f0800634f56c00a401f2bc0046c3da100054107e68006e0803a5b000d0480540801b470024348034082bf670000cc80800800fd901630c8390080082700442483c60199100004246c1800420802ddf0b17ec80d2080005908001cd029041007a5efe44000a0850a310000d8802608154d90004c48004080386f000c0c804208000a708000b50929a1000e04fd0c003c0800db7004f94803c0803dc1002dac801ebffa08005a0840c2d0000a4801c08002570286ec80240808143004014806828ff6c00340800b7b12fe7c806808129430011ec80ca0802fdd029dd880c808ae469000028803a08002510296ac81a6cd6928026401d1b000780800139102140802a08008212bf06c805e08072d9007290800c233a4800b608000970e51fc8246c84f2000228d0e040056293530002208000e942513c805c08284ef0001cc80280800bf5a66cec800c047f4c004e064230007251987c008a,
  0x94513900000c800208b26ff000038803c080183702b460804e080184d01ed24804608018b30050e8800248ebcc0006080062300ad9880400800829003a68803608050fb008b2c8020080115f00a58c801c08007ed02c034809605ac18008c0802653073700807c042cd8002608008050573dc801808031a9001b8c804608000ef08002590213010012080882100de9c80320800337097718804801ddc8007e96ad0c01081b4cf400540801c8b00f97c8658080017b08001bb01563d0030080006d08001992b18bd015e080076102d3e8808206defc001e0801fbb0057a88048290c880002080305b0515b480580800e5d0084cc80080814c9b002e7c8004080863f00a2248032080264b004208805408001fd3054408016080f1d500029480843d7e8c001a081da9d000158800a251b1400380815ea7000944800a026940009e080082904c3e48016080013311173880bc080056502416080282b0230002408012cd003a08803e080019108003f10290a50022475638003c,
  0x8009856c249080420808f59002b8c813a0911d801e6080122900362c846808008db07fde4828808020b900231480460802eb1020760803c08002c501f608801e071034000e080096b005fb0801e080095f001fc4800a080002f08000670621c1002c0837493000148805208020ed00434480482260ec001e0806ff7011a48801e08005cf00435c801a052c28002808001911a1438800e03bef4001008d08f7000084808616bb90000c8e4918000a0800b57001c44803c02712c0012052278009c9d81b0003c21c85800607f099800243fefd0001e0800df31641e481680800061217adc801208000bf08001af1ad841002c08041110224f8802e08e5540006cd4d00004e817d1c002a08035b704a31080300812b11004410801e08000354a4c6c8020080f2b3005a7c80189c301c0004080944f00cf24811a080f8ff0013c880f8b8863800ee2734a4068435724c00b617cfc80016,
  0xbc8540046205e18002a08104ed0011ac801a028ba001560cb0d4001c080616f006864806808019b1009dc480c6080281f007b208052080099b32cb74804408039eb00204480281c6704004a048430001008003730078f0804407a8b8002a08057a900058c800a08013af02b200804a18f874009408060cd0018e48012081348d002760801808b498b0000308042081565900021c86e013144c02da07f4b8004412ded0002404b7d80004208920001e0807b5f0055ec8002080110b00a0a0802208ddb690000248008080036d07b4ac801e080065b3dd230800a0801933124d94801e2b6e0000a208009f59c441c80060800511137310805001d650003008002dd034e70800a6acf2c000208ba4130000288028081c87100025880023cf40c001e080ce51002018800a1020e4004842d20c0008080015d01431480060802755081b9880220803383000a5c803e0854e7d0001d8807c,
  0x4ceb60002e080020904338c8012022320003e080082717a6ec801c084067b000084803608001df1072808012080e131003444800e080092b016ac080303270e0006616b7cc0088a82dfc003e080041b0043e8804e02114c000408001c9514bfc80ae0808885009a68801810b52801d60800a8b105b248562c4f518023c070070001c1a77c8006805f5b80028ba4188000e080da7100262480361bb710000c09d838000a0d1b44002c12ab6400820803cc7006fa880720800da3002dcc801a0808bfd004430800a082464005a66afc8000c02355000020b583400882ffab40018080008b01b57cc02605d980002a0819ec00820802afb007f98800608006bbb4921c832a0811fcf0005e8842e0203bc001802fce40042c73ef800280800d0f0b1b58802a0800829002814800e5093d8001c08217d90000c08026,
  0x800c9100e7008006086aa7500009c8024021d140006c8e56000364c0c8c000e0af31f700000880420805abb00610480765ba3580104085d69d0000e08328404f7000a44b33e8001c5a03f00008080003b1eba40803608006b9b4fe4480041f2774000cac425c002c08300350001fc836c01e76c019ecdb0280064080013d01dd00800623c88c000c7e447c0014080166d003f04802a0802b27001ee08040286ce00024097ed80008080595d0222f8806410cbc0000601cf8c000e08060f50034d88070080037309b6e8800608114eb000294808c09440c1000014802208004eb01b45080140d4d6800d81d11180004080460900a77080cc080006104ea0880e0d642e8015c0d49e0007c01e228060c0923557000030801408000b508ed98800601cb8c002412a70c0018083bb4002402e6fc000a0801a05152ec88014,
  0x8011d123c17880200805149005f78807210d80c00f01983c4001c0809fc7000594803808002391abfdc809c08e924001002009400b408006b90201fc82340800d85013be4820408000e509f7a4806201d97800060807ced00e5dc800a08016d90041e8803c080566b0004508086101e4c0028998514008608077030003288030080007f05a578801269f5ec0006025b5800123905b4001eaee78800300b8ad800461692fc005c080065501bac484440b267c0096080007f01bf2080880814a1d0000f080140800e59002e18801c02b1d0008c08006fb7338288016080263500e574801ed4d690004a01ff3c003a080155f000be88008366938001c02eaa001084935f0003e080042d02b774806a08004631176008020400f4002fa4de42c00045c41a400ae080007108001a5035b69001e0801a2f024ad4801aa9c438006a07848c0012,
  0x6125e80072a82f4c00120800aa9278fd0803008000e9080016108c0d101c8318360013a06b0cc012408067e5006504803e08017d500b5488042438c74010e080577d000478818c4e5b3000fa14f37c00ce080a97f004a60800a20c754000ecc491000040800065087cd8805a080128f062a24804a403060004216774c00046682ec007808006bb00321c80240979bf300000c801e0802897006660806008000c138c0a08032129ca4011895fa540026057380001c60bc88006c08021d7029010804ab175940024027fdc016207103003ee1013f40068373874000a0800d87001110801e081d9dd000a4480c608008cb8266f880980577b8005808016e101bcd880120800427010bcc8006080015b02d198804a26f6b40006080020903e2e88054908570002e0ee88400ec08007d301ff5480583356c400dec230d000e4,
  0x80038f0082dc80ae7062e80010096078006e080138b1d086c80a808b95fd00005c804c0524dc006e08ab269000038807651c06c0026080035b026e30c05408015830168888028350538001a080038b023bcc803a058590008c08000e902246880601fb8980024080105103d270856e080033580e0448008a5ecbc00cc080444504543c804607c5000002045b84001e0800e350058408004080020909c768800c6b3be000c0080091d019c20804408003d10f6e78814e080032b012564802c024a9c002a0800ae5004d30802208005cf00f62480080800e75002ad4801629607000180e3820002c4dbe68003008008bd0137688120ce91f8007808d8a8003c080023310bac0805208000e9040e8480720800a9900397881260800ffb00881481223a2308002208210710001bc802a04a49000380800095208820805a080a31f00cdb4805a08130ff0012e8809a08004490046a48036,
  0x8003df00b78c84d808007ed00489c8020086557900005c806041a94c005801c5e400141b895c00cc080071f01d834801008008c365880c8024080042d0800565005305001a080b381005c0880281bb1d80026080248500103480600e6f540010065964000cdc2f5400920800905024d30803c08023c9000968804612b3ac0018123e0400260cd91001060801381006f0c807e032b3801920801cf9000d5c8020023abc00c608054d100048880280ab7980044080092f0aca60804658a81400060800101d87b7880060a65cc005c0858fab0002d4800c15dffc026811844c02fa7665a8009608f724002a08003e500724880440800463451360801c08329c5000078803e52099400780800bdd7b03dc800c19f63c001c0800abd21af4480080d3c0c00c00d43240006098dff700001080a208002ab00e72c804007a9dc001e4b90900056,
  0x8003130051d080064a46dc00583c31a400780800dd556798480140ba0213000004801002e50c001e08008db0046e080025a678400461941f000540801b2f0034c88086056104002210c788018208005ad05516c800603a208004e08eac1f00004c801c0801807000b04804e0800b1b7d650880920800287092cec80300802a130007f48012229ed000b40311c800160228cc000609610e100003080a2126f2403d832e6bc02e2026b9800660de96c0044080037302825c8012080399b054560802a080227f00875c804805f78c002e074220005a319d040036080042700a2c0806c080708d00c5e8800208014750d17c480060220d8001e08076f101499c8012080549100c54880103cea18005608056ad0031c48096080dc7500758080580800ceb005d308006142584001a0c4f9000fa08005a700891c800c1d2bcc0134081937b00060482dc,
  0x80025116761c802024827c0040099aec004202e5900138080002b0800313192601005607beb400160802eb70116e8801e2d558c0080025cdc000c57b14c005e03efe80062085a65500010c8006c82bf8002208046390102548008080f8810002e4803a123d8001bc03cd08004e4ce384002008003b300890c815008013d900ccdc8142080035b033108817c4b613001b60800b99001f3c80e8080040700468c80480464ac001e19bfa8000c0580b000320ee21c001008012df036f24803c08000df026124808695d728002e080026b750e04801220d8b800d408001af01e6408112080079f0585e4802c3daabc002a84d550003a084be2300011480ce08003fd08004ff0048a10010080051501e3c0802a08042cb001a1c802a1534c80036037d7c005a08006d316cb48801a080220905d934806c7bdccc035a22571803a688e414000e,
  0x52c8f00050094c4f10000108010080741500063081b8080004312fe00801808a1d00048080116f084440802808000130bc43080440ccd48003608008a50446448016083e0c3000090805a08039e5014ed4800608003a10114908090080dbb9000270801202532c00120800287029a18802c0aee300018032ae0000c0857780004080025f11f7008038070850005a080030107dd3480fa081407500016880181c9b18008a1413fc0098085501f0000f4834290e9f000720802597004e4c82e21671c8008e39692400060800ec32278e08020080011b01252080a008003356bc6a08036089156700006c81f417afdc00900805e45001ed48040080314302282480060c1560002c022fb80058070f08001e026f34001408040450038a4800c01b3c400a6080041b348bd0815e080904f000364807c080006b080009d2f388d01b8b141a40442080a4590097088032080a673005c548088,
  0x38802000921933cc037c01cb540012080d4f900096080120801d710e33f4809c01e32400ce049228000c0803ebd007870800608009f7025034800408d425d000024800616b150003c23d37800ec066fa0002208000538fd30c803e3008e000fa080016fd1c52c8120080055700bc94810401c90c00cccd13bc0042025e08003c086c30002208011f500e1e48038c3f64c000408008cb02a714808a1f7ac000bc081e263000c3881547774e00018080275f0244b080200b80f0001255ea1c001e673c30002a030974002e0d746000b4080006d080049306970900180815bb9002d4887c4037900005a0819d29001204802e08028db01d25080cc3adbc800080269a8000408012b542c54080120819cc300072c800808012411c613c806c0802f4d09d64c80162c6a78001808005bf080085f002959002c11708000040240780024,
  0x1dea8001c08000b30473108008080ba7d0003e08046080156b2a3984801e045078005001a138000408004251b9150813e0800209091a6481e204e6d001b60764e40004080019906771c85b404e5540042080312d0048d0800408001a301dfb8801808059f5005d18802c029f80001c0800d81002058800c080009702b9b080300ec4f000080801f0d055040802a080044f532ab48012080018d05760880340800c410032a0802c0804307000728807c0a03b0004208007c3025cd4803c52d2ec000e04c508004c29d1e000600811449000d20802a0800577006564803808031190299fc8028022f5c0006080076d030000806008006f103e9408018080002f080080f04b1b10074080025102be5880ac96453001e81333000040041880000e08017cb03cca4805a030730004008066c5002f7080980800d8d003a008046023d2400b00801de101fdec80221b0c30001808001cfd793a08060,
  0x8025f7005e80800608001afac577480680b2e5c001e03a56800060803b1b004cf480ac05ba3400240c735c0036084d2eb00003080aa080115902b31c826208006851359a882782798a8007213a05400362d8498022e08018ad05259480843f08440016080263500229880780e7828008a080024b08f51480020801b550100a080547f8ce800ac10b4e0005403b3e8000608002d700acbc8032080015b00c69880180b3de83000008801c02a960001a0753a400281f2b7c001e080195b02b920802c08006f1003b7880c448c3c0043a09758d900001480220801cc9013ab8844c080060d0845b08012080055100502c80520807fed00d488804e08012793a23e4801a0ff69800520800e7d04374c801e22a9e800441f88b0001e0740b4004806ae8c00180800d2b00b5fc8018080205f005314804c03e37c001e01f47000420800c9d6fe94c8002,
  0x92033d00002c805a08032b300220080460309b400420844251000330805c1c84780058029f28001e08001cd080028100fe1d0002219c880018080474b0004788096080a7e30005a480b4080531d00126481cc26706c017608001bb0eea00805261964400c808713bf00008c8058083fe9f00009c816e08005f301d1c080da6865e4003a08000bf08002b30789d9001e46be64006eb04500006c0801085006268809c962b9000580801709007a40802a29c7cc007208003a90800653008449007a080071f192094802a080017b02b54081ec02232800240ac120007808c157900005080b208006cd12cef4834a080314303edc8803a0859aa90001bc807a08006491ed570801c1a70a80072080075700afec801e334ff80008cacad80034080082708aa80810a08116e700099480100800ed50287f48012082cfe3000108804208055ed0049bc80b00801ecb00be9c80dc1b936c009e0800665003590802808051b900840080c0,
  0x393e1c0038080af1300279480100ceacc003e080c541003ad08010080010f1acd3080020805395004aec800c04aabc0030080006502795c805a080235900e56082100800515323300802e085f36f00009c803212cec0008808001df09759080c6d899b40020080055112d32480a8081c2010000d48016479c5800440590e000669d77f4000c080747b000d3c802e08000f1015ba0803e080f4130004c4800a08074b100de308018080013d080040901fce100ea081387d00150c81da080074f0047e8802008001010e5ac8800632b05400220804045000468804a0657a4000c07691c0030087464100002c803408000a7053e44c108db0d8c016e080010f067728818608000c10be35c82880bbd1c000208000a720a1e8802a4fd02c001208003a9b47490801810f3a000300802da9001c40801e12127400b4090cec001608042070027f0800606219c002a25cf500002080b573002b6c806c,
  0x8001b73226c4814e0800035065760804e080045d0482c4802a0571b000260801a112398e4800402b374006e08084e30002c0805a08e394000608016eb01ae008012c5287c00040801f39040a1c801e08002ef1390f8808a08010f1115f44811a16cb3000080801ab9004240801201b77c00c40801741001adc80aa0800377007240803008005cb009260803401fde8001408041b7001930843c08061e1005838816e0805539001944801a08e072900002880040800aa91607408038088e4e70000508054083bac70005f8808a49075c001e080599f004958803c34fd60002e0809319001704802407fa340006081b7610000f0803204d2240048047ac4004c11c64c00ae0e49d8003008000490e797880c8080082108f368813027604800727363140092082baa50000d0801e0805ad3001a8c80127a44d000100864300108492ae004c22727fc001208000ad022bd8801e,
  0x116ef8019a14fadc000c0801a030398bc80100800989003384800e08002f5014f9080108ba0700048200d00000201a1dc002808591c500009c8002080224b06d898801c7dc6d000421086fc0024080b0870019748090080275300bdfc80360840f1300004882d2080642b00088c80060961b801cc080065300bc70836e6166640154080c69700243c80420818073002598807e08014330170348044080035b4c4954800a080259d0026108002087d4550000dc800a0aca5800140800259007210803a0813f3f0008c4803e0802dd300280080129bd5cc00420803853000748805808033cb0006d880320cf6dc007031a7b40072b09b80002002a940001e081846f0000dc8016083e681000108807e08087bb000204800e04054001c8080269f092f508142143994008c08008e9001b4480280800aed00e6dc80960800e2704ce7880d2080004708001d3036a75042e08043250125488046081e6fd0003848008,
  0x1a034001409dcf4004e9fbc98000a041454000c01dacc00120fe5c8000c08001671602008024073398001e589ecc003095f46c001a04fc8802560800355012b1c801e0803c85005400801a0ec69c00222f2158006e11956c00ee0485d000360efb74001808020a1000a5c8074080026524dc1c80e244a4f8022e08001cf12ddac808c72ad7402da13e06001047fd1e8002408104e70006b08030b64dd0001c08000ad04b348800813d9f800840433a0003c093b9800300800751078e088040115f680002b7e4d40028080008b0d36a4805a0802735000c0080960d2b1c00320807577000290802208108cd0005f4802a080ee49001c9883fe282f5c00fc080082102f3a4805801cd94002404f38c002041a49c026a233f0801fe085017d00034c80160d9710003c,
  0x80064d26dc2c82e6051720022a5d9a7c002208cad810000188018080103f1ce108800808001b7186208805a080085d15ec6c8022080025709d65080084e1180002a10e4b4003c1c452400107c9c140008080035913c60c8066ac5a58008408117a90008b0808835682000202a12a0002a07940c020409dcb400b40807e4100eb34806a075228001483576000a0080b40b0060608042108a7400120800a39003468808c0214a0000611f18c0024080009d08001df020d1500be0803541000870800e51f30400220889e2b000030801808002510800287051b410006080021d04b89480681d170c00de080079db6aab8851015c2c8002208000ef062fc4802c08004091a1874808408e97c500001480160801c33021378807411a6d00048890440004029c940001e080055107476c801804e0cc00320e5c30000a08056f3000a2c80601352c40078,
  0x2693b800a225b714005424126c000e04de000048080061f078eb080520801e950334a4808a0bd3a80014080002b193d90814218c024006024ca8c01440800eb100291c807a0803ee10010308054080078b010a3880480800925012958802804e2280062080009519caa4802e07e3a8000e080128f0036d48006082db1b00020080048cdc480042030dbc003c0800fd130a20c80263b0e10004c0805419009e8880ec03f1c0003008002ab06bd20806639509c04840800e5d0174e480cc9bd09c005a08396970000c083f60809bc500180c80180801613001314801a345470001608010790123cc802002c714000a08014d5019290803008006df111b10806c0802a2500b718801a080138100263c80240e770c00120803e63006b488048143f9800660809733000274801008aed1f00006c80140d0964006622eb3800fc0ace5000067ae924003c,
  0x7b6178001608006bb0b60c48066080078b432780802406a518001e08003fb0463d4802c98513c004e139768004e080064967d414801803871c001c081338100270c801e04e6a8001e0800283080059300abe500060802a4f003a808006080d17700017480180a6b56100000c80780806601000234836c0800ffb0a68b4804408ce3c002a08008e10f23e0801c03c648008a08425ab00003c80ea02088003780327f00014a10b78001c0474f000143960980078591a78007669e064002a08001610fdea880502f6048000a0801e2508eddc802c764ccc00060801ad501d740800408098050001f8803666930c003208087c500ab388040083f90b0000a880560805e0d0014bc8016080061100ba9080861566f400721727e0011408dbe6f00005881c8022768000a07e0cc00180805fe7000e6482a8083a1870000ec80063900580288080019101b9c88118,
  0x3d1ce8004463c1d0003611e67c0088080127d1feec480120801b37122f7080140802ec1005558800a0802d3b01e26480360801ca3022fc88060080035f0800599004ae9003e080161b08744c800a0800509665f58808c6a9b40003a5b04ac006e46309000107938f00096080066500933c822404193c00ba310bb801ce0803e1d00058c80a2029458030a088ab8900012c8012230bb0000e08001e70c511c8006080055706360880166d3224000e08021e9005020805e08003132c0e4480060852861000198806003bbc800a808006f10043c88084080006b07260080de0800a7f0411248062080005329c48080185e55500006738afc001608006d33e8368802603d0cc004008001f308002e3009355003019193401e20c0f8801800800e3b00320881060f52bc000e0800b9b132b008004080383500136880d408043c700145082ee080110b03163c811a080076d017b4080a80800be95c37d0803c,
  0x455aac007204b7f00088080e34d0001808006084328f000114801a08000b5d294c0805808937000860decd4004807c994001e01f85800180802b55005fd8800c0697d0009a0801d9903b85c802c080006b08003c7041ecd000608009e3006ad8803608003ad04c6f481a80800fbb01a33481340804327001fcc8052080092b00a770802a080068300c744802cb70b3c00240800f670076e48012080004f0800281045729019201cc24001010485c00320801df5009470819c7035180138744948006c068d9000240805815002598802a08000973df464808409f216d00000c80200803e41000a0c80240800469058c3c804603ce88000230c30400241861ac002e08872e70001508044150328011e0dd64c003e08001395cc83080be083fbc500003c80fc08106af001d7c83500bd9ac02dc08037750019348078b9e1ec00420ab470000c081b09d0000c8805e080134302ab7c8012,
  0x8003f52ecac48042476a3002300804d95001310819e813c1c000a0800fa11060e08054080155f0eaac8800e6969040052080019108003710195d9006008011a5006d38807208009efa229dc80f0080cd81005afc81bc0802fdb0803ac806608010a50b937080320800ac104ae3480de0801dc50428f081900800ec30f88b0800608009fd03d254805cd7d0ac000c57906400484b40dc01da01cd5000060449ec001042750c00da09a21ed00001080360802807001354803a4d4db000300805a01007e3080680291e001ae080dfb7001c8c807448db1400a00800049080011b1638e500200329ec003c080025f206534805402609c0046080031d0092d0812008000ef0800133069ed1007e07f85400660805dad0191b8818608002c5041eec807a08033f1001598801619ce9c001a05165800581c44a8001408045ef0159d080c42c371803c61c517400c808025bd00da0c801e08013d9001a90804e,
  0x1edcf800960e8554008c1d1d24042a8f21700008075040000a6dc0d40074080050b02d70c80a0303dd400a208039fb009240802a63581401d6060740003a19ea74008614644000040802a5f002a488006303b64003c0814899000ad480181a4b640006d94ad8000808023ad047168802ac0c3f40024c80834004e5b54100006080041b07dd4c8022576ba0011402dcd800440805c0500193080462a75540006080170924a9f88002087ffe5000104814e058c0801d0081d0f300038880ac08050ef000780822e01e69c005001da7c0084080371b0020e480160823743000330803e0801079003ac4809c080c0d3000d0c8034abb9dc02f00831e0b00019c801201c3100082080061700a0d4800c08945fd00002480aa081912d000ec0805408003d70800419006e190006080244d001ed48012047768007608002a10133448054,
  0x806b0f00cdbc82f00800a6300817480d608024b500afe0805408004257d69b8806008001b70b3fe88060080ffd900016880aed2494400cc080235300de9c800e82c7c80034045000001a0800101017aac802a0702f8000608015d70012bc805a0cbca80004080023356c130807a44a7e4001c0800fe9015abc800c0800d21001a9480261650a0007608056e7000fb4815e08013670110f88036080215b012c04845c1172a4019813b88c002418ef9c001c08025e100075c806c08026c9002724802608002f521248081e0a2e9c000460847e7b00033c804a0951ea30000208012347b3c001c9f3d2c0006080121f003888801e08096d100ba24801a080004931e2c880042a3cc000322577dc001c080010f08001cd10b66d00261a9078000408817000420293c4004e08014a101b1b080e60802975001e4480040800b1113137c80140b9b0c003c083131500004c800a0212b80060,
  0x80100f0265b88012080560f0285c48046080047f2aa5188020085c47d0002188024080026916a71080461c72bc00540800a7ba862c480260cde5000a0080191512e070801e659b1400060800acf01dd48802c081d06b0002b080601f7fb0002a05ef9c00dc0812f710017ac803208078bf000460803a08017410027e4800c3000003080004f622eed00120319b000860800ad90ee724806a080cfa900219086745d0728021a0b7744003e0801f0d0097b8801609d17c0030c8643c001e0800059080020b02c79100620800b510d9174800604cfa0001c080074bb2d448801204ee940050080003508000531a5edd000408029c3000b1c802c085bd8700004c8034080027704b924800205b68800a603b0ac000c0fc9cc005a53b3800078040830000e080092f0194a4802808076f1000264802c08001f302cf3c802e080b4170053d0802cc3ea980060080017f00b5888060080008b054f8882dc4e0be0015a,
  0x6b5a400146895dc001008664b500003c804a08015c5017dd0806c080a457004ce8802e05fe2c0066948090002c08095b9005e788012080315d043154801c1adeac005031216c00b8080738d003a2c81e6d05c00018e08004bd0c60a4830c036e540190080f04001e080044f004e3080060823da90002dc8008080e6c50002ec80c408008bf3695948002080004f2fb3b88004025d400080058dc00066076e4c004c080102b0a1acc80860800b2304da70811408000df080015d01515900360b9e6c006a064398002c08003b90dbdf080460539c4000e08057230004288154080dd5f001ec0801e082b0e10001148168080811d0028bc81320800a9f0c6c3080aa028c640054080089b002504807e080704f0005a8802e08021c1071f34805c08021490058b4800a080949700027080c043eb1000ceb33c9c016287277000280800071033a80807e13ad6c025a08149ef000fd08174,
  0x8a3d4c00640825c130005648054b1e99400140267f400a0022c1401520908505000040833c22c92801060865d6d00020480080813dcf001d9c80580801f0103204c802090c5cc011808ae1c002608002e70d60c08046080005324c2f4802a152ca0000e080134501690c801e080045501da58802e080035b061e5480122a9eb800560800d6927d3cc80d6080010d0d5510800208037f3000514801819db7c0022065f280024080b26d000150810ac510ac00540821f0d000134803a08930730000c0800c0803c1f002d4880120803eff00330c809208043b50011608004080060d030ee880b40805441003ff08792081f1dd000a8c802c080c02f00660480400bcd0c002a0fa320003c080082138b69880260b58ac003602d4d0001c0815247001ba88002b6e78c00060a6f365000008800c01adb00030080121f0d46b0800a0e1504000c03df2c00bcbbd02c0010,
  0x805989021c88801208007090039bc80840822219000074819c080cf6d0008f480120236d00008080451300992080a8080273500149081cc4abdb80162051bdc001e052c080008cf573800040d0c200054a8ddb8000e01bb74004e080138700e740804008008bf0117c080aa8eb3dc00dc080a2310004a48024080161304e87c8020867afc000c01b75400360a1e9f3000008810e080010102ffec826e080055101383081160805e57001424832408089b30004dc8034080006702994c80b008003470e6104805a2a65c0000a80073c0072092ec21000018805407f6e0000c04dc88004e07e62400243642240062080036d004d20813cbfaf78000c0800aed367b30803e08067850006ec801202201000760801d7b03b3ac80560803daf002108806008016ed0f930880047f5ab0001a3d67ec001e07bca00028082686100069080a4546bf80006,
  0x8002a13af80080080801afb0093d080720800655098cb4801808095400460934b0015e08011830046f4811a07792003160800185274584801408006f101fd9c808ac7dba8001008011e7274ff880180311b8000298ec0c004603ef58000c1f0b00000805e15000461d3bd4027008050e3001e84821214b7e0003623dfec000a080108700cba080369f7b3c001e09b77800080800445023578803608008c30043dc801c176db4007808032f301cd34802a08002b3b2194080b09ea52000c6081e967000a94801608000b3016d28801208014b707a694821208029ed00c4a0818a080050903692480ce080191b25ba10804647864400200231a4000c080358d00070480060800647009440800a080074f0665ac801a080013701f3a8818a0241d401d0b10554000a08060bf00033080a808158710009608054080c7f900040880540b9070000e1aff5c001e,
  0x8400f70000b8806a06fbdc00180692040084080a5e300284480380828bc10001548022081a47f000198806e08276ad0004f48058137bec0038105a34000c38f84c00f41015740038080130d0ee19c80180802a6b0027bc80180811381000f74800408b678f00009c804e0800b6f6179e8800cdc3080002a080425b000b6480620800fb5003578828c0802d1f018690818c0713b8002c19d360001c081b00b0007c8801e0bc3dc00d802193c0432080f5f9001f388002082d4af00041c8030c723ac00242bc7d400ca08010f302cbc8803e08020b9001b5c802e0801d390219c080143c6998000c019a0000120371e4008808807bf0000e480060800199043bc0801e0806e1700be14806e094a43900002880540801f01001f00803c0a714cb0000088024080136d14adc0806c0ecbe803ae184cb4003a03b778002c08003b90764c0805230a2840024080014b09720c802a,
  0x80f1ed004c5c800c0803e6503b40c80202bae9c010032f6dc001e29db70006002d390002c15ba88001608000d30c8ab4801895ffdc000e12da00004008036f7000d80802a080d099000114805408001e700b30480d4080055709fde480820800191029bf882882e49e801bc080076d053d3080c008001253aeb1083fc080062300b7a8801e924234000808206510000c4803c1ef4cc002a0806ee3008ec080100804d3302bb60806208196550002d480dc02ccac004208129af003ba0802c6790b8000c0801835001a90803608003470f40fc8012c431e000489a9c10001e20d61c006a080279d000f00800e05075c003669b31800ae0c301c004204448800ca080eef1005244803e08002a517bb88803c0800043080071f04f0d1007008001191831b080060800259019104806c080264b007554800e29da90001c019848045e56626c02280801d09097bbc8192,
  0x847efc00482834f4004808017b90019a4801208025ab005d00800c08023350006788032080729500653c801008006f7034314800c01d96400301b4af4001e08059450004b0802008004cf056b70802a080ef63003e2c801268ae68002a08bf3ff00001c805e0824701000a98802c7f183000302214b0000a0800269008ebc80440441140036080024b0117f8801e0800d3d002144808eb768100026c4d8dc00120800071275ba080d008000831542c080d4b7d29806f60c370400a2080064700339880060800593003afc8034080006508000e306c775001208003b3004bf0802609a1a0100001c803408001af0800397011f95001405b0cc0016610758002008035e7000ea880280800ac10020b880d808d6121000078802a0810519005694802410e78c002a024a68003208218c50011e48058084d28500009c80320c74e00064085230900004880241ec6f000068a3c0c002a08001d30800269013f510006,
  0x804087000c94801e08005db00908880360801511032324800608010a3015a908174c81418002e08003d70058a480b64cb44000cc08052930009f8812615df94007e0800d2d00a6a0802e0806539009aec80c808b4d4004e08a95730000388004100004fab3630800643ebc40072080e8e100036080d84cddf001260e5e6c02ee37d568002a1927bc000808009eb0020d480463e0e08000c0800065080014b24a50100180c3510002c08000a301839881780e9aa8000c7707900068097d74f000020805404d5d800608f9398003a081ab09001314807e026c88005c0800e4b1dfdd080582776e0003608005ab93a3bc806620d7c800060803d210375b4808c08004930037648078083b26700006480721099d00060080010108001f302bed100184918c00082080016f03b7248008092513b00002c827c8d0cc40010469cec073e0800089080009501bb89001e0caa34000c,
  0x1d4090000e2405ec000c0807f13001d9c801e080038f2fabc0805a0242d4004006450c06300a882bd00000c80ea0800e59003dc8800cb712c00012080035f09abe48026726410003c04107800ae2e3b74003a080300d01dce880660818f9d0001bc806e0808131005da0810e0810f4001808008f9004b948054080510701405c802a0800c5b0a2458801808000e339e00880421ca60c00060808ba30003e8800c030c40000608130af0000bc80100802f4b00057c80180803d7b022104803608005ad08006f700394900b486cb5001ec08007cf235b4884b8483a18001608005f318c33c80140801a9307de548012080834100cf508012081eb6b000154802208000c5037e1880500824d070004a8801e087225700013480300806c670048a481064195e000080816b1f001df0800a1d7b04003c5882f4003c080258d039474806202a968001c3b91f0000208001d301c1ec8082a314480032,
  0x1a88a8001415bd50001e06c19c000a0d25a000200800ae5824720807e080a7450002ec802a1182d00058ae0ea0018203796400220812a8700031880740eee700018108ac0000aba8e7400660801505006ae08048080003d08000b5039c310030767af000140800ac1002e18810e34f364005e08004190039f0802c9d175800101f5be8009c080002f08001b7076d410050080151f002c60810808018e50024d0804e0366a4016e0b1a7800ca0800c310acd64802aa4a0900008080cf9d000820822e64739c00d88e53ac01200804b31006d3c80b2401cd0017a080089f0a96a4801a0805cbf0015588046323784000e080046908006410053e10016ae5b140032080472900dcf0803a0801a8913fe54806e08017410052408004100fc80050086e10d00003880587a500800140b32400058080030100abf080c20666940118a5f0fc0156,
  0x1ba2b8001608372dd000084805408519d9000144800608000b301f038800608461a100003c8012080079d00bc58809608001b7038f1c80ea0800dc90079c880600800bcb0146e8805008004070068c8807e08004458f60d48012080811d005db880300802dc7003fe8802a080562f0020a4805aa06640001e08035bd01262c80520820c4b000360817c39d3d8009402d5400008080083f0eb69083f008007e1022af081420f87b4000c22995c00500804d9b00755c803c080ae61000194802818cffc00320801a17002b288010083dafb000318802a124404006808043c700050c800a099a50009608011ef046e6c801e1bf6d800380af028009041f738006a35799c00f208009f7b38ca080c401ee28001a081ed8d00019480e40c0e0c001c08017632196fc801808000bf0703ec800808047350018f48070080263b001254806e08bd6801660a3f9d500000c80b408009c7092634837a08013f9386e008094,
  0x132cc0005008003a1b78860838e08027e30aaf6481bc0800c0703ae24829a032a78001e11baac004808036bb0074dc80d41abf04004c080019170dd848002c787a80034080628d0058e0808c080062b0ab2a8801256b5c4000608012fd0040b88090021c58006605c944007608001af00d4408044080045d005f78805a618f64005a0869ee1000050801c08132d900013880380803c65002168804e0806fe9000a84801208455f500011880220b94cc000e080377f000a58802e03cc84006208013bb001828806c0289100034780a68003201f084009428008c002c080b03f00064480060371180036080838f0013b480a0a66d7c006c0801efd04817480c60802303033e2880263de4cc00720802f45000c28803c080475d0017808012080022301f8ec81f20d1af8002e08016cf09858c83c808343490001c4828c0361ec005639d43800161be8140032,
  0xc1544020a6d0810001008000e308001bb18a651000c08032c90121688026bfc7dc00c6046a2000b408017cb000ba883d0080c2050015d88024080f043000690800e021f44002e416fb8001e08016db00ce7c803208104530007a88034666e10009c080815300085880025c5f6c0046080111512fb888050080085f00291880220802ba300060c803208003ad151b8080100802395040920802a08033c100f4d48080081b1f3000c948048ace46c00d0080169f00468c8080080394d023684816c08029bf00057c80f20801eef000a6081121a8fbc0128080116f0027ac83b4b3b82c003a4b22b0005a0800e173909cc805a212c58005c0b05f00006083b3230001b4800608005ad105938800626ee2c0066509a4000640843e7f000228800c08001a3080022d05d061005a0801c810577a480060802e25001860803008000e36a44c080241e4d28001a08008a50aa924804008034f100582c801808028bb02172c802a,
  0x8017e90014d882040803b2300a09080c40804f7b031ea8837e086821f00006c80360800481007ce08002448b8c001002bfd4005008005cf0350d480ee080013d01a100804a080037105884c804c9bf0c4002a034f800050d3efa0007003a800001a0800cc70a894c805e080048b03111080b60804205002fb4802e69e8f800fed997e402885d3c0400b403e5f4002a08003e511c68080220800679003a748048169284001e0804bb3004830801e212ba4006679eee8003c04bf90007e06d3d400140cb2d0b000004802a03810801ce081032b00061c827408006651aa0cc80500803ec9006a54801242a1b0003c080454901bdd88034080c655000690802c097148005e080039700672c800609b8b0003008c5f9b0000308048060fc0003c0800925029988806c0800347004c50805608039a700047c808e094bd800de87228c009201e2380162,
  0x800d3f0168308120080bf5d00081080323050b400b40807c7300030481920800ac1003fe0809c0813feb000488803c58877000121117e4005e063c3000140802c350017088016080028d037fa4807e0807187005a008014080006b02456880525fa7ec004e0844c35000168806c08002ab0ed3c08006ab0b040024643d0400180817aeb00027c80420800b4731864880e603dff401363adb8001880830cc500031081006d647003720802d9d00d1c48030070dc40066097c20002c9ef708003602401400220805ddd005d1880844de5f0000e08005930492ec802e030f1800320808d0b005e84800608002ab016aa8805e31bf24003c08000a3016764801a080103d157700807c081cf85000138807208000c508001670cd0ed0054081ab6f00174c800c03b784000e0819bdd0005d880240800059042a00801808031c7002f90801e080e369002554801826d17c018c06439401da,
  0x24ca8003c20c4f0000c1d7888004e090dd40050080181302c73481140802803047f14816c08ecd400240806c83004644800e3848c8000a20e97400ae08209690002288038078448013808000671b71c8801e0c8f8c00400912fff00002480063c2b20008a080107903ab848002080cbdd008048801604908c01e8080646700df0c80640803d75003bc4814a097950004a1f2cbc00220800ed1005cb8806e08f20b100001c806486c09400900830abd0003cc810433558401aa09a5f803a608036cd05abac803c080043f00d4dc80080800cbb003b9c800a1275f0005c0800fb306573880061bd28c0042259c280046080077911f31c80140812323001fb4802e050f28002a2280b400483ff54c00683310840084080052702231c81180802bf903eb5c80fe0800641004e108256b15514005a080098900ff90805c569ee80154,
  0x81242d00064c8030177784001e08015f7018c80801208032c900d6c480180802a8900218c802808006ad00b10c801a0d1308000c08008e900f3b080280c6e4000840898bb700001880180800a490eed58801a080457f002b7c8004b24484002c0800d5500864480dc15a85401709934b400a003e6ac00200801bd70a178c808405dc5c000a0800a3104bfc080260a3f4c008457485c000a0801dd70d624880e008000d31d50a8801008056d50128e880721d36dc0086096418017e8213f4001808003130ba684803e434360001e03befc00ae7f9618007c086b3f900003081140202f80206049e1400240801a350169b480220800cbb181950800608008dd0020c4807809993c023001c3c40132acb73000d8080002b080008b5849e1003008000430b9cc0807c6f00480006080719500dfec805c08004eb022d4480280847c9b0000b4802008012fd0af4e480a6,
  0x3054400d02ab364011aac0608007e0800c25021ffc80080833b4100069480361a30c0001208001fd1fed0c8004080090500c0cc801a0800833203320802a081599700019c80100806053003a8c808c08019a909fc4c80b407171c064c0b7ffc003e08003730a4468806c08000fb02c60080160808003000e1c8038068cd40022271560001a056f840016080082701644080200801cc9001d808052080337300063c80bc08017230061848006080062b018e08803c0800dd323b2a0800c080038f0b489880180202e800300800eed044788800a08413fb00006c8006266238002ad26324001808005170180e4805018f41c004c08f8d7900003c8002081558900023880760835a95000564808408016d3051d44802696fcf8001e56e76c003a044c580204080224b002220801408000ad31b928c6dc080018d02b980800c0540780084080914f0034e0805008b7e09000040803a084c51900039c8098,
  0x442800026751afc00160848709000138812e0b012c00420851e710000c8801c01ddf00014030448000c081707100023080b401dc1800665b3174007e08003a9cd3880816208068d700025c820e08001153ac92080380805e69023150800413b4f8001491100000060804679007d44800403696c00061e49e0002c0884e1700003880d6022c44000c0797640036084de490000a8801e02b25400960810c670044d0806608000a3019b54832a02139000e008002a1048fb0801e0424540060080730d002a1c801e5c51480012083839300014c800c05125c005a0b6d2802b008000b308001eb06073902e44e65c0001008016db19092080060a788c002a0800065080007f4ac1c1000808003b300a1908012080654d000b74800c0802ce1000a64800c08029750068bc802801ccbc005c0543ec0010080035500b0f4806602fbc8006c0ac53000c2,
  0x8006df0095dc8008080011508002cf067dcd01c60801e7103334880da0801edd0a743480f608005c9003e388078081e9df000158800c08000e3080010709e201001602118c00120801d7d000ff0823c0800907003c9880dc3e4480016e0800329017724813811fcc4000225fb1000422b093c0018a765cc0012080005908008690318f900720801aff089d7480644a808c00c60802719007f20805a01bd5c002005038c0010084f50500012c8054080016700a94480140800be903435480240800053080017b14a44d02d02d0c4400ea0804d650167808186080135700271481ae080044f02af188062261e54002e10000297d68f8803e0802f7d05143c803c054754000c4d4704000c0c20bc000a0800445004d408026080274d00703c80d070fa94013e30b38800720800dc7004a9480320800199024890805a6fcc04001c0803cdd00e394805ac5a030006c0800b570069a8800c73a28003b008068630016a080d0,
  0xca02bc0024cefe64002a08001c9011dd0808e080082919b51c81280800233149efc812408079930013a481e00801e4d00f02480800817cad0007e480a0024a2c00621a48d8001808001af017788807808b6039000038801c116e80003c0802f0b00d6388044899980000c080004708003730d7cf90028634ae80066274644020a0805413002ef881760829b390002248054081f8c50004fc81925fa380003001d6e0004c0800c890020b8801e080bfa100402c825a4b7378003685bd9c0010092597500003c801e039030009e2b5ac4000a207180000233fa540016080007f08000d306f211007a081b5c500031c8022b7a5a8002c0800455063dc0818408001af009d0882a00801ae30674e8803c08053f5002a00803e08032f90058f480902b3c9c011e08005e7006d0880426fdbb400a20800cf7023220803808019cf00c31080060801025045b54801e080c179000ab880ae08ef040004,
  0x81223500209c801c080008908000ad01bb35002c7084e4004c080188f0039e48104080008b073154839a294720039e08025d90072bc801808010e70025fc8016081cdad000948801a4e7f6400360800e2f005588802e08000833135e480680b5f3400540802e9d000d24800a081b0dd000d80803603f5c4004224fb100054080017508005b3015349006010c3f8009c080648d00c39080261c2c2c0012080001d09c6808012080175d12b65c800a088368001e08002930272ac80481856dc001803576c004a0813f27000158805e518a54003c05fd6c002a4568d000680803b9f000f20800a9a242c012c0800d1f00bc948048080020b373c8c8020081cebf00029c80a013b75c01c4356134002808a575500006c80c2080068502e13880a2080279d00134c8184081a5df0005948050080283100db94800ac163680006026c340024737bd400300a0c35900000c805408329ef00033c8020,
  0x1d5a800184627a80030080003b041a2880121fb85c002408173c002808047fb01e27c81c808086a700029481800800a13004c4483b64327d0000608025e103e8dc800a08756fd0000f080120809a57003c6c80200800851036c7c80340801bd102e80c80081670240018212edc004c080405d000384801ed32750003e457e74000c268334001e4e4a00002e080018d0ee7dc802a0814afb0016b0805c0804021006ef8801001beb800140311f000c69c4864000a0800209300c3080f606dbe4024eb4abc8026808026350018d880267b4ba400161dbaa00026080014b01de9481d2782f1000f62b14fc0002a297000006080768500b0b4800408006b904dff4801e08003e5008e508002080023301060c801203c338000608188cf0008ec809a08c1d80044229fc0002a0316e4001c079194006201d0300036,
  0x23c8c002808007450044c4803837dc9c004c08003d11a3064804a0802fcf08550880104c2df8003208085eb0025cc802e080035f00e8f88066064f74001408015c100eecc87867416f80156080003d100009504255500c0796fcc003c01e184000608023dd002668800a07ec54003e080669b0012e8800a080ddbf000b7c805408086630008dc80e6081cac3000c50802e0800617005c9480320808c53005c308030080683b001b508010080085300f9908060080015b014910801802bec0004e08003b901ca64800607411800369d8414005a0854b8006c080098f00a32081d69b134c019c0806a2b00072c85e429e76c000a1a8920000e0392fc0028662cc4001208005e7316890801e73842c001a083ab350000e0803408002d703b9e8803008539b30000488032a6bc1c002208004070058b080480281a0001a0f38a400480802eb706c964803420559c000e,
  0x800a39082c8480b80800209221e44800c080ad5300ab5480080805d65000b74802a080204d0016d080780bbee0002a04d55400848a9a6400c408102401100800cb90013dc82d6b2c9f000420d223c00409125c400d8080a28900018c80540b7f5400060801bd90012d880240800047080024b32190100183f5e5000121094940008162c2c007c770cdc0032080a021000bc0801e0338140036022aa80018320ff8015c08062ff00203081183e058000140902d3700002880f40801139033b70806208008a501b2d481c008005db2fdc6c800e0801a2f1659108004080010d0a510880063aa5a40012044298005008022870018c880246214d0024608015290be12c80340805e4901175480d2da6ef800ba080027701e2048228080063d33fc0c80681f931c0058080018d019bfc804403bd94001c081efcb0000fc801e122a48001a02bf9c0030,
]

theorem S0 : RSFrame.seg 52065308000000 52065308997410 0x410400000110500114000114100000414410014410104145041450511055151515515415514145541455555455410514514515415515505514514554554514514551555554554551515515514414115545555554554555515514115555555555555554555555555554555151555515555550515515554455555555515515514555545514514555515555555515555555455555515555550554555555555515515515515555555555555514454515555555515515550554555554554551555515515554554555555555554554555555555454554545545515055555555514515555515515515515515555555554555555515515555555555555555555555555554555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555455555515555555555451555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065307991808 0x0 D0 7595 = true := by decide +kernel

theorem F : RSFrame.finOK 52065308000000 52065309000000 52065308997410 0x410400000110500114000114100000414410014410104145041450511055151515515415514145541455555455410514514515415515505514514554554514514551555554554551515515514414115545555554554555515514115555555555555554555555555554555151555515555550515515554455555555515515514555545514514555515555555515555555455555515555550554555555555515515515515555555555555514454515555555515515550554555554554551555515515554554555555555554554555555555454554545545515055555555514515555515515515515515555555554555555515515555555555555555555555555554555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555455555515555555555451555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065308 * 1000000 ≤ n → n < 52065309 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065308000000 52065307991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065308 <= b) (hhi : b < 52065309) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065308 52065309 RSData.cov b hb hlo hhi
