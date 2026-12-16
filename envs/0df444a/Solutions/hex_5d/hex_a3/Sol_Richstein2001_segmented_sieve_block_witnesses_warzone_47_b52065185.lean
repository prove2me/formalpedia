-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065185
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:37:06.923589+00:00
-- url     : https://prove2.me/submissions/3827f826-b209-41ed-bda9-891b6cbaf5ca

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065185. Every even n in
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
  0x8c34f80016082a84d0000548002b65708001e221fcc00220241c8001e08002331a1f24806808378a900011c8016086b0390000908086080094d03f1ac8018027e740060ba95ec00720240b0008a080002f08000495d3c5d003a05a918002408002dd0854a080180506d00032038efc0084080326300a60480fa0800a6303c0f082280800cb502b800865402188800d80800e35013db8806e08028610cdc0c800a080010708001df0e50f900ce3058dc001cadfbbc0024173ed40002b23888000c5f4f800010a193a0006608014e70dc44c8044406324001e429bb0001608000d308001cd10200d0032081041b000140802abcebdc0006028e200018080349100197080421f6bec000a2c2728002c0644c0001e04733c000c0802dc5001da4808204e8e8001408018770016408010080363b0005a0800808002570320b0802222ae44162a,
  0x80010f080072700dd05001e147378003c0fb220003206ed5c00b8080346300132c80cc080ddbf003abc805413359c00f20804dcf0026a8800603652400220396d80008101ee80012081ffc3000c9480047d3d9c00a4178d8400ae0670a8002401a39000540eb408017208052a500351c802a0809b27000cf08060080753d008d9080681000047197000813c0bb5a80284589e80019804ef5000161ceccc0026123d48004c068640003809cf6e10000108090044810016808005c902ca2080de098d14000a3088b000c01182f0000601a9340056058da8004228024400160802303017088806e08366c70005bc8060071a9400040802abb02df9c803008007cf055e2480123f6900001e08008db08781c800e09e6773000008803a0804fcf0062ac81c2085308f0000f082d00804c55006bd08414dc1d180038,
  0x8a432d00004880aa042dcc001208060530208608010025a400006080bc6f00048c800e0832c450002c8802e08097a500018c8456226c5001f20800067022794803c080e3390007d4800601def800f221e31400180808e8d0009948012020c90001e3f9dcc001213b410000a0c44dc0050080b47700076c801e6e73a00012031904004c08083ed013284802c01ab4c01241a9f6400260809aeb0030b8821c1405c0003661f55c001074a8f4001a397480005a5430a400ae08003f5628190801608002ab00936c801e0800277005b6880260f12bc0028080153700843c804a08129b50004b88042b4a4140042080013700fbf080126daedc0058080547100030c8044051ee4062808060d900165c8012080352d003f008012080152b0031ec800c080543b00633c8044080014b03526480341479fc00420800b470a96b080240800761039f4880ba,
  0x388b88012a084405f00003c82ba0805617014f208004b38068000208118510008b4800a0800251008640803c0808ab5007d88800608002810079a4805a22cf6800260800bf50c4de480060800ad9029f50804208001fd5719e4801e0a2fd0009602e504001e08000c70201e880040801d5300240080ae78132c00982f3a8c008e9403f80006c09204007a080008908007cd025aa9000408fccbb00003080bcb7d5c801d80256c800920800b57004b8c80de0800b3f0024588010042b28010420182002ca08006bb0245d480be0812dbb0003f0804425073800280801d9913e9a880184b5bf80012070a04001e080097122f638803008006493f5ef88080a0f4f80054080041b00cd60806c084a58002a080f583000274810c40ef0c002a06a0c801a608002690373cc80460810e070029d08024d72a580050531bc8005e0a566c003608002a50829208024,
  0x38c8fc00ea0b64580148080033b14e6c883326e8274001008008533eb9a4801e08003970054a8802608020ed01b75480460d260000c83aa150001c08008e104ada8818e05b4e40022080166f003ee880840801aad0037b0803202656400100800fe91972ec80a40246ec001e080580f001d088040080033d046b7880782d4c980108080443f02ae28810a6acc34000c08000ef16ab848096080621d0149b080182540c00024251188003c0804333004600815c080fa6d00012880a20800305012afc815c08662401300800fef087d2c8006111ea0003e0800fa300853480123efec000280800de7004050801e0800017080003b15780d002008002d7246a6c8052081def10003908042081be35001a94805ace9b98007e08004630a221c806c080027701b9b4806e01d3780256080033711538c804a08b3a2500003881a203642c005608550e5000038800a10e72c00200804c610003d480de,
  0x99a2c003c0957e400120800e4b00d140800c0801aab0d6bd8802408003df009420811a0800f7f00786c806009bf10100000c806e08001b7032ef081a4026948002206e0c4002a080118300e7f08032090b6c001808004a3d3e704807e0979629000020800a080047f0048fc803608000e506bca08072424b2400420800d8100b7a880a20803c43002ae4805a080060d00a8c0800288274c0048a75a9c00280886521000054806c01f14c00482820fc00786e56140038091246f00001480122fbff0018c0d83f8063a54132c0020b2279401060803277014e68808c08002ab006a00802808019ab04e15080080801d21002620801c0804b65016f98800e0c5d5d700000480fa78e8c80026080236b037c1c8028080280d000bf48008095dba900002c8010021474000608002093e32808062080605f00b944808e0800cb3369a20801e14222400b40801b371da72c802a080006d0319688056,
  0x260100024081a639001518801e08003cb00a44c80264c40800024228728001c08002cf0800445006f010014080153d00102880480a1878002417660000300806e45001a60800c090a2790000288094068b20003c08000e30ce44880420815cb9000b64804e081794d0010c8804e080150b086fc4802a080045d00c88880f0693528008a08041f3004b3c82d0080005908000e343298500680800727004cfc80720802da901415080060804e170007b4801c062acc001e08000c708000e548ca51001a5358bc002a081e1ed0010b8801804f8e8005e024384019a2ae818003414fa00002a080024101eedc80420c11b803b0080036d012ad880241e9980002e0800b7b0508ec808c08b045b00004c801208029e3001a788046080337300e01c8014d11ca4006c56813c001808001a500f79c80401550dc001808026c3000eac800c01992c00741861cc01a403064c04ec080019106ea8c8040,
  0x800e9500822c803cd7af6c003c0de114005008032e90721e480600801aab00094c80541715a400120800fa306b8b880b208178f10001a480480800185015cb4804e080169f197328805a08003fd01863c83ba0800aab022230801a08008f90609dc803a0800d5501153880600458e8001a4020a401549b44d401102900bc01902f12ac01f4081f2af00052480600800a576b5ce4801e0adac80022615edc001a08023dd0015b0800a052e9c002c08058b500046c807002ce74003c08007ed76ab4480500804df900e17c805e081663f00075080686b6d80006a041a84007e03003000380811167001f40801c07f9f8000c0800097098c10806c081bf130004c880fc098ee000080337d0005a01c41400ea7eef38039a08001eb1318bc808c1f06b40042080161b008f98816608cdcc013a02646801b6080028701b4f480580804db30002dc8006,
  0x80d2110002e480ac0800c91027f84800c0f2e7400740801945049c6480b203fae004ac08c87410000688136082b3c00300b33dc001a0809aff009208809001c0a800422ac1040016080189d0441d88050027da8003a383db40254578dc4001c070b2400480801bef086b2c800e08002f9006b78802808023ad02c29880cc0805f7b01b330809606a014006c05c10c000208008330b5418805a74fccc00a2080c18b000df080b8080052f192480801a08037df00097c801251dc5800280800f2503ee0880920802597073fcc8090cbcf5c00480800971002aec81480287ac00e60a2a16100000880a2080fde500094480280a3efc300000c803c15bfac00781496ac006008492cb000294800817aa24057009095c000404959c0086080198002208021950105b4803c0801afb00d97480060800fef163c208006080015d080097700b305004228f0500036,
  0x80051b0075a8801e080015d02ecd4803e0807a230004c0807e74c93c000cbb2e5c006608004cd0ba46080060807cd50008ec8036a3cef80010176fe8001a080011501d2fc80061777a80046080ae1300666c808a0801a7d026ad880061327140006080026b08003970110d1004e080057703cd7481386eb02c003e47c798001e103a8c000c04c2a4004e0814287001268813e084438700033482283afcf400662ed3c00004041b0800b40855ed700009084080800065077c40801e080abfb00092480020820437000080800a32a7d400380a633c00521431d8005c25d8a0003c03c41800480800233cc677880760801ba717ccac8024080ca93000624804808001b12f367c806608000610a86a8812e0802e19000a0480760800665006fc081100801acf0085a0807208018eb00370c80be08164030000c0801408018d913842880220801777014f4c80240800469081e64806e3be310002a,
  0x800b23006ad4803808006d301a86480060805c1d0019f0805e0803e57000ef480f60800b2d4378f880140805437001400874e080064903b1b4800824baa4000a080684b00f9c080020824dcd0000dc806608017ff0388d080160803275001adc805008010c100c46c808208284e10004e080260329fc00060801cb50020788052080029304ef0c804e080036d1dfd48800c08000a7022290800e01ba4c003605f0180048115f58001201ee6c000c0808b57001ff4800c0803bc30651ec8058080b65f0005648014080359900049c810c20c52c003808007e1262a24806c92c34400ca04b37802e80e3da801400804e05010a4880280836b470000a881b00818daf0007f8802c0232a0006c0802875002c9880063418fc001819671400243eb36c000a0800dff0030f0804201d2d4013a0aa7f3f00000882bc08000ad01a280800c080008b080011574e7590012095c17f00000c802045c55400120800a7500b1a08034,
  0x82391400140800dab001f4c8064080a3e700027c801a08006470145888024080070902eb80806602fc14028c084309300009c81d01319540354080d559007864800a08000c708001391278c1004e0801c27003774800c1bacec00722b7e98003c803430001808005b3002a008054080025700ab4880307855c8002a08000e34e489c80b6a941f8007e0b32f400360444b0005e0ef0f4000208003a90176b0801c087730f00004880544099b00012080025f01c3a4803e3e6d50000c8cad880076087a7c700015c80380d629400f60909405000010849003b73000080800c0b016d0080ac080326f00607880ba0504fc00aa21a7e0000a08006f1003c84800c0c21b4003e06b048005a0b403400640fc0fc00380800409035edc807008364670001a4805424e70c01500800d1f2cc3c480186044f4000816168c00300800d0f50995c801c,
  0xa1946400a608000ad080015d0e3f89002608003b301d78c81ea0800aab8b49888060068b98016e080079d1152e480600801807252c5480180805c7700078c8026080c10900608080240802ce10111088016a2da640044081414100019c804208000df08001fd03530100540800151010e58800c0cdb4000220c66cc001808ca29b00002483e0072fec0018080076d0bd674802e08191cb0016808014afc508004e0800dd50387ec8052080115f2c5e48819e1e1314027e0b6f2000de0cc17c001e0800a1f3e0cc88018087ce3d000188801808190f3000098804808082d500abf8803cc8a880004607eaec008608001e76ec6388004081e5150017a080203a3e20005e08000893c1ac4802a080451304be10800208063e9001c04800a1cc248003c041100000c0354780030080f8f9002e38805c4556b000584c1ca0001a0d98ec014a0805d6d00588880f4080009501eb1080380800577741e00800a,
  0x8012b3005408806a0829c2300048c80325ef81001200800be1027a3080a0021690001287d5fc001808cd2400144daba40018b95ff400101b0d5c001a081e61f000230800a48e9dc000e05a2c000220800b2918231c804a080521502516881b00a6685700000880d0d79868011608002b3120c8c814e01d460000608043690043bc801808164e70002f4801a0800d13003c508058080020bb4600080200804ea100154080289cba30003608070c301ba7480f008f75400240d2c6c000c86798400300800d7901ece480780841c1500003c800e08013d5015848808808036bb018df88180080378d02cd1880600802267001338801401fae001248fa648001e033ec40038239a940042081f53700092880240ce4a0004e08289cf000134803cda7614005a080cc43001a3881900807a1b000d6882d2b77654001e1cb0880028080049d043ff88062,
  0x804067001030801001e870004e14a534000e02052800580800925024b58802c041e700018656900013c08008532183e8801808007f7002dd8801e08002bd0b6c7c80020800281bfe6b88022080189d03e994801408233dd00014c80d008007370056dc81f40801ec703bddc80120800cfb06b8008048019fd000420ab3bc00460805ced00a02080560820f0500007c800408004eb009cfc800c0812dd50005dc807813b924004e080014b3938888032080c2d5000c5c8066035908019008025f904882880da11ac2c0040082fb0f00005480a808013d900189c804a3c4ae00180080018d0486a0831052638000aa0815bbd002534801c080103f0f8c6480320801327000eb0802a210e14001204f58800220803c4f00069c800815c83c0034765204005a0643c80038080038bcb0408806408046790013b0819a2bb95c00b4080078b03387481062bab0801b8080a72900017880d8,
  0x8004c11d196080261af6fc002a08002410471808018080a207004b1080dc080439302c5f8801808000490800061140a4900380336680028023b98003008002a1c69d38c06c4a1ff0006e4625bc00b80810b5f0002048044be7f24006408001d308002ef0081e5019208004eb0037b080a8cac86002d855d93000042413f8004e0801795245e2c80b00b863b300000480520802f57017ef8843208001cf00d914806e0800dab0135b8803c026db0003aa5363c000817d5cc003408003f508004930080c50038080051b014edc80181e1384001e1323f8000c2261b0000408445690001388018115a880026080e83300107c8022bfe1580044081fdad000ca080dc031938003c0801cb5006930806e080060700e5cc80600804db1000ac4804821749c02200800a6100f114800603acc800a20800515155604809c0a8b7c00020800239017ae880fc08013eb001d0082a408024bb000c488254,
  0x80b569003f78801e095f04d0000248060076fd400202513b40318818d74003c01c7a40040086149b00006c8048080031301dd6c800e080a1ad003ec8809a08009430848ac802a7dca30001e0802e1901aa5480d43f627400640802fd1002dcc80de4603380006080341b00201c804e0275a00092080010718f014804e563de000060875a0f00005c8034080015d2c9a84803c08005d102277c80c6043c68000c027150002a03d50c00560cccd00118019f20006608017d518027c802c0800d8b00b5dc8148091fbc0066080aa170056a0801a02114c001caa26bc00d8272ea4008c02ad6c00100800bb7045ccc802a33e4480008080249b00ca5880ca14a78c011603c2f8022e0c1ef6300000482d63552e00018080363100179080041cfc38009202de0c002a080014b1b96d080160800edb003abc80060800f5b0023b8800c,
  0x246678001202f844002a01c0e000446df1d80084065990001c0801021012d08802609b35c0022080279d028c98800e080a5df00018480349f513c006c09bf58900000c8068035ccc00ee080005308003010ac80101345ba648009a080137b00435c810a084fba10000b080240800e212a1b08806a08074ab002724804e080013705aaf8812c021b4003de19f494001a080df850057108060080094f1478f0801c1492f8001e08006b90990cc800c0800bb9006c0c80327fefe0003c028c5800183d9948006a09bc1c008406d9bc019a0802c09065b7881ae081157f0000cc8032029008002e095bbf100002480ce080ab0d000310804683d9e4023608196b10002f880aeb23394003c0811bf100014c80882ad5b4004808004e1051aec800c4429bc001a08004cf0bf978805a080002f0800035259145007c08001e700acec80c6080316d0071408042080008b04215c80ba,
  0x8122680044ca9780001604b54c006e08028df002d68808a1fa0ec00e408186c01448539fc000a0800313015f00802c0801ec114b8f880240775a0004c5af43800083fa01800a0080008b392c88817c08002a10ab98085280e8090003cc604780010065028000e080032b0638fc80401255ec003c080aac900039c806001f494002018039400484b442c00100843b530001ec800c080014b0173f480f0080818900369c8078080071f02ac24800c080189b0047c4800cc40f5c0054ce400c0048b52534010e05a438002c0800f5b033cd0803a0e8a64008c15cf64000c080e969001d2c80109d57ec004a4098e80046080480b00960c807208001e70da08881b89b4ef801420a5924019408014a100133c82042b762c01680f71fc00663e9ea800a60807907000624811a01d5380018,
  0x8003a1004ea0804e08075fb00661c80acc6ef64011a08023e30c133881042b08d000400807b2b00bd9080c2080a1e300070c801e0801fe7008210802a271a9c000a2dd6f8009c55f23000360ea84c003808013c3006a54851608000e3080012544d8690024191ec0000a05937c006008029d500213c81320804577031308805008001a304a038802a4b680c0058080001f0808a480a4081cc970003a4805802eadc002001c81c009a08c4ac50000188006039a2c0006237c60002c15c6f8002e080065506aeb4805c8bdc54005a824e40004c0a4658011c080030501589081240800565134c8882360800d01001b9481de080004965898081ec0804bf70003488068080e2030004588108030758004608099fb000d14802a6ed6d80032080ed950005b4800c1a85d400644a535c00fc14d744004a080238307b0b880280800b991687c880360ed18c002a,
  0x4fdf70001404a378002208000670800101066dbd00f6080af9900ac3880a408041650592d080e40b62880004c9ee80003c08004a37868b8806cb145f0001208009e32633c4802008078fb000af4800a080202d09a578800208036c007c37a39400aa043f18002e080497300309c807e1c809000206baa70003a0a178400020284a80064080098f0420f0800208014b709e9ec8010080274d0a36ec802a2e8e580042081619f0001d480020800281012d908018080008301e92080220801915005784803644ec50002409ab835000018801e0811c0f0002f4801a08480790002788112080069d00401481620800815478d1081d4080013908004e100dea904da028a4c00b03681c4000a0bb1400056080468b009cdc8072080b46b0025908018084d4d9000080800a0802ec309111c800c0809d2d0038dc800808005cb43bcec80340804fa5000e1c801a080214f000938805a0809b7700c2ec800c0811d0d002c3c801e,
  0x8005f3a3167480425f7dd8001869e938003c300f800012080120d00161c800a778b48003c08000a308000c5059971001e020544000208002ddbd8810800a8bbc0c007e083cbf50004808020080421f0008c0805209e9b1100000c800c1736640024033b9400180802abb0054fc803c650ba400240815767000474802a321708004429ae50001c08e5f9d000018812e44bdbc045a08b11bd000048808608cc0c00187dda94001e08059bd000290801035f970000c080096b00dcc880140428b0000402d91800ae04edd4004aa30c1800580800449047fb8803612648c0068113fec000a0804ce1000b2880900807b010131e88062081975900088480160800f6707f90880381007c80052080259f0006cc80208eb89c000c08011a500791c80940ab0ad500000c8218063c440324081d65d0012f48028043dc4000cb9c0f40072,
  0x26d63000500f4b5000580800095068ac0801408004b10582e880ac9cedc0008c0802da1000a2881f872e708003aa78b0c01520800511069460803c080021d02f46880160c276c01282e5adc001003a02c0018080006d080023b2401d50006087c9c30000308030094770007408005170c9a5880840f46000004082e2190000d88012d02d140060063a14003e08000c502eec88342080222b00157480120804c610026308516036eb400464197d800ea152154000c08000c77596e4806c53d0fc004a06386000100807faf00024080b01d2760000a080017b08001d300c12d00743ddd940018081bf730003f4806acfc060002a30b724004808013ed0efbbc803008002772fadd480060800d1300aad08006080024b04ded480320800ec308ebe0805808000b3174ab0806c39dfc800120800d81454044802a4664a0004a1aac1400281b40d40008,
  0x8000710800829021c01000c3930a8000615bfc4008c0b986400460278e8001e0801faf000aec800c90888c000808039bf00301c8018ade234002a217a30002801c5000060082d9af0003c0804e0800fbb05c07c801a0806cf5001550808205279403420ad9e800e025f6d8011e4af3f400420a6188000e081f2050005fc80340802a8b0bd54c8014023744019016a3dc023c08069df002b3c80700837fa300006c803c081d8eb000984802608028db005a8080ba0802be7009974802208200e10001c8804401f040007808033a10497f080ca0a0cd9d00000c8002052e9800220800053080013918b10d00c208016070079f0808e080127334e33c805a081692b000120800e08000bf015634809a0816e0700021081880917c001901ef42000e408011a712f7388002080cff70004f480787c741c0376080011971950880440800dfd009df0804c0809743001008800e0808423002df48016,
  0x54c4d40030080003b0800053120b7d002a08055b10005588042080000747868c8002037fd00024632c68011a081b9f70017fc83d6415098005004d2b8001c08006830e23b08072395c04002c02d5440004106104008408005ab1ff4c4c018063c240006033bb80060085f98001402f44000c011e240004804de7002340802225005ae8804c1f7130002473be28003208019a30c59a4801601d74800f89d1f4800160dd01c004202125800c802a358002e08001af4b822c809679e4e0016211c6c4002c080a0fd0015948028080141b001d34800209689bb000010800a0801733018d7480082b02a4003c08043cf001b2c803a184b60006e080d013008e6c819005cb5c02120836d79000280809407d568003e0873ea30001cc832a0800fb512275880540800949024ce080ba08003fd00733c81202475dc0016,
  0x80c77f00093c80080800d8d0b32ac804207eda0007841245004e408000950250f8802c082b3190000b0800a755ebc006e0801d69001160809408000a3020658800c08065c5002fa0802c08ac380052082d81700012c81020257a0018208015f700f7b4805a17c0380012736ed4000a08013bb1e10b080480892e0008008017e90627e080700800d03149700804408085090021b8803a7831ec00c6080007f08001a3115999007436c290004201a734006c078a4c0004608fac00380b11c40052080038b04657880a8083152f0000a88054080015d010920838a2e7db4005009b4bc008408370f90000648052080013d1de440815004ad600042080813b0117cc81760806ee9011570817408009050036388004d93d40007e083a1b90004ec806201d50000425fc14c007201ec88000c080002908003731eb681005a04202c007208007454eab28803a566bbc0084,
  0xe97b400620a949000883313e000180eaf900006080035f7ae1c4807e643db80152080175d00648482a0080862f0047a481300df464004e0814a29000948804408009a33f4940801c08035ef0007c8803608006df5ca7d480140818b29000274801c08041110452048036080fc01005bb0801a0800bf529318c806408004cf0d1c04806ecbf638023405fbf00004145f08003e08002b3030f5c8018080727f019f54802e05cd00001e13151400fe080103d002908813c08006a1007cb0800c084018d000048801a33d43c000a0800137131c10801a6a465c004c4c9d34001243830001e20828acb000154814a0802b6f014fc8822e0acebc0138080c8ed003f34807019af1c00b00241f400460800515061230801e161e14001e68c988005408003a102f7f080441c8b08005a08000a701fb94800a045ba000180800f4f04c0508018080009708002f505e5c10006,
  0x82591f0000f8804c081d1c5000900801a280a8c00040802c23000d74801205f2e0001e02973c00e4058764014406af8c05ee0800bfb082d28800208049ab00046c8096600d48002410008ef008fc080900800a3103b020802e01db14001e08001f7014208805c025450000a07e7a4005a0800e355c61a88044080002b278300801e0fbdc4003608000290990088022393ef4000e0801981001588806a217d94001802e80c002402124c002c2173b40078d7f06c0084277274007e1bac6000302b45000246080037751278c809a080023b01344080080850df1000070801c2fa468001408001f3008cf08034044da800c80e4d280034080020b08002bd012e110072080052f20a6cc8096080011505aba0800e08005812540bc804c080785900d3d48086081c3af0009a082fa0362ec00d60801a7b023d0080020a24f4002208012fd2e69088042,
  0x80187f001c048084080464500d184806a0800c251c3d88800e02ae14003c24892c003c086dc370000448060080050b034d1480d20800709049e08810801ee68000a08005db0200f4866e0800d85009f8880220801583026814800608003b3080042d007f09003e080085d0e8f54800a16eeb80012080030139a7c4801808640d50000cc804e080031d0540a880308d5928004e080006d03fccc802a08000c108000f13b3419000e72515c003c08005bf0458d48030083b240024aa4cac00847754840046080490d005d48820603961c003c080160700112c80103502d4001e655b48002408000bf0238208110090080030c672b3801d2026f4c0060080050b00b2ec80a80801a5107e69c806608006418b4058803608046a900035480568ca0700076100001f8d15fc81640753440006080079d00d6f0803c0966e80022a8c24c00380800d55002e6c80e43bf5ac002e082202d0005408014,
  0x8002ab24ae64803c90f4fc00160801807020fb8803049432800020914b4b00002c8006080855d00549880540801f910016a0803a080018d01af7c806208005d103666880dc259c500390080d42f0004b081e0082ae2f0000f08050080094d6a24d0800c0805d41002308809617407400129bf3980012255f5c001e19a138006618437c00a214838801a2c75b6400620f743000163116f4003208000e3038e0080040800493276b88804e7d4d14013208030590044b8800204296400582a8964004a1a4b3000285458e000a80806dc1000e10806e080587b00a1cc800c1a031407000a362c001e0802063000ea0803c08008210113b8803008004cd836658801a0260cc002a08003a902dc8080a00800dc705fdc08020026e00001c0a98a8004e0800481004a7c801a0801ae3003bc8802808000a7054b58804201e65400a81157640068,
  0x800641786600808aa53f84005a0819f2500016880780810ae90003488014120f20001603282c005008592c300005c800608002b305e028809a09330db00000c801a08217e70000e0800a3afaf40066080187f04ec0080360801c09001dac82de0803079000718829e08000a3080013701d545016208000fb26b188808c070f400012080098f004dbc80120802f57015ea8802e08001d30177548038442ab40018052f0c00180e3b040006080658d0014c0802808000a708001990331b10036080f3fb001d7c80e08cb4840012026b60005e1be31c0072080007108000df0501010006086939700009c80080815d310022048046080000d08002692c16d9002608007270dc1cc801e3d1530004010000253b34f0821c04ac5800062a16ec0716080050b0261e0806c810968001c08006ad151ad080080800fd10e1d408084cef4c800160800d551b36b4804e03e2b0002a2d4d64003808067ab014134804613d8e00002,
  0x800d850019cc801801aabc008e0800e0900a0c8800c08005cb5204d0802a0220bc009c08165890001a480120800241127020800602a9b4003c0801163022e2480c6080061100c9f0800808287c5000140800408001a300ac98805a08002cf00ed9c8018164fc4000c0559ec002a512448003029d0d8003e18142c003c080027702446c80d00966cc0066835b4801e2030964001091781406bca867240010080007f04dbd4805c10957c002e0802197033f7880180801085005418800604ad8400325e3448008e08009ef104e74802c01ca2c0022101ac0000e080b3cb000d6c8006080055d17e108803602a854001e04f6d000167cae4400d8022434000c08003a9071ab4801208010fd2f90b8803c08000fb0695a080180800b6f006cf080261dc69c00101fa28c0032080090742d2a080960444f40034080d82f0008ac8066,
  0xcccc40060020144002e08008f914935880540800139485520801a56a7fc00120803f0d059f48800a0801acf1382648014080a2c006008119a5002bc480be0eded00074048698001e847eac00a011fbd4010221b688045638a2c4000e02642000060811da1000a0c802e080033d063b8880ce08027a7011e7c80220801bd1000a9880560802cad01fe8c800c080040902477c801c1023cc00140800da310471c803a089ba310000c080200bab80001e080040701b6d4813e08d5725000038802a080521b001acc806c069ebc000608005fb392ef0800a68a414007e080004364cf80803608021f5006cb4804a502880007008010f3005be0803e080153d0010b4800c33248c00760c582000da095057500001480fc64cd840468036e5c0016d1ef3800080ef99800ae6420f4020405215c004e08023630023f8801e08000971519b4809c,
  0x26bcf8008606e84c0100081938b00168c801e0806a2b004fe0802008046a90003208016109ee400d416e6c400fa143808003809779800a00800c310124f880440830dff0000e080720800265080033502b235001e081d41700110080300806c97000e60801c0935509000018803c43b8d000360959940092080228713e0e08024080f9250000e88006080161b02563480700de65401329400f8002a20b2b400de0800a936bd67885160814083000a2c82400828f7900012c8066591fc0006e62494400060825f930000e8802e77652c0014aad06400060800de718f7b8804e08033eb000764800608eaa09000020807808001a304db90802417e558001e080026909c374800a02596800200800481733b68801e08070f9003784802a08018d90019588018186dd8004c080015b028200812c08011fb013d28803c67b87002040814dbf00106880020240ac000c208e440054,
  0x80065baefbdc807a1d4410001c0860a73000168801e08023510d9b0c809608029e900249080180977a000422af2c4005c081058f0016f4810c219c24010408460cf000064804008000b302693480ec0802f75000c1c801c0840883000084802001daec0012083e76b0005308082244ddc002407764c004208019a3032dc0800206a76c00ee080653f0079e080f208052270004cc81ba4355b802180870f4b000028817440fc30002e2a1a04000c03d02c0026740f30000a2ef47c002a05d5e8006c03ce70033e0808db500725c804004281c003c093436900000c800c0917e3300002480381b100c002808002a1044cdc8062032ce0000a0802a73094b6c80840471e400800e6b3c00066ab368000a08002f90d72748062080015d019ba080420920d7f000034805214647802b208117a90030fc831a43fae00012082ee8500005c806a,
  0xb5d18400542fb134000c726d14005408003cb00a04480d201e378000e2406c4001e08009a31f1150804c0803103055d28803808038c90032688040bb76e8000e03832c0052119e98004e07974c00c80c0a2ab000004814208018fd0058088018297fd800360804bd90003e4807a080062f0414f880288c107800120803c5b0187d48066095d18021008136fd000a0882cc0fd4b00046080673f003114801a025b10005e080a0bd0001bc803c196614000205372800a21677d4011e085782f00028882400801a7d00418880088d7418000608009c752322c802805a4a400060e4ae0006801b730005275d97400800800c91001bec804004a24400125e0a8800480596e800020800167012a6c805a08032b705600082340800c6100272884b40801c4f001e3080021938c4003cb37bd4004e246d88003a,
  0x8003e500461c804808004bd0606448052084bd870002a0800608110150021e48018081ac1d0002dc80260be348000c080060700d400801e08092cb00039480ca08042f10404d0804e04fcd400020804f8702ef30801e080758b005b0c80120826a550000d08046032cf4015e0a53ae300000880940800083025bc0827802197000a20800679013dcc803c01ae9c003a080050b107460806e089d8e30000c4800614dfb8000a0828ac90000e48054080025f05609481ca080d597007f5880040800151057360801208038e1001884800808030d100580c8054080a93100016c804c83d81c003608003a1020e8080ce0d208c005a0326900034083857b00019880c0025638015e084fdc00405d9984000c08000e308001bb051d75000814b8f400460800d8702cce880861510cc027c0801aff0237ac822811aea400ea080067f003e90808a08025bd0006ec80e408003b3007634804e09d1dff000008807e5d90340004,
  0x82eda70002dc814008020510008bc801008c2561000084803e0815f5300020880120746fc001808006f7009bec802a119830002e063f9c001828610401680801a691cc68c80c2084564d0000b080061fb344002e04bac80054080006d0d0da0802c5bdc3800280b31d8019a05a61400160800a6700403885f0575b4800c0080221b00213880287b187800120633e400aa080032904db7080040fa2480054080862f00900080380811a4d0046308022048804007820febc00780815911002b44800c0800dcd005eec800e02a2c8001e19780c007829e69c001e080538f008ff0801808d4def00002080540a2e9800581123080018d1bff8000e080bc230005d480340854f4100003c83f0305a9c03fc06f384000208017e927a62880125a2e2400100800065d05bdc8120113e2c005008362ff0001c4803c08009d901e3448024,
  0x169ca8002e417b7c000608010af39f030811a08000ad09fe64801e0d6320001a080026b061aa4801e080062f00a450801610e384001e08092d70035e8803c080618b0251708018082ea3f000060800606efdc002c0c5e26f000004802808085a9005cc480a857b394004e080042d004380801e0803a4b000834800e7772d8007c487710001e08007130c7c44801a11ad40004e08093950006bc811e022578005a08094e700c21c80360964dc100001880200800dcd28e928800a12aa04006208031450010708064080086916b498800601b5ac001e0803401005220801a069b5c008808000e30e4d2c805007b0ac000c0804d95002eb480de0800101072f28802808009a933ed78801801b8b8003808228d9000958800a0801e01024e94802408019490e0b8c801205ec980072163c5c00500add8c040e0801a35006e7881c608041090006248078d338b4009008003470070a48054,
  0x7d00400062abaa80044082093f0008b0807008031b100183080180805ca701ca40802a08004a30b807480840804ce10020348008057a94001ead14e800700c25f8007465e090008476fa9800220800e57010b9c80dac0137004d4077c780316025ee400368298f00006124c14003201dfe000100ec1000078080023308004cf0139b1002c0801813002a288004080205f0cabf0806c34e4c8001e08104bf0010a4800c080f07100150c800203b680000a08001eb0376ec8074080374f00044c80160800071025f6880080801a110034a8807608132cb00090c800c080314b00111c8020451c64003a080158f2d9330801e1d7edc0032071a700004080040f05a678801a08009ef09d774805a0801b6500fa008052300f6c00020815c8f000608802e08015651fb3b48066026cd000200829ed50002f080600800727001f9080f004349001fe0800115367d7485ee,
  0x80035900d630802e08002ab0240cc80080cb1dc0034080005906758480262085d0007007daf0001408013df116bd880cc08015291160b0804e53c3140084031084006c2691bc02b80813eef001b4c80a213ef2000280878700026080018508001990619c500a69fe8f8009001e948009808027af017728805a06052c001801e19c007c05e11c0006425880001808979450000308036080078d00c87c8062086420017a08006ad14033c826803d0d400140801ca51ae81480220800dd5008df080060802a9d0114b4800e3dbde800340800af30320a0800c0801147178ae8807e0800cb50014f4802c0802173009cbc800a0800047080010703eca1002a0800a85003324804e22fd1000de08400310002ac80c208002cf11e51082202790f0003223a38c00a8081cc7500026c80180800f6b01082c823405eb5c00040807f6300026480480d5b04001a0398c8003a,
  0x2f03800220414fc000213a410001802df200060080d48d001b208004080011905062880ec39dd80003c0219c80042080026562355480be08000b307e2e8809008002f5597918804254e3040054080229d00b0c48086080338300283081e40812947002088801208047a50035ac805c08007eb005eac8226080019908001c1041f410060c91500012c08000c50c5628819e1198a40030c83e44005c08001616b65cc8066208fb8009003bf480036085aee3000164800c021e540010080006519b5f480b404e9e400260803a6704dab0808402f0f8000a027aec000e080364f001a78800608e69cf000014803c08025cd000e9c81ba46bf6001fe08012b507181480382265ec0024020e24004c8e17b4003e080534b00b3a8804e151274004e01ade0020808185530005d080f201e9ec002a08010a30127e8801608011e700ccfc806c6e67b40002,
  0x80007f3aa1c48034043104008a082c4d3000618800c0801979004f508056080c61300955482d402f6f401aa080016f00ae488006037074001a72e04800580800fbb002808802c08029f303e5a0804202e69c002a0f075800120809ebd00022c805e0810f3f001f38809801cf28000a78ce6400300809d0100417c804408002a518a36c805a097a4a5000028800c080285d0019d080341db308005a080063d0dff448366080018d00b77881340800da3001ca0800c08011ef039fe8801ec5474c005a1e2a28000a0aca64003c08a834024003069c00980da0e400060801df9002330821419eee800a2080003b0bf8a4800209449790000208028080007108000bf02c191003208e4e2700002c8030871ebc008889abc400c2080064d0c2f18801c10000112bcc80c0080ef530006408018b90055f8801e0fea3c005608013910ab4c080220ec73c03d41f2074001e,
  0x80570500062080c65bd774002e6ce838000c080011501a9a0808c089b57500002881cc07c0b000fc080293f0010c8829a081b089000234803208000b30e53a08048a40c9000120f459400540825dcb0000a4805a0800e2f056cb0803c080c34f0007488016080624101c71c8090080b1410002c48252080686900d9c880ba049e3c0002c6b0b0007c080023b212748800608017ff004a4c8030080782500122480560800761019de0801003750000320805c39000974803008043a902fc4480480811abf001234806c0801025013994807008000953018e48020080036d02912c80520813d9b000390801a08344c300008c80761564b004fa06715400420243c8001608017770033cc805a642918002608002810062448036083db5f0001a0803c17a7a8002e063e04005608005090030e080220673ec001a08014a11a0c1880760805cc301b84c805c0743cc00a008002e70cdd94808608051d30045f8802a,
  0x1b7e0008002fc6000820800107036d44808004d8e404d8080064102877c809c3534cc009c068d6c000e0800dd30b6ae0801e271574008810809c002c04111c00ba080041b00f66880400800d810d7358801e0b478c00500379cc005a8b1a680010082832d000438805c26fd20000a0801c99005bec8056090b20002408006a100e5488006080d7c003c03820c00d0080af9f0010148072020f1000ba01ae44010e08035dd002dc0801e01c19400320db0e000180809ac70059f080be09672c00f808002f500ee0c805207386000b40c25c800f621ed84028e083b24300009080240800043066fd8814608009ef01a54c81901db38c00386a3aec001e2071f0001202808400180802a13004c3c809c03dde4002415edf4004c0c19bc004ac17ef000280801feb0102008050,
  0x28c50c00440fa0b40018080110b3f698c800a20239800b07b0a480028412e18000c080183b0031e080f23fbb0c009a032a180128232ac805e60800a5700206480240803acd00056480780808af5011364807808029c306048c802a0810187000150801a2539fc006a179bf8000803e9a8003c0815edd000c20801e08385c100029c80421197e0007e08ba52f0000448058080134900306c812e18e2a8001010a4780002080001d11f41c804677329800060621b400380801b23000c8c816213c14800ea0eb7fc022604ab080062419c2c00824b2d00000854f850001601ce6c004e0e03b8001e6e08ec0098d1ce3c00706d17b4007e08028490007e080480801ecb0f04b080660d92cc010e080524b011bf8811008004bd00e4888010026d1800320800025131014804817d0ac000a,
  0x2abdc00b4080c2bd00018c8074029b4c001e0801349004aa880ba0855b2f0000a4802e080003521b62880680a8cf5b000008800405a090070420fb28000a22d70c001a080075746d3e0809a958c8c002408055970002948002080011512eea0802801b690008a429654003c0800827006aa4807207a46000420807e790003fc800c06f4d40026080151f001798800a08000fb080014b12f445000c01baa400800420f400480803e2903ba64801602f5b0002c813fe80048093f1bd000028805208090850006e4801408517eb00038c8058080048101523480120805f5d0005e8802a0827a6d0001a482580807dad004a4c8278080247f00158c84cc08082810065f4804e83cd60003e0800f290065a4803c06ee9c001c08046b1004f14802c39d2a4002a0800af10266a880180803e570028d8802e0801e1300159c801e080161b001b00800608011fb028c44809e0845f7f000038800c08016930013608016,
  0x25da8006a7590b4001e8058a8004a0e38cc0018d4b60c003410a31c001202a8e800660804a8f040674800803ff64001606b3d000080804e050258e08058080e609000a50800e080663b0153ac802208002e7cbaf9080380803ae5003d6080881ec5d00162083074500008482240806d5d001e0481ec08002cf01286c800a1865b8004202f01c002c3941740030bb49a400ca1bead8001405c3600042080026509543480ac061e3c001e1109e800c808105e9004dd88268080110b0021a880240800101135ae0802cc252380006080086904ff0c803a373068005608002a101bdc4807e080051516aaa081f20801b6b0033948046bd84f000240800ffd00a9c880560af84c005e0d5000001e08142c90002348024094e7ff00000c8030080aa8d002b74802604fb500004080090705ea2880a804d748007808000b3080040f01951900d2,
  0x8becd0004003c450005a55179c00921eda18004c220ce00012176c4c004a025a48001608007b51a8adc80d81a3fc400b608144910003a080e4080069d00822880580a8be800de0832f9f00021c8090092c14b00002480140438c40270081d351000a4c8004080091d00b97c80080801b3702416c802209890b90000188024a4196000e608028df02bcdc831608004698aa4588048080ea6d000318801e0802419002ab4800c12603c00067efa68003e080004f08000972c0fa50066080415900c730800486c538004a08001015096a480a0024bf400e603236801600800745003a68807401c160000c3b5598000a0814c6f000144802a0801537000ae082de08910ed00005c80240802629074a948058223524001e08047dd0010b0804e080068501c85480080800469015ca480220800a570968408128080401b014890809a0801ad5000c2481dc08025f901c0c4800408009c700192c8092,
  0x814c1d0019d48062080e003000280802a0800407010ab48016136200003c0bd52800083de9c80030080375d000758807226a22c00060800e87018178801e0800de700224c801808aee650000348036081bd6f001030800a080742d000a44803e0431c0001829afd0004608012fd1e7b9c803c13422c000e0cfeb0008e0801393005dfc85f40e0f7c02484e691c019e08a3a0f00002080820800737019b0c8006080a5dd001ad0801808d6897000060803e0ec9840010c27e640054080233500c384801a30000054a639880360800b3f1efe3c806a080dd6f00016880020805d550042dc80240802b990025c48022080082300e5c8804408009a90039d0802a0805d05014284803c78317c00060816b4100024880400bd888003008006655923388044478130002a3d039c0342080287501184883e4080236302acb0800a04e5340002085dfc1000058805208030c700060c800e08002770800407020c190024,
  0x4775fc003a080c3c700021080481fc98000025f543c006c0802cb7007db4809011e8a400400806e4500603c80c028ce540020082939f00099480160800ac1015a38802613d974000c0802ac5002294805408000c7272d14809c0801c4f00f394808808000bf01aa54806808306890001e481c001ef5405b409d5d400e8080051b004884802c08001fd00703480040803b5900f1bc80066a2e10002418a968002408003a19cc840802acf2004006c613c44003e065488003a07650c00c004b1ec00960800fa700583880081f1a08001808240cd0011488030080044f358b9880300800e2f0675e8800408908f900003080564cd2f4000a080006b05c490809e0803139015944801801fc7c002a08008054f8470804283bb34000a080a22900025880620807c81000ecc803c0815b8900115c80be080c9af0003608606405f9c01b6080034700db188048080013938c598802a,
  0x80085189dfdc801e08001df1e4e70803a08287ff0001ec80de080fe7b0001e0807a3f784400c6a2d0a0009a081460f0002f48116080356f0176c0801c168ca8002a08001cf143ff480380961ac004c08004272e3cec806e082dd3f0005908018081ab33001d20800c01ea28005a10acfc002808003c70049d48012087120002ada2c44008004a314005408148f3000764805a97429000580800013392100846424c1e8004c518e20000208b1b0900001c801c080463904b9248014080404500733c8096067cf0008e08026b3076cbc80480803ee1000f8481b6c68868003ed7ee140010204f540096080007108002b313f8310066081f3fd0001748008998f2c000c082f6090000ac80126d49080052092ab410000248044080017b05bedc8084083899300009481361375f80174080076d002d90844608326bf00040c806408018df0732848020080019102fd6480186e542c0024,
  0x836131000160805409c302d000008809a029d3c009ca994dc0096c2406000aa0804de100d4a4800c080084100bfa4805801a01c0150080e43b00213c8236c7c5680208b560f80332080551b00752c802a0801a690091f0808405e70800c42edbe0000208003d100bdc4803c098e34d00001480160801d89012f188006080904f00a4ac801a0bbd4800421172a400700301d4003004d1fc005436182400c22a52580048080b58d0003e8804608006d3565d4c80442f1104006a08009350196b08062080b640094080121d152a84825a08173a700013080a631ec54001e08002c505ba2880320b861c008208012af00a680802c08318410001a8800c08003b901dcb0801c10000ef15ae48808008047c304823880460802875027eac816a080214f00074883f408004d5d84770806015a3b00048080060d674f40806208f3a400300872c41000074802e0609c0001a,
  0x8024670007a8867e08006491527c4801e080063d00764080ac0800b2d1515d880081291d8000acc4014004e08000c107a058802c052ab0000a08014b700d26c804a0800527185258801608002930ef48480540800dff0011f4800608015430e76a88026080150b00a664807810fb14004c080040f01704c803c0845fbb0000e4806e08059ed01a320802808498010002708044081aac5000bd8801208003b3015e8c800a2eb990000e080097100aa9c80f008130af00027480940801505000c5480fc0237cc022206fdb0003e08005816b43f485b20afaf000b808062090064e080080afc90004608003f50c396c803e025048000a0736ec00127b46b00002286b04001e141290001808004690073608018af7ff00006083d5d30003bc80060800d790029f88010080775f00061880120e012400240801499000c0c80cc8c3784001a08073e500a40080240839811000398804808087c50005d88084,
  0x8321f100008c802a14cb10007007f650001e2846c40008081b4750000bc802408cb3c000a285df8000e787d2c00d8771f3400540802359038b3c82fe08009c700a008801808487e100040880380910e800040956da3000030800c34e468001a08052b1016bd48228044894024c0801741004cf482100825d390001dc8064b912640050080486d000fd480220f6f30005647dd6400160eeea8000e036d840018086a1c00340802b310074f48012080010f01c920802a08078a1018aec80180d896c001a4786280112080b015003a8c80247bc6cc0012080f5b100019880c00800de55d469880b4080207700c03080300800bc300bb50804808008f9005a0080080801f4b01ea308040080071f04c89080140800e7504b0388024080576100070080a60801145277494801ea73688007e080012502187c805a0501180104066440001ccf18780188,
  0x3bbb34001e088e1b3000020800c08554cb000088801e0869bc50000ec80223db138002a0f5eec00b40804d8103d3ec826a144438011c04a1800150080060d1ee7a0805208000b396b6948048048f0c025e080159125e99081aa7e74f40014080103f001684801e03f41800dc08000597ccc8080260944ec001208032170444d0801e1f0e64005a0801c0901afe08058080002909cc30800206a694007c0374f400260816d3f000148801c2825d000260800b2300ae4480f408fd6c035a0800b650050288048086238004e0800251077c7c80320800469008ea88066156dfc0042080dd57000788803c0800da300d670802408023450b82f8801e050824000a08022f7000678801a0519640058344a24002c57fdc400de0e7ce00298080179500e61081c250f13c0066080009502c2e08020088be0b000020800c08006170057c8803accec340008,
  0x222cc00da0807195004378801008034d30033d8804a08021c7000ddc800a2c4ff0000c08196610008e88032082cf7d0000dc805a080177b003200803c08005ad6ff068805e080009d0800599022015002c0807b37000b44805e0802263026bf880620d244c0156080152500a268829e08005cf06ef7c805001d44c0016081275b001d40803848035000360801837007a0c83420f422001740978880096067994003a034488001a443adc0076022b18000c1e2a60001ed2854400240800c4101a25c80023cf6f8001c080078d0023a0800c08168430026b880f008000a712eef8838a7d5c2c001e6af0c800140800209066c70802446256800ba08001cf080020b062c3d00160eae8800784aa4f800f201df0c03e209ae30000e83de54004208007ed247490811208007b5001fd480842b8ef400260804bbf0021c8800a11967c00020800c950021408012,
  0x9546f100002480b002024c00303732ac009a08a648017c080214900731080300bf1d00016662dcc008aa62930005a5531c4006c080017f080021d02a0fd00660804333004308810408002c5007df080641000043240e28840a0809c2f00019c8012068e1000ac080009d3370088012085d98b000204800809a36c001c0800883033264802a14809800968472cc002605f6200070080022d038b808018086a1d7000030804a084456f0001fc801608003e500519080d408016e100189880a86ee9e8006680597c001e05f650000c082e5470000888042044944001208fc6730000108010080038b006330801ab537a4005e08002570071408054033bb800d2044cc40114080012514205c817093016402500806a8d01965c824e14ed500036094c6c019006f6cc00181d7204002a080202704f3e0804a837434001808005d500f74c8058,
  0x8008dd0795e0807863b0f0007c080010107ada8814a0806a2b00093c81ca08083dd0011b0812a0403bc003023c8bc001e08004cd8aac20809608f694000e08023dd0029c8803a080015d012ad4803c0802e2d02de4c805002f74c001e0800e170afa508076087ad400060836eff00013880366716c40014080028704a4a480d8080048b08007db003a9500cc0800f5b0036a4809a08055fd0095b8812229fbc406f634b398001c080010f00d920803808c7100016080463d00747c8018080283f002e148012080020b4d7bd0805a0e47ec004201b6d800020805c8900123480c0080370704bb8c800a089e7c500006080061858a4004208e66ff00003080f06ff5100012088f14001a04f3b8000c36fec0001801b770000a08002b307be6480240800cb5003ffc802a080166f03d320800c0ed7f8002480c280004a0801ec5000e0c800a01c21800a40800119059d50815a,
  0x80062b261258801e08001fd4170fc803202ca280060080075102034880a2080380b001144800c362d8c0070080121f37254c8026b64df0001c576f4800140895c470000508016b36b8c00380801d7b001444807808001a394436c82aa2dc7b002880800097080031d06a50100185381100038037c60009a0a5ffc00c0d1783401aa0817abf000ac882fc0804e5f001ee08006080962f00fc94800499291c0018113724000e0800377080079f005801003a080016701881c80120800c2f3e8788801a066434006008004bd388f9c800408004a967dd548068d383c400644369ec00201862bc001e087fd6f000028805a081b0e3000f14801808000bf3d652c803608001010c13a8801808009e30fc81880101f42680032080bb4b00270480ba4e7060006091942000a80801147039d3080be0800c11040794802408000a3080019106cead003646ede0005601a22403760807bc7008a488014,
  0x98c380028080107b028c08808433d7a000380196d0001008005f3009cf08038080007f080018505ef610070d8918001523802fc007601da9000f2080115f070544803408009eb034b54814008002a1009ff480640801a3f0029dc80120800f470e42288026395b3c001608027370639c0803604f9bc0060297cb4001808001b708005cb00e9650062081714d000220801095aa8001a01ec740027a02bbe4015604fce000140e0f38000c04e9200030b03600000c0804483000968800a042f9c00081be1bc002808570c50002948026080037103c538802e08ad969000024806207ab88006a080b2fd00017481644c9d4403ee080729b00d89080126af41c00984320c40040762d1400060ab270002029b87000960541040012080d8e90006e08184080065305deb880ba080ddc5000dbc812208003ad024160806c6a2e380028,
  0x347ba000580817b0000c2e9cf80026955ff40084080154314107c806c87500c01800a88d4002e039f90006608002830942b4800e0eb948003c0801a87002bd0801e0801fd3004e4c800a026760007820d990003c08279b50005e88096080120d00260480e47c0af401e608006d911353883ce08006a108006a3002d35000a08001cd080028d0159d9006e0800cbb0bbcac801213bb18004008986bf00001880180800eed001938800c0800d21028500801801e6f0001806b82000b0080392500344080d00b9ee0009808018a70026f080062883f4009608002954ef1d88054832270018608000c54c216c800a08002b36211b0802408012b3000e88802608039ef0102048028081e45d00156c80c8c9036403fc0802c9302053c82320709e0000e083b4830000bc800ac343b000b4900f780018080059f0514688024080029500b67080303b40f00098081f7330001008024,
  0x8083b10006e4813407946c009608000a708000c10153a1002e7e6f3c002c0816b9b0018dc802a0801c2d0007e8800a04b7740006131898000cd5cae0002099ad20004e0800e5d01123480662c42480018080042d18b60884fcacd2b0001827fde000b0080064149af0080040804609007a2880aa0816d27000e44813208001f70de2c081b41e007800a808006fd444858801403986000f40801127001f088056080045d12b28480160800c3100186080180cc09000120804091024f84802606d1000070081248b00252080320ba0ec001e0801c55000e80800cb1dfd8020811e788005a091bb40062080016101942082e608000e9020c34800804c8a400e430d8ec02160802b270026b080720211cc000a097ed8d000018802c02f3c0007008003730527a0803608ca5c700006c80783237e400ae019f0800244d1060001808001a346f5908008,
  0xa8b13c00182fe47c010e08004fd006138803c08000671995008006025bfc0030080b2d3002cac80780808f69003e34804a08017271e8950802808044bd019ec080200802d49000b8080a6082feb7000744807a0800cfb5ce640803c080a2bb000298802836e6e80110087f35b00014880ba081963700067c80160803d9103c6d880085518d8005408002cf07010081c23c4a3c00dc92982c010e39c348022e0861331000144807406478400181c8d7c009404aa9c003c130e8400f01ded7c01b0080031303a6a480089a5344002a080187d212dd08042080013d03366480a60806f85001da080f6180bdc01101dc2640048080337301981480d60800d3d14da68801a0e5a2c00606eba2c00820800bcb00ae608050080025f0071c080580805e4501083081bc08007c903b6e8803c0805cc9002a60808004a7e000d6080a6c9000aa480320a5f1b900001080780800ab50eeea08136,
  0x803121000d3c801c080078d037adc803e0b6650049c0909d3b000048800609015c000e997070000a5ae784004e0800e09118e6080620809ea10002d4800c06e6cc005e0803497047d188006080427d01a70c80260801b65004610800a0800dc700681c80b61f969000521f65240002082ed9b000068801c080017500fcf080080802b4b003e80817a08180e50000d4811e080033b00561080e69666dc02086728dc01aaadeda000d208014bd0bafcc809808ed24003c080824f000d04800a020f400074080758b00209881bc08003fd1256e0801c0e008800120800293aa11ec802a081744f000690801408003554e64e880161c2bdc00740805ebb0002ec8006080077900ee78807e0800cb984e414800408000f108002b303aeb5003008021f500090c80963fac3800200a9dc8007e0800a21008f0c82ac0800647007a14843208127630023e080223019440012064cf8004a0804d9b03ffdc8010,
  0x80011b7ed0c082a0061d0000163373ec002694acc8000a0800d850370148014080813b00024480160800db7060420800c091e75f0000188008035cd8001008000b3439368802a6829140054c306840026081ef6b0001108016085d0ef0001bc800608001eb0305e8801e0801aff01a4b4800e080184909b8008006b3e4440076051ee8002c08048cd033af080481819a00004080179f0682c8802401adf00126043af40002080071301fb80800a08001af086664802c34a35c02766d37c800be4a394c003008092e7000324803c0800df30afe8481380809d5b003edc805a059e5000560802b1300b84c80280802fed0034bc80da080070903460080ba0800119d97cd4807612e8e0000226dc1c006401d91c001a08225d900032080e801e8d000140800f47221d38804e09ddca700001480120800125a258d881901e3af802d0080079d0032b8806657c63c005c,
  0xc23e8001a08014a100466c803a5f79300014080b2f9003b788024023cc000422703f4002e080003d080007f3604210086050074002208035330042308020080013701c9d0805822866000ae01ba8c0006080002f04ca28801408148130003d080343a3428000c0801567026c70804e08004ff00a1f4805405ec5c0012080003d080015b5c8f090056081683b000ee4826e0802c77049f20862602c3cc003022c474008802d80400560800bb9167e28800a4bbd6c0006043878002a0800167080037100a9bd002058b3ec002e082ed8001208049df009b34801a462d700030080aeb9000dd0801e08001b7080094300a395001c0eac5400180950dc00860800c070038c0800a1002cc010806f0e400062ffd9000320800b932a36dc8036028ac000b40804f750135f8806c36d580005e021bdc042e11a0b8008a321ebc027c0800eef00131c810e,
  0x800d1f0012e88082081958500056480360800b11003bb8806e0800ad90018048054080d40500019c805a080095f1de460804006ba60002a080118309e66480120d2a6801c808001390107b8805c541820003a1e923400200a3b7400400807e0500e97c8644026e9c00a6080032901ad48802408007093d383080a408009a3007ce8807e080078b01c8a4802a08017ff0149a8803401f9b00024080010708003010371b900a408000495f1a008042054b8c001e081600f000140800c0800b2d00bb28801025eac800660802669004d9480080ba9340006652060000a0863ef500002480600802d1f086c04809608005e7025620811c55e598007601f2cc006c0800b511cfd7c815c080064902717483f8080023901409c82040800c3100427c8168080020912398c8054080067901535c801c080cd2500036c80242a5754000c080946300765c805c08017cb0190cc802a08012b33ac738801c0800f5902d42080068b1454001e,
  0x800a6102ecd4800c0821451000d74803e28bc88006c02f5600118046170036208802a900001c8072081bb950000f880dc0800191254070822808000d320c6408018333930001a0803fd301cd14802e080013714e380804e080017b08006df00b4e500e00478fc001c0cc2f4005008001cf080028d00c83d00820800a994b8a4880a4080380500c20080240800139012cc8801c08029f30295808002082c3fb0003ac80180807f1901611480f0033c14001208006850106e88028038448003c355380004e141dec006208013df0121a081cc01d0b802ae0b392402340815fa300064c817429552c000a0801bef0cf738801215474c00540800eb90053f48030143a0c001802ba7c00780807ef70028d4808608001190980f081ec08001e729e8e8800408034bb009210805406e80800602666e80030080c77500172880208b9118000659e4440022080051b316ea8801e08964490000fc801a,
  0x801949008bf480d8080181d26b04c804844fe7c00a20cfdd800a008011a5236d788060066468005c040c6000423bf7c40006081365b000e5080240800a1f0021e88028080247d000d9880446c63b0001008002653c30f08014080247900d528803609f76c002408009f50031ac804c988cbc003c2d567c005c080015103add480100830c770005348002080136700255880223800003c24f24c07e05c32800084a87680070080227f008ef884380800e170038b8839c08025130006308096080088301070480560803b390019788078090502b00002880300817671000c68801e080132d07de0c802a089c2530000288018082bf6d0004a88024c4db000018080078b06e99080821e79440014080737f000d7c802408599950000648004080014b01d0f48014080040f003a9c806aa0f938020c4873c00024333038000a07bda400180c084c008c0e188c003608004bd0054d08052,
  0x84beb4002e080028d00b688801a080310901852480280804a57029bbc800264c0000016088cffb00006c80561a3b28008a1768ac003c0801d530063dc8004141c6c003210001eb0910d0801008000fb00e310802008001cf08006d3007d51001e080003508002e72be7c5004023951400620633b000820802e6f00c3cc8062081b389000ed880403e026800443cc680012a08010b1004344813e080047f00cbd0811008076df000b90802808000c708002f502f941026c080050b0c50f881f80285e8004c0804d0f00636081020800ed500143481042f5924002e01f8a8004408084f70001f0801214f35c0034150e7c0038025f9c00400801d09001df4802008037d5007aa480120800f07003cd0807e2d584c000608002cf0e6048801c8643f0005a138aa4000808004bd6a1fe4804608001eb02e68081020c16d4024008001990603e483d20c87d8000614190c003608000950ad0a08002,
  0x9b1e000180313f0003a083e5c00ba080011b023568806e0582bc002a380b58001c0850dfb000060815623add403329e521000d6080047f01251c8008080077300c79c803651fad800060bc444000a0800b23097f688054080f13d0002a080680800d4f01f2d0843008026d50013b0804a0800907002024801e08016091c9360800a0c036c001e080243d000750809608793c0050063364001e080025101e71880780802da9000bd8802208014590099248002080cdf7001c70801c081bce30000a88006080138100801c801208038c9000af88066080972b00a7ac806e0800af18bd2c08006080046356197c801608926800140800241036f2081c20807dbd0008e4803008002e302b55c803c2289a40012046de0005e0800cbb0d851c810e1849680378087708027e080253d005fe4802403b2dc00460812b570013088026080521b005e8480c608023b1004d30803009ab0ed0000108096,
  0x80454100eec080160800f4f08f51480020810ae90028d080120804b4300046c809c90d4240010109f74002c045f140070080109d0067d48032071278006c080b80f0002608034ac25880086089e8bb00007481a4083afe700025480060802ddf008818803405c790003c08052ff00532880ba074064000c08026830103ec801408110e3000ab4803c0800191080083300b1bd004608000b30362408122080e203000154813608002090199b080720800281017c4c800e9699d000100651f0004e080096b00546c807a025e2000542c1928018c080e521000da081c6080074b004464815e9e67e800160807c6700fc6c80e40801c1313cfd480c0080002508000618bf77d002a0800233018d50802678b9b400540803c430004348024080224f002044805208c8f8f000090807408006d9046df8836c0800359080051b007a51006a0800df3738a5c800c080560f0031bc803c01cc440014c99a3400243aa66c00820803455000468805c,
  0x8064db0044e0801071898000140810693000158801e7cad7c007e889b2000ea3b48bc00340bc46c0018080030100ac8c8012080146f01ed50803c152508003c08001eb0470a080300802047005640800c0823c8006e0805a130008bc824615e44002162bd88402be080605f0007a8815623290c008401e82c00120804609000940804805eed0002222d664001e08085a501131080240803a1f000ee8801208062ff0009b4800808023ad00314c8028081471900030c806c092e7400840824797000384802a080085f008df0800c12f348001e04fd34009c08000b502475c8102084abd5000060824623d7140008080044f069b4480223192c0004e080370300cd14804808043b50005ac806074d444052408000d302179c80120801da50211b88006bedb94004c080ac5700048c804a03c25000a20829c4700094c8030b31704005e5125500008,
  0x81307f00026c80be08030e5026ca0801408007db3d23b88012080235300486480dc0806f61000aa4805449ba5c00da0800035080018504d441006c0baff8000c080514701a4508034080002f08000530c3c494006ab7194000e050cc000240841c410002d8807c922500002a05d1d400623826e803224f362c00fe0441c805561f66ec000e08064430052a080105651400006aec84c003c080063d06a734802a1b09d8004e3dbb34008c277e8c0078080d7b1007ea480362def68004e0413ec00460800b290025b0800603ab54000208045770074e08072080052f02b04c803a080007108007370232c9000263431c005404bdc4000608001190895f080582af960005a2800003c6ad9cc0e40801ebb02315481eea6d258004c0844f170000f08488a2986001901a0f400072083ada50000548012084fa1b000228803e09166c0018080148d1144548036,
  0x800053040ce0801e080edbb0003fc800c0d061400c0080118d00e64c8026104d4000161d57c4002621dee8001e080b4dd007084804808055c9000d3c80360a65d6500001080280804c7f0057c080200800e950abb80804802c210001622df04008008015830c6c0480240800dbd001fc480a20802c39054038808a0d547c00c4080074b031eb4856cd97d74002a0202f0000a08017bf007434800608206e10002d0800ec44134003604c62800220286d400200801c9900280480040800bfb0219cc801406245c008408000bf01e884805a2bd5b8001e08009850025e4800a08012c1159708804451da80015a0bf49c004e083010f00045081205c80500110d8cb3000a008004cf014a9082ea08069970170b481540800c9d780c0c811402d0e4003815197c001e0800829004c40801814ab5000540806cf5002308800c5eec500012080161b0dc18c8048,
  0x80685d0187e0801806903000380800c5b1dc680809608000672a209c80940802011004914805a08023f30069d8827008005cf006768805c0800fa7391460801c5aa368002608020650854448058080194500f9e48006080037100f4e080323525ac00364c5d7001740800acf237878824c08058a3003af08082080b4b5000594804ab7adf802e253cc4400ea218f200010080013d0a2300801220d09c0048124a940008089ff8b000034802208023b10056e8801a0808b57000aac80460801d8700ae48801808012712e1f8880740801d95015fa0805e080150b0023f4809208010fd426a40800a080012502d96c80181ab2e400423a1b08001a0801cf300c62c80060801525003d188022080289f012c6c805435d5c4005c0819acf000794803a13abe0010e08056e700042c87b63cad580012080095f11cb148014046ce4005a9d09b8005a0886ee5000064801804186c000608002230068388064,
  0x6ff740124044fac004a1bf1300004080b413000d0880185c8188001e08170ff00093c805008092bf00151c804c5ecfd40006d15e78007417bb50046c080cb710001f880565aeedc003c17d61400183ed6d4003a033f90002a09b664000c6d1d3c002402c48400622ebe38007e4b2c54022c08001fd1d70cc80088dec840018080d3c9000614818c0b5c6400360802b8d009aa080103354c000201d128000360800959006244802806d1f4003059e47c0038080e851000494802408003d107c25c8010080040905dc3c800c08730630000fc809608006cd154098803008006fb069e88804403b720000c0809a75001f18801e0385cc000a08bb291000078800e0bafec02ec0800bb71ef3cc80ec0801df9009eb48004080029508009490069cd005a0820bf1000450801e0802c7700219c802407785c00500813ad70008148016,
  0x1af24001e53f7b0002a0800d0f009824801e080121d003f40806c080005908001395ee7a900c4052f20010e01985402b80800bc301c734802c0803ec500158c80042afc8400380800083080050b01b96500d8084521700004c802e0802e1f01add8806208013af00104c800608033b90546f8806008cb3e700002880dc074130000c080e045004b4880200800fa1005ff880968d242c003a0c457800aa1caa1c001208000c50eaec080ae0b78f8500000482c210482000e002eca0008849e7b000441cad9800400800b11052ae8806045253800420844bc000e084721f000188807c0804e9103c27080380212c004e4080c3d1002508800c4455600062080075500544c807207cb5800603bd0f800660803f6500e144804608000df1b61e080507698800070186120027e081f2c002e080044901d148802a08000350800049ad352d005008078fb0001f4803a0bb7a000aa,
  0x54674001e1e254000180486b0000c0801319065a5880300801a031c8818800a08001070181bc80560800a93017f08805ac98c8c0034025cec00aa22e0e800180801229002e288054c89b1000180800bc3005c2080060803001000a0c80040800e1d008964c02007a7f4001224932800420808861000224816c13854c009607f0e00222179ed40318a11ef4010e08724330000f080260801d090014e4804808020e30064b4802a625ae000280800a6373a610800253759c0060080af7f00071c800a058278002c0802c81067d20806008001cf687d60808e08007550594b4806208000710a6900803c0606580072080282100e4c4803a080059f6fb97080ba0cbe2c004a08003f504dea8806608216b90000948054080183700218c805408064f7009af480d05c808c020a080336b016cc88020081fdf90009088076080be6f00015c803807bb84000a2b8a38000e,
  0x11ede00010080007f0954c0801e0fddf40044376a44005a364f28000c080c839002ad0809a084fcc01dc0dc5140018080139d01310c80360564b8002e8f5a4c002c01c57c0024080061113df1480540bcb0c005208114d30005a081e2080289709e77c804608011470d0b3080122c829c00f822d3a4004608007ed00bf70827808000e9080017b131f01016008000ef0992408042084cb95000084801e13338000482242500030080002b2874308006080018d0220d4800834802c007e2098e8003602ccb4003c2a9afc001c04bc6c002c05331400360dd0f8004808003772f6408803a080023b83733c806ec315080018213c88003a06a20c0044123dcc0754080107900609c811608051710016d8805808002650f3d688144080280001a061fe4000a0813a81000e88802a9c932400060e61d8006e,
  0x325bb400ae08020e303690080b408018eb0267a88060378678000e0d25d4004208021b3026b18806608013690aee8481ae08021410098d0802c08002f915d078836a08000e9012d74804206b5e0001e0f6c3c0042b171a0002024376000700800b89010380808649b92c0156080215f00a07881840802a2f00d74080500801d41030a60801e08006fd00358c8022084cf2b00006080420801c4f00599480b60800821001c70808a080a55300154c802208049970004f8808c0808df5005e4080101da960001a01c5ec0046d163a00026167d64001c08008830056f4803c2c3814001e080050925db6883c205d0f401b0426a3c04720829255000120803e0801b830026b48006080648d009b78800acf867c005a080010f03d3b0802a1c73c40006080017b4170f080060801a2d00c414805408006b905c5d4805c08001c101606c801e27f71800040fdb0000420d5d2c000e,
  0x80002f2d519080080800b99a2386080340948180066080005308001a3061a35001259698800141640e0001e5547f400841a1dcc001007fdac058408034af027d94823a0800653094340800c08026c3002038802801eb5800322d93d4004c0808c5d003b7c801409d50400040c48fc0020040f1c002e0800c77964bf080140800c5f00a3e880340800805003900805c080142f04dc188064080050311568080360968c0b00000c807208034a50023d0801e08046d300a9a4809c0800ae5c3d77c801a080006b053158805808f872f0000188044039c1000b808002d701242081f47a1e3800d6027b34012e080ec21003d90801208071870050e480fc0802195001d9c80280800167010eb4803c08027b900ae24802c05f78c0042306fb0002a210644013e08003fb018a6080640b443800d26fe6f4006e080130d1676c8807c080b21f0019208050049d8000ea28393c0028,
  0x805dfd0007dc8052080070902f9b880cc472350004208029e9010b6c80260800df3369d6081ba080004979548c8104081aebd0000dc83aea85a08014a0d7d6400580800f25000ec4801e06a7e8003c08002e385cd7080122a32f4005a08006cd01a3e88002548fbc028008000710591b4802051196400600b2964002e08008330da2f88014080138b01e590801c5ef668008408068110006f0802c081447f002398800602dd7c0060080035f020f44803c02b19c00581e851402be6d7a18000c03a3b000a20811f8700042c801238d7c801e661f3ec032a80a70800ea080366b016b5480300805f270015cc801405c9a4002a05b7c8000cb07440003c0800fb52e5758800a3000003d2d9d4803c080c697005d6c801205fe68000208597d300002c801245601000f629fbdc001808003ad00a82c80d8083904d00004c8138090e2ff0000148082,
  0x800373072d488090081ccb10001d8844a1a7a0c00160908f55000018816a08027ef001174809a0804c990091808020080d3150024408066080b3f9002b5481ce080e5a3001088804208050830191cc801c08160090001ec801a08342df000418805e100006d032d6c80420800257021bb880060801ea1003f84802008e319500004c802e08000fb08001eb140d010002084e6df0000dc800408cb8150000248012080df2b0050708030080023316a0d0800c469fc8005a080042d0060848120081be2900012c80e608071f500ec6880520831067000054802a08011591c15e085180802d7101d0508064080193305e0f8801e1959e4003e0800257080042d00df71000411ca18006e080043f0d1104804202721800dc0843c990004b0804e4daeac0002086e4d1000050814e033a8c000e498c0800060e191c003006a6f4000c23ed24005e0803fad0003a880360804c33009d14801406cacc006a1f6a100014043b28000408001a527b160801a,
  0x37d748000608005ab0a29e480180801ead000ad4803e06bd70001c0eea88003e30c12404d2080406703f9d8800608000c505ae64800ec24d70004c274b18009013e9d80002229ebc000ac06a20001e080009d69e574805c0800e9b15e19480f008044f9000fbc8198080505301ba6c8288085dfc001e27ab7000040801105006dc8801e0801edd14e5e4801408001e7037e7c8070080175d009d74801808373870006e4800c080064108006fb0043bd004a0c189801ea0800061080015d03b82d006008000a70800139468715005448845400140800dfd03950c82c22888400078080006b093210804e0b3814007a01c340003487928800140561700012080042708006790046dd00040cc144001a08003df004330800a080025703816c80202624fc00ca0802d6500c8e8806204c03c001608003590064f8800608691d900003c8086080032b004ea080e27c11cc000c326fc400ce,
  0xd9f4400140828fc700079480463658f8007a90799c005808009070785dc804a0805a0d0029b0868a947eb40100045bac003008007db001d1c80300800e57001a7c8036081357f0001508030080093504f4d08006080089b3b5ddc800e08000a314388880a0b53c98001408001330a5040803008b784b0000a080ac080138b299328804e3d14cc00720800a810095288038077f38004e40e8b4004601a250009008012b90a107080200801181002dd0803a0a5087900000c8008080184d046c948046080002b08008dd06270102ba02a53c03d810c69400b2028c08000c01cc20008008002830073a0802a07d84c0064080018d24984c80060c5ef8001808004bd02149880380a7c4c900000880180809c7f0001e88198080238300de08803c028640005e080121d25e45c802c082da430000d48046d77960002a0800e170ba32480904b8274009005abac005c08008f501c4bc8016,
  0x32ef8007807cc980192083054b0001a4800c0e5d340132080008b051438816408072a3002960850414bad8003608067c1000df4802a69c2180046042ec40012080015107cf988014080010d0800119040581002808004094d385080080801d9f0fcda0801e08009d91bcd9480040d6014001a08026830132b880362c9c2c005405321c005e25b468004e0803b8103dc5c801e08009f509c90080140809bf900449880a0080028d018c18824e589db4000a6556f8005c0800175080025f00cd1100c4199ea800180800ad9008238800863f8a80070081b5c3000b2881b00800dc70ec59881fe20700c015c080275500131481860800191080024b07e9d90042506514002002141c00120800199080035b03e38100240eb13800220a6fd7d00000c801a1fa44000240834ad70001b880303c9e68007c080152b33d02080c867ec70001609b5a4016405b9b4008404b50c001c,
  0x6b6c400300814fe700041482ba080af3300bb58834c12bdf0003208012b300499c807e08002a500fb90805e2d7554000608000c544e968802062ab78001c080091d0c6390800c0819bfb0013f8801a049e2c003c0803fbf000b5c80820af608002019b0b8000c0a5d1000240803923004958800603f724001c08006d94f6e6c803c15f03c01341671dc0052202fe0011a312e940338ce878c000c08002dd3b75548058080d7210002dc80ce3e9308032a6c01f401020837f3d00008080343eb968003602fc0400246509040014080224f1253bc800a080b2ff0007c880ae0b8a340006c09fc0006204f5040028085252500009c8008082625d0010548012041f0800341ae5f00012080020b080060701077d002c08007453e453c809608000b510e95880700801c3d007f38804401d9000048080110500d6908004026c580078,
  0x801da7010ac4807a0801bef01586081360f9eac015e08d85e7000028805808016750049c8809008027af0067f8800c029610001a13b884003c19733c0096595a38001c04c500001808000c126fb5080443f11c8004e080460902947481782e73ac00961c94d0009e0800d8d01966480ac10fefc00080810f0d000134801040d07c00b4291414005408013810685d480500807b770046ac804208019150d944884060774b402660803ec9008cc0803008045ad002da0805275dcd4006c179ea400125022c0003208404ff00023c8004043344002a08026150afe008006080004f2ff3dc806c08010f10943ec803898e27c003608ddc0002e44a51c00503896d4005801b5c4006c01988400e6080040f00bf90820208008db0045b4800e0800ac1a6a9b0803608000bf154184803405e08c002c080a74500cbe4806a96f510005a,
  0x80029500a818807e080102502a33c8018080c71b00764480300800b5707f95c80440821a4b000244803c08000a308000e538ae3d001e2f3500001208005cf010304804c080f1370002dc801a046a5000461ce15c00c6249c180002131654002208229a3000cf0801a09f2d37000014804e08007730a6b20809a08034af0123fc823008021f500547c810c082acc70001a4800e0800655003ec8803cce9020001008000b5080040704c681005408017f5001ea8838008008ef3feeb880360b886d900000480e295fbc802640814d37000420800808005f301b2b08022aefe4c0032080036d00fb0880900801247020a98806608017bf12f494802214c088000608219f1000dd480620801db30007b880040807183015960800808002414cb530803c076a48001c03cba00018195f90003e563f2c0096059008013eb15efc007801b58c0222084ec490001a88016080094904743c80e602d0a000180b7190014e,
  0x80295d002ff4800e0cd148002e0822ae1000594802002af940054063d3c00060800061375938800a091355d00003c805c0800dfd00ae048088182a0c000e0aadd0003a10118400020801c8b01e9c8801208008e900a3fc8018080006502ffec80280809ded00033c8062080a91b002f50800630bf0c04c0080556300653480900800757d2b7cc805c03f9bc00905f4cbc003a45109801a00665480010046128000608000c5c154448012080107901ab388002080ea430041b4800c0809c5f00b68c803c0800977027c44808e0831d6500004880ce08002d701ca0c80480e61ec00160800a31939120805608000595f66e48004080061f079b0c802c027404000a0c6cc0001e081ceb900048c803e080033b08003fb007d79001c06b6d000180383a00078019ad0008008021dd0007308054080015b40326881e4080e63f00024083263077b4019846ac2c015601a1b80028,
  0x803dc90003a080b208000a737fd348030080044910deec80200802089000eec80280800977001f2c809e7e46d0009c026ca80006034724001c0207e4000c0800e1d002bd480f00ff47400de080061f0098a0820008001c1120e2085267c1d3c00061c6db8001ed0586400140e63440034080010d03d20c807a08044290003f880101cfd880066b2de140014cdd5ac0064080015b080016f01c14d00545729c4001a19dc50003001cdb0008801d3a000140802629008fa88042517a5c000408151c3000714801e081fa87000ab0800808000e5053120807608011ab001734801408c0ae5000064800c0804ded006fd480300803565000c44803c0580ac002a5597d80046080118d0d7f0480da0801723002648802808002e7005a78813808043a5008da884080df0c8027c08ac0000504af0600180034060002e08000ef080018d010f2d009692e7580012,
  0x8007db0106a4801a0294f8007808015bb001fa8801c0800581058b90844c03bd88014808002ab007e1880a408bef4300004080c4227bf8000808003a120c6988006080673700100c804008002cf019a7c803e732ee00018080c0ef0001708088080003d0800097050be1016ad5bd14006c3b6a64016885f55c000404bbdc001a0804e19000a7880340804bbb002f40802a080010d080010f04d2bd00180800313029e4480420800c410069d880263adb54001c0592a4000c73a3c400200801d4b0127fc800a080016f00af388054080001f08000c5130fe101dc0fcc08037808001eb0d475882bc31938000602bbcc0001a0809095002c3c803c1549f4002e0aac58006202e4ec00460544c8001e0829e750002ac800c60327c0020244dec000a08003d1016ec080244bcd68007a080083f0083cc80460800cc700241880ea05171400506bf524000a02e5300008,
  0x4bd2c001808016d9000a5c802a095fe5700003080680804c210022a080a2442c1c02761d0bf00210c284f00016634674001e08007bb7a55a8801408002d7080049300c80100cac4994402a810001d30643b480de1eade000360802cff008c54802208035dd0007508024080206500f228800e3fea640028080096b1cd66480063dc1700054080074b0047288048080007f03c468800e652b2c00460801645005b508066080065b095394801e08003590a11a881d608001bb080029500968d040608000490590108026080526d00643480180415c4001606a30800183de1c8005408000b308000d320f19100780801a170926a08042082f94b000054800c080035506cc3c802c08001150c17a4802e022a100032080094f008ad480e8084d19b00009c80d80803d1b00129c816e081085f0003f080560800cb968e3cc800c0804a8f025bdc802a2061f8000408028310011708084080327501e168802c0474d0001e1a5bac0004,
  0x80307100429c80260423b80006d90bbc0010085565b00009c8072080065b8c89388042af011c001e08003a1049d28800804853802f40800abd001a5084b4080050b08005ad0049c900020802665009eb481800801a69000a94803c2ba6d40064080060d0428648006120c480038080402b001dd8800c080e0f9000bb0806c080b79500660880528ae3940030080022d007b84801808085d30118a480120238e00042192d7400020802be70047188046080092300c684804804f2b4001e0802089135a8081820805d4101ac54809c15fc1c00100800c071f2624802c0805d310002ec808808000131dbe24802a357a0801a624ca1c02e20f5ae801fe08f1b3d00002c8178080013901407c802ad169880080171ec8000c091f00000a20af6c003e31c490001c02abe80002081c140034080015b0afdf48032080ce2f000c888076082ee5b00018c800870c114001c,
  0x8016d90009f880061dfca4002a080560b01ee0880480805d1300059880040640b0004a7eb30c006c08005db22432c80040804e91003774802609eef0002a0454040010080d727001464803208013bb0013d8800a080183b20b7dc80960f2058003e0c470b500000483c0cdb5ec007e080e7170003e0804622cecc0020080027700eb64800a7470c000140800377032e888016083597d0005c4804872e814002c08003711a81a485a004cbf4002a082a19100023080581974c0000c0813301001608800e089545b00002c8010027dbc002a0800e1d1878a8800c08000b308000c1024d81000e044aec00e28a37e000560881b570000dc80040802d070064a4801208000530800097035b090030080be8b000438800c080151701f05080bc080c1330079b8800a0800e27226d34802a02181000fc0800f07122e688054118ad000a208002a50111fc802608003df0480408004081023d0001f8800207886c0028,
  0x208170002c022c7800460800bf50117b480380804643001594800408000e31c614c801e080015d0800371036b890078031db800540e4e4001c808005270112508068051020006c0813153000208801c0803109053fd080320807759000ac480042627f40114081fbe50000e4805463411c0200086724f00002c80940801efd0120e481fa057368000ad7036400025b9fa000401c2c6000c81c397000be6bb3bc0026dbb45800885a3ee8002408004a92270d0800808039cd0018a080060803d9102392c80d20268f0000c080116903a318804e07f214009004d98400fa08007090239b880de67bedc00680230e400520805323004b78817a080013d360a1482a001bc9c00540804c4b0138b4836008006530159fc801e080097100306080060800be161f944803201c5d00006088e345000064802a0370d0006c080001308000717ea839003002f88800d8,
  0x81ad71000218800a0803dcf005ebc80080451cc01d40806e2900026c8094165dd400720800d2b0043b0804803dda001140e04480180080038b01ff98804a080be070014cc809609b368000a08011c50020c4807e0800d4f02dd3880da2a5a8c00820b0f70028a0874c8f00004c8016035490005608001af08001bb009a4d0004080023313b324809008167f900249c807401bee4003a0800a976e65808002080020901762c80d01c5744012808cc0e900001c805e01fdd00002081c5830008e48028080195b00aa94803808070c7002bac803c0802acd00db4c85e8023b0c005a0803367004730801c080dac9001248803008006a1002e0880847fa670005a29690400a4080346d071b84804c1bc2f4000c0800b2d00abfc803c08022e1000d7482721ed1480010088abe10000488024043800004e149fdc00680882c3700002c803c08e6d47000044800604c8700004102108000c,
  0x80a535002964801e0815835000900802c1cc318000a08009234286f4800c09c4a4001408c2b79000094809402b40400500813391000814816e0801e3d0096b080b40b6be5700000882dc080004f0480d0816c0812c71000f18801e0800869245034809c9c1e54002a0281700024213be8001e0e56bc009608000292ed040800203e47c007208006fd047c3880046b33d0001408001b100a5688090084d9cf000038804853163800180820d250007b8800c08b16050000508034066ac80026080064d021a3480d077724c003c0f2d9c0036080cf610008b8803c0a4e8000f208001b7054ab4804e0870543000100822814a1d0001008005bf0282308098080028d1cbe608390420d400006080d2590001cc80160804d8300b2c8801208002692965bc804a02575000220800fb5002c648006076500006c113aa800060800b1b013f5c800c080096b04bf3c80c653fc580038,
  0x45b5dc009a8b006800d2095c9d700002480ec080127d11524c80c0080179f032ddc801c0802beb000834800e0514e800100802b33000f78800e0c808400586b052c0026080029300a3c080160800959003114804204cfb0007e01e6e4007e0b2bd8005c27106004f6084866700032480260800ed1275fd88046080078d00f65480120800acf007908802c0810fd9004d6080660809f23001154804208008270a40b08052095451300000c8048057dbc000624f2700008080152b004480807808000711b6490806a08000a7023de4802c08000bf080022d091f9d002a02c51001da0800f25004ab4821a080157f00b17881700804553001c48801616ae5c00840803a6d00957c803c080050336b40c801408014bd00324480040800c890084b4803808017f502181482c2179d78026c08178df0000a080160833bd700005480380963ca900001c80180800b5703e2b4800a08005570035408012085fc9f00003c8014212adc001c,
  0x80d70900500080a00800da32b3a408068089ab003a02cb650003c08001bb08003b3019f990030081ad0700043880da4db0f4002a0800eb908c4b0805a0801471004b8c807605de7000560841dc100016480640840b400ec05f2e4003406c0e400440800469079e14803c08005bf1203f4805e08005770a2cc080080260f000a20784ac0046080041b0103e080aabb90ac009008365890007f4801808b88950000ac802a3ddf6800545f63c0019e0215cc0058080001f08003d710e99d0030080246b0011348018988e0c003816feec009a7b22200002b5a3bc00280807d53000d44807e080010d080024b1041910032080080f05918c80e801a7cc005014159c00c66530b002f2082003900024c80721d5fc801320810601000ccc801a110f30005412aeb8000402bda0003c081363f000978805a9ca95c001a48000029fc6a0c03a09f2ac0008,
  0x15869400241f8ce400420bb800000e0800f290b16dc809a2d8b50009808000ef080017508ae8100ac080602f0005b8801e080004f039c6c80f6142e00001a982dfc00780800a49017d4c8042080207d000988801601aba40014080fbc300092c8012080173302cce0806611c854002e217b48002c4f3e20004e04b3340030c35f5c00160f1158006c080f293000c60805408057b5001d28800808006f101191886040800a7500f96080122ca1bc007e5aa080001a80616400127e6fb8000408011a10599a08062080283f00d37c806608001a5071650802a2647ac0010080035501c76480122ad1880036025f8c0056080079f3e9ce081f008000e505850080060801c4b00a62c800e08071ad000bf8807c080181d000a208002019d5c0078b04a64001c0802c9f0069cc801e08005bf293688819a08156a90007ac80160800c5f003c78803021a218005c,
  0x93a1e000580804b1301d6d080020801d710056fc80222062f8007408827ef000040808204df4c00420806fbb0019c880b608083290011a4837008053ef004c7482d006d9a40032080036d01a19880284f9ff8002a360dd4002c080006d0255f48028080012502e71cc014080164510ea34808808002a163abfc801a01d0b0001e080ba61008fd480040c11dc00320803aa5004838801008ce38001208020ed0229ec82ae31bd2800881164a801080fbad8001208042e3001704801a08000493fc0108018080022308007cd0073c1003008002a132032080040800bb9a4fdd880266bfce4003c08034a5016cb4801609907800ec081437d002030800462503800260802b4f0b89b4800c0873589000194804c08060bf003a5c800e083756d0000b0801206bdec06be08018b3029370803e0802185002b0c802802259c0054080006508004d50a19f50038080069d133094802a0800089080009707a0c9003059e5e80076,
  0x6ae5580006080009501ca34802c05128c00180a2a54006a080158310f1708012080008b08000f102a63d001208089d1000438801807a83800a4080107900a67080460802519001c748048036aec004a0801df50095e08060080059953b0608058080178d0024f0800c080080f00223880540800e090441908018080195b000cc0800c08006a109b7a8811c08012370258b082b20800137080016f03284d004208140530014c88046294a8c0018080060d04b4bc8056080410903b9208040080014b19f1a0810a08121c1003bec84ae0486f0003808019510047c080361ac36c00ac08007bb0141cc8048031404002608006471244e0801e080629b0118dc802808002510ba504800c1541c40062080015d3a284880161567d4003c080012500e994810a080f88d00430081fe0806b8700964c801808001515f818c8010080127d0130d4800204f970001cc48eb8001a08007610058b4801e197c08009a083dc55000084801808854e10000248002,
  0x1156680002080a5a70003f48072080090501a8d080dc079ae8000e08040b7002ad480420ad15808560527dc009e0800f5b02f7b0803c0803b03005618800439cdb0001e0805c1d012d74805a082619d000c0080180811593003330803c02a1c8001412a6f0001e63ebcc000c080003b153b8c800a080801d0007f8803e080032b00d57480941237d4001208000e301a700803818bbd0001208003c7946acc8102080486d01e5c8801202bf1c017e382728000208022031154ec804e51137800780800be901a4c880400800427c75318801a08001190456648016079cc8006008090fd006d08800c13b000002637700c002a276fa0005408008415cfc08801e0b99d400c608090af005b70812c0800dff0033288532081db6f000204833e0819021000248801c0805fcf025f80805c04b568000c9460d0002444fea80012b2a0ec005208018351651208054,
  0x813ddb002dfc815e1d5e8002dc0800e6b001f188066088c95d00003482c808071cb0026c48014075074000408007b5078da4800e06bae00052080004f08000970660850032080460902dc888004082eb6d000090800e0805e390003bc803a0800065080092302328100b408031d504666880a4080275f01ea90801c044bc8002a2bf0bc000831c3ac00120802db500bb30800a080021d080044f0204cd001e07314000024c968400420806943009db8808206f0fc0038080161b000a4c854c08009a3004c54839c080642b024e2480f0080028d00802c8006462788000a055974000805050c00a008010392d2fac8018080023302424c80628620900034080013908002bd0110e9000206ea74004c0805aa10023dc8018080071f002ebc8042086edfd0001688036088f099000024803003eb2c000c0826b63000594803808000e50458e4801c0805a950082ec800c0c3384002a080402b0024008002080025701ed64809c340e040016,
  0x2bb50000c0802c230069c880044500f0008a0808f530012cc801e08000490a5600803e086ab070001ac802e080260f025b4880141b8f00004008009ad008580801801ff50004a02f36c008e08cb2004500800199008a00806808000d30191f0850808003fb0ba720803208008c30027c4803008018c10057148028080080505b524801a184dd8002808002410076f880140336a0003c0813a6900024880180b1248003608005a7008404800a0800fd101a4d8800608002cf010df4800c8244fc005a0806e330014a0805c0803865003b48800a08a4d0700006c80080823c950000dc80360a1f9b50000088036080016f00adcc800c08001cf01304c80c60800a13015118802a08181f700071c803a0800377008c4080202e0900005e0504cc000804d68c001603a24800960800595004884803c06b9640114085a26f0001a480203f1b2c004286cea8001e08cd1c00183984f40268,
  0xcf7200146080062b0077fc80220800cfb01fc5080200801ec500d57080760808acd00041480600807d1b008a24809e3bf098000a08016550cbc94809e08636e900002881aead7d5c00c8068a7400480831d400249f5324000a046080001e04d424000c0806997010af480680810a7100018481a4080bdd1001aec81e40800a6161d34c8068080095900b4c481860800e570120508070080448f00c0f0801808018771510e0800208020c3000d84800c0801af3001a8480341192bc00060803607029c7080840800cf700b6b8804e0cfbac009007268400960800ffb002d60801401a138000a0800577013df480ce024c98000a080069d02457c80442fbd5c0016b10e40000e0803f65001c9c8010120a5c0296085985b0001d8837808001f7080028d01349901b60802a0100e83480040314f4000c041fac002c080703900063480700267b4007828008c000c0800175080017f04c0450056,
  0x22b528035003ec48007208007cf183394803408018e50028ec8036080f079000510801e08031ed00267c800c08085fd0145148066052ef0006608013f9005934801405caa4001e080b9830005c08024ba2db800769ffb7c0086080038b080042500bf01004c021e2803f8080030500963880b20713ac00d208013911ef030800808061f1004ba08048186b3000c4080a18d000d3880660fba5400fc3dfa3401ec183e34001a01ea28002808021c1028cf8801e0800683d42434801e1833f000020800c6d7c38ec808408003551183e480120827e17000080800c08165bf001688802e05ce2c001808000493861e4800e2156c0000c0800ae50023c880cc06ae70007e01d114031608028d9007878819808000d3080033b08eb1900c0980e6800200800871127df8802a0e4bcc003002176c003c8803ac0076a75620000e157c1c001e080810d0009f880f4,
  0xdd9b800a808b3fef0000a8838a14700c00060b80f8066808027b3000c68800a7b0bac003c0802e57000dec8054083734b0000e4800e04118800100802c3502f5c8802001a8d80012080ea5f004d54801e080909d00c1d88036082689100016c800c457364002e08032cf022b7880aa10ab6c0016028f38000861a7380004051840001408091bd007528804e0824fd30000d4803408008db00e7848006080007f080008306fb59000e080232900295c80220800425007248802c08017e100b6f080460801c81000da480422dd2c000480801b470cb43080fe03ee9c0022080a29b00a2f080660800101080010d0560f5002c2c615c01120826fc3000e58833008013190806588018092658f000018800e0397640028730584004808118210006b4802c0d3f9c00180801edd00187c802e08031b10011b880140ad8700046080eaad000f548098080048b00562c806c07d83c00180803a7903119c80b2,
  0x8001bb012940800a080010708001f701e2050006440d600006087f63f00006c804e02e9380078982ba80042086ba9b0000e4805a67d79000cc0800ac164645882784cd7c801a4080002b08f600803c03cbf8002808009550083e8800608008530169a48008886534002208080ad003af88024080350900093080ce18d63c012c163b14012a0bf7d8003c13e2d0005a628f44004e080a27900708080120824b0f0000fc80200802ac50b219c8028080085f008d54803c93fb3400d2080017f7bd3b0809808003df009e80805a04d98c00160800757007e60801408003d701a3788046080fd550004d480381c48b40058080cbc300063c80060800d210041408030319860000201da5c00120bf5e8003008044d7000488801c08030a902c820802c941e78002e08719e7000024802c080092f6afcdc8042080078d00cc50801008128e30012908018037ec0002c0802bf9030a188070,
  0x817cdd0005088138885028010c023f10023c0860f80060100798000c08003fb03cc20801008054c50096c0801e08018fd000b4c801833566400484781940080126974006a10ce90003c0800bf5226db88066022d9400320800fd10897888030080199703a2388004bcaae0004e58c17c004e0806faf0018a8800604f2fc006e08004a30079c082e20853c400b4080146b03a18c80e8a0442400b0a6bb84021a0802659001f50803804cdc0001cd9c248003e089adc004008075910016ec805008009fd010ba4800a0b5b4801d0080012500f33881600806f5300c438801204b06c004e0801e0b0b96b880020a6c6c003a080002f0648c08008046b700022080b263000d2c805c084739f0002248054ac3bdc036608007519a0b4080041bc9d8002001cd48004608001eb4635cc80d812e3dc002c7332ac0012,
  0x951320003008030fb003bc0806608135fd001f548040080894d00090c803808013c300512c80f408000df76968c8176080031d0d13f0803c0801ab1001b6880062cd524001023240400b405a834000e080cff1002618801ea8967c0088080038b2605d4803012a8e40068080169f0a0cfc803ca6334c002a2278c0001c080c9970003a885a607b33c002044cf14002208173330003188056080062f009b14808e21ce7000060800c0b003864801a08019fd02abf0801c057c480014080a83b00a9d080c0114430001c08031c7000b588116753424001e3e5f300058080232702100081f470c3d80016080560f00236480b4147fe40062092cf8300004080400806a3d0020408014ac6ad8003a0803347000474800808006d95d202480d608040a9003a38806c019d700266080170f00377c804e08002ab05c2e8800a080028d835cec800c01c1340018080058f03dd04804a,
  0x80059f561bd4802808affcf0000b4801e226ed800cc0800925002c7081446142c802e80c9288006e0b632c00c60622f0000a0292d400780800a81bc5c8c8068714fa4003c080ec510004ac802e08014210789d8803c080001f3e8d7080122f631c002a200000740ec7880120e23440098080ed0700152c80280800eb7012f84801e08002650601f880500807a110002f880360887d2b00007c80ba034fa8000c080abc1001e8080120800c610210ac804e5032c0003cc5e2c800188e84b8006c0800053d7a64080a0080058f50eb00802c080a6cf001ca8803c080009708002d70d31b1006a08128a1002ea4800c0800c2f00b2bc801413dc440034034a7c00605e02cc001e08266d1000168801e2b6164001808006bb002784800e0802dd3015f70807808001f33a1b40804808008290041f080404bb07000c808ac57f000020820e09360c0228080187116c1ac813e0800eb90137b8808c,
  0x454c2000240c6e5801d4080008317a870805c080006d17937880b20f480c016e081764b00103880360802b310027548188080092f001f7c830c080023308005c900995d015c62a3940024085eb8900010c801e0dbdd800040801c4f003ae0800603ede4008601e218002209af18900000c801208498610001e0800c02bb78004e080273500666c805a02cf88007a0ea65c009c05b9e400ac088059700012c8020080597500dd14802e0fcc78004206b43c010279b63001f20884dc01d402b4f40392087485d000020803410000532319a8803826b358002804e8b800147340b000546da348000603b54c00220801b3b01d868800801dbb800100800a1f942948802008008535b0748801808011150750b880060243ec000a0d58b80140082bed3000118803c080166f0028a0811a0ae69400a008013f3028b6c8020d4c804009c,
  0x85c60b0002ac803c0802e0302937c802644467000d04ef330000e8a0d94000c73b29c00ae0803c5b048380802a3ad9140018063f2c0028033c6c003847827c0054080d4ab00011c821a08000a70ba2a082f008000711e3380822e0437540100083d09d000624804218bb200006081a53f00030c8002080151f0012108058041fa0003c08003f164174881920800f7f0b574c804208015c5013d40802a0823dfd00012c8014080275f000884807851fa7c002a080050b04a80080700800bdd6d3f20800608002390bef14804a08000ad08000f10a1c810024080122b0c28a8803008000b50523d8801017d708002608ae93700001c803008003f560818c809a08000710800355065179021c080b53f0017a0834e06075c003611917800140801445006730805a08028130192dc804221aa980030271ec8004208356f90005cc808808097510017ac8002360dc0002408018710f0088804208038d5008c44800a,
  0x2a128000a08fcac000c08076df00657c800e08005cb43dde0803a12c84c0056080153d091940800a08ac84005002ddf40028080240b072e94807e6486c000180aab50019411c9f8019808009a9921f58809a02991c00380800f290031c48154089434300003c83ea074f28001a080669500118c807802c35c001e0499e800280805f99015d988042080017f2e425c808004f334002a0802b97028930804063e010002408002a5020e988054080417b022e6080140800bb7382d788016c0293400540800b03003bdc8006495d68001401adb000ee19638c0230080085901001c810809328b900001c800c0800623586e94801222a758004208006f701423c8024022594006a10003fb04099881e204ae24003cbff344003a0b8b7801443748b0002608035c30004cc82260800ddb0087d88084082b87d0006f080900800259060c3080ae,
  0x800139017ac880309d3888008a07d2e4008208006071d5a1080365d207c007e081df8000207985c002a1e0590000452f7e8000c089a30007a080199700406480fa33004801aa08022bd0006b4829408012af0be8e480480804f8702eb6c803cadd504003e08001cd0b2be8800a0b8dac000c04134c0032080d3eb00078880280249d8001a3147dc0048086a0400282f02a400200801f0100088c80065088b8003c06a810001e0803edb0018ec80720805a4d0003b08022178884005c1e56a400a008013490012fc80c8229214043204e80002bc082e7690002e8817c0801ead000e9080460be29c0006080008306ac98800c080010700fa20804e0a0cbc0032080039706bda0805a0801237007b5c802a0800e7d00795880105561e8001e02412c000c080031d01aa54801e08008f90c4428803c0800b6f4c6cb08044,
  0x3c0bc003a71a018000c5cc9d0000808000fb08001e7011c01003a2b410c00140218a402520803a1f0169c0800a080b2810005048018080551b00186c803604845000440bbaa800820802c770021fc80a404d6bc007e0341c00120080071323900080dc373c6800aa08177e900041c801038d7ec000629e9380012080098589def480243ac9a40042a57968000c29f34000aa0306bc015a1680a8009c080074b278b80815008000590691e08014151738001e8005fc008412dc7c0034080280d05d93c804408003a1015a948030081236500067c80340811bdf001944801a0801b3701ad28807e1192cc00a601fa4001d4080144500aab880601ae608008c0800fef009bc082da0805a6702463c800e04b79000780800133032600801e080622100140c8070036e34003c6342b4008a0800191028ba88068d6d09802a0,
  0x802a9d023214801424948400a808da185000014800c23f29c002a080a9bb00022080ccbdb768008e08031db00e0c4817a7463b80050024788004c08072ef00060080080800665003cb08064093f780048080071300b86881a001bc8802160802303005d04801207611801743138200004080005315670880c208018d10023d4802a080099b00f5c080a808007273e81b08028080112d025aa08030080015b3528c0801208000df091c1480360804ac30005d080bc082171f000b6880300b18379000008805409434e500001080120800209014e4c803408007c304776c803203b8400010080065500bb2080ec08002bd09893880a02337a800183f0438002417e1d000e4bc94a800da0800c2500df0c82b008013c30ac77c81760c07780010137628001e08023f300081c80a209b3e8002c0800d3f0018508024081514500296880480576b8015caccc4001ce0805989006dcc8084,
  0x1f6a80004084bb5f0003008038080083303c4108022083eeb1000084806c085b5df0002dc800c08020ef02d72c80300d0c74003c1f56840066080011b2a5fb880120801ff31553ac80840802a0100060c80120801bef0064f8809608005110031bc802a5d1a2800360366fc000210bb480094080103d155d30800227d06c0036138a60000a0846a1d0000e4801ea8e4300030087d8090000908014491c38010c080148d0386d0805a0806b870042cc805015200c0018080d97300025480100800d2b6f74948084022014009c01be4c0018539c1c006002d4d4008c01cec4007c0bf0340008232ea4014a667bc8015408002093a05c083f05b60e0006e080100f4f0e1c801e1f1258002a080080f8627fc801e0800dd52c175880468ae97c008c08016ed008aac80121ab270005a080064700c794800408ccdc0044080279b0014148034,
  0x80096b0032f8837c08623e30001e08018080483103a1d080242d7d2800140808d0d00e24080182581f0004e0803275001cb4802a140ae0004608000f11128fc804e08028df09400880500800eb7001a08846c0800509002e8080060800137276d5c804808001c1019ac4801a0a616fb00001080ea087572b0000c4809c01bd34002408001df08006df0102950004080281301ad848068081533b0003c4802aa2697000463db81c000e2b41f8000408000d304fc80804e0aac9400fc09d97cb00000c825a607ac8013e7a0cd4002801cecc003c081954001209c810000808250b50001c0802e0808bbb000c0c803608001bb0dcb788018080089f002e38801a021a2401620802c810415308030080258d075a3080282a7ce00096080002f08001b1309595005a080001f215ac0806c08002d7008118805c08005ab002ad080d61800011766bcc811c0848c0500037c83c006118c008408068450003ac800a080031d0a13108014,
  0x111288000cc7eb10005a08000d3011cc480029d3af800ca08091510001bc852430f4e402c40800bfb0669dc80060e60f8000a6cc7a4000e080024b030b688064091cb00018063de000a20adba400060803e23001770804a08069f70039c48028085637d0000fc801a098698001e08009074db264801208053fb007d688042052b1c0012080197901a65080244931980016080062f46a67c806c0802c41001b24801e08018430b6fb8803214137c00701adf9c0068102664007624fd68000608002ef02265c802a08005510c424880200cdcb804f20805b1f0026e4802e08005d5009018804201b4a4001e080074b158bc8801805bcf8005a02d69c0036062508007ebb88f4001a0804945005488801222acec000c0806b9f000604800408011d1008b8c80c621faf8000603b76c0006080597b00f66080300801b6b03bf408074,
  0x805c29004bf4801808db66700002c80040809b9500810c8044172e4c002a55f088017255a7fc023a080028700a44080fc1a0f880014080024b058ba08004103b48003c080092393f720801a05665c001e08013ed0c54b0806c082ebd900006880be0802d7103d7c48026023e10000403d7580050023fa801540800bfb004140810a080d62d0008d480122133f8003c08001f7080041b010d510060080144d0012b080046739080006080f7d3005fc4806e0810133000260809018dcc00022113004001408019cf081ddc80a216243000d601b5340428085ef2100004481545b0efc0002041788001c0808885011eb080b4b2738800c001ea0800427a0b5c00260a25fd1000008813c08001b70420008014242d5800040212700014080010f02bd98805a0807217009c5c804808004fd3733048028080bcff0037148078080082703f3cc804408021a101876c800a,
  0x7962a8007e7eae9c0038080072700f92c804c08136e500012c80321fc1b000a20814719002fa480a80800049080076d05a49d019e7812e00004aa6f280002080191b005654801605fa1800380800de7003c8880100871a3d0000a8802c3c778000283c7650000c202b7800720803e810051b48114080650b002ea480fc0805afb0007ec80380809b6f00095c8010025efc065c3d3e04000a080aa350085c8800208329cb000364803c08027af04b1fc802808002c510f07480240801d3f046e2480083be01c0028080448f0015e4801e08001f30378d880ce0801b6b02e7a4803a35c0b8002a080258d00129c803c08009fd002ebc80080800b8900ab648006ce6f50012c08036590011c880240800a6700155081008a471000aa08001e708003d101912d00520815d25000a08805075caa80042129d54008208072a300e550804208004cf01182c831e080019908002e700f63100485ac900007ec3fa8c002c,
  0x800095036d80800886de30000401edf800606facc800981b9ab8002208055b100216c806c08001c1036b4c80200d4d74006a08000fbb2eaf880660800b9904c77c8026080028d7ae270803a0c48cc00180800c95002994803817e39c016c21a7c400aa080d77b0082d082560cddac00080d0aa400ae0823fc9000f08805a449e6c002804e1d4015e0800ce30a7318817a0800f7f01a37481624ead20001e87e764000a080bfe10027f080780800a61022b60803c0809e470005e881320807d39000384801407466c003638a8900046b0f244001208002dd013200804e0801607117d44801208049b50015c0802c23e2c80058389988003208004eb0524a480760801357068928800222f6dc0046080002508003730ca0f9003e4031bc00280804fbb02cfac80742930fc0658095ff400c801f6b40006157e28003c08dbdff0000208004,
  0x7a6ecc0048081f8ef000e9c803a09f8100084088e2170000788002026a14002e0815b1d000e58809608001b12163fc80ce14fd8001c00806a8701470080d234da540152080065524b19883ac02d1e0002a024b04006c080046300684c80300801ac900b2ec801a080a8d7006820804201b224003a098f8800fe080e521000284800608048470168e080a208006f718b26c80360966939000010807e080993d00283c80825b2390004e0800ae7005814800e080db1d000e6880461d10cc000608002a11045208018080385706c510801e0b0b74006208025cf004c90801c0800a6fa43178803e0f3a34003013849c009a080fa0d002988803c08000a3017fd0803c01e6d801dc0800d69003c8081d83d03b0006202945c002e080018d021e70800808109570000e0800a34475403985467fc0034bfd2940044080006d08001e702260d000c0801d350840ec803acf43200030,
  0x13f5f4002e0800b8d5778a8803c08000d3ba9f00826c0b583800ee557a0c00d808005090a938c802c0801541004544800408009f50236dc801208004190e521880362e7cac015c6ea6fc00c008000c504961480320ac93000120801f0f006f148012079bf8005407bfa0001008000ad0e4c00800804f7f0018c021748003a0801727038c4c81b6080f01f005d4880260851ee700014c80e2099828008608009c74bc7648004062f1c00420d19d0002c0801d09000ab88012082bf4b000c1c80481fd4940148c9e334005c08059bd000e8480ac080143b198b048062080bb3d0097a08070da820002160800a7f00d5e480c2080018d221650802446bf38007e1fd75c000a080002f3cbc8880187a58a8003203988400c00804fcf01fd2480900817455001a8c8010082d6f10003848012080004908005930a9981007806a4d000060800133017e148008080057716337c8060,
  0x80310908b330801e082c5cf00008c8030460d4400280ceeec000e01fac8002416b0a000400800a1f1e25e0817408324370000a8808a08a7ced000024805c3f650c0130080141b07283480541b492c001e080305b0728b88014144b8000120993a4000c08001cd080055d008a2d006682cb38004032eb48002c0802c23067ee0803008001af0170c0800c080c1cd000368804e08005a7040c04805406184c0078081af69000274832408001330592ac83160cca80002a080138b000fb4803c0805d95001464800c01de2c000c08009e3002a84802c136eac0018080332b00315480120820f570011f88036080edfb00356c80b208010c1082ba8808408010f3051300807e080051100369c815e020fa800dc08005f300d890809e0c261b50000048036080657d01d048800a08011ef002a2480066ebc38002a0800265014424806808000710800223020cbd000a62211000a40231280060080118104a8d8805a,
  0x8003290121008006028384000a028320003cab4488001e0ea36c000c080009508002cf04d125005608fab8000677694400300801acf0200148096080004908000b303dd310006080011552776483c6081c4bd000718804e080029300dfe48136082bced0003308206080842500175c80347cccec00020801073004e88800a080227302c7fc8008080392300118c80240804db30083b480060802afb004fc0804658515c00060802327002328801e0690b4002a17332800b6086c19d00002c80e2103d58009e080079f016eec814e080010d5e39b081c40800d810bad78800408000df08004d5037381000e9db43c004201f8a0001656ebcc00e632174803a6080121d0084fc80180805363000dec801e0277500036080307d00ae6c80023c0a400088080072706441080c00800dbd0cb1908024b76ca8001a080025100b444806408003cb02f30480ea08001b70fcf78805a1a6064005c080016f170bc4801e,
  0x7e1030000a08007c300cf6c8014b2109c0034075e3400b60800305012b80801c4c5f48017c08001cd012590803008007db0201708016ae70d400024783c000040801091004ba8803e2df154037001d484043801a16c003e080030191ed90800c0812f35000308801c0800f670f52e08042a8398400244d379c000e0800a9f001aa8801659d15c0152080152900497880360809a25004ce4801c08003591179fc800e081e6fd000268800608033fd0005b4801208004cd004798802a080199700853480461ee538003208017a5001c3480a231d23000281cd460005c31f3b8003008003fd033d78808408005bf27b980808a0f5e1c00a60e12a003ba206c94002008716c02620800d3f03358882e8235ba8000c080040900384080082cb85000040ae1080042082a2cf0001ec800e08a3dd50000688006080035900f68c806608009c70bb0308018,
  0x808365000618800c216c0000420872ac006e6790a00036080039708003a901270d00160801c990726d8800e0817407002924800c0837ce5000064801c080385f00a83c80602e33ec01021c51c8009e080e0f3000a3c84fe08000d3080018d02bea100040800b150251b8801a0e319400240c077c002e08002ef3186c080302692e0005c0667880004080006b10c86081a408003fd093948822a586fac004cd9b5f4000e0826167000d10809c0b3d1fb0000088006087428d000064801c0800c4100912c801e080076d6fa3088050047db8000a0219fc0038578d7c00d20810e89004ed0800608019fd0206d4808e0800305044dd8808a080002b080006b7f4a55009eb09878002e062e5c01040800623068414803a08077a7000480806c080005904639882b40800e95080e4082a6080026b17f78c80d2a46b90007816de60011a20248c00160801aad15d20080187040d0000608002e30116dc801a,
  0x8006ad137da08012563ccc013010ff8c0248088c0210000ac802a01be180022042924006e0836cad00062880be9f912c00ec01d63c01300d85c40032080016708630080060523dc002a08d2685000020815605777c028e080bb430003b8803c0800b89005ae0800a3d2144001e095f4fd00003080720800d0f02327480060802635007aa080541b6e280006131ebc002a0801b2302d348801208008bd001ca480360800a130016988014080024b08003470186e1011a08336ef0008b4801c02a84c01a608050350002d8801c12ad70000608023590021548066081f2ef0008e8805008e37803180805c050008f8808e0867db1000024800ed856f0009a0828d8d00008480081340d4001c18587400540802b6f00825c8012080004f080013d0c7f39021e025d540088080f00100368481940bb66400f6022568001604ee1c000c479acc00c07daef40006,
  0xbc163c0014081a6090003348018087fac003002bedc001c090393300003c808a0800e870f8c40835608000e50754b48052c961b0001404ff48010e0800fad00110c82163fba8001f6080038f5c94b4802a0800c6d18dd408042a4b5540018080029308002f901844500960b7ae0009c08008695243b8800628151400780fbd0c000e0869f17000070800c081dc350002f8800c08b0acd00002080820800199080035f01173d003ea9a2600042024f0400480216ac001608043a9000de080080802353050f30805208010a34322948006a99020016801b3f000901240b0005008038dd003a10817a08002dd01e04c80840800a134c0d2c82b623e36800780800049080049308b2a9000c08002bd00e2e0802008692750002208184057468001e08225b90001a4808a0811461000cd8802c06ec5000640de6780096083d54002a08001c1212628803208005ad00568c800404af1c000e,
  0x80063d009828807406be100040080855d0081f0806e08078bf00874480fac780c00248a4a4d000780802f4d002840810e26653c0046732b2800440802c2f003c50801204cfb4002202b878000c080069d1febd080140802113028fe8807c04b39000ae08072c70046bc801a08008239300a080340802d4d0037c880020d63dc000c0805f35029c2c80225c88d800e6080035f0392cc804007e00c0182095f7800ac0814db50000f0824808066e300206083c408006d3002e3880f6092fd7300002480500806b9300145c800a081800d000558806e083b00f0002cc800a0800a390295f8801a08499930000dc8016b210580060080f5030003d880020801aab0d39dc8072b957c0008a080037105b6fc803c05971c00280e835c000c081156f0004a480e6080011501e08080100655e0002008ad521000020801eb84dec002a0809de7004a30803c080188f00c9f8801e085b1b30001e4804c,
  0x325e0001202f01c00aa0800ffb34faa880a08a41e8001208009f737b9fc801abbd99000100fe970005c080574700bdb8800a0805111003ce480b408a13b3000024805632fdd00016080015d012264806604e43800420cbde40038041044000608001f70a7c388414084ca7b000070802840f4a00038084018f00037080280803631000960827e1343840060264eb400a8033a4c00c608007e1026b88803408000890421e0803808002dd017450802201a73c000c08003470119648030080f82d00228c802408023ef02b80c807a08185ff000118807c080025104110080060802267030e1c804e0cdc9800241895d000f6080008b27f54c80a851ea2400064a8ae8014a080023b24fe04809009c426d00000c805a0803c170098a08176080046901c5ec802a06d2a0002e08002ef96cf6c81b802312c008e96013800140800097080026b0c6191002e080ac3900ce64801e,
  0x8021411587b4804a080303b0120d08066080092f007fe4802808000b51dc34c808401a214006cd72e54002a056880004e08000a308000e90d69d5002001a6d40034080163d0038c4804a0209980024081112b001060802e0808eb1006054807a4d9750001c0abc48003209a724d00001480ea080010f77f8a0826a0800137019fc48192083b9f90003b8803a08008f94b29dc800c080024100878480060f0ff0009810fb20005a0800f67001b2c82b81a78b400cc03813400b23ce4c00050080971500316080760831cb10000e4804808000b308000ef145f8d001e0199380044080050301e920804c24e1d80012080049d012b1c806c021e1c0050330694003404a25c003cb86aac002a02cf28004a2e46b4000405bca4010ea82f400002101f8c03660803103048e3081c8080063d02882080905d40c000460801a4d02502c80540801b7f00540c8036,
  0x437e54000a0800277043a28801a08021b3001274802808b914000e08132f1001d78800a08000830d422c800608599dd00004880141fce4000ee080550702b3d48236080357d00c6888078082d995000098806a258f24006208389d50003d08028080035f004b60801e08009d96ca5e48006080cff7000af8801e09e13c001a0a2f195000008810208045130003bc8006080020b011b888064080048b00687080484e1b0000360800e8708e53c8072c32130000e0804ee900031c800a191e80000cb2c4e80038038888000408044ab000f30807ea8d89c007253d7b000420801e01003e94802008005270ac0ac8028080050900a92c8084b6073c002458193400ae05aab00018b44320000c08007d30f250880541d982000c24a34ac05920adc88015e080089b0022ac80040827019000c9c8024080124100183c806e0593f0006c080a421001f78802e080b16500018c809c,
  0xbf74f80014080246b026e3080b880814000a405e8e8003609748c500001c800a3398280062026804001608008bd6e83f88050080016700fae8801c0bd150001408001070193e8805acd0384008a08071fb00d9c084b40806b41000a6880c0080e61d000eb880120846f9300035480120801ee302e590801e072b64000e209168007808001bb08001cd00a869038a0800a8b450a24807c78a28400180800e8f044ae4800e08f090000a7875b400560801025001250804080ab70008a080d177001c5c80300854523000174803c2642dc002c0803ec50052dc80820803a6300b538803008019ed000f78800e098b4c00460801b59002fa0811cb315180036487dfc010004d96400a44d8da400fa08056e7001980825a164ddc016256ee280174080e6e30006e08082ae4c1400127e6c78007a08000494ce17c80360800b11153d288082158094002c,
  0x39c358005a2985ec019e050558011208062d7016014801802526c00120800043080008b06ff91006608007e107b66c80bc08244e7000064805408173a7000cec83240a564401f80804e05000cd48070081731b0012e480260803bb7015a608016080021d0eb77c80120800f59027c30806c08004a9018858800810a0a8000a83013c001e03efe8000208000e30800139018075009a3a84e00062284d74003a08001a5080024b03ed79009e08058a9000394801601d880006c572e08003c0950d0005a97b6240086080064102b03080707c4af0011602efc4001c0800557058764801404e304004e080023b0090c880400800d13375fd8800c3a4eb0060e079eec00d003a1dc01380c9b4c0072080010700fe4080320803ec3009064800604567000240804549000de8801208002f50fba8c8036080f42b002258801008032b7003018802a02763c001e08001f707c5d88078,
  0x144f74001605ba1000f213f75c02e83ef9ec00ba08122ab002ea880240acee0009ab9187c0042432d080072a8ab6c00080881cb500004c801c085ab0f00003c805c085295700003480160c73c8015c02fe2000c82853b0004c082f7ef0004f8807408016b50063708130080655f001fb081100800d870022108012081d66b00079c800c080004303974cc01c01c3d4002a0805803003e58804a0800f4f01cb14804c1b7a4c00f20582b8011e0359f4021c03167400de4cc548000e0806e9f00083c805a08003c702ec18803aa1bb6c0014080ea6d000394826807394400020802ce1004fd880041fca40001a0803d750402a481420801b0500346880a2084df51000114803208017cb002de08022080022d080028700f09d011001b1fc006c08002a1043e5c8006080204700cd88800a076ecc00c8080204d0062cc80e2756cf000320801d3505f884805a,
  0x8110e100153c800c9e54ac0012080089b8b437080504fbad0000a03c0cc010a08092c30014a8800404bc6000060800265006bdc802a397ec0004408020ab0025d880840801ecb00d61080fa0849e2500012c800c08053e9004b84801ad4ef30001008070270002708018a3542000560807bfd0004b48046080077315bc58801e0800d870020c480440800fa101475c800608003b902a8a881120801a7d01b174817c0384bc001e1bab40000a0800d1f07b06c80ba080bd9d005ec8811a08006b900558c80a88c80ec0264081684300021c83b40800f25002acc802a080de4d002fd080144dd0c8000a030b4c00440800e9b0029848006045e60000608009890ee00c801808008210021dc805e08108ad001548803c08001b7394230805c1df8a8001c080004708001b104e181001a08006850060348012081e7570000f8803a080017f029964800808006110055e4802404eac4002451115c004808005fb09942480e4,
  0xa05a800032801c94002e0d98c00072222ffc00482c40fc00081be32c001e5000002c631c0c060c86240004c080080f04f8a8808002286801b0080475d001bf880dc0807faf00cb70803e29a1b400125130b00034be05a800600814be10028388002080195b0567ac801202ebe00168080050909979081e4080041b02c6b8827c5b28d000960801dc50343d4809ca043dc00560800115d6d800802808350990000f080021abe3400125ec928011202eefc00241f0d4c000854589c003c2ad5a4003c0800d6942e98c80363866f0006a080258d0deda48086080011b029cf08082056d0c004e08003b303633080a8080281b000a2080562265ac001e383f18003c217880022c04c9c8014c0806e330002f080060ccfc630000048018baab5c0006086449f00006880d271a77c0066025f5803d6,
  0x4c548002071cca800ae0800ec300121c82e21e9868018477cf40015e08101c900080c8046552378003605ecec001208008a500619880020805003000c4c8082194b20000e95188c002e08004eb1e6d08807408013bb0a708080c011720000300810409003b60802a080026b02ab3c80a00802fc300051c815208001a308004e100d9a90004080017f08a120806c6e602800b60801c33000e5480821255380018d3d298012608000c5019dc48192080125f07849880f608004071fc8cc81ec0801181013f14803e0806fbf000278802402e270005208002e30800313027a15006e0827f2b0000d0802a0804b250137bc80240800c6109bb54803c08521400a00807d45016134800e08014b7056200806a1c311c006e084b6a3000050804e1f1e3c003c030c04017e41ba40037e0941ac0008af1fec000c0800b93004e14809c08036f7003944800c0bad99900000480280802f2703c3cc807e,
  0x22849c0034080191b00102c802c080061faecb2c8018080795d00149c80060800185009b9880360913e4001001c6a4008a08000ad015dc880480803c01032e9880080824d31000598800a02945400121494c000c60800df301e804800e5b61d8001e08005037ab9dc806408001c90464f480ec080044f5f2a84873608024df001470802404684800300c4e48001414530000720809cd90001b48006080074b22da10800c0802777012958805a02f6fc007c4af1240036133fe0002008000c50800175045921000c08589c7000038803c399f10004c08ba21d000018800e05fe54002a08001f300c5788072088894001613db9800080bdab800640d7ca0004808012d1002490806c08001a500c6d8803c0800ad900cb40803e0bfd4c00221cc98001a43461b80024080021d579db08002080991f000184805808006d900297c800c0ed414006e0af0ef30000088010,
  0x4cfc2c0060023cac0158080531d00214480422ce82803a8087f453000118808e52b4a4001e0864673000060800608004bd080069d0045550024081a47900069c804e304b90002a0800199017724804acf02a8000cc2b690001819c78001800806a67003580800a08000c5016b24802408002330aeef480080891f6300001c80520800a3d13ebd080ae083859700009c808c080e90b00257c818075375400d80802225050e6481ec080b9890040c483180800449008f3c807621a908000ca53540002408025f700100880682dea2800100a990800964a472c000608001e709753080420a125c00262b58000004082fa05000138800c08072550007e0806c080008301b048803814df380018052d38000c04ff700382062184006e0803ed701a2d0800608014a1004004801619dfe800861ab004029a10e57801ea102d2c004e4f97e800aa,
  0x205d40042080064d004218801410001850253a08012bd630400fc08001e708003010224d501f20c04a0025e08010a3004ea4802e08000a32beaf88018081b5510000a880060811fb30016bc800e0803463007ff08006123eb40016080016f08001fd01e5b9002629212400160800373045480815609d3ed900000c80e40805e2702b88480ce022810000a28000035b3b6c803673053000b00808641003af080a008005ab99a590803808cfc8f000020803c0802c6900ba28838e11b46400540800ec3001ddc804a03d6700030080044900e51080540803a5b000e18806a0800359005e74801808004e108a9cc8042080136707e1808020474ac0000c0801f490036f8802208000fb09668480060801a510041e88006080025f00d5fc806c0201e4002002a4f4003c1fc87c00ee080049d0463e08266160d5400160509e8008008006fd0049b8803c08004d50b20f080e8080005308000fb17ee6100360820aa90001bc8024bfa1140018,
  0x800f430bc8088074080009708000f11f9dc10004094f52b0000188032106f0c002e07f96800621e245c00a2454cf00058080022d08003cb0207c1004808000b517df9082060802b690179ec81cc08011d1075dbc8018d16a6c0002080f07900227880060800d8d0d8a54802a080228700974880beb0121c003208000a708001850e655900be0800869005ed4818c02292c007ec7b76800140c1ae0004008005c9004da080482136300090080095904221080e60800dbd1de7bc8024080004710a89c804e0805bd502c480826808007cf4aefb08210991890000202e00c002e082763b0000f0806208b49a700004c80463fdaa00014080d9330001a8802408032ed0013f080240800aed02fa58803c4f9070000c09ceae500000880280b5bd8005a0800c0b003aa480e406ab6c02d8082e95b0003ec80d64af370001a0801fbb0008b480068fe0100042084fe2300008c80e405840c00401ca31c000c,
  0x332b68000eb47b6400840216640006087848007808187070004d8801c0800355014490812e0800821009e0c80ee080076100ea48803e04fd6c00d608077f900bf10804e08001eb01116c800216b9b000301a539000fc08017b30b666882740802a5509d230843e3ca554000c080979300e4fc80621f8568002408004c705cc50802411fbe800ca08023f9001f14800208001750a33f0800408004b10477188066196a04008a080031302edb880de0805083001b6c800808000bf08001c90164bd007e0801ee3071b40804008001d3268ec0807a02c54c000a08006fd0064c8800822b9280046083086900011482820bddf80054507090002c080067904cb38805a0801df904e7948006080116303a5f8801e134d8c002868cba400120801ec7002c588050b7a9b800120800a9f3ac8ac803c080050b06c37c801608027b900174080d26c14dc015201b6e8017a108ddc002e,
  0x8002c50064b080d2229d64005405e2fc0122080048179678080340800c0b9b8fc8848608003ad0065dc8258152cac00066ea63000508c59f000160801247014b2c801408008f5015734800c080052900ac3c80100a200c004a165910002e0f9fe4005c08002dd043d8c805830ce34005c0802abb065e6480cc4082cc0058029e74005608001cd00932080060a20c400ea080220f0d8ac080480806ef301a3b080b208105730018cc819a1ac1c801681391180186024bfc00a2153b78000a080020b080041b01746d004408039af0122cc80222a31080006080490d008c9480060948000008085f54f000110808e0800f5300432c8044042a1c001e9ae5f0003c08008830130e880608158d800c408003b300c63084c208a7d4008a08002570800281016ff9002c1b35e000040800f4f1aacd8800c99f0c000b638bbec002a08113bd000680807c,
  0x29c94018255bfe00016d2342c001a080037700d6c0800408009ef38de588048080197901bca880f80801d6902e328804620f1cc0060087d90500002480f002ab7c000e437810002810000b301b2a0801a080a76b0041d480060800821695ba08012aff11400062125900016080118d002094806808007c900730c801e08098cf000188801e520034008a08000a704b12880b208008ef016c7482be04c0c8005608586b1000134803608008a50020f08094ae8d7800a80802f8030808007e15455488190382b78002412c3c0013a19b3640004ab9f84000e01f4d80006081bd3f00057480a67472d0000e08025310fab1c804808025ab00f71c8018080119b0cd3648024080ff5b00049c8004098c26f00000c802cb783a4002808010791113e480482b34dc000c3728f4006208001b1080028d05ff5100e40800b293aeb78809c080359900047080286ec3400018,
  0x9fb3804000800f2500a6f8809e08009a30208b4802a08a367f000058800a22e5040012089f81b0000f0800810e5200048080064d00ccb0805827af20006e047d8c0018080364d00254c801c359bd4008c0743ec000a1a4ff00018080cbdd000180800608e353700003c807807704c002a080103d31431081160808e79000f14800c021b84003a080034725591881b808030910005c881600804e9500496880a208008339a64348014110e84002e50e38000c00800137013e00801a064e5c00c008003a1213ff481ea08003773759d8804e17e1f4004208017f30055688014096011500001080e210bfe4000208017cb078958808a0800f4d00a0b4821a01bea0000e080f859004c0c8006080dcf90002488010aa2cc8000e0800883010d6c8084080060d02220480460800d870039a8836608e74c0080080006b2e1dd4801e08027ef0050e0801e096a50f00002c814e08001eb2883d88192,
  0x817ce70003a88318080063d9bf838806c0808c53003f90802008001671b8b308010080018d039b70800e080003508001d32c5d55000a08004cf599760801a0802f4504c964801801de0400244ced84000c0fe0d400489c3b0c00060801d71001900808408263030001a880301e1d38001817d988000a0807063008934800e3e943800542ef3d000424cd8ac00520803b9b0007f880020d76ec000a04b57000083f23c0002a081843f002564802408032e9001b14802803111c012e01cf480324033a3002740f3eb8006e58912c01d205bf08022a2cd06400120e1b90001209469400342ce494001e028758002008079ff000e68802408029ab09728080280bc730000c08006d91af658803c08002e303a3e0801208035e7022af4807a08001c901e6b8801c08010c136a5f08036426bf4000c64ee7c0006080001d08000b3c518410044,
  0x80002b0e9f5c801e0800fd9001b08803a08004cf4e16ec800e08009a90023088028080d991003ca8801a10af6c004c38118c00b00800fb500166c801c31cf44002c4e463c00fad59228017a08001cd173e8c804a0822c370007908010080003d080028310e2d100080223c00034080091d023d48802c0809c2300b780802403a59800040800455025ef080300804eaf001c5082ae35a74c03ae08da5db0000288028414b28006e082e7400b80800af115aefc805a08011a50ec268808605066c000c08000471b32e4804e080010f0242688016080008906f1bc8030b677d4000603ff900044342928009610f574001263431800127f1a7c000a08002a503e820800e5b37740030d0b25400580729cc00500273340034080071f00326480780800ab51891ec80900d34ac000608005a700d11080a250d5dc0060080028179d36481742965440516,
  0xc5bf1c00be1ab038000c080016100b2e080a8080eec1004ef080202ee6d0007c01c6c800de5ea8bc003c08001eb00c60c808a8ef47006f85e6060001201acd400301661fc000c,
]

theorem S0 : RSFrame.seg 52065185000000 52065185997662 0x410400000110500114000114100000414410014410104105041041110445451454554450554405051055551051451455410110455550454454454511515555050151551455515555554554550454514551551555555455551550401555455451555551455451555455415451555555515451454555451551555451551555451515555555411455555555555551451455555455555445051455415551551455455555551555555555455551451455451455455555554551451511555455555451051555555555451551451511515555551451554455555551555555555555451151555551455555551455455455501551551451555555555555451455455555555555451551551554455441551555555554454555551551415555451551451555455551451415555551551551551551455555551451455551455551555451551515551551455554455551555415555451551455515515451551555455555555515555555555555555555555555555555455455555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065184991808 0x0 D0 7608 = true := by decide +kernel

theorem F : RSFrame.finOK 52065185000000 52065186000000 52065185997662 0x410400000110500114000114100000414410014410104105041041110445451454554450554405051055551051451455410110455550454454454511515555050151551455515555554554550454514551551555555455551550401555455451555551455451555455415451555555515451454555451551555451551555451515555555411455555555555551451455555455555445051455415551551455455555551555555555455551451455451455455555554551451511555455555451051555555555451551451511515555551451554455555551555555555555451151555551455555551455455455501551551451555555555555451455455555555555451551551554455441551555555554454555551551415555451551451555455551451415555551551551551551455555551451455551455551555451551515551551455554455551555415555451551455515515451551555455555555515555555555555555555555555555555455455555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065185 * 1000000 ≤ n → n < 52065186 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065185000000 52065184991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065185 <= b) (hhi : b < 52065186) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065185 52065186 RSData.cov b hb hlo hhi
