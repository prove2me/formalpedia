-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065176
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:36:18.9735+00:00
-- url     : https://prove2.me/submissions/059905fa-e6bb-4690-a4e4-b17b8c19e6ff

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065176. Every even n in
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
  0x24d9800180806989000318807e20d54c00a40802bf300837480168e3cf8002009fc88000608009ef056084809a44a9480134080008ba4060080520331ec00c60800ad9001770803e080023308007130094250012080564b00203080be2fd5dc001e080bcb900025880361d6994002c086f25f00005c801e0edb6800060b468c00baa207d8046808006cd003fc8807221ca9c002e08191ad000768805a0866fa90000cc800c615abc01220800be110353881380800d2b086d88800c5be490007259cc8c0006053ea0010e080c2c000403a38c0014080c115007c3c800a080002b107400800c08006470d36f8803c080038f2d02d080500800b11004c90805a080163300a8ac80220800b9304cff88006080004f0b4a148018867a8c00b402d02400083033a4000a0801369002250800c0800a5740b468801e0c12240024047f7c00842e2b34153a,
  0x87b745000054801a0a6e5b3000008805443ee90001e080006d02179c823a289c0000caccd0440188080222b08d704800a0800a813a70b8802a053c0400e40813199000114848e08131e3000610800608017330126a4802e080e593000258807808005a703964880120802047032a24800c0800977003264800e08043f9018220803a08004690792e48002080254f01820880040800b650b35e0801a0800ed509094c80ae25ca5000d60800833077c94803e0a1a81100000880120cea6400480806539003dfc80060ace68004e08001fd01030c8040080380502f7fc804e100001312b01082a20800e5d0038148004080006d05487c80200807d6300033480a82bef7c004244231000060401b400280800acf02eb6c8174072f540002080188500e668807c08000b30a9890838a080004708000ad08d7150080152524002a71d008006025190800900803001008fd880060b83940082080013d02e8d8800e4d6254000a,
  0x8000430a12d0807008139f10004b084b8046ba0008e0544d4006e0800b470030e88004080186700f6608018237390005c12fbd80012030e2402f4027ea4001808002690081bc8006048130005e08002ab11265c809c683d6c001208009490051d880f8080001112b12880220842bc50000cc801a0800607003110803a08008e1c5694c80501724e4011a08b268000a080009508000a797acad003c084812100012c81080807c810153e48018463c5c0014029ccc002208007090639308008365ba000185266f0005808242ef00024080300833e150001e08384080673100fca8806e080f53500097482bc080062f0b57ac80f214c0e0001c04e408000806c17800040800655013c50803e0ba413700000480062c5358001e080023b021aac8012042118001608227fb0000b4808008269270005cc804c5cf244004403143c006a0800f6b005808800615330c0018,
  0x83d36700006c811c09427db00001c805e080020ba8576080c608056ad002db4800c087d5f9000084807801f224003208024af0cb67880820fba2401700a2617b000014807803839c0082019f50005c080049d09b048806008051c1001b38800402f5500030046d70000808003d103cc2080100cb4000062080c881008a4c810608140dd0003308038080028d1d3e4082a6080067f58da8c83ba0800c25129400815608296c00060806b0f00a7a880280800599d0da18803c080044500438080144584b800280c83e800d208000bf097374800e0804dc9008a28805e01e4bc000608007b55b21808008181fd0000a080181300b31c802602f350003a08004a9005c34801e20c16000183172b0002a0817573000804807e080006508001c1243ba1002c08000f108002bd0128d9002e08012410a6c5c805408c4e400420a4100004a99e4bc00d00e700c0042080582b014478807e0800607002574800e,
  0x8002ef210604807008005d10142ec804a50284000600800d79014200808a080009502c0bc80100803fcd00098480140804ed10003ec8070161ebc00440f9194000a080055d009f7880060800dfd78cd2c806e28d2400030080033508004c1004b2100a2080263f00810480420825c3900057880902d8bb8007c08000c11ff20080ce080080f01aabc8100093b3a900003c8548080035b0a47d4804e0610a8000c0900cff000020803402800800240800425006450802a02da5c003e270d60002408001a31498a88028081fcc100007880543230a0007208000f104f3d4802a08000bf08000ef01cae9008406e9a0000629d29400180800611019734800608014cb1ed6f8803e080164504153c8094080059f0eb23c801461a80c004608005ab01e480802008006d301ff4080820802c0904c02c8026082899f0007108010088d70001a03d324000404023c004a08002cf08002ef01cf0100a2a7a094008a0800445042b98806a,
  0x26814009602aa3800508f5ee8008801a3b8002c346e1000061a565400d6080336b000948808c4fc46001fc01f60800300800d2d19ff9880f608e7f8500005480f808002830546948034080012508001d3014395008c01c84c015008f3540096020c6000580556b000203ecfb0009008007f7007bd0805a08006d920048c80040807e2f00ee748090083263f00063c80f2096e87700001080dc08007c9008538807e0800f4d01154480660b1db0001a080363b0067f480360800df300d270812a08081df0057e4800e08f6800010095e20003c08030b90028c8804a1f07cc003608003b351ac88801001ea3800ba080b8a50040ec802c67c0c404489ef5d400a8080151f000bac80ae18000111080c0802608021b5002f6c8004b1087c00260802ddf00086080120702ec004ea9462000840806217003bd8816c080125310e480800e08005ad258c7c8018,
  0xb355ac00606c25fc00040958837000024807a0809241001ea080300802ba504f4008024537518002e0800e09013a4c807a02d6e8003a080067922356c826605346800d208001e702665c80ae101d3800183a2088000a0842f2f0003548012080013700ce408072082ddf90003b4804e084aa4f000240804403e9180016080044337b65480f0098f8c900000c80840800251014de480740871de90000dc814402131c000608005297c09e8800a0801f4b001464806c021d8c009008001c910cf8c802009f67c00b804a97c002c26fdac018c08013d5001f6c80220d3398005a0d4d54007e16fc6800560806c550002ec81083867bc0174080043f0cf6ac80460f94980314146d7001ec0812ddf000208800a098b5c002a08003134633b080060801b4700104480060468a80012080006d08007cf0341c5006608c10fd00001880b00801343000d488022080088305484c8030,
  0x8582fb0000908080080021d00da5080a008116fb0015f080740263380306025514002a080bb3d005198800a08048b90225e480120806efb000e708042080009728e9e4802432abac0018026bd40006080004f40fd2880140d3e4001361b1cd4003608022e1057a9880360f5bbc001e08003df0537c080924beadc024607b25001445503a8003c08009f500d450817a08005950c035c808a0800065868198808e08004270052d4801e08001af09ab308024064338000e080763d000284801c08000df082bcc801e080010f1b92e8807208d53dd000024808655ef680024038ba0002e0803bb9005514802a286cb00042081503500126c80541cf91402d608059ed0012d8827c0953a000bc0807507004688806c102a7001482b9a400006099d67700000c80300805e39013fa4808a0800ac109f240802608018d700156480660b1aa8005a2adc94003008159130006d4803c,
  0x8fd018015c08015371965f080024fd954000c0810ca300172c802a0802ce3001d00800a08024b5007ca4803c0880d0b000024801a2f224000ca081254b0002dc8066080125f0494a0804a0800c5f1fd1ec800a086cc250000d8805c0800305072380801e0611fc0028bfd45c00f8028e64017879b294024c080a6510014c480b408003471990bc806229f450001201d0bc00460800f4710fda0805005e3000042259984002408002a508f2dc808a08008f5001f6080220800db7012dd48008080023302254c83f414187c00ba08444d1000390801a0802b970036348022080015108002b301e7c9001e080163d00422480ec08003fb527414801803922c001801b3f4002a0457f0000408008bf0b767880325fa7dc0028080046906047480840800b0300f6cc8008056c74005a019e28000a69c534000e081ad17000268804c0b5560006e032dbc0028046b6c0042,
  0x8084ef000bb08070135cf0002408000650254b8818608000ef01253480b60939b350000108196080e9ef00108c80020804ed701d560803a0800c7301f31480a40801fff00bbf482c20887ceb000060823a08df5a9000024804808002f90ae6b4800e08007ed08e840801004c0e0002601e01c006608053b9000398801203ba5c003c08cd6400b80800e7502132480f204a3480004d7391000360801cb5036954801408023d500079c80960d8e90017a08001f300d0848030080bc03000a248016080006d0a8390803c0826db9000258817a080125300539481b80824feb000acc800c08002230541dc803008005bf03784c8042659b48009608030b900050c80cc0dbd240016080013300e8f8804408015050194808054080023902351880840806a37004b70800a13fdc400060800b23003930802a065b14004e080001f0800035635c4103e601d9cc018a0806a4b00c3608038080346d001790802405eec80064080064100b0a0809c,
  0x1a62200090080015d080022d067e01000603c57c006c0abd29700000c80060aa4300036256b3c00140802f4d000944803a083295f00007880260800cb318767c80820999780036080d4b1000c9c80120345a80084080030525d760800c1c86d80080080031d0216b8806a080a0f300cc3c801a246700001008007550eb320800c080abc100b778801e0339fc00e40801ecb000a8c800208061c70014c080705f4d20014630cf14067208028310b56d0803408014710358f880120800061080022d04c98d002ab8aaf00050777290008208000e508001393a7d55003e08036bb000f10801c080341b007308805001c358003a08004a900a1f480180f3b1c00600800fb32e818c800c08b54950000248030080131900549c803208001cd0886a880120814c65002e0c8004080fc29000714802608003cb01dce0800a3c8fac00022cf548003c03cc500088080009d0800167055bc1003e08005271bdc6c800c08017f30328f4801e,
  0x80144d000dd0807008001c1cb877080a8080240b00d38080f0081cbfd0004e081323b6b5c001e080037726be008032080011502b8d48042033428004e06c35c012408b034b0000b484b2080026b00f3b0801c081b01100034880186f136800380802cef0993b880180b4583300000880120bdcd4006c08c5e930000148018082eebb00007c80120800511003b78802a5f4914000a084f24100003080081f66000058080230b006f9080140800b9b1491288070089c59b000048817008001a50344688112243f840042080004f08001c90396c1006208001fd06286c802e4849e00006080e4eb001d4c802a0258c000027d885c0078080128f21b3fc8028080042d003c54802614533000660801633002d1c80b208004550ece808006023f0400b6242e58006c064070004808000f1051220807007adc0003803f2b0038a084a7410001348300085b5350000748078038654000c01f1d4000a,
  0x803059012fe8804808000e908001510249690046080092f0032c4806e1d594000280800ed1004c50807804800003bc0520b801380471f800dc080157d05e560801408000e3346a48807c080022308003cb013a41004208018eb00f47480540804e9b0012b4800e1324a8005e08055b10005c480080c1b4c004e08005d5012650800422c8180062080a1c500114480360800bcf0bedf880540f301000520800f0d3ec6dc804808c2fed00005480b40a7fc4d00000c80060806f61001fc8807a0800287251bc480123f2110002a16b8cc002a080276d023fa880d00d360800a407d420014e080267b0006fc80f01417a401da08008831aac9080da03910c006c244f0400660716380070081da1900085881523ed1cc003c080037700490c801c5ed82c006808003fdac2124802408000d30b33748034080a8b5001c5c806208df50d000020802208001f3139884801e0801f670fc2a0807e196e54019a,
  0x611f000120800b230364fc801c080130719074c80b408001d30c792c800c15999c003c08004c1072bdc8012080890b00727880240802527000750801e081048900039c8014080064d01bc04802e08003050395d080120808785008394802a080163d05d4f880a80f676800c2023a4c00300800955002d148016080349d00046880780803daf00490882e408207df00008080426351340028080222100186c802c080095900437c803a0800257080062b00fd210032d4bd5400229887b800740800029bad8d081061b04740192080019162c8e08086b166ac0060080047f7dbc6480180800a31829abc805a08001b7010ab080a2080067f02e1bc80640802141000b0480260800aab096bf880106a1598000e083bc4004c0811d0d0026dc80180804627000534808c08003df2219e480640a72a2b00000c805008174a900016c802a080011b0f35c080a008f700012c08000a7080027705d8b9013a232c040024052f9400460800a7b0108608014,
  0x8003cb073d84805e0800359b50128819a08010f10969f480220d3d40000601f13400122f6f1000246b9b68002c080d1e3001150806a716b44010e080003b170280801a081351d00043c809a4ba18801b21d2a8c00160800a610ec2388014080595d0002e0802401ad88004e0801c99017d64802a081ab9f000118816805d63802f80800e5d001068801e51a5cc0072222fd8003808464e90000c8802808c4f87000078800e10000476a1744801c066bc4003810bb14018c0800ffb2c387c80dc46eb940018687b34002a0801ead130a10805a36c93c00260ad8d001000bda500042080006b163e9c8018d0da3c001e08008f91dd480804a08000830800185020d2d007c0804c010047dc815e1b22d80048023918004201f6e4000403600c00ea08001c905f568803809c4c8f00000882f4760b100004080035f00c6a880c8080207d00717880e4,
  0x8002410138c4807e08d287b00006881248cea100020084de790003508222146e7c0006acd5c0005e0f4d64000c0803e0900666c80e00e58d40144036ff401920804031002f80809623a33400040269c4001a0803b1103b21880040e6d90001808017f50181e08018080e377000210801e08027770046bc809c0779f4000620aab0004a3e533400ac0802bf301b954808a0801fd3005430801a01ae1c000a4fb04800360801e4900294c800e08001910174e0851408005b3005598800244d244001803e44c002808096ef00018c801a037e800058080cf4d001650803e0805f330003f480401ae704001e08005c9016f988078095dc5b000018808c038990010e1f4704024a618060001408000b3511f188010081ec0b0004388036084da1f00006c801a2494d800360819b1700119c8010377cc4004a02027800c408001910800679014731006e,
  0x80862f00025c8006676628001201f9e4001808092c5000694801e0809ba1000da8800c0288e000185db2f0002a028c94004808009ad0c17a480120803a7901b418809608140d10003d48028751d7c004a080c3d3002f9880280800139022938836270eacc03ca080013d08001e700e971004808019ed00be20801e080307100048c801408007c9003134800c08050030037f4804e26ac08004808008c32db908808a0805fe3000314811a04f0f0001c0800b7b004c9880060fe6ac0038088ed3f000044800608167d7000410802a3191fc0024080068300d8bc80066fde58006408022e5000c00800e08000c108001f7021c0500221000011cdd0a080660800755b68e54803c4af2140038ab87f40012080ab730080c880a203be84009a0266d00006080057714d78c80780800ce5267474801806939c0074080062b0089bc805e019980003c0800e35002f28819e08006ad01e84c80140267440108,
  0x8003fb009c60805c31b098009c0806d3f0014f080282e13a0005a0800fad002544802a0801931020f8880b60804d330003f480f6080044300a000801c08029690420788066969f9c006608026ad0bc1f080ce08002bd00af548088080269f0ef1fc80260800ddb004258828c0d8660013e18357c006c08003c7011e2c805008000e901b544801c88abec002c081e26300007c802a08031db01b538803632716400781fed9c00646e5734021c08002f5005dcc806e08008f94e943080160e2914004a08064a301067080465e143c0024a318bc001416600c00185bac54001e07ff48000a08381890002ac800e080023b0800329009ba900243098b00280c1b390033c08008bf02074880080806e33000208803c34f850000426dd0800180801607007578800c0800cb5932a6080bc02df880064088cba5000060810e1326fc002a080045d970590800803af600006,
  0x85f567000058805e080134500e7fc80020800a39059498800c06e390001c1d7108002c080293f0060808012080d4150003f4800a0801d2100df3880660269040012658668001208029870894cc801412af0c0052080c18d000798861a025dec00360812a73002f68802408010f33c05808010080014b080029300b5e10014389c080030a51dc8002802a408001e0801c8b01479c80065f9f40003008072430148e0804e06471c001e0801a6b02758880080893f800520e793c01ca08011273530c080a00800257bcc88080e60810645000b14806605b388001c305fd0000208fe7430000148028213f54002608009f701ee50802a0800455110d8c808a0800e27002978818a08001a3008d9c83780800ce305c5bc802616cce8002e07460400182c61fc002c080d015001444803c0801525037c3c804e08000a3062b60803002ff0000b40801105006f08801808047dd0006c88064,
  0x80038f009918801e08001a502b014809636be80005a23c69400500ffa9c009029509c053e0867c2b0001508012062ae4006208083b900741880840807e73000b20811408074e701391880400800a9303d668805a1cca94000c08263e100027c803803500c007c094288500000c8008080894500061c802e284508002a0800125080044502e735000e080003b080007107be1900a60ab9b4001226aa0800241b5730001e14fdcc00745a481c00344bffe400620fbc20001c08001e703b77880200803dcf00f89880640801ff300186080140950ba5000028805e0753fc005a080353301be2880ba0800119249924802003f6d4001201b0d000820803c290004ec80aa08003fd042428827402ed70027808009a9355c00801e23cc240028055f14002c0be6c29000004807e0800b5d2757e082bec1060c0028080006d1b41ac80060f7f38007e24e5d40032,
  0x80014b01ef50803a0803b110176dc802a080146f04594880a2035db4005c2c2334000a081c01900169880b00800c2f00e3088054080353b00049080728196d4002e01fd70006828dc2000180811a5f0003b0800c3981e8000a10194c000e080f2f90001788052080043f10cc8c801481e96c001608013df0072f0808cbebe680024080031301859080540803d430019488012042874002a0813531000130804221e1bc002407ee44007808011d100efa485c801f9d4002450aa140030080195109c5c4809006e79c002608ec90b000050801210d11c00180800d4f3389a4800a053808002a08021a10056c4800e08aa46d00005880180829c290009c8806408013eb20a3c080026f2414004e0e17a000308677c000d22d148c0082a75d2800bc080073705f1208052080392504464c80020806c2b003c38801208004ff854ef4804e426dd80028,
  0x802803018770800673f54c0004080103d0600e4816e0804ac3039d20803206478c001003147c00740a25e4003a57d800000e11a20c003c08005c9004b7480124bb42805040801d690205c082f80cf4b00006103e84000801aca4000c0800c5f0ca9cc8004090a83100002480120800529004d10803c01a77800ce080543b01aa148018080da5d0069a4804608889a9000120803c16d628002a1cacac0036219678001404f1c0000a083006d00027c803201b38800540800e210023e08088900f9000200800db761eef080287800000020038bc00016944934001e025fc80014cd7ed0009c0805cbf007378802a08002c500c2bc8028080442300062480a208001a303b430809228ac6c01ae10000250ca35084c247085c01265892c000140800649011ae880240807a0500ef50800409e0a01000018801a080013302a8cc80a2,
  0x6890c003a03ad880014311330000c080d5c70007588016b899ec00260800871085ca08012080621d0002ec801e902d800006334bbc00060f2468002208005cb1c458c80380800c07002f4480e49cb84c00d8087962d00004c805a08001a308005a70141290120080205f007c4880581a2ae8007a0cbdec00101a0c7c0066080033da7c9e880260800841b510cc800a027ca800200277180018ca5f98000a080055d062094800e088f28006a0822e310002f48096104ad8007e080003b0800047068ed50360080f35900195c80e0081073f0003ec812401f284030c2e190400122137f8006802e50800ac08016751d2830800e03c7dc00365f4398000cb123b000420843b730001048016555540003c08060bb017838802a08001c901a1fc80085dfd2400660801e1313f708802e07ba5c004a052a9800460803ec30023ac8026,
  0x8053470202fc801c080013702b5848026177c4000400800b8d01bcc0826011da00019809cfb4d000010800a08a21a900005480180804f2d003e7c80480804e85000354801a8c95880058022548000cd51b0000c80925900028029d60000e02749400100800b2300542480440dda44001e0808ce90003a0803408000831e5f2880300804bb3040ff8816a080033b300b9c828208060f501378080280800e87017310805ab97edc00240dae2c001a080179b002c00803a08204e900090c8002080007f026918801c06efd000300800c83004dd0806608007c900ca2c80b00967b4006a2f211000240800a81002b9880de08051070002c4809208055970025788004080096b00a2c0801a084bb2100019c801008003f50a0c2c806c08008db03f84c8066081737d0000a881280825aef000b18801e080464300053c805e1bee800150b2c6e0040e08103e1001b9c800208046b1005b40800c210b68004e,
  0x81f279000314807e0800bb7003c4080c408020ff0db588804e082b297000aec80f6080153d07b990805a0801b2f004b9c802c08004cd01d9ec800408006530091d4802408000b5145224802c08030e5002c84800a02f68800c06814f8010408020270009a0809a020424001434b1ac02e0080033704020c813205ece0002a0801d7101709480060b1000002c081423d0014a8802408017230062e0813808189290009b080360fdbf40042c36400005808000a701d31081da1425240134080007f080010f07fbad000c0bde1c900000480122224780058289cc8000686f0f400140745c400220829209000990800e08055b700034480a0080eac700086480200800581012104802e08025f70074b88018082413d000858801a9e77e400520265500066090d1e300002480680c44109000004800c080524b030b24805a080013d045538804e7480540100029484026c066d84005e0809631001ae8813a,
  0xdd88000200801e95002e4080460801d99000bf4805aa866000078080062f0087f0801211184c002003370c005802208c003e1d8a80001e080856f000334800c082b3250003bc80340801c45001ecc8036080025f00dc3880500804b77002098809c0801b9104f5808040080059f051c0082360815263002aec808a731380017e16d70c034e0803481062b38805c0aaf3000d0080223101eff08012080179b00233480540400a400080805a17001acc80480898fc500004c802e254f28000e092841d000044800a02cb0800442a82d00064080029304f8a880447621c0009606e324000461e3e400740801e010036048060080040700b704803c0800be92bb154801c16f8cc007408006a1144f1480c00d997c0192022ce8026448fa6000402968e0000c79a748004e0807385000264804801e744002c076c6c013e080024107c918c006,
  0x20574001a0800f170018408024164ea8001c08000e303ef4080300800f430032a080809fd22000420800a6300736c802e065b80000e08039fb006e5c80040315b400540f1b0c004e080074b0070f880f01722a8011c0809acf006a0080ee080397d007e8480da1f081001f83c6e80002e080039700bc34800e030c58000a02a80400060804bb50171d8804808233230000d8800808000c15be118801e02bfac005e08dadfd0000308038026b600028081f697000a508020028fd0003c9e50d80048142a6801320800065b4f8d4841419c19c003a0800acf002568806c01b3f0002a02e9a4002010af6c005e335a60005ab6e29c00180f01d400aa318d18005a080b99900265480580215ac0012080319f0152a0804808003b9080d90800c080051b891a388042a63b54001804542c00240d04c4001e,
  0x14e8d0002863876000440e516800040800d0003e049a8c0004080058f0065dc8054080002f190ee4800230a3a0007c08000fb08002e704171900200800101022858807c05f490002424fb580078080b3870016f8803c08461f30003c080260b76a4007073f3d40036081d8a90003a8801e0812d5100024c801a032bb80022080149901b5c4805a08029f302304080e40c5688031482cf3000220811d670002c480e406164400620800c3123348080dc080067f02212881201a20c801a00855b0d000188803c080354100101080c4340968001402b2a0005e0800713022bcc80266fa2380028080006b16a4a8801a3a4dc4002a04c540000c722be800a031e108018203f4240180a2979c002e08011ef42d36880ec251ab000b80800c61327cc0807a0800653007e04811208009a301f038803804f718028c080183500d6e08096,
  0x87841c02bc0800065080025926e4f500fe88e688000a0f71c4005a0800fd344cca0805a08000a73c00fc800608004090097e0800e7e9a6c00462d46f8001a0804133001784800c0812d0d002054806008129fb00031480100808c17002bbc801208007370a2d3880740800355007640803609ae740076214e1800140801a4d0669408040d27740000e08001c9008d948066b8b3e802f2111f24018e095f18026202220c00240c0b7c0032080075182172880360801c8b036b2c803a08000d308008590144d9006608008bf0026dc8104670dec000c08000fb0b4ac4813c03fd2c0062a64de000280801615012870800e0383bc002e080077304aec880420818cb90001d480fe0800d2d0134688042080d12d0022ac801018504c000c07eb7c0150046d04002cad123c04f60d0998002a9ef2bc0116080246b00a37880840748d0004208005ab00cc4c801e,
  0x4c98e0001608034c9000ce480e0525f8c006408091f3003bdc8042080144506f6a880863466fc00b2081fff300058881340800f95028730802808000c508001af01fa41007257defc003608006b97f65908006022554000e0830f1300009880a20a981c0022082e2710009c0811c080025f19c4d8810e1cddd4032e08c49b1000030807a0801cc900174480460c1530001a05788c001e081435d000320800c080004f080005906b48900520801f1b00b9048038080293f022fc4801c050184001e18000075b8000807a080fe9b0004c4829808115f100036c80ce0206c0004608007eb18018c80788ff304000e05e7d8007c063f30000c0802cdb0083b8804408003d7d6dbd0800605cbcc000608d3af300002880289ed798003c080275f00be50801408b365700002880820800067080009506372d0048051f9c001e0fa1280020042b18003a41d48c012e080f17b001a0881d205274c01f4,
  0xa6abc004e2c0af8003a15aa04004e52fcc8039008003f10a6248858a0800c83003454802809e816b00000c808c0704fc005e03162000125f98bc005419ec9c002608a2be700003880100948e77000018800c08000b50e6190800e08003cb0ff2a480187789c40004080c6f100063c801a080325901988880060809c7f00aa0c80100800821005ab480080800b930020b4801e0811d110007f0804608005653e039480240c45fc001eaf05c000086b28b0004208021e501a06c80480804e7900544c800c0b1b2c0028080058f10500c806e05cf6801000ad4d800b6080c12b00058c81a208017c92944f8813808001f700b388805c077780001e08000df05dac480a0d0182c003e30f51800780803bb70010a8801c08002d700dfe0838621ccac002808330850001bc8042042180008c0800277011878800a093391b00003c8044080013302be148088080017b05e89c800e,
  0x80745d0006c8800685918400040fbe440042088ea0b0000f0800c0990d8001a080baa100604c800408079070005048042080042704342880549e673000120800b890c7bb48012080085f006bb8803e3a64fc007237eec8008808000c50423d8802a88eb4c006608014a1196e48806e0807dbd00a634802e07ddc0003c08006c53d9ed882f608010790ad6b483880a1db9500000c81ac3d2764003603c448003601be44005a0800833002608805e094295500000c801208006410070f8802041cf98002a08124cf0002248046080462703c28880600800185095ad88008080397d0117b8804c081bb8100018080386365f00054202f580046097674002c08019ab00de04804c08000e9080031d0109ed00900800a811ff3bc807e0808461002130801e084068d00051c807208182890001b0802431f6f80006081075d0005dc800c080089f19f344800208012df0023c0804c03892800a20802813002d548020,
  0x8001b17f76708132337d1c010a0803bb90007a880906fdd78001808003b9265da8809608235f70000ac805a08004550044688168d12048002e308ea40012080f5c90002e8800c18e9a0006c18adb8027208002c505a92c80828607600006131fc4004a08025b10479c0804608015830068dc80200896cdd00008c80180eaa0c004057063c000612fd9800bc1a98400198080107b019af081200800bc300b87080480800445076ac0801c08001f776cb48809c0891759000030801e08012cd00168c8008080048b020944801208038ff01bee080360408d40004caa73c001e0800c250105f0800602955c0024080006708d1bc803008079d500048c80b6b58d30053401e9c8002e072a1400140802a2507aa7c80221399e000120806421006b1c805408018b901b2f4801408fb57b00002c802e04eb100048102f000042414e4c003601f8f000d4,
  0xcd53400040802b13000684806608002091ddd20807408018d92212a880dc080035900f78080c00800425007b00802423a7c801dc08004c1004d0080fa0806d99000bac8218080099b099cdc801c080018d2ed3c4800e0800ae5004fb8802e18a794002a245928010808002e70235688042090aec003c08000d301de5c80680801051003434801ca17a8c00420800aa9003540806e8ee9a40006080009d019dd8804e080037700496c80484e709c007e08001a327db70803608008f9004594813c0800017080001d09c23501d408001a302c8d4802c044bcc000a608148001a08014d518f47c805a0800de70a33d0837e16d9a4003a08004bd01f860804a0801f0d00073c805a230b78002e0807dfb004e0c8054afa43c0092080c6b90075d0819c08302dd000108801a080e6ef00092c800c345c74007030741c0006024f00003e03f8cc0064080046900bcac802a0801c09014238805a4eac440042,
  0x82eee5000958800c080068501ab3080580810dd1001f8080547eb47800600803d9700094882dc0800a21002b2083922b207c000602b9300028080396b0005a0802a3bbf7400201065ec00540800137080044f02879d005a08012fd3c8ad080240801d3f0049b8801c080015b1f5210801a0dd87c002408025930015ec801c08010a500faec803250fff8004c080094f05b14080860234440034095e74009228bba800720816df3000ea48094081ac2900009c801208031db003318811c080050b9641c0801208046a9018f2c8012080006746980880ac08004c7a36620812c08fdcc100001881ec2cef50000e082d515000124814e080ef95000b8882d22cecf4000a08003e517d4808006191cac005c080002b0b8904803408017f5061be4801229b29000ce6e6aac00d8080429100178c8060080036d0e30e48144080020b021b6c8004080f21b0059048020023b5400040c0c0c00180815340014,
  0xa14df400160801421003b2880360800551004a9480180800337026934802a1e835800300803b1101e498809636bcf40062080013359b3e88012081068d000584800a0801597000c00802c04c9580048080038f0e06f88004080428900b490803c08002b304f878812208006c509532c802e08002bd0429188360b403a8001e12c48c002008283df000064805e08015912160008056081d0110010f4801e0803d0d00ae8880661eb254002e33c810048c08017b9000c18804e0804c550167c4801408007b502542c80300319e4001608015111331e8801441dca0000c3b1d88001c08000b308001df1e3b11002c08002f50074c8804e0803dcf001e5c802a050df80094080011508007f701506100980800fd9001330806c0800269031f18801e05c7d4002ab36608004208007cf24647c8030039604000c09da037000014802a080122300587880484a5798004c02a030000e1f829c00dc08002950136ec813a,
  0xc0dc80054080004f304bf08026081dad700190c802e080af8b005388801a0805d19000ae4800408003010212c4806e0801af300d8b0809601c2bc00640802fab01a274800c0802ecd0128f48030080345500f9e4807ea533d800240800e7d6ee5608036080b5bb005ea48054080ce2f0013bc800e01cfd00354086bf1b000068801008000d303cac880680a4e780040730d580002080073701214c801c0807f4b000d7480840801693023a3c8414080293f04965c801a03e828002808001510405d881200805413002118800e07e574002874ddec002a18dc6800240800827001c2080023e5b4400060808c53005350802846e0c0004838cd90000c0809751006b88801e080d247003dbc806e08004bd00808080120810c8700053c80120c7d98003c080094d040dc08096c3e66c034e0b0a71d000008808808003476289c88080080028100a6e8812408003cb010c208054080089b00ad28824e0b3bcc015c,
  0x8001f7b995ec804e080036d5b88e8806008041650010c880422e57d4000208000a7018800800c4415f8001e2d943c009a08006d33e11c8802a0802ccf02ccf4802a0b5350001e0b0b14006e0394580006c5761c006608008bd03d5e0801608001cd1dd93c803e9d60780438080050958aca88012a2ab4c002e080b435000228803e080a5fb00044c801e080064708006c50032510022080016108001e7063b7d00180803d1b0152c4804208006d9998c288006080023900cb34803608000530424e08038a7acb000dc0803a2b027c188012328bcc001a08001d318cfa0800a077cac001e024cf001460800b15101a44801e080152901d948800a080116f018b6480180c2d5400ba0b26b0000ca70838006608002e701b90c80780805029008844803816664c019208072550026a880ba0804a81001f0c80ac080033bd1b97481e048060c004808070a50002ac8008080015102ecac80340864a1d0000cc804e,
  0xf93c00014419288000cc9af0000d60a0cd4004819341c000e02867800120c709330000048028082a95f00009c80b608016d300e72883e408014d5005500828808006a30a237080640861d63000198801408000fb029b00804c02b6980006080015b080022301d22d0048080253d019fd480b690ffa0001008000c108000e530a5c1001206519c004808003d1016a1c80802577dc012c084f5c70000748016c5d618002a0807ba1003abc8006995b98001821b5980032082d2c00340abe4e700000c80240803a030328d48036c26d78001a0f88040048080026902decc801e08036bb00d1c88042080091d184ccc801861e5fc00280800b47014a0c808c08d253b00002c802408003b302f234805480e754001008028ed00dcd480f0298f5c001e5ea67002a2071f24046008520c002608012af00dde0801c8714e8001a8d6d6c00640803ae100d5248024,
  0x85fe3f0000d8805c08d860001225fcac012c15c4ac0060b5a7bc005e19198800a213b8ac00540868deb00002480780813915002a24801465d07c007c0801e13001e9c81c40803341005a8c817e080429101ad78804232997c00380800949cf03a4806a0800115080011b0320a101080800f0d15ce7080b0b21ab0004602b76400de024d0800bc19267000be086d61f00003c80080800745009adc8072714ac000dc080202d0211f880140389e0007055bc00001a07763c00180c669f1000004801008000c10c6a5c800c08000710800115027e4d00200805a2f00032c80d808004cd59c644801c06789c006608007e1284f108404239b48021c080205f01bfb08010a31af0004401ca38008e3a1acc007408021c7003fd481b0819164001c0801a7d010b6c80c6085a593000060801a080045d048584800a3a87680018363b5800422fcc940012,
  0x25b840005a01f734001e03b1f0000208010f109463480100a750d700000c807a15132800480802ba90031a8803c0800593078df0807008006410e67f0804e080085100fe1c802408000b517eee480140803707000f04801608001e70897d880305b16280054152eb00044078cf800340803b45000660800c0808c8f002a788026053dec007031553403ba15e92804dc06533000120807cd5005834801e0b635000040801d870d0c08800e080a07900148480400800d1f0026c48006080010f2184608024084851d00004880080802add000728800c0800287061e70804cae067800720800dfd002e748122b672300196080065b120a5c80c00f3e7c00f808eb4e3000014804e088b75f00003880040800137080015d1c1911000c0809883003be8802c08023c902c54080460550a400140b816a900000480ba213fc8012a03372c00b038f1ac00040801fd300240c801a15e2d80028,
  0x80dea700295480a8300bb4002401aef4004008001911ca5ec819a0806689000580807008002d70d7fa0802c08007cd0dd6c8816c0800133080064701e27100e6094fc4003c682e34000a092ef8000c08003c799c000803e080549d00a91c807819f39401182b9524009e01a518025602e254002a080cea7001c98806c0808095009690800e3f6a94000a08001a5077be080b60912fcf000034801e55a018004208001cf00a154800413cac40018180000708000715f1d5d002a0800b8d07db688030080775d013b4880c84caee800e208003ad02d86482a80809a75000404806a080022305f910802608220670005bc804808cd5c00a0081a1e30016448108080c461001c44801208018fd0041408014071348003a08003e501881c80720750c00108080568300f570801e0805e8500f24c802c29572400600800f470113fc801608186d9002490802a21966c00060803b8905f7f080363802140012,
  0x8010a529be5480da09758003d00800565082fe0800e08058c70017748052080047f011b208078080018502355081560890a8500002481ca080179f04c27080ae0800e7100a53480400805a9d00231c805a0db8a000660800e09002bd4802a127d4000144d2d3800ee0800d2d33bf9480260801bd71a9350804c08017b3000be8801410111000309d28b0001e08012af0c242c800a080099bb5a880803c080103d043938818205692400ae14ff6800d0080020b08006830084a9004401d180029809fdb0021e080199700259c804e037808001208004c1cc598480287742dc0014c81cac00281a70fc000c0f015c005a08000a71cddc08012080d2890010a4801e01da600008c7be50003608003cb03ff04804c04014c001e0800595041d30802c170be8021a0800463231234823408002b3035bd4800805ac34005a95e4480094104550002a0538d40008,
  0x802ee70039dc80540802507000c5c817e0800e71006798806c1ecd8000ec04703801322696fc0016080069d6519a880080e54480064080010d2952c0801e0801e0b0610bc800e08000df029968807c080002b080025f175531001e06f204000208d74b9000050801e08c2de3000064805e1c102800080800da30e7fc88058045858000c086516d000060802a0272c4007e0800c5b0bb8f0804a0809c6700898c81180825033000f2480448f47e4025e0222280394087f6c30001208042080179504a40c8050626dbc01240deb1c005a0800a630179408032062ccc00a60805e27009db080d408035bf018ad8801c0800407004590800232fcbc001605268000207c5dc0004c75a878003c0800119043350801e082827d00021c801403c7e4007c86664c0026080125f006368804c0461700032080398300b8ac806a17b2d800080853a7d000188802a0802cb700daa48010,
  0x877020009208015cd00ba1c806c0edfac0060696b54002e080355100bad8802c0801a87223390805420b078001c08020b100a9b08002089905300002c8016080006504d9a080560807b170053fc801202d610007e0dd2cc00780800a130068e480460800647005c888012137d8401408c635c0160080b639001cec800808006df04c4cc827408059bd00be148350081d2cf00079c806a08012b5016a288008080128f003ce8801209357fd0000148012b10e50009a4fca1c002a0856cab0001f880260702d4006408024cd0cbcc48080080092b098bfc801e0800551011eb880280a85e800686666980088027d08004e08027ef00723c80f076ffec003e080041b059fb080a821b4a002c208086b7001ee481aa073578005c081e7b50000d0804802ed80006008009ad3a62408034bbf278003e0941e400287746cc001404db6400360d88c8007e,
  0x80a18d004f208266080295d032e84805e0fca98008408b227700009080620851e7500004483fa08000bf08000e3025b49009e0388640016082b5670002d080021584f40016080166f02c1c0803008004ff1fe8a0803c05b7b80098080006b04aa28803c068bc0007c080045d01108880ce09ef9c001c0801ac900849c80140cb254005a085bc800480cf3b802b66b44bc00420802225001d28801a080259f001acc80ac803484005c08009f50a1f3c800408023950082d48018ae53c4004e02d7800098080467b00035080880800c5f027b4082c60b27d4001008022911384ec8008080371b0070b480123bf56000e889aff00078112c2002220825ce10004a48002080006103b8a8806408005cf01d79080083fa88000060800f5b042b0c8012091bb4d0000108028085b00008a081fbe500056481ce1dd870022201e324001a8d7e98004c520bc00030,
  0x5a6810004e0806485007bb48036bb4a7800080e2a68000a081f5010014dc804e08026f5028428801e01d1cc0036080016f00e040806c0812e1b0005288084059fa00012080063d01011c8066080121f3f94b0806c876b58006608098bf0070ec8024080021d00ef348042080817f000c0080a4080bd710003f880460dac34011c0ca07c002a0802a6b0009e0812c0201f803e4080009501d38081ec3a4ba80006ae663400100800059131cac805608002d7af393080343f268800e40800ae52455e080320698fc001208006df04cb6880520696cc0066080052f006dc8806c080042523ca3080121145dc002404916400080cbf14001c080040f00e664804e03ac800068080bd0d001cf0801604788c000623fe3800720804e3d000dbc80185645040024087a83d00002480065d4ad0000202749c00600d60fc017e0a07d00018,
  0x81888d001e04803ab23818006e08030cb002a64872c38a05c002e454c98001a3eceac004608000ad041d4880c027460800320803e11022e748076080c211000708803208013690164a48046024978001803da5800260806b41002c2c8042078e48000402865000200801aad00bd70802808009070ebf80800608002770075e4806808021e503b6bc803c24d784002867db2c003608005d100495080ae0800925003c84801e080577d000e5880920b3594007e0226e8002e0801b471f23cc806608034f1000f9083260867b43000094802a0800371005d70805808003593264c0817c0d749803660803457006aac800408004eb68d8ac801208012470013b08012be2ccc0002036218002a17395400120800e4b00feb08058080038f14580080565d64cc004e01eb08003c022e40004647e584001a1dd28000280705f000780801c0900da408048,
  0x16cf4c006409888c002a080158302d060800285ec4400460806bbf0086d080145647b8004c9f4c500008080033b00904080363609640094037f8c0018080118300c48c80142e3c94004c080008908003a9034135005c0817a0b0004fc802a08deb0005a05c7ac00240808153000884802813cc5c026490071402a60366f000080803a67007c4080540ebb0800a60801843007d1c800208088430067e8803408006ad64f560805008334b1000340805a076e7c003c16ec44000c08010c907839480360800b890037708048080000b230000801e080025702b174804e075c2800960800035080004f08ff3d00066372d0001c080373f04ace8803c080bc8f000840809c09a0a1f000018800e8ef714000c01c8c400240801079011954801c368ed4002a08004b15037008002080101f0128fc807e32de00008e0806b2300da34802008010bb0018bc800a081c0510003f0807a,
  0x80155f03986480180bec5c00cc66b7cc00360804bbb000c0080200805b67026440804c08001cd08002a500fac9001408006df010900803008014332560608018081e3ad0009d08076334e9c0030080eb630001d483a2d3e3600006080a24d003c5480264dd358000c6181f00024020968004601d844015e08002832ad5a0803021e98000ca080042d0d0f5c82669a292001c2080130702d07c80360820f5f0000708052080296900a9ec80441d9554005e01d1d800080814521000118801202b9ac004cbda914003c0806d730062c480c208024410d29808010085995d0002a0802c0864207000098801808033c1014db88064080013d0c9e1081ca3f9b0c0022639ee800800801d750135b88010080009d06f3788036080166d011964803008005c900387c800e080a7ab000790825c5c989805a00a243800060a443c001a753fc8000c0547600006082ee250000d4800c,
  0x80017f04644c80500831c5d000064801624faf8005009e288006609188eb00002c8024b2ecc40244080017b014c9480ae08007db02c640841408033eb00cf1881f8080215900181880560abf5c0054080e1cb00076480944c6a94008a080035b08004b100d579000e08098dd00bb548052080e78900238880080aadf8002a14084c000a08070ab002a6080187bc1b0000c0801a7b0037c8802c0886cc9000040801e2e86bc00542656dc000c0804e0b02b3f480043cd11c00081623ec00420842b0500005881802ebfc80150cc552800a20800aed00530c82d008022bd01345c802883c4e4001202739000600800be90039f080440800cbb23a44882804f5888000808207fd0002a880be080024103ad0480545c094c002c08024a100326c8070080370701cd048036080438d036ff08024080114516d2088012083034100011480020802f8105fe6080d6358fbc003c3712a40024,
  0x80060d0288ac8594150f440052080071f082a28805a4c962c002008e57c00100349bc001e080064d0074288014080155f0031308054082fb3d000148801618f39c001a08004ff2bec8880460810c4b0039e480cc0800dd5019854809201d9200064080a0f3000348802608008230569d48004a47804000c02f48400a8b39a6c00320325b80030090d2e7000028801c0800ec31402e0808c92d95800163a580401e0088554003008000c10f9c2485dc0eaedc0042080062b0a0740801e088e345000084802c01b514001003defc000e6315100024080a7930002688030510f980006080052f0bafec8022081ae27000108808c08087c70018e08024080a00d0054e8806a0aaabb300000c8012034c200006198c6c006e0811ce30017d8802806d878000ea359c4000c02cadc004208005b302a490801202e2c4001808005c91b995c801c,
  0x80999b001af8802a8d827c0016080da3f0077288002b25c0400420602c0005408031a900cc588064026670003c294ee8003c08001076b7c60802608007c345b5e4806a080042d017c40822a0802a5500169c828018354c004208021af00b058804a5703a400480803e0f003f74801e080038b004ca8802408007e1021ac080780800043057cb080300806ff1001b508004ca84f800260800515004ed4802a782a3800660802173000a54808203910800060809a55003084803c06bdb400a808045c70052a480b00800751008bf4814474e8c400b408029f300073c8010bb2a8c005a0d4700001e37f47c000608001c930a368805a0748ec001e080006108003050374890014023aa0003acdd5ec000c0800829001e3c805408002e3005d54801237d02800b00800b3f0a596880ca080393d02d99c806289c710002a079e64009401adfc00b60800cc7005488805a,
  0x80ef18003c033850029e09716400060800ae70a462880e40800161011100807a03945400040801cc900116480440800eed008f6c80de08101870023c080546794f8003408077b9013dd080e608015f700526c8016200001143b37880240bbc50005a0801fe70e10fc80c80800e6b0356cc811a817ce8012c74d2e0002a06e46400e8080d4f50038dc804e08143c90034e080082eccf000d60809df10047ac801808000c101bb4c800e083198002e42a9440002052af8005a019ba400a00806dc300297c803e622fa8001e0807603003c5c825e080024b00de10809c40f828001c036360000608002932aa62c80485f5dac001208002d71ef2a0800e09965c00101265ac001e792b2800241556a000d8845670003c08133c700016881ec073c200218080d261000df080b808277c1000180813e45630c002c0c6d340072,
  0x800d130016a080dc080065b0068b8800c29c1300072080013d078f84805408009f70328bc800627d7280020081c9f700110880045b5990000608012b90cbfac80020800119026fe0800a082c9470000cc8048080113900c204803694ecf0003c8059c8004a08091f3001a6c800608000a703d7f880780801733002de88040080051144f98880120800493003f848044075d4c00ea19643800b20800dfd25d2bc802a148b900066026db4001e080332f00613880e008013ff028c2880a616ddb4027e0801a03001840808a0803b7b009ca4800c0805cf9002974801c080036d00f474800c0897bd7000084804808000535f4684802c1050340052446178004a08002a500d7fc800a1e31500266080c01900943c80640f18540018088168f000024806208ab27700002880a808019a9184fd8800a1c52f4000608000c11963c88012080013d4eacd4805c5a2af40004080008b8c334c80200801a2108f1748036,
  0x483074000c0203b40022080035b047c1080260369f4002a080337f002e10805401a0c8006008040f90085a8801808011fb006368806a0816e8300009c80263dafc8000a3723fc0050080137b2b75e48012079900001e080db3b0002e480940800047080004f0c642d0042921a38016208e023f00002482ee08001cd046d5882b8080ed8b003f78804a0802135102e5c802a025760001e08000594a93cc803a2bb45000d8080f805001ec080140803335005b88803608026b30ce18c8010081c4510009548042082508700115880026e7e3c002ece4d68001e0800805002f7c805008b795500002c809a75b4180002083de6100020c800608215590003e8801201f5440006080259f005a888042083bbfd00026c8054084cacf0001848036635fc00022baa794003e14c78000120800fad0b8244808a080039701d308806454ee80017603f8bc01c20804a8901099081fe0a5a1c035a,
  0x82f8930003dc80100800e0903dc44800c080933b001914803208001af018808801650da14008059fefc004008002a172d07481460801e89003e30828e0802af1002bdc813013926c00fc0803145001a7c813408011d700113c8006038708001c08092410034b0800802dbe000300805a5b0080008004080010708004fd0102d9004203d74c004a92d0e00334bd54a80042081b97d001494801e080039701d1188020080265900098880040807381005c70800808021e50009a0803008054fd00050080be080160709c93c801e08bd9cb000078811a08000b5080016711e34500840d50cc01e6080013708f340803e025a5c000cb8ea1c00060803259000e60800a0843bf500003c802008b4740028737b140038080071f01d66c802a080433701f1a8803c08005275b0f40801e0251d400540ad70400960801ead000d3080b284b52c00a808a76a500003c827608029a1029e50813a1743ec00a6b9f7300062,
  0x80023b04dd00806208cf191000044801616bcf000020866af1000034803a0806e450025088014080006102f7b0801808002f5006d408088080b2d3003930802a0801ecb00077480027052f800180972b800ac3cb8b00050080373f07a170802a080189d0059cc8280353d0c004803230400e0080685700128c800408000e90800469042c9d004e9f9f480012080006d09305480e6037f18000c08008e1035f20801808006bb00deb0802e02e91400c0043a7c01e21b287001780804f25020b2080180de0f0002c0803b9b037678804808021a1003d1880540800f170bf7e080220270540216080080f0076b0805a0805d9500801c8168139f44001402e00c002e080222102d40880242baa60001a0804f6701174c807802c3bc006c080a5350027a4800c08008530d78fc8036140c6000a84548d0003a08018ad005244801808008ef00357c806008297e50003fc81107acadc00b4,
  0x8007cd42ad108054115a280014d83640002e0806179002724802a09279000263bff74000a0807cdb0004b0802a0316d400623be2280052080008908000c70319bd00020801fd30d9e50808215fc3c0042080352d000ac884b808048ef0010e880a60801a8900219c815e3db25000f00e6810015c080085100ce98800a08017f50213e4802a080001f1269308026080018508ed0c803008013d90016e48034243ad4007e080044f0055e08054231b88001208000e303933cc0181918d4004a0a80500034080909b0002588036080052f10590c800e08004450050e080488c9dd0009a084cfc000608001850a5870800c0804729002208801e080091d00200480c026052c03f05a0dbc001a181ef802144c9c80000e08748c70000ec803601ecc800344eb1f00032081cf4b0006048004080002b0ab60c803808003590306c4809a297d800216080010f012fb4802a,
  0x44ad0000403076800a208003df080a548744afa4e400a806a1f4003c8324f40002033eb0003608002a500c70480285ab514000c68a45c000e1625800076081857d000864803208003f12a457080a6816984004a080a70f0060b0802e03993c002c97b3f400120801669006bf8804e6fe36c000c0c281c000c0804d8d0005cc800a0802b8d030348800608074dd00203480aa0eab08004208049e1001634800408000830800529022d650036080003d080006128ddc1009e1d89f40022080023902424080cc094edbd00001880380800859061588834e0800d8500123480ee080018d08001eb097d4101dc080625300024881f00812b8004805d46800060801e0b007d4c803e0205d0005a08005cb007c4c8058d38c0c003c080026518ecc48036032aa80012080038f0218f48018025cd40080694b44002a02bf60001c080077902a588805605a9440016,
  0x84557700037080346e3fb8000c081300f002190801808000e30ddfa0801e08070bb003d44807805c13c002c0198c400ba09e4c8001058cff800260284fc001e08004fd43f18080660bd01dd0000048022048e70003c0800ce30134588056080179f0207d480e2053688000c080006d1f23f0804238ab64001e1350f001040802e97002a8880ae081a53300018485ac27968c00060800577151af8806c08007d300e230808201fe6c008608002bd00790080e408179db00020880340808333001fb0808a08000b508001852883cd001208000c102e638800c080edbb000780801e98e4640036570018003c08015b500c7e080cc0857af10000d880140802b5504dc208034080132702acd8802a02c634003208b3cff0000808042abd624004808057470044848022b4a3380032082f3a7000a34801c08007b50121448024081309f000e34800c20d99c00863555e0007208002ef080052700f28d0096,
  0x8008290e164c80e80800a6706840c80c23531c8012c080156b001120809044f440001e9d01b40052080578901ffe08018080943f00ac5080122b8d5c002a08005b30bf808c068030ff80100080078b0c38288114080026b0378c08078038310012c0800f4f0034f8811c0801db30029c0818a08002770afca4804a086728002a37bd9400d6039b8800380800419007678802294f80c01b0036984001e080f521004a88800c050b5000380800de50b4040804c080042700aea880440800f0b1e9d60801e08083ed000d64806a0c2370003814092000067e20d400780800af10067848012080043f022900805208001190ff1a48552daef98024627bbd4001e08112e50046b0801408006f1004688801e0aa4140022a1b998002c0323b00030068fb00012301b04007808650c009608000250800269069771002a9d33fc008a080092501cec8800c,
  0x804ecd000afc80184e191c001609e6100096080a82b000294802a04f95000f204cd2c00423911d803b457ef8000060c04279000004804008052a5032e8c801a0803ae100db40801e0801393012de4804e01e3c800760800167102084801e0a26c0005408000a30c31c8803612ae0c002408010c9000e948014999b8c0028080040709aa048092045268000482e840003008008c300e8e0805a080316d0005348378080aa570008ac809ea93e80008e08016970015cc80c812f0ac000a080138b28f140801e08014cb138fe4800208013ed007d80801c080009d091fc88068080a3790002c8805808f655d00001882c60800dbd2383ac801e37c10000e40806ebf00156880160a15d400de08000533d3c50801408019a300134880460802d9d03344480560a14500028080099b0637e0808a5ada7c001a5db7f8003c08006f71083e0801e083e8a300004c80300801c81000c4c809c,
  0x8301070000e880463e0c040068030a04004c1d35740024056fc40014046fc400720800abd2913b080282667c00018080089f348210805c0804d510005088010080092500e53880723753cc028e0812739000888814490cab0005c0b3968001e21d64c00644b6e7c000606835800c2080730300a52c8010080141b21e3dc806609e2563000018807413ea30003c0819a0b002018800cbf900000cc0810f3f0040a882802f278800bc080766f005d108028081190b000720801e080016f39ebd480021574600060080e1d1000e6081d4085d22f000298814408006110fdcd081c001bd50000c6697380038080f5f9000158800c0306b000165328e4003008001a303f804800202c3c000e8084ef91000090803c7da3a80074019eb0028c08005ad1f89d880ce1d865400a22573f8001c080058f00b7608018080094f1599908002,
  0x8099910002d0800808011830061008060080268f018140800a037efc009c30780c0048080895701202481ce08ff8800a808414cd000048803c03ff00020408501050003a8821c0bb2c0003e0800c41022a2480a0019e9c00262abca80040083ec530001f88050080038f01df9880100802501000768803206bdec002413654c000608016c30024408066ba104c004e08007b50061a8803408001b7010a70801a0801f0d0017e4810e020e6000420c9eb9b000004812c0403ac00967737c800880800241646338801801dd780008080118d0038a8800a08256c70001748030b3ac54038c08018fd0063348312080033d93f838802e080059f08009a900288d00120802d4301570880320807fcd005af4805e0803a15002028806008027c5052488801a0800cb90061cc806a08065a5003ed08030080370700063080060fc354002608000e901647880160808ca700b91c80260e3b00003491e9d800e0,
  0x8009a371cfe8802003a1f800060800c110a3bec80c60804783000d90804204b5740010080059300864c80120801e8f08b0f880561ac75c00064c6fd0003408023450519d880060425640014080014b04e4cc802a452c20008a02f9d4007213a22801f208711eb0000dc801208046c7003d6080160811eff00012c804a08005a73baca0803005900000a619197c0048080135706c5ac80140800e35005e4c820a0802db3004a1881b68c102c008a0800035268f78806ad871040038046d0c009408001fd08004a3020f3500240802479003a148074080143301552c80c6082b0c70002c0801823d65000a603e52c00360813801003eb8800c307ec0010208002cf00bdb4804e08129430001e0801e08002b308002e703b04d0108495a740008081f7ad00050c807008cc040050080a3ff00437c80280f69cc00540802d4900879c8036283ce00030080010d0b2200807208003b300aa1c8006,
  0x80ad5d0001708012122a64003c772b1c001e080044905ae388004c5bbf0008036bb3002800800ad960891083c20a3c2400760800301093780800213b07c005e01a940000e080028700c1b48006070fd8000405a210000613722c00743fab14000a828e8800900800d3f00871880140812c7700034080360800db7037e04806c080122b00b0cc803602f750002408001f3008b8880c68bddc4011e1bd680000e0806f9d0004fc802e022c980006091065f00003c801e08002f900924081525f9b24006019e56c0040080033500633c80de0800a9702e0e0807283283c030808033670118dc800ac6aea8000e0801bbf066cac804c23247c001208100b7000240802008005d57dc800802244cf340038091514003008001cf02354c800408006f70af4048282080161901f560823a080280300165c804a0800e950032f88006080201b000a4c80b2,
  0x87a25d0000d080dc226ba8015e05c96c017818a44c000832958400662cc210001097671000020800647009944806608001bb12100080e208002818f1bdc804a2839780012a0484c000c0812aff0001ac80c4085fd4700021c800c082bad10002c4808c0837def000094803c0baf94002408008ef039acc804608002330398b8800e081d8a900197c801e08005571458508058274f20000c0ab9a8000c08005ab1ba2f0800808038d502c960801608025e103fd1480620800a8501747081c8984520068808000f105a0f0800e0800595003e5c800602d2080034080006d0800095344a01002401a5f800020800a9307079c8004888abc00240805e27012c3c808c080006d0800125077efd004804d654002808001df043bcc80060842f0b000060800e0351940042080049d00f4c08106aa0604000c20f67c001e53b7a00062063934002a080421f001c588010d7df78002c,
  0x80f89f00010480ea0802c170430e882ca2d3e5402820498e0000407d08800a408072a30003108004c4c0f80038080170f001c188006afcd5400120945f03000038800c04417000040804a8100f2e880200447c8005e0800f6b126a8c808a0f6228003c0827a93000180805a080131900642c802401c044005408002f501008c804803e55c003614df600018080031368d4b0803008043250011d0805c0801ca501a1288082080245f0280ec80302cb10401560808159003b2882c408000ef08006a1012c01031e08000a701f35c80020283c00090080078b0e1020807c080122b0021788014053380000a080cf4d0078fc8020057904000c0809733005414801e42c56800420232dc00040800cf10012cc80200813b7900088c8022783768000c08198e90013b080c2087d2810000ac81660c8d60003008018b304a10080aa083f79900008c805e080cab50064b080140a11b800cc,
  0x51f8c4031e3fc090014a5ef314001e1f2420003e788c140040080f1d5000c248080387ba400480254bc0028100007f07188c808601bf9800040883a61000150801208006530146048014080079d88f2348016086030d000108806208027af01039c800c034f84003c083019100007c800c08322d900022c804e080bfa1003ad0800ca9086800100368580008083256f00006880240f50e0003c02f3f801120801273001b9c807208000ad041760805608055f301006481da31f6c004fc34a4a80104087e64f000040801608051110007448002551c90004604407c00c003063c00320801693001a208004080116300c978802a4a5c2c000e248c98002e3dcb9c00620748480010025308005008115d9001898802408004d503610080340800371035c888008b3db980018080078d003d48801c0800f3103486080a8063e700122,
  0x2e740009c26d31800260842e8d0001dc80100418a4000c0800fb507b8f4800c0802e9d00306c804801a79c008a0801aff210738808a30e1fc0066560328007e08017a512bc34801a09ced8001e080047f0464b48012080025f005d28808a0800e1d163c94801208004630479e080fa0945657000024801e08043b5002790803e04f63c003a0806e7b00c78080025029cc0036541ab000c499f9a8006808002b301cb088094080008b292a1083f21a635c001e01d390000c0802c9301fd1881a2080002908000fb22a43d00060807a6500d038801a080565d00084480285c93f40054bbf4dc001808001bb0287dc808a0800c730026e8810e0800dc900c33c80842b4ebc00500808c1d004234800c9c952c0046080085f001b9080560810f0d002864817a7c1570003685dc2c000c08108a7001c64803045c79c001c08f570500003c80860801105002608804e85c00c00d0,
  0x80392f00a650800207f094003606a8a0004c28fc08001e0800821c9165c80480820e7900054c82a608000716dc1d081047d43f80082080121d0568748012080010108001070c8d0100060aefcc00140801777022afc80360aa560055c717ac80030082c5bd000108800255409c001c080103d04316480060800b11027900808008002dd011600800608019fd000c4c804203b870009a02bbe400740710a4016807633400121832e000100802ec1071940805c071ae8004808021d70008d88010ac678800d801e858002617e07c000a08001511b68588074ac4aa00016080007f34dd84804408079ff00d45c80240805f11005e34802e08002ab0082c8801219eda40036100002ba8ed48807e08688d900002482c00800305009ae48160111144000e0801d5d000860800a05e314005a080032900b17880200800a39028e888136082b8490000b481ac08537e9000044800a,
  0x800eed0190888006084b740024089436900001c802e01b0a80054372a500102080122b02fcac815035e58401680800acf002c64816808008db440a54801a08006110b6c788018080098500d058801e0805b9700130c80480bc3a40036025750002e0355d4000c080241900f90c80660801ba700801080800801a2f14e2108006080de97000374801608001b7607908800808007b5001df882a408005f300e400802c0a748800400801d230298c8809208003370321c48006080075707fcb880060da1c4000a0323e8003c080e6e30010e0802c7045a800303d7fd80024080077300562082ca090c30d00004c82fe08024f5026af080c8039ac0005a0dbee4000605ab80000a080068500ab9c801e0a653000361185cc0006080751f0003d880129d4cc4003e0800c83074468801e5eb454001c2049840098080aea70020fc80cc12b66c0016086d300030,
  0x11a7a4003807c50400ac0e7f540008029b84000c0800d0f09bc44801c08000bf2b33bc801a080302903d9c0803a08036350472748006080035513f5c082cc11a54800360d9fb400220802d9d00d758811a092719b00000c80c2080032909184082280f66d000d0019ad0001a080dc3f001a748058030dd4003208007cd003358801c080227f0624308030159090001814e440003008001259e80e0806808084cd004e1080120808243002bdc806c67b8e401e4080094d0612b483500a65bc0006bcf720002808002330444f0804208053990007ec803608f918d0000608038550f100058080082302cf40800204fbbc0018080357b000e0c8054060b740084025a3c022008020e7006c5480a4023be4001008682c00c802309c001004245c000e086b94100017880ac09baf00054054d38002c4ecfb00006080198100f8b4813e,
  0xb4744005408009f7004eb4801a08105e9000230814e06b7e4003c08023ad00789c8096080009552275080320820b5b000194807c080033b02bc5c8188147fbc001c4e1c740002080009502a32880220808fef00cc0c804a0805f7b0042b0818654a1540018057e0c003a080001d08004190bb801002a01b234003e3d5370001808000c501ab00811e0800a49086db4804e079db8038a0804dd7001d64802c061a840012039508000c4aa98000100882a1500012080425a80dc000e0800683021f40801e0301e400220810607003cc0811008008dd2799e0803c0f91b800460b127c008a080a1a5004cc8821226d16403ae2184f8006a0eabdc0008031fb4008e0d19e8000c08095b1000450802608001f328c51c80dc0800115174b3480780821aff000dd4800c0cb61c00740804a890064fc803c080e6cb00065c804820a88c007604e8880036,
  0x80050b357654801e1518f0003608047b1010a4c803c0800dfd0843fc80180805f77013f2c801e08001b169ca208132080156701d73c8036081c7d100051080b608033f10245cc80040802eeb0019ec8096095eb0000602a684000c080060d00dadc80380802c39020f8480640801ee3004b6c802a080d84d004740800c02eb7800500800107404a68803c34f5b000a6080221b0663fc8390080894d0136148090080098fb993348086040b68001006433800181474f80024080083f02d4e08060080037782ef6080f2ada77c0078142ad4000a3061080030080013957bef88018665da8002c0801b3100a330801e6ff0ac009c416b0c00d80813139001dec801c08a2b3f0000248236151a3800100800f17002238800e01dfb40072063ba800460c461402c0051a84003c080052f0883f480065a2848006a080013700d1ac80120802f0b02142080029df48c0088,
  0x1d7dc008205f718004a0804b2501c09480222f58600050080422f04f900801208011ab00107c80188adf1c005a08001df0197d880601ee7b800160800dcd034a7c809c080013d080028301671d019acbfe60011e0496bc0122080c7bb0035e0803a08012b3001ddc8074080096b16adc481ce0800e5900c5a880c0070b280030021cc80016083007700005480980382cc002208a6fa3000018801e118b3c001a072f98001008003f50191b880300801a23013db8801a1dd64c009a0800955015c90804849d7c000780829b0003c08000bf19fde8802a0a0b21300000c8002080080f028d00822208007eb25077481da05c158043e08127250001f4802a0604e8002a0811365000c348024081202b000104801c08010af00222c800603c9a8002409d710000c12b0e8000615795c000e09bca7f00001080340debb8001e4ae164003c0800e750012248024,
  0x12a29c00ba0801e130022e080560fb51c0006071048012c080004f11071085ca0809589008e6481f2031cb80030080028d3041a8800a089810d000024802411e1c4005a0802cff077298801e080015105d204801208007d300e59880380a300fb000008801008004e10d49e8808a0846bcd0000e480380800ce52499dc80160800293006a68805a0725c4003e08002ab058628800608052e50010fc800a08009f70018788014230470002204ccec00246a839c001e03f3d80032080011501c4ec8042080bea9000fe0801009024000720804f2500858c8068080021d07a5ac82500800a1301415480200c69040052064e4800320cd8ccd00000480f40caefc02300800305222aac80720800239006cb881fc0800b3f0025808008080132d01a290802208006cd004cbc8044080244100a514805229970001fa0816c870003bc8018d86d0400a608013d9003150801e08001cf0aacdc800c04877400e0,
  0x201488003a146c4c002003e09c007e080313905f7088028afcf0800b40800043080020b037e6100120800fb50036b4800c01fa0400620800b6502bba081440812c1d0016e880ba0807ead009064804229b360001c098d23100001880240800335010920800608003ad00960c801801aea4007e019f08001213ee7c000c4b7df40014081e61100133c804e081d1fd000e78815a0800c2500135c801408004c7762ed480c008643970000dc86ac08010f11a88cc8002081f07f000190800a08024c503d374803c35ea1c001e022b78006208027ef015d9480363e04f8001c0800ffb02fd00806c08679e70001f8802c02c3b000160800acf0327cc80240572c4002608000ef080011908db91000a0e7354005c0804c15001b44800a080011500fff0800c080357d05422880a80800083046938800e0800fd150ba5c802e083e50002008016cf11e1f0804e08005fb00931c80220802d890051f0804244b074000c,
  0x81286b0007ac800a08061f1018180804a080060d2c93b480340800a7bda729480207fe61400301aef3c003a286e30002c08001190356f8800602854400240800557038f5c802410000bf0bbe2c801e69b54000040803b5f00094880ec08003f508004c7008a21012008bc6003f4080004933f6a882dc08009eb0229808074607438002408000e901805080960d65040004134814001e082a60500006080600269a00072080089f0031d4802009536c000ac2215800cc08309c50003f0802c08216b9001348800c0fe060000a0800067080015d1249a5000e2c9170000a080121f003864808a08013ed02b33880080ede68000c080337303a7e08070080a331000480802c0801d750011688090084c08002a170104000a0806f6501a460813a080bb9d0081a480180800b0300fcc4803401bf9c000e080642700105880880801675043db8804a019fac01d2080010700fd5081b202ec3c0222,
  0x1bef0001608006d972579c8032043b80000a080161304b72c808c067fb4003a80cd60000c05e4b8000e879a6c0034080001f07e2ac802c0897a5700002c80300f748400281fa2ec00c60804a23044f7085b22f2c4400140800f4d04edc4805214d480009e082258b0008a480548f5ff40034aeab2400b00bd3bc0078a5e86c00780801f0d0cc22c800a080002f296b208020080079f3612e080060805c0b00068c804c084e6a30000cc80184a12ac002a0802aeb013128802c1936a0002810e9f000b406b2980008080183b00f4b880662fd9f40022080063d00298885b41581200124080001384c0d8808c7cd080005e08002d710a55c8018080005308000e31b5a9d4084080b54b00030c80a408036bb008c2c80100803463001f2c803001a6c40086088138004c0800a0003c080ba07000df8807ea32c0c00800821f3b000184800c,
  0x4422c00020025300005410724800060407cc002a0803259096a5880be080025f00771c809c0800f5b001e0c801a0800223111310801045baf000503a1830008e080637d000d74805a081f139000180803825555000ae0805afb00b0448006181be8001608008db9d0b0c8012091e780050154fb8001e08051cb0023fc805e080002f0da1c080f81a9b9001800829ebb0000d0803a080aa1500024c803e0802d9d03f860800a08035d5000a5c80c20804801004018801002d4c8000e08001f750a8bc800402e4f4002a01cfb000124c29b40084080058f46a13c8078cb9244022a080a37b00164080ea35624c00e2080041b1039f88042138aa4000e106958025802d4e800240800af30061f0809c0800c6d00e94880ac08242bd000180803c080760f0001f8802a08002cf07659c803c080219506ff0c806c0800dc7001944804808011d13e82848012084ab6d0003308050,
  0x8498b800540807e7d00021080500801675037330806a3b90dc000e0801a05001de080060815221001eec801c0800a633047948012080010f07186880aa01f0cc0018080067f4cd29c802208009436cbc70805a03549c001a056ff8007e08051a30008d4821408017a52316b48050347b040094080f4550001a482120800bb9004358803052d6c8005e4572cc00600800745025a34802a08002090800727008fe9028acdc094021608000e308004ff0309e9001208008e101ec7c8070404574002608002591ad5c880062b7ee4002a1207280070082183f000768800608003a9715fbc804208002a522c218801408034190181c0808808021f5000c30802c0801b2f0d56c881180801ab100118880080802b5509f23880100cf2b800660800d850abfcc80440801db7000b8c80be0800bc301960882b40802b6f0067c0801c080302904e49884da0817a1f0013ec8036080163d001968800e0c81940004080007fbe6c8c8012080ba0d0001e08030,
  0x800371198cb4814491c0d4009016b1d4005608021e9001b508030209e10001e0860c0d0000a48010080101f02a4ec801e3b9f28004a080fcb5003fdc801208016a907c2e0801809f0687000010805a08ab840036118f30006a0800cbb00bebc8176082fa79000070803439e47801f808003e50079c880bc081de6d0003408010086520003e08002b308005c900934500180830f8f00004c8022080008301f9b0801a060ac4004e080010708001850180a1000a08027550138b480f8340bac00b206c16800b60897ce70001048054080089b00283481860801597015c5880cc9155c000280551d00144d4b6c8003c0808b21001d708024051eb8004a0e64f4005a0edfe0005808014710066308242080518900f9448160080077300f99c80020801b050cce1880280800599138498809608016db00cf8480300822327000b0480540b70cc00ea08005110052b08002033914005e6d14f0003c,
  0x8035dd032d78805c0801ae30256d0801208062fb00027480244ca00c006608000e303f188802a082b9cf00013482500803db500b13c811408001b1023fdc80480a65e4005c08004fd0da0748058079e0c0210a5ce04001271f3a00020081d4290000a0801c1046e800b008058a3002678803a080075100510c80020808cf3002a108004080042d2ec8788086660be4006408049e5002cdc8152227950003a1000017080006d2549c5003e171920002808002230827d0802c02da88004e8803cc032a1928d800c00800943011678800a08000e909f7748072999870008422a71800260801a3519cbbc80480800c5f0012d4804008101ab00033c80d802c40c00802ac24400b437695400284d541c007e0800029070428802606545c013c0b26d4017c08013f31fb62c807c0805f99009a4480960805117000c78800c080021d006930806e099844001c0800e5d01ed14824c,
  0x8036530009388084081dcd50001a0826a08002bd00cae4808e080116f029df080aa080060d020e64801e08035d50034a0804208523400180800b47005f5c808e080008b08000fb0317710018024660007e08e3ec002c7d8b0400280806ef90158f4801e082bef50009c0803c08110b10000d8802a021ffc008a03a92000ec08010af30a2f88358082b6db000348800203a30c00160804253006618800e027bec0022080008b888af88062080655f0071848028080004f08004270363e500626bf1d000641b4b78019a110914000408147bf001bcc80260800c610a2da0800a08002c5008a8480f00800b650048e4800e05a310029808024d701c560802a0800b8d7e1b0c806808005033179cc806c66e14c0006080193301b178804009224430000488098080028700dbb8807622ebac00204bcc34000a446e6801320800083080035f09603d023c574c640024080079d0fb5c48022508680012008000350800125aad0c1000c,
  0x535e38026a03124c01aa06a000000a44c93400560b9cc0001c080052908c448805a08034e10042b48012d70cd00140080022d14c5308016080549100213c8038080025f21ba4480420801381002cf0800408003a90800685005a19002408009fd017f4080060822387000c6c804e080f7a50001f880900224b8017c08cac270000808168090e8ff000010803a1389cc0014080134f003674801c081aba900057c802a03be9800cc0ddc1000920e3c24001e045fb00094080049d0045a8823010a4b800400800139080037101eb890048085954f0001c880562b701400365f3720002807f11000a804c7400168971790008408074e1000af8802c08000e30800133011b31001e0802527005674802a299780025269149c002e0800013080002b314e81000ecfa1b4001008000530cb19c8002b2a8c0000a160ee400d2080258d02bff8801e07d8bc00601b122400f2,
  0x3d518001e485364000208048b900b2d88016172d04003839b96c0058019e84001a080cf7d0062a8802e08006d3005c94800c16fc2c001e0458b800060810f5b000b6480182182ec00a80b304c002a0800443010938804e080103d0032dc800c2234dc000676297800382078c801fe0800bcf01568c841e0dfdd000b40800c5b003f78805c8010b000280800047043bc0800e081f03900043c80300803b03002414808208008290357c0802a080303b007284801e0800aab0032708012080007108000830f54e5000614bb0000860c557a1000004801208003a902f8f08082080016f10fd4c801e08005950397b0803c1013280012080094d0052a4803208020b9001510807c08004e1010398806208031b100df34801208006412b83d080066c3ebc00120800137080015b07b8810012087f140028080013d0efe5c80cc080d8bf00051c808002d85400880883cbd00006c8104451204029a,
  0xa264c8001e13d9c40096091fe57000030803c0cbb08009c0800259068280801e080124726d96c8090b86a34008c9d474c015608001250a3520808208062a501d934804a099988004608004cd01ebc484b008009c7948f84806c5e34ac0032080092b07c5a0805a0e4e2c002e01ff50003c080ae9b0007c8807208021a11107e48092d47b9000101b09f000a80800b2300bbe08006080138104748480020800e1d080ed08028080047f418d40802a08000e30f113480380864bf700005c804c0801003002ebc801412b65c00180800d8b001b5c800a50e84800740800373007a90834e08002ef2b078c81080735f4001e64203801b608033b9005fa482a0891dac002808001071f57a4801814ee54000e0680e0010227c4b4001608061910008d08066c3e79c001a62c0500016080364d00bc4c800c024bc4000828fc9c001c0800ae502bdf4801e,
  0x80006d08004c104f7d1000645b9c400183cba0c0018080224f00e1248146080e705001988847e130a7c008c24434c000606434800940804fdb000390807a08022670027ec801808cd8c002208000ad3849a880180811eab00022880380800e8f002df88022080158f1337048050205e940012910460003a080bbf70007d480248ffa9c00265bc258000a080043fad8a6480448cea7400481332d40042737038008e0801f0f02ae048084039dd4001e0abac8008408006d90c9b40804427d388014a085e0a90001ac823a0806ccb00371083164d8854010456461c007e080009d1b5b008040080007108000c503a681001a080078b001e5c800c0e185c005a0813409003e8080400803143047700801e09cbf40014080031d007c54805e3000003c4df2080060802c93002cac803c0804679001d7c809008005a702fa3c800c0803191001c5c802c08000df05b0fc804c08000711375a4804e,
  0x78048005c0800a490e0bf0805a08003730c838480721d31c8002204ab2c002a0387c0000808104ed0004f0805e2f999400020bfa50038eab6024010408008532faba4801801ffdc00c408005650090e48036080069d006be8800e2ec25c000c9ff10c0060083248f00060480181cdfb40312083da290000a0808208000fb08002bd00f03d0018831f24003608002f91a55c080246c5058004e38d33c000621a4100050035ad0001818818000300807d1d000320801c5d7728004872a218008a1315bc00ec735dc40072083803900038880bea47864044ca0699400067b818800180801eef0784b88006080187708f2cc8064080079d0054fc80180800aabba6a5c807809b059f00000c80369e3f28000c0806673000540802696cf8c004e0257d8007087fc4800381997a801bc06eb700070,
  0x8004b1033478800c08024fb006e60801e39247400a0084fea3000264801a080410b030d30807c0809247000c78814c587720034e239e8400d00de1ec00c208054a9000da0803c156718008a081f80d00008c8052021f30006008007eb1ee9d0800608023c908ea04801a080d04b006b30802262124c00060800089031920803c01abf8001e08002770800355019cbd000c032304004e08044c9000708801e080539f00030c802a055d5800d40822009000700800a08016b50a67f480c6087d02f00006080200223a000360368b4000450dbf4000609606000060227ac003608001c100fa08802c0800fb30040f0804e080019901183c801e0807cf7007148800c08f577300002084120350f40056080080500ce90805207f6bc008a08013af342df8801e01cd7c0012080044f0746e8807a80230c000c0353ec00120800371007058801611f04c009c106854001e,
  0x80150500368480303aaea401460800c070fbe40814e08002a101137c81dc8154640132087d11f000058812001c5f80064080002f06df80803e0801f750061b4803008ddcc001c0802b8d0b84ac803608000892c7c00803cc8788800f8080d3550050f88016040f5c000e0bed3000460804723000c9c80b611d2f80054021af002523df294000a084e1550000d8800c0800bb90df7a0802619495400180801c730012a480102078c4002a08f610001808020650270c0805a03d3d4006c10193403c82d35d4005e4e71e800962d261c014a03034800801da3e800248ad0600028080577d01cb3080d453a688005802deb8001e080103f01ffbc8050080330700082c80040d3c2c0060080136d00629480021116b0005418fec800580287880014b6a91000460806f0d00225c800c080137b04170c801a,
  0x5f99400480a05b400f2062fc800820802e0300098480064947a8005008036bb0682d88024084e0d300004080540800665002e488034084b700054854a480036097df40014080028d033a3480a017c64c01583f1544004c08008cbd2243c8036c40380001a198734009c08d97ad00001c8082129e70006ec1615400b243da30003c0b464801321fbf5403740800251d477c4801c08016a900288c80124aad50007e08033f10172ec800e31f91800060800557003a24802808001071886f480ba08000290aba6880ae08098a70007ec804a080280d001e088004c959d0003c08001df109b7880440800c0b0186508012d72e1c003c0b2204007e080fa51001e58811e080010d04e80480083b8a5400480800de51d5aec80a2543ae8006004eb18011e0802af103e3c4800608044bf000c30800c6b0718003e244e340028,
  0x8020e3001eb0800a06855c01b09c7b24000c106ca400e601f1d8000608007453b6b3c80665f7b2000a80800aab0354b08088293580005008005fb018ca080a0080c367007fe080a849e8d0009c08002c597a3288234080003d0ba9308198080024b00bb8080322b762c0052080b0ed0016c8800273813400ae67efc80006080131940b394803a7d632800020826c9300019c80400823edb0009fc80182141c4001408002ab01d42c800c0fc87400940800209015cb480020802807006c688024080d7ad00023080a8080067f00a720801008001250887408074080468b02fd28800c0803d1b011b408034080022300f4c8802c064900009c0813951000158822208004490a218481f6185208001a08001b700a81c804608000970222a880363c570c00140995ec00162a71b8001408003c7046f30803a0c4b9c00261cae3000540b7b98030607d8c40028,
  0x80010708001cf0160a10018a57e70002e0802777000e1c803e08003c700539880ca080d3150003b4802a08882e9000030809c08002cf0b164880e0458d9801ea08866cf0000fc806e0ad55800ba08cdd5f000014801cd9e864007808000e308001eb06b22d00ea2614c800386536980018080ca07001058803a081dcb9000294803011343c01e608005570094c88276080782b001dac801a0805855013bc8802a6b116c00609190fc005e0803139000fd880240802cef00072080a40b02f2f0000088066084dcb100004c806a080401b0009d88026023f5c0192052aa8023808000830800139070579002a0800b9b90e4e4803c083bf57000474800205fa68004e0815d570002bc8018081443500022480060875f0000a0801f9d0b4564800c288bf401b80597c4008a1fdb000136354e04000ea4dbf8001c080028100c9c0808c061298007007a6b8000e1dc51c0028080035500510c80e6,
  0xd3820004e11e01c002e08010af00b8088024415020005002b88001d206e15403a4025f0400120802a97049ed0801610b2dc002a14c7f00018080031d0c4440804a02917c008208066b50005e8800c08002690db930801e195954003005001c000806cb9c001208079d9001e40807288fef400d8080015b922abc806606b62000660801ec7000cac8034209e2c003c023b7402ea080553d003b60801e1fe6f40004022a1c0078080175d000b34803c080658f00039c80500813649000544800a080006b792000812008003a100f6c080c80800b6f0ab8f083460801a230ccf248048080172722e6cc800c1a7ec4000e5010a0000a03867c004a3d49f800880800061080011505cf89003808006f16e2858804c080399b009420803208001d30800287020e7d00309230d402460800dc70b4eb0817e17b4c4000805071c000a0800a859a55108008,
  0x8129dd001708802848bcb800f00801aff0de3a881b0082d19100061882d2937b34000c8986ac00580386ac0002080022300ffe880240800ab506a400801c082391700040880060800053506e7480440800b571ab8a4808408c584001c0801ddb00753c8026080ece70003e8806c08000c108000c7016a5100a249f03400ea080122918d70880b23079a400e40801cc9010734801e0804513035f7080181d5620005408013670048d880360805071015d2c817c0937fc00ee3ff8b8032a08cf31f00003c8090080877100066c80380800bb9001b94805450a1ac000a080055d0d6698801408029c305a8b0804e0823c050002a480780c015790000048012370b40001c0800b5126b2a8802a083e1af00030c808c08012fd00292c804808002930c7ec4801e081271300077082b2081c7330000a480a0080e7470071f48084080049d17b674802c454cc400464baa400014629368006608002ab0061e4801e0814700018,
  0x8013c3387530806408fb4bb00001880320809a1b000d3c807e2209e8000c0801bd90ab5f0806a3366e40024080d7d100024c8042080089f004dd0802c080023b0137f8801c08054f700084080300802263004920806c365148001a0259fc00783c8c54013c0806c9700083481da9aaa1800e6080358d0008bc840e08075250171d080e4032ac80012530b1c002208020b9000c6080200978949000020801c5db9880006603c0c00b41cb30c003608002e3009d98800206c154003c3ba0ac002808078d900020480260800679018310801c226488000808ef79d00006880160f24cc0030080083fbbd73c800e2405c000300801f7b0033e0808409e1745000008801605c0dc0350080020b01f15c808822200c002a08002ab0070f8800e08011ef001e4480180967e0100002c802809fc04f00000c80140e29cc000a02979000d20897de1000024800c2f9d240026,
  0x21d8f0001e04e33c00203a24dc000a04db800060028140004408001eb066e488004080303b000990803c080033577ea88802608057a1002d14805808002ef01c1f480180e097c004e08000899af650803c0f9d08003069c70800420801a3f00ccfc805032974c003a33918000023135dc007667c89000020800125751f4c801c69ebec003c0e2bfc002a177138006803b2a8001896990800520802f410321fc808a131490002009aa3e900001080dc290d18002611a8a4040c0802ba5015fe48032080062b0087b080060529dc002e08000fb250ff8804a0801367000df480a847866c00be080002b0a96f8803e0809a1300cefc822e2060f000d808ff503000040800a0c5f4c001808003ad017f1c803c0801d710076a48014279d9c00520801a6b1d4e288014041e90002e35a3540026c5e3b8009c,
  0x498420000e080c6550001e48018b2b5b400601eb09c0004080135d00726c806608009ef609600805409469800960800d873949d4807a0b24f8001c367b000002082fdc700008c801e08002e796604080480847d7d0002b0802408006a1dbbcc8802802fb6800722216340060034b6c00aa0800a7f001ca0810819d210017208016eb06decc80b6594040016e0868557000064819c09a50c900000c807a08242ef0005988042080187f0048448220080008b09e4cc805a06abc0002408008cb00bb08802c09220a7000020806a0801d2101c50c80300469a4003802d8a40054080044f11e8148016080024b02992880120208bc000c080010f0800119248a9d00023779780010081202b001db8805c0800611152570801c0ee128000e08040b10007ac83b40599d404a40803653005e8480de0803491017110800c033488003aaf3aac000c080004f1ef6848096080543b0063008078,
  0x1b5688003c2e64a000020801bf703a91c80040a1952900000c803850af64007802addc001e02f9680040080006d1a56988038661318004e08007090ae3a480281e309c004803537c004408006654828dc802a08042b500e6f080d22347cc009a0804a4501dfe8818c0800c730e0880804a0807967018acc800608004cf03c320803c033ab800580803b23001bd883982b1be800b80800e750be4b880327ed96c002a1b68600006080315d005e4c800a08000d3080043f015541000c0810079001fc880920811cdb001534802408095f900083c815c0800b9900155c8066539348001c0800da3002a0080c00803b89009a80808005888000a8084347d000050805414ba4800e40800a9f0091c080100836647000360807e0803b8103336c802c0bf3af30000048016080ca00096057d8c006208001070a0a30808e47994c032a08000ad08002bd02bd4101340442b800cad8aa7c0072,
  0x2f921c00a201b5a8019806026800e808001f30800257084469002a0b4a7400380800407c22b8c802e1366080006c2a09c0032080406d02f1e88040034cc8001e282534005617aca0000c3dbce800c616592c0052080025f07b55881527a04a4005894b23400fc08001f702522482c0083d9990000448004082a343000054800608011a1010e18805a305c04005a373d10006e08028bb00278c80101666ec00ae080010703ad88803226d9ac0042080094d009fb0808408a24801d80d93380008025bb8001e089871100004c803013b424001608012730200408008080032b23d6b080b408000ef0132b881cc0801459001d10823c671a98000608235610000ec8066080346300abe080040800049449dd8801a08000950237bc800c080258d0040b4801e093af7d0000108030609b90000a12bb8c003c8821ec00800336ec0046,
  0x818d98008a0327bc013e08000df02b7a884d40800c8300f880800a0769d40080941df40046083baf7000060804411ae68005817a738003608027d101a934801e080037310fb00805008481c30001a080a008003b3015f60804e0ccaec00140800fd90bdb8c800c08011a5005684803408001bb0970bc800868d604002802ec44004e080766f0023a080b60a86d400160800427004b4880360cc0b4005608266a50001f0800a0806b7501c7c4801a03b308007c1183500176669f94014e9a10b800420801eef01be948020080340f0014b4802a03923000b280d2340020354c2c00be0801b3b011b508006080010d01cd648042102ba00018ccab3005042ffbf8001408000530433408030a689200018083fd03000070805808003c72a2d00802403d9f800060bd5ac002608009ad002060801276fbc4000c0231ac0024,
  0x1f06800a83b70a8003605c40c029608091670004f081661d92d400509dadf40012080334101b9e0801c0800985c5836880680805dad0020d8803017dd880028080033d00c288800208023b1042f74802e080a2b3000408805606411400b8378ec4003809e11c03d8080f69700012480100800565003aa4800e4865f00036080521b00149c807804904c004608032b30043688042051c3c004a0807d8f000350800a080011b3d0d948012080006503b9e88030027b880018088668004e0800337128d9c807a0b63380238102048003008002b3008748820a0de684000203bff0000c08006fd0163e881080800151014128802a16457c003c05605400de3316a0001e025324001603bb0800128440ec00120800f43004fb0802a08099910061a4801e0a836000446069b8009a28a43c007206930000a4,
  0x82543f0000b480080829bdb0007fc806608002a53b06f0801e0800aed001d74807808000ad065af480460808be1007968817c2adf0000a8093e643000010801008000fb277c508018034aa000021b29fc00467c2db000b6081510f0016fc801c08599b300003c80b40356c4000e080b3cb005ba880600800b5d033dd880040804739008a60808c080025102a3f880784a83e8004608021a1064f44806c080913d00e58c805c083d4570000c48064080003d0c18b482ea0375a000041a7018006281431c006608004a91b4258804201aa7c004e1016c802d0086f08009a061284006643c2a8001a080fad90047cc8052080050305a6308002023024006a0800dd304dc88805c08098410009a0803008011e701bd00805e080161b00c4bc8042198fc00078080431f008070806e080055123a604819002277c002a066180003c0806521000c48805c2b6c10003c080010f08003ad0116090100,
  0x8028df03340c801c0ea864001449a80c000c080154300236c802e08091510093a8803e080ac15003dc4807e0800b8900530081120801d4101544482720803173001808800608c02c00180803071000664807e0802f0b009d4080d00836a61000060800808000ad24dd3080640801df9021f48819404036002e006432000907e33c000182b8b70000208020c30010f4806c1713c40010080050300cfcc803c507fb400243390b4002603f0580042bb8d4c00400801a35058d94801870b7740066080cc8b00457880f62d1be400c212f5c8013c080195b1c9620801408007eb084058800a08008e1002d3c80140b046400229f6ee800900613f80084080004908000b33af1110020bb9510008e03105c00c266197000be02c49c03080800223013bd48040368784009208040b70004c080dc080149901174880080802bcd002db8804c06dfe0002a,
  0x8015650a28788016026c4c008008101110052e48064080b2130001a4801408078970003ac805a097062d000028807008037c9007308805c99eec0006a0be6a4007a080109d00fbf88006080149924e5548034081a497000bf48090061b9c001205b440001208007bb053b74801e08a6600012080552b01a85c803608007eb1bed308030b130f0003208013f907510c80463b1000020608006df004ea485b602d438000c275cd0001a0e2cc4002e081a1d1000de08054080115915d7588038082261b0000b8805a3436fc00a81bb0a40076080909500025880140811167003bb0800a480bac0036080013d022c50806e0812dc100020c80e20800373004a1080081a1e800004080006d0d7148803c0a9800004e080444b01b60c801e080385701f7e88018073158008c0802a890021a08030080d405000880800aaeaf2c0026031ba0003c69845800220801345126e04808c,
  0x8d48a0012c1ee61802f40803b1b0037a0809a0801d690063548030097465500000c800c08002bd0637bc8018082e66f0000e4805a1e54f0001a0da90c0018080179f236d34802a08034190016a8800a284484000e080260f0c8fa8804602f82c0006320af0003c080015d125598800c16b3c0003e046124039408009ef13860c8008080195b00115c802408b4a6f00001c8046263d4800e03c38d8000a1519bc001408017e1003fa480107a0994004e08000b30800223177c0100740807a15000308803608a466f00001c804208008a5084278804c0520b0001209294c000c038b74002601b0e8005208007450066fc806008005930af79481381a48dc02c62aa118016808003596d320880280801181000d38800c0272d0004207164c0044095613f00003481fe736288007e0289e401ea080535d0006d8801e3acb0c00067631d00014,
  0xdc13dc001e080017500ddd080605e125000360801433000c3c8074020504001805f0ec004607bba00032021154000c0800ed10353a484e64c0148014401b230002e080061f00489c804e080095515b688803c080006112cba0803808005db00cd30822008004c1154530807e0270fc00980811bfd0000dc806c1ae904000c09040c000a9c93c000020800223070e94802e7d5da0003c1441f8000653e3bc0012538398002a0966c6700000c8096d1a738009c0800c0725ad00803027f2a0001801c7d00014027b680070080016101b438800803d23800060c66f4007c2680740008030a0c0034b7054c00060761d00036080048b02ab1c80b00f688c0174070b5c015c080e4c000c080009708002870da1ed001607afa0000608006112016fc80660800281067188808404fd400110,
  0xaaba5400221c0fc80042a61b5c000c08c0a750000248102080b71d000528800809d8580006af4134000a0c42d8000e0820a25000de4800608000350a9d008018456850009a06080400080816a0b001a5480160337e000242bdf880054080ce0b000cf0801a08007cf002dc48004080023b080038b023e8d00e612f4e8003408008bf0e9400802cd611580040080d82500010880b41c6bc0003808023bf00371080340800925005988800c5f00d0007e08010fd01095c800c0255e400de080089b25e60081b80803fbf005e3083160818d5b00087c81822885e0000a080d9a5002fc480380824d870006c481f20800bc30059c880160382a400066f1bc0006608001cf0550bc800608000b50202c8800c0487b0002c04fd6800180800dd30207e880601101c80036c5e8a400522961480068080063d0d9e28802808010b1019b78803008012790fb6888006,
  0x801c99009d5c803e08000952c56a080a2105bfc002e56610001a008035710787408064027048004a2976dc01060391980594080059f03c45080140802c690368c8803408000e30596a0802a085d7510000fc800208002f9024a488010471648002608046250078a4802a10ec58006c2500f0001e08022e100136c8006225b080018cc9c58000a0801d8907601480501bfcac00160800125c88728806c080033508003a1008b81003e08055b702f13480040801a7b005bec8024019f14001408356db00015480160ca4a0003c08000c7016278803808002cf0109d8800c119860006c024cc8006a0803c2900b73c808c0801e4d001f34835a0809e510003f880667b8c140022080011b0a48c8803e04d864041e17d2a0006008004090800641005be10044141a58008402cab000224e62dc0014080705700fc648004080977f0007a4808c08041f30004ac80700f3d2c0014,
  0x56bb802a4080040709600081d00800d550745a080be080b8f9009b948122dc13e000540806c1900725881325c762c01d484f00400460418e000b408001a500b268800656c04c001e0821fb300039080205b53100028235320002008d1a0004c073068002008020290e13e8802a08003590045ac800c0808d790015ac8040082a94000c0800b1500d14c80a40801ec70092e48076080002f08001195aa9510096084898f00009c800c083283d0000fc809008018d702b884807801b3e401580801ec5014efc82aa080741b000b58801205e6ec02a608dc20b00007882420dd2f400160800833003d68805a0d8b94003208099d7008fc08012080009d04d674801001f17c001a0800fd35a2ff8804806032800421132fc000c08055e7002b84805822a634001e0c0cf00074066c98001c698eb0004203f90c002a082334b000078801e0824c2b0002948030,
  0x74967401920800047044630803a2eb57c000808077350009ec801c07c7ac0018080035584447c80302c7144000e08284b7000178803a5d86f4006c080170f03d7ac802a06b9e8004208f054d00002480cc08005ad0354248012a7884800806c4018000a08004e10f9954803c080739f001e0c8086020d70007616407c009602a558002c3afee000361dad54004808030bf031394800c04f17400a204c3e800420a4204010e063c6800e408005150312a0844e06aa0400020801a11010fc0801008018770012608002080059301050480a86cb6ec009a0800fd90097c8808c08000ad0a2b00808e493104000e03c8c8000c0805d79020d508096080a75900850c80160802add0107888024081eb75000bd0805a080014b08002bd018f3d000601de50001a05ed6c003403c864005c0800b9304adc4800608038c90009b0802214e6ec0032,
  0x146214015e080042701c7d88340229f38002c082bde9000170802208000b3041844801a0aa9e1b00000880062b175c00e2083a391000168802a0800a21003ec4810412fb5c00d80809f95009f6480100801f3900669c800e0808405010ba08004080d5fb00169880020800095035ac480d808007cf02b7b4801608001af0875e8807e0800f0700e4cc802403c24c00d20342f0001a0edd3c001e0824445000320805a12113c004070eda4004e080009d03fe708212084319b0000448268086b4402120ab41800220803745000b94802401bedc002a080001d0d5a9880081141d8004c1f35f0001802718000420815d2500015c804e0802615000a20803e080042d08f4048018020aa4011e082407f00013880ae309b4c000e300800001c08005b3002d7880680a028800125df1cc00240801763001864800c18b6a400900826a55000964800a0800a810d17c084d6,
  0xc41580228915a6801383b9fb800380800611014708802a080e45300104c805806705c006e081741900098880120bf884010808056390006ec801041e464002a0800233066300801855f890008c0812943002ae881080801bbf0111388034080016105eec08002afe9dc00300853ce3000064805e08000c708001070142e10072137b1400a408010af1efbd483c00860f2500013c806c0805a67000e2481ce080041b00440080160901ec00120800727004050809c08020b90015788042093f24001e0800269086d18803c0f75c0008c75fba8005e084ba330002f480482005bc000c089171d000054802601f79800b2080ff49002964800c080005304511480b608163db002dd0801690da0400120832d850000c080020801e8f003ab48018a156840004080031d110604802a08001cf163a7080080800be100152080fa0311f4007a053e18014808120d7000a68800c25605000c6,
  0x803c43003a5c800c04f92c000608002510a70b8807e706d9400a871117400a80800955d403dc800e0812733000110802e082a08b0000b4809e1ba7f800903d17f8008a0806db101299480123eed00001e080748d00102480368d1a3800240802db500373080180653e0004c136128003c080042d00a71080d40472e8004808041bd001058800c080602f000f8080420809851000a64802202e998001401c03000d00818bd50009f081c8080360504f86082e44208f8017e08c075d00003c8014089316d0000dc8036080033b0c99388004028b000018bd2250001401bc58015a08074e1000bc4807e99a4b800863432f40018080033d00493c800a08035bf0386b880440399e0004608003f100e574801224a47000605d3c300032349f3400060800bc30026c0801c08063670017b8808c14acb00078899500006a756f2400ba,
  0x8006c53ce88080680800a39009c7080180804c07010e8080b8082f8790007b0804e0800c73005154802c080120d07f58c809a6be4e8008c08008bd03c2f0802a080f25700422c815c2737f400b8205c2c027208e8a6900001082e84f21a00010080e61d000a80801806f870002a0802e030151ec80686a0714002808000e954468c80560803b5303d5b0801e1997b40040080246b0332dc80025e46b0001e080130723b75c800c081790f00040c804c0807e610002c4803e7b8e78005a3e559400161a4648005a08013ff0010ec8056887b5800280a2fd8000c08000df08001b101572100120800a7b00165c80420803be30023588074108830005e0a77b400b40802afb001ddc801a08062ff0022888082080035502d21c80c6029808017406450000140803a6d0127788034085560d00015080120803ed704518c80081816dc00660809e9500073080700334b0002607583c02bc,
  0x802a6b011cd0806008002090516308008d36f40000a080032b304884801e02b710002c080004304c4a88076080129710451480485ea51401ec08000b3023acc837a080097100515080120a592c002e08004a301a670805608008e100d84c80040807baf000b1c80720800419a3e8b8805c06808000b2045354007e0804945022b60804208016f7001074801e05fa6000aa11d18400180788a4003608228ef000110804c4c2af8001a0800fd10468a48006080f40d004a3880180a4d680060082a90100011880a80eb948000c080062b070e408046080481d0017348014080b32d001414828e080014b239d10821a080244d00c9e480740388f4020208c3a4500003080bc105608003008a67f900006880341800005531cf0802a1cfe84007e080048100d74080420802221048dbc814a0800185140688802408000a7080033501b8a100128b887c0056088430001e081d9dd0015348024080109303a1248046,
  0x80013912f9c08024067cc8008604701400a8080648d001bac803407faf4000e12d5c80024080139f008dd0804e0a241c000c03a9f400180f083c0004083b63b0004a4801208001a31674c0802c1d9e78002e3dd6dc00cc08004cf018774806c08015672f48f4801403f58c008a08010870a4560801e08057a90008fc80480800407176054801e072008002408067850046708036080406d000f2c81e008af94004e0d923801ec079eb0001c08002e308005cf00a579000e0812f130004fc802808006fd016524801e0e5ad0002408019db000ca880548662e000180800a49bec950800e080026510ccac80f008071cb00268c82fa26a500001c0d1e68002aac0adc004208000c1015f90805008008330543d080580805c05001da0800621162c00680800b930b4874809c249b84002208000d303fa688036036a8c002403c954000c03f00c0036,
  0x801b5504cc98805a0e8d64006c09b923300000c807e08d7500012b105dc002a031c98004a159cf400520800c77333ba08032080892700100480b208cfe2300004880860809c4d00218c8088042a5c00d80804627000414840e08148a30038708042173ebc0336057300002608f3833000044800c08364b50003d4804609f8d0000296bc2c001e0806aa3001070801006e970000e08183b3000dc48058080166f04482c80080801d1b09bd8c804203dd3000900808b07009e9080840800191009628803c03b33000280800125026520803c0897a1b0000788012080063d0069cc803208025d90009a0801e31ce4c006604512800460805ddd02a2c4802a08023b10b4fd8803c0803cb500900080f21f4cb401140f7f1c0022c83a30000808008ef7249a0804c085b1a50001c8800e131224007eccfc7000be4431b4014411508c0384080e97b002b448192,
  0x868b970000308002122794002a0803091001b38808a4569c4008e080074503c4c8802401ac40001a0819d290000bc80180396a40006032930004c0c4608006208023a7004a8c800cd2d9e4005808010f1040014801e082ed27000270800c1fe078002008086b30005a8806a0800185434db4803c32ced4002023f38400120801ca30010a88054056ec000421055b4032a0595280018080038b014bd8845c019880001e0806b2300056c804008014a124ee2c80de0809a0f00c25880062c748c000e023c20003a081a11d000ffc8024080013d76185c80241eea0c006237c838002e15d02c003e28e740003408005ad0f604880da08002810506cc804657e388002a0802d71000ad480141991a40082080155f039b28801419c130001e33b984001c08017e901d5ec800229c978003c080165502b900800a25bfcc008a,
  0x800139080032b0124e5000a01ab80003e08000d303fb14808a0290900046081393f0009248032195500041471fc68035801e168000c08004ffdb86d080141901f8002e04c83c00ea05146800120800925020814804426c4ac002a08000c1506c48800c080014b00f2e080101171800014713ed800180dbb180042061cb400ca080055d009e708050365bf000168fa84c00128bd7600002037bd400820800257101178801a080056526b57c80a016d55c00ba08025b105097081341b9a28000a0806c8f0026f4803e5fba980154089e0f900003083d20e5224026a0820c11000168801808000b505b5488014032ec0004220ecfc00463efc10005a21da0400141cf00c003a98ffa000145a4688000a08021dd05393480380800b2d017a448036019a98002a08000fb0800313011abd006604e988004c,
  0x48b5c4004808013190a6054802808000d3ce53ec8044783d940136080004f08001fd352e91042801a0800304080e695001818802404f6500084d130b8000c080038f6345f080720800e3b2404d480240aa19c002c0804db1008c0c802a05f848007c134dc0002405d31800443059b0002a0805675026b248072080152b019f48803a1789ec009849b35c00107e96cc0014080061f0024f48036269ba0000a09f51c0060080023b04a04c803e08000970dc450810e0cf7dc024405682c0024080017508001cf00b0350038b84e8401a40800af301c7fc82ca0801e0b0ef8b88106089631300003c801812e67c000e0a7000005e0860f0100006c806008468b300024c80381687ac003a08010af04dca0802608000970800115025095001208007450028708052080059309f72c8036080132d0ca7a0803c08008050051a88054080072701d70080aa0801f7b002bc4800a1258c80002,
  0x800d13154bf4836a58e84001220f911c00cc083c90d00019c803408320f30000b4804808009e31cd73c806c080059900dd7c8020080033d5bb5cc80060808d3700053880180800eb700146880421cf3840036080a0bd0032f8801c122cd0001e080468b018f2480120cf8d0003608042910003b4803003618c0002080708d005d40806617fd4400d008003e5005cdc81dc08005d11ed6948064316614052e0801e130012d880060a8e94002a08a33ff00001880267416d400480d3ae400240704bc00f6080293f02a4588076a2609c006c08008594d4c0c800c0828bd70000e4804e08001010da250800e43e1340006080010701b96880300c9a48004c080682d000cf08042477bc4006e0801b2f017570802a0f338c000608091bb0008f0802a030f5c000c42a1240012a899e0001808c400f0000708018028540009008001512b1fe080300800515011440804e,
  0x88c5c8002e0838f6b0001ec8048086461f00003c800802280400d82511ac01e60eb87000d2383d44003608171530000e080580662700048160b600030654d8000146a56e8003a7842cc008c0804bf100049c808a3320f8019e14ac2c001c080e32300030c810e0802c41002148801898ba28004e0801645001104805a33115802e4080430700ec208006080186714c2e4801066ee5c00ae712b4800320b3674000a08004430f9360801806fab0001211cc0400f07a66c4000c068f04000c081b18d0000e48030086d135000024800608003cbd215f080420803c4f0005c4800808001fd08003f101719500280991f7d00000c8012080048103bcb8802a08188ab0002ac804e099408003c021a20002c22a798001e055b1c00600222f401120447a800120800071080050b048d2d00140801e71005c0c80880802c9f002cdc805c,
  0x8cb3e3000014803408016cf00831c806e51ab70013c080d181000138801808026530dafb880020801d630d60e4806c64423400060800e27001280800c080f7730001b88016d056b4003235b2980046d621d400da0858b800ee08006fd01995c801a09afa8003c0802b6f00d6d0807608081890001bc802a080277700ee5080e612dab402e8080060d0024dc80220874cd1000030804203bff40024019c8c001208002cf00930080740802c8700bf98804218a35401aa071d400018afb4d0003a58422c00061146f0005c0cd078007c0804193000360815258f6dc00060801a2f00fcb0804008064f10003908042080051b34aba4811008002f901a5f480464dd78002ee0805a0d00bff480200c4bd8100000480e80fe6c400d20802bf9000570800e0b8e94002208006b9045ff0801a0271540010080082700519c80d208017f5060cd8802c0c43c000cc,
  0x70bac4002204dfb8001a3c2b6c00220800595057ea080a28855f400a20800a930073f8803011a738002a08003fd16059c80da0800101023ff082d408002a1058b7881161e299c0058081fbfb00030c80365f0340000e080011904e43c805a1c22b0002210000ef1dafcc802018e71c003c03d4d4004c083ec9300003c800c0e895c003008e0a9100003c800e0801591002fc8803c080127d004030800a0800745041964801803b8ec002a0811087002058802c08001c103e6608010041dc000260803b2300b3d4810e088dc970000b8802e08019b100239480148ebca4001e56b8b800b404517000fa02b8240168080008b10025483f80801e07180b14801e08000b3080018d09fec1002a3b4f64004608144c10001208048081794b000cf0805607448c005866080400142b47340004810744005c14ee2c00121a6128001c08015b500c990806e,
  0x802c390177b48014242714000a080046906df3880c608176b9000264800c080044500b004804e080045500c0188078d0dbc8001e0a9f33500000c80660800107180f608008080260f0f0c708048630ec000400817711000fc0803c02afd800720d874400a408003470f877c801208062db001838801208a5a150000348016be5ac80078080058f0262c8812e081a7fd0000d4838a0801c13084d888004080030100f540801208002c508a084801808052930112bc80140818197000274807cd53d4401a67163800288031450007802de80004008009fd26880080382a2570000a080020904fb6c803e080fe9f005f008028080024100b31080180800049080009d161b810018080109d0014d0801e070a340048080057710ece4800c3dff8c003008000c106e424803e7a1470002e082207b0006e480380c1cac00281be39402ae08008e94456d8814e0802867046e6c80380800bb9ab66ac8012080abc10005088006,
  0x80236b00ead88188080033b00684881741518e000240800a211159b8808e02ee54000c7c2a7400c608004cd0163388060080d1b1000498808c08006fd07f880818c103778001c0800047080007f545a31003808019ab004cc0800a08006654a0acc807208009257093c8801e7f53fc003008002a14584cc808020627c00be2dfcf0005c080020b080063d011fa9034c031c200014080099b00797880100813c7b00223880a8025998002a143dcc000cb874e4007802304c00980883e2b00014c80720800fe901f418800a08005cb0306b480905c445c005aaadc9000b6463cfc012001c25c00de02c2780004080029317b800807e035f7c004a082ccb7000bf0802e080771b000594800e081257d00018880ac34b2a0000c01fae80074080bfe10005e08096080020b057eb4804686005800380836d33000058853a0802d8900070480240c815cd000004800c08026c907259c8028,
  0x84d94b00014081ce080f8c900085480e464f12c000a08005cb0224e8805a080012508001f303573d0054080694f00762c804e087ca9900003080980800955001be08022081e7630001d4803c0df59c0018c882fc0042025410008602328400e2085893100006083620827ccb0003648088087c5610000b4800803fea4002408037a900722c8040080da7d0005c4801a08009f7236d80807e2cd29c00520800241025c20800c080002f36568880060588cc00441bb2fc00240801f85011bc4800408039cd060dd4800c18a77c004a0367a800640283b000124b38dc0030080018502943c803c1bd80c004a08008e10573e08040080002f050a60808c080d16b003d88828e02ba24008a080b8bd0001b88036086a7bd0000ac800608000670bbb2080460802a6b004f748162080c7f90058b0807408002f900be78812608dfdc0046082f9e70007b0800e080015d047d1c801607a328000c0800dcd1d0730806c,
  0x8007b5008a10803c083214d000098800c08005fb205e4080180d7ed000d2080a43b001534800408001af42e724801e498ee80018080346905e84880b608204a700007480040801549001d0480020f2a8000760745bc002c50e0b400120800dc701b5f88066031e7c006608b53e100008081b6080004f08003f5122a4d01480283d400da09e4b001f6082116d0005648048326cc40002080ce21001210802402af08002212e304002c03a67c0048019b2c00ee080293f038d0081c8805d10001a0805b79028a8c80520800805002b6880840801ee301a5b0801801d520005a0980b83000024800208010f3105c988018191ea8006408003051197f080960800d3f353424817c125bfc004e170d100024341a68003408003d101554080bc080817d006688814e27f684000280bd4800b42bf940009a08061c90228b481580801e0b000ecc800c0696140042,
  0x5f82380006080115900c23c80120838f0500030880280800463003ac8800808004810034a880120baf5c0028465e64002a080008b4efb10810e03c12c00b6080015b067658822e080007147ee748112080a3b70073f88180026478005c4c9e10004605c1fc00a20f2a0001d48286d8000ea35524005a08009077119c8800408007eb4ddd8080c00803b23012c0080c808012790311f0800a08047bf01836c80120967380020262118006608001850107ec800a162918001e08006070aa04c801a0839ca900012880480803d790016a880120809a9d00e9b4801808009fd06d10c809c080022d0fc4b4810e4154f001420800043080028331a39503ccc6e5ec0192261c3001e004ec90004208002dd00963c802001e404001e0854f6b0000d0804680ab0400620808a49000be080460d1cf4001287f750000208033d300107c80300801d3f00464c80060c98000018,
  0x80103d06ed90804a232354005a0802b8d00c2f8801c08010034087b080c0080003508005fb08325101ca0803ec9000ba4800c135ff4007008000b52a88ec8074be2fbc000a0800049080015b032f2900320801f91015d24800a080071302b110809606c084010e0800337041028812202068400040800d2b0a8b7c803c08002e3007a348008080025926eb1c802a985b8000040a0a5800240800d2d00e190805608000df0800409069015005a08a2a5b000050805e080009d08002770d5abd00e625cc88000a08001af080028300f1ed00260806a8d000ec880703190f8011c67b7f0001e0800b2900b9ec80420497900006cad80c00a208001190147408244a21d5800120800f170ac6d4802a08001a308002c5011c4100300800905005820802a035e8c02b8099b9401ee080ac37000ac080101328a000240800293005e0880361288a4002a01a1a80084080010d0800185010e31001a0224bc0042175448019e1f9844005a,
  0x853e61000040800408206f300031880080896379000028800a925464010808050a100d7f4809002aa5c000e1fd968003a35118c02a6080188500253880064076dc001a08090b900f3e8800c081f8670001f080ac060138002408030bf0301b0801402dc08001294ed1c0024080b38700032c80a808009eb20b1b480f008026b302804c806008031c3009904830c08036f701f0b481120804dd7008d30805008006c50290b080c00800a9f001b1080420824cb3000064800c080006708000c113d925001c0800aa9ad55848002080018500a41880840a5924f000010802208018d100885c803e01bad0003c2f3fc8001c01b660000e08124b500223c80764e2f28004a080e13500046480100800a3d002f1c8048080026b01cbb4803e524d68001c0802239055920806c0831b89000708808676f04c005464fb340066198fe8000409e58000a40800b93053e7882da080103f000edc80c20805aa30007008088,
  0x8010c900a5f0802c08004eb00a0b880640805213002b50801a092f5400042da83c003c08005a7006ef48006080011b39e1308008c639e000ea08037df002c0c801e6ab9d0002a3e35ac005e0800fbb4b6d8081881d85d0003c04fcb800be08008bf1132bc80b405661c002c0802bfd003404803a0800779008298800656853c0018081459d0017c48020024f940024024554003c31fa74001c0a185c00c0080017f0fd5fc801408001330b5b4480460800283082aa08264080dd390001088050cfc84801380803aeb00056880b408009ef004360805eb086a4006808002510083d48058034b0c00f26d2c40016011358002a80800a2104ddb0800601ddbc003c080139f19030c8028080023b059b8c80484b5d24002a2f37d800180609d8008601ba840042080ad6500aee8800c080015b080044f019fa100180808dc5000b308010080100f0eac908008,
  0x27cc0000224fb6c002ad5899800b4080a2c5001a0082283bd05000d608030d7013b6c807444f7ec000a0a027800240800013080002917afc1403c08003471d8a5880322c5e5c005268ae40005605d9c400be1d7d9801ce091cbc003e6f070002b008016550234608018080249b002f1080120803f41000d74807e0804327000e70801e0925c5700000c800e0800b23012488803a08009f700d7648050995854003c3541fc0036081942f0002008064080011b02c68881dc0811fab003980805a4c9b0400302a7ea40028c84f0c002c08019ab0113d4801e02cea800060801633007244808408025cf02335c80368327480012259de400483973b400b2080065b0b5a10806c0801669000bb8809808072d9000dd8812008ba61900002880300804d27004318836a02e254003806558400360800d2d13385880ca0854f4d00008480920815797001d608028,
  0x800905057bb8805608096cb0001b481c808005ab05a01c80e40c3b8401e60252e8004c08571370001b080181a1fc0002408004250979f880ea05e80c000c0808bd5008ebc8030080151100707480680b888c002a08092d7001fe88022031c8c0084080cdbb000384804e32cca0000c080840500f8e8804a08bbac00b483d464007c0879b4003208304c70002f0818c673b68002808123df000948800872c508008215099c003008006bb0cac7480961f88580104077ba00016035cac00020805527003b5080180808ad10007c0806a0801e0710a424801208004bd01e5588006a9a3f400500806c83001a9c800608018c701787080dc0831c2d0005e88006064e2405d044969400323216b8009a2f57dc000c0800f5b5cf0c48062d9bba8001618e9ac006c561f3c000667c8d8001408034e1002900809608000ef08004bd01181d000a,
  0x800d0100633880340ef3a00030465000007a080065b4e421c81ae302fd000a2185514005005dc4c004c836cc400080800d3d002c14800a06b13000140ad087700000880165477ac00d4057b54011a080007f025ae0802e0854d1300003c804e080020b074bc88066141c0c00a43fe9ec002e0801145003d68803601e894003689a72000d806681000689eda600324080004f071eb8806069aec8008402bf7000120830a0d00043c806408220090007748024080015b00c6b4806c08004c7007e24802a1228b00036081b11f000c2480d42e5cac0040057e4c00740dd3ec010201f1b000c008004bd023870801604f0bc00060807703000228800e080aed10005a48012559358007c0801faf0336c0807808006f10026d080240801d210017e88036087aae5000024804e082d6a7000300803008002a500b9a080e00272600184,
  0x800ec30762b8800443f7a000420801795000f8482345372f401ce0783d800080806f0d001c58801008003f10f7128800e0826b5700005c801c0801da700dc14803603c19800b0138a58001601e78c0030080991f00d32c803e3ad3c000486681d0016c01edf8016e1d4aa4000e0a55200028bfdc30001a0dd56400180802fb300301c80960827e4100010080480800ae5007a30802831c4a0008004f360007c76e888000c082264300015080560800c7302f7c4805293d74000c81c22f000763c58d401d00800593664fc480d80803e63000eec828c080107307b2f480202597e400100c0a44002606ccd0000c0ce1580082105e64006e53df68002a080017f76a7f48136085541b000048801a08021590277dc80fc1f01e400f09ff6dc000414774400241c659c00a81871040002,
  0x80083f00c03c803608000bf0c6d80803c60ec8800a25ed1cc00320801edd00ba2080c40800059099b8880b4080160705e0b080960f281400621002800048088270022e080017504807c802208024a100b610812e01b28c0064080326b000b1c824208d4a800060431a4001608016f92274f08030080004916f5f080b45a0b5800d20800dcd028f2c8086080e903000c6880dc8ec1400134080568f0007a881ae0804bcb000ce4809610001fd076a708020049df000120800fa10406dc8066080298f03bea08006339fa4004c08abcbf000024805408001f71045d4803824a9fc007c080074fc6be14801a09f59b300000880540803aa50095508022050364003e0382d0003aa42ca400920801cb700645882221b0d24013e080cbd700233880640976b00020080088331613080ae08001511e12a480fa061560004a080124100147480b208000fb6cc9d8806c0347700014,
  0x807f1900172c803c5d9794000c080138717fd74804620baa000860e3354001870b62c000c2fdf940010080b11d002db48054081ef3d0001ec80124ec720005a0808041003a7480aa779f7802c22bb33c00200a102c001615055800420800c0b252fe482e81f11b4020a080178d015c00801a08352f900017c805e080010d056610801801e12000560844bcd0001ac80a80805f470012bc801e1431b8002e6cf6b4000602934000e008024290fcb8080040801acf002bf880020800b3f0055cc801808005bf04d17c80100800c83004bcc81be0800b1100d2288064879ba0007a2c86040070080030100e424806808003f109091c80100900b970000248140080017f0275d4801e0803bd1017fe080720c9f14007c0801c45000dbc838043264c008408003cb177d84801c3c444c003e0806a6900bf18805403b5a0002e09c66c0032056ae0003a,
  0x800cf104e6dc8012080042503fba880c403e1f00248259ba00138a08670021a03756c00140cc23fb000004803a0cdaa0000c08003fd03ad888066080010101d4cc8036080037703e0708038080166d068de080422f96bc003605db300004080dcdf0002e8801a0e3cb4000a08005a706582080ae156b640048867dec010802a7d4000e01f0e8003608005570053e4812a0802cad0039a882840800f4f0bf2008094081395d0000d881b8080373f071dc880a604fe9c009607a070004808000613910208044375ff8001608017cb00e1b480322e0fb800180803b2300086880826b109c003c057354002c0801231225b0c80a2080006708001f7102201003051dc60000612142400460800b9900cd08806ec44ac402400800ae703406c84000800a8529e6bc8014139ba4001c348774000c08071f500446480147d6834003a080085d0041b8806e,
  0x2ff58005475e6a0001208050c9000fe480741e8ec4002e0800101045e88808008313c3000058803ad987bc0018095734900000c807203d8f000901ee8b001d6086c2f900007c80460827149000948804807e70800a808169b10002e8815c0801f75045240806c57f6a802480766e8006608032ad00250c80180f3ab4008e0802cdb000b4080080802f4d059d708118080003504da008150083c9cb000660806e079864009c01fcfc00220800e276ce7a88032080961f0097dc8058340d34001e0801e0b0121c8802a08000df080033507464d002c3f943c001808066e301e7f480602ac25c0042080b7910001588100080029308005b3006c4900ea082aa19000d14800e080ad530005488096196c9c00220800e6b00cd98804419eb5000be08005bf008304811a7c980000b4080031d020bf880ec902b4000240801c2b0d809880a807aca8001c3475b0002c0808e15001c58801e,
  0xd101dc003a8c06d0018c0806c65001e48802c0801115000ec080b85cb1d0001a092ca6d00002c8016080affd001ef0804423ff6800040801a93022f20802008030950036a080360872d4b0000bc80665c5be802dc11da10004e1f2124024604bb98004808006df0a1ea8806408064c900567080da080e575001dfc811a290a98002208000b30800265024fe5000c2ea8ec001e63123000026465dc0138080151104a404800a080042d04fb48803008009070b656880122d4f740054080489b0003e48012c7ee88001a055d3c000a64e750004267109400566efe60019c04ab9800140804609004b80801c080134f00ac08806808001d303cc688564c346d00024135448000a01b2c4002a080004916e3008014444358003408006550027f0808a081d19700024c8014080169300565c804202d830000408004c70344588014080013312c880801c,
  0x9d0e000600800757014be0810408035330110a880041b3c90002608002a50225ac801e02cf08001003898800020810efb0000dc8036c314980010a5ead8002c500240004629bd3400060800599007d28810e01be7c0002a3514800701768c800b40f54c00140378040013e51ae94044e082830d0003a880440a1c60004e080022305cc24814a08002e702fe908078080510d007a8080040818e45000648801a080013d975eb4804608000e31b550880a8080003d080009723fd79000c0803e87000690802014b3d000060800851001d5c80220800137373ec0800c080099b37cde8801a2333cc001cce79cc00f0080a97f003b6480fc37f44c026408060bb008d2481c8081268b00107480025be0c8005208018ad12c5ac809812527c0054081d2fd00082480100803c8503cfe480324c8928001008001fd283bd8801e08004eb018a7480500801b9100dad480b4,
  0x800ad90081fc8008080247f01117c803008019a3000f64805208042cb0030a880261b22cc00a008000a7080025105d625000208005c9029fc8800a0379d400320806cfd001d30801c02749800360812be900014480a452111c0048080c5c30026d4802208023c5002010808c02b89801f008011390c262883ba08005151d532c824008259bb000474804a147dd00004080006102b488800e0801541007aa4806c0304940016080276d0007388020c4e928005408003b30072808022082a12100006c801208018df0044e8802c08001910e2ac0808ac9fe6c00ac58d42401020801993000cf0801404e118001c084115b0000f080c6081ef770004d4800608001f7942f488074302690006ccf91d8005408f3d5d0000108006467654005e0807e91004a5880240800a9902be6081b822f09000222e3ecc00260ca12004c2c4ba0c00a002f67c001a0805ae500cbf8804e3eb84c0016,
  0x25f29000140800d8700185880e8080625f0068b880e62cd4c4032408307df000274800c1e77ec00340801c3312c3248048080380b06a16480140b6bc4007c08009a9054f548050081ed85000b0c800433c2f4001a0b7208003c0802e0d010fc0805e080ba61002d2480020b67800018028a90007008002830447f083540800dd34e9d6880840801d7d0009c080060305ac0020080686b005374800608062a5000298800408046c90250e0800615f36c000e0801bd116e6c8808a08032b7083374801c08000c1039da4803e0803e090009b0809407d238002008001c10af3e8803008002090ed808804214c63c0096114728013c090d8000300474600042080756b000a5c80ba08001b119e49881520896a4032e0994465000018801a4a795c001610f338000c08016bd0065d080aa760c2400de111a60020e0845ed50000b48032080082723d520803a01d19c0060,
  0x238e800b408035dd00fc80800acdafdc000c39681c00060803f790004f88050059ac803043eb02003aa0c7edc004625cd40002c0677d80016080150b1d616c80080807ef10005848034073914003826d34c004e26f79800244ca1b0003a7eb6dc000c080092f1e58a48104086467300011c8028153b0400180802d4d0abc24800e0802eb1004fc080760800b3f438b0480020802a6d002ed080460801da50068048170080dd23004894803602f408004608035bd0555e48032083c27700056880300807d77010168818c01fe7002e0080015d014430809e036724001008011810cf4ec80500bad093000004816e0b3fa800885759b800200800281008f08801c06531000320800ffd0042a481180802c7703a7dc804a076e38004093c8b8000208b942b000014803a080047f0081f0808c08176030001888018086d98003a0800035080021d14bf2d00a2,
  0x8058df00b868800e087c4c002e08027a70073e0800c080025103004880020564c40006037d0800640813d0b000b10801e08118fd003eac806e03f9c80004d553100008108ec0003408495af000048807e0800a8b004d34808c080968f000434807c6fcb1c00020802a55001868800a026cac00360804c01000498801a080df67000274803a7762e0003cc9e268002a4ae524003607cf080020080001f08001d3081269005a08090e9005e4c803a08003df01ce0081080a101007740800175126a388008080aee500032880040808a350003f0801a1d57e400840825d8900049c807c83e02c003c080023b02e77c80061a5518005c080042d08009550038810012080bd9500026c8012123a280004080043f2f655080020824e830000f480a80835dfb0002cc801608022a30163b080146a12b8003001f7a8000c08032d100a57080066f115c00460b1a08008a48cfcc003e,
  0x8010fd035bf480222796c00006090ec4001a08004cf0046008012080064703673c8036038e9000101bde9000a408fa5850000388076080146f007404826403d71c030e080577700042880b20800821001d7c803e0a90c290000088072080385f00040480101123a40032075d30003a4bcf3c002aac7b08004a08027af008ac4802a0801039005b4080045c29380006244dac00440800b9b01325c8034080654b0006548014024fa40018080ce7d00103c80d07e07740008029d7400ae05e0e80006080194507a95480180804a8f03556c804e76be0000a2080008302bcfcc00aac50d800b008003f5026ea8800c080bbc9009cb080285273a000300800053080010f1c908100120800f3100c474802c64547c0006080052fc0396880726e3f9c00d0080017f00a17c808c080042501d4d486ee0800029100007f087d810014080d5f5004b3880188aa5c800180333280010,
  0x84764b0000a08028080062f01ea50801e080071f00e1b4800c03213c004807d81400cc080010dc5affc8006080080f044448803602400c00428848c800b018f08800529f1df400300800bfb01ea14803008001fd1c134c8018080136d06951c8024080229f01083c80380801979000ebc802208dcd8001e080524301038c800c080120d0f4d94800e0803a03000dd880ae0801915016384800a080032900b5c880982e4de8018008002cf00729882d608020e70a2f1c80b4ce147c002808006174f914c80303d7e14006808432d90001e48016065418005a374064000808099d700028c80a02b32b4000608014bd011fb88036080010f08002cf037ecd00f8bd9d540118354774004e01a0a00006832d64004e08001fd3f331880300821cdd000f7880200668d8008808001d315edd8802408004432e62c080da08007e1018494802446069c000a0800b7b9932108054080016700f2888002,
  0x85bb4f0000e48056080025900b980800608421a900053c803634a97802c439f98001000800287080033d011e81005c08006cd03ad68800408001851992c080b4080170900310880cc0800c73001440805c6f0ba8002808003ad01cf98803c0d32c000a40a09339000008802e16874400080801741001fe4804c349e0c000e08008a5894188801608005a700f834800e0802d4d001750801e0800305121d8c80300590b402941ef9dc00ca08117f70003a8811c08001bb181100831008015d7000de0815c08001251f8b2880149c0e00001c4f9c0800380a5fc8b0000088040519288001a08008f5011d7c803a34ff5000440c1fe800226d0c5c006e0860e2100024880180802ec30140f880520800dff0094d480321bd6900022090d01b00002480901ec5f4002c08009d9002854832a080017f080018d0182c100fc0f2fd800220faa4c019a068ad0020a1cb344008a206b580084,
  0x83fa3f00015486e201ed68002a08114df0003cc801420e49c0024346a5c00340800c950280d4800608006650029d0803208000b5080018523c375000a09644ef0000188024080823f004ef08018080871d000fc08006080015d03cdec806e0801ae300bbd88030080006d080037304a379001021d638007e080033d08499c80740801af3005d5c801c08000d33bdd2c800205c1e800220808eff00018c803c080090513a1e4809203c758000c080e7df00574080524a085c006e080acf100b44080300863a910001a080fc0801e0b002cc8807c06aa700018115ec0001a020ffc004008155930029dc81320800b9300baa880780637c8018c7700a001701bac4000dc08004430076f88048c748c800960803c170068048042a156f800141c20a000640c6228007808006fb350e0880de0800409c173f480384a751400ba506c18001e08005930ac93c802e0b44b0007a167e9c0088,
  0x800b574de3c88066059934000c0802cdb000e1c80300801a5110fe3c802a085025b000030800657eea4005a080f5b7000450801a04cf4c001808021730233bc8040080957500339c800c08078e500a6d4805008081310005cc811e0800a6781f678805c0800061038a8081025f61440246080aef5001ab082865ce88400480800b9b2434d48078061a94002008003fd017b7c8028a303440038081c7030001dc8072080b92f002780809c12bfc80006080036d01344480541a2e0400d60805e1b011c2881ce08001252f742c80063627c00012080377f0761f4803203488800640863161000030800601af940008080073700c77c80c40af4dc004a0cc7a8000a081f697000e34809808004eb0040cc805a0801e8f0009408088080260f00c7b0814c0807d1b0003588012080658d00049c801202fa700016080089f00bc348026d30808005e23b16400800197e4003671c0300042,
  0x800593004114805a0806ebd007c60806c025268006008017630fe48880220802033004104800ec79258001c01db500014080096b056e788012087739b000044804808004bd00d73c801809680d100001c804c081cde700012c83980907243000014800ca7446c00280235ec001428a48c003a080cc4100697880da08001a307cd1480fa08034f101b090801a0801ce10b9b4c800608000e903827080a80cfca000360397840010080034700651c800c080002b08000b333c00d002a9d72380050080060d1a4e68802e08010730014ac8056080b6b10070c0800a0acca403da5c9338024c0f922000240801df50898888064033c3000180802ba5026220807e08006850915fc801208000430800151402601002a080063d0380c480260809eb3000520800a206ed400125908f8001408009ef2f9900804807441002d0439fd000480807a59004040802219c53c00540801949005b7480de0803d6f0004f88018,
  0x4fe30c000c08004fd0800557004555008008000295d5974801e08026810135208070083d70f0002408024080020b096e888014a18150003607febc004c080512500099c805c080187d0be2ec804c1f1a2401aa080082716dcb8857801eb98002e080204d020f94801208055850163988020039008002275cc84009c01b1d4002a028428005c08002ef02d850809c03fea8017a50c6540046227208002c08e00d1000020800a081780d0009b48002080f3af002488801c0acd70005a22934400140b0614000c0b8c8010000048040080079d3a31ac8032305ba8002e080b5df00249c80744f1d34001608013c3002178802a20bca4043208000c761173081740434b800cc0815695000ab08062d41e3c00160fa020003808020b10095b0800c1344b8000c8a85000082080621d00489c80142fdee4001c10148401ec080835300135c8038,
  0x800f311a16848068084c9400780ce254000a0852a830002a0805408038ff001998803689fbbc025e01d8b0001808015cd0887a080024a93bc0090049f3c000c0802e9d036b14805e5a97980006080ba5f001c5c8078080e16d00021c804a16584801300800ffd00aea8818009775d1000018829a0ec7e4003e036da8005408000670800119607b21000608005ab0054ec800a0800f670030c08020083a6a9000080801c080b041000e88801204d0c4004a16d170001642c09c001ad83b50006c08082f100baf8807808002dd01c508805a32fb3c008883229c00500816fd900010c8060032f3c00a008008bf01557c80660253f800240802d1d002b50805601e68c00f0090c3eb00004c87680818ffd0000dc801e08001f7124a08809405f490003c080045d01519880502f6c18003c08007cd056560802285806c000c0821b9f0000fc804208000fb08001c90137410066,
  0x68798c0456d0761800183cefc800221987a4000c0b061c00320800af100f6688090230b28001007636800da08013ed02ccec80420801181001fd080b244e44c0002448498012c0808ebd005110814a1fa4d400ae0851281000160800415bef8004412b29000761dc91c001e080263b00a1e8802a0c966c000809ca30b00001c800a08001c10231f080060833dd50005ac8024437b8c000e0810a4b0007c080100802065003de0803208023c90d6d6c825006c05400260817df10007d0802822fb00003007fb6000e008323870006a0801c2a4ba8003c08001afbd91b0805408005db01a2088006080539900d50c80de65d84003262f2f8401900800e590050ac800e080175d04b308803c080079f2b81c0801008000670494a0805608001bb030874800612ba8800220813e77001d7c802c0ebd8c000c02a6d40036080540d007078806a,
  0x1485f000ce0800277675f94801e0808b93007978807211537c00820802291002d9080980b0140001c08021fb002c28804826ce98001a0807ed30009c4801cab24b400546ee0a400660809d5b00022880d204f49400c8080affd003e9c800a08117050018908042080006d96f99c80860a66c0002e080161300d05c8020228004019607111801dc08589e100004081f0a56720000e0815a2100014c80126621e0001c08000fb201b888048092c2800ce4832d4006001e5a4007272c0e801fe07202c004808003df09f5ec8016081afa500126080060800d5519cd4c80180803f37003f3c80d410835c00640b89bc0030080178d0113048006456c48003e080122b01417c803a07e9a80072082166b00039c80140356440012080279b032348806408001df013ce0804e0893d3f00009c801a01a410009a081fde30008c4804208007cf017e98801a,
  0x84f39100026c8096080013304b0a081080813163003cb0801808000c58afee0806a0580a40006080015d08004c700b041002a10407c00140b82bc002e08189b30013c8801a08005ad02d1fc8010080772d001eb480540828363000084801208e43af000018804208020ab038664804208003fd02e140804e0ed78c045c08c48e900002481ec0f3a5c000e081a165000748806003c2f8003c0800e1d00c1c08004a7ed5800261a1674001c077f4c01e003c924006c0800cf106b874806e04a2c0000c03e1e80004083a7b7000060804a0800293078d04801016f164006e046a900006171ac40036080013308e25880180e56a8002a20b804004e0803c01007e9880700cb77800260804cfd0346948004080d3210070d4808a0ebb90006e22c8c40186080010f080018501c9a9000408007b504a1c0805013d32001ea0800af3001ca481d02e5e5c001e27a4f00220,
  0x441e400140bb00c001e0810d9300260880300871f2d000028800c061d8000480ed550001c06cdf8007e081695b0002dc802008007d30098e4804e080a76b0002e084840811c170003d8800e2def440042536e8801260d1d7c0258692bf40006080023b02ae508064c05dd800500859fd50000988046080c7390005c4804e1d0ee00024037728001e080020b00ab6c8038085a5930000448022033198002a08002b34cb0e480120801a510a4550806008013af15ce1080180801edd0d4100800202f6d400040800067042a448062080017508001b1140951000c42e1c8002e0454d4006e0800a930201208028080608500555080300819fd50001b08092130f0c004001ac94013a082d7070007b8811a080314b000674805e08100fd0013f880380873c8013c0800d8d02d3c082f00839b770000e0800a08001f3101c6480c0080a673000204801a02c8580108080298f0012b8807e,
  0x18f8d000180800115010e6080a808029e902cdf083801493f0001008008a50137d08060035bb0005008007b54fe6b080840803a1506d77880460814a170003e480380800ed100cc2c805408066010005a480429025a0000437a47800a20b5a94001403112c004039ec1c002a0800053a4e098805a0801ad50201fc8002079a60000a08026150986f480380803b53037e5c8006082b169000a308042080bc3b0001cc805401ffac002408024af0029cc81a80812cd90000fc80629e00d8007008f838003802c5d8027a08076b7015624851c08017d50103148092024578000428e8a000320800c5b00262c800c02a254001c0800c73049224806608001fd223e6080240895b7b0000788062a9122400067ac428009043ef0800401cd0e8001e0800b1b37842c80604d6e5c00360800095080017f11dc010030080020b046e60802c080295d0009f880300802a9700aa488046,
  0x244aa4001e080040f00b96880422762fc004008319c01ac0876db700008c801210b4a8000c4b81b0000a0ca9a400120801ab1018b888056080864d00029c80e20f09d8004a080120d3309c4804c0399cc01f409d9e6f00001480223fda100056082feb50003ac800a085ad510002d0800eb2cb1400b2090aaf10000308002bb1884000aa8c73800080af85c5000008807e080021d129d9c80525c43d800fe0825a9b00031c82b608002ef43650081a646238c00d008007d3586cd48032080a74d0003d0804c0245580030af3998003e080a26b0029d4800a08017b30077b8800803d4a8000c0802db5002c00800608007c90068ec801e0aa16800520e808c00141a7d3c004e080015d45a8d0804e092da40036839c98029a0382c400221b77d0000606456c0042080187700fe40804e081ea570007a4804e080402500fca8803c,
  0x2b398002608dfa8d000064801e02a1c0001e08005db00503c801209e4a0000c195d48007008031210005888056081505f00043c80420801fe7029b28801ed65a0c0010080319f0061448018080013900bd848008080280d0026b4805a0d63b80124281fa0007e080019108003d1025045020c080bfe300078481cc08624a900026480ce08091f100287880e408004c15c3f90805a080076130edc4800a093c4800543f9420002008058bd0057e0808808055f30145508264080085944ea28800c15b910000e03c5e4004847b6ac000c080025132e9e4803c080e383001bd4800a080049d08004d500bfa1001408028db03192880060802aeb050f6c804c8531dc00140801d53000fac8082080047f16cea8801a0800de700116c805448868c00640800a7f04560c8198c651b402d60801511001ed88066067ee4003ea354a0003008000617661008036051ab4001208007270036d080340832b390001f88062,
  0x4f9b8007008001df0f8538800608db57500003c80021fa938004c0800599149a30801a08010792420ec803c08003cb04a06c8010080074b00288c803601f0c8005a16dbec00148bb52c003608072c7003190851608057b50003ac811a08008ef00553080a20618f4002811fb2c001e0800097080010f3aeba10030080521f000d80808a0801f7b0139d480202f5324000c310d5400d23aa9900010080002508001f71ac9d1001877b8600012180000d9b7f24805a635fe8002a02f9ac0032080051b16a3908012171c1c000a0800373052e48803e0197ec0028089745d00009c80b004fb8c004608005d53548a082fc01d278006a021f0c000201ac300052080337f00246c805a6231d8005a5d8db402d6121d5801bc0800cbb028fe0803c080283d014268802c0803aeb000c508004,
]

theorem S0 : RSFrame.seg 52065176000000 52065176997392 0x410400000110500114000114100041455410015551515554051554510455455455555455515555545455555555454514555555515555555455554551555515455554555554555555555555555515555555551555455555555555555555555555555555555555555554555555555555555555555555514555555555554555555555555555555515555555545551551555515555550455555555555555451455555554555515455515455554550555515555551515555555455555555555515455551555555555455515554555554555555555555515555554415555455555554555555555555555555555555555554555554555555550555555555555555555555550555554555555555555551555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065175991808 0x0 D0 8130 = true := by decide +kernel

theorem F : RSFrame.finOK 52065176000000 52065177000000 52065176997392 0x410400000110500114000114100041455410015551515554051554510455455455555455515555545455555555454514555555515555555455554551555515455554555554555555555555555515555555551555455555555555555555555555555555555555555554555555555555555555555555514555555555554555555555555555555515555555545551551555515555550455555555555555451455555554555515455515455554550555515555551515555555455555555555515455551555555555455515554555554555555555555515555554415555455555554555555555555555555555555555554555554555555550555555555555555555555550555554555555555555551555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065176 * 1000000 ≤ n → n < 52065177 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065176000000 52065175991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065176 <= b) (hhi : b < 52065177) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065176 52065177 RSData.cov b hb hlo hhi
