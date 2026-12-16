-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065236
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:42:37.785499+00:00
-- url     : https://prove2.me/submissions/152ecf20-fcfc-43e3-b60b-90c0b1210a72

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065236. Every even n in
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
  0x2ed9fc00460817d110019c88044038bf000880802fd10176408008083857b0005b080340800b8d0028388050166078000a068cac001208000b30410108012080013700d9448030080507700588c8078441bc4000209225070000288066086289700009480480806ddb000734815c084315f0000a4800a8a2bb000080800445483dc080460f61bc00180bccf4024c0801003225e1c808c01b7b405d00813297000b2c80780a71ac0012080007f024b608010060f0000060800869002cc4803608015490428b8800e08013af000b5c80340a88040030080038f010a3480680800bdd1042f480100623ac005a080abbb006600801e29f5d4000608005650976c8803c08507910002408006080008b01ca34800835a49c0046157f68000601e78c003c01ea44003c0800a9f0315b48008051a34001e08e6243000010801206f004002a0800409070588803a08001bb1115349636,
  0x14e2a4000a0800061049d40800e080003508000430fd2ed009a08000e5080012504ae5100020811a3b000104803a05b5d8000c0803437001fe0801e134a0c001e068bc80012443afc000e081faab0001a8800a6c8a3c001a3c4ee0002476a2d80004080077300a530805c0be7a801fe01b40401cc08003131f68b480840906e400140800455010d0c802e080a9bb00415881a40802681001170820a043314020a080092bcfbb08810e08001395cc2148048c8c76c0008080059f49c394801008012532faf9c802c1c907c000608003ad06e018800418f900005c27b3a8000a042624004a01ac60002421b2e8003a08001910885b480f2701f000108080027708a59080342fa0a802f605ee74004608003df51ca5080509a5c10000608000f1015b5c804208005652c9b608070041400004808017bf0042f08038080262704c900803c08492cb0003988492,
  0x80033749c0b4802a0657280070080019900c1c88056081027d00350c8018080264b01e464805a13a45800041058a000144ad638002808018c70015d88056054d9c002e08016390010e08212080cbd7000dac801cc5123400ec0800469215dc4810c31254c006e5cbc18005808038330039a88044080059f1dd500802e0802eb1000dbc8018023754002c080da0f0035a4801e115960008e08043e100dc74816461114c01444f04cc0286194f8800d41a4040003a084774100003c80443bdd340130080d77b000ccc8012080079f0146408072082159f0002dc80120230e8003202ce94004608e160b00004880786726a8005a08007cd0a482c801a08005c902d770800407c578003807d5d8002a0c6994009408000a308000ef16cc5d00660800bf50ece5080081b4a6000fc0802eb7058fe880300805ca7000908802408010fd058400855e080097700b1f48138,
  0x800be107c8cc804227ec88002c080038f08004eb006351001208144ad00024480b408001f701bcec800c066a0c002aaf5358003008331cd00008880060800eed0050fc801008002d7048c84806008084ef00e84480140819097000794800a080003508000470fc3f1009e080046300958c808e109488006e080048ba2e57c81f20801bd1000838824008005111653b8806c5159c000a0081b8770001808116d7e2a400586c515400020800e75016c6080760e8e0c0074032534002e08002391787708050085dcc10000508028044e8000540805071005dd8801208a0e40042080022d6408308054028f980282024594017a0ec070000808003732e5680800c080095f028738808e08004a308005cb00552d00540800d1f04b2dc812e080064d1696a8800408043bd002dc08018106410006e08006a308ed0c802803734401ee068158001c12b010014008001392eabd0802a81223c007808000e973c0ac8030,
  0x1ee43000540f9ac8000608b235500006c803c0813bbf000204800e15851800280803feb00910880600804937021168802c080229f007000802e0b26bc000e03122800100974f89000018801a084fab30001cc801e080099ba7ca38800a0823fb1001194806615a938001208003f100a62c80140800a4900d78c801e0804eb5001630803408020ab024618801a0fc89c0006080453102025880940351c00410080119b0d46608012aba0f4005a0801529000ed880220835ec00361271e80078080038f028bd88048085b7ad000078801408002ab0fa19081c0085c041000030818630c9840132080017f0a21808012be30a401020432d800262730d400043230c40050476a14000a3b5770000263d87c000608002a50175c0801e3e9464000c0a0b1c00ba7f67d80136028134030c0800a850095ac805c0800a670027c480f45e029c00e4,
  0x8932f90000308018080202d0008a0808008000590db92080c608000b50800265025a15002a0801b2f06838080280719d0001403a138002801d35800260800cf70e564c802a0800d4f43f418801e0800b4700493480ac023094004208002e3b0cd008212082192300016c85c46ef41c0004080a4d10072b4803c58fd64000c080037702001c803c08003371850c48050362cfc0012080743f0023808028129330002a080110540770c808a4423380006080259d02fc048018080762100c29480c20801da7000f6880ba0468c4010612fa98000208003710a46cc805a080121f2dbc30801c1547580050080028701ca9880460802a13002f1c8032237328003c0808e8d00ee708004080164506ff78804e02b08c00080800029219cec80300800bfb01efd4807e201280002e08002a5a26e94811a0803d43016890809c0653e806620800e572017948282080074b75ba10801209896c008a080e7170002088004,
  0xd3a1ec007c080047f01f5e4801a08001af77cc6080228049e4002a699678002603bcd4001e0800da31c8500801e55112c00cc059bac0012d9d93800480b6f8a1000008800c42e9e00114080055102a058830c10eaa0012408006c5019ae88062a7150c000c125e3400160809d97000b70806202c9b40006065600003408019930dd658803c0813bd10009608072080122306f7a480e60800d79004f7081440800305049ac8800401bde0005c080327b09072880040800e7d256fe080600800035080009d62e3210072080137b041124802008015171a5f7c803408008f5033354802007db3c004033962400ec50afec009a080d94f0053b88336080244d06686482dc09d3bc100000c8006080006508001cf11dfa90002033784000cd6c12c003c08083290003dc8006080cd93001cb8801008156770000a8801ea8183c006e118700007231d8fc00424cf5380004,
  0x8000bf080069d01c69d003a080016f00b0e880020807ca3012d5480640808c0b0003fc809808233d50006ac802a21cc38003037db48006c080166f059330808a08bb9eb00001c818c0800049390704821c093a9fb00002c8510080013d00b89c807602da80001a02689c00640ab27c001208008e9003f60801208028310010a480180805245000d2c801e2d5a3000f6080033d006e64803653eea8000e04d3bc003c7c796c00dc08028c10015e4802408013ff01b00c801852e2dc00200494bc00401290fc001429ee44004208021dd0014c880120830fc0070080b9510007bc8008081c07900094480280800c0b001a6480ba02e830018cc9bf5800080809a0f0005d8804809e40800120805d95000544812c3c35b40142082633300016882520aea5c019e08007ed00b5f880920832d0d0004f480400784a40006584e0800128144dc0050542fd4000c,
  0x21c7c00c408043eb02270480ea1d176800623d609c020a0811b370001a081e6080a0f300709484b408003e508003fd00b01d00080292c400c408013f338ce2c80200d0d54000a4d1c00002a072744009c0c813c00181655c4001e080043f013a5880380800e9b0120f88004080c42d008a90808a08002b32495dc80120802273033e58800e01f10c000a0800e8f004bd880960809a5500a3448012080232f0c1f9880447ee93000ba83ad3c0040be436400020800aa9001b58801e33034c000c0800d81001084808202f100006c065ec80062516dac005258584000bc080ada100555880540810d0f001ca084e40a0ff8015008009c70335b881b604cb840020080bd8f002ddc801e081d30001c08013af001008800c311a0001800800071080059902c7010012080095904a42480146c0244000c0803c1f00187c801c080819b000d2c806e08020ef005f18804e,
  0x366604044a281c30001008ac7210000308024080317f0092b8804e08010f1003a44803c13df64006808164a10013ac801e0800bb904f3d880340800cb5074fa08042434cac0002029d580024274e70000a08043ed00129c800c08123bf0001a4802c089d9fd0000a4801008008ef00245480a86620dc001a0810b8b00105880400800347004848832c17a7f00030af345000240802303009758800408004550e5da0803804225000460822c55000ad4835a08089d1000210826410b76800300801a93000d68803c08033470066908024080e6830052c880060800e6b0026f48024265c8c008621afd800820808699005184802c59b2d4003419170c0002080141b27f8e080240801db70160288042cb80fc004e2aa7c800120801c8b02fe04808a2005c000180805afd0006708030679670000a08000bf08001af0164050026069b50001e0802c9302ed5c801e0238180042,
  0xb69d0021e08000c1080013901dfd5024c0801aff005dbc800a412308003e024b1402221d0d580012071b5400220350a0000c05dbb8002604cab401d825c7ac003204f148001c1e423000061c72ec004813b5dc000c08000bf03a4c480320fbf98004e0942fa9000014800a02d528005a3f807c00260800dfd0f3848843e1d3cb4000a10aa7800ba028a64001e081e1af001338805a08001250506f4804e08003df08005d50099d901100800ec300926881860800745003304803407aa54003202b120000608091bb000aac80822d3d5000c208006854479a480340861ceb0000cc803c080ecc30000fc801808032750036e4800e34282000100811d0d0041408024a0cb78003c0800025080032906b401400812bd10000a0801af305796c8012a06c980044080052f01e1d080180800841006100806a083c31d00009c80ea361ff800da,
  0x8060850034008048063b900942080263500faac80608e894c0028080153d0184d480660805bf10055b08006080005908000890f1cbd004a01c31000346772c8000801d25800700800665021648802c3ae340001808011270dc8d0800a080f44b00045c8032089f265000058800a08447f100023480082e41a4000a08003fb0225608012080064d00e1848042080015b03454880269c29b4013e0803a31057c1080be08006a362891481260800a8500e2388140019fe804a4097460005808000fb08001d31059f1005c08001370149a88028c52488000601ef6c000204a0d8000a080026579c9bc8018185ae4005a080219704e8a0827208593a100008c8084085fd47000034803417c5d40036080023b0a1ee0802a100001d1b9054800e08d8f000182bd0c000100b30a0003808045f5000370805808022090139808072080024196915c8044626704000a0802f6f00b40081629e294400c6,
  0x8018df003dc48082080149f05d9f080bc0a31e3f000008865402f650011a180a6c004cba8d6c008c2143dc00a0080023b9ac19480360800e75004140802603590c002ab40b6000a008dff03000060801e080006d02ae1c80309676a400060b5128003c08079ff004bc0808c08020470cba8880100865a89000048807208036610023f4803e0805179002dc880160882240026093a30003c0800c5f1386e880160800d2d09f9cc805a0919de9000018800c081e8ff000840802423ef3800aa08011810010f483a60804d6b0012188210085768f0000d8803008029e90076988002067684001c080142f12ecc4806e154640003a0805f3b001944805408048f7000984801408019970013e4800c33f5b400102c5254000e0af2b8001808019db032b78800a6a15d400b616aff8000c084160000a08001a503ec34806209208d7000028801c0800f43105e108014080b6e10003588054,
  0x21b24001c032ed4003c71fb5c00422129700078493f8000960a881c00324d9870005808000e30a65c08006080112d001ac4801a080026908d100804c08000b382a7a880080832ca5000158801e72e59c004040a79c00ba08031b100f1088050790ef8002e1f30d4006008037df00666c80aa0802a0106ec08808e31229404c2085d82300007880200801c27003718803008000d34c3678800c4f7b40001008000b30d91a08042080010705d3e4802c1f8dac01fe040a98022c9daa90002c08028070039e8800608001df01121c802206940800020a05140034067d4c00980c449c001c0800509041ea4801208618d30000f0800e08004b1150b2480040a7568d00000c800c08b7c3b0000b48018734154007401b314000a0479280002025dfc001c080025708005b3012da500120840a35000048805c019910002a08007bb03add48084,
  0x8063c500315c8024080868700687c807e062e08004e02fd84000c07edec001208015430253b080420800313091554806841094400a60828057000210803c0808fb900fd68819408000c5070970804626937c0054080ca9d004c14804402a18401f20809e33000830826e08107cb001194808c027fc40034080786d0190d480140804aef0010c4805a0cf0c800f613f91c002847c274001801ab5c001201a478000c0aea5000a808021a10227408014080058100d04880461f926c003008055a9000b4c801a0801ea10025b8807e2ba444004e028c600060080085d0a40e0803c33fc28001c79e7b000440444080052061d040060080ace7005c3480380800b570018d480b408038710020fc804c080067900a88486ec19abac003008066d10008848052409b480032080155f02c264801208008bd0c35f0805a0816b410000dc80ca076ed80062,
  0x3233c0036080198100095880480833ba5000098800496add0007ad0d89c0064080660100c9cc81b00837fe700018c82c4080009508000c702961d033e080006b08004fd03917100180815233000b008028080044f08004d50053d1000609a9d40002a166e000b417f8d8003c080410b002140802a051494001e47395000100801021001590808c8fabd800363d858c0028443a6c004a059378004803392800660f5204005a08010c102d8d880280800cb300d7e8803c0806467002010800808001990b5540807667e174000c08002811193c4801801d4b400360804735000360803e080113900d2dc801208023e300e980815617c6a402ca0d2f40026a02b78401a404384c013220dac0006602d3d4002801c674003008030ef018aa480180808fb3005b148002080b2bd003230800a080c6a9002d9c80560390d0004008051e30006f0805008004e1066b308022,
  0x80c4730004c8810a0800de5008bc48066039dd80034080016702acf080600519f00012177f6c004215fa0800062b62cc002a0e2a28003e1f0ccc00c60800c77002840801210831c00460d98f0005c081cf2b00008880485b07a800582197080336080069d098a3c800e130a30004606cabc01fe08017ff004e7881b0bc149800682341b8003a08051a302190c80a8080561500288c802c080029303ab3480ae0b61a0004623ed7c002a08085ff000f00807a10777400240bec7c00400801ad70bfb2c801a080060d02a0b080520800829013fec80020f9f2800820930eb900000c8006036be8003c080007f265320804a0261dc004e080014b08edf0806c0801c8b001fe8802a08017e902e2ac8064ab61d40002020168000618409c0036080222b001ac080060800a970098848048097e64b000014805a2fadf0004e,
  0x8024df0441d88018080be090015d88078080eb39002178805a0802d07003edc802601a308006a1468a400721ae29000140a62fc1000008805a297cac00480812c4700019482bca949dc005a01aa4800540808f53004410802c3aacd8002a117154005408006d900a7fc800a08004cf046db8800c080051700f2d0802008123e9000bf080100912861000030807a4c39fc001c0803ffd000aa480a408006df01eb84820a080683f0009e8828e08090e90008bc80b40aef7c004036e0c4007a6fca3000641767780036080009d08003d701f31501280dc634003c0800af3a0b844821a08018130e1660800208001612f67ec8028350d2400545a3384001e13d2c8000e081a5970007fc803a0800a210191b8802008008bf002a88804c400200002a0303cc001e0800ddb089670805451fcd80080062a58002e0801afb011a2480987105ac012c59482c01c6,
  0x276a3c011a080032b004b40803a080044f07263c80120c6c18003c08015f701edb08018080006b663900803c3080580218081870d000818801808429f7000098800a080017b00b40c8026080d2a70011088066184834006a0801475001308800c01f1d0012c366708010208c65d70000248246080070905f988805408007ed003180802608000bf013fb4802e353bc800387c361800109f3fa8005408044bf0013e08068080e7e900059080a608003fd03fabc8042080056500b4008014265b8800c60419e400104419b40012080007f1301e8803001a658002c6e3dd000a02d15f0024208002b303e5f4801e08009713f0bf0804e0bb24c00e457b02405b6066a80005408007570e32c88012021bf4001a18cf80002a4d33fc00480803e0500727c8016080074501ca108018019bc0009205326c00240809b9300024480400716ac0006,
  0x3863cc01da0807f330001e8819008004bd003d388038080653f00abe8804249f46c014a0800ab50115d08072d497ec006a1154b80002080130d028cf48010865134000c08032ad0059c4802a0800bcf001e18803001a2980026080103d033904801008001150852fc82b801b8640030080083f025e8480360805957026760819808114070000f0824e08002b30124e481d8adeefc000207ace0004c08009771a51588030932c28001e706044000208010f11d7ec8801c0801f850020108036080091d02526c800611e09800141214f000487bf20000183ac0d000ae4bc304004202aeb0015c08f7ded00003880062002ac028c08000d3010eb480a433a28c02e0080844f000a8c805a183af8002c08030ef002c00804013488000840800463099c7880bc08011ef001100805228edbc002a418998003203f74c005a0e61b0013e,
  0x80030500d50880700801ca5021b8880320801183001dec801c0800fbb000fcc80060858f000185f3460003c080a229006378800c09de9000500800185286a90810c0801fff1307e8803e081a8a300053c8046021930015e080da5f0001548022d6deb0006808073930002c08028585a500132076284017c0801d89000fa48144080187f058c9c80340800eed0038048080080312100326c83224196a0000c080137b186a98800208090170058dc801808044fb032944800c0802047070c4c8016080015d02c5508026080854b00107c803406d224002a0805411000cd88038080f86f0052a882144e1d70002a08056f3000624814008003713bb9ac801e5f33200058449cd0003c08000e3043d5880ba080b99300023480a40ef4f400c402d1bc000c0803feb02009480c008014bd34599c801208000430dafe8806e08068ef0034e4801e08000e30597e0800a01a25c002008018ad12469481d442a16c00cc,
  0x3891300006893fdc001808006fb00faec80b017177c004601a1a802d0080031d00f348803608ebe4005008217270002d48082219318008c08000df6b014080580264f002b2080061f0a87d482a008017b3098a8480420803e1d0416b8809808000c1050018803c08505d900004080240b3438003c0800013daf800802e080386503c08480083085ac004603d638001a08049e5000434801e81ea080046093470d00000c80685f3074003008c027d000014804e0800be9022640801e0c73dc002457514c00644a007c007e08058f1001428804408001af1b1190800c7a5c88012065dce800e8361a2801701ddad801300818a4f0000a8802608006b9004e5c800a0801073002b9880de083317500009c821e08024bb02da30806c1497e8026a05e7cc00040800e5706c2f4806e080003511c8a0800608de31700001480c0080042d003bfc800a080066500fa808074,
  0x15afb00008080092f6d0f40800a11d89400480800191072804803601fdd00078b817c0003c08cce800fc0803d030183308252b0ac54006e175cd0013058305001fa04ddd40136163650002c08630f500005880040800409003e1080140800943003b6880122001ac004e0801a23019478802208005cb00582c80120800529008ca0800e71b9cc009a0800b0333c330812808002cf155fc08118080096b046890801a0800f3105d5fc8012080052f00dee880700800053080007f167e99000201d4dc002e0f5928006e0f5bac0106080010d29dc90814c245b8804982b866800780313d80042041d640046063b58000615eeec001404bba400700800565012024803c0865a400600800d3d00fda48042cce538000809f19170000088094080141b146f40806232b87c005a080055102a2188010cb857800140801f670036808028,
  0x80006d08004a904666900f80817e310011188006159e3c002408002f59db584807602f5c80074081262b000350839c08654d10000e880c401b0f0007e080022d01a4b4806e513088001214a824005201ca700144beb9d8003008143450020b8801201f4640002a976c0002e08001f3011fac804a080005908000c5059d5100120800269062e1c801e0800a9708c050803a0800d0100782480a409a090900001c810608000970c3cd8831408007e1003b8080dc750948007a24a744007c0807973002d84803208023a700960880780805c6f017cf880281177c800f606d104003863ef8400fc0376e4007e316b9800f6080124700e51c802e0800a390b7a20801e087d1f70000b480620b3320003c1ba3b800460800223080023300929500201a172400400bd0fc0054080c541002eec80143992b4007035721c00360e1fc0001e080950500104480420474000018,
  0x80841100065880064f421c0006078640003c14f2580046046104000e080240b00ea20803cd848f800060827877000a3c800c1578bc004205f900002a092637d0000148012d260f8004003ea4800323bea8c001208021c7009380804611ed4c00327bc05000180800d0f1f48a0806a08009e3098e2c8162038148001a080010108005290116d5004e08001255af4b88004080006b0800527049411003e170abc01c008006490ac6ec8276483eb80408080069d006c78804e0804c5700537c800879a93c00407f7fdc001201d2f8003202ecf4000608003a9b24ac8802408008db0861d080720800761002c3c802403d7b40006080094f0383d8801c08039fb022080804a080bac002e07c050018c03a5a8007e084868f0003fc8020080474b0042d4805ac8ee0800761587cc0002080061f016f4880480818629001be8814e080223900dcd48192,
  0x80004908000e9148b61009806aaf00030145e1000041dfd1800423d854c0018082fdf1000234803c03da1c001e08e27c3000060802c080548f000dd8803608002692ed624808a0874fd50000288124739500003c0800295028e78809c08021f5001fb0805a0800d0f007ee4845201aa2802a60800c6100638c800609d0a00010080148d02dd80801a080048b080062b003585003a1a2c98007e08006b9016344802408018c10022ec80181128b4000e0b11161000008800c0398f0005e80dd440062224bf0002e0fb28c001a0672e0004651d7940092080e2ff000190800c0805e210148188012331ea4009408008a514fbbc80ea0800b110023b880060fe72400de080078d010d10805a08018fd0065048018020f7c004459669c015a08009f5004d10818cb01678055e080531d00081c811a080043f034d28802a07db74001e0662e8008c1319200024,
  0x800859032c3c801208004690053e081c80800dc7006a308034089efd5000078806c0802c93003bd0804203f11400920803707003fe882e2081898b00055c805e0f37f800660483540044022f7c0016080a6250021a880060802c5903cd5c800c0361bc005c080033b0067dc803a0801ab90009188098109f1801781f510800de080684b00174c80ec0800ae700245c8006140a68000a080295d0b9c7c80601cd70c003c082824f0000b4806e080016703a1b080520845f3700009c800c08001393b9c4c8090080035b2d9b048050080362300142c8004cce07c007a02e688016e0803f91000d3484740ff58c007c08003b306cb94806c078f54003208153af00124080e80346b0001e0806f530003e4801808007db0c030c8056080115f15fbc8816c019980000c080064721c7f880200e34c800120800337021e6c802a0b8b1000700b4cf000120800e8f00141c802408008bf00528c80a2,
  0x801567000c5c80300de5fc0060080735b00039480360803af300189880461a3e140008080013908005d1019d0d0016146dc000060800e710699548020128c84006c63b55401e008b141b00001c8178080028301c17c8032800ed8009a080eaad000864803601af58004208064f90238a48002075260000a0805a7f0142bc803e067f1001600804b3100063080a4023a08045c08055d9000830800402e8a8002408001337c5cc080060806b2d0004748026080105109eca88024129fa00004a6e228001e0821bc3000504807e069ea000860845bbd0002ec80a00801537007fd480560801625216b18801c08107a1000150806c0800e9b00322880a20f33240116080a493001f1880cc08025b1008290802408017f500e76881560801b4700097c804e0800b11039440805208001e7166254803c08097d9008154804e08004b116c03880180800a1f04fff880540479100002080135d019d848028041b2c002c,
  0x6682100028080011b016200800c891b88004a0df18c004609fdc8004ea8696c004e08001eb216e70805c0800301045238810204e14c01846a63d4004208045bb001de88024080009d514500800c08067df000fa88084b25420002c08000c7018668807e1a83cc00100800f0d0821f480c00801f9100179480380801e6d003844802234fed801c4080089b13f37080ea0acc8401a402d40c00040801fff00746480141a89c400160801b7f0dff38801a08003fd0107d4801c09480b500000c80ae0800823159f308074080143310ca38807e081c4a100036480e246a3e801e00804b1300e538819e0308ac01700812b3f0014d480242e82bc002208002e70077a0806e080028308bda4802808003c71a7abc803008030e50030fc8030080092500fabc800e0806e890041f8802a08002ab2406048046080006b125418806008222a70007f880c0020ad80074102e9000880800d7907ac4081d6,
  0x15cb1802043d41100214088a5e7000078801208052bb00090c806008018b9000abc8038080158f25423480c008001af080068300b8f5008408f56400600346ac003408035d5006b4c80480801afb005e14801a080001f080006518c7c10022080e6ad000354802608066070004f0800a0eb2b4001e08008290800935001ce1006c0343c800c608005d1015f3c802a08007ed012b88800e4d31ec00fa080017504405883f20c4c7c029a044c0002d0c46b20001c080914f0036a880720e84ac000c039e640014210524003642990800040abb7000420b2cd400020806983000668800c0804df9006fb0802808002c500516080441000043cdab188040090d980008080008b524c08801c36ef700020080150b008dd0801c08011a5001518803e352484002e080002b0800043185d01009c18d428009008144850004688018155e08015208022250139fc80ae08a3d57000058824c64b1a001c8,
  0x3285c00e62355a0024c0804e3500d0a8822c080854b0008d0816201b7a4024e0805c4700dab0809a0801b37007584802023c4bc000a1b54a800540c2820000230ce7400368855b0006408000e9080029502008900544146c0001e08999400240817ed900015c808608001070105d0800603ba94003c120e14002e08003a910f590801e08013190dd8748044080d70900589c805e125970017c4b26a803c02dd23800e476e710013ead69b400409108e400560b3ccd3000008803453c280003c0802a5f0045d8800808075a10097288006064f1c00c408027d1011b5c804a0809a910031d080c60800ae503b684806408000c10cd584803e09ee00004c080002b080005309d2d900a80876243000198803c0809287000a20800c06a06800480801d9f005e9880ba080005302c52c802414edf400540209640068294b2400c4d075bc00c2,
  0x80083f0076c0808a08326b7000164802829b68c00d2080010d08001250a1d7900a223b824002c03c664002e08014a1000b4080a213da0c001e0797400014ab81b80034080051100e310802c24bd68004601d1e400200802b6f050bcc800411ca6c0008213814000c08009ad0b788c80a6025530001e080130d00470483d808018850065c481760801bc5007a38817e02405402001bd1840088089fbf300009c803261f98800484fb2a80058055d2800328862f4004c03df5c00322a4e68003603137c0016105f9000322c48cc00360807a69002540803c387e4800280800ac100fa388036058ca4003640d5e000c884f37000a60c495c003808001c901fb34803a0800cc7002fa0802408058030257b880680803ba500d4c8800a08000477d271c80122bfc50005a0b061c002c034bc4004c,
  0x8000b30505608046080018563b09480060486a80042080451101c6bc806202a2c0001020aba001927b6984008030bc74001e080b7c1000f40800c08018d700a118801c4cb3300018858fc0000208020ed002f5c804214ba68002208013d51d37fc8050080faab0002ec839c08084cd001afc8040084144001469483404ae08000435b36c8802009ff58000608002591b09ec8028ce96dc0018080035531b8c48014080015b4fc6fc801c1b07ec004a4dad58002808034010005888068084717f00005880ca080a76b0008ac805008005270276dc808e24232800926ac2c4000c0800eed01aedc80941088f4000608019ab0052c88014102b9000220801d09001794804808000c54c9cbc80a8aaf3940518bb8b8400e4061814000a0b1120002008635170001a0806a7cf224007e023790001e080669702303480180801591002a0c80f2,
  0x80443f0100dc80e401efdc021408004e10ffedc800c08236ed00015c802608005e72bb43080d0080009720a030800808003d705b760805204c89c002658ad700070022dd000c8686500003602cb94000a019f800014084df6b00006880600564c8005e0818707001bb4802450a30c02288652b402a0080006708003d7052075001e080011b080049d017e990030080385306a6c880241de92000380801b470ba6708022080075501c0a480a4c6dad4000c080013d81b8c4806041ef2400c60829b930001c082280825865000cd080160800edb01d6348044395b34009012fe84009a0e9208010408012b9418720842a25a4fc0092080020b3ba08880180828d17000268800aa805dc0042080007fa541a080620801c0906e74c8004080395b00206480060813c4300337880323c8374002e11f7a80018341e9800180686e8003e04486c001cd8cf6c00aa,
  0x37cb68015417c7c000780807c49000bd0800c0800a57048a08801208026830032ac80480dc6a4002606624800880e6868000e080429d0065ec80484124a4001e0804fa5002bc080489d1270005808026cb030c00804a34f64c002401d18c01981b0b2c0022080170f01f11081b80f2840021402a04801822e7ffc006608050c9005368801cb41ef000620346e400c478b0c40036085f36f0000a8816a028b7c00780830bb10009ec805e08014710e7ca880b00808f23004ee8802206d80c00320c09d0003c066a28019608002cf6518dc800c2d6a5c0024096561d00000c8090080013d1f7dfc8014080394d00732480120801f9d06d0608034080048108006d90048790008080c83f000cf88004080001108006df1141e100f008000bf080010714a90101ee08011d139a5ec8202080af6d000de0807e7e10d4001e08059b30042a8800c0800eef60e730800208007376a0fac80b4,
  0x8057c50295a4800e293ff8005808040bd003b2881040800b5158d960820e08007c30032f481ce08016971e29b88080080083f01cf88800a02c19c002a080008911b5c0801403cb68001803da9800040800115080025102b32100320300bc000608032990008f081bc080019108001eb00c93902200800d8b009fa8821c08028750ae0008030080085d0c44a080201977a000520804c07003b1c806e080fb1b0014608018274450006008065c500169080422560ac002a0335d8000cb41c00004e080044915c364801219eec0001c0801d23006df880240a89c000961fd10c001a08002874f16e0808a27f71c000a01d4d80038c0be48004001f8a8009210876c0040080006d080011b02dc0d01c4080758900026c82b62fc67001fa04fbdc002808004d503f1ec80080800ad906b6ec8016080000d080025f15261100623e0764004208150c10000b880cc42df9000460ae00c006e,
  0x8c9daf00002880580801163000dc880d4026a700064080153d02ccb88002a95d64003408003df00552c808a2aa0c800427224cc003c08001c102df54800c532794000808010b10221bc80ae08009350b7de8807008d078100004880e4085c80014c05540800b4656d8001c601dc3402460801b310c979881a608012af078724808203e208001208008cb011904803c066bac002a08004250067c880620e223400120800083200a40802a08002e7008c8c8004080025908002ef010885001a0931700160d33f5000480800bcf00dda0806e081381100082c803008014bd00205c80b208009e3047f4080442e9468000c0249a0003408058a302cfb88084080166f02ae1080f03252900006080105105f51480e6027a8800de1effc4022e080007f0222e0802808012b32823f0808a911a840002083a6fd0001b880de080065507e29c80dc081fcdb00048c808a17c190001e,
  0x8163f900028c82a008009770dbf7480be11d8e801d057e578001e080077369bfbc80a608004430398a080680249100060083c883000410816c080003d08003470986b9004e15ebbc001e93fa2000140800e21001d08801e0800abd4c297c804610d910004402faf800340429c000021b2794002e1982a00014081a737000a2880400809b170012a880b4083d90006208028ed025ffc80280800259026ea4803808001b10082948052080061f497b6882e42bd0e005aac6530400120810823001b78802c0a4d62b000010809c08000c1731038801e0c74240066677050000a92aedc001e0804973012c00803008033ad0015608006080692900036c802408006c50067d4800812e02400520a750800200811461001af8809661c8a400481078b4004e080036d4db000801e1f9a24002a0439f000460800acf051f848006080033b007a5880620805a9500046c8066,
  0x8043f9003e9c801e8a7f1000160804d65002cdc8062022ea00016956f4c009208000f1a28d708028cffe4000ae080281b002f7c80120800ceb6d6bc080320801fbb00a9dc80283ffaa4002008003cb007514820e1238100122a8f494006c080b5ed00031c836601d708033408141f5000420802008529eb0000a08028100001d09aa10801808035dd07a6a08012955824000c95e464000e198f3800240801511300a0080540801345003938802a2357e400164a0a780084080093500747080500f4cd000540d5388002808001150800277050c29003608002e7017814801e08079ab0003f080020410a400a6080021d87dd4080964700f4002c54418c000409272b900000c807e691cf800260801a510f98ec8082097dd67000018805048b2a80010085528b0001f8800208018d106746c80d6bd433800b40800a491058708086085dd7f0000a480a6094ede3000018813a,
  0x800eef011b8482ca01b1d802d6033cd40034075e64000618b74800360800047080016f314b8d004408012b502227c803a031da0001e1c5a44001408016f90011ec802a0804807001388800c080112d007730801c0801a2f000ac880e60d8694001217661800220800641009d5c807e08556d9000048805408006f7046f80803c080031d028068805c0802e3f00d6308042483a3c00ca0800b1b0c9528800c08008210028e080180800fbb33a6b08050035e90000408008e103f528800c08074b7003ab080062472b40002206920003a4676ac002608005e70054a08064080649f00085880a20801e0b000ce4883c080c3ad000674809a080edd7000498801a04546c00360803c890011d88012064ba4003008a1f2300005c800a226ef000960801faf001884800c080040f079dc4800e080e585000130801208026b301754c800c024494002e0801145001ab88098a56c08000c08ddfbf0000108012,
  0xa6da0000c7558c8002c08012d1005710805e0816ef500048c80142727f4000c0803e8702b71480040a815e100000c800e0803b230003d080460800283005c64800c080138b005d0c807a08007bb01b7a8807608003df01890c814ca96324012a0497a0006802c5f0045408105e900022880240800c25037da08024080014b080015d091a59000e0a27f40006080036d0185908036080485b00094482d00cbdec0090591c7400341c266c000608024a10011d080205bc73000340805cd700097880545a9480003c388fc800420800151033eac807e080150515ae78801e0800653005ba4800e0804879014030801e08467a700004c802808020c3006c54800604891800503914080018047a980136c0c8040006080007f2827b0802a1346940020036304003a08013270077b8800208001d301d7dc800a35f0d0008008001c9087ef0826202b5b400060404a000f2,
  0x4b900000c1002780026c9dc1c004808510910001dc801801ef1c0040165d2c0092080397905433880d8085948013ece6d0404381b9dac004230251800100801d7b05ce0880060462e40018080631700dcd4800e08006f115d82081e0080022d7b42a080960460fc001008006b9002d248024080283d005514800208017270024088058080205f0328988072080033d0956048054317c7c0060080059901cca4803804504c00943c4bcc00180801093223d4c80060803a2b0049088072080009708000e9041d9d00201a518c004c071e4400900801bd10054fc800605703000ae081aed300042c83e60801b05000bc8803a08064c10006cc80f8772664008e08029ed000ca8802002829801480503e8003c080008b2b25a0805008051e3027b008016138fcc003c080091d10968c81c4171994000608cf0fb000028800a080040900387c804e023958003c,
  0x2173dc021008001a300995c8054080175d14ab448004080060d00870c801804b8dc001e1ccfb0006c0803b1b0065b8804a08002b301633480220806403000f6080181a7e7000320800a85097f8480120800493437678800a178d4c0036080045d005808809008000f10735488018081b6790010c8800cdadd80001e080055d22ddcc805ad1ead0000802b580001c957888003c08005f3c01890802c5ca6080022071c340002061a30001608009491097648038563cbc001608004ff056bf8801811f0280054080f47f0001b081a409b79a500001881e226b02402140800a81020214809c080d415004a0483a40804b0d00033480280802ec3001af480120b03e800500ef168004c080ab050027f0801a08000d308001fd01f9dd002808006bb0083f480440296d4002e01ea380012080006d02f0c4805608073e70044c880040eb170003e1409140018b5dd7c0022,
  0x87fc450000c0807e080051b02b11c8042080201102e8c08038080022d0144108036117c44004c1c2b7c00302cfacc0020b37ff400460e0e20009005f40000fe3418fc010e0800c9d063b0882b288468c0138d5517400a21b92500010169470002a03735c00080816a89002cbc800a080b443001818802424c990000808081c70016a08046a43c7c002a09f900000608022db0eea34807841e7f40158080a4ef00034c80d6082177f00046880020ac544002208343d9000060800608020b1037cbc80269a3fd80040080025f0398b880601eff18002a08000650ed864808001fdcc01060800c41017ef8832c081dbf3000290838a0803b5f00d3648016030cf0002c1423580004080c88d0041d080186b24400048100000bc21b10800e08035990024bc8034080004f1121648030080038f080058f006085007a4904a8004608027170351248020,
  0x6def5400c2b143e8008409ca10003008000972c5f908048083d4990000e0802808012df005670800e080892d0017a4802a178220000c143798003c08002f5006dd0802e021ef40050113584001864270c001008031d50004d480740e6a0400040801d6300b124805c976594003008066e300470c80360800c5b493210805a0840faf000544802a081c3c900086880220816a77000504804208000e301758080600666c000e608226430001cc800c0804e8500370480100832a9d00023480aa0802d1f0132388088200688003c0d63e000140801e8906701880303aaa280048ce21c80054046160014e0828bd3000b64827208072a3006260802808024c50e04308164080079d387808805e0801b2500339c81fa154328006c05c2000096137f2400460800151080033d00b2690024145800000c08000978c3958800e08482590003c480bebeadf0001a08bdbd5000014826e,
  0x34fc4004c08001b1a7c7cc804a08000ef05c3608078666d30007c02c4a80002080277f006824800a080003d08000b310de21001e25407c000802c1f4005e0d43580060080014b01d328806e19a5cc003406ec9400a203a770001a0808a0b00022480c40517ec018e8ba888019208016e101aec4851008018b3081a4c801c080055d00aaf480062664f000248036580050956ca800480a6e38000c029420000408002650201d88072080020b013674802a080006b07446080600800013415e60805078cbc0001811a250001808a6703000020806a0800dab0df9ec80a80fce6400060804c21000330802c08082bd00639880340803d91031770805001a6900166080821500312c80481bdefc0042080c29f0002d080320800611002d14803408086d7004b9c80140650d4003a08003d1121c68811a118fd403660801069201c1882c444ac000012,
  0x801655012498805c279f1000b83226e0002c46ecf800be08001dfc47a3c802026898400b2087d68002408009ef4b4e60808c080055702a668834e196f84031018a31400060e2d40001206d26c0042a8e748002a0408e4002a080327506a41080620803e1d006f2c8090081eeb100059c80281bb8ec00d830672c002c83249c00300c387db0000048034723ec4003008027b9011a54803008005ab008f3480200802f0900b174806608ba75b00002081ea080051b0038ac80062a60c0008407c758000218fcbc001808009070081bc8048080a6c100085c803a848b800014082cd6d00005880480800d1306dda8800408020ed0168c0801408003d1011b78803a08001a308002b3017e1500440cdc1c00a06fb18400a48c16f4018c461fcc03000802fdb0014e480a0080010d08002f906927d02de080b051000400806a0805cbf00eea4802408026690ad10c808c,
  0xd8792c002405fdfc00149e398c000408649c300015c80381fcfac004e08022670357688016080399b000474803c90fc5400f20b303000ba08069e500c16480a0b74d1c04160800443638dd080a0080267b001c5081e81b63a000e22c86a40006063690006224892400ba066638005e02d7d4001e08000951082a0800c095e225000018808c08078d900607080108c4ab000208c719001660812c1f00021c8014080006508000bf46d23d000a08008cb01a388801e2dd764006e0f68b000580800241020ac0846e0c7fd4031208005810192c08014080a7d70054e880660809e4700143c803601b520002208000ef291e4c803e03f520000408007c9364c08800e1af06c0126080034761f51080600808dd30013f08028bd8ca0003e0e13d4000ad20c30000e080137b0028e48006080074fd332b8803a080b8f700054c800c0801a3501a52c802a,
  0x801b9d0e81108090080775f00051080980803f4100190084060b7f84003c25515c01e803e1f4020e08008ad338d90803603585c0144080315d06564c804e3d1d00004a0b31ac001008000bf045f2480361d38e00024080003d18ce2880480801df9010f0880022f93bc003608f44e7000038802808006cd005268801a89a1e400b8080006b098034803e0804c8d00075880181bf388003604e17c001008001850690fc801401bb440054083fb5700020c82981f482c000208030670468f880721799e400420819115000200805a0802db50007cc805a7bf7b8001e05d8d40036081d243001b5080be043854031a080006b9f3040802808823000060b46e400021c84a0001201f92400100b4414014a3916c8001a080010f08003ad00d30500360dd8a8015c3e605000a00801763004e308006080821f004644801a08067ab0022d0800a,
  0x1298a000368db6f400180807aa100072c80020804f25019b40807004ba2000a87505d0001808000a70468608158832d5001bc087efd700003880d203a1cc0034083dfc006c080d2e30004d480240803e09000444800c142ddc026c0801ac91bdc6c80b20f59b8003c0805a7f005f40805408008290040c8802a0800cb904236c805061588400789343cc000408023b100825c8078081199b000aa4801e08028d5019200800e0806cfd00028c8034080012501c80c803202d238001c0800f530bb920801e08002cf08003b3019135005c08002410de014800608001fd00956080900802a730124c080b808000c50126f080960800737431664802a1e4650000c0800517076f3880981f1a28030c08e4b45000010801213e20c001c624bac0008af141c000c059bdc001c08009711d7dbc804a080ce210057e080340d6ff80036a7b77c002c08023a705df8c804608c358000c,
  0xedd98001e080bae30008f480a4439d4401200800305011bfc800a0800959006ea081ce080a86d001f148062044840001e0800ffb47c05c802204284000500380200022483b4c00200399f4004e09748000100800cf7771de08006bfbb84002c0800e2f0d10b48012073018000a08002f500c4148012080909b002b2080e4293fb8000208005ad0074cc803c02e52c064e4979c0004e46f24c01d4520c9c003c5fa76c002819a8d4005c0805e31000f2c802a26e2c8002e01a70c00480805149012dd4805a5bd9b800061abadc003c080152b09474c804a27fc10004608141d900374480c608002a10f8d1880781c49b8000c0f6390007885afa00024080051b0087d8803846a9f8001c08001f70837f0807e28ef54014409b874002003baac0054080016f0192ec8022082235b0002408030,
  0x6fb08043808014bd00534882ac08005bf0216e0801038d9c000080801f750122308018073d00001608015c100363c8006093378004e080431f007b3c801401c8d4003496f99c001e08000891112a0801808e83000bab9add40084080061700996c809804871c00280841fe30000e4808c08b909500005c8082081c9f90002e8806e08000c70129c480ae080031d06472080100800b2d65ebc0800ebfa3140046194868001a080a8c1006bb48022080068321e820800c080037701a748802608068ff000704836a080047f3f81d8848807ba2800820bf01c000808000e308001af015f2d001c080041906725480848b662c003e0800abd001fa8806408032d1006b4080200800b7b013b8080100800043080008305fbe1006808183b90010f0800402c418003c080ac4f00033081400800e27009490807c1f1a48002601e604006c08001fd0cda6c802e4ca058002605180c0046080003d0482408024,
  0x8105250011c4800e04b478000c080095f01c1e0808a0804b4300e47c800609f440005ec3930c00200800d2d5b85bc809a1e747000180890a0001208008ef038ff4801808005f30084b48036485ca00048081c4bf0000f08468080001324e7c08096aa9e14003e040cb800222d93540420090177100003c8014080046300f604800a080d98b00043880bc081886b00026080468c6ebc0032080071f0032b0802408013af003f5880180804be5012e48803608ad4e500001c80820803c6b056f88801408001af00e3608006080008302cfa48028080a0ab000444805a080434f02a090802a02e284003e1ce10000061a664400a20262f000a808006df005c6080065a9e7400d8081467b0018ec80e425d07400d212420800a608000e31b291c8012080204d005cb88038080038b0394e880660802b5509509c8016327060008a0802735014e7480aed8fed0015c08014452251088008,
  0x182158005407bd1001000800b890ee6b0802a0813e1f0000e4810e1ca40000d402f018002e08001510aa064802cbdcd0c004001e6b400147783c4000c083b1b500006480480800611864004803a0800397006ae080180658500266537844040c08037030006e4803608e1a0003e2883a4000c2f91dc000a01eb2800085371b800ac0802d89027bd080240710880336080031343560c805aa74f180068080540d00c068803c083b2b50005608058080b311000390804215413400024fffd80034080001d085e00806002acc00002080044f003dcc804801e2a4008208bc980044083bb8b0000a080340809e23000498801413f030002808004a92bf7408098082266d0000d0831203046c0048080aa710019cc812a08007c34a92c880e0080041b2c30c881b608000fb8b59dc813e08000f101e6e080b808046d5008d30804e0812adb0002dc8060,
  0x100002915340085dc0800f9500bb48800408000e3080046301614100b60800bcf0060a48004080566b000f848018080107b00306c8018081ff8d0001448030080048b8a681c802a0964f800080674f800460802777002e2c80200806d3f000f7c802e085f21f000180802a08807070000b480a808d033f000084801417653400161611d8003eb0e73c0046026880003e2173940042080f91d00118080041eae18013e081f55f0002f480260800107048fd0802a02cb84000608358330000d080240aaaf800f4080c301007fe081ee0803a03000a9480f608067bd00272880ca2fd56401200800d550166a48018080195b031044844c0805dad0012bc8046159f90003e080049d00cf748006842ee80012654824005e08e398000c13c1100060080038f068f10800e0800eed024b8480040801b5900435c80de080003b246d50800208020e700fd3c802885e39c00061a2ad000920802dd300443c80ba,
  0x5f20c800c6080aa6b00150c803c08017b308ffdc8012080015d08001671129210032b7212c0036109570001e4f2e0c001ebdc238005e080042502eddc8020be1dc400120800b8900df18801e080dd7d0001b480363fdfd000060801d53000874807e08009a3003d58809610254401c8870f64002808004cf00918c800e081c03d000860805409857805fe305a6c00064d0f7000062bffbc003c078bac000e02c7d000540bf1e800280800f6b007de880020806b27002c8480820801a210010b0801831bde000d8080006b3c3e1081d69695fc0012080038f0185208006479074006a0803f3b00ba00801a091c323000014801853f6e4002e08001d30765c0801e15ed840032080008b3cb36080580809271000510800208078c00961930c0000a08001c988ac34801e1eb130003e080392900d784808ac54c20001814f1d00258,
  0x81975f000300805c5aa208000c36c610000a08000e908001cf00f51d00380ef714017e080094300861080c60298a400f6035478024e64fea4000a08001070800199013d29000e080102b00c794809a08003ad0800755005239013202307c0002083d10000405722800263f5d6400c6080028102b9d080465ee17400bc080051500a6b480be035e500146081645d0017248040081202b0001ec808c0800ec302148480488bae84000a080035b00ead88032532d84004027654c0014059ef400963bec1000061863d400c0080385300d7ec808a80f390003c6d94f80016080031301e27c8080525ddc00b80804c93000aa483d21dbe78000608019cf032f348014ad21bc0028085fc930001bc803807adf4001e0801307016dd88030048ce8004e080c65900015481ea08211b700025881b04db6f800ce01d584003403b22c0036,
  0x80038b08007d3005325002e080569b002b98802a0814c6f000114800c080046363d4348018081f69d0015fc80141ed30c004008554cb0000fc836e080803f00e2b8803008007ed0c6938800c08006f7064a00805285f884000208026350041d882340800eed14eff0804017f1f0000c08001cd080025700a0f9005408008bf005f10801e3a9284003202a61001cc091c68000c0cd6e0000c0889f800060801625002acc802408e4eed00005480600800577101a6c80326676f0016c0a99c8001261f02c007a42fda00024b42eb8000a7826ac005c973eec000c752cd4007208012cd01d9308232068664028a085c827000028807c08566050000608162080017f38dc9c81e00801da50198cc800c1b696c0026245438000622ab7c008a5cc9f800160ed98400125e76280050082a22d0000688012080101f06244480040803b1b041acc80441cbf44015a,
  0x229dc4000e0a262b9000008801808694cf000038804c08008e94309808038080007f08001850cb51100046699d80032028d740064080b7350014f48078711234007e379770002c071d38002a57bf84001608009f54881d8817a08000c70920f480080beccc005a82a060005a266c3c00ac0a224c00200d46cc014808037c900558c81400806fe900071c8058080161503c57c800e03c69800960802e7f03c0a4801219d408009a081407500018c81a008002ef02371c81180800b9901edd480fe27249800f60e068c002a5a3d580024080043f44b3408010037ce0000e08139c9000dc4800a01ed500074080cb35007b68805e0801163003bf4801a325738004c080927d000f00805a08010af065acc82960201e001780800bfb001b9080901ac850005c087e5530000e8825208007eb4f1f74802a5835e0001608286b70003b4801e08002390126a88002,
  0x8002ab7135e0804808001a308f850801e085bb1100005480140807f79002884802a0853201000148800a03c93c006e0d4258007c080085d0070b080063eb1dc002c0801ca500115c80707b6b640012d55bf8001e0801a0512f75c800c08ff16700003c804e08e7ca1000048800621579c003c0801777222b7c808a080022d1e9000806608024b5014ae4820402bc8c0300080a27d002f4c8140060f940046080076d0073e0802c0a96a801a2ba6fe401ac0801159026b3480400c425400320801849144d288052080634300c63c80061017d8000e029dac003c080030507a7ac807e080059f1089e88004080010f080013704c8010036080514700033c8072080f76300153081e808004a31f14e080722b829c00180c3f04005e081dfa500057080200800301080078d00689100047eccd8000201c96c007cc6351c017a04d988021e080044554794c805a082439d0001e8840c59ca900036,
  0x6d4ff400e0244d24007205f7a00294ba13d800a0080a141000408802408c94f3000030801808075d9000840801a08005094b15ac807e079df0001e0803fe900ef5c801e0802fed01b448804c0812d730025808302048db401ba0800cfb3118c880987452c800049df83000380d1a20000a0d2c84000e208970000a0807e4100cb94807e72852000308ab040006002190000b00800bb9003be080180801e4f0237b0802e08004c700a74c8080223964003a0283200012080146b0041c4805a08020fb009888803e01a5f400180281e4009a07795800560e350c003c0807163000d1c83422749c0043e08e97c100002c803c1f1e6400102274b4000c0d1c3400a808006d3002f1c804a080001f11807080045e6e18000e16de64000a030af8000c037620004a0570a400048110a40012,
  0x8001c911982c802c75cd54001e5577b8000603f43c001e0c32b001fe092a3b700004480fca4a394003408026ef001c8c813408041b704c1e4817e0804bb5001f50804476cf7800040491400026a62434007808000596748948006088260d000128802808006d30166f880361c5a2c0084082b871000b64809c187464006e080307100f6e0810808091c90001d08100269fd0001808003d10176a080081f7bd000300800f4d001130803a082e5e90000cc80fe080008907a00080ee080c8ef000ce4802609e4abd000008853e081001b00468c800c08012790128948008187b9400660cae3800120aca44000408013810635dc80600749dc002c11d4b4000a0808ff9001e30801a11a4cc00040b5aac014a08694a50000c0803c080232907e9d8801ab7041c003608006f7229708804e90d0f4004c114f84000208006bb0045108058080d783008040807e,
  0x8000df4c6a94801e08005810062708134080023906c2f880600813a8100195880d0080086906d1b88012484f2c00140808a6d0009c4802805669400300d13040002080085f04c478808204cb6c001e080019901c908805a08002830095c48090052614011c12f49c00fc5fa67c0244080008308001250f65050428a66a7400640dad9c0044038e0c002408018d1067a54800a0800209055a40800e080013700d1e4801c08004c1009f24805a0801511002238805a3bd7ec00a225644000240bd738003808039a701df4880720c41ec005408000fb08001a501fd3d00480ccb9c003a081ce9d000138813808029bf004578800608000b5080019101cee5004e080a3a5001620801e08008cb06f2948054086e2c00560808ddf002a7080b40806011001868803c0820e55000170803608036b900040c8042030100006a08022e500438c8072d0390800860801f0f006094802ead3ee001ec08000e3ab06a8804e,
  0x85bddb00003c8002027c7000d008033b901329080207a2e50002e4946dc000601c668000808b438000602063c0024080e287004b04802e08017e90af578802cb2fab0006a0440ac00a808002d705d774807212727800f044b818047a0819cdb0001d480b60800083045308805a452824008e0cc7c8015c08064430131a080aa03a214000a0800955003228805c025c40001e3fe34400160916f8003208114d300334c802288e8d000181d7c00000821e530002ad411dc00340801a03001a4c80300269ac016407baf40006680000282f6dcc058080003d0410d080480816add0000c080a42a2d38009c9e99c003be080060d080073700351d00320309e0001e7efab401ec080108710d8dc823e08142db00027080240800371274c688008080da77002758803c081f205000d00801e08017d5004774800c432c340010,
  0x1b0740001c1b808801e60699e40084105c0c0078080fa07005eec800c08006f712786c8002080035b20af88809a6711fc006e040318002a08000e51ea474803c08009fd004c04803624e260001218229c008a08066890007a88030089e1a900006880f60806be1002584803a080a8c10006d8822e1cdf04032c08021b300e91480060aa22800d60800269065244802a3e0cb800c6155724008008000c529848480840803a5b00082480e4028eec001e025d50000408004a300a638804e33984c00420298980006cbc694000e089a0b700004080480800059080013703a611003a340734000c08006ad03f0fc80540dc3bc0014057fd40042080016108001c9038811002a0803bf5003f7c80160a545000326673fc06fc094c1ef00001c8034077bbc004a0808c8f0073b8805a081f38500058480f60807a2d0017d880580633d8003008000950524b8805a,
  0x7844400780816bcd0003b4801a08549470001408022080ffef002fdc80ec0800b51012a0c81da134f30055e7f5bb40154081c8d90017648018a518cc000201b8f80012080035f0110cc801c37a9c40020358bac000a716328002a100007f0268ec802408001af112b3c802a08003e52a40f88050080aeb9009c98802e0c408c01b808000f101abcc805206f6a8007205583c0006080ab9d00016880201a3dc8001c0800a750998408054080230302e908807e05b89c00620800fa7008338821c01bce0006608052eb0054c48090081b22d0003a480060837e800d608044450200348006080064102c5b080180806b950018c08032080045d03925c804608005a702d9f0804e0808c9f0004a4808043fae401da08004eb00c38083520800d8b003d5c80180802fcf0441fc801e08009e300303080481e32a0003606234c002c0952ac000a0802c57000fa880cc080d23b0026d08098,
  0x1b9d980014080b683001e1080ee08009710d377c8042080025fd37df080665c6fac001e0805dd301b9188008123e18001e0c4d12d0000048016080094d008f70845608000170b91548372046380014001ba000024d3d698002a95df4400be08005ab043e18800c08004430160b08002080a493005d4c80420801ca50adae8801837cdf80040082acbb00049880020809f37007cc4804e08020ff000ef8805e081bd2500008480420b77f8001a0a0954004601b078000ed64fb4003408003e514283c8002080e9a10013d0804c12292800020804d27027434807613e5b803260867bbb00002c84ae0318c0019a78671c00101af9ac000c0801ee3000fb48050080060700422c8018080038f24c01480100800f5900a08c8012080047f9c51c080200c4180004e15a154000431ded40008078b2c00c60778c0001881ce30000a080010f0526ec800c,
  0x52128002a357e4c0030086c25d00006c8014b170cc00281c2444000608001013ff90080269a99cc004e080ecb90005c880341967100050081d7cb000c50806abd19d40084019794005ca09124012c197adc041a0805c6f000790837884cb000040080028d11a78080309535e00048080044500c2d0808a020f7c003008001670262148026410c50002234a1e4001a08016f900b3f880040c37b00048086e0f30000c0803844d4f0001c0811ae5000288803611baf4008404e1140018957fb4004848b55c004408002e72ba284804209db11b00000880b8075588000c3ab8d0000e1f1824002808982f90000248006080183b004f38800808007eb91ac788004080092b04bcc0808a09036c700003c80d208037a9056298807225607400360803901000be880e60800f0d4bca9c8018233704002a08007d30029c88028,
  0x1124ac00120800bb7051030801403b6a80006080035b00b404800a09b8bcd0000188080c714280012ca1aac007608002ab0324488032b38a2c0024d5fe7400240800ce500193c802a01ed90004c03526800560780bc01d2598ff8006c080031302ddb080500800cb90ef690800608001bb080047f0112cd0064080127301b66c8060080007183a1448008080015d018374803c0821e590003648022080624102031080ba080022d144414805a10a77800720804bdd00cb94805c0540f4010e05ee10012a0f5bbc004e0241800062081156f000f3480ae0800a9955c2e082e2052b5c02b00a4acc00860b1830002e080db73001c1480320800053080063d03ca3101aa0564ac006a1424b8002c080093500fdf0802e680f4c0020071f44000a0800e6b003e40801e08078770055ec80fc48354c001e08011c50060f080b4082ef87000378800e08063eb00758c800a,
  0xbc6b5000140801949046b68803a0800cfb031c1480140803a63054eb4800c080021d0699c4801e080c4b700156880300a8bd87000008800607fe94001c08014bd26678480320d82f0000a080006704263c80600803079079344808c6f89a4001e02d2c802b6c86f3402e4080025100d43c80100844bc00d808001d300fc0c803c0804e85004c14800608007db6b7ba0804a3b4d6401120803ba5004e1880ae0801bc500204c802a083565f0006a8803c03e4c000082b9bd0002a24274400220707e801040288b0004808000a7080017f35e301008408077d500cec8808a08035a108087c801e06b0f800487ecdd80012080e65300062c801e09387800180b1c2800362540bc002e08009778ea6408030080011b03a6e080020835b6d0001c4803c0800f0760a8bc8082080059300282080540800305938c88800c08029a10005a0805008000b5080031d088b8103c408023630383288182027b8c0190,
  0x800b4700244c800a0803ed7000c78802a083724f000054805a08052b1008e20809008018e519698080d20bc4240014055e5c000a72bca0000c0d86a800a40805e690007408028237870000808f573b0000208016060e34006007371c000208345a100053081b0080223900c8b0804c0800b51011418801e029e14003608008f91de3b0804e0808189000d44806010230c007403f0dc01a80856abf0000e481560771f0003608005db00a31480300460d400080802bcd01dc5480301d87fc005217d9f0001e0800f4f2b6c2c806c021f54002c348574003408008dba31c3480140803af3056b4c809011d4cc0016080141b03d248802a0801c3d16d25c8050080202d01d74c800608002ef0112a8800a080033701233c83c608019db002868800e0801c550035cc801e08587a70001108042093e0d100001c80640a45e7b00000c825e08000610b119880b60d03dc01d208021d703a8d88174,
  0x81596b0000d8812608004eb017db4800e08057ef008870804610db5c010208002a5006cc085b24e13a40038a6abcc000a06e5f8001a0800151013bdc801208000c708001bb175101011208004930031bc82f4026d84000e05d898001e8d9b84002e08039a70036c0802c01d3c8002a26489c001830374c000c2dfba4001e081ce01000230801208004a301e7ac80160495c00068049030003008324cb0008f08030080018d454430805801a880005408001cd017c8880260259cc000a086e7bb0000788012080002b0800373069fe5001a080157d03f4608022080e6f300126c80c808053810003dc801608003e500ee2080020800cb300334480886a42ec0018080463900075c8080080006b0b4d84806610f7b000a825594001860800335080064d00611d0210087db4019e0805c2f008348819208cfcc003a08118a9001440801e01ed4400240800829009744814008486b30001248180,
  0x53e39c0030080085f00283c806c051e2400660d964800460420cc05d2080655f005618800a08001851548fc830e0e6b780024080c77300088080220800a7b00422480240805b250002dc80420800449017b508060515c70002a080006b0800295082c1500240a46ac00980804e530002e4800a080340f0089d0808c080051541e08880220801a7b012474804a0e60e0007e080b4e3002f14800408003e511b704801814df6c000808009f7055a14800a080055d2c83c8800e0817e5b00040c804c07632c000808007135b3624808e37318800500801039009f3880280800373008a488012081ce4700039c801e08000b308b45880246d1430001e0421d4002408001c908007cf00a795010e08001376c5f7081761a0ddc00360803d9d0004b8805208019b5000924804e08005cf06a69880200548f8000c377380001008000f1018720805008b149300004080100801319042ba0801e0842a550000548006273fa80090,
  0x806ebd006ce8803c080004308000c7307691001c080332b001a28839034eb5805ea08000bf02d694810c4b1974002a051b88001a080010f05619480b20800e27001140802a0800d554a552480020807e2b0008c8801202b624000c0837bd30000c4806013561c00049b589c001a08006410cfbb08006922fcc001214a800001002b920001a0fbe34000408010931d700c800c01e5dc0072080048100f768805605b25c0004082c02700087c803071e8fc003833bcbc002a080017520689080deb7e4d4022801e16c001c0800d850069e486a20b7e58000e8fd404001c08423400840482f4005408013df00da4c802a080004f080010d050af100c20800f4f00298c800402f8ec0014080144531af4480162852d0001808003fb27942080120800b0300b6c480201243c4002808ed7c003c4cbce4002608012fd008d58800c08011d10015708012,
  0x15a02c002a0803e330022508014024f280024080062319dcc0802230df8c00600800a3929d144807a087b19100002881cc0816207001b3080807ffe5000220807d53000a7480660800b1500a4a0803c08463b5000108806e1870c4003a0805c0f0032e880300af39800140804b0b00479081442a3f5800ba0333ec004608010c14e5688801203e91c006e6f9958008408007bb04a2408036080071f00239c802e0800139013998810224f08400900800065080028104c34504a60d899801c260d8f400941ebf04002a084df80006080a3c70055bc800608002b30165f080300800935113490804e06b97c005012d84c001c080229f017544807e08000431128608008080006d08000b50265d10058572a600014080128f0ddba8804608329e300021c80080800edb246c2c800c0804c2d036e5c803a08017ff27f570802a08051e3004bb480260806427003a30804c080016797f1288018319de80020,
  0x80d1e3000c48805406b520009208005990212e4802e0809793001e6080189756f000320e88bc00184fcb6400460901803000030802a080fc290010d4801e08001f321ccc080360801dd70708cc8020080023301381c805408009d904538c8042083bb9d0003e880120804b25043cf4802a086bd0d0000508004080006d5a2208800608504d700003c801e0fb5e0002a080071f00384c806c08002bd5f02448626515678005a31195400780805dc100ba4c8022a4eec0002a080067f04a40c80660812371000420801214a74400660800dbd0425708042080141b00966c80500aee2c00be08097b7008a9081a608355400167bf468001a0801ecb07aa7c802a0800a13008cf08046080004308000530a817500029e9680005808051a30002d08020080d6a5000310808e080188f0e9c0480260cddd8001e08001cd02179c8012081f1590000c880220802f2700aeb480bc080137b0081ac82b80a809402700800971001c9c801c,
  0x1d15000780cc560004e082152300079c8048233b9c0004096a5af000024805a0817a0b0000d8800e080074f01528c802271a5b80062086a6ed000064800c03b65c004c07947c000e080080501a938803020d898004e4fc06c017803b6ac002c0800d2100217480420801ab10359c0808a06696401983b6c4402580803c2900071c810608001cf00804081ca080245f0009ec803408003df7832f4800208003f14de24080300c7d200142080d5b50001d4802608010f10098908028082d2a70009c0801423d758001019f69800480e51280066101124003008064f9005b2c808008de1a900002c8016080006d472e30808a080016109492c8098080089b00832c803a08091c1001218802c08001c100a30080b4080051b016f7880340801b3119be1081dcbb90b804aa080078b02b1448252082a2a50009808024080116f482ba8804080065800060688ec003002a5640042,
  0xac250004c08009f50027d8804408002a507ff70800c080067f004fd88004083f1a50001b0800604419c003c08004bd015054808003709c000a0805e85002118801408ff66100001080fa09f86f100000c805c0800295ac277c80a8021d94010e0801c450046a886e408016bd002a708048081cf5b000220803a08000c1043554802a080139f000e28802408004cd034cb0805a181e9c001808682c004208006df002d78800e0803e05001514800401ab8c001a08003770eaef08004080280708e938801e12bcac001a0800a75001fe880180800bb93aa3c880520803f91000384801e028ed800543844e000d2081ddfb000264800e0800ed1000f20807c0806703002388801e08c0307000084804409eb62f000014801e0801a8701533880d056de88001e0830c3d0005348014411d940022098ca002c408001b70604c882c4173190031801a9a0005a080993b0003fc800c08012b31d058c80320800c0744bdf08030,
  0x801529069cd88024089a3000d20804bdf00614483e6080004908004190716c1040c08000d308000fb0dc4b900d20857a5b00005480360806265002988800e08001335dbb5480168881b0002408023e302dbb88012080195b01ae44800222aba00070080038b01f080802a16e51c000805d62c000c0eb0c4003033e9840094dbf18c00d4080755f0017bc806c03bb3c00120cc3e800480800ceb06db28805808ee28900001880c0049188000208001af01847c80240879d5300011c801608007f7004ce082c60a9934044440e3ac0232080049d0099d880b008057a100c418803a080004917fb8c800208025970212f08058074820000c084249d00007880026acabc0016080265907b6a88026080397d006d6c8010163f2c001402126c00e80802e0301d22c800c080012501f9ec801208011f51501f880120821ac70002c4801a2c82a0000a0801d41006c3c803614646000027ab82c0126,
  0xae304018a080f977000120803c080f11b002a4880840800a570035a0806e0801393046c248382080026b00cfc0801a3349b40004cd95b4004e4b2d780032081c8530000dc80181b316c00421e7030000c0802737007778801e08070bb002024801c0808d7900030c80780800be90265d48030080025903bba4804a0800313006a608012080545300995c807c0801297000dbc8006080004f08000fb573169001e08009a3217dac80021ad87800c4917790005408000612d38e8809602cb2c005608000b3017bd086b4a9e0c80082622dc400085c8ed4001c08001d301a3c480a808184a9000aa480240804a450082bc808a50ccd0001e0ef7b400080850340052086760008008005031965e08036489d1c00060bbaa800588309880018080258d000e28800251add400042dd0a400c0080015140fac48054080110500699c80c60e3c28001a08008bd0147ac802e,
  0x8f1e79000014808a0229b8000a0800509003b348006080094f00226880268d253c010608000c71a2d1080500cbb90017a0a018c006c0801349003b24801c080139d00b4fc801e0800067350c10800609ee5c000808095210106cc80a00801f0d00264c80ce5e0ce800cc0836b710001c080a00800fb3005580800c1dd7f8001808006f10387a880f00809c2b000918800c080001d08000250ac441032a080062f0708b4809e1a8430010008044bd001a70806e08506110000748064089875500009c802682d2c0000c080b0e1001e68801c080000d1c97d0808c26a0280184059970003c0a7238002c0804eb5000980807e080a987000334808e03faf80030024e280176469694008a0808be10005f88034081a5690007e0802c08009c7001eb880a208069490004c4804e2d92f8001603267c005a08009056a2d68803208129430000dc800405badc00780802a8b0045cc80ea0766f80212,
  0x80009708000ef03b10100a85eef9000c8080013d5ae3e0814e020c64044c23711c00c408000592b4bec8002085a20002808104090011d080201233d00028080092f00d0808080080006b4d0a8080360818233000224804c0393b4014c53e7d40006034c4800a66770940078080006508000e3079f8d0092127988004632580c0048099462f00000c802601b4900016080075100b91c8002080045500cc20805a0801169003044805a1c1f1800100837b11000528803c100003bc5832081ee08028970007ac8042080003d10fb80802808002a101f95080d43f97e8030a07dd8401fe08012b30119b8819a0219bc001804aad400720806e8900035080280801003245a60803cade2a8003e110a94001c0805f9500b90480020807b9b0145f0800c08006a396e96880640804ed1001b90809643a5ec0024ce3ae400a408009a30041bc81560802ea50016d880b2081de6d000c548224,
  0x8028670047b88002092bcad00001c80420802531076ab0800408001f704195880561a4fac003615fb9000a808011c31b9e0080d608127b70003cc80860817891000148800c04f970002a08002dd04c04c807608003df017070806c080ae23002838806010000bf01d89885b40801a3501585080301e2150000a062154001e0800bf5035640805a05943c005c1a924c0088080481d000ec48026026308001e23761c00e85277cc0012bb85e800381349c800180801a4d00b07880220801079002b7480120804d950102c080540c13f8004a071234002208006a1004bc0800cc3bc88003c072c3000680854e990002e080a007956000f208046df03927480ea070b880010092a18002a0801e6d001a94801208000290d1010801406bff800040812319003c608030081177d0018c08050082008d001460804607833c005609e57f700000880069b8f9c002e,
  0x6cfbc00520dd5e0000e08000a70962fc802491099c00481a196400c0080474d01159c804203932802bc3299700008080229d0d19e080180975a290000108030080008b08001012dce9100540800a9900af88804208007c904c57c80720803455001c0080e40803b7b02dc68813205642c002e0bad08002409b730005408075fb000888805611d1540096081ca5100019080a2080016f0f1b0481ea066f78000c080bc8f009a80800807a750004c0f6498001a331eac001e0800b15771638801c0b943000060830e9500084c800202242000ac0807dd500604880780825a9b000228807e081add700081c856002e45c00580a4d9c00c0080157f004f14800e080016703ef908006081e26f0004fc806a05aa50002c224528002408a50e5000050801c15c94800b00642b801182abdd8009608000677cc9ec811c0806cf500239c800c08000c51e5794800a,
  0x1b7c8029c08001eb028ca081d408012370020f8802203192c00a418add4001ecfaf70011a08039fb0039bc8034080019902577c8012077010000e088e5c001e309ad800060287bc00220551580018080244d0d53d8800c080267b0393008048080373f043050800c08f1c97000018800602ab34005a20e158003e0eb28c01140acdbc04a80817e250001a4835a0856831000030800209c3c8d0000148004080160f06d5fc8074022024005408005c90231dc80040c6414002495a33c00089bf5fc005a0803373000ec0800c08006ad00dd48801c080024100a8f080300944d000a4096d28001c080071f00fdb080300800527dc2f30804408052b10033f8802808912110000a880385088f80018080044900f2c880820846ac5000054812c0808fb3002fac800e05cec0000c03ab08003008033790008c8800a080010f08001911598dd000c080ed8b00066c802c,
  0x5d453000180225c0006c08000a3c9130880a8080019908001d301df89006e39682c000408179e10001ec801808556fd000054800220dc8000480729500052895cbc00129bf388006c3de690006ed95e2c00046c26940044be54f4004805fa94001e0800377148bb8822c08002ab20d3c08036026f1c000e4efde8009c08000b5122e00839680305c02640802e0300076480ea3ac53800280801021005b38803c0802acd0011708048080201d0010e0802a080092500294c8042111d98001e0800f671230b4800e0825723000170804202a40c000a028b48003e080056500427c80120b91e800220825bfb00018c805608001250718488070369048003090a338001a3b54e4005e20a4080018a6d508002408080410004e0800208011f50faf3c805e35172000562ec73c00160742c804ac5c8510004c,
  0x1ad554004c569e2c006208089ff0018988042a17c5c003c080006b080009703b2c50006032bc000f008dfe3d00002081960800fa70a01f480200811737000dcc80a60801b590c8478812208056ad000d4c80ac08002230263f4805411ea34003c0857f0500009c801a08002a5006fb8805208100b50029ac82ba6c0160001c080101f199d28800608016e5001104800e08018f50606408036080285b000f5c80ee080033703559881da06c4d4008a08047c3033b708008080141b0560e080820808b2100029480080800c6d05a01c800608004b1010f0080f608005d500b0cc80ea0800af102bdc080642a577800c602d15c012e15a7b00010080080f0734108036027e1c001a0800eed08705080e808021d7022800802414554800020800407988ab48012d6877000222f26ec000208000e93a1ed8804e7e337c00d00809715000a1480080802653000a3485e809d7bbf000014810c0f762c004a3fb0800148,
  0xedc0c00ba04531800020495d400121f5500000c1e2fa8000c56c41000660800b510038b4803c080c71b002b5480ba6f76d801fc6d1b2002ae0805f470006dc8006080007f766bc8804008b0a4900001880500800043080038f1bc839014410acf00060080452b00fe3080b438c1f800242409a0000a5d3c0c006c43e534001e09a428004824fe28004ecc443400b008015650011a4806a080006d31a628809e08032c9000cc480c4080384702561480245f411400080858b6b0001248024032464001e08009550c76e8801c08000c108001c101404100628b9bec004808079ab0018348016080021d00c0c0807e4fe87c000208009e3005e40808a01c00c006c2c3564044297e6f00054080082300550880140812733000f80802a7e8d04001008000596876e480a88df9cc000208003b94f8c88802a041c84001e0801d350823788042,
  0x26b08007a05b444001218937000340800d3d001848803c0b745000060801e3d001a7c805a646b300020611a10000a09b754000c081281500024c800e572c38009c08085cd003b908508080002b080004f05d0010074080bc5d0017a8800c080004708001011a9f01004015648000549896b8003e0954d83000014800a0b0298008064e338002e0822cff00048c804e08004810902108102080156b00aadc82a6081b163000c00802032dac0000c08008a50078f880420800f9500113c802e019e180050082c8d900047880100f1ab80002141d7c00b40a8154007e08002956ccda080e2080619d009b3483aa0325a8001c080030502139080125e1934002c05f3e4002a56bd80004208e697100001480520800049224aa88056080c005000184803c08004630800653008a05002a087c8fb0000a080820800eef00e2a48072080177719dfb880ae2964fc00421aeb48013e,
  0x800059b99e0c80180800eed003cac800408023f90019a480320800c5f21f2808010080020b0ab7e080f0080015d049080805408001c9027648802c01c280003c18cd78001eae5644008e0811d650001508006080062b58eabc80ea0800db740f4d08032360f6401b40224ac03900800265005ed484e808049b503d4e4800a137d0000060800acf0053f480080e2e34001c03645c00200807d7500475c806408034af000a74800808000e3015a04802208038650008d08036089e14000e05f4b8003c91cff0001201d3e4004608000650785a0801e0801d4b011c4c801439a2740076085439b0001b0800e25184c001c150414000208b208006c0a5e60000a082100d00021c8032095f7f1000028800c0de9d0002a080136d03616c80720802ff500396880701f600802fc09568001363e3f7c0062108f70004207301c001e08028c10008508004,
  0x3218a8000c038aa00024080023905ad4880780800d7900bf68801c9db5d000741c5ab80006083b785000064802208010c15636b8802c08006650054a0800c0805227003818801833c9280046af707c00c80d4a5c003c04580c00240ba3ec00720803497001b88808a0749d4000608004cd01f8288006071e9c001e080076d014510806036d210007805ff000018d46b70002e04437c00501b0134000a08001910533408014081ded30002f88048080854f00df28803c0800c11037c70805801e5a00018113970011408fef800fc1dc25000140807a9b00701886e8080283d00b748803c374e200084052218001408005fb0660b08006080266500140c801e0a8d78003601cd8400120800617010108805a080035b47b10c802805850c00fe08025f9000cc8800407a3d000383a01200022080142f00192c8020,
  0x39643000400806ebd00ac50804a080b9f9000d04802a080075101b6988012080055708f84c80280815fd300018c802a0992a000260347fc0220102b34003e08121af0007b886163711b40008ae412400d6082d10002c30f7d80070443fb800e0049418001c08001011c6680801a01a8dc00420800dfd1620f8805415bde0005a02869c000aa7d9a800020594d4002208088fd009bd080120800097039084809e08001b1008b10804636cb940036240fd80008063cf800164d09c40008d99c640016080009508001b703504100ba029d9c0026251c8000240dcec800040260d0002a081612300065480320800a93485008803602fb94010c080949f00a37481aa0803167000de0811a08012410023dc84680804bf7006c9c8108025d94001a08004d500626880100804f3f002da880381c5cc800403448c80008,
  0x8011150046f080f001f270001c08002231ea0088018080067f1f3b18800c0800313005430803008089b30029d0801e08008f5211be4801a080017f080019103140100340a02a8003610d43c001a48c03800160800a21003474801e04f0500008080f06b00118080360aae54002408001df145ce48022080008909a7e8801408000b5035ce081720800e1d001f8c801e218640084811b8100036080394100149c801808015c508061480106fe10c00d4083c60500017c80520717d8003c0800dd5083610801408019fd00cc28801c080ac6300c3f080120802e1f000984801a01bf38001c080244101a340801e080f59500116480020800f3100290080100824be70001e08050047a40006405cc880066035c340026080ada1004ba08016036e1c002008001990139cc80100f272400e008017330021a4804eb1de98007010000294cb408809c0800d0f07116080720812cbf002e44804405d0740012,
  0x803925037ea88024275790000c080056508008ef002ec900420802e97000d2c8092085160b0002f0802e9043a40012080006d0444f080500801f490009708028298c80000c08114490048a8803e099b2c004c0801fe703b36483121a6a90027c080370307e4c88284166eb0004c08057d1005e388014103790001808026290013c0801e195f040042c320800066081b20f00158c8060080404301dd14800c08ec6e30000148094080201b00195c8018080092f051654802608000a708003cb03da69004e0bf5d19000004800c75da14003a08034ff0004508002080ad4500229c8022080079d0058c8802421c7800020080061700af40801071c520001a42e63c0094081321f00183c80f008006fd00f8c48146080a5e300023881a402735003d60c9edc001402f60c004864f9dc000c080a29100a724804208334c1000230801c0804c79002958803c08024f700576080420ffc0c003608028bd0036908020,
  0x81c8e90000f080360800119480fcc80260801e6d000998815c22e3400142080191500165c81a6169870007e05116c0034080060710fee4800250a278004e03cac400282fd3cc003c080035b8152d480980606ac03060821fa1000238800408037a906b16080060800b7b009f84803834151c01c813c874002205c310001e0802a4f01d82c805a080065b0872a0802408000654b74b8803608009352c2ac4800e08014cb0022d08040058290006008013810131708014080794b000788802208000590e643c801e09e7d80044080006b04ef208012082d9eb0001c480a009f594002c020bcc003a08006df02247080120e9d0c0140430bdc033a0800a636e83f882de0800a9307981c8006080016f080040f033f71001c07b9d8008c0809113000b00819608009a37509e4801a08012370515208036044524005408093d7005f2c800608001a52ec280806a023184005608005d50299008004,
  0x11270c004203e788002a0899fbf000074804604c1b80026080038f00f53c80120ac9911000008802a1a75d4006c0803b1100c31c80f09a8e9c000a08000431018988066080085305148c80960800cb5199bf0806e0c1e940258207efc02ee08002d7020b4880d20d27e4001c1a2e84003808276bf00029c80280a077c00120850680062080017b2789cc800421066c005a02fb6800180810f03003708805408000d3013b308030023550000c0802e79000c4880660800a6f00395480f803bc7400ba0cd67800160806dc100819c805a081421f0007f8800c095490006e16f0dc00b21707f000f2aef2d4017e08005810049b080143fc428002237140c002c0803ba70006d480340800b5d002964803c02aa8c00e6080007f080017b1f780100400800b99004c80804258712400620803749001be88094153e7000c80b6a800028,
  0x8004430058a4803255958000640938880146132f8c00d00965c401a00827d390000ac810808029d50b39cc82b808014590019e4803408042890516e4806c8c091c001e06771000600bdf3000140d2d88027c080011508003b903e03100e4a6791800340800c5b0be8c0802c0807eeb0005f880100802da9022a88804a080075501abf4805453a9640052019758001808040b700cc78801e1c962c0042080c02900025880d4028930005802bf20001206fd2c003608002c50227d080064db35c008c08008690e416c80b805877c0150080063d003aec805408b609500009c8426084c9e5000198815008001fd487d5880080803a31000b08801e0800097080095f01a69d002e0d15200014080df850008a8809003b2e8001808004930749a88012053f0c00943b09c40068080348102ab6c80a6023f40000208f422b00001480040805a950094ec801e01c0f8006e,
  0x3211b0006c08000610f3048802c08004cd0067a08004506958004a32a9ac0064080044f06a43480200d4a7405a457641400841eb7fc000208004a3283258801e11bbd4000a080010742f318804e08000e308000e90c9325001e080a7ed004380800808021d7008810804c081a20d000138801a3c27ec00640801b47008034806208157b70009e880280808321000918807808009f5001c688020080099b04d918801e080bb97008804802a08006ad21eba880061b06a400100805ced0013d4808c08021b30048ec84a409d6dc01e0d2e47c0052080dd39001bd8801e080711500024c801808004fd00423c804208018d7004668801a080023b15b0e4801c0f7e6c001e0815335001c80801808027c50021f0804e04941c00a2080100301ac1080e6153c1401660836c05000528800e080293f083e04803ab61be80020080493d001fe8801e0281740006082d1ff000140800a080183b00227480d210000174b81d88012,
  0x800cb509444c80061c6b600054080035b004938802a04b2c400080800b5d058874808e080092b01ac888014093a96f0000108042203d5c0004081171300032480300800139067284805a0800b89001cb0800208061cd000a1c804008017f50e26d48056080042d01e4008028080002b080016f19209102a6b899ec03c209376b1000020801cd14588000204ae54000603ac280004080033b0107d080120823a4001a45d0e8004202e72c002452565c00ae11677001f00801459000c30807a080009708001df03fa9d000cd086ec002208004c1040f2080320800b9b2d6934812c1452ec000a0800aed0225f0802c47aaa8001008081b3000318802408003010af0b0805414c928001e080374500c09c80360800371019200800808004930054b08046083694003e08046c7000608806a07f1040066080206300322880e408002230d7e80816883b9b0025a099b24000a080b8550073c8800c,
  0x801f75003d148056bb274000188617f000180802773003e6080540805ae500035880300803bad002008800c0801f0f00b840803c1f02f8004e676204000c080217300070480060822ae90002c880d2d7c84c00cc0c8ca4017a08001e728df98814e08000a702112c809c08003b3094e6c84e005a8040072806160006208127a3001b4480160806b3900603080320852dad00002c807e080021d00c790800603560c002e080094f14368880260882c400660800f7f0036b0800c1a4db8001034bbb800025887fc007201df30004c080007f09fee880200800ed5001148800a0807fed002e8c806c080017f32e2cc8030147b94005c0845e4005808123410003248086080013908001f7011ed9015a0802b8d01452c82f0081f363000104821c027e0c005a5fc5a801362a47ac01ac08007578114d480241a3b84003048440c0076556680000208004fd3a0d8c8028,
  0x90b2c00600819b2f00071c80704bd82400e4080b647001e3c820c5481f4005408079010025ac8072080916100092080060802063003e2c809608000b50b7a78809c05da9000f6186424001612d4b80060089365b000018804a0d7ddc001c080177b00990c80361e8a6000447d00080010080a3e500db18800e13f7fc000a08009d92d05b88020080150b00261880b40df96000400801807006960810e09d07401aa080bb5b000210800808000bf053120817e0800aa9001adc80060807b4f0080e8805c085ae0003a08001910152ac822802849402d0082115700015c8032080e6bd0000f8801008000a73e50c880c298f75c00240800a810d7f6c80240800e4b002bdc800a080037712e6d0809208008dd004ccc80c664d320005a0e89e400a208016e507064880949456c0010a080406100caf480044d33c4001808001eb35dabc804e7fe978000c0802033003cc0802a,
  0x22260000808014bd04d3f080660810f79001b148048be402c0018045aac0190ce7f6c000e080016705438881f008006ad52a29880500861980156080078b1539ac85a43de9cc00063cc738005c083db3b000110804210a20400161f8420001441e538001226c9cc00220803577004b30800808003fb02120080283d545000860802e2504525c803a056610000209b48c00040800be1002dcc800c0801a0300102c801e32d75000440800119023a9883ba1b9aac0060080933d00037c808e080010d1a9988814c30d1200028080dc85000e70801441411800341f3080003608003fb5eebf4802a080006b0a5b40801e080002f1fac3480960807883001e78837a3d291c0004080548f000c9c80084aa65c002a08007bb009758804608000670801548018d266b4000602fe50003c080008b03e1188056096e4bb000014808e2b68f00002,
  0x14c550000e080179b008c5c8096439f4800280d1988003c08002dd0138608020080271702bba080100804717003c008032a2694400280c527400200802a250410fc83ea0801ec501e36881c208001b105c8fc80b806fc9c001e082e7c9000198800e480c64001645a5c0003c01b7080042080af270017ac80080398ec006a0802b7b052e60807e08038b7001a048048080371b00bc048152080a80b00b630800408012970cd4b8806c081690001a08120b300047c80fc324254007204d9c0002e0f65f4003e0800e8f025e88819001d32801b008002516f6a688420d67a18001e084464b000294800e08001f70303d0802408036b9001c48800a19a2bc000e0af6a8005e4f61ac000ea2ef80002a0807e55002a2c808abf5598003a16344c000c0813a170000cc803e08005fb085c1080240802f27003868801866dfd8000608009eb0156bc8016,
  0x143154003208044fb000878805a080b4350003ec800a0807a9f000a208006080028143986c8092080059372547080480802359135da0802a0b06d400221023a8001408060cd01f4e080100f120000120259d40050080037700fdc4801208739fd000028806664b244009c09a8f4011a08082cf00316082aa0b68a401f42855bc003008c6a403c04ec794003a080002522f17080ae07fe6c0006080022301e2e8804a3872bc003463729c002c03a964001008025b10034d48012081ad1300033080380c9560002208a3840042701058002a080175d00657c8044aa8ef40006019d500022080048108004b100a825001a0801069460dc8801890c9e8005a080824f00028c802804ebac00060805413001db8803c03180000720804723002d5480028017b803f00801c190029c8802e081a7e50001448018224cf40002052b98001c,
  0x800827002fd8802e0246b4001a086c36500003880761352640008080040f008c8c800cc297f400480800cbb0489ac809c080a41d003bec80340801a2d09ba84801ecf00d8001e0802ba3001a1c802408005db173ab4810e255f78008c0895a0500007081244ada08011c08005150343d080e2080061f0a13c4815c0a055403482c274c004a08f135700001080060b932c00607d3bf40004083d1bd0000fc803c080287500b2ec8048080023b08003f501c5fd00546f803400ce080006520b9d08090081e8870000b080940800c5f6f0588806208006d38538c4813638e0c8000e145574007208005ad15893880245ed690003051e2f0003401d298001e080018d01305c80240811d5300012c803c0805a9d003624801829b3a400e4080849500ef3483c215217001d20800745054ccc8036060a80009208070ff01cd2c8022080044900f6788018110e98009001cf68007e,
  0x75af40001c0800a8110fd288008080213500b6a8802a093249900001c813e0800ef9035ae880120800283080083f00691d002a0a0a50005409bd8800540a6a20008e9ef19c002a0910b8d000030801e080246b006b64807e2e2e8800321c5c040048ae9214014e0801fe1009348836c08002dd008610809801a3e000ee080dea70009248168882da4000e13fe88005805203802581aeff800329193c40042083f36700049080280800e5d006840807e08044c9002e5c800830068c0064080159702991c800c0800d3d0014c4804416c2ec00065084c0001e2f912c0042080065312a600813692a2940024080103932e59c815808019a9001aec8024080074b1db654803a0a87e0021208043f900144480cc080037124e50c834e08000fb36f568806a084128b00033c80500856677000074802ecbd018002009e4c80034080028d1c2db080060573b400b6,
  0x800bdd01c2fc8006080043f00e9e880142478e00070325980009e2f42d4001201a5a000248fea980018021518005e0b190c001e0801e71000c9080d408000c7850b98803a5c2aac006ebda83801780b7bb8016a081a68100058c81722a29700548092d80000a082c19500006c8026268ea0001e0e83640018146c3c002e08046e50011588002080022d0077cc80060800bfb3c2d588066080dbaf001964800a0f3408000c080009d023c1080481083c0000e080fb0f000964806a9f89d0009008005e701ebd0817c30773801741fb350002808001332f5080800c03b3e8000c080366d007230800e03904c003c4f13a404f81cb074000a08005cf03cd98800c080505300426080a808000f11dcc70804e08020ef00885c80c016e2ac003c0864fc00aa7aba980034080001d0798008012080005975dbcc800e,
  0x1e17c00044b9684002c03977c00640804e9b01cf44800c0800989001e3c805008001af043bac8030080095500193480400800d2d1eefac81040803f3d031624801c084b35300003c805c080226300365c80a60800d8b00ea908110080016709a8d083100800da35c8710801808008830922e080b408083d700082881b205f764000c033934002208000bf0942d880d4122ff000781ab120010e08008a50123f4802a118df000340384a8004a12bd8c0004080634301d49c8074080cb35000734806457825c003271bc28000a0805111003c9c800c08006175051f48084080e56d000534807e080069d0670f8801832c1d8000c0806c670007e0803c06e598008c081d6f3000950807c0823bcf00067883f216d9d4016070cc2c0108080017f00d4dc804e0817317000198803e08026ad0f235c801c04b4440056080375d00afb8813c080040f126930809e02054c001c080098f0044ac8054,
  0x8016e51d17448054084278b00018c80321e184000280800445007470803008bbbd700003080ba237ad4009808013bb00c01c802208019fd1cac8880500801a69009fe880041b7500002a089d20500003c80440866acd0001e48144867b24037808000bf08000c10276dd012608001bb0287208222047c84000a0ceb08000c08006236e4210802a080128f0066548014046144001008f34f900003c800c0800a130020ac802408000e502cb2c804208000a308003a902e051002c2f891800400cb4180056157c9c00720805e850062a880061662940034715e6c006608011fb00d8d880260800443005dac8054083bd1f0000948036cd2778002e0806ceb000cfc802c04b48401180bf67c021c080010f00e7fc8336080109103246082b4082eec100027880340802653001530802411afa8001408001a30091a0803608018430e69cc801c31cf74003808831b30000bc801808030010a82cc808a0800871003f98805a,
  0x5ba6dc009c05d69c002a55a01000120800e2f001194806e0806c650009b080d6081342d0002ac80363fb3b8005408004637a0bb0801a0813feb00343c805208215470003488012831204001a749ce000a8080028108005ab0076f10016080160700750c80560596c80112b64e04054e5c5e88001208000b507880c804e0835c110001e8801e057884001608003d125dcd0801208575330001bc80180846967000054803c08001b1b4caa4800608004078091188074080ce7b0004d0803c0512c8001c08007bb031c2080020803103029e0c8040080156b17b35c800e080002f3babc0801035e3e000240804ecd000318800eb81524002e1ab0e0005608ebc0700001480fa080008b036240803002ece00086cffac40138080247d000e2c80c60801acf04154882a4025050017c0803383030f38813c0804c1b000de0806c0cd2d8007408000e308002bd00f8e1007e080071f1803ec803009b42c001c,
  0x18d548004205319c00080265240066080139d00642880ae02c324014408021c1002c2c83940805e3102807480242e8f9c002a08002bd054180800c025e480018ca024800320e80040004146c4c002a16210800a4080c6eb000970809650874400fa0800d4f02e2f0803e03774400be0800209043e1880e408d96090000308192080003b08005e7079eb5002c0800de505c4dc803c08024cb066a348006080150b037730803608000893159c480061742d80090080074f008ee880363819bc03c00c877c02820974f3d000028801608099e5001c148042080028108002e3009b8900381467f8006c0474b00010080be2100051080600867297000210805a0807d77004c8c803c050d3c00060800443007788804a08019cf008594802801e7ec0026155f78003008119e1003db88174519f400192090c4c000a08d8ed50000188050080214f008af880220a75a40024,
  0x8883430000c480068ac6e0005e098efb700000c801a48f2b0001e050f140192080dae900071080ac164c5800120ef8ec002608001a35e3eb8803c08007bb01789080400803e65030510826a33df1400423526f8002caa8f6000420ac244007e207e6000040800cbb066408800e15d8ac0042080051564e008801008015b501459880900b7d380050593f68007c24eee0002402f8f8000e1bab4c00480644cc02d608001510800397013c41013608025f90a2774802a08001cf37d100810a164d1404ba32f358001408037a3005f9080364b3a7c003a080036d02a9908050080047f2d9f10800401ba98006e08003fda46254801002afe4000c080628d000264802a08332fb0000608018080033d041070802a0800e2700486c804e25d04000423ec90400ba080e46d0048a881e205072c003001bddc01200807ba90009dc802e,
  0x8011d1000fc0802008000bf9224808018089830002201bda40036c778e0007e080122901d27480180800e59001164800c057f840068081b15b000344815a09b29800560800a971df72c801e080109d0630b0826a0821b0f000be48066041d70016811a58003fc08023dd10c4a880b401e320008a0804e950252048034080214f002094802608a51c100005880040805dd3006ff08006080169f1d2df480380e9e3c003a080094f001aa080063b1bac0014082aaed000164809a080dac9002598809c22674000c0080001113fec0801e0841af1000294801208c4cc7000060803234e8e4000408004eb04e8ac804208412af00015080183d62c000a8080079f8967f0809608003fb00a35c82640801c73003ef480b601f750003615484c00100801de10d439480440801afb05902c8370082f2c01b0080069d0028a4804e08282f700006080260803401028c6c800c080322900b2048010020ab40038,
  0x90af3300001880243f87f000ea2c16e400260835b370005f0800a08009f5003ad4809008036e30767ac80900800dc900d92c801808002bd09008480440801b37006874801c261054003e506770016808001af093bc081bc08a370b0000588148056058012008003590061f881d403333000aa08124b1004334802e08002dd0eb920800803e8100046459a4400500800407004ff48058084dc030000b4801e08160b1000ac8801290edb4005c5275c4001e0800259c0d96081060806a69000534804e2886d80012080025700b184800c0801d7d094c14805a08c028005a08000a307a4ccc05a08023530302a0800208005ad09e98c806c7d549c02aa065910007408005d548c9c8814408bc85500004080340803d7900fbe8800e01b5b4002201c1b80060080075532ae28813802f7d8014008007cf215138805a19f5640012080366b005c50801e080973700076480f66ff1d80004,
  0x24280010008000830b47808048080f107000330843e14df5403600335ac000808008f908bb148012087d009000080801e08001c1136cc480061e7ad8004e032dec00161051b00038171b00003008002830800409006461005405094800460494040024096b64000e40ec68003c03bc5000100801d530009f080201f2250000a211434004a04b4280010031128003c08008713f4530802005db30000c08c9f85000098804c080010104740080e65c0fe4000c0800b7b008ddc8034080be8d00014480560ae9980198080037312b198804203877c000a9cef4000ea7046dc002a026688008c0e060005d084eba000b4031078005e229524000608289ff000510803c0436f80014080365900e9b0809a08fec890000248038080540d028894801e26837000100800527005670803201afec003a,
  0xc70814000a07e690002c0801bd9002308801e08009050d173480163059d000120800f0d009c3c807262947800440804f7b01c66080702030400038082171f001250802e080082727329480060800a13001ba88036c3938400ba085ea800540800f4d001ce080740801979009d58836a080057726c43c800608006a3424b1880120c9a8c000608175d5001488802418e5200012080219514217c8038090c14005e30b9d0003c080115f002a18802a0c0c9c0008080ad65000c648052112bf000ea0fdfa40056080008b080ed08090043ff000b4070e8800d60800955001b0c802a6f2d1800120800049034c2c803245afc00028080030101a670807a02d6f40040080030500735c80300801ea10383dc801a08685f90000588082081345d00063c80de01fe780014080008908003370f8981000a08004430f911480120800bb901ba38800e035fcc006403047400f2,
  0x8004ff1c3e14800c08000e90164fc8024081357f00087480880800cb50019ec80e01d6f2c002a08078d3015e0080040800c2500d518805408009eb003a50803e3fba74001802629c004e05036800b208025cd01557c80a456d33401205ea354028208008ef4fddb8820804ca88009c08067790004b08062080694f00ecfc802808001759d584c80680802dc50059fc80840450d4008208001393bf0a080a401e2d800ac45e34000c24c159c0010080002f21a8cc8012300a38000c080833500e2e0801829d9f0001491f8b8001c0800509003810800c052b780006080241705fa3c8050080617900ed1c80a0080cc590007bc8030a4f72400ae4d2770003c080047f3128e881880805e21000a4881800800ffb005188820e0a8834001a0cf5a8001c080019909630080d2100000bc5ebb4832c080268100376480de0856e1b0000588078125d38000a08007d3023b448020,
  0x8000df02ab4c8026563978002809b1a8014c02e510002408001af7ccfb880220800e2700588c8006080011501c90880140801181038f9080180462a00004033d080086080f7f100037480300d3aa4040603ab6000800877d1f0000e084a20804d2900057c801283e218000277f0d4004e242c98002451a4900042bc5bd4002e0f89d0000c05ce3800020800133080013708c115003aaa62e00096080124100906c8060a596cc00020803c4f03223080041c561800b4019f80001e5a1704008c0801b55066e0c801808114df0001ac80a60800f9500165080a4688408019c08033830069f08086095d14005e0818b9300037880200800e7100741880340330c0005a08c32c300002486c00800cb900486c804e091249f000030800e532144001c080a52b001eb480020826fb7000428804827b408000a08092bf009d74801aba6940001e,
  0x80095500f34080520802135040bb48032080595d00e8a880760800685004914800c0800047209d9c80184979ac0012daefe0007a085c76d0000d480a6080002b09c36082fa035b8c00ce0803dbb0005908036080670300721c802a0800dcd006f5082740800fb300907881e8085af950001188030080d687007fb8801807449800460b547c000208021f5000cb8801007d208008c08000c10b0cc0802a08001a30cae3480247c5acc00220804c21004320800c08017d5072fa88086041df400a6080ae6b002d308006145104007a08002d763d450800c0755c800e2080015bd0032c8108da595c02c0080095f38fe4c81f6098148023043299800220803dab00123c803008003a96bcbbc80025edcf000040808dd900c078801ab2021c007e08006d908008bf002cd9004608002c55ae1b4803c01cee4000808024c508845c802408dae4002e1b2a6000200a4020000a080013d00f1148084,
  0x37bb4001a6441200054080c56b004928804008000a70286f880140800af30052f08006080120d0af8f4800a0800139080059f010711007a1d4854000408001df170e14804e01b7080056081afc00962eca8000600eef4001800802f0b07d6c08234082b4a700035880880836a0d0007c88056080e02d000b84805a1223a8001008000c7048be8805408001bb009a20801e080191b009b34812c05c55c006e0805e4501697084366ceba40024080025904533c803e056180004008005ad8e2f00801a0824001000424804e082b7210001708064076398001860a8a8005008f3c80058392e9800f8080ce47003118801608045f7014eec82520801085006dc88044080011b0336e0805a0286e400a6820ce0000e0800c83082a0c802e54fe880018024ca80030080052f00d368800e0800ceb0056248024202c7c003a08004074164c080862058c400a209341910000108018,
  0x8001eb2ac668800408007b55a26d080560800c410d5d84804c080c1090031ec801e0854d00048080009d0b2140805c0829a2b0002c8804c08002811844d080d401d64800b2081fe4f0001a480e008052ab00e91480e402900c02d0080024b008b34819202af28000aaf91f40050031dcc001003dd4c007208040870004208012095ad6b00000c80b08f059c00340800c6d00ce048018080041b4ce4bc801abb03f0001c080214f003108800c01e3c000e40c520800185bd058006c0fda70001e19bb1c0048082ffe7000174801a08001b708001e70561b1007e082508d0005cc80e208000610800223054ab1007a087918700002c80c42bf4dc00f608004d500766880ea0805b2b00084c81140fce4c01ac080a62500022480b215b850004408010930093388006080220f00155c801c080346900426c80ec04436c0016080001f080021d15aa41033c08010030011b8801e0801069001b84801a08011a520c9388022,
  0x8000111bb274800c0801cf303f15c8024085a80500003c80865271e00108023990039a08e29c002008038c9003cec80340800971005ff4804208026c30249f0801201d28c003e08001c101441080820800977003084804a081ed850005d8806c49ece0037c080014b02f02880c602dd8c008c08b9bb70000ac802a0800a7f0a87308024055e3800120b944400463935b80020080431f000398802a0805bfd001ed48088247794005c0805f630002e48064080276d062ebc805a1000017db5a60803008001a3018a80802a09bb2c0012081528003e01f52c00900803373034ed4801008005f313d2ec800e60a49000a82450600028053d30003804b1a0023a0801c7300217c81b00a3a0c059e0ba7500018080043f509ca08048358e9000380801ddb0069a080120863fe500002c802a08030cb005938805e0802f29001434803c08073c100104480380a2b840036,
  0x835d350004c88114080006724f72083ba080016700f35480440800d8d678e6c811e08096d1000288801408005990800607004701001e08616c300016c803c21eedc000a0800935004a28803819cb6800180b1339f0000088054080030197f5b080300807a2d00343080a23b17f400426cb0a800040870e190000c0803008030c7003de0806e496ed4001c0836f0d00024c83540fbd9c00200802b6d00cfa4823a17daf0001c27d78800c88e433800400800a31004ae8804aa8e9840042082166d0000b0804c02ff5800540d94700012081451f0022d4805c0800af301ec4c803a08003a103000080560800c1100d4a480be08558dd000288828408006170041908060080018d01721080ae0807885000a248118c5dbc40296081855f0000f880360808843000ee480180802635000bb4802826b47c000c0cf1a4000e3dbbd800105067d800300b5ff8007808003e50542288002135f64001c,
  0x80062f046b1481cc08004c1d0a934805612f2f800de8a1b8c007c08053990030e480065848c802ba416a94001e08000e908001012001f9004208153350012bc809a080d0a3000420809801d65000a0080254f07bcf081b00803a2701467080020823a0b000784800a0808003000648803201cd14005e078738004a088436d0000748012080081512ade0801808180d700089080d8080018dd5e0808034080599900286880a246590c0260954884021a8dc660005008001a300a6408084186b48018c1dd4600010041d000012080055700fc24805c83065400041d8c4400140b8604019c080051510a07c800808518c50001b48022058fc80002554dec00066c11c80004080061100a89080680807f190059808052080001f100002595298d002a08019b100c6d88048b740c800721222d4033679b3780026097c6400240810a7500178c801008006bb04a4fc8036,
  0x3c8968004e0803f41000bcc801217ea780064080100f395eb0805610ae2400180804d83002f5481544c7cf4003c080014b00ec648182094f90000608003cb96c65c800a0801e25083310800c08070bb016338804e0597cc008a080018500cd08802c080010d080078b00e051001ec4c3ac00300806b89004e5c800402a5ac00080803611030b2c806408064f901ee94804408010f313683482e2080878500f928832a0ba2b7100000482ee0806b2300a418802e0800595005fc4802408005e700c15c808c07114c005aaa9308000a4f9c8c00200800907106ad4802e08005294137a8804a041954005a080a85f000e90801601d1540014080055d044b348042080010d08001670f642900040d389000123c57cc00120800463065b0880a808021970077e8800c08238210005a08008050510008808000d30120008024275628002a0ccda40012021fc000b411b548015c446ca0004a,
  0x716ee80034080092f0038d0807e062b14001808082f901263c800805db240022080051b0063f0804e08003376a8d7481a60802ce906ab98801208010e700199480340801a0300a8b4800805ffe4004e0800029080041b13a511005e12ccb4002652ba180024099d6000b8083363b00021080b408008c305cbc8803c08002e7025ef08174080036d1704d88128080098f1e8f9880220806b410038ac801408023ef02fd44808a08052190003c8817e0800a7f01b4148276080004906993080065dbde4004a0775f00006ccf4fc005e218148027e0804357023b94802408916ab00001c800a1b34500066082b9bd0001a48026083592d0000b8803408036cd000a5080200f503000840818445001418802808020ed00256880180800137032838803c08000a30d01d0801408009d9002fc8807e16424c007c08002d7051f24803202c3b0059237db8c00725689c8005c08c2f87000050800a08001f709a95c8002,
  0x8b8b40302080025700ad508010080002908006c50c3691005a127a64000c080071f649c4480064a92380024069f3000080801ecb058a008030082bcf10003208070080024b373440801408132f10008d8801e082b6f30000d4800c80016400a6080049d007968806c08a4b9f000060804a57c4cc003408286930000848008019fcc008a0e6000000c9e880800d8080040f10e6c880460800cbb008c0480321235c800b40844cef00022080f6088444015c0851e6300019c80a21a2108002e020e2c00482c4d7400321f7ab80046080316700108c80e40806415003a5c81f40802fcf00049c83d802bb94005802d0840012088648b0000788008c8fc4800420e346400220805e0d00315080240803623000738802c0805a4d0008f080480957e00016db29940030066954001e03aea8004e08000893edaec803805b55c004c080125f1954ec833e,
  0x8060850006ac8028478ddc00ec0aab4c000a08006fd3a28d0802a06a46400b62d64d0000a08259910002ac8026080122b2afa308028080085983ce8080020816ac002e080130d00a7a080b63ce254017a0725c000040800a9902a5288014080058f005770802402c2a8000a63776400b6080013300e3a8804809bee8009c080159b00ce00854cb7219801e605b6e4002a2efaa8007e40bd7c006624ba80005e0dfcd4001a0800823004e70804002bad000060801777007cec80120800bcf0057608060ade560003c08001510496988050080146b01986880b40fa7e00058dc3170001e0801d7d00150c802a10c4a000420800209181dac805a08074410008e880540538800132080ae71000384808608019b10008f08108080008903c80083b80800bfb07323080180804c070021608024080186700fca8806e083861b0000dc80489b84d400ac,
  0x3a8f0000300809b1d0097e0805c080013d08002870172e9005808001850125e8815e06bc7401d80868f6900009c800c1b7b6c004208003ad621e70812e08004d500c6f480880801b65001d7c8074096dcf900001c827c080023b0db68c82ac3a7eac001002ecd400180bd744004a2a17f800040800419082f208006080170900a0bc800240f1f000180804369003fe0801001d4c0000808002a5009110801e08bcc2700005c80224ab2f0000cb97228003c080089f01ec608012080142f0957fc8008081672300010480e80a3f2c000ca097ac015008002e306ef64849242edc000620282c403d603057000361d1c2400060803161048a0880140904ea5000050804e080157d033154804208005ad791d1080300801d71001010802a4aa6d40012444688000c3ca36000280efd90007219c6ec001802f8a40026080055db3641080302ce0f00072,
  0x17ef70000a080247f0040a4800e4473a000340819b35000708805a01d4fc008008298c300037c80281c107c008c0800293c675a481e644cb3002c238daec024808002f90c53cc809c0804ded000ab4809a0d623000185e8de000480806a07000690801e08000c7bc1f248020021c94004c2db3dc00b408a7cad000024801e027b880014080c92f003310800a08005c9003eac80060c237000320896cd900001c815a081dd2500007880a40800e950020908054085a38000a0800869004af4801801ad3c0074080059900632c803418854400540802b6d016cd4809c01d394003609dcc8003808cf2d100002880225b80e400083727ac00f6080756b00e5b882e60800277026afc803002e3d4000222c83800340b62e0002a080014b033aec8008024f14005ab8ad88002a091372300002c801203e8900012cb16640016,
  0x841bb500003c804a01d7a0001c08024d700a218801e04ca1c00080801b4f0671248016080276d004c50801a0805999000304802817ac240096047d000078080737f002af0803608066970015b48002080dc27000560802208000fb080024b047365016e269b800008081f55b0004f081f20800083080032b028fb5026a0800a972e57b880340800fbb00b6d0804e3421ec00a40237f40016b8ddc0004e0800fd10e4d74805ccf74a40040080f69b001c2c802a080aa17000f7880a804192800660819bfb0000b480120800a7b7ebb0881940a158ab000010802808045530008a080129a81d4000e025ca000040800dc9058d88801e2aad1c00785b3e3c00060266a000260803c0d00061c80100807f4b0003b4805c02ef04005a38db780022c5a38400121060200030080055101fa408036083824900006c8042c3843000024c558c00b2080b3870035e881a608029e300182c8066,
  0xfd6ec004e0d23f000960800c3100267c8056020e78008223622c02580800d850eccdc80d8500c9404aa082740000e02836c001e08012bf0012388060080016f00bf3880180801d95059258800a1afcc4002008021730070e4804e057c28005ad6deb40034080191b00d50c80780800bf53b20a4805c4fbecc004208018fd016dc0803408004e101a3888020080119b006938802a08005110708a48082080c6b9002dc0801a080144500224c80120831f27000868801608001fd5f29a4801e08008a5522d80808a08d966300005481da0826a8f000e58802008007db4244788018082662d0000688054080fc37001460804c0800377019e488018d05df800566889b40018044254003039a1d40030080137b04859c80220234a800c0337ed80074085da870001908472080c09b0026f4801408002b304d1f4818c0800bb91da3d4806a08000490fc828802c0804b6503b0c0805a080035586e964804c,
  0x2632b800b408005cf010b50807e054f34000408030ef00252c8086083990d0004c0804c0801c73172d5880060a5d31d00000c80120800233009108802a08526790000fc800e08007c3004328803c09fc1000100804c99002250803c2a0f780024312270001808000ef782280800e080026500a73c80b808002c50e669480980805c4b01069c80102b2c6c003c070c74001808005270087e48044473d1400129e5250001e09817f9000014814a4c388004ce49bde4015c08128d700268c800a080018513bfd8804209a770100000c809c32c10c00540826c81000e0480569ed338003066d4780054085b0cd00010080100577200084080ace1000ca88066080007107a4b480563280a0005251b6ac001e059880001e0800e2100da34800208006790518c0808808000fb0161d08014281f98000aa13544000687d338005a0848e5d00006c80140271c40010,
  0x8024cb05bcd480da08002e700d528805a04cae400a205eab0004008080e1001e30801429442800242afb20001218394c00540d97bc009c080016100d8bc8036080066503181080be0801afb00abe484a6080092f01d558804e08008150067ac801c0323dc00961b6fa8006e080cc4300200c802a03f3b800dc08014e7000f0081201af640000c159168000e4e95cc00420812095000898808ed9c4c400ec02486c00e865b8b4002a08023c9008af0801a01987c00180349dc00464a7c00001e1b1374009eb986d8001c080215900cbd080147a742800360ae18400dc01ec9c00620807a0500104082ac082871500012881f0080089f05b7e880da029a1401089ecabc00120910a0004001eae0000608017f51a8524803008022730018cc8006b126880018080081504213880180918a80308,
  0x3431ac0024305ae400387de114003a01e600000e679b4c0028080006705273480320806a3d005a10803a301434000816b1e4008e080013300c030804e080a987002acc808601d2d8002809522d3000018806c0803e330182408012081244f00027c802c08c913100007480d808082cf00edf480cc050bac00c60800137015e50c306bb5bbc001821346c000a08008ddcd2d20802408005810108a8801e414fb4007e080136d0893a0803c0271c8002a08078a1010a4c80560fd628001808ad08f00003880760800239019e24804408005c906b6bc81ba0a36b00140100006535c41080040800755008a78806c0802fdb04ec30802008016af0878b0807208005d503869c80a60510c0038c1000097156c0881240323a000180815cf1000d50810e081a34b0001bc80a2080028d00eb5080260802f050014e480660214580016082be7900095480060800dfd0cb100802c081b4f70007888076,
  0x139a20001208540d100011c805a128308000a080025700d5b480200a1979100001480220806ef3001350825801ce0000300837ead00072080301647c000ae031224002c08002835a9794808409a261300001480460801d7500511880200263a80088080274d000648802c02e670001244152400b808010693e573482700800425a5a3ec82581601640006784da0001a189d0400480cc5d6d00000480309581d400120800161070ce880366db29c001c08011a501bc248002080028708004a900803100585d318000a808057d1006330802a08005db0026ac802c5ace9c015003e0440046091758004e5eedec00685ba0b40118080e14f000174801410b7ac00120803afd03d6d081e00365b0003408a4de3000018802a08006ad01a0348140080011901031c84780802d1f017d3c802ab9127000860586e40024080075501c64c80285703b40030,
  0x80017b0201b4801201d9a0006e0801f0f01f264805a06c290000a080114702399480bc080013953a05c829e080152b0996d882a2088dba100004c80121a7ce0003a01ee4c00020803bf50075b88034761b80001a08032b7002a1c80480afeac0010805d4c0032080ab1100054880100813e910015a8806014fc5800661d970c001ed834b0000c08003f1014868801808013190e87b88024080214f01efc0800808177010004d080b20805f77004b3c801e05a690006818bec0002204a0940068080b263003a048058206dcc01e80807ba10006ec801e0596b0002408044ab00aa688004bb14600024080602301039880240800139353a9080b6080170900109c80b20a80c0033805e4f0019808030790014e0800a08110c30001d480609bde64002c06b53c003c080031d005a9480280c302400440802395128cfc80521e0300001e02892c0152,
  0x800a3d0041dc80506f94c40004080065300eafc80320800425016df880540349c0002e08005cf19b00c80560a5e3800822b131c009008001cd08001df00ba0d005abf74e0005408005ab00454880ce0d20ac00e401aa5c03be08005d10069788126080217d001b8481980800137080015103c5ad000608003cb019e308024080183b0427c8803808009250121d8803408041210056d08020080236b001570805a78adec00120826e800660808e1500ea64802801b2f400560805aef00acd0800c08ab08004c080999b00b3a0803668b25400480802d4d00f1ec820c0800ce5067ef48082081f4ad0001f880f224d4fc00ee08009858f63b881f4052be0016e080020903400c82400f5c44008408001750343cc80300759f4000a0805f33008ef880120805e49000aa4801e030eb8005c080201d013510806401e8e80002dbd1b4000a0802d0701ef30802a0e391c001208006c5285c18802a,
  0x56af440012041d980048080f4af00090880c40804ccd00072080180b0730016408006a100bc38814e08003b90ab714825a08016eb024c28807623e62c008c131eb4001e08019810037888138698eb8004601effc000e0800b29001fc080102ab6a0006c087c7570000a8803cce145000480800b230033c080b008000a708004cf0438a100b80801aff1edb30808a080458f002514800c080010d080023300e305010a08006550320f080120800611390884803608001b100ac6080420681bc00221a143800f209e6cc00123631d000ba081d49b000efc80d20800d2d017e2885340800cbb0e209080520836ccd00005480307b18e4001403dd2400763f56e8000e0803ae10665cc801636f030001e0801ca509e18480181d84c40024080bce100180c800e01b460000a08005150c34bc803e080102500113080540ac8f8007c31bb7001400800e714f229081441f3b08003a,
  0xfe1e4059a080169f0011e880201e7b9800700899457000018804e86919c00020800493009ed8800c1e80900018b47780000c080010d08001330d4289000a08e38c002029bb1400060800059080033d0320f9003c05d7d00004080128f0310688056092f8d500002c80247b70f400100811aa10005dc80aa080064d0734608018d123f000121d1db400300a36c40082080013701a0b88026282a24009c0597bc00541da154006608065b900091080b808182b10006008006080035f226974802001b9c4001c08001b1010b6c80020801d7d005ae8812a080266500ecf48242080042783f060819c0807b710055c8800e08000a30e8fcc801e08000c503d4b08040136ad0000c064938001e08901c001408e55b300001480520daeb00056a5bf7400be080e3770001c881d60805f270013dc8106131550000c022698000c1ec960004e66b7cc0014,
  0x60f7100088080004929d480829a08005cf003f84801208004a9216108800208006c5023c44800c338684000c080468101574c8036080107b0016488024023cc0000605fb04003c0823df500008c80760853495000030801a212ecc030c33faac0022080135d001d4080200800bb7061300800a0800dff0a7b5c8030080006108000b307167d000e7c81900012080024b929fb4803a0be2d800500800a215efce8800408006f700fcf0802a12c66c009c689cdc0008080595d000bb4808208006b9005c70827808488ad0000a08076088fdbb00002481dc08002b3514cfc80127f4588008863fe88000203382400480828f790008bc804e08007c3008818800a027f24006ea6731800340801ddb008dc080060a28ac00780813ceb0012b4836601ffc80054100001da9eab0c056328fb400220801e490116a08012080046928f53c803e3e1bc0000c0a8d3650000088078080027700740880be,
  0x129fd0000a0800481216bdc800c08012af14b83c81a45a405c0038083042d0000ac807052a6340036080513501b78080565e789c00521c9d7001dc07b6b8002408001df0d8c508040460530001e080013704ce24802a0801a351d11e08002059dc4001008006a100543c803e0800305231b80805808003b901497081da08059e901ce9c816ea60d4003800801349018d408006584e54004008003f15645c4802608034970389f88070045bb8005a080411500b5d48038080021d009f748004097e5bf00000c805a08b3059000018807808007eb3985f8803808000ad0686c880180803a51004208806c08044290005c0803c080139107e7b88024027580001089f820001e38f634000608002f908f7788030080082704d298818c08058d3005a60816e01abbc00081c07a40016087f211000078803208002a500c8b4800a221550000203349400a6080001d080006707d4c10048c861300350,
  0xdfe54003c08993cd00009c801a080079f059c188012038b3c006a080011b0319b0802c080091d3aa03880a008013d5003168815e08149a700010c82b6b054d0002618c52c001c0951a4b00002480480d41fc00660800907002e5080120813c1500074480547d90040036031bd8007201e80400740800d8d30fe0c818c0804789013cdc80ba0801931140c80821408001c1303cd880b0a6cec800460805e7300032480600296c400240800101073cbc801e080aa8d0084a880140810e530019008048080bb970004d0801207cf2400343f0d74006e16e668004e0800e1d00d2dc801c04c26c003607efa8006e36d874001608002bd0354c08062081f3810000ac82a608005cb0cffd080be5dab9c01523a3eb000400804135012e10806208017b909255480de08000ef08005f301f0710150b8b25001f801d300007608004a90632f480180805b670188dc80180804bdd005f948002,
  0x800a8b8bcd04807808966402e8080a1350019ec80180810349000714807a1f72600046080952700924c8008080af09003704808a9dd5f0002a0800727014144849c0801ead0de4bc80ba0901df1000030801a080b393006c4c80060b29d0002a080359b0075ec801c61146c005a03525000ea08093190005f480128107c800807ca3a8001c080004f08000d320ad8100561c87dc000a0800a9900f84080ba080089f0648fc801408b2b5f00001482920800a67c6d20080320800cb500523c805408017c9002f0c800a9c56a0000c0b28a800aa18c9bc0078080467f000e2c8010080004f08001192617a5001e406ed8005a080028d5fe614807a080421900c98080641735f8016a0805d0b005c74809c062764001831f0f4002e080065b067f20806808003551d1710831e0800e5700ec14800608519fb000178803692a9440028080006b0292bc801e82c0b000b408004810b71c880020bfe7c0028,
  0x80033b00885480123e22380052080005904f2cc800e08070510073888292080004995a2ac8272ceb48003700859e0000208000f103bd9480280807d4d0068c480480bcd0c001408001b10b64ac802ad5f14000060271dc003c080025701d68c807c080138b0339e480060832923000258800e0a519c00060805b0f0016d08036072cdc001c08007c31199c4809608005930075c081400839cb9000040807045cd2000060804645005154802a080021d04410080800804cfd000a00802a0807d3b0179d480fac5dc18006c0801ec70014a081706800002bf7812c0169d72a403cc08000fb089e8c802657f1700078043d0000180222d0001c080103f087fa880660801ac905d0b48014089c06b00002c807e036628000a0800b1b9c11ac80500800fc00b4080034702d62c806c03e18c003c08a856500004c805e080e1b5000480805c21b968002e253f8c002c08083410014a48028,
  0x8014b7000f6480160804ed702721080c672d7c40062116540021655309403000d251402826226f000d01d79f0003cab98e8003211a7240004080041902ca54807208315c70005b8805649e674007c080387d0211d4801a09ca7000420807ded00616c801608060d9000de0800c0476e8006c0810753001bf0800c03f70800120800fad13ad0c8048040b6c008c41640400460800653493ec080500803d3300fda080308e6040002408140570002488064374610006608004eb004ca483a40804e3d0003bc804e08010f3327d008040080008902808080960800d0f00258c849a08956e7000020801e166864003408001510130bc8024085d17500021c801e1e3b880026084220b00004c804808004491db12c80280d2744000e0803f0d021e9080cc03f4d8004c080026b05688080380801a2f01f130804077985000080803bb9000580806a0801c330aa4848020,
  0x964180034089013d0000f080120800b5700162c80a208001910145c88002842e7c0636b2a338025008331f10007c880320800d0124b1ec8006080017b00b33880640a7d00000e081886b000acc8036080f26900086880220255cc0020055784003657c938000408001a300b880801208000c70146f4808408c4e40014080254b011cfc80a66f20a000364c3fd4001208042e3000a5080180b4a200050720680003c0815b2300210880e2090d1b300003c84c41b592c01d8080085900b6c480a81562c40026080036d0800463007c71000608084950004cc80460c6c1800b408000df0832b0801208e29330000248062080010f0f1748801603cccc00b093a70c00349200f4002c08037f10585dc80fa3b60580008c23a68000a02f964001a767ab0000a0800265080033d01f9a5001a0d163800120daecc000c05a59c00580814227000b948080,
  0x800347036290802208003a9035b14801e053df000d20a61c4300000c8024081241b00120c804408513430001248040660804008a08013f30029b8803008efcc900004880926f892c000401a58c005c080015111713c80d2080004f1db3c0804608020fb0136148012042e70005c092b49b0000288040080045d003828804e23595c001a795038001666f3b40012080943f00de18803e76f3cc0124027b94009208008270a549080c008000b501513080040cc318003035f8f80006080042701e9b480682656ac002490c4ac07e6080008908000b31f1af90084080015da8409080465ef794000c0801e49084e9480421eab18001e0894bb900003c800e214390000405a918002c151310001e08004cd3ddc8c8024034154000a08011f5002388802c246020017808026cb074070804208192290003e480302264f400020804c7301b778800a9257f4000e,
  0xa457340056080ef6b0008f0801802f9200070080079f01c980800c08000c5031728800202af14002203eca000cc080018d0800355048ac90002086897b00016c80220800d2d03e7c0802a0b511c004e065250008c080023b029318800c080098f0254e081900b2200009e08029c30015d482641e01cc01fe01b80003540e22280078d0e7e800104c58b800140a5ca0002e53a5dc003c27edb40030c03c0c0066058aa0005008006a31fd98080040827e53000a9880189029e8007808fd4f5000018800608100c10001d48006084feb30000c0801e3bb38c000e05cbd8004010f3c800300800cbb003c78800e259ad4004663dc20000e08000bf028964800a2243100060080ab9d000150803608063eb024684800c01a52c00e40877efd0000548068081a8d90000ac82aa080011b01e900806e5e978400d2080322900ff8083a8,
  0xe368000542cb88800700c3dc8004e080069d05cf6480d405752c0088384fb400360800c2f001d2880ba08021e5000834806e08003f525b1d880ca08036b904ed44801a084f7030002e08088081a69b00009080060801cf30067d4802a1e009001ac08001fd32c5a882281c760802e20afb7c00fc08e0b5b00001c806608000c7026d80801c06fd68004408032ed02c740800a0800577041d84803e0800185017db08048082e82b0009e080361c5f8c000c0802b4b00076c80340802e01002c1c800c261c840012080007f08000b508041900740800c5f009cb0805202637c003608029a1000a8080601c5fc0001e099b4c00d40a973c00ee08000893fc0008018080e695000450801205ea7c00ba70e468002008047390010b884e4080065b018e10831808116b3004200805603965c004ec99c38003608002bd00b4d4801e6502d00024098ac80004080027700abc08042,
  0x80002b1b208081320892783000044800c767924007208038530008e080b808035a1082a708380080713300365080783ddfc00060389000002202454c001e080351700048080440802f83000bd8808a0805dd700071c802a08001cd3934708006080a745000644803432f514005c8128f4013e0aba1800ea0807ed300038c828e080371b02f3088004080205f003630801e080076d00cd74806c0a709400120800c890ad7a8803605901c00380800b03271f6c80160801307000c3080e40800565002958807a4ab58c004608047050019c88084080015b2d19e0804208018d70bb55481b00f614401d005df2c00101e551400140940ac00160802291002e988044080a55b0046a0807606f35400380800871625634809c080ba4100283c80540327d4009a0800373015210801a0382e4000608001c9080052700ac3100040814ad90001f881460ae31c01f80232fc00ee080112d2252108128,
  0x80002b080010d226fa1003635342c01720807925002eb081e6080003d080004f04bfb503d2026fa0000653f9ac00084ac4c4003c03aa440010080015d022e5480420800d0186ca48802c08024f7072850801e06903400060802f7d000718803a2d6ad4001a439060003c12d8f800840800e7120cce0805a08000b51ac8f48036036a00000a04a0f4004408001eb011b6c813e4a21a800f0080044f007c8881e405a6c0000e08e0d8b00002c803c1c349c005201e708004802c958004408137d5001310817e21675c02d208033eb00b4d080120415f400460c11a0000603432c00600808c7b0018848018029db4001a080f1af0012b0804c0801bd9007e188018080063d48fac8801e080059500cd5c80c203ea88000a08025f70b5d0480a203a4d0000808021c100278080700c13e0004808143cb000930805a0481ec005008042b5002734801e,
  0x29d0c0170046e14012c1c033c009c0801b370034dc80226d10e8001e080008901fa1c80263331f0004608002ab11c31c80120800053057540806008001cf2fc580800e08091bd00647c80480f5794007c080013908001c917c93500180800ac1426c6c8408080072700fa8c80180acfa40032080018d114758801c076350002a708a5c004401d77400ca60b0a000260802ddf046a9c802802931c001a08004bd012350804293fadc0042080109d00d4f8804e1031d400a0a952ac040a3aa0a8001e2e3244001e090052300002080240bfd0800060814ffb000a34804c13f0740090081ba3d00024c806e07e62805560800af30255e48008097176900001c807c244d94000601a1180006085314002c080059500367c80101a280c0006080008b080036d025b49002040e698004e073bf4001c01acf4000c08077030085d4806e,
  0x8001911c85f080100197d0002c0bf878001c0800cc7922e008006080027702e014807808754f30000fc800c080112d01bd8c80b4055104007208000a3055020804e0fa7dc00f20e8d20014801c950006ed160a400c607af0800340804bf100b1c08164080024109d5c880160800fb502e2fc8008080944f00065c811e080090512a080800608020ab032dfc804e0b80f8000c120840014c0bcd880066080082143d3bc8004082d74b0002f4806e01a2b801540801a0503eaf0819a0803ec902bf1c8040080b9a70038c481e008000c1080075501eedd00080597f4001608010bb01b060814a08295b7000ccc802601f040003a08312eb0004bc801401ee54029e34c518000e07c52c00a26f30b8006408029e905f340806208023f9000d1c8052080d375000d38809e01ee440028087c1cf00002480060800ae70027c080560803b21066a3c814a4d1500016c0802755001848807e,
  0x74a01c0036080014b0829f081561eadec0022080003d08001df072e41000202b3cc01240804ffd000c54818e080273700f0c8801e080026b08002ab010cad0016080e77f000150805a1031040078080005313233c8092080118d0097588052087fcc300003c83ea188f700186123f6c00140808f7100cfd4801c080009d520d6480180803707000e34801a9a52e0003a4a8fec00f6357a80009e0fe92c006a080069d0126308018b41ec0001a03e93c000408012231ecb4c8032080058f0057e0801e08005fb06ab8c80100801085002eec80740df4fc003a080689f002c28806c08494770002d0815e08027b9004f24800c0802d7102dbd4801e080013908001b101ca01000c080553900f45880120356bc006c0802c8102f56c8072563398001e08017c901adac80100aa42401580803c850025f4800608001fd018dd0809a3f4fec02600512cc02820dcd380150080043f6fe618800a080f115000654804a,
  0x80000d080083f1a29b100b4130158005a080095943bb7c804e08001b70681a880020806f110009bc80420801d9901b2b080480800c9503c080803c0acea6f000008803a0828ced00029480d401ab840484080015b167c4c802c08011270646c480acb97744004a30d2a000340800bfb5c2218806c540660008c0cfe78016e741a0400061b2f600016080403100ed54805c02b024005809ae93700000c801a0802441013d688004081110b000cf08008080147116c880804608007450088a48014099801700001482e208063d90002d88052027c54003c0800239031c2c8078080005913ee94813e0fb8800264050a7801ca042aac00280802fab001a3480247c8d44001a0800d790022d880120801871004cb4802e0800aab2e0a2880240800c5b001d108030430050010e0402b4000e080138b018598802e0de93c009808100b70001f4800c080067901c4ec801e04d078002808000c708000e53853c90056,
  0x80249b006d5481de02e42800081d727800040801459002040802006260001622a9dfc001608021f500d2f0800c0765d8001a0a94740054cc94cc00dc53b6440030854904000214cc0000881273b0001407f4f8013c,
]

theorem S0 : RSFrame.seg 52065236000000 52065236997902 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410501155451010555555454554554554505555555555551554514514404544550150454514511515514110015555545415115550554555555555555555455555551554554515555555555555555515551555555455555554514515515514554555555455555555155555555555554555555555555555555555555555555555555555515555555555555555555554555555555555555555551555555555554455555555555555515555555555555555555555555551555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065235991808 0x0 D0 7660 = true := by decide +kernel

theorem F : RSFrame.finOK 52065236000000 52065237000000 52065236997902 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410501155451010555555454554554554505555555555551554514514404544550150454514511515514110015555545415115550554555555555555555455555551554554515555555555555555515551555555455555554514515515514554555555455555555155555555555554555555555555555555555555555555555555555515555555555555555555554555555555555555555551555555555554455555555555555515555555555555555555555555551555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065236 * 1000000 ≤ n → n < 52065237 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065236000000 52065235991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065236 <= b) (hhi : b < 52065237) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065236 52065237 RSData.cov b hb hlo hhi
