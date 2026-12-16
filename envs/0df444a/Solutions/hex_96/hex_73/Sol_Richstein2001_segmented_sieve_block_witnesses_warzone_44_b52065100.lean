-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065100
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:27:38.545699+00:00
-- url     : https://prove2.me/submissions/a118b4f2-295f-411a-b1a1-a902b8291947

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065100. Every even n in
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
  0x80137b001408813c0822d770000f080863101d4005a0706d000240800a971fd498801608000b5156aa4805a08260290002288014080b58d000580803a0c91440018080373f0070a4804e0800bc301a640806c1b28f800440ec1a0003c029be8006602cbb4001c207354005a08009251d661081280c916007ba080539f000c3c805008003ad5c341c805a080795d004ec8802e08003a101044c800208000a708001e717bd090058020e38001e5b8744000c2b9f44007808075f500594c80020802a6d086840802e3a4154000c0459fc001445b1a40096168a78004e0805b2b0083148006080028700cf50804208104ed003d7c803c13f484000a080207d006540804808017090107d08038099740000a4ee99400185a6b0400661c6ef00024074658002608005b3002744800402a48c001a080247d000b2080340800ed52c2c988030080094f0b04189610,
  0x32238014c88b3a0000a080648500030c86e008016e11953d4800a080300100151880780827c5b0008e8803c08000490aff50801408000ad02091880529c957c001a08197bd0001108028317c4000540800fe90201d8806c08022670021c080020800dcd45646c804e08009f700fe608004379b18006208002391427bc807608034d301303880080803a27005dc880240466d0006a0803dcf001a04801208100f1000d38807208010c10061ec805a080004327e4008012c46b840068610c7c00761934a0000201bd0c000a026268001808172810028f8809012196800660800209042774808a080055d025f3882940800133116a90802a0802669027ce48038080332b004aec8034126b04006210001373febc08004080b7a9003a6881681dac78026a08004bd11765480743dbf14001e080014b424630804c08bb057000018812810ffb8004808066970025d880760d391400080817b8500119c80ba,
  0x8007c314101c80060804751001be880220c291c0174080d531005f0483980800e7d009f7c806a01c188000c080004f08000976c60c1001a08045770036dc80822c2938002a080274d032c1c801e0604c8004e080a24d000d14803e080133700fbe0801e4f3fe4008a29b5700066162de4003c085434d000064809a173868007208005f3b339ac803c87b66400b0414a1c000608052ab002f3080c608003730bbcac81600808ab50097a4805a7a427000200800c890eefd080be35922c000802411c0040080903700840c800e03b888003653eff4025601ca700378cde96000cc3be878000c0800617008df080a4a43b8800107f8648007808049030008b8800e7c1d64002a26aa4800189343a8006008083d5000398800a08008bda7e02c806e08005a72289b8804e080135700146c800cb38bac004608002f900fd988062b225bc0046,
  0x86c40f0001988044188cb0003008000ad08000c1015b91000c081f2af0002f88030631eb8001e08003ad05cce4800c43a38c0030080094f087c74807c0800a7f004dc480b60800185080025709fbe100544b4508000a0d74cc004802ddd40032080486d02f99080fc080122b09e91881544a99700134843c08021639fe140040080006708002590f6f3d001a0d1be80030081bf9100015880709c0ee8003254718c010208006a300a9a081540807655009258801208207d1000e4c80b6213e3800160801f0f09ed84800601a130000e29fa8c0042080254f0659508004151578000e0800fbb003ae480360dc30001a208001fd01ac34803ca42734028208018e5009b40814a1152b40296080067f00ce8080060961cc002a093f517000020802e6b7a2c00200f968c001e15d9e8004e03a934004c2301b4001a027a60001c08465590000a8804a,
  0x316bb401140b099400741d59b400d00800683005afc81320a5e70007420cb58017808052e500a8488014190e10001803eb4001b69d4a340096080006d092308807608043f10012fc801e080002b30cf00803008001f3012d20805c143ae8000a08001370adfac8090080038f003e048036019ae8017c080028d08003c7011871003c081ab3300021880240802d1f07ae1080d00801181022c5080020823fc900057480e41888cc003a04fa1001d694bf4c001cbe2a74000c0bcafc000234f9f0002e089250d0000248162886950000c2796a80252032034001e131598003272976c000408049e1007cbc8402062118010808011ef00c228800808000e5028d488036081635b00068c80ea05bc78000a08004cf0dd0c48002088c2e70000508030071f90000a356fdc00060801591001a108032ab3904000608001c908003130170c10034,
  0x80049d00c1b0803c89de58001208003e5765ffc80180801bc500e5bc806208000ad08000c70dfb41000667761400340800a57882534801402deec00b80800905067d64805a04bc0000ba18881400cc08001cf0d5a2c822408005b3004774804c09fc3c00147e3db4006608007b5011c60802203c8940012269d4800f6080021d00e004800c08002410085d4801e080010d080051102bf9900681df1f8002e33c9e4041c6edbb4013c02af9c0038a58ecc000608029a1003160800c080a5110008f8800c0800cf1002750805a03a334003a2b96f80030057eb800140801d9f000dc0800a0801b47019884801226107800560800a210086e4813208017e90097b8806c06ce2000c40801e0708947880380807a0500a2f882aa2f265c001402a614003a0800035496a8880a808029d7016548803e80c17c0012080059f00398880042b4dc0000808b64af0000508016,
  0xd73644002208015111ffe3080240822589000b28800c11fa300002080032b153694803408317dd00042c800847ade4001e084afe100041880580242e800a80801633100758800e08001990bbfac80240804ffd0074d4804008083570046bc807413138c006608000b51d1a0080580810c3d0001b08038226ba000049c2a18009008003010800503007cf9004808016d30011e88026080312d000f94824a080003b15e8f8801405b8200006b32184036c0827b6f0000dc80460c8370002a080dd89002c1c802608001bb05e8d080343037f800440802db500e1a08078080049304b91081ec08116c30000f881027aa97c001c08267c7000144800c3b80bc00783e630400fe127ee80028036bb8002c08838c70001308022085aa7900018c80920296c8011a1cf624002a2859800024b83ce80010080529300136880600ed46800120800185080033b01041d002ab674200048,
  0x8025130d31848106032580001a1b1ad400160802947027a20800c02c4a8001e939c9c00681048940006c655f000040803275012e88802c020fb0006cd3871800541fa350000408000d301e048805401b720000c080792b0001f880360800b4700749480360482d0007a08026ad00d904804212ebe8008e024444048608004cf5cc5b0808029e930014a8f35fc013050802c0024134e8c01b0081d93300038481020806751002d308018080023b04d700801408002c500fb988078238378003408059bd0013808006b40b7c00180ca434000e080833f00f1888006080749b00560c802408003d187724c800c08001a300aa9c800a01a4d800260807e4300033480720807879001cd880a80b683770000088070267fa800aa4a53f400c4082f1d1000744812e03d2b00060080026504651081382c74a004f6083489d00030c8080,
  0x80134f000ff0810408017bf132658801c0800371584610801e082bfd3000b1c800c08005c900d2b480141b3e74003c0f643c005201d598003c0821b75000120803c084c3190001988020080b63300014880880813a69000ac880de080754d00423c8026080141b000f508054119228003c5a185000280801ddb038fa0802c0801d1b089f388010a70d48001403f800009c080478700057880043254400644084aeb7000098801e020aec00220e35c80026093224000467d0ac0140084a6bf00005c806a08004b100c3f0803c080055102302880023a3d6c004c0429840002080028d92ff18801e1253a4003a0346f80150ce2cf8004a0800287065e9480241c88d4003c0801f1b09911c801e08020c500b72880400800509016308800e691634006601cc3002e203b6cc01ce081bb0900031081c034a8b0003e02143c002208009a3008df080c2,
  0x1ae848002008783800060863feb0000ac801e080119b0feb10804201cc94005807fee4000c36fd140026080040f0066e88016080195103749480240803857001be4806c0a866c00840805c7d00a6a4802c428374004c8bd5bc00c06a412401880803373091e7c802468d4cc04728589480024af47f0009c0801d7b127ed8802c0d0960001236017c000c0800b93359654805e0649c800140801b73032a80801604743c00020800dc754daf080820800257022d048074080366b0052b481800806d27000eb480fc04d70400187d6614004c05a504002c08043a9000c2c805e1a95b00012207bdc0036080055d7af10080f608eb84001e6f0978003003145800200800f0d0040d8803a037fa4003610c0c800d2080baaf002de4830808419400664eb3a8003008019cf004d48805219e36c00d2,
  0x814cfb0014e0801e08c46bd00005c804208eca0008a20b65400123256b80046084fc7b0000b4801278c978000e081784b0005a480243f977c000411df8400060801f1b0035408020080006d21b38080040802c090125288038081ae03000cf8805a08000670577c4815408000e31acb7480e608000f10303e0804e01c2bc0082100001d154a40800c0801115004038802c024d90004c08037df000438801e08002b30a143c803006f45c015808008f5004c6c802e0846ae700009080ccb2dd4800202f529800d6082b6e100006c8180080116300522c80f2080050b021358801001e9d8001e148494000e08266050000b0801808005a75186808018405730001c8ceb7800bc080f455000f2082f2083cd2700024c82609ccc64003008015bb28b13c80040801e6d000864807803d83c0048037c8c003c0849cdb00009c80b008018c700cb8481922b01f8019c0809ff50007208024,
  0x24e03400380816b49002c5c8024080179503d32480460803f7900061880083783980048084853b0002f880c008024790026a880a21457fc000a78d6200054159ee8001808015bb001c68802408002d7011040805c08017ff001c488022b9c85c004e0800eb90d20488008080116302762880040800ddb03dd70804e1e20ac007a042200007e080438b00035c81f608001bb380b68800c080142f07dd008072080079f01a49c800cc4809c0090080025920ef448104024f64058608074dd00111080b608001b108001c1034e05000c081060100019c80660867483000080805491ba88000a1c431c000c897984002606efe0002808981af0000308032080799100040480c406527400080803c17001b7c810e08000bf031e888010080060d0041b8800c08007095be3c080aa08043c7000e9c802a08062ff000878801c080087111d5a080480870d65000150801e2c8e8400428bf050015002ef500608,
  0x621b640242392c080112080298701ade4805608011a7004978802208009eb003e7c8006af099800025741bc007608166db0009a880540815ce5001c808030080090779e1e0800210f9ac00600801fff011bdc801808009f53d0bd4800c09e234009a082179f000120803601e78c02300801da701b41c838402b8d4020a1aa668001e20dd54002209778230000188006b559840078139b6c001a625958004009cf54900001880aaa416dc001c185b44002a080591b0004c88024080289f0027608018116a3000503a53d00028186a8000300846469000420805a081a62f00054c80804fe8a40076080016f021180802a080127329313c802a0d0d8800060200c4001809ea6bb00000c802a081b3dd0000d880624f1eac00309375c40108023d8c018c08527cf0000dc802a0840def00006885fa0802a1d000b24801604b7380036,
  0x1cdb4c0004080016113334480e00805f270005d480107c8ccc001802c42400aa459a58001c08003f105c3a080026cc914000a0800277005cb8801a080a1e300223c804802033c003408007bb0037ec806e99788002080800269c3855082b408140590000b88064080028d013bc08030970320005c02ed680094080000b194400809805ad1000d2483dc4004603f4e0009c08006f10323e8807a7d773c006a0964200050082106d0007008142080080f02745c80020814a17002c088016085bbbf000174803808002a10c3fdc80160800d8700e4f080600acf50004acbbc0c001c08003d1d1c3c4801833fbdc00320809497004fd0801808002bd0ddb60807808036e900697081380800035080013d292c0102d407cf98007404b7d000d2ba5af4003a100003d3dbbb880ba0802e9300e5d480128c01c000060801c3d00aaac804a0800985004d60805a0804a0300bdd48058,
  0x8003591e31c4801c06531c006014c67c000ead86880034080ca9d002df08050080019100c490801ca0f038003c08003470fab00805408006070098e8803c0803dbb000420806c0800065057288801820e21804022800003bdafc4c04a0ea4400078081cfdf0004f0801c1b14e8004e0800f4703c4748008223acc00d6186840012c0f4ba801020804087039e0480189a2a14001a278800000a08024cb00ed6c803e08004bd2f497080940800bcb1a48e8813e04d964003874e39c003a080178d03133880020818e9b00014c8022080019100cba0801408026f5010d7880480801fe10079b880460800355ab28a480621f49a800a008003ad18ab48800e08001af02144c807008047a500042c80320800edb04b098804208224f500017c801e08000e90bce58803014d8380040080179f011d48804e0804e3d0034bc82661dda700076092cc4012e846d58026808004eb1b95b8804a,
  0x800119147e2c801c05fb5c0018776694007e4385400038348a7000cc08140930003c880065206dc009451987c00084c7c3c00942749d4000c08006fb78a8fc805c8fabbc0156019a9006a808002cf169600808e080115f02718c801e08075eb00b0b8804808000ef08002590202c9000c0805dd300240080605db4c0002c2604280030081963d0003c880120800e6b089c74803a08395d100057080360802fc30021cc803802e5ac00220832273000210806608009d90035c4805408023f90011dc8006dacdf000a467b1e8000c080277f022790801c0800047042d688086082ef3f00004c81a4080280d001fdc814a0800eed02f590831e64922c001608052bb00f64880240253e000060c0b04000e0c5b88002a08001af0197bc80162c9cb8002608de3c008e01b2d0001abd12c40294080ebdf0002cc80400805b2b00fc9c805008546bf0000ec80e4,
  0x5ff2a8003618c92c000a401fe8000801bf98002808001c1082e48801208002b337e7a480780de684001408009d905191481e03b96ec02381a65ec0038051c1c050e0800e6b0047d080420819b230003cc803c5d19bc001e080aa39008d78801e08000e308001610644dd001810758c000e080151f007130807602169c004407ed04002e0800493102d80800601ad9c002a1d1a2000560800b2d0f127c8022ccd4d000380818abb0007c08018696eb0005a0837a1d0002b480124c92080016d23b340044080006702402c806601f1d80006219604003c080116f19b8cc804608017b3001038801e255f3c00c0080004f08000b3055d35003e0800f7f011510826e081e76d00041485f008023b1000a04800a0802ea30822608060023460003c080061f002508805c080c1490006d0801c0800d8b301308803e5190d400421518b800040ac1100026,
  0x800ed506f504800e9bd2f8000609e444000c080736100214c803008000e508003b3014bcd0096081666d00020880301e99280018082b0ff000188803c08023c50006b0804e6881d4005408275170000f4802804557c001408003fb0066f4804008001a52c3e5c80ae159c1801340806f5301897080160800a7b0040448056054008003608525a100004481065847c00290080202903f160808e0816d5300020481d40801b5500201c80c2a829a800060800d810c2f9c806c080067903678480280800f0d00107480060800a670027788038082ff570002a880be5bbe7c01d412d1ac012208006490095c080520382d4002604c7f000401a43f0005002bd30004c080025f03eb3880b008063f5019fb8802408231710009b0804804036001aa63e2fc031604a820001408095050002788022081259f00027c8038080df37003db48106080079f058818803c0801675001e00807856b7100014,
  0x4fcbb800243ea460005260fc8400482408ac000c080112700669c806c109cd400740bc5dfb000004800c0801025003b248166080e243000210800e08000fb06df3c82d00800d13004ef480d2284c5000644d7558004e0800035080010f1aa325001e045510001e01dc04004e08005930433f8804208006417088dc819a0801bd9002de0804e0789040030080e90f00049c8022a3392000360806dc30034d4803c55f8cc000668d51000900800c4105e17080f008033a3017eb08048081405d000960819408013f30024e880100800fa7004218808a080013d010ecc8032080076db90a20804208038ff0003f4805a080856f000598801008021dd001d88802a1987ec001a0803e110022c0802a0800047080062b05684d00660894b950000208012083db9100015480f4080f58d003b1c84c855ba8c00240813c87001f44818c18ae84005c1ac2ac004e10c25000762748e4008616a1c8003a,
  0x82993b0000bc802210002c500d620802008012c1002c60802a08078770010dc803a4e0a98015e0807ca30006f48360046f34020208000a30da7188006080059500503480c808001a30800407008d5d002432cb0c00d2080096b26b330800a08070ff0029f48030080244300c99c801e2de220002a289254000808006bb00d42c800c0805fb3004d44800a080004f0aa5508062589c64002e0867f3f000090806c9040f80012080013d0cbafc8026230458002e080100f00948c80740802335014adc801e02e1f800280806283017fe8802608003051709248054080159b1348ac803a130fb000a20804f2502201482880804ffd000bf483aa0804a81006668802a0481fc010e1803f800a00804a41003228801408007d30028f0821a08009ef001d94800e082743d0003a080700803acd00114080360a7424002c0800287007f64801c0204540026221bd800361fcb04002a05f1580094080165502edd08014,
  0x4ad504000e08d6e0003408000ad1c8e88801a0d26040028085927b000294800e0800fb5003ba8829404cc1000727e01840004049b3c004208000f1016b00802a0800b2900236480023fa828001e0801471001cdc80340800d0f001b0c800e080177700306880540803ca7027dc080f6080090700f6c480d808077b900218c807c080161906d1f48072030ca8002a14352c008a07fce000120800bc301098c802c162cdc0036352558000a08e9c71000054801e08256c100040880c008006070352c88246080009d01bd74829a0d7dd8004808011c523a1688032abac34012a0805dfd004c2080c208009592a0c44806406d14c00800801b2f0d9274800a08003df07d6408030025860001808000e511f5b080980800ed143f88080cc0acd48003498f580004a08001b100a3948022081fb0b000138810a9433cc001e0802bfd06cad8804c0800be9014640800810aa100006,
  0x2138400020800c83002ff0837808023530007a080300803cb5002080801c01b16800421cdba4000e0c0068001808218230009c880a6562adc003c02ace4000c08b14cd0000b480125fa4c80066080023b09ca2c8014080cc890051a4804817c8b401e608048e5003f38804c0801f75061590800608003d702bc14800e027e78001c080786d000210800608012c13d4c7c802c0367fc002a080637d006e98822c080cfb50023a0804a16a7f4000a0800e710849d880e408004c1003d50800604866c00c883694400400815e990009fc80140eb534002822e09c00e60933813000010802a2199d4002408005bf0048bc801c08002e70ce88c803c0801de10e64fc8002080004908001cd1b6701009401e4f802b808d167b000018801408016930023c0804008004e10177c081ec077da802e808003a9276c78804a08032b307297c800c08001df351394802a04c058001e0f130c0010,
  0x803e3302d48c811402c70c004a0414b8002a0299140018080006d1752748064080121d01353c804a0be948007c052dd001f408000c701d5a8800c039790003c262fa800101966f800363f099c0158081f2670004e481bc0800db700f77c803c084d32100007480100a71c0700000c810a08052ff0013b8800408000490c7d10803201cfc4002e0802abb06429080061bd80c004e081a7fd0000a880a40809e870001a0801e04186c0214c0a98c01260802b7b0007b080b008ea9dd00001080180800137080026b046f6100280801625003db0801401dcc8002405de60004208052eb001d24802235041800420800e4b10730480900c8f1c017008006470e138c83a0080010d08001f301a3c5001208013873c47108072026874004220aee8000c0801d89026bb08012084b5b700039c8050bea0cc0066729f20008428b0e8002408006fd01109080220800b0300153c803c,
  0x31b4b0009e35243c0024c7864c02a6630820003a0800f07330f54807a4bf7d8006408001858ac1b0804e080152b00648c8066d73d480012091309900003c80845604e40012080002f06fb58815827b0a800228fc43c0060080f463000c24803008126f700018c813208050a103888080fc0afb18008c08000b508002cf0343f1005a0923191000014800408000bf02283c80684cc724006002cc5c011408000d308000df333de501b008049e7000a8483960806d31000370801608000f1080019905ae95007e0f21d8001a4030f4004e0807a150005a88016080089b0e70fc8026334900006c08c6d8d000028804e394d44000408000a7055c74801e0835b310000488020965608003a158ff4009c080015b00dadc80849321b40234080011b08d1ec803c08003a1005e2c803606b89800380814f150018e880240800833001db0800c080db73000448805208003b90dadb480a408007cf003efc8244,
  0x91125700001c801e08041350010f08018080128f0039a080940801cb700e4488050880748002808059db007ff88066080025f06e09480380795740028080c42d0013d4802408001670800269016825007e080694700043880d203177c0012dbb490006e31b0f4004008002330800449020155002a0803c430019808018030450000cd13e6800360801e6d01463480060459c0001e0808d230005648066082523b0001088066739d3401764000002a2ad80c0c008079d500028081ba0802f7d0a1de481a066e26401e602740000ba342c2c005808015250017f4807238b218001e431cc40042080707900685880601fce480060064c08003e0803ba50092448028080b8c100044480141920dc0016080002fd61aa880e0080052f0b8028804c08005c90027c0803c2a5268007e164ff40030584754001e0800d4f001a7080603dcdd00018083f1750000c08024083bc80024,
  0x596928000c0800a2106dd4080180820cc50005d0802a4a649c001808001b104fe24801a080007f0953a880d60d698c003008001a3ce544c803008023090586748008860644000603abd0007c0808867003678805a0800bdd0027fc80660804717001248805a0681b40032109dc00034081e26b0001c8802a7e8c34001a23e970015c28ce38007e08169cf001ffc80c60ba650001c5a03480018081e1ed0000a8800608001150b6db480960239100018998340001e08008e10a49dc801208000e3080026903a621001e78e694002018a8ec00100809ef90002948036022068002608065e3000f9481a208000bf611d18800c0c9030020626abec03fc02a9f40348bb7074001c19203c00060ceb980006080014b14a834803203194800160836a570006e48012083846b00070880080807e35008bb8800408006a303708080120800e090120848008,
  0x80076100772480220800aab817da080064284fc008418da6400320849181000068806c08008c30192d08076022854000c0800dff1193c480620a7caaf0000088006080867500034c810c47a6fc004808008a5002b74812c0804dd700372c806e164620001208f03c004c08006df6bad2c820cd34fd4016e0d69f001781d0dc000fe06c00401f00802f4d000e3480184c074c0086d364d800300800c0b009bc8803a081a78500093c8002080563f020030800a080079f05139c804e08000430800265147ae100cc08064850018788044080004f080029505c30100180fb4100022116574001a0800eef00627880643b09d000e008100b70027708028052c80002a04e5ac0048062acc008a0805c0f0124f8803208c5b4010202bc6001080808641006970804208733db0000ac818002c53400942b02b401040a9de4043208006a126309880880592680048,
  0x7ea804004e0801237006d3080468971bc005c0c4951b000004807c08051a3003fe4802c166cac0088080191b19c98c801a0a1da17000008802808000df08002ef060df90014081b713001d2080783b3ff00018080024b028fc080460803401008e74840226463003740800c31001b68800caff190007246d24c0022088740700004880b608046d300b8c48142020538008a035cdc00185bc77c000ea9820800240af8d0004e02abec00480302e40012c087a0004e0861a7500008c802208064ab0008408026091db1b000044800a08119e1000a2080380d06f000060800b2d05dfbc80a00bae04006c0b721c007e01d610014c0ef038028c080281b00be20836c0800cfb0b7b2880560852ccf000034805a08003a916a398804008116170029e880321db3dc000c0801a110854e480305f6fbc007ed2f610001c148a2800a2124cd40038,
  0x806295002d10805808002a131e7808326080146f15512c80160d54f8000e080aec5005b9c80880800bcb01073480020817ce70016b880161b003c0092080411501925880640802c0f0684c0805408004250043c88086080f24002210000615a41b880080800aab293df8800c09190cb000020803008003fb0b554080eec1d46c000608001e7023718801e02160c00081891dc00f6080022d080026902e5210048084cb000820800eed000f3c84140815f35000a2c81fe080155f004968801ad96cdc007203af30004205468c00121bda680036281b3c000c0c7afc003c019d24003024c68c00100801afb00c1ec807a044f48010615bed400302a1e6c002c0801aab0009f48004080a3c000e080e035000110801008a4cd5000030802aaccb3c009859049400062b86a0007819dab000a208dae2d0000148016054e40006030b280001a,
  0x80a9fd002928806ecc38bc00480804bbb0005fc807623d87000141cbb18002a08038c9007ff4806c08046c700064c8052083e6810001c8801a462314001c08071f500762c802c0805c4b0039d4800c080804b001bc4800a10d3e8006008003df003b8880720aa041f00000c80da0822fb70001d0802e080042500bebc8018080aee300561c803c0800d2b41e9bc837208efb81000048822a08019ed15dd7481600239c400140ef894003c08005db041c6c8066080076d007cb880ac08a913f000090817c08077ef00d7f880c60801e0b001714800608006a3011420802860999000243281b800060800f31661d7c8002d032f8002408004cf004f30801817a440005a0809d5b0011ec80102043cc000230cc5800280802b13015c48808a16b054001a08000e308005b301133100a6080007f42f2ac813a030590038808012fd001c80804a063adc0028080051101635c8066c720f0000608050c9038a54804a,
  0x800b110045b480320800ce5018aa0800a24846c00540991a400685880bc000a433b0002a8ad2a30028c0800d4f01b8588036093edf300000c814a08021c7000828800c0800c41019c8080320800e21010d24803c0a371400480800c31021de48010085fba3000084800e0808af1013288800c0802b3f001840802224daf400145d8b34003c90e5cc00a008003c7057b7c8072080096b003fa880f20806c2b0003ec806a4db20000e4c1c42800b6702bb40012080046901a5588028024558003e08024f7000cbc8022179bf800c208005c90077fc80180c29ec004c08000711aa384810408024dd00100c802a01c61000700859ccb000030805cb21a6800f43275100372080d5400bc08105bb0002a480407a49e400e40808861002274809e0800bb915a93080e22290bc00741a587400220804db300ada080120a2a5a300000c803008000bf01c23c802a,
  0x80c989006e6486083fce2c0030021784003c0914a6700003480100802303000d2c8014080944b0002ec804608003df0d53f0808606ae5c001e08052e5000508800c9c413000300c4cd0004206a2ec001e08018df000f1080ea081cdf300038c8016023a90006279046c000603fbe00006080d5910001c4805e08008db00ea48803603c0e400f058223400e40800035080003b0816b5000c084708f000114805c040d84003008011a501029480c001b14c0082080821f005670803c0800c2539d518806e071f8c03d0080006d080013703986540140406b4002a0f84a0001608082250017f4802c2aee9c00720834b190006888016080b0cf003e64809e454a9000700804b4303d170801a0805a1f00071c80d20a7af80004d39ef0009608012df09b6dc806c0820bc012e5c58d000720fcc440016080029300aaa0806e6cbc54003a080707500a9508006,
  0x815503002a9880600616b800822ad7c400062bc3f800560800623042d248090082cb1b0000a48030085793700002c801c09260df00003c805c0800a5703070480100805c090015e4803608005d116e3c08044080015173aa28808e030b34007e0802627036c60805a08044290004a480140202fc002e0800a610017b88042080031301046480480800ed5538ac4806c0805209009204803e080013dd0c90083ca08012411ad59480120702d8004a0c076400460800ed10053b8806c143730000cb1c9a800bc080008908004eb0267410094081d93f001ab881b008009d9010a58801e093353b00000c80d201f1e8019808018490158888030080044903da2880383441b800240811bc9000230803c93a8c8004e3581b4003608004ff044990808e080031d005ff4801408011c308f9b4805a08be3800400806c35001758807a3e74fc001e0801bef0169b880180800b650cbed8801c08000432b3f80802008e4257000040806a,
  0xb4810000e08141370004348028b35af402c401b42c032c0dd95c0006136f180006080594b006994800a0801025009288800808005570299a88066374a5c005e080028d0858c080aa08002ef02318c808207fa28004a08000df08001c10124b500460807735000a6880123a94f4002a0800cfb014430801e080015146a55c809e3a0228001c5c4de0005ca92f68003408003e500d500801e08004d500b8a4816a08007bb009730802e0443040048057fb40020083877d00009480360805d950003688028a98348000222388c009408000e959cf34802408002571e518480cc080060d0079bc811008028ed00c90481fe08c96003ea0800a81018acc81240c3ffc001e080d96f0003788032046f6c00180800ceb24f064800453c9dc00120801e250b4258803e183af400160802eb7002a60806008008210085208054080024b01edf88012067644006c0800f7f08d7d48002,
  0x1000025080007f2fd8e100b2080002b0ce00483c80198dc00040800bcb00384c800c08144350015248032961408000499b5e000420800e59440724801e0800773002ca080e408031f700334880029022040012304150008403131800100d94b800023a7d14002a703c70001c0814c2300022880da08000a70458e48048ab4b44000c0800373053414800a094ba8001e061a0400720802e1f01216880960800af101bffc850c0801d89000a64800a08004c7041cd0804a11744c000a080fc37002e088032c616e40046083e29f00004882846119b000226d791c0020081606900220480603882040046081a4e3001860808c0800191009a88802a0801247002ce48010080a075003eac80360800e1d01f3988002083c4d900036481aa5ff410000408005b3063108802c08035770008f0806a09d674000e08009d900260080540800139033058802e08020e304379480140800b8d6ff7dc8082,
  0x865bcf000088800c01e460001e5e2f7c008a080005911f270814e08003130572dc825e022188002c0ca360004c0801d9500d5a8804a0453c4001204bf5000120850fb100005c800608025810011208046162dec003c28c1f40402074748001e18000531ca5d4807208009770187c881fe08117310006b4800603bb50000e05a0ec00060801bc51682a8814a080949f00b05480360475e8003c3e5250002e0801231001cd4805c08b087b00004480300802fcf097d9c800c080079f00386c802a0800f59037d90802402b048000408093190007e0806803f3700018224360006a08007b50074dc80724df7480014080050310670080060d25ec01680405bc004c0800107089e8c803c67d0340042677550000808006f10cbd80800402ed28001408087bb000e5080660803f3b044ec48030c3c5cc004e0801f490c087880400800d79491ce88314,
  0x8151630000cc80740800f5b00613c809608013f9001958820803904800362467d4002401bfb40002080007f08001370263e10028080006108000fb09a651001808018b30017a0802c080139f003c0880480eae48000c0801f39001be080d208003f11836dc80be08008f91d658080300811fab001c20808c080ef45003e08837e470f5c025e08059bd004ab0805e08009f7664aac801808006fd004cd480b62683d800164dba940002107108008212966c001402ba7400420801db70d96488036765ac4002e0800ed5005550802a29f67c005a080062f62ff288060080b6e30019688104526580019c080282107fa5880542ec620009203127c002a55bed80016080010d4b9c0c800e080036d4a0ae08010073a40005408007555bbe28801832ea280576180000d71325cc19a0828ed900039880220c01a4001408005cf64357c802e080001d08000e978870100089a9df000060844e8d00029c8036,
  0x26c2000160800425654d5c806c08eeacb000024803c5415fc0002080132d03b7e0817e07ccd4003e080823f000db8803c72a390005e080838f01470c80f008000612ba3ac80066c8ef8004a079a74004208ef90000a056cc400800800c4102d82c80160801fa5000ab0803607421403fe08000fb01065882880945a1100003880600810283002ac8804c0804d0f000960800c08425c30000d880261b2e34007c161c4c0062080050b0132808016080002954a38c802c08018a716b76c80ac0809f7700201c80500800d0102902c8046303c48021c0dd7c0000e080042d01def4801208001a5366400800a2a3ffc000c084e64300006c80080802e19000ff48046331fc800062c58fc001a669da800220800df301ae74803270fe5000821040f404101908dc008404937c0012050800005e031b9c00aa0803533071bf080580802203106bc080a2,
  0x172830001e080276b026acc80320804511000470801c044ec80012080011b010914802a244b000114080034706aa88803e5521ac00ae08003ad107f0082700a886002ac08003591acbb880240804c010006808010080cb65000ae080240a8b88006604c434009c154464000c25227c0084080051700321c802024a634009a230880002a039774000ec48e50006c087603d000098802e02381400141ee714006008119ad00196c800608003fb003a48801c6d4910003806f940031c0804d8100034880fe1390dc004008745c007e08006cd19b6f080320d70cc001843f9e400dcca106400900804b310348fc806e18ab08016608000ad01cb9c830c0821491000564806204e2e0002808000c77371908014172d680028080187f017cb8807a02029c000c5c4ebc004809b0bc005a08000970182988054,
  0x40ec0005004cea000cc0882ab30000f880040800061080008913e78100a4080065bc397288058080116301bfa883140c39e000f05c1680002410aee8003c08006d9033bc0808aa2f53c0046080071f88e42080126f75fc003c08001c116443c8014080067918246480d208003d1070f588036152dac01540800a7fbc805c8338331564002e9a59a8001252f4340032080834d0004d0800a08005cf00503480300800133487524808a08002ef25e948802c080069d632d5080460ea60c033c701cdc024c51483c002a080014b206e80801408060df000a7880181b81e80042093a1c0040080061743ab8c800e056ae8005e08010af0c6aec8050080250100f364802a080122b345308803611c494001827ec9c003027b0140036080316101f5d0807e080034708a994801c080fc9b00285c81e68af3f0024208001af01738c801ebaea1000424c387c002e,
  0x19bf440070081c0c0108082d5a70003b482cc08015cd0452fc829e08aee8002408005cf06a770803c0322f8003e5a1a0c004e0801843066b20810e071944008e0802b4b000858801e0d830c010208009250191b8800208007c30fa55c808e080078d80dbb88018088bcd90000d8806875e0d800240800641330880802408132410019a8807e0403e4000a0800665004b78800c508830009e44d0a400a808003d1006c1c8040080122b005e44802a107c7000180c9480012e08013490010f4803608117df002d38831c080008b08001af1f9c8102a6114f84002c081888300025c802808012df11a5c4836249acd8000a0800a3d0312b4806608001c92d90d880680b53b80006023884004008091f1002244800e81b750003c03b108000652656400966d9f40003a04c8e4005a09a4fa9000018804e0806f3d0036248014809594000405bbcc0006,
  0x43284001208001330b98e0803008017c9025800803c08000c708005ab0125e90008081bf290000e880100247f8003c059d60005403b8c80024080047fa5bd9080143be61801ae2ea754004e08086e900d5f080ce5e189c001608008590313f8803e06fa2400420803cbf001da8803c793df00046080058f00f5948066080002f061008820a0800d8106f3fc8044265f34001e084ff370003208054417a4800180800869332af8802808a0180038035d08007e08016d3182b6c8030b1e6b40022080166f08c568803c0826245000bd081ec080d5b500010883f2080018d0129c482680803fbf001824802a08103990041d0800c0800c9502a048800808003a906b13880940800611c6c780806c021eb8000e08014750e8474801e08001eb009bb0801602288400c8791f0c007602836800bc2574700052080e31100129c802603d5400030061060003c082f21b0000888036,
  0x8108a70026f4803608008cb0ee0f8802012fe78006001ef28007c08017f301d1308008080606b001160803408000fb08001af09b86900300801505011868803e0801247004d2c80241e7a6c0058080028d00e37c801e08000ad08001cd09b449001a287b9400100da0ac001408135d700341c800a030138017408013ed132b70801408043cf0158a8806c268630001608001cf00fc24802a974df0001412a358000a6ae53401020243900002c97744006a0803761038ce8801e0265d400500802f0b02680480160800a3d012030816416701803181b915801b008041e7004a78838a0da12c000cd29164001c0869115000024802a0800655207d808030087172f000120803e080dd890001f480ac675cfc003c1ceb1c0030c0fe7c000e080032900ace880242de6f000b4080004f08001b159279900040800115d0f92080142924380076080465d000edc8026283ac0005e,
  0x1d0c40026080811d000328806a08007c900969c8038080f68900071c805e0ffaf800080369b800c008007cf002b88803016e718004c08001a50800257012a51002008d271900005080700fef70006e080010d05f84c81aa0452c001501f85200076487824001e0802cad000dc88030048eb800781fc63801520587540004094848700000c802a08017b90eaa98801a0800869002f6c800a01cb60001804cbf00080080441700185085ee7ec6c40052048510001e12b16c0026021b38002808001e7031218802a07b7bc0074080a5e30093d48010827afc006c0857b5f0000548044080662900508c805a082f1cb0000c880280808ddf0070f8804a080939700451c80c4081c30d0002948030080881b0006fc8006102c3000560819cb1001c84802a4b7730004c1c82b8004a08886bd000044805208101c900054081944e8ea80204080076102a3b085fe,
  0x4bbb1c002a2530d000163fbba40030080013902979c80240a72d4000607ff5000600804d410004b08018080062f2b1580801e08000a307ad24809e054b380010c6bd7800200cfc880082bed4e400c802ee8c00b22cd330035408000c5035fe881d63056ec000408023ad00447c800822abc4002808001f700b2a480740800a6326a63480ca020e6800800810f51000d58800a81ef4c004208002950af1a080bc080028100b9a88136080016701823480c008000a701824c801408014bd03a634803c0c59335000004800a025bd800a4b40980001e08023f91299348282069640012a088543300002480aa12501801ec0800ac10fd0c0802219991400060808e250040b0802a0800f470018fc805a0802aeb000e2880300800101182a18800c080004908003f50e9b51003008420d90000f0806c1be1180042880884001a080003b0b4a00837c02a3d80012,
  0x38bd801cc02b7700068022de0001208005e78dc6c4800a6492180012100584002a08000fb0159f0809608022db0059c4804a0388d001001d3a3001f208016eb000d8c821e0d56b000b808009f5279ae0807e080175d027204801e0802969000ac88026c3002c003c25b40c000c1aa7ac000a080061f08009c70028c90008023af800340800061080011906e281000c080038b056028801a5f4ebc000c080050b0259f484c69ee650002a080125f01fa4c80120801b59002358801402fbf0001e023b840012127690004020a6f00038084043b0000a0801208002f9010b34803c05a5fc005207dbe00134086615100015882f4229370002478d958000a185b14001201e090000208001398ffb4c80580800293080029500999d007e0864a21000060806c0800935009078803208006fb0038e480160290e8001e09690c00081acccc02c4,
  0x94b630003808008db13dda084ea0801a69001ddc800603b400004e080149f23f6dc80260803847016198803404a25000380800f5310c04080f654fb74007208046c7000e508052dbbf64000c0570fc000208000c5192250806008003b9132e508082080249b01b774820abf4af8016a0800841003f74802408000bf023b54802a080064d05fab8801c0800d2107cfb080660803bff00176480565c403800360801b65000db4801208033a107b4a88076084d28500006c805407905c000808663c01420585000038080048b3856108004084ea31000108803208225eb00145c808808019510062c4809208004eb004730805e0800a990124a4842803dc04001608016ed005e988006080283d00cbac8044094648500001c8168066124000a5775c000181a7b7000501e62f000467a2bcc001e0800f290ba168806208000e91b916c80b2080009709e880810a080489b00c0148018bc9564005a,
  0x80fc43001f2c811a087e51100018081160a855c00e42ff7140036080102113d960801e3bce0c01f22779000052074664006c0800083080009703519d00860803e6500050880d60805e210011ac801802f8ec000c0800cb90e163c80060811f870025f8806c2ba6a000a4084e48001e07335400a8081cf91000ab4801e08b51000960a146cd000014803a045e1001c8253ce000f62fa60c006208010bb06445081300800f430043b0833c082f059000078800208006f701a41c802a080023b006580802e01cfd40044958c7c001008030fd001b54800e034fa0000c18b1b80004080006d0a2b4080c2085b4d100014c8016080025103e6708216120cfc004a080386f0021d080060479a4003c13cf9c002e0800515006db0800206fafc00300423ec00b4048184006408002a10cbfac8014080085f006c5c807608004eb002f8880e0080019900e6f8819c,
  0x3e53b400164d69a000480268b0004a0ccdc400400816fa5001d1c80de08004b102f04080960306cc001a080080f0073a0800a2d80340018080144d021834807e234f6000860813caf00101c813c4d790c003208000610cf50880841160900064080b9cb00a03882e20800ab50016bc8108032394025e08000a706f2e8800e0bc54c001c085f29f000234800807db54005a2a79c00112082c18f00033c802c080092500644c802a080004f073870801801d3c0000a0520ec00142e3954007e14ca08004606c9e4000e080149f0142a080c6132e9c000a080d82500024080320814fad002e4c802814a48c000c08002a10800397005845005002251c0022080178d1604d0805603e2f403de08001f30dcc28812a6e771400500805f7700ce9c807608008ad0b69b8802607d864002808007cf022104805a037c3800240805419010530807e,
  0x8003b30de574802a0ba6800112031794051808001f778ac3480d2d03078001008012470dc968800e080106900103c80341b2a24000c0846f3d00036c817424ac8c000608051cb0011588084027ed0002608005a7480bfc80a80452e400220802d3b010d708008080098502b2a08036080ebb7001a6c80b208002231c39b0815e20ae0c000c082490b00019c80060f91f000660800065080028724e585002e08051890004c880060802a8900537c800819103c004e08077b90103108022090f697000024804e080016f08001e70a9891011007799002e202b86400100b856c002a0d45f800080800ce50017f8800a74edc40042467e5001e819fae003fc080085f0028588060124df8001602a8640030bfdb4c003c08004ff0054fc801a0802c39030490800408039bb06d6088020081406f000a28800a0805ddd0003fc80200800c830015ec800a08001bb00ea008078080605f00b2b08062,
  0x3425000d20f865c00420807bb300b1c88010080177700e778810a05f03c01c60a7bf8003009f96bb0000188062363d3c001201e4c00132088fbdf00002c802401dd4400040807c73009c24800e0eb850001008001fd0800469007471000618cd74005c4f1e7c005a0802e7f000ba8804601d994010203aae805a20800277050b94800a08c255d000030800608016e500108c8072c53e80003c08002ef007638801e0802861013d6480388cb21c00420a7278000a9211440024080035b00666c80300804d9501ac7c801e080cca7002ca08284080098f001d18804c0800e950e4e40805c0801931006e78803a08358d900006c80329a60d0001808008dd015e8080580800815036510800e08075fb001754807660f8e8002608000970800329017e6d001e7f8640001e5104dc00d6080fb80024927390002608445cd000124802e0802417000888802c0800fad0035b0801e,
  0x8a01a4000e01cae000162cbd3400260806343011708801808244250004a8800c080004f0769a080100800ddb0021c0802608012c1015394810608000a701e1688032080b069000f64803608007bb00a62880221a9a6c01c8ac9aac000e08089090001d8804208005d10112348004186e7c00327b6a7800046269100008567020002a222d0c001cb7b84401340868afd00003484bc08082310013c4801c0800d85008d84804211e69800381ac8b800d008002a5006228803c08086b7000210807208037d5000bc4801a08007cf0082a8806a08003d708005cb00b19d0026162a58021a08155930000b480b605e888002808007610344e8801e080060702904c8008080b99900152c80280800c830a907480083c60ac002e0800f95001bc08038038810002a0800443045e14800c0817d0d0000c48004080121f000da480424affe8003c080187701602080d808000d308000ef6364b100120f5a9c000e,
  0x6a8b94006608061c9002a3080320800a813b8c24800c08002950480648028081bc3500150c8008081d78500035c805a0cddc0019e0284a4003048b83c01d40857fc700026c82ee37a32003ae0800ce50028cc80660310e8002213569c0038082891900005c800a0804c730015f0802608006470119b4805828a2bc002a08000fb08002830184e10038040450000420a498000680d534001e0c546000369652ec00240800a9f01a94c8048080151101eb04806e0a96000058260eb0006028df10000608015d70a367480300af7040006aad948017608015b500e53c802e2cb350001ea7facc00e0234824002408082090001e4806008005cf006eb4807006b874010e02b650004808172e500084080a8080040f3230d08398030ec002e608017cb009dec81200802a97023d548026098dc8005408059ff0016408072038d640010,
  0x2055580012082bd4d00007c801808360c001008002bd006d44802c08044a5001ce4813c082305300084c83740802fc300c4ac811e08033830261c0827203220c00106f16d40020155ec4000c0867d5d00004c800a0c00900026d92d8401206a5b6c004e049498003c1eb0f0008e31a844006856c20c008204f140003808009ef0043d0800408003773eb158802c08000170b8cf080060812ab70000d4806a08002f5091f508014080c9190001b880040801a8901ab20804e1c0c2c003c4247040062bc441800a0080201b008958809612285c0246080959b005c10810208000e501136482a80906a39000014829208023450188e8802a0f819c001e080289700c6488008024238007c080cbe9002700800c0a0b78000e7d522c00460800481004bc0801a04533400183c7a2c0010080fd310000e48030080fdc9000b1c805c0ae08c0004,
  0x80015175c1948066080018d033680809607538c003a3758a001a40800f43001488832008006650f63e880100918b3500001880aa0800751393cd480060803b5300f57880040f77d00026086cfe90000d4804c0800bc302b80c801a089018003c080999b001ac080220809cbb008e8c8054080e6cb000a4480240801c19001f1480680802e6f03c16480660800cb52b8f708060080033700f910801e40aca400302ed99c0016080026b0a4ad8801e08022e100d67480c008a100b00009c807e08004252d3bd080200800e35001a90801808002b304cfc08010080100f3a7fa080f008000352cf4c0821e0800d0f032efc81b013bbe401de08002e706c588801e3157d402280590f40042080f7630007f8800e048c94010c02142c00a20800c410013e08072080109d0040a4800216ba48003c06c98000908ec0a0003074e700000c0803e230049b880120801567005e0c803a08010c101b5d080120f5afc0002,
  0x256700052080080539831c801e1002300050103750000c1a63a800280800b3f01f638800e08040eb00084480a01c0b6c000c0809d3100281480120801ca50b41b080926d5cc40178035a84048caec69c00cc01ddb400ba30dfc8002408024cd001b3080080992600006080dd69001d14801e08082df000958806011c3a8001c60e160006e087e03d000034809a0381f000381f33a00046b13f240002080074f0032f08040080174100345081826403ac00160801fbb00222080980805e8b0071f0803a3f767401c408505f7000304833a08002cf022ec080020d28b4004e081736b00046080120e0774002408079ff004444801c13a154008a0851b6b000168807a08001c908002a1017f7501900800115119b7480484ea7f400e40a5f50500000c803008083d5000ce480140800fb500e27c808a0826f0b0003e0803c0800f25684158802e080229100239480e0,
  0x1018940082080069d00328880180804243013ae8802a2d43a400320800871001fd0816811c360015a082de7d000654803e3244d0003c35e6a800340802b000c80814ea50014808204081f9f7000d48814208006ad021a14806c0387fc006608006a319ca10809608014990109748240080008397ca0480362625a8006208505b700008c809a0ce64000ec3a10d8008e0868abb000054800cbbb99c002c08002a502f2cc800c052abc0004080277f0162fc80321cf9b8001208003550201f4802a021320007608e763d00006c807e0800e21114348808c080108700e320807008000c116ad008020080a83700044080ee2328b406740803cbf00e3748070059604001401ffe4001808001df08003d70296fd009c08000f10221e480300805189000d1c801c0819a930003fc800c3c2964000c102e0400ec04d24c003a170ce8003208015c10dd2948126b276c8006c,
  0x8024b50a6c308006086db8b000044808e0821c070008e880440815e3b00086080240815eef00275880a0c961f800320801387032c748012035050017a0bb9cc0058080017f1465bc803608006df0042c080380829fe10007908034186bb800b6083d223000314810210e208001c08024f50cdec0805a080013708003010426554006069300005404234800200801df500485882ee08204970003d48142080003b047bc880486f5118000852f7a8003a0804f25004bb48084080166900350480ce2d0200002e7189ec000608005d1009fd8802607a644004cd7349c01080d700401140801c09002214806285c8f8000c081077d0002e080100ecb80005c0843993000038808e1e5fc400fe2f4f10048a08009c7cb86bc80261ead90011408007c3007e08805818b0580014086c7f10001f0805a08005e70745c4802a02a488001e080e53f000134801008001cf189d2c8008,
  0x820fef0000a880440800a93008050808208007db003bac807e411c3000022106c40016378a800014080023b054d28805a081298300038c80784a472400fa08001a319e0c080601c38000128023b1003d2024e840198a5ea740036c7487000221f250400c822294400640800eb1005f94800e4793780006121b74009a08045bb002ad88006080098fa6068c8072085f99b0000d880120800dab004ca480d20800cb500f3c0803c08437f3000168804a080569b0003ec80100800e09024414800e01f86800102c977800a40800269025a908042082fdc000408031610046a48006081fd80018080071300c22881f21533fc00f80800a670196cc808e1cfc0800b420ae7000ba0800481015354828a6be8b8017e0801d3517325c802a0263580020216c5800060816c0f002404801eb6aa3000280800b1b0201c0806ec847cc002a,
  0x80009d08001a523b8150180080ba0d00013c80a808003b900a924800a080180700b4f08020080010d03e6b0802e050304003c0800623004dc4801e0838d9d000060806e080618700dfe4800403290400260636500022394404007e0629d00020115430024c080973700147880b202267402540805eaf005b1c800a243b58001808001cd08002e7010d59008408005db012c00801402c858000ad01c04004a6c5b300022080078b0060848006180960003c083371f00004881800d4fb8003e08219e30006a4801c08006df0c8e5c80060802197001188809210bcec00940800dd5002d24800e08009490d12c08042083d3bd0002ec805a54ad480048100000d080010d5b4169006408019450040b0801e08004cf017cdc8030024ce402cc68d35c02ca1455f800160802f09001194802007b7e4007008022b713ef2481280680ec002210fcc800d80800c9d009768808c042f400004,
  0x4a2c58002ed128fc00128345e8001a080215f049064800c080098500535c8012082327f000188800c1f6df00084545a98001cc133b0031808bc761000060801e08001e7008cc4806c080169700378c8008089d3400280808d4100252c806e0800e7505ce308048283e8000d208001191ab9cc801208a32800e8210138001808073930006d8800e0801cf3004d8480ae08005933cd240801e0801dd70008bc803a08200ef000e108018080055d39d4a0806ed12de4000a063cf004280800ddb0419e0802e65b854004a08051a301f1b080244e7288003c084345d0000d0800a0800a6f0300b4804e071c4000c0080020b114fc08288080006108005d10342f102ae11d0040006080707900e3d880400299880018081d55d000a6880442b5d9000480809d15002200803c1b5948001632b254000608660950000f08008080008b08000ef2bd6c100284baa70003808a5f1d0000808216,
  0x800eb126ca608050080071f36788081360801f49000b94809208087c700be90801608005ab8ba7cc80140800aa9067b74801e08013910029e08016080170f081a14801e1667e8004e08009e3482a9c8050080896300a67c8090080250708772480b80c323400ae18b010012204492402c26862c802d20800c07261efc8030080010f08001b702942d006008006c505fcb4802208008050543008084080bd5900016880360da3940038081fd9900071c8034027a5c0020080366b00186480d015f2dc002008157670000bc801e08000c1062d988042086f9c00520800d8b0026d080e6280904000c080490d0035e4804608008e906a5c080380800329013510809a3411b40054080305500051c80de046c08003604197c0024cd3a34004a08104e7000c5080a8083e6001060802fc307c32c818e0ae0a9900000881420800dc70a31dc827603b9b8001ec538ec001e090445300003080420806b9300102c80da,
  0x7b89ec003c08122530001c4803c024d3400280801a350056ac8014088635100003480b808001d30935c4802a08011c50a8ed080e008053f50029b0802e080002b080003dc6ac8d003289aa30002a0800e9500130c804808257f500007c811e08036af002a3081980803865018c60825225d6dc00c80801c3d00a52c80120801dc5007508801208013370036a480d866cddc000a080207d0025e08026080012500c91c8010080014b06d1ac80240800c91462ad4807409365c007c080543b01f07480140e9b0c003008005d10fe05480300800823002ef4802a3c65f0006008001a3077a5080be0800b11003c6c810a080006bd7008083160800337004aac802c0d3b8c00220a4bf80032088776100003480060802add0467c88082080821f000a2c81b2132da0022e0801ec5015f2c80360809841000c8880a00808927001db880120800f95005b14802a059ee00026080099b093464803a08001df100860802c22bbc8004c1f7f700048,
  0x20258802bc08006070d4580822e0802ce101076480c2080016706b0608028080969d0001b080085e45c000120cee6c008408186d1002684808a02a700003408050b700a66880180800f5301c5d880600bb1e800180800025080003b22ba39001e080164500e124805493d554001eb91bb8004808009890142f880180800871007a28802c15df400052080290508c6f4800e08002f596c680802e08042c5020d3c803608008330042a88092080042700431c81020806ac90013f080663d480c00be0811fd1000348801808dfebb000048820608001f301bfec801208000970800281056e29007608001df0bf88c8084080357701e294800207181000520e348400560801c4f006d608382914544000c08000a70556a4800e080790100a838802e0838baf00021c8018081d86900039c810a38fd8800de0807d4d00fc4c801c080028700aadc802a34bd80003e0756940010080871700099c80cc426924018e08df41d000010802a,
  0x80025902bd2880f807b7d800101fc24800560805245001154802408205b10001cc804e081556b000cb8803408000df022dd081a40800107080044301e2590014237440000a10020c007a08006834fe00880a812a4f800520a122c0014080b8670005a48048848edc000a08003e501294880f8d4c408001202a6ac000408a962100002480360834667000090801e16673403da080100f000e80804e0801877063854808a04501004865ed554002a08e74df0000508048080138b004fa0807e09bc16d00001c8006081fba70007d880040838a89000570804808069a30030c0801e0801ac901a5a48018080017f0fa38c801208002830264f0800c0815c7d0004f8801228f2240074228c8c0088286614001e07ac400018080307d00fd50802a08080f5002f9480843a5abc0044080002f06e62cc06c080040701e434807c344a6c00060800577003210800c079158009801f5980288,
  0x3e04c003c0808ad1001ecc8020089cc5500008c80123645100016b5674c000c0800cb900213c80260800f070049c0801808000490800191546a3100ea1126cc004c080e73d0044dc82e808392770000cc8014080ad0500167c802a08004a31031c8804e0801e3d000c64822803799c006408386a70001a480fe0839bbd0001d8803a89874c003209bf30001208028bb000dfc8052080177b000f18804408000e3012e8080cc08006fd082ee8805806c618005608e39c002208462d90004c8810201d8bc00320802f8103e26081020339bc00be0800bcf039ba080060804cfd0018cc801208003fb00e310801a60fa9c0022080009da6f9088006100003d250b54800e0800e710920508006080a6cf002d748072080a5cb0001a0800a5c5fa4002608004ff104b40803c1db4d8001c8b4df0004209658f300000c809e08032170083b0806402f6880012abb274000819db7c0130080033d00cb94849e,
  0x802c09094dd880840810c4f000370801608078e50004a48024087e7c0090be48ec00060a29f0004808958000144e74d80052618594010e0a198801d4058c50006208091bd0001ac81860486e00016a6269c00e008081b300a90c802808034810005348008c51b6c013c080013300d82480960802b3d000930804808097cd0001e0813488e148002ad35af400360804739010cd882681030380068050338007e080028d08006830062850016055650000c06d548004408075f5000e30800a084afcb00006c806608011fb0117f0802416c128014a08027d108792480c803e86400187d09b400e4747cec005286167802044c806000da05526400240805c510091cc80f4081485b000fe4804a02f528001208077d50024a4802208006554dfc4080241eb92800c60816025001c44817c42c6d400466d5be8001e,
  0x229b800a62dc174014a0800095249d08803c0802659000bd080c603854400ec089a42d0000c480280335340110080298f05146481800802b33025e748406026eb0001eca5264001a0802303000a00800a1993bc002a080052701af28801e080a3af00b94c80560800a131b8b7080060807e43014f84800a0272d000245be9d800201f0e68001e0913cc00a819b4b402aa082698006e080630d000bb48010080013908003e5015d2d000c08004a3004d1c8014080a03300080c80460801fa5073e60803c027a38020008028db000ad880c0080082900d62882400b3f3801d80222480074130190006a033fe4006245abe800060804283001b6480460e2f20001e0803a6300141c80180800e8f00135c800274ac50004612282c00ba080006d08001bb27c9f100620c78f400040805bb100a0a4807a5cdd1000060807a11016c4c81380800fef002aa4825e,
  0x80474b000a5c809c01fa6400060802627000a5080a884db60000216754c0036022070007856b840000a5ca054007408021b503cc1c801608020c30989e8801e0825fbd000204805629c59000160800ce5648264800c03540c003217ea78000a03002400120e6af0000c484698003c080024b157ec0802408016af1b32288054080015d01a5508074084075d00008880a2080157d00bbe4800409bdeef00000c801208001fd062898801a080613900479c8036080f2ef003b98806010b538002a08028310cf29c80fa080016f00fc30818e18a88c0022758df001c8080025fbfc82082fa0ee854012e030b500030100008327731080183a9f000024080013708003ad012cc90076429d14000608001f3238440801e162d8c0018080038b879f0c8006080026b042198800e27e39c00180800dd50037c4801202087801362c766c005037bd9c0012,
  0x8020e7008998815a0800709051aa48086080036d00803880c6325c84006c08007ebac510c801c03189c00c2080055d002db8802e0800fd102e44c805c083150d0000648154080044304214480440b965c00ca3a548000a432ae08005409de03100001080180800259015aa0801c0800e21002d7880544b64800032a011140094080431f01f8fc801e080064709be088096088f7fd000024806013757404da024018012609bd4db00000c804409e39c0034080035b2132c480140800167080025100fbb50040080b21f006b4c800e0874cf500003881c05d388800300771a8005c080017517b880802a080e995002354800608082fd00f3e081900800101d50900805008003717a58e0802497f9a800180396f8004c0801ea10063f080680de380002208004c70032c4805a0800337009dc880300800f4300b9288140080d405002878807c0abb7000da02ff84003cd79d7c060a0809bf9000b10801e,
  0x6df23000504fd930009c212ee8009c08000c510c8e0c07c08088ed0004088006083f583000474805a080018d037c08803202024c00220483c000540802bbd001fc88036056514008c0dbba4001c0800b9900a8fc801806f4ec001e8ab7f000240cb2c80036080090515d0d4804e0801e8f04dbe0809808008bf0d8d9081d208000530d8dec800c08030fd0042fc80fc08021e5001674804408005174ef66480300803d1b00049c801808046a9000484805a080375d0014b0803a08200b100008481b068054403da063e9800d601d244002609a38e7000010801008772e100003080023c2cec001c0803419077c9480720803d03008df08038080058f012140802a01eb54000a08000c501f9c8803e06e594004804a02c0012adc3a8000608009250562dc80100813d0b00018c800807aedc003c2d63bc004e04bb18003408004251589108032098f64900001c802a,
  0x8004cf080058f0042f10026080259f02299c8012080d013003d40806405f7a800cc354d20002c08038990006288244331c8000a205058c015e080014b042680801e5c380c001e0802b9709dcd8804008079cf002c288042080041b06a734800808005153a1aac802208000c701299080b001f250005e05c6f400bc07984c00460801693001b30815e0bfdc401904748340002080279d00d730801e08063eb00127c800c9d07fc0094c40884014a12fae001e80800f67015e50801c0240a8000208005cb13cacc80dc080305906426c800e21e74000040803517017028801e01fd64002a0800ed54e42d8812e0800443085dbc803c080028300a88c800c20c9e4007e0800fd1264bc08136c67884002a080051100738080f20a3f5402da0804fbb00bd1881f4044800007e09246e700001480180804fdb00a8dc8036080aa39008108805408002a54a8fc0804c080a4c5000a08803c,
  0x80015b012c3c808016737400825df9c000c257016402400835f8d00049480ae080098fae38e08094081721b00016881ac03c520002219e3b4001a08040bd00362881f80802bf30019d881900800757021f788008080094925aa588016b0fdcc002a080041b379968806c0ae4b0004208008f9016a6480660800257033360807208009ad1be5ec80748cebdc0090080178d00241c802211dbd00230080894d0004f0800c0800a130022d8802290fabc007e08000c1308838802c59d9a0017203d6d4000633a950004808000a71351e0801a034144000c052454003608017f500182880d6ab4f4401280f89cc03de32729000600806367008c508070032b5000120801f9700e7cc80720c1878001e0bf48401e80800f7f03c704806c08137d50002bc8028080010f034b84800c080031301c0a48024461fdc000204ebb000120c44d07000004802e,
  0x8011450cd648802e0834efd00006c802a0800a990051188048080120d005ce8804e532a640054080c73900039c81020711c0035a08010c1011ea4813e0824fe30000908006d8d89c00380800259078cbc803c080009d510ff4803c115b34000c0d85bc001e08013691e42b0801c024d38000e08051a700cde48004080b573002a0c80140800dab102d948082080109d004c9880540803afd0083a080e40800d3f047bf8804e05e74c02de02b100001008030fb02dde080020800427006cd480720683680018019b8800100854a190000a8800e0800653003f8c8006080810d008380805a05568400b408332d700027482a60221f8018c0806f7d0143008108080c4990002b08028080081500eb20801a08be9400180edd540012d7cc3800b8be9c98001e08003291c536c80541f8e0400060805fb3001a58801e047fc4001e1751400036024804000608054530004f88042,
  0x81a281000420801e0801727108fb4801e080060d00841880a87aa82800260440bc001606bb20003c4693f8002ac77ab400020808e150001d0806a43efcc0036055bf000142bf76800460807de90002ac803c023e8c002601d8280066209624001008019ed11bc14802c0800a7b0683b48046080489b01cb7880500800827016f48805e0805e69020e14814c080064100f7e4828e080187d0433b8845601c4d4014a080021d080044300be89002e08155150035348026038230005e08036070017648030080035b01656c805c058024005808024df02f79c80120814b87000228803e146aa4000a08001a50364988018080005364e9d880266d65ec0016019c50007e2a4b6c003006162c004860acd40140096d467000014817aa6a0f0000408000d3015288806e03c29c001c12b844002a080097100ca20802a04926c0018080202d036c0c804a,
  0x8009e38708dc8042080399b00dc5080b601ab9c02740813fb70001a4801e302be0004e088944002001ce1c010619e7980006080050b003414800208022ed070aa880721ee404004c0800107079dc48014070b5c004e0837c63000418802808000a70838c88002084d8310001f4802a08018b9003440802a08016db0017cc801c0802267000b6480aa08a5caf0000e0825608f82c004825398c0006061f680128080024108d5c8806a08013ed1f75d481fe081751300061880860805cbd0030748096080ae130002c080180800c2f01dd108118073b600110063c40014803711000d4028078000c07caf000781000067067100801c080aed1004308803608003b306f90c800e0806d0d0074c080f4080014b0733f8802480fc10001865d5a00078080fd0f00015080380804d8d01768080180533b00754080023901ec4880c8080b3c50038388048080e63f0011f88012081b911000a348022,
  0xc8b28002208007130e3c9480500800ddb01c59480700802a01000b7c802a080006551e3408056080139300218c8018c6254c0012081b5bd00014081900800049080011904ea21005c1d375800100803c1101a8c8801a0c2ea07000004804008001df01c014800e3d24e8008e08099af00b22c80ce08003f108004a3007941045a0800dcd0ed4d4800e08005930028108010065d9000080f394000c6080c575009c0480120d4a1000e8080185502f94080300f4e600050739e4000820242dc00424a1c18004e08027e300309c80800819817001b9480220800095065898802408001cf007ad0808008000f11e013080d808042cb01c3a0801c08d32c7000018802a5c825400600fe3940008080045d709064802e0832b990000488090093ac8000cb53a10001808000495d93c0809c9e455800780801bef02c44880501672b8001c10c8c0001a0d8ee4004c2132ac00a40801d8900245c82bc,
  0x838e9000560c3d0c003c0811bf1003fd4801809d097100001c8058061b6c00080800c9500175c8094cac74c001a289580000603019c004608020b90026e8805c080378d02c5f080647a0d18001408035710037c08070080230b017be08204070b48028405d95002a4080008b08002950323e90198080b8190015d8809c081727900012080360801183007494806ea7e048000c23e240004e0802c930010c4800408018d900afd48042080017f046f68801403e65000480806c910208a0800a0b1a44005008003e500bf54800c3b34d4000c4aed840024080f743004c7c8066080b8a5000428803408000a33a650080aa08002ab00791c80240800c7702c3e480d608073e7002088809202c81c00040802051088b0c822208000ad04a44881380800e9b02eff880c80827dab00026880a80397d803ac081c03d0005a080020a73fc000c08041f303508c805477a0340004084ad4003e,
  0xcac70001e0828c7f0002148006469d18005e0805fe7006b64801a100005941ca3880420803f3d000e74817256955002000804b43033d7080f01c30d000280400e0002608001c900a47481da08130e1003be081800937413000020804013e7e000c01141e0000e04bcdc004c0822bbf0005c4803207b3980054b94aa00036b2dfd400280802bf9001674801e08007bb00784880060801aff0042fc805c04865c00220870ac300006080ea09f534003808262a9000134805403dae4004208f80ad0000108004180000d080002bad6419001878fbe800d2082ab4500009c81e6d4455801500802ee700e1d885c40800dbd5a5fa080020805a2900040c800c07703c0004087fb65000024802005a6a4003c0801ab107e3c4802a0865fed0000b0801e0800cb32b0ea4800c1cae9c00720c7e88001002d6780054080ac57000150803e080283d00e3e4801208063d9002b908010,
  0x800c0b0c4008806e0802065001bac81a20800827004518824210d34401200807d63014f2480180811d530005e4807e0802e970004e88036080244d0009dc803408001190800125013a05002c0d4414002e08003b300f6f0800e03baa40082887f10002003a1b0005eb2f974005a0800053031c80802408007cd005e38804e1a2dac00020840ea30000c8802a0807e4100d2d4801602509800540800d7902b650804808024c501a9a080320803d3705cc24816008099d70048b480120800107014d48804408bc191000070800627abd400280801c2d06672c801a08007b5108380804015c6000162080062b4f6a4c834802f5a4024e08015050037708040030690009c0801d5d0148688090bfc0b8000808002f504fbc880640806aa3009f60813808008f932199080b4100001f0b4048802608004090045c48016084cacb000030800c0dda48002630def4001e0802683063110800c08070c300e108801e024ddc0036,
  0x80014b754a18806408004cd0685b080a46fb3a800220830b410003e481bc0801039568a1c81be02ced0011a0804e5301366480ac08211190000e48078032a24003008003f500425480a4080f9a300028c803607bfa000360802ff5001984803008001f708006070097f500307c08a400341fae8c01400801693084d3c81ea0802e5704d41880361fe054009008008c30283ec805c08005993ba77c80465ba1a80018080064d00382880740813d810018108004096f18001408d7521000020806493220800aa02419c01180800623004c74833c080022d00dfec80c608001af01941080084930c0001e08043af000524804608010e7173a4880380811659001538800401f380000e080ad5d00091c80420800a7fcc1e20800605d6a4001208004fd206bf0803003629000340803cbf0015d88020042038002e0803c5301386c80140c55e40030928f7c009c0df61c005a02498802f8,
  0x80295d033d808090417d200204d8fbe80008149638016605402400085e524400b80979d401dc08001c104fa8c803401aa5400c008029bf01758c8050080012526910480e20800f17000eb88002060dc400400800d03751d1c801a16e7c000c608040a30035b480ca0808a790001e080e0b31b60012aa5a0bc0006107400001808023b10435f0805625b0bc0048080055d5711ec812a050c4002360c86d4002e080085900e1788008081c805000088806608016af01c78c8046080037138a09080140801d71021188807c08011c3055350814a1d120400922dd3b800dc08025f9010680804408161b3000ba8806624868c001e080017b99bab0800a0817671000ec481a40800af1006414815215a550001003933000140801f39126cc880240805c33001d608016a2d6ec00021be0f0003c03050800060801069089e04800a08006fd09d0088050,
  0x2a49bc003801a014004205b31000340801a3f011dd8808c080acd90055d08012155a0400522308c80002080095f007de4802808074ab00036c80780203ac0042080144d2c8260802c0a90e9f00000880be08170db000ef480aa07788801f808b527900003885c20810127002ed4801a1926100016080378d00963c801e08013191dd738800e080410b0059bc80ee08007e1004e90807e080dcdf000114800c080035b00470480780800773034bfc8026083a4830000e0804222e334001c4d3c4c00386ae64c00100ab21c001a0800a7b00316080400800b29011a6080240800bcf1be65880141ba990004608001518314a4800c0802ff90a872c803c084af5700006c80080887ee100008c805a08076b5001e5080b40800ef901d5888022080949f0033fc8032080122b037e80801008065e300fd20805a08325610007bc80860519e000c408032f90005288014b46b30007608b2a5d00002480380801a0502a05c800a,
  0x595c800f202fc74004e080047f024a588018287ee800120e1a64002a080006508000a71172b100346fb2f8019482b620008e0800b892c7aa480320800233022ba0803611b9f400100837aed0004ec809e0205d8000c02008000280804cfd000690814403ab4804c4080591b0067a0804c08000f13d0ab88020036c880064cf9d80001a081b155000134803c54ae44002432eae4001e01a8d000a606a11c0008090a84000c03693400406e736c00800836140006c2bb100028080094300c60080240ad7a80078080c0d9000cd880cc080ce7b0003f081280881b89000020801874ecf000e808004557904a086663b634c001a08005f3002f2080402090a0003201aa44000c39376c00300802db50004fc801001e4140092234c40001c0803059008268802c08072070195d08060058fd00046,
  0x1c284001208000530800185060451000ed3db4c006ca04a8c00060823b85000790800608006fb845534806008018df056e3c803a080a65d00423080c2080305b0038d482fa080da1d000a1880e408058a3004f908012080085900260c840e0417500004028038005c082226b000a3080040802ff5053238804a081e24001002b8e4003808014e700749c80420803af3009a608016080292300c44480303b8044006c0710c40078080011b0800241014a5500180209ac0032199018004e151fe4008a080009508004c101aca9006a47e9a4001e0a894800560805e9f015e8c806408000fb1f197c804e080016fd2aae8802c08057d100a1f0808e0810e4900140484e008009076e970c81860803f3d000c7880c60b31b4006e5633800048081297f00013080521caf1c0042080004f05e7b8801e08000a308002f90210fd003c87f6cc0072319a1000140882c75000148802408016e10986c080720809073007a0c8022,
  0x1826b40016080010f056f40801e100007f234bdc800e2b2d88002e49b2040036c21ba0000807feb000580801625006720803607b11400060804d2f0039a8801409c04000760809cbf0049bc8024081bb5900054c8194b2e1dc009a03ec70052a085215f00005c8010080245f000654805009c19400220801fe111e3c88014027e9000100838b430006908054c2de2800ae0a15ec000608108c7001200806e08027950051ac800421491400c8083bf5900009480a00318540104048014001003b7b400bc08009fd0671a4804e2a3eb000400800071129090801a0801b2f07a4a480b80d109400ba041208003608007cd00273c8036080011907a8e0800e1c510c00609dba7c0070034a9404aa080057702f4f0810e080011902c10c8012095a1cf00003080266cc33400040801a8902c91c8008354cac00c00267ac001c,
  0x26baa80094267ed001c408002ab00e608803c0801b3b15caf080220803c9700780c802a08000ad080015116b139000c04854000da0800f53006dc4808e08006c5009ff0802605f7940094093e3f100002483a20860f7f00022880960899fcd000024805608004c1597aa0804208076df00d2dc803c08003df008c8c80520800d130066c0806602a174001a08006d383d4c0802861ef9000140800223088e2881020f4ce4000a01ffb0000ec72a34003c08003971748848016214ef000ea97aab4000e080089f04a980803a08344050000b480861ad400002e08007550d7064801e0820ed30006188062022a84006001e274001201dcc00006431be4009008cd37b00001c849e08003d7129548825e080199700abf48270755df40022080048b2fc3b8802ada6a9c0122089078d0000a0807002d600004203c09c0024b8a97c001208012370242d0805002c7100042,
  0x26d34c000a24dfb0001808035dd00084080060801d9f00eb8c80260809ba10002688034080100313f38081d4081f0390000d8826c650c0000160800e8700396c801e545ad8006e0800209122d5c8022080089f026118815008037c9000f788228bd1f68001208000ad27009c80080807e290060ac807e3d8b18001233c044006608035ef026ba8801c233550003208033fd00d394804c080456100036c800c08000c504aed4800e08006f16e6000804e9a0b74009408108c10013748026080bcb7000a1080060834fab0003a4839608003fb080040f003ad9000a0a46cdf00000c807e1ad7080014080758b00098080100803c890004e0801409eab8010e080023305750c810208016a900baf883fa0802ea5006c84800201a560001608040df0045fc8060080a597001464804e08012d10526088032082a34300094480167fa148000808001f31d27f8807c40f20000840800301040b4880c238d134004602b7b80128,
  0xe5de00060080253101d5a0800a9c1bcc007a0800397423718801272382c00060800bc3006e1880e208fdcc000c080546b00626480780826e6900045c806e080184d0fe5008184080539500034885a00a10b8001406775000360802f8308e324801c0201e4009c0800b470483848122085603500007080c472223800961a0d84001e08001bb02ef80805606df4c00120804109005f90803408002f511acd8804a0c793c002408252b9000064803c080089f006f7c80548e584400125cad88002408047a50230e080a0087b427000060803e08001752526dc80488a78c4003408006c50055ec8032065818018a13fa94003e080398b000d4884500b84c800ba080077302141c80040f92dc005a080d375000318803c0edcf001a4080059303532880060800ef92d26ac801408000df08001cd04874d0012080ebc1000ad0801808d620000608005cf00a24c800c08d36ed000064803c,
  0x8105f1002a38805e0800d5500a2cc8006030d50003c72b808009e080240b01bdcc80660eb13000d86d9ca0004016e5a0060808006fb0323308010080128f0227d080122a93b400063ff00000180a017000384c22e000480680b001380961ba9000020804201ac6c002a080615501a518808a0cd958700000480540802e5b09668c801c565dc4000815aae4004008015bb03e334800c04047c0086080838f0006a08114080013d8e6418806c08004090d2260803a0263f4000e080017b00c550804c08001f316b228802a080074f049adc8084080031305360480fe08046cf0010a0845c08005e700266882a6086d87900011c800a0632e8003c0ce9d000200804c070002f080220800fe93d67ac80069663c000180817ce7000e708002035b4c005e2374b0000e080477d001afc807c0261b40042080103f001098800c0801c5501b8a0818008185ef0001208080,
  0x802e93073860804872231000080800713015c80800a25b4a40002192148001c0800833003510809c080e4470039d88324080152902769080a2a863e40014085687500006480540801ab10af52c801c08013430028d4803e083160300023880dc08032a7062af0803008024bb004a7080120802b27000e4c8032489298018408004ff5cb74081b00801ae30e20e0801e0800029080007f536575003609cdc8003808002bd06bbe880480818ed70002d8805832b42800e6080486d002ef480400395dc008c24ca9400fa08013f9000f9080320805ba302131c801208009230e4b0880340800c5b0081c0800810b590000c0800985260bb8800a099b6400c208030d101708080060326d400282e7acc00544ebf040014666acc012c237cdc01da08001190ac5e8804c08007790033f0802a0802065000f3c801808025f90a2dec801a08835910000c8803c08001cd3eaf80802828000055bed5080021860d4002a,
  0x82f39900014480660801d3f01bc90819a2ec024000608007cf4a38f0803c080146f0838d880580801d2100199881a40800cf71c1b20823cd009a800120800a6f3a04ec804820cb64000a08001bb08003fb00aaa100480800e95059d9080240820975000648801e083cb3f0000848048b17344007ad03eb8017e080079f001fd480aa7bbae802ca2de2b4002e080025786c7788036080701f0064d48042022fc8009c08032990014a08002040fdc000c0e141c001008006112e863c80540800eef00672c802c1a2dfc0052080082700a140806c089e8390000a8802a0800c8915efdc803c080201b0008ac800e0804f49001100822e08466250000a48336080521b012a18809c0800b03002300800a08001a3108c548062080217d0017c8806a0de4ec004e1974a801b82d24f802a60800065080006b0812cd000a7afd780008035e18000601de94001c0b247c00a2080017f1ae170800616fddc0012,
  0x800a1f019f8c802a3fdcb0001e08065c50002ac801a0804d6b00c1a080105e104003fc65b03800ea081091b0010bc80480800d810273e4800808018c7001d0c80160800ce303c438800808000ad0c7508808e0ef04c0062339d2803c44c2210002a08015f7000ffc801e09522000420802e0703735c804a05ea68003c0800a495dfb5080960813199000b4480600801ba707e52c80367f377800121143bc002808018e500126c803c08092d50011ac80080801499005ec4800a0801d890787088014080010f021980802a13e80c00b425e9ec002adb5b70011e0802f7d04c3ec825808010f1011f1c80680799f400066c5908004e0d1c8c0028c100740038637a5c00641bcc3c003c035b1402fc0f124c00cc3d9e7c001e08002832d314080102ad1a000200805d55000820800411e18800960a8330d00000c803c043af4006c,
  0x80e4b50011f0803c04a7280094558ed000300800425127b30800c080024bc650e880080eb7680064080c18d002460805a0808131012b04804207dcb8004201c14c005408001f3019224808c3f6acc00060800e8f02a878803c4fbbe00016080813b00039c801448a264000c0804e6700428c805e0a3b18000208006bb010cac802808119ed0008348030081858700027c800c0809b2f00bbbc80bc082b4c300005c80a0065844002a1b80a0000219a8dc082202d598003008003a96076a8816808001e70bfcc880100800b8d001c68804808006ad349e78804e42021c000208001bb08002f50087c9001608054530005ac80060995a0002408005c9002ef8801208009fd0043ecc026adb858007808003b34a328880180805383001a78800a081c14d00015c80120802821011cd0802603064c001c0809b9f000e048096c0252000420aaf1c000e40d84000100801693055fe0807e,
  0x800d4f019514803c0a957400400803419054d5c80a402936c00e21210200012080068501796480200292b400ee0817a4f0004e080140801e8f00c65881ea02a23401d64f2c6800341a3550004208001370210848018abc72c000e3b15c0004808001dfa676b08028119d60000c08005511f8cd880140e61a0000c01f678001eb8d94400880866a4500003c80860804ed10035f081e4878dd8010e1e7aac02e4080f8770001b4814a08002596c6410800a0620dc010a08044bf000958803008067cd0040b8802404282000d69156b40092080642b000f1080a2080371b05c8dc804e2451100046080281f0b4f24801808017b903cc3c801e036a9800080800293007d78800a080028100e13c801210000474a523080546ded08002a265f2c000871cd2c001608bac47000048806205ba74003a34cec000980804ce7000a308780,
  0x2d617400120800049041640802605bc3c00400800469014b14806679bc4800140b848000060b048c0016080658f003e28801eba99fc009c081d3c30017f4802a0800ed104b78080540806d7b00f76880440803ab7001750801605ec8c00120d4700004208016af002cdc80360884d00042080040900e2bc80360803983044a60800208001d3080055701111d00c408007c9021534801e1ab788001812a2a8006008013df00cbe880024f1b2400e4b354d4003a055d5800540800e3b003780804e13f434003c087c18900003c80360802f8109300080120801231263c9480140c479c5000004805a19f700012a08006df00dc148170080063d0030f4813c080909b00278482a829aba400243bfe84007008000bf080014b2291f502c6080295d000610801c08004a3d2b388805c0d3e20000a097a42700000c8062081503d002a58802a081d66f0001e4803405c55c002408035410258b48050,
  0x4f47b000760800be9065b7481200e8c7402c0080055d072d6481aa1da790004e084fcaf0000c4807c08000c7080010f0c552d003008193fd000dd4803e080668b0192e08006af0ff4000a0800761014d00800e0801b3700b7ec800c04b124004ed58cf0021008000610cdc30801e12945401f204d510004c08006c5007128801808007c3092c28803c080aced009930815e0805bd500079c8096080153d000f9880047752c0007a068c4400123b8c4800341338c0007e08004bd00470480305b080c001e0d3cf8007808055b70011b8804a0803bc30041cc825808007ed053ddc8016080c72d000d0880060815ce500173480ea080014b039ac8806212fb540030297d54001608113ad0007c8801e022e24001e0313e000480804e9b0021f080726cd35c01d6633e80047a080015d00fc04802e08094e1000a50801e3270e40008144544003c09640c0004,
  0x8059ed00156080320803f790034fc801208006110107a8803a08023e3005eec803036eed4002c0801a2f002dbc805a0800a850c407880de08002bd00622480120825feb000218802e080095900845480b6200cb000c608003fd156e8480040803ebf03df74800246c2f80030028448009c1aaee004c80a5b30001c0801ecb01ab0880302c73180090ce1c78001e08008e1280fbc80a808000bf02c2a4804a10000471ff868804e0803db5001c5480425cce78000a02013c00a47acb0c00d2080cb3b0019e8806615295c001c46b8dc005a08000df080016f04a5e1005a08005db08c3048092022648006a080144d000f24815e080115f001b8880280800d03013c98804a3b963c005e080283f0032b88012084829300030c800c083233b000084801445712c0010095256d00000c80205092cc01840824d6d00009c80480edfe4000e08050470072a08058060870007849bb400098,
  0x28410003c080063d0027d8803e080085f0189c4800a084a6630002288024080042d0356a08038028570001c080215b0b2d28801201f554000e08000e308002f5011e79016275703c000a056fa00032080077308e2dc82b608005bf2c3eb082460811ba9000204815008037a300164481f2881700002c0a7b9b300000880e20e23d40002029ea0001c080142f0475c8800c08011ef220dd0803e080be270059b48048080085d02d3a4806007b3f4000a080040f0e8530805a0801acf00a4c4804a01cb080094043a4000d4056168001e080043f0242ec80ae080023b012b008034080007f03a4588008188c18002a080222103320c8018080022300735483e2080222b001ec080e6080050334924c80520465f0006608003051e9bf48014080139d002edc807622c590010205267400de08016f90633308126026dfc001a08067c1013d30809004e71000c608055fd0097fc800c081cd150008cc8046,
  0x8008db0026fc80360c5c68009008faaad000038800c353720003a0800161198fcc80a41ebf0c00120802ec3025300802a08077c500036480120800313080035b01e66900367a03840082023ec80042081d771000924800294777000060803b9f00dfb4805a8a62f0008e25902c000e764ab8003625c2bc00820817e37000198805c081364300023080ea7bc4640058597e040006080032b0b682080860802f290253fc807e08087bb003058859a08540ad00027480ba08385cd000430804c1159f800180802e19006498800e08015111a1a548006076b40001608008cb0242ac804a080027700f680806a08006bb0492b4806808082cf0002fc80ea547da8004c08218e70000908026080531500e834800a0863875000030801208004ff00819c803608006b9022f80807208008f50100ec8006332cd000429d470c00181198bc00247a73e400909795cc001e081f5230016388024,
  0x80d6a5001900819e9a4bcc01080802ed3014df482e6b355d800d208008bf06930c8008104edc00540828bc1000074803409d6ea500000c8042026ca0001202ab64000e7039a00010042840003e01cafc001c08001a50214d4808c07006400ac024cfc000c080443f0024b4801a080028187f350801602ab340098080014b871a1480c40812e690040d4800e113b1000342bfe7800440f7160008219e47403de2880600032d98a0c00100800de516fc8c800e0800a7f14a98080060808e7f0008bc800c0802543005b048012043a9800840800ffd0372d080d234c72c001c01d694006e04511800f44788f000d808015250175e0803833bdb000280800071080010f0e87a100120800949019e0c80628d1a080064080017b04263081b0babf1004da06ad340006080001d08001911936b1003c08566d100007880021adaac00a8,
  0x800551066058817a7dea2c00400802cff001434802a58a040002408005bf08005db0037c9000c080150b022da0808a056e1400ea1b9168005408005990044d080420c15b4001208015370017888024080007f0821a0801808000c70141f080300803b7b001590805408002e302dee8805608e2aad000014802812393c0062154178001612645c005409bb8c010a08008ef55118080120804b3b00040c80340d9d640072b142f0004a080560b02226480103c72e4001a08012b90908f8801208097b10022848006bde2b8002e0800647005b2c805c080033d1d85d480ee080010d7a6d1882e8100006d046698802c080238f12f760800403f828005c08046f901e260802808619000240804f75005d48803268c28400940f6bdc014c1aa3c4007c1c9e0c00300d3e6c007a0800bcb004fa880540800eed080dd080723e72e4001c0801999029d9c806802ddf40042,
  0x2a21cc0006080615b0047d08018466da0006601cdc40032085c03b000070802e08024cb013b3c806c081c41d00024c802a0800cf100313880480800a57cd1418801208043bd024c84807a080037700af40804607983c000208007e11b5cf080c40800dd5012f48801e0811659000474800c08004d53184ec802a061680002c0256a8002a028bf4001c0a236c00180800dfd6937bc80200801e8f003a24830658ad2003e20800a8500d55480323c37e8000c08045a30007a0803a800e2c00446172f4001c08036af03d1c4800c079194000209e9331000010800a08010bb00237c803869d384001e2158f0001822a5a0008e16b1d4002401fa7c0174080187f002e44806021513c00d4179ecc001c031dac001e08007730073688036147e64000c08001dfcb44748038081fcff00067c809a0801307003c90804414b448014a080ba2900af248396,
  0x8001cf2da7608006147794000a080472f000480800e082534000c16a614002e4ebd3000020800d3d06aafc806a0800da30011b880de080366d00bf7c831e0800eb903de60822a080226700853c8060080150b0067c480280800c771c3344800203dbf8002208ea340012075e100066085485f00009c80060821d550001688020083861d0001888048080152b048c98809a080384102dc54809c083a69300060c80380800a31007db4808408015cd0c0fdc811814831400bc08005d503253c808a8098580186719f9c0006249650000ab9dd140042021408005a14aec40078080157d000bf48050080e417000104801808011e70455cc803608004bd4fc4f880520fef4c0048080047f00f66c803008000bf0173f480e6080041b7a7b78834816f418014a318c4c01f2080002908003fd0cd611002808009f50051c0800c2351b8001802944800062a3a8c0036080002b080009d0c57010012,
  0x8008211001ac805ab75bc8000208001c900bedc801c080009d221bbc801a57eb78006a0800aa901566c8054087a5c004e1b19e0001e075e940042080069d08e4a0806e5bc01c0066275858002808003590048a8803c0803fcd000c308020180170005a0807663001f84802e0800191080021d04faa1001a08b0e9300001c820808013ed00a404843e1f1b20006c1c6ea8001808037a9003be880420801a9305a93c800e25359800287b124800266243dc00dc2760b40108080028156dcb48102032070002616cbdc00665c1b68000c080d12d0001608036052afc001e949ce800ca02f36400800e59c4002a080f595000190803c042ce80012081666d0013ac80224dabd00044089afd9000028807808002bd01ffb880961c044400460800269acfbc082c6080125308159c81e40ac80c000e080038b3d21708010463ef00008,
  0x4aa400040080edc50018c080f659fff400180803edb009b1c80380801b47006c8c802e0847d0d00034880f003c61800180bdd9800084fafa800420803cf70041fc80700b7f84002c1b86bc00540806c6500028c80e208014d50010b0804a05b27c00220800623054cd8800c08000350f2a60803c99d0980026b9cbcc038418eddc00a20802cff002270823408029a7037538813802c0d8000a081131700012c80320807b1d000640807008012730028e08030369c00001e082f87b00065480360f06a80054080ed6b000d5080500800d210053b080103047d0003608038470027848036083bff30000488026a3c3ac001c080098551630c804208098c9002190800e080485b002c2c80be131538019a35e04c00ba0805cdd00047080be0800a310e589c81d40800191047274806e18000175ac050c18c08178803360800f4d026674803601bd60001008013452b76408012,
  0x80026900792c80080803afd0016fc80a6081752700288080140d0858029a068e34004002fcac001e080007f02eb78801883b72800720800c73032ea4800208069890010308076025be4001a0284500088080696b01db20807e0a9e84000e08b173900003880300813ba90019188028080183500bf58804415fe5000d6d14f54045003a29c00e00374fc003402a6e4001e01afa0004e144564003808036d1001ae4804c7daaa4000808003ad00650c80100e93dc00f0318cfc000e037970001e0ba3a4000c08116b30022ac801e08002d7026ec0807208001b11ad64c800a0556f8000cd6d670000cdc2048016408010a500d5b0815a22e8ac001a08062ff0031d880c6080012500f7ac832e08000df073800832c080031311fc7880300e38d800122702a4000a28c350004408001a308006fd00a2e9000a0803cdd00381c801a,
  0x80ad5d00044480684f1af4023a2c1b0801a2080001f08001a50cbf3501620800b4700180082e40b45d8b000008803c2471c0008a01a834002808047fb0014f4801299a3680014080c3e3000cd0802808017ff00474080121e921c001a080e62900024880224a1d7401b8131b64009a04938000c0080016195af0080f6900f9c0020371b0400280800059033b4c80560498e8005a08306cd0001248010080040f11ebcc802c0925640204080fa43001bdc80a8080073721ff94806a32fe80015e080015d109b5c8124080028d03a2b480540826d7900066c80560b592800160849c57000054804802f57400245105f400b608008f51c19c8803c08003f103e740801211515c004608137c50004b0800e1838fc010830e50c013607b5b8005a0c4d3400060d19b8004408003d100b05081722fb44c003e0cc37002f408016750528c88046,
  0x8fb0d8004e08000d30316cc80d67ffa10004212f834001a0821db70000b8803006f68800520dff740012080c8d5004230804404d5a800160800d79002ab480aa0804555005e7880cac7c62c02e4080927500d5f480b408043c7000bec807e08091c900192880120804679000a7c801e56f768000a61851c00665289d80158121e2803c640b104005e080268100b9708042080060d13d814802a0804bbb00d51880061e9c2400200345bc000a06f888002a0569340020080010f080044503535d0040097aaeb00000c80d80819dff00150c804a2ada20002e080033b3d7094806c9a9e840030051b1c0012024dc800a202d7bc00500800a67056644801202b7200010657240010209cbd2500000c80a2080e09f00037880fe080040f080065500388d002a0860d800220800e7100840c803c0200ac003074463c00264031c0003a,
  0x1440180024080008308000a304d5b100c047d6f0000808faafb000040800c080926b00188880b2244e0c006846b46c00760844035000078802a0a784c500000c813e08006c500bce882ee080004f080008b108dbd01ce0e2bc003300800025123960801a080163900467c804e01e6b0001c0815c1300052880660800175298a3480c60800397302a00802ca6677800180dc598001818bbe800482e49980024a24130000c047af8000c99c4c0004008009a909264080180806d2b0008108012080a00100074480080db9a40024080060d5b9c348006315da8003009d348003c0800283010df0800a08005650b0ed4805c0815bbd00017c81ec48c2b40058081780d000384800208002bd008a68804c0c654000d2080378d0016ec815608003d7080078d004bf1033c0806673001fc8801408000e93c7c9080480803029010cc080360919dc005a08044f904136080060800f4f08ab24801c08002b30058748002,
  0x800097080010134f79d00cc022ba4012cafea6c005a080156b004310815c080694f0136d8812a085838d0000b48014080032900599c800408137290019ec80540802c23029094806e0800a310a47d081360800125011dcc8048392d6c00080850b5b000184802e052278001436a220002e01ded4005c9a332400a0080024105f1fc80f26d8e980028c57c4800120800c9d00606c80021eadb0002804bba000ce080375d000ab480e40805c51008fb485501264bc001e0808245008e2080180761d0007a080059900d1d4810c2efac4009ca4916c004a3cc65800120803e29001b1c801e08000b508001bb01f5b9003c08000831243008094123828002403a71000786584a0001a020d1400ca080074b00b148801a080141b1437bc808e1eca08005008000a708000c1022359000c0800061080006d06a851000a08053f50065dc801208034af01a9288026080808f0004fc805208008cb0f83b88048,
  0x3eeb240006080170f0020588078080143b00dea8801e080074b1658dc8020082a70f0005d480288e3944002433a2cc00140621ac000a0806209001908801e08165430019ec803e02945000042b8588004e080022d08006f1008bd500024288d80054c7fb40000608000df013fcc80060f5a28003a39ea6c000e0ad8b6300000880460980c35000024809e080120d00131081b61cdfe402168662e802e2080038b32d73c818a080610f0002a08012ba2ff4005008eb93f00001c806c7edf4c00220802897004c8080b4075c180060080970f000618809810b0b8003008003b3003d18800408044830294c0800802801000a008089cf00369080120802fcf02ad8c804e0e373000cc08039eb036bb880021eaccc0018441adc0022106c20000c080174100d3f880540801aff05fa60802008002a10055a080720802ddf001ed4813c0766ec006c26c25c032c,
  0xcbf10000e0800223008bcc800c08002510c32e4c01606f990000c080582b01c2a880501906d8001208008c31758ec806a0800419009c00809608001df0800293009c8500b6082254900011880700839e802ea0c61f400701aa93c000e080037361f898805a08ace6700005c800447495400680ed4c4049c9e40b40078091527d000024803807d224007002655c002a376e60008c0802309108ae8809611db8c00480800b470d41f4801017b704001448434c004801fc64001c01dfc4006206e30800160810a0f000384800809386b900001c8006022df0004608457c0024023c94005a0807a4b0007f8800808005774d7ce8800c07d140003a0a824c00020800eb7003f9880b808001a5041d188050080007f0800419072bf904de08012713d6d64849a08012310015e8803ca2901000c0080a6f1003890802808014210df2008014022da80022,
  0x8030ef09f150803e0802975074a9482288119dc00ee08096fd000198803c1757d0001216c074004e08006bb099ab080660803a2b05247c806e08016cf125548808409aa3d700002080428f8c3c00de0815600012080c0650002248036166a300052080077909ff0c841a08005cb388c38818c080003d08dae08062080c3950005a4801008006471b4a94803008020770036fc803e080af75006920800608003b9019d0c810608012b9004bd8803049e37800aa080062f009664801808152c9000fec80128e6640003c08053990004e8801e08000530d0004805a080fe03000248800c0801337307e408024293b28001e080038f08258c800a08003e54eb448831a0208cc01c60801633001cf8802408005e7003960801a71f0fc00a0080051b0035ac81860800c5f07896083240259f80068080059f17b5588006690d7c001c080c013000b94806e716188001e0800d130c652c800608299030003e08010383d000078,
  0x8771250000e08360080013901b32082980819f970004508042083f640002080040f037b68802208059e90046a4801a080020900b810801608002695b1214800608155c3000408802407e6f00012a8ad34000804856c003c85a2dc006609ddb81000008800a080016708002dd024475006c080bbed0002948002080005908000b5089fc9005201d9c400a4080888500dae480a608003ad8f59b0800e080037108007b500640d01f833470c008e0810e4d00055880242824e001880f31d0034606d95c0044779e84000468e17c0044080015d08001a5013935000c084e26b00005c8010055a04007213fad00012d7625c00cc0593dc00860807957018c3881ae030894006082fac400262deda0003008024cd07c1008054080037706cc68802e105414003c080098524defc822408002e700918481002bb51c010e04f620005008849b5000080804e09bfbc001e080314b015448801c,
  0x800bfb509b7c802e08000b5ab18c0809008012c10015608024080588d0024d8801a0800cf7099ff4802443eff400de084be000ba08172990000d4822808005f300edbc804809ceec002e01bdb000b40c50b8000c080076d1eaf5080180845d190000c08062087a5d9000034804c0819b1700077485f6081297d0001488010080139d1a47f880180a111800260803d85005d7c800a0800083052578801a08046d500245c8070080015d08001f30148d5006c0800fef036684802a0801a510516a8806e080329f0007948058080009508001af098ab501280801ebb00524c8072080ebed00014880540800e950f03a0802429bd4800100800119080024105b1b9002614cca4004808000c708002090fc86d001802d91400160801aab001e00802a01b84c0014aeeddc00067db20800340812c6b0004b0802c080075500a7c8801e6a92ec00360804f630026f0800a4810bc003c29622c00ba08000fb080051503aef1000605a924009036972c0302,
  0x8026f500161c8264ad59f40264085f3530000a4800ac55308005412648000320803335007c1c80840804d2f0081ec803c0807a1b000ab480be08011a1003660819a6f4ba4026a18b5e8000402caf0003c09f050d000018801e0aebc4000270e3b80046081e7ed000ad480300801c4b04c65c800c0801cb50008f480180803ec3000d7480061c1c58004208032d1031e84812605c7a8001e126c3c00140806f61003c948006ce1f58002a05f1d4002e080666100a3f880b00801a3f00f7d88004080098520a24080840813301000ac880300464b80024080664d00441080243a81f802a2080095500a1e4804e0800c770c40a880121a3efc0052080a0d9001b6080500df180011a08004256bbacc80280a649400600805c4700648c803008049370287f4826408000a3d4a51c80080800ed1002764806a0679b0002c080285b001328809c080983b0006a08064675a68009e,
  0x7b5d7401ba0802203006e28819a021c8c019e08005e709b498800a12b25c0018b1ab9c009020949c007e0800089080008b2a4a29001e0802f270008c4800e08bef1b000080801e080cd5b000c8c80b4080963500020c80167b40b0005a0b36f4001e11ebc000ce080b45b002a1c8028080006d08002c514bf2d00c6206b98005a0805e85001884806e08000833d9f18804808012af0015b8806c0638b00004080c27d000558811608000ad1ca5848174053d6400c40800dab00f63c8024046f44006e08ca080186080d103000d24807c080201d003774802a1e609000360800a85cba9b48006081ebe9000078803607002c001808043a901b8c4808608056f300c29080ba0826a01000254820e080069d065e808150080be8b004560805a04851c00200802e850029e4800a08022670297a88030020aa8002a02a624001a08005ad01657080720800a8b1362dc8082029b38006608066eb0031448038,
  0x34a84004208001fd1b9a28802e080002b080035f116995001e13eed000320801aa700baf480a21d4148009608015250032a4802ac239a8028e75a6e400e87d885400de080037308003cb011c41003c080485501486880140800335005c6080947a4e28000844219800ac7aaf30001862dba00050080007111a8c0805808d2d001880800397005080802e080009502b764806808006fb598cdc800a01ac4000d80800aed64b4508008047980005208040df0093e4808a0800e71003b58805008002d7080051b00a539008e024324000204ab4800340c58e000320804d81000ddc80580803f790268ec819810e8ac01020825e1f000558807808030a30089e8800c0800b1100da7080660803bb702f6f481f403e12c0030080429d00053c803c6f81dc00de346b58001002a2b8001a0e5a2c0006080c655000208804e0e7ee4001e10d3900006a2f46c0054,
  0x8001c144cfac801a080035900da50816cafb55802cc02d4a0006a080467900054c808c0357740006096bbcb0000288066080052901819c807e05d9a0002e08001390490a48008080254f066a3c80880804639001164806608702070000788098080103d010c7880dc080039701797080060813c0f0001ec803e08b58800487ef26801721149fc019208009f7045cf0812808004cd06dd8081da01b44c00220800611007cc880b637bbe402ac08007ed0249348010a014b40050ceda24001c02748c0054475c740012080051b27330080200803c4f000ac0804826fc30002e89cc04004e086e551000108800e0800f17384a4c8024273fd40010080065506bab4803608018d1004cf882580d8be801a00877ca700009880040800b9b37b3f0802a08c085300003c806203d7f8000485e510003c08021fb00127880420976f71000024801808008297178dc804e1dc928009e,
  0xa3b1c00820cad400006025284000e2892c8001008100010058f8806e035a1400286b02d400120813f03003078802a0800d8d00126c8060085f18300003c800203ae10001e08008ef0121dc806002ac3400100808ca700678c80362e0368002a080472f007cec81d4080002f080015b2e6a350182084beed0003c88076080492b002994802a0823b150003a8801e09be17900000c801e264b1000360800c610222b4800c080a90700459c80a478b6540054a6d35c00d81b1eac018a0b0688014c03bd8000d6080138705bbb48036080011b00d21880140808c000061c8e2c0040080a1530077ac8096423b880092080080f016ba4804e0801b55010258800654cb5c000644cbd0001002cb500062029f3c00460800cfb00a2c0834408009a902e778811808002333492d8802408004eb006cc080081ff49000a0080125f0833d0802c03f838000a,
  0x80d1570010cc83a008006a3075f8480064b93d80044060800003c0800cb90151188028080030134cc988008080017581b398813008004e11b84a8801a08425c300008c8012035d50002806d0e0004a0805deb003be480340226d40018392c4c000e085cca70001a88064aad330024c08001a50179588294080003b126c9080020802abb004d3c80281216bc0008246b5c006608388cf0000e0800620b60c001803acac008e080159b0051d880540415e002820800c2508db1c813e2390a0002c03dd6800106b7fa8001a0800e5d0037ac80281e21b4001e10f27801e003c1f8001a27e764004808011c500bb54802434e32c000c36f1b401540804c0d00083480269947900018080189b2522208030080078daba40080306dcfa0002808005572239b080b40801f39001308808c08008bf08fbf08294087b85d000088825c080011b0cc6308056,
  0x838ec900021c810e180000564f920c00e083339100022c807e0802333075c3880280800137a7b09880bc080061f010880805a1dab840078067f04005402b2bc002416142c004608021c100ca2080200800223049a2080480805507000970802a01cc34004e092ba0002a0802d6100127c8054080157f2ec60c80c008141110009ec831829788401ec08000491410d4804ca88a5400120800a67008220801ea9811400060806403000fd880540802a730b43f0802030e71000300800f6b03f190800a0414b4004807928400480800b9313221c802002e5dc004608008410efe50800e0b977c000a080174106ba6080661bfb34004848641400248d1a6400422aa638003c080018d013800819a0816dc500126480240804b49005d5c80280b7f0c0008080d2b300356c8034019b54002a0987a800123b0ed4003208019930fb0e080a802a5f000de,
  0x80101f047248806c085db000be203ff40014083047900004c807c080051500e6c48042158730002a200000589433c800e08000e908001a30a4801001c0803979023268804808005bf040f9880ba0801fbb0285b4802a3bbef00006080009d08001b101a3dd402a08005b314d390800e02000c00e21ad6f0045808ad46d00008081f2053b4c03002b6cb40016080038f032eb0805a080a6e70003fc801e080008b08001013a7281001205b6ec000e024c4000060800b57971234802e043b78003c08001193173a080140816ab9000a8880780805f99012658803a08003cb05655c802408000710376ec800208009d93fbf3880402f31d8004a08185e9001bac804c0800b3f0144fc8230b644f400280824c2b0000cc85760806dcd00f0c080243947880006080019100f4bc803202ee58006a06b2ec000296c790009408433c7000348803e0800b1b378154801c042fcc005c8a47fc00a0082266d0007ec8030,
  0x8001b7080024103f8fd004cbff904010e080024b08004cd00b4a9000c080045512264080682f9cb000420a3fac0034092e08100000c824208000436f680080de09fae4017a080067900c2b0801e08009070038a480b80808f990004bc80f808048a100151c809c1000065772c5480340851b6500021c8078080422f000c6c80b408003c7029694806228d128011a08005c9030ebc80220800871419280801e0801cf912d7c4803c08ae34006208058d501ab7880060801bd106835480460800d130056708018133a40005a09ca74008a08009350273a8805a08024dd0114cc804e883068050c08005a700299080300800a57005bd080242cdad8003c17b430007808038c500b30080a0080da05000240801e0ba69c0030080795701a36482e40dd38c001e08010b10029608016080507700036c803208039e50012d08004380c58006e086daed0000d4802e0800cb93519f0801a080020b011d648022028ae8001e0294cc001a,
  0x27c4801040840fed0000408130080022d0470a080206507200052080060d0497c48042089fb8001a0d052c001268ff20000c088c1805880801bf7093968803a09ad09b00000c804a0804679009cd080600800aed001eb08040085903f000210805608020e700923c80220800f4d089c40802a09c7bb700000c803602fa00002409d488000618306c00986efb0c003a080048b261ee88080703f88020a08000e50f11e48004049c4400b4080005303255c803208118b5000860804016a160001e0ab8dc0042080038b00606080c80807de90053b08004089dd8003c0250b0002a15e3ac0012084a99b0000a880660800fd30b8fec805c080065300971c829e080013709253880320800de7002654806a8de3a000e00803e29002aa080160806ee300110480060814bb70007f8803c0f2fd00008080c979000220804c0b935800185ea508006e1f756c0018,
  0x80ef27003fe88022081fdad0003cc80500932f1700003480040871e87000114805403b8d4002a080004f03fae08006080013d019f8c80181cc3bc000edbb4b80048086b01d000118801e080af3300024480360602b000600804a810019f080ae08001af00f55c803a0e67c00032138ab4008e080130d008f40801a0480440012081023b000e48801889fb1800700488e800420805723002ea4803c0800529009bdc802cc38d4c012001dbc400660813c1500279881000804db100c918806e11b53400360de1d00030080307d0191f0803408013d5074b988134080005303a180802a05974c006a11faa803960cca2c002a080120d1653788068038b88000408000290b2800808c0803b4500bfd880361f5e74006a02c7d800420fa14c004208003b30800409018ba100486b99700044040b28018a0801a35171f0c801801fd1c0038080cdfd0019cc8046,
  0x8007130eb734800cc11de4006808114610024ec80180802bcd03565480d2020c9001440800f7f38ffa883000800223013c1883b80803e11002178803c29aba000486f96300006080e22b003534802c092c2c004c08075d10006cc80e0026dbc00042f35bc000627bf40001208a64db0000cc8032081c58b000d58800a1eabfc005c080786d0003f4800608069e5021020805a08010c100751c807c0801e89101d84804a08185ff000d60800a034af4005608c996d00002080640801a7b10ac88862608007e100505c806ab8e888003008048cd0016c8802408012b51df7f0801e0809da900042c804a74bd80005a080076d02f12c80de08000f1428f508042080aac006c08004cf00772c8016557aa8003608002c50683ac81aab391d80008080071f003848800c0800bdd249aa0803a08014b10bf6ac80480800233007134803e08001a301d120801c36ce28006c04593001ec0584580578,
  0x75270034a169924030005e66c0246bf6a70009aab62dc0024080003b046ac48026123868001c01f9500048108c00001e0270fc004e02a648003019ae680014bac1a0002e9cbc1c00140221fc002412652400ae08001c1010048800a0805b49000cfc804208074e70005a0801e08004cf8465ac800c38e68c0038432b240010085ed7d00005480a80224f40050084cbe300004c808e058470000e12a9dc025c080044f029b14803c08011ab02d15c81aa065610039814e22000dc0523980036080006dbcefec80e6176bd000ca115a0400120824b8005c08045ad0263c0805a08015f700124c802e080b417001d10800e66cd84001c0802581020c7c800820cc2c00b80804efb00a644806e195200001c08001af00b718803ebbba3c000a08001a5014058802c0800cb9013b20800a,
  0x8001bb0259748012077448006e3295c400460803199006540800ebddf24004008063c1005574803808016eb2163a4800ab1a860001405d898003c08004490074008094080123700de18801208076b500120c803c0840f450000b4806e08007cf00f6e0811801c89000d41d6648002408000d30be7c0801089d2a0001e080068500c1a4801e545658003004a148026a080748900030c809e080c2b300077881a40197f000340800f0d44f2c8817a4a702402b45cef54001803eadc00182ac67c006a02b878001a08009716758a480280800fb3125fac805a08000e508004ff02ea41006613ef6c005c03091400420818445000118800c08c3787000020803a096a140012021a38000c03075000a808024cb000720801a019a440010080e767000384800e0809f6100595080a808000c143d4e08012b9b504007c080aefd000534801a2154d00070,
  0x82479100048880702d5c8800f20f0f1c009a080073700e61080a4061568002a081a885000a4c802e9ce6b80012082d0cb000ad4834e07bdf800b4997b30010808000c706db60818c144bb800320d7d4c002e080b5af000f78802608000ef080046902d465002e0801b3b1952a0800807a83000780809b770001a08078080057700793080060dce64005208007550030c080a208000e31d9a5481e805ab54003008025930793dc800c2eec1c00360801a21000ae88054080035b0800683005361006008007270668608082080019101f8fc807453e01c00ee0815f43001de8801408d37000903b27300066080fa3f0040e4818a08079cf000210804a4a7724001c866334006608016b50874f8805610bfa4001608302db000780817476843800da0800133037294809a08000f13ce25082f6080398b0005cc815008009055978fc80ca0800dd30cf9908084080341b03f3d88008080286702da288016,
  0x80568d000324805a055038003608004c10313d48020080121f19d50c80220803a6d06a3988014279650007808002b304fea0802208021970686f4800e080188f003f4080eec53f6400f80802353001bec80f60811b13002168811208cef2f000054801808491350001ec80da08008db013880835208001df080028d00ac4500480a0eb4026a080144d06f1f880028aa31c0024ce5a44000c08139690000dc803a53aea0000e032da4005808001a5abbae4804408025cd0006dc8010571adc001e7a44b0003008000d3080011b30a5310012088237b0000b4804804b2c4006245f7b800cc45a48001980800067041450826e03f57c004e206f88003e4d8afc000409740400380800ce304aa8c80060800b47056d388028080003d0800043150f19000e08006170408d48076080033d01908082ba3b3f6c00960332200070180000776ec0080420894127000024801e080031d01e9c080140802c9300ddf88048,
  0x801d710f24c0802a01d0ac002c11e81c00462edec8025a08034f1001c34800416c73402b80732e4000c775e6c005015623c0238080013701b954800208066610003b08082084d64b00033c80260807663001360801c08020b1001e48804a080d58b000c8c8102080169f023d7080360800ae5002ccc810c08000950bbb9c80080803bf5009c04820a01fc7800300801ec10024b8803a0e14d4004208000c51431f080720bcd24001a0bc07800100802bfd00061880180ee848011620df4c01140869ff700004c80060505d80072080a24d0001dc80280ef91c00063850080038081b6e90002a8800a080265902081480120808b91000420801e11c15400ae08053150364c88362080251302d14c804608044d7005bf8801808004c71dcfe880a2032acc01aa0805e45021ed08242080472f0064cc80a23ebf48002a1c1104013610de6800622fdd840004,
  0x80078d003b2880562e0e340132080443b0003e881b6080008903920c801009672c01c24177c80530032e28000c08633e30000e08018080065b035230808203b0ac007208000bf031ae8804e0800097080017b0cf4a5004e7b52b0004208003d7542124800608010f3056400801442902800126bf6b4000a977e20000e08011fb05fe8480460817b99000a08817a0729fc003e08007272bd7b8804c0801aa700c6f0805c080075703db58808410c970001208002abcc5efc8022080332f001f98814025e14805822978ec01f835950c001e08004eb0431388054083f2350000b0803a0a79f4000c08005bf002d24807869ee740008080036d02b73c8052a734c0005608012df0108f4805408001a508007c300b4d500b40800aed04d93c801201efa0000a0873e9100003c80c60800071080009d02c7c1000603e64c001208070ab0081f0805008032090012b08058080001f08000530da34100360f8cc4008a,
  0x100002b8717f08058b8d04000300800fad00582080261098ec002e0800af30056e8803864d7280054413e60001e0810133000e2c8012ab7c40002e108b7c000608007ed001de8806208008330a372c8066031af800a8123a58004e084375f00026c80ca0819ecd00013881ac080909d008750804608001612055e480d4039ac4060608019311477f0800a0f54fc00a4cb72a4001808002592fc774801c15a6bc0008227e340004080d34300063c800c0816c37001a1c809c2f646c006c0e160c002405ca54000801be9c00060801e2f14db6880be0800ae500324c80060811791004bc080240803c11000528801e08009430060cc805008129d900044c8012139828003408001fd0e7f9080480800d2119c68080a8083d1570002d080c8080015b02bca080160800745002b8c803208002ab060a7080062b1cfc000a0800511abd770800c4a3c88002c1544800004,
  0x80116f03450c80261202500048035800000c0808ac7005f48809c2c2310001669252c00421000011901e00801a0597d40022087b08b0000d8800e0800d3f10b91c802408003ad08003fd01608500b81d859c007a080078b10bec080f4080015d0583c8800e157e4c000a0800959008e68808c0800e351feb308384080fc6500224883780800ce5002738812c02fbc000a208319c9000904801c0800025176a2480121c64a0000208050d500053c802a08009eb046e688034421c200006037f8c000e08016cf000a58801076a4a80096080570101ae14806242db68005208001bb0291e4801208a5c25000060804208000e301b75c80500802fdd0007f480040474e4000c6c73d40078085418500003c819e4a607000680faae0002805373002ee08004ebc7f944820a74eaa0019808016e100bc108018b1ae0000ce023edc000603e578006c08001b7008c808048,
  0x80010705d060801808000f104de50807a080e2d9000afc802206e32800c80804a030187e880a215a48c001608000df0da898806c081dc21000d20802a08013430226ec8006080076d017c408050080096b5b29e0819e2beed4023808007ed02a51c812e16cbf800c4019710006e60475c00ac518cf400a80820fa500063c80502e194401300802a6501824c80320803f4101748880fa08022f70d808480f647bb78002a0801e8f0035ac80a20800a310664b080260802afb03dedc801201c54000288cf97000020800f471b2984800c0803ec303ccec8010080a32100039c80020208f0001e42dc54001e0801aab09c608805408001cf2c2c9080f601f694008e1ba81800600800871330558863c0e5c50005408000670800151734d7900142f4b00003408001b133ed48800e084f3f100025480043676d40024080020b02340c803c040d7c0050112cfc0018080008b033cc48004,
  0x339168006255ff8400700800ae7078834804ed0e108000665e92c002629f660006404fc38027ea41e9c03f401ff8c00aa080018500e3208120080d6af0003208058599550002a08011a100fb04808a06805800de81476400023b8fd800240801ea1011fc0804c8998f8005408106910031808032080d93300582480a20546c8000c08153b90004408024c0174800040807e55015c9080120804bd9006dec802a0f96a800260801d39002a94804608000e502ca608090266400017608076b7011a0486604b634c012608004cf5aea98809408001a3036c608008085980f00005080280802be708c280802c292c5800284bed480036080099b01f77c801a0800dcd0045588010432df80018708d3800440a17a000340801247000cd8804e08008cb04c1ac800601c470002a13e00c002632e93000180800f170024808010,
  0x80037304baec800808091c1000604805a63074000542e41580018768b48000a080222b02cd0c8048081e30d0004ec80b608018fd0dfee881ec08000c101ee8080b202d54c00063a8150006e0713140016080004908003130d19e9006202f984036c1f8df4017a046be8001c080164f00474080321778d4001c09d7dc00320804d29001c408066a423c400400800b930094ec80b0082d2ed000064812c0801c99029b94801c08000ef05d594800c0805a5b00111c801e0669900030080179f000f3080a20ea89401ce1ad09000626f13b4000a08003cb0551b8801e360204000808005db0129a4808808be4530000848024080269f00468c8044080116939f514834837600c02520800241112058800cb1b9e0000406fc18000607758c002c049234000c02c95c0054146ee400a608002a102a19880180800419271248801808000c11300688048,
  0x3365c400e63f555804b0278c48001c0800b47014cd080080801709045320805e0c5874006e0805c4b003058801c4b4a100116ca747c0028080130d01b054804a05710000600804ac50025c0815660eec401020fb170001e08202af0005bc80460267a8002c08125d10004d0802805f5e000020800161060aac800a0e695800900c07c8001e01bc8400a27a5f080162080025108006ad00621d03e6022fa8001008001a30bde588024080001d087990802696154400580800821120da480121d2c50005a093aec002c081f6070001248006080046302c84880163bec14002c031a2c002e080006d022038804e08003a100540c8006080099b003030805624771400780820ce3000dac80b2081de8d00009080e6083034d00013c80d60800f6b0061688026080413b00508c803ccd4d44016608005ab73b7c880fc063ab0012601dcc40030,
  0x801069004464800c080015b0c669c80020800a63002f48808a08008dd0026d4802a060da0003a099a5c00800800f5900cf1480f002b13c066a0800407004d58803c08002bd01a4008066080091dc576e4806207e6d0003443e0d8001a08005c906ec0c801601d1780020080fbe300083880d8165d48007e080476f011b04802408036b90099d48004180000708000714435d540540800c5b01896c802c080048b3d4fcc813608005811041008006081a8a30008f48020080011b05e2a4805e0438a8001808004bd23abe8801a0800f171a18cc801e023a0800d60eb89c0174a2a04400e608289db0002a880a20800e1d0015bc8174080179f04e1dc800408220f7000324801e36406800240804f63038ac082ea81d4cc003a03fb58001808128e30001f880f00800fbb083aa8804808010a305b788800e0844a6500034c801008000351ee9f4801408b00f5000074804c08005d502718c80140801549012124801e2184280052,
  0x8004fd004220808e08017d5194844801808022030061ec80120808dad001e3080145a0428011e0819f4f0007d4809c02c5bc001a2f2ba000400805aa10019e0806e02d754009c080325d0007e481380cf074012a0800fef00e8f8829611daf400100800b110279b4803c0801bbf177354809c0803707003054802c08b3e4b00001c805e080119b1294c8800692c754007408020690051148046048b2800300805d4f005bc880320d3f4c000c69ab440024306fc40064019f14001e080586d026d908048080015100b8808110776fe0043c21b95801940800611014e40800c04980800220348e4003208fb0000a2065b9400d6033930003024cff0004e43551c00200802275000754803a080092b5e326080020f320c001008015cd00f09c801a08003d756027880720800f07001a9c80be10af8800ce4e85e40046028f8000ae,
  0x80161b2320a480243747540012080197900a380800c0802a97001d888002081189d00020c805208001910429c0808a0801b59007dc4801208016db03e5f8806e089dd8900008c81fc080668900390c825a08005577cba0082d408427bd0000a8813e087f001000024803c08006fd00ab9c80020802a1d046220800408028df0217088060080548f00cfd8800ea32bb4004695f9d0000c176088004808004d5008388804e0815be1000a14803c0803cb500918c812e031048002a08052610011b480060800133012778800c0808a5b001960802e337bb400141187cc00b808020890022bc80060802a55001620806e0cd3dc003c9cdcc400cc040cfc057009805c0204080041900f4c48022084b349000048801808002f53001f880848ff7f000663326340012080005308007c902ac61003c08002cf01f42880120808ce300024c80ce083178f0000e880300af3d800e46b92c0000a082187b00021c8018080003b08005f3078f55000e,
  0x801f49022b48802c08012af002ce0802808002e71cad30803c072ca800960803afd03bf0480380801aa7052ff4820e08154f100012081ee080161900d0cc800c1d4994002241788800060841aad0003fc8054080164f0059dc80260800427015638804e0800eef0179e4801c0800133080015d00c1ed007a0807cdb0006e0803a080004f4785cc801e600b1000180800b2d00d8008056c0e014004603376800fc060f9000e6a124440052324960018209af7c000608010af0e5870800406b6280084080063d0774c0811a024da4006e080064908006bb0048510024080b249001198803c0800dcd05d1d080040800199011ec8803e0802f57009034809a080dcb7000108805a020664009c08035c3017d9c82c093113c032a93be78003408004eb003750800c0818ed5001a28803e13bd7c000a08008cb66d9c8803260e2fc003078675400480845a630000c4802878cf54010a08004a30384508022,
  0x6d8fc002a08006c5d366e080860806a3d0026b48022100003b6ca710804208000890422f48020080883d002fe480047b548400963e94d80008080c81d005c98802808063e9000858801e084a94500011480080a59ec0028200f94000e080051b2a200080180727f0002a08005bf005adc800a0abd3800aa080038b017fd4800a0800049076200807201f2e4033c0802a25002a3c80380802f8100064480520801871005cd0806e08000ad08007f701930d005a6964000046080002b08001df937fed00c0a21f2c006608003131447c8803008a4c3300004880440afdc0010e1d73c401ae08009e3001c9880021719dc0006b82c280034080007f08001af04ffb10020080327500f43081361b7fd40044080410b01a464801c0d812c00181983fc002a0800edb0017a080440423e800842b0790000a07d874015e12c200008a0b9df5100000480de07cf70039608010fd00193480a6,
  0x80013900e410808a08584a50000f480780bd4dc00c6080ba290003208004036738001e0ee554006e2f840004240b9bf802ea08003cb007e2c807c01dacc0042080004f0874388008023698000a08256190006e4802a08047390020d080020955fb1000034800c31039c0012080120d00c7708030080524b007df08040080064118f5d080240415c8005c080065b07d83080ac0803d2d0003a88150080007f042c488012b0a9cc00540800ab5031b0c8020066e24005e0800cf1020130802a0801f5104743c806201dca800c40800a7b0479d08074080157d0f6f68813008000830375488036191c7c006608008db022a1080020814dc00060800c5b00a9a0802a0800b9b006b448018087164006c036a9400460854523000048800c080112d010920801e080124100221480540899a5b00002481be04408004b4a6393803740801e3d0018d0800a083a98b0000e48002080e851001bc880b2,
  0x2e4870006c0801fe7007ef8801008000530f8ad8800608131570004748008bec55c0060a2e72c0012ca4c380016093b39700000c8032080006708000f11748d9005429d260006003da600018080428500cbb08016080486b0269948036080050b01e9788054080f4130008d0800e08014b700b944807e0805e45000368804804c1f800ac080010d095a3080f808001671abd00805e080445902f7e48038082df8b0000dc803608003cb02388881000801a21036678851608032150068f480ec08000bf080016f376bc5002a13169000186b46e0001c9e34180024083635b0000608006081981f00219c8090080271703b4cc802c3e4634008401d464008208000df026a30803c0800f25005238806c01ed8000140807c49000548801603725400aa227258005e062ae4001403298c00b490e7ec00180203d400705a39cc007e0800dc9004380800e53245400220800fe91774e08038,
  0x800a8500d61880a008002a10b4138800608016cf08463c802a0800be13a0278805a01f374000e08003370172e880404885680056080015d024efc8036080493d0014e08022137cc4003201af480028082f34d00091880600800209144e28801a0801003018c6480360800b290127e8806a080398b03773480140c4d3250000048004d3df64003608008291462f8801a0ca153b00000480a008013df00726c8020080078d02231c841a080050b0106d083a608003b91c332c800803457400426df9f0007808013430333e08010080024b3d9200804203726c00202bf964003ac3f5280078047b08004808015670022c8800c0801163014070802c019b080018081d51b000b38802e080a4ad002124804201a95800802f048800f620398c002224b3b800060bfe2c005c0457f40046080134f2d16f8831e52e95404aa0802329000a688020080080501685880fabeeda4001a,
  0x80556303220c808a0800edb039fd0821c080669b0201e881d808ec4a7000048801e27075c00605ec50c002465ad8c007812c3b4014a080006b080048b0316e102220c29ac00d408005cb081c4480060803037001028802e08010e71d502c801e051330006808021e501a0008006300ecc002473427c007c08003f502b77c80562e7818007008000a7124938811410000171fbf00806e5c13d40004040a1c001a08000a30cacb8800c175cf000ae0807e7300d27480460806871014f888008080acf10001488064080a099003330818c1e088801760800e17003b2c8088094a8f500000c800e08001d30106a080700804511024300800808267790000d08016080037700a0bc80d2087de00542219bfc004637b4500014037208001834e398001e1fda9400780366a400100ed2c4001408075e50008d48046080715f000f788030080a469000648812c913500002c,
  0xa4233800180257580024080c3010013b0802a03c504005a3cba7800740836913000400802e0e2c1400067676b800303b8908000c080025f15d1a08030775140001e08016af000a7480fc043ddc0084093c67900000c804809f654700000c8030080071f007a04805a0806341000ae0805c4db9780046089365300009c80300800d213ed71480f20cd568001006c9a800d40c62300094a8928804dc153590004c35b6c8006686e1dc00de080102b0251108026080151100151c8046080002f08000652b9f69001e08004a30037bc809808003730064f4801e5ec990002e28f17c00321dcbd00028080043f3e0d00801202ebfc00200802ff507777c8018080b8c7002e348046080443f04dfa08128038090009602eb94007008011a700ed3c806043ae14008c0f340c006025f5f4004e08020c500661080840b23280012,
  0x271dbc002a0800d0f002b90803c080049d005ba8801e8f21fc0028a62fb4008023114c001c08111df0010a48050080503f0002e480402ac24c005008000d301717c802e089cad3000078803604091400fe0800b7b00185080a608025011096bc807e080155f04f308800208013492824e4800a0800f0d0063308012080029316a63480260800493007b40800a0803145002f7c804808000890ba50480721779a80024444990010408082490002f8806408b1a0006271632c005a085e4230001a880d8022c88056408117ef00049080c6b0ab8c00480800ad9007eac80100800bdd00317480aa1d1320001c3a8be8003c080038f0216f080900800989064290802a2077bc00300800c2f00c03c8024080001d11c0dc8048080041b01c854811608028d900a1a8802e04b42c0018d7fea4003e081cb25000550807639609c0014024dac001808691a3000134807608007e1015ae0803c,
  0x772db000a223e1d40006080007f0576e08040080338301c920804e0d1c04007808003cb12f084805a03c5a0002c0801bf701efb8801c457dd0010a024bec004c080494501893c80c627205804ce0800e1d0024b4834e0802eb10517e0800e08000c502dfa4801c0761c4002610990000704d922000c225b11c000606b170001808030e501fe20801c1b7cf800560803b59001384800c04513c000c13a744000c08003470067dc804c06fc8400260294b0002e1ec8ac001a08026690517c08012080107308d434801e082216b000560800a08b798900002480b0295a8c0058537a74009e091a00004839bad001ae2f72ac008a3c4b00003e0802e3700115c802a080bfdd004f9080121c2d940046086e4110001808038081dcab000b3086f40801e49000918800c08002570075308068080383502f140803c058a080012,
  0xc0f68006aadb86c00802c701401240800137080013d01712500c608002951dc3a0805008000f1519e808048080003b615e90801e80a7b400367f3748001008022bd014a78800276b134003008473690001f4801e764698010839b9480100080064d169f6883360808e91008b5c801218000117ec6d8804a0decac001866ee84000a080008b08a450802c07dc68003002f648007008002bd01d9b8807ecce09400020804bcb005f7880705a1cc8003808010f30465f8822008057470012d880600801a7b0013988032baa9c4003c08273e3000134800408020fb0382a480800444440070080e3770058bc8026080652f000848801208005db0a7f2c838a0814a010003a080180803aeb027230806408002a508003c7007d59006608009ef71361c80ea080006706fd9882240802ab9014600804e0d8dc40004080007f0c6e7c80060804f25009150803627017400080800cfb004354800ca4a0f40006,
  0x800f6b0012d880120a1724008c02932c00d0596154008a080004f08003b903277900a20806f1f0038f48200080671f0019e4815c080990d0011448016080010f0800371048631004e07524c005a0500a0005a952284042608028ed010e60803c5ea89800381a92180064028290001a087ed4b00011c80cc082a66500005c80060809635000478800602e144000a082f42900007880681cfc58007c08007570cb19080480800115080011b2bf7a1000808110c9000710802408003b36d1cd8801e081104d00121480240800e6b003b248016080501b000be8802408003fd8a32108054d57338009808009050d7e18801c08006650538808390080025700af2080620763e40012216bc8002a0813c250007ac808a428e70006c61c2280006134324003c024b84000a0496200018030b70000202c54c0012080038f0e9848800c76615000120ed15400ba08021e90f3e688168,
  0x8008f5004254802012663400781fc15c0016bcafd8004e0801915000dbc806c080144501f914804e0800e954b7b188020148318005a4059d4000c230fcc00960805917001f108060080091d0078708022080702701470c801408013d9004aa48010376bfc001a080151103aff0804001a970000c0800f59060a68800c080007f025e60800277cf8c002e13ce0000140751480046080a0d9002cc4802a0807d3900082880f05de1d802786917f8067208002e706095c800a2e7130005a081fb6d000174802408005d5011904806808043e701f94c803c081b9fb0014a48042259bf8004e08007db010f0c800402301c002a0800b8d00501080180802fed018840803c080474b0005e880020834a6b0000dc800408003ad0159548042766218000208068d10036a480f60815d31000128800c0800cf10214d0803c01d768000a0506f40090081cdcb00024c800608001bb026fe88018,
  0x1b118c002e081fb310009d8806c32b4d0000ebf22bc00101867ec002a080015b097e0080bc0ee928000a08003d1009a8c800208010210048d0800408a3a800cc0800e0900eaf0808c080b6ef00026884d409e25c70000108088183300000c03b8c8002019a008004216c4fc002814786400300800611024e048048081fab7001644812c0bb47c02700800f53005dcc806e9444d00046087a16500006c801a0b2f70006c5a2a6800460814fad0019a4801e6cce70003c1c4b38000e08015cd06569c800c080009708002ef075305003c69e53400180ac114003c16d98c004c4a0ea400aa080021d46838880a842ee480030081830700147883e20c9dd40038049afc00ca14b740001e259dac000227bb00001e0801675013b9480647c3fd4001a0800ed1083158809a01e98400aa08003712053408286,
  0x8003df01fae082022b7994002c03bbe40046081a1f1000d6880180800511b464f8801e0802947017a3c801a5abf7800340edd50017608005ab00485c80e4086f6b900007c802e08000130f98a0800c55f1b800660800b157ea014801a025b880042,
]

theorem S0 : RSFrame.seg 52065100000000 52065100997684 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400011141100014455510450004554414545555545451055555550511455555555541555551115551555555455554511145555451455554554414455555551555455555405555450455455451555555551455515415555555555455555151555555515551555555555555555551555455554555455555555555555555555411555555555555555555551555555555555555555555555555555555555555555555555555555555555555555455555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065099991808 0x0 D0 7659 = true := by decide +kernel

theorem F : RSFrame.finOK 52065100000000 52065101000000 52065100997684 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400011141100014455510450004554414545555545451055555550511455555555541555551115551555555455554511145555451455554554414455555551555455555405555450455455451555555551455515415555555555455555151555555515551555555555555555551555455554555455555555555555555555411555555555555555555551555555555555555555555555555555555555555555555555555555555555555555455555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065100 * 1000000 ≤ n → n < 52065101 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065100000000 52065099991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065100 <= b) (hhi : b < 52065101) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065100 52065101 RSData.cov b hb hlo hhi
