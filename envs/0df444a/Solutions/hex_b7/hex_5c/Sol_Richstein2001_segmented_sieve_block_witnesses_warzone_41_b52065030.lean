-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065030
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:16:06.018623+00:00
-- url     : https://prove2.me/submissions/568882a6-817a-4657-aaa0-ce36eacbb8a8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065030. Every even n in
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
  0x8003a100b4e8803a333f9c009620bdb800020800b1100f0bc801c080296900189c80023346a8001c080058f50be00804a08542c000465e1dc011c08001990543648048ce6f24000a01a0e8006e0800959001a6c812a08014e305839881c4c334100036081023d0003c480040807f15004c8c809606cd5000481666e0003008089f5005f40803008174190005a080363436d4009204f15004f008054c5012d508012100e6c0006080204703a2c0800e053c0c00ac08000a791c584802608001f30d8f808028080073700381080300802443003570805c080281f0ac048804808002e305c128804008000df0c5298800203c4c400040fdd640014a429e400060813dc90011a880480a274f70000088114080028701c6d0802e080079f00204c805ab69d00001eb3bca400500279a40022024de00018080093542f330801a280cfc001e5cad401624,
  0x6b5ec0030080061100fe7c80ce080002f080010f242b41002a4c255c00840801d9f00750480960e60d80046080957500027c80084ecba400124965f800100800ad90c33d88044081b623000d90803c863f4800286163c8004e0825e53000294802a90ffa8001e09abe4007e28f9e0002a0800eb740fb3c817c08000b5018a4c803a76d820011c08034a5000a88810271203c03be08000e9151ab880fc08008c300a9b0815e22ccac0022080142f105ab080120803a87035184802a08055510004988030080006508000d30259990050a20458004849514800180800925774e18802e080025901518c80300805fbd00474c8026083372b0000508004d47f78000e08002410a44ec802217b758001a0800883172a6c80ba080044908612081b408049370028c8811090a048051446c8900002080af570012a4812c08007eb33f15480cc7eba4c00102bc7c40030080a4210051fc8032,
  0x8039bf0041f0801608006ad05b1f4809203a280001617118c00e647691800846318800048124cf0001c080258d00ec58806008693e50000488234111090038a1a345400f608f5c9f00003080d20c9b340008080166d0037848016080122b03baf0801401ca1800640898f6b0000c08068128b9000900802a7300aab08034083ce4b0004c8801a080059313e82c8034094ae2700000c802601c48000180805b1f022df080e26be73401101081c4004e080105149d1d08030bab650000405cbf8000808aad7700002880400273d800bc2096e0008e080028730afbc809e081719d0005988030488a280214113e800048080014b08001a308af910006080101f2915948008080143305b544804c08000f1014a548056083ac4300005080b80ca4a001be078adc001e0800e8701eb18801c6e8ad000360893dbd000024807409393403ca0800089032ce88006,
  0x15d2e400020f5c800360100008906fc4080c6092f8c0034263f94007208000fb08002cf018be900549bd24000440806d390075088058bd8fe8001e0963d5f00000c806008003f5080048b005f4d0026080385300214080060eddf40046080035f0c4b78800608018eb017814804a38bb3800181983e8007008057770003a8804a080032900c8cc802a0800a570018b0806408000d370b6d8801e108eac000808064c1000d3c81c20cd0480196761c4c025808475cd0000fc80ae0c324000c2107f4400282a2c9400320807edf000ec880660800a6300e914801e089d80001e0bc03c00220808e1f00030080560899bc500007c804008030fd000a748068080287507926483e4080253109340c8060c57f1400101083e4001808003350920ac804a080293f000b988022080393d00054c806608003cb005da880aa080111508923c805406d0b4007208068c50034b8806440aca00008,
  0x3c4b240008080460300151c80101875fc000e08001e7071530801c08001c102c718801808055d9000d38804a7f3cb4009a08049b500a5c0803208009a30719cc82141b36b400065aa398000212eca40076047748001e30e544006662ee3000085dc4600090080044512ad00861c07acb801620800ad94a7da4801203c5a0000203751c0012080007f0232588012d011f400c4080050b06c6cc802c0835e1b0000d4801ec894380028080137b034a28802a08208c001e080d973002f5880448028d00010080050902b1d08018029ac000027a9dec00120800e4b0013488022080027708008230065c50030080854b0148d480080800449016f8480b40800fe9000f1c803c6f454c001001a9f40072121800000c0800a85d27e18801e08000590b20d4808056b52c006602c1a000483f1550001c64ba6803b648317c0094,
  0x81117100358c80e8080085900435c805610000059d1e00805a1dae8400fa72751803c20806c29000e5481720800a13008970802a082d4d5000534805a0800a9f01444880560801a7d000c9480fc167e7c00b47aa874000c082baf50000f4801c1d89d4002a08008c3009bb880860cca08d000004816e0bad90001808a1029000020807008000591692c0807222236c000808005d50e5d0c802a06db98005473ddb000108ef1d00018080002b08001b1c2640100240fdd2800180806251006858807208028bd00171c80201207e4012a080035fbc1ed0826a08005c9708a8c823002617401cc2df744003e08000c7165e9880700815d45000198804a0801ca5051aac800609e8d2f00000880820baabc00fe03c7b8002808005d5006fd8804208000dfa11ffc80620803199002870805208005810073bc804208002bd00e7188014080dab30024e080a20805a7700c03480126fbeb8004808001f300afd88016,
  0x1ad084001e02b59000080801c330c90408064bf2548001808006a3022b1880540805c51010aa0800208000b5021d5480300800eb10019fc800608001af02039080305b58f000ee0800359105dec8086c19f2800f409900000a408016e11c9e88801201a914000a08003f50061808068438ad000360c563c00ba095859f000010804c0804a7d0017e881d604f574000c2fd764050808c134300003c802c714964000a08008230020888012080010108001670699cd002a0d4880001427480801204c1c08004c0801c4b01b4808002082817100008c800a06844800080ad1f800fa08069710002ac80740c0424001c5e818c007e08003d1006bb880320804a6b008014802e044cb8000e08806400104563e4001a0c5eb800220809ff5002f3480620802ae302731080ca051f0c0008080078d0b10a4801e0803dab001210802ead787c002c,
  0x8a93c0006046068003c080031308003d100cf6100d208016750dcd94801868484c005a3f643801c40800c410287308166080285d0a55ac8192080033da190a0800208002a13d522c801c0801d890013748062080ae4d000ca080460800035259ddc80240800ce51078ec80143db0a40072069e00002a08000490d792480460268e0004408000a30216c883ae94190c007c0369cc0006080003d1405c880449b873000b808001eb04a1c0800c0cf97800186a8138000601cc2c006004356c00c205c5d8013e082d13900005c80f60801d2100164080840803701066878805840be58006008013df2b50a880600800f47001338801408953090000a0800a01e0b4003c087f78100012c8018080017f01a64c80960802bbd0250c8800608004b12c496c8098080078b50d2248066b3e0f000300804b3b00d030804616f28400ce0801c8b0015f880360aeee400460801e8f0846308672,
  0x90feb0006617030c00460874bff0000a882ea1113a4004001f40400560867680054665890000a036594002c0800ce301b1248046036d38000c795720007808016f90163508072040764007808033c10154ec80c201f0a802288fb538006c0801357179cf0808e08002cfc7d364810841e5e40006477f48003007a8f8000207835c0018153f1400060812a0f000668802830004800360fed84004e1b63c0000801b350004605fab4000e0ef228003c0801a5115c67080e2082e237000564835608108c7001d2080542cb508010e0817b8500202482b8080b57300041c81f2080017f03d198801208ee2bf00001480760826cdd00013880063afcbc00261eee6000060805453000464800a49b4800072133e6c000c08000b302c5bc801a06aa900046080187d0024cc800c4349040024,
  0x8008410d93f8818c0802d6501074080c210a7f40024080215f0008e4800608000ef2e3d08807608574370002348042084d5bb000198804204c554000e0804e350006888346080005305a4bc83481b4c1400260800d850093d0802a07645c004e13a600002208019790a5ad48068080d6430027a4808e080260500b8b08096080004f08000ad0d2ec5001408008330058348018164a140010080042d096834804e2b7e50001e7cc404008c04480c00480800277006284803a08007ed01930880e60289f4000609522e7000020801213148c008201a958002608006793c9fec80540805d4f01150480a0086454003863c1e4004802d0ac00600d7e9403b812ad0400de095a34300001881fe0800d2d851b44807408465f1000484800c0803d1b0005b4804012a79400300950aff00000c804408009852f9f2c800a08e26000081756d00018a5376000340977580044,
  0x80a11b004cc880305127480330080337300a998800e0471ac002a04e44801ea0800833023664810ab55e0000120800c410dc73c802e080ec4d00018080080803ba5006f70801605061c004a3849500018021f800042b0ffbc003c08023ad000d4c805e23c6580254080120d16fd2080c038a9a00004081480f00175880083b1248002a080015d039464801c02a74400600800b470167648042870eb800800803a0300a678801208f24cd00001480360800e5d10a3c88004021ba00020081a60003a0802dd3001044804a0aa60fb00000880460803cbf00ba84817c080e4af0032bc804203c13004de0811461000c248062084f435000070801ea68ecc001c083b1c700003c80f00888e4f00012c80a4080009d080028d0614850004026db4002408000a3165bdc805a0800b030e5d10804e0cb664001a051b2000ba08022670014e48058080001d080022d086065010a01e6880028,
  0x802395011ad880062cc64c002401cd040002081b36b000940802e0800ae5ba1dc480185f60640146024d280016080015b080089f00bff5000c9493a4001e096288002002a1a8007c0800a393ca8f08048080011b05bc208096080a0c9001be4801802becc0008b3edd4002a2289a0001e2c4ed4001c09560401b60801c8b06e64081040de238007207d48c02b8024a5400a2c9a6a001a4082bd890000f880d80800923003998807c080570701afd0804208062ff002484804802b9bc0012728ef8001a52184c000a080028100a8f08018047e80002a08003cb0099fc802a19c908004219658400320800fbb009850807808001a52ca200803408001bb00a0c881ce0809f6d00285c8138080cdd9000cfc806e1b2ff0001808003f100c680800c0805ed90031888018080881900f0f8805e0dbbc4001e080026b00d2c080781c6710009c,
  0x80d375002b5c8002c3855800640800f6b040f80806c080efc5000ca8853c080028318eed0814e080004f08001750996e500f808923b300001c800c528004000608005170200808034080035501d928800c0810b95002100803201fcc400360358700034080d891001d888080bbd7c8010608dae2500003c809009b5af500000c804e106b000006084c5df00011480420800aa90e4e70800e9a585c001e02763800360e4394004869fa2400100800bdd024aa481680800bb93a8fcc825a0afda8017808012df00253880424680e4000e08088210047a8803408017d5066a80803c08011d7070d288014080022d0069a0801e01bb84003a080064d050bb0800c080017b00a75880260c242b500000480400800a81015774805c080094f002944818a1e798000e60801cb51b92e480780eea2c000c248c54004e080e09f0008b0821c3fca5801800bc78800dc609de00008080163926165081fc,
  0x8007eb00e0b0802830d0e00002052e5c01780eda8c0384dc11b400060800c311109e88044311d1001721d7a44026c080b56900046c81248bd31c001a0b40c8000c08025f70042808006094664001608001e7107868800e080046910d2dc80ae08005a700515080ca6d923c00080829a91000a948004080025900f7a48012575d0000620800a4900b92c802a08003ad310b28806c111c10000638252c00600800125083d4c805e0800c6d005628806c080451100da1080382a6a4000a2887d7c00340813c150001bc851e08005810028d8809c08006bb01f52080ae08cd303000044801c0800f1702439c80900bcab4009002bbb400427b034800245692800062080c685005ee480ca963a9800fe0cfa040024443324003abf0bb0007a1d589400700804799000d14805008383e100038c80162b4eb000260800f53001f34801c,
  0x801709001ff4808e0b45e800ce02f4c400d80800b1b2bb17c81480800469006d2c8098901c34000a25bbe80030080103d00d1288092048aac038a24c62000fa61b8dc00920a6c48004e080607901033c80ca2d2aa80002080cf61002b04801c216984001201ba6800ce038534000aacf458008a080017b08001d301317d003c0803533008f048050080004708001f7069a9d001c08000ef0d706480e4cbeb9c007e08005b30049e080a408023b10940d8814e2ff3f40134080020b029234800c083bf170001e4801c0800139080013d03ab9d001e0801dd7001428804a080106901fea4804008001a500bcdc82b408004d513126c810e08000e90994d0824c09eba7d0000088016080220f009f248080080460104186c801003a26c00140801505001e5c804c080107b0014dc807a3d6da8003a0528b4000e083e1fd0003b880a0080e0d5002d1880125285c4005c08170870000f4803a082445d0001088044,
  0x9233c000c11bf94000a08000e903e388805a0803ffd0091ec803c0800e5d06141c8008080d39300117480060817a4f0021508066080002b10c124801e4d1ef8001c08045f70017d0802c6d560800dc0800dbd05a900817004a92002e608002c508002dd00f45d00ce0800755042c28800408aa50005008852cb000070803a384a8c004a0eddb8002808063050002b880aa080457d009c8c811e245298018845573801ba06c5c400060800137102c7880305af978004808001a52361a8801201aba4001405a4e4000c08001a30a09c480360804f8700d44880060293ec01e40a6fbc01aa18f51000a408016cf0040188022b5a1b4010a080acab0001d0817808000a70b32e080de08007557915ec803808047050024ec803c01ebe4000608fc30006a0804505002364808c08021e508d96480a87a237c000a0801a2f1210e0803c080ba5f0010f8803e080afbb001144803c,
  0x12aa740054089f19300005c805a0bb798003c082d595000110802a1f5b6c008a080092bb50fe88024080060d034160807e080605300d2dc81240806c7d00023480f808003550747ac804e08001070c3dd080340811197000618801201cb0c004208001df43200080fe0a5afc019c0805ea5000b0480e00e6fcc03b4082682500055c807691a988000c0800f170062a080240800c776d2be8801e0848a3d00024c804208006b9003e28803c6d02600056080016108007c300ab05003a08008f900660080ce0800565d934d48004019d4c002c1b41ec000a0812b3f00075080261023f4009054e62c000a0800c958888708056678cac000c0800ab502bfcc801608001c9023580808c7df228005ab7abd400d0020fdc02f40805e310003e485700803e410023dc80ea0800a97004728801a05b00400043d6c140038080009d019ce4802a0a5f6800121b6c14003454e40c0014,
  0x45a6a8005808000ad9ccd6880f20941a403c6443e5800280f5e0800720800f4748cb4c814c08006bb0778cc82346cc6640028050b44000644e0680072182eec00384d89cc005808003d10d7274802a08003f50100b08018080065b02f52080380800829016790801008000c11a88308044022cd800540486e0004c01afe800320805cbd002ccc80100c49bc000e8d8c980036080258d002084802801d3ac000256eec8001220f49400580858db700003c803006b0ac00240800397080044f00afed00244480a401a4080028306500482dc08002390101c4802a081a995000b10801a08332e700076c8036080115900df908010b8f0b00210080477d000630837e0800851026e2c804808000e3060624801a1f135000340810d9b0004c8802a01a67c000e0800fd9217a0880183443f8004e189b9c0022080665b002fb8802607753c000c,
  0x34a2fc0094036984001804b33c00aa0800841009c10804008007eb00705080560f5084002201d82000961028ac009608002e700d578805a0806cf500161480b60802221000de880e408af9c100002080340801bef0035e8811a09282c024e0800eb9001078800c08003ad07615080b8080762d009ea0804a24679400100f0e64001e080d2b30018f0800c3985c8007208009893ec694806e08003a91c7198800608001bb08005e700c9050046080005911cc40806c03c2b804d4081ec43000cc080320813537001954807c0801a3513ec6c800208a04570000a0801e2e115c00ca0800be10075f0805c08cb75300003880460800f5b1068fc80420800d4f01eac88018744c78000e1499a4000607f090003601b0d40078057ebc0018080093500ca3c8042020d200016026214003e080160f004d9880240940e370000108018080037130b14080422d11ec002a0665080048,
  0x2e7940014082e1bd000124802a0800647019c108004a021c8000c0800151021390802c0a483bf00000880400f8bf80038080017513973883b203242405300802b7b0036048040080d25900177c80060801ce101f788808c0fbf00001808017d5061370803c0801afb004648801608055e70033e48006080023b028aa0804408004a900f7d880040800cc704c7d080500806b270083b08028082603b000120801e024c540050ab394c001008003b31a838c80ec0999ac00461c61400008097b525000010802408000e5d9911880164196dc005c080aa81000a9c803408002930084b4811cd3fbd400340800061029ff480aa089396500002883228615f40038080221b0055fc81b00800be10047a484620816957000490800c08003976ff4d880042324d0000608007c30162cc80320801dd702d5c0800608008e903bac4803408003b900bf1c80060803ec50054c0803c055788000c089670006824dbe00012,
  0x24378013e08241970010a481209a443c001406561400040344640050a37b3c004808026dd042d3c80ae08043b50034c080180802011083710806c96a34800d608007734bcb048206daea00000656c224003608005b300e488801608019db04a124801e08000b581d860810a08038dd00094c807602b4a000322fd434004621351000d205796c0002080be21000208803608002bd59d77c800a08142430005b88008b3ea18009c08022a3007f40805408005d1168928807e080e0270003c4800c0803bd703302c802808004cd00eb8c803c08003f1087ce48210028fa401ec08069290087b4804e08003770bb068809c036e10000e08008a5032bac80ae020548002a080392f000454806008007b50044848298926b2c00da08043af014c00809c2ce88800789a4018004c9f35400018085b7c90001b0800c08015c509c798800c0742e0001a1045840130,
  0x8003fb0eed58800e080154324707c81b608001a500d750810c0412980036540a140050080419301eb6c807e08008bd15da50824028cd3001f279303400e204ebe8002c0282b0001c08016250065b8806cd554600018080dc7500051080200a0264f0000108022080085d08eaf4800cab075c0050aa32640082080068500627080440812173000368805a080e91700146c804208000a70800409058671004c131208000c0829927000600803008008410da52080120801d890b882480380794a40180086b23f00018481564610e000ca083d5170000e482900885fe500002c80100820ab500006c808c080373f017be4802208d7500018082d98b0009008060080004f08000650870c1001823e4d000620800b030090ec801e080132d00cad080527a390400840a287c003c81cb0402220564780002036314006a049350001409c0973000008803c080e58b000170800ca4da580070,
  0x80004f10b5a081e6093e81700000c82ee0315780066080191b016d648180081876100192c8026080008b080011b0431e1005a0800b5d1b1bac802e080543b000ed0800204b9c4002a023bd8003008018c1000b688034bc4630001a080e3ff000734803608066f5000290800a040f8c000c080173300653480680801ab1000d6c801e080bdef0001a880400226380062b681cc002a08276b3000940804e08016a9001ff48016084e68b0000a8801a1391cc00f061423c00541eeedc031249bf2802f286a48c00120800d2b0ba450806c08000a70800305046ea900ae26db0400b60802f830055d0805e05b764002c08048070003dc802a5d83f8003008061c90005a88034030cc0004e080109100174c81a008016091e4f5480acda4fe4000e0802287000a10801e0665240046348c180042bea1cc00300807c07002ebc806807606c00100355a4001401d84c000a,
  0xca0f000d6080bc2300035480380803ee1000a84805a0800eb71d72e08004080eed50025c8800c08004d50f4ec080aa080006516e11c800c05456c024ca4a2540052080012506f19883b60815d370000c4804c0d4ff4005a08002b312d320800c08169f1000528801e08090250012fc802a0800071077748809c08001cd21b700800e08111e500013480dc080029502b374802a080f58005a5eaf040024048f6c00260809b8d001d30802e44c8ec000e0801b65002ea8801008019a300bb388030080017b33b2088014b1ed50001c080005308005a7038299002c0804ac50003a0803a080277302447480420809749004428802a080022d01a16c808408018f501cf1480480800503029ab480f60801ecb01581080140803e6503c1b8804e01dd5c0004224a24005c02026c000604b280005201e00c00120332e80030d62e880020036128003a03066c00cc08000ad08000c712e845003e080236b016f908238,
  0x5b20c00180800493062b5c8036089ef80020110eb800700804111009dc880320801f0d000a9480120800e8f1e4c40806c311b4800f65f2c5401f20f1d7800d802e05800840801b91136be080460802c17010fa4802c0800167051574805e082c97d000240802a02ab34003008000bf08003770178bd00420763c80030177828002403b0a0003e0b660c00280805e390123cc8020080028d00577483a20800511046b50801e13e7ac007005718c000e0874b8700003880103d85b8001a080092f121bdc80d6acdad800180815edb0000a88006080ff7f000c84807808001fd00786c8248265abc017208008bf005b9880b4022890017c02fd380004080345704809080121c0b9c0032081fcc10001b880dc0800175a6a6d0800e0aad2c0090d4c20c00160800be1001ab880540800337026280822a2c44dc0006d050e0003a08004097fbdec803e,
  0x100002f0906c08024080006508004b102da69000201b01c018a08098510022e08042a54614025a01e1e800100800d69001e18804a04354c00b230cff002e808001a500e640806e080abbb00cf4c803a17de10009c0827c2b00019880a2080ce7d006dec80c208004270b02f080289b4d200038050d700066378c2c003008007bb290fcc801605059800023358840012080b8cd008bf08028080011908001eb02b9210026080df37000dac831003a044018e08000f108001991a8e69001c080349700186080307ab14000060311c40038080166f001f0481ae0800089075eb882640804a81003ea08042080336b00c174803e08023e30123e0804e080ae13002a4c80280aa004002c080c85300151480b204cc9800a44218b0001208b55910000ac8012d7fca8000c0800e2f005330803a081cc0300012c8050081201d001874800404569c03b608005c9003998801e09692c00542644940070,
  0x80c301000184803c01ecdc00046c1c4400320801a4d0010a88096080040707a46483ee08004090230d080aac5e9ac000410c10400140c6ea55000004800608001a50095e0808208514bb000204804208419b90000488008082820b00006880100cdcc8006e089869500002c804c0967d4011604c4d802280800c950049788022194e4400200207c4001814dc1c00f63610780012080281b00082480400833631000264805a08001071bc840802a34a3340078b98404001ab1848800640800c25023280808c0336f801f80a7068009c0804eaf000640823a0803ffd002fbc8012085be8f000128804604c0d4000e0890000030080204d014aa080400284a0005a032c64001e0800e95001e30805408147dd002808801810b7080014080246b002750806408001af06b5c88030080094f58d1a8804e7fe8040114080471700708c804a41baf000b8,
  0x49704007ad15ca801b6931ef40042113be807264d620c0028b4e604001e08055a90039f080060c126c003208000530800397036581009a0802e070318cc80180802ccf08d834800c02022c00180805f3500026480020802f090045b0800c4be7280030055258006c4f1f80000408001c9200b6880080801ead000a7880dc080206300285080b405764800a8053118001490f2f00054080109d063028809c4e6cd000280806db101302080240edca8001e0802479000da480e008000df0aa70481e4080013d03d4c4833608008db513e28812008023ef001a2881ce2efbb4001a0800cfb0074688004b5f4d0000e385564002408000a73ec7748006080959b003f20801c8edce8009808006fb004628802a23537c006c08012fd00c56c800c72e594000c0fe834004003482400c07e4f14003e080020900fe2080120807121002f448030,
  0x80570500a5248054080120d08afe4812c19d88c00d818480c00b60808759001f9081c00c11d0028a3c1f6c010e080160f01a0208018080008902b450800a26364c002008008230054d4802e0801c130218408014080089fbe82788058915d68002a03f4bc006608004091af7a880120800aab0c2d6c805a0800b930107708044159aa8010e0c48bc00220e5cc8000808007cf0917f880a8084cdcb00021880240800c610122608078098f5000d0080b48b0027f0823c08009efd497f881a408045bb00abd0802808001bb019ec0832008004a312e380801808250f700029080365886c400160251580024080211300a9b0801e045d440020400fb400940801b4f0c59f480720800241059c88807e080069d20cb14809e158f5000160801da70014dc80020800bb7002680803c16b5c8001e28ad4c00b2677a7800480810f73000138801408015490011b08016080da23000354806c,
  0xd0734c001a097a00002402b1d80022bec53c00127c6950001e0800b2300af2c803e01c388006a08004e101cc8c800c383a6c000201da68005a041d1c00122a6b30001c080001f0e29c8804828ada800c8c03f880042086f74b00003480820800d8d0d6a7080925bc9c400044c9ac4002a27141000020800955cebdfc822e08013ff05d9d084442ae468022e1ed96c005e080062f0041d080120800449017eec800c0802b2707a6dc8012082af910006f0802a080a3010041ac804a082a8d10000888066542a2c0094469bcc0024aa2ee4002c08001670120a4807c4931c400560821da50000708070080008302be30805a080042d08dd74800c14cba400080800bfb0444bc80220800a1f04833080080800dc90075a080280857c8b000090801e08006a10180fc8012080673700609080b60c422c00dc0c2ab4012e08033c10033708022,
  0x9023a300001081805ab8f0001065a5100056080b73500854c805e1c77d8001816e34800066fa8e4000c0805b790006548032080052f080069d002ad1001c08007b50636d8800e080ab07008974801008003550ac6a4800c825b7c0012082980000209105b5000014805208021d7003288801a52c8740084080062b021c1480be08048f700096080020800ae508ad4c8076081b031001d108230c6c190030c263018014208093c7004adc80501fa99c00640800a31009b34800608068ef0006c0802a03627c00cc9a8c54007e02794800bc0801a230090a08024080006140c738809a0801273000c24804208005290067e0803c0931f800060800fad0be104803c08006f10b44748002bb2ca0001003b640010a080b8af000134804608056d50017a0804408000ef3e0488807e080345500065c84fcb168c4009e0830727000308808408007370aaba08022120dd4001a38f768009a,
  0x356af0004208000b303492c82fc5d89ec00300199fc00346444cc00860801ad7004b4080280807d9f00fe70826c0a3be8000c02648000ea0800d010081148094647fdc0006080006b06a2788002162b3c004e081c43300036881086a4d6801140878fcb0000e0802a0800a7f00f35c802253b698004e08000f10180e480260802c81000fa08012093bb400041aed1c004821150c0036080085d6d798880d208002512159c480a40802c170431bc80b487384401c008052c3000384832c080152b001ed4802e5caab0001a081aef100055c802e01ad6000da08001cd08002090bc01500408168f40060080d27f0001bc800608005770698a08072b73a8c002a080015d3e41f8800e08860c00040803ba7018f0c801a08039010004d0803c079828020208005f30580a48050082c3e30005748016080020900c558c002080c4c9000f7c806008028bd00106c805402a1940696,
  0x800e870046e4806008465c00360800d13412eb0809a08075d9001014809008012fd003834801e4c6f200096111d14007ecf2c58000215253400a00800f07014eec8014082801f00010480400800d8d01bad48014324b54025608009f5051cd88014080078d35add0800c02598800be5be9b4002c0803d1f043214803c0ba58400ea080112d1a6ac880ee082f3030006cc81b2056e4800904b285802be0809fe5001004801e080006b028640800a07a364002a0800f43027288800c14db40005408004ff740148800c0808819000f00801e0833d450004ec805a28e6f0006c086e3fb0000d8806e0807d03000e8c834c08003c72ed5d480ce0723380034080cec90047408048080016108002c5011eb1006010c710004808116f50001e0803208019c70347ec80300802a6d00129480a62363d0004a3e18e4005406ac1c001208001990096508048774260008208004e10156cc8066,
  0x800a85c72048804e0b193c001409399400520378300036406dc400180800fb300cb04802008128cb0004dc80940801615225d74801201ef78013a080473500077c81860811f7500027882980800239c3f97880c8080066500765880220aad43f00000c80260801ea10867b8809a0801fbb001224801a08001d3da5d90810c080205f00e7d8801a15ffd4027c10b92c0052096b580008080015b0cd1188058625c08001e14142c002408008050049bc8006b35e48001808011d14784b8800e08006ad0080bc801e080380500047080700809a610002d0803c08137050007f8807a14716400fc08009ad024ac4812a0801e17009a0881dc08048cd0004a084080246d001c208000fb28850c800c08006b9007e4c804601d5f80032053b3c001c0800b51062c64801208001c100eb98800e08016c32d3a54801c01a8ec001e0802513000bb8802a08037a3014b8c803208140590011608088080008302c550801a,
  0x9b5f200038081e2bd000710800cbd440800348ec890009e1ad6640054066034001810a8b4005a0800821149fc880721e821c04840c68c401c2080071f01ecd8800e03d684000c08026b300c124807c0800425144fe4800e2ad1f0001004e6300006539514001a084533700005080120244cc00e80dd61c00260801a0500f4f080480800577008d40801e126a9c00a0080051718b06480328476a000dc0854c3d000168804808051a102b668801a098984006a08002a500b1f080080800a8ba6e98080160801a8701497c8006c6e7d800b40823e990001e080cc08003b3028f38816403e080024407d898015e311794019807881400340806ac1006dec806c080007f08000df0280ed0018038fac0014086b7c00f603ad0801380900aa5000028803c0800b29923ce080540805491000a48805e03f7a4003c08030d106a0bc8006,
  0x8056f3002e108042080b62f00044c818a07279802c6080c6cb0059bc815a2d45d80054039330006e0801b310075ac801008000351919dc801208018d9001cb0805c2e6058001e08297670000648036085e50009a0809b770057b4802c281c44003008041cb0022c480641a6f940020080385f0004ac80060209300064080f28006e2696cc007003294c00bcad0654005216fe90002008022250008b080c4080025700a1e88164380ce00400836be00180022fe00192082afaf0000fc806c080ee810020c480140fe464003a045768001e4a70cc002608005ab033e8080040800cfb006c7880200800da3001f88801e0818c7f0003f4803c061f0c004e0851a970000b88042081fa3300011c800c0800989063f74803a34297800c01868e8000e7c5d4c004e09a3e6f0000208034168228001a9da42c0030080856f00154c8022,
  0x80568f0014b884f2156abc00a808011a50073bc812e0465c80018027f6800540804b65004de0800603aa24007c09475db0000248050085c4f500016c805e4b18c0002408002d71f5708803203fcd4001e08002770191d880480800355080043f008bd9006c37f1f0004c5351e800b4058170000e081742f00194c800a09b7c000020809271000604803017821c00400800907062fdc814c0acc84003cc3025c00280a31dc00d2067e18019a04a08c01c2080800b0008e081d404a9c8008e032664004a058798002832ca4800200800b99015f68814e0824f7f000a44804281a99800aa080016111121480461ca5980030080011b00cd3880c0080ef9b004998800208011690017b480240800a6f003c74802a0800649378188801c28d40000480f8f70003e080cca30013e48006063898007e08094a500046c8036089138d00008080d8,
  0x93a8c003008010c9000d5c8072081711300039080a808021f505b500800c08001151edc68801805e368002a08000250e97b4802c080da590002ec80280801a7b15ee8c801e0816fc900018080440800d0300cdd8802a0803d1b001244803603285800100801ecb0008888096080a2790035c4817a09ce49d0000188074340eb000d6059ebc0032707900001e0800b1501d404801c08023d500189c809809fbec00107e0e1c0054083247f0002f48048086917500018c8104080009d02f12c82b815c46c029e0800ffd3fec108002083879b0003448016037f2000601793a00066080065b0233948002080266f000d3080180800329080042700d2e1003c5a06f8001e065e54001608002bd02aa80814c0801517002bb880101655b800028e081400700826b9d0006e480982c174c00127111d001060809de7000264803008064f1016a04801e08e63800420803d4300339c8060476a24010e,
  0x80a3db003b1c800c0800d031ac99483000800dbd2c1b1c80020803c6b000500807808004c11c72d080227fddcc00326eeca800180800eef045ce8802208002e3015bdc801e08001f3025c6880501bee88002a081473d001bd4803a0800c4135cf1080020d0844000ac013f800681fa5780024080139f0016a0801e08befbb0000448028bfbadc000e4a5e880034a117b00008064300001e08437930000d48082080715f00bc4080c203c3bc008e2389e00176080263b0297bc80d2080321700a15084260807c370131b480180816dbd00176c80460800c610165d880b0080a5dd002788805e080037310367480c608000ef06ab6080a229436c000e0800c07042e80800a0803091005904801a08001e7080065300aaa9004c0833dc70001e080900800095080051b02bf81001208008a5002d0c800608c610000e8b67fc000a080002f08001bb29dc61003c052e78005c047b7001860f2f2402e20209600046,
  0x204c24004a3a7a6800dc02c85000320800cb5058f4c80c608000bf0cff808034042558002a663e04001208003b300c3608038699e9000162adc440008af2694001e054c98001608041bd015a2c805a0808249006018804e0598ec0192080059f024a68806662ff64003ea5c2500024080e593000118805a08000ef013f4c800c0815aed002b2480060bf65000100800283021a508014020c4800960804369007f3480e208001070182b881ec10d520053c08559eb000038806010002cf010bb88046080684d0005c48038119dac001e080079f2847708030080cb87004870800c0802ff9010f2880be0835a710001148024080630500030c804e11e5480014080015d080016107975100f451eb980132037b3c000208001e70ba5e0802217e914000803dcb400060800d2d008a80802a4abb0400340808a5f0034d4815008004e102b89c80ec0d18840298,
  0x8002777a2bc0803208017330ded1c812a0aa50804ec02223000120c8424007208a00270000188044087b8690000e08010081089d000480801a080748d002fcc80281794b4003605b8f0004a086e1b50000c480820908280032707084000c080122300e53c801c110a540014302b9c002e0862eeb0000c0805c0495980030080753d007768807e08006a1229a24825202a80803ae080652f00026c80de0646f001ce096fc3700001c8064772704002c055dbc001808054a901d554800c080f8d700034c80122e8ba800520832a7900078c8006029b0800bc029ce0001e0800407004184800401b144000c13ff8c0018080bb91006cb4802a080a4230030c0804a080028d008c74802e08002a100a5f080d2087057300003c800808015830020b4800a2d56880074080494500746080100bc70000541de0c8013e178adc045e5a65e000b2,
  0x80a6df00036c80780838e7b00011480863f3b180076080026902e824800c0801aad0ee314802002176c004015d1ac004808a800b00003c802a0fff300060682cb00020070030000a204144000c034d4c001208005574239c0806e080006781d45480303d262c05be080067924b678820a100065b00a8ac80ca075720002aae3d44003239fd48003a200000379fa3480240800dd500c23480202e1ecc001e081d4ad000d70801c0800b6f002a78803c0444c0001a0a76ec001c1b6a440060083aa1700008480240835f9500017480180800dfd08058c802c0ccbb21000004800c6b3cfc003604d54000220368dc001233f018002a0800ce314c8bc801e080137b0027188002019c040004278a24004223b0f8002c0b0060004609a2e4009c07c1c4006e08020ab000ec0804008076b500324080927e5ec401ae,
  0x802851036c0c800608020630029e8801e22bf24004a0819b67000e1880168a549c00800801ae3007b7c808801e534021e08004ff004510801808001e7007880801e0979c400240800a6311e2d480720800ac11df7c8800494f1d0009c6d1a1800ba90f45c005408062950077ac80e6a4e9f0009001d390001608009d90d8dec821e0afdffb000008805a08003fd0884bc808845f1d400f208001d3031240809602a2ec00f4176ea400c6224ee000c0081154500042080ccb9074800903f15a800140801e0b142640804e0806341015e8c801e0931480016080055d01d00480200198140018080018d3a027c816e4c1e3002e80800ed5000ee0800a08009590196748050080199700b7f4802abde8b8003c080224f100720805e08000a706aefc80123d1340001e0809eb30002dc8140080497303d90c81200734ec0118078fb400020800b99014a70802e,
  0x93d750001e04e10c007e080b04b0041a8804c80fe20003008001eb243480807808266b3000450804808002090216008008928e50001c0801a0304bbb8805c08006f79d790080ca1acd0c023a080254b039318805408000c1080015d01b87100420cc15c00324a8e8800062777fc007608396df000210806804a7a0001e0805eaf00068c800c0428840010086b27300012c803208029d70aba1880664b39d4001e0ef5400010717060004a3e5e140048719d340006080aa15000190800408010253b6da880720d377c0054093595300002480080902fad000014808235a5e802482b9a3801cc01a760002c8d5078004608010fd04791c806608000130800095410eb104260804357025e0c81380803c5302124c80240bb404002c3f166c001e5889880024080010100ff50801e080625f000514803a0803d3f04d460806810073000300800335006a908016,
  0x80d9790002f480443d7804003cd37ee401680800d4f001d748094080353b00939c80360802519001230801a0c6c0a5000004800a08154fd0015d88078308f8800320800db7114dcc800a0802bcd001aa0804a11aa54000a01ae9800120800c11333ccc800203439000462379b4003cb1fda400b051e1d400640800a6f0155348230080083300721c814e08000657746a8808a0801795013344810421265400ccc84f7c00d008003b30507cc80320806449000d10804208536b100002c802e08023ef006c308024080015d012408800eb0069c008a3dee08001e27de1c003a08105e90048a88002080296500111480b2080002f16a94080a8786ab0012808046c7004720808208097f70001bc8092080153d00719882d008008e100ab6881f6ca9b3c0042080195b10b49880020800e7500b504803a02a9f000020803853000adc800a081dd770016f8803008021e9005da880840800125220fb08020,
  0x8011f503a1e880300806661003a98803608100c10000e480060800209032eb0803c080249b0044e88048080002f18dbd8805008004bd0202788010080058f52e678801e054d2c0002070a0800280800a39014028801e087d5c003208003d7006838800c01a3e0000a1ec87c003e75e930004601ac4c005608005d5020e18800c83134006b808210dd00057081aa28a0340002531b78001edb937c0094465b1c002009de2c002a2ab000003a1132bc0020022b2c0010080118300219c80aa0bf8e8004c080169f022d4080420800257007a94807808048070014648068080a18700223480540812b99003cc48018080017b08004eb018135001008000b309d1c4802c08045ad000a848028080028108003f5020035000c0344dc001a080b875002e90808408037610150c8809c02da70001008001070800223018e1100241a290800200802b97005b7882a620f8b403d821c89c001c,
  0x331820002e080083f004be480203a5d0400221176c00114080024b0070088078080063d0ed648800e97891c0040080dc3900270c80020801073024ce8800c271ed0008e081387f002fac80120696f0001a0e6704002808010211e15b4804208369050001988044080045500dae0808205b08c00a80807c1b00af8c836e08000fb080019115053101aa080637f01bc8c826808004550f0bf4809e075d1000287f5b40000208123d300125c804008000530a005c80302f65ec0132080160f002ec8800c08001331f8f6080120801003004134803e08017230265c0801623259c002a08003dfd7b440800808d81450000708030080827b00aeb080360bb9335000004801c081e40700180c80260800059080006d804261005e0805bfd013314803805666c004008005090078cc8050245524004208abe75000050821c0800557027998819e08006850ac16c8630104c8c0018328184003c08b627500001c801c0800905004d1c802a,
  0x179fe801080625c8006208004b11fa644843278f2c002f29d4ae4001a0db6680010bc9f58000e0805323005344802e0801b6b002fd080da8cb47400820800d13027a98801a64637c002408002a10053fc806c0ecf5c004208004ff00bd808022080763f00710480327ff4980010116748000608b6f9b00003c805c08001011e7f8480060810c9f00074880662ab96c00461aef5000e403ea1801e00800eb10e8098816e0810dc5003c9c81220800d01017978801e0802ed300133c80641fef0c0074069f64005a02366800186228c8002e08002e701811480320de5a8007808030a900066882e20c359c00520800029385e008036082af790000cc804e08158b10016c88014080015d01def08078044d2000ca67b7d400bc08005d508005fb007355006c0806415000bcc812a044e38022a08008530046f4802e08002573c36a88014080047f0474708018,
  0x3c7420005408003a14ac318817e083753d00012c82f008a098100001c81000a320c00aa0841ca1000388823e0801837069ef481a4187f8c002002b5a4004202c600002201f7c4000808104a1001b4c804e0800d8100299080181b7ea0004208340b50000dc80180212840012080243d05b918800a0800ed106e5ec802a1b6c60007e08001c1014244802c9a4f3c000a080020949e078805678c8140064084ade50000b48018102bf40006080035f012f4880da0351f4002e080a10b0009a8801e080046900bdb48206080007f1a2690827402d258022a080050b012de48012086bd000fa08034d30058ec806e332e0000820800d69003a44801a08109b7000188809607c93c002e080747b006e408050080269b0021e0802e0806557015d74808c732ddc011862d0cc0026080013d3f3110805e09a053900000c801a0802a970361408016cada3c000c0805f1100165c8042,
  0x4ce88008208019a9003c5480962e2348002a20240400b008b17850000648192062710029e06708c00240c72b400c872e074004006a0440048022bcc001408013573b5a848096083e3bf00018881180800679013ba8818e080c6410027bc812008000bf01ab1c808a08002dd129fe88024080fe57001df080e4080dc51000698802a032c3c0010984504001e0800043205698c012179064001e08110c3004cf8803c05cac00006080085d02fe14801e041b98006e08011fb001c3c801814eb04020e4ce570000e0801b7f00e65c80ea080048b73a720832a080eae50007fc800a08005d503bd1880420a4c3fb00000c81e2083f88700005080f41897380008080128f022c288048080029300f7d8800602d4240052300168001e4b348c004e023460001e05805c0008c2cb7c0010534c0c004e5ce0f8001a08089ff000f1c8042,
  0x22a58c001a5c3120001c0804a1d00c1f8801adacbac006402c58c003c1942ec0036080012501159880020891e4900005c80040417540006177bd0004e0800eb1002c94807e03ba48000c08108f50003c0800e168d6c0024019b7c0112083316f0006a88074b8d8f000580800133080013701c0e1002a104f64004809503403841487f401aa051120015619f26c00c651658801c808033b90376988038080026bb042a8800c2d1eb000120803edb00080c803408006cd0046bc800c8d3174009e0800ddb026410806c2f7f88002a01aa34002e1497a80020080653900039880160e3754001a18cdb800060e302400b4080440b01089480540802f4101281480488d4a3c00720b3d3750000088130080008908001b70a67b9006608114d3000c6c803202532800301d3cc8001808149cf000ab8806c0587000084,
  0x82f4bc000a100003d15eec8800c02a270001408059d100eb8882680832bb50008e882dc0800377719ca0803e0803a030003f4816608022bd0ddb9880383873e8002e09d794003208082f9006508804e0858ed10001c4812447466c008c0225440078cbb14400d00786840012046758003208001250cdeec800c08039a700338c802e226f20004859ea7000260802c35027a0c80460800407078df8803ea92c340058080013d03b964801e0800779014df0802008002f50bb670801208038d703ee84802472236c00c406a20c003e453a60040202912c001008006a10095dc8420081f277000654803e080095f0160c08042a32d5400782f9df400480802b3101848480940591cc000210000118e2bf0801609c2dc00920209c0001601ad24000eccbc9800180297b80054080043f6a40e0805208003b9006d44804a080016708001e700a559000a,
  0x3be8400660801a2d000b0880de080d4950005d481320803eef00fb1881c00394f8001808007eb20fb3880380571d8004c080027700831080180802c0f02f160809210d134006c0801b2500319480780b9b0bd00000483cc1e2e0c00b80b3e44001808003d701f9a4801203928800140412d000040800335042918800e029b8400220801f7b001188806601bd74000812d334002a0faee8006465da5001a003e8f000280f12c0003008a79170000608050080085f40a2c083ac0906b9b000018802a082c90900030c801e080490d000528800e0800bcf979a0c8088080097700380481160801247204080800a03632400381916fc006c1458f4002808007610ac97480e612867800f638180c0196080360500fb708104037dc80030d9be3800b2081aee7000ec48026080051b004508803489f490000c080373f019968802a08003a90043a48044,
  0x80577d0033308074080032905d638800c041bf0000a080028708002f90379450002084290b000038805408019b100da50802a1ec274007202715800be930dec029c24271c0052020ac000080806f530005908012080ce0b0012d4801608225910001208024080240500715880ae88d7e400620801795000a78801e0807d4d0046b48064080051101c32c808c33979400520800b290023588038080059920b6e8807c8e0dd003900801741003810802c1a1cc800040af650000208019450014cc8006087dc000123ef7f4000c0310c400720922d13000020800408016d30026288074ae715001b40802afb0018d8801408000950cb3e0801813e950005408003b300e0a8802e0800829035d9c818e0d3a3003b80810f61001320800608179fb00012c80480805beb005274801490aa2c004e26a700002874af9000c061bab000062b545c00920800d7900ac008006,
  0x809f2300465c801a080026b0060f88064080402100b100800c080002543fa58805401b0c0004e0805d0b000b648032c17bc001200800455007d0083422fa28c000408004a902cc64802435835c00120d9e78001a0aff3400721b6fd0016ecfbdac025232d29001180800977042840801e082d275000114806008028750077f480060bcc880024db3f30004a080c51d00013480120802173027d88800a081b4af0000fc802a0c7410001a0804d8302920c800c2c87e4003408068b1002f04804e080262701308080d2065dcc000c080c5db0009fc801a6f5bd000400800043072db0813ea36b9c006e20e31800580816ed70008e880080809380046509cdc00540e51c4001208002b304aa60802c222fe8000408011c3000e40800e080a82b000ea480300800fa31255ac81621d080004840800cb300322881e0080003b078ca88018080010f5822e8803c,
  0x800049080004f051b25006616d668000c5eb400001c0805b1901f7e8802a13d4b4004e080905300061880c05aaf38027e03f674010808011c3003874804c08066890083048032023ff00046080704f00021c80361d980800081ccd080016081518d00093c801a0f00c800760a0abcb00000c8024139af40050080144d28ffe4808208042c5001530807e0801e130f61bc80122795d0002a080015d0694ec806e01dec0007808003fb0039d0803608070c3003ac4804c080048b32ce2c80900804c5500f3cc802c53c23c0054080254300c93480100802b3d00a4948006853080003c086d1800960803c8901740c808c8aebdc00580550bc021008068ef00029481106d910c009c0407ec006409a02c00ec0a79bc03466ede7000a8070da000da17fe04001e0394d0001e080096b003bd480425dadf000120801ecb00151c8028,
  0x8000d302fe98801834afb800123a3cd4001e0801ff30075a8802a0804c21002754809c4b188401f485fc8401683a1cbc01380eaf7403660800469055d488016080011b08004c102d89500060800061080025f030241000c080016100d458800e1d93e4000a5689680006081329700012c8084080128f01f044801a2aea70000a0800107100d7c802a080127d0081d8800c0800dc7182c108012080b3cb0004ec8048080b6290011dc809608025bd0021f080120808ce300981c8018080051b01251c801a08229670002088034163920007a08150e30008cc8028080008b08002ab0300cd02300802c5901054c81da1fed58002a338c2c0040c2ee84000e080061f05d05880060800e350010e4802e08000b3221cd0808a080016100e9f4806008dda73000024801e0806d0f0002a0801208069710054e48048080265300066c817a0d5e280302220b5c00de080021d36cda8800a06f60c00120b59800062081fe4f0009c4806c,
  0x2053c800ae0280bc019e08011a50303008158082bb0002e0801c730da88c85a2035ed000360800db711ebac804208024430015408022b1cfe4001a01cc28002a23392c0028232c14002008001a500eb6c806a05c8500054af8078004454eea0004608000bf02163c80080593bc00220814e49001980800608002870864fc802c420ba40060080db7300062c8028084c1090001a480a44a2d0c00d6912ac80122083063100091c84de080010703871880d8080015d080037303991900ea08002a1300234801430428c004c1b3834001204e2d00038080034744e9c0801c1ea188009e02e87400b48bc874005208007cf9edfc080300800089100009501a5e1006e080022300ae4c802a0b5a30001608062830057fc8072080095f1531e080601f55a000320803235000a548046053b50006226766401aa08017a5003e4880067c3e340022,
  0x8122c90004548040093f11500000c8006083e7730000c0802608013272aff2c8028bee08400140802e2d0016048024333a6c00ca08000e90acda0805c080076d0287c8801e08da1eb00001c8052154ab80068080e875000c68805a0807aa1000d94813008005db012aa4809808d63ff00007481e4080010d1ef354800c02a42c00120803e05001110802a06462c00b61573f00088030ae0034208000ad0432fc8098080011904fea4800a08007372de2088044138ef000a008006cd13e6308008080013901090081c60800d79001df480c809702400281a9bec0056080d99f0002f8800c481f10004648519c00500803d7b0009bc80c407d91c002c40862c0292129120001ecf28bc000e0808c89000358804084ec280002024554009a08018550009308044019928000c6890b00078252700011e086e19b00012c800e80af08004e4c3b1c003a,
  0xa07fc001215fad00124917fe805760b2bb400a21416d80014080beb70017f080122fe9ac00520800ac1003858800e1e19f4000c08051350003ac80a203b990006a1d613c01fe2a9660003e45775c000a4c5270004e0944a2500000c801a180000b871640805a0807af501802c80f605b220000a1334f4004a08004e1138fb8804e055b5c005a0c1cb800520800a210089f48026080468d00e6d8802a0816e2b001fe480062cd50801126416dc001a08001f3027880805a080161b002b0c8018048a24001208061c700425880161e1c1400ae1b7410016a0800089080049d02685502fa69fff800060ce7ec00162d98d00066399024014c080153d003e0c82a613864001500b5760007e0252a400040801b8300606c8050080074f002ffc80100452c4001e08112000360ccda40074,
  0x8001f300e74c8004080127d0020ac803822421c000a0800e270368a0803c0a76b8003c0802383080a3080740800b2d0020988046080883700bab480ea08409b70002288020039c38000a19286400080802ddf00271480460805dc701336880425be0fc00562fcd08008e46ce84016e080a5a70006f082acae1db803980800407006d2880280495a8001a01fc6c002a0805beb00c8f0800408007eb0105d880060321540020080177b0026e48048080059500b83c801e785a10003008002698fc710801203cba4000a4a5128000e0802e2500518c80a6080269b0b4870803608016db00d8fc802c080015d02bf4c814221d15800cc2644500008378220000a127734002a08000c5086c58808608874e10000f48006a9ee20002802c0d000ba0800e1d015b1c80320802a8b051ec880040800151033510801a081950700008c807608006411e70b0803809a253d0000208096,
  0x4fbe7c006e085e4470000d080a60813a5700072c807408babe3000064800c0801e71001afc805a08003b91bbdb080dc082ae801ce08018670055ec808608011470011f0804608008c300708c801e0801ca5000af8806e2e3264000a02ab5801bc080009d03a1a0827218f3a40054085ba9900003480580d6bb400627caae000045e5288003808062db01643880420800e3b06a664803008010a5004a148058080008303f00c80021bbb30003012bc900004672c1800e4080055d04dbe080a24f6c2c004408019b500fbd482a002c864000608000b512bfd88016080230300b2bc8038080762100225480220806ff10010088012080cdd300648c816a080010f0893b0828c08001eb1eee38802cbb5dc000900802db500f3e0801672aeb4001e08287b9000738800e080058f07bab4811aa3220800160805e070009e4803c0a059c009e029d8801924ef4640084d49c440018,
  0x30433c000a08021d700e628800808007eb001c5880062e71bc007e134cf0001215fe54009048e2e401720801f010059b880c608020510c6ad4844008088d3005df480282c648401d0153f8c002819115400120801a5100bec8802a0f2694008009d0d3b000014805eb94a68001a08001c10ba02c805a0801b65014780805a01a5040054c9a184002e08001a5079338802a4d67cc00200803a1500061c800a07dd6000300803a5b01aac0808c0832c4b000158800c60287001301952700054080a7d7000f1881ce08034c90012b483f20cde08001e4b3e0c003a180e88002a9e637c00240833d490001a4802001affc002a0806139000e088006080043f006c34802a74d8d80148080006b0215e880360800101151c8c801a03d928003621e37400780254d400189ec59c007c080160f017c0480020801ff30088f08022,
  0x80006d08001bb042d2500480856c030000ec80240806efb0003448004080017b080025f018cb5000c07107c04640800a1f0046f480b80800a9fbb5b94803e080062f00bc08815a02f814005c080001d080013710fd85006480cd3c002a08004fd07e1b0804e08066f5019aac8006085af7f0002e8805c080d2e300019080180800ddb0a984080a00803865030a80801e08be24001e04f9080024100002b87c6c08014080003b080009d9cefc900286809e8000e809e24001c0800d0f1c9eb4800c4f173c00562d9f1000a8243da000220250d4003e08003f111326080060c8f3c00840800851107d6486c09701440040078e7c003c0df4f4002c08001b700c28480d6059e50003c883938003c1c7ee00156080110b026e1480249fd044000e08000353eac70801208010e701b6a48094088271d00003c808008008e102ed8c800a0440d0000e080335b00130c805805535c001208036cd0077408002,
  0x23a080004080db23004da0805a08003fd2f7864802a081352f0001988008080233500d8f8801c028050001401fdd800ac080062f00909080440378e800c0080023b08005a7010649001233331c000a08000f12f4bd0801808002b300eca0807e083e5eb00012c801402dd0c005208000e90111a88050080e3c50002488006038864001e08219eb000bb0804089aed0004e0910f4b00003c81b8b8d1ac01ec080036d00484c812c0801d950074d483540c15fdf000004804c7c158c002c138fd4007c93f93c003c080150b058a7c800626352000607ef720004e080534b0009b480208ee25c000c17eaec001008044db005f4c804208026cb016a888006080023306930c806e082ae8d0000a08142082f97500087c801e05eb6000260c5a94005408389c500036480a00835ff30005ac8150b0c994003e080047f01fd90803a08030710004ec801e7ef360000e08088eb0007848060,
  0x80014b02151c802406a134002a08006d9004dd0801808018b32263e080242f3e3800681b08380036080ae8f00047c8022080011b06efb880260807dfb0018748058080038f0f7e24800e0826ad3000b00802a04e3dc001808008e968936c80661aa1d0003006641000b4025ca8006a08025810b8e5480240800aa9005eec804e1e9750003c1d1648005c1dbf0000dc09094800aa097f8390000148090083e44d0000a4827608001e7bc0968827a080012508002810189b502dc03258c00300804a3900624c803202be68001014e39800120a2032d00000c80140b759c00c6080044f0980808034a429080006080ee7b00077480560800c73137ce080c6080083f5a7f9c8024080009d0f66a4802ebfbbf0001888e900000208355a3000104807008002390765cc802608008e112809082e808000495534008006080611b01861485e618b7a8005a0802db500111c801208019cf0009308014,
  0x67284002c3d294c001e080de5b0003b0805a023a34004e08001cd97d74080181d8510004005e3b000060224c40056bb2308006c080551b00188080d80804fa901e4f080182fa86000d6080156700e4248006080007f080015b026dd900140806d73010340802206a3bc0014080032901943c8052080006508000ad0392d101e807d7e000520800685786684800804c6ac05ca080118105c188800a0f6654013208001a51ba620800eccbffc0024100004f2b77bc8034080446f0030e48050a0e8740010347004000208000b508001e7049251003608001390c058c80be4c15980018080015d1464a8800c080480100df20804808145ed0012308044bc0f98000a20dbf400080812e7700016480180c59ec00eeb0f1a8003e3d8db40750080062b0d32bc829e0803fad00444080120802d07012e4c8038ad6c9c000a08000a708001f71c9db90006082f5070000e4801a0941ab10000288016,
  0x802a83002954800a080c293009b28800cc76cb000382122c0001808004a3020390804c068418002008053e90002a8808208009350543e48014080a54300c5bc80302b18f4008808000bf21efc480ae4ec2400020809f80001c0803fdd00efb8801e080a5a300018c810808025b10047ac80121d50380050080018507a1e8803408010930954f0806208011a5036e84803008018b305acc480660802d430060e08508080429102895080fe09b954007e080371b0141988084c39650005a08092f300097480280ebf14001e08020ef143d90803cc989e8004e080582b004e6c800e07826000062ac5cc002a080062b20d500809a2bdd3c003617baa0001e08018a718c21c806e080149f001058801e080e327003634807c0fceac01641bc08c002e081d747001b9080600800fd3012ed080080803ae5000da0804608054a90002dc81a408039790340a48414080003d0441b481680800b2900d8b480d8,
  0x8073810002e4819c313a7c008008002f5080040f00b285016c080026b075da48024080063d59b08c802608037070025c08010080103d01dbe080d8417d5000d20800a490983dc802c0800e2f0c5c6c804e812378000604675c00360800d030012a080520802033009abc801208001cd023568800c08001250112808008080ebb1000fb0807041d690002408018eb000ac880d20803d03000e4c807a080094d0029f080de080db250001dc801009f0240032ae623003ca080035f00c9cc811c03f4f400b20800b15450cc0827c080293f035a1880b607fb5c00120801e95008e18806408090410046b0800602d264001e0800427039b28806808001b11b3e08802a0e9e94003a0800119597870800608022ed0031bc80600801c27006c8480140816a5900017c80181cd7a400760846c9f000300808008000bf0800265132401006c1942d8005a0800617bf778483d02399c400444d546c02ec0289ec006e6435e8001e,
  0xe21a800c608033a3000af483160802345001d408002020fbc000a3c2f58003008006c50297d88060080401b009108804a02c3ec004c080c917000c3c80183c893401580255f4001e7cff4000420801337002dc48028080040927348c800e032ad001360802b6d08b35c80c8a3d30c00420249100010c650d00068081a7f1000920800c0800a750220d8803408001910c0720802606b2240082080006d080008909de91005408006a30748688204080021d00b2208198080296901e1b0827c08001f705113881f210c43400126139b0002601a56c00180dd15c003408017c900645c80360800b57017e20803e0fbc0c004602a468002c16db000012082d1970000a4804e5a1cc0003c1dfd0800120802d3b00191c800a065cd000ea10578c00a20acae8006808542f3000068805a08049d3003db4801e3faaa8004208043b5038c2483a8,
  0x8151cd0000cc800208004ff6937908028080026508184080140686d8018a375aa400662bb7680122080121d053a5c80dc0800c0b4620e48066862350018208004fd02a5248066245720023208021d70041ac801a080005308000a7059f49001608089ff00029480b407d424019a0800373033f40802a081e43100055c801e0a2df2f00001080a619185c001ac23690004608021a102472c803205c14002c2251bec01160806265000d108004080118d00424880b6088d02500001c806c080016700dcc48082080149f000fc08084080a3d50002e8801808020c5002b38812808126ef0011c88028737b38001a080026b7ff0e48022080164501485080140800301b19d48803c087e5870000b0804601bccc0036080004f08000c108c26900680829ef100012880280811f63001368802a0805705012fcc8030080dc49000c84807a08199450002f081b60ba8cc018410aa54001408028d501a64481c6080050b0e90888030029c580008,
  0x803aa503935c8004294b64003008090b9005424802c13ee8c0028080004316b30c80142ffd7c00540271cc002a08002bd046f00804e4a795c001e4575c800220801b83004d7c80a223ef20002c12084800ea761374006a08041590016e082784722500034096f83d000018801e31ac94000c08379f30001bc803208000e509ab10809008069c50202f080040329e80056080010120626c8052089e6802480a8ce801f81523380022905154000c0801d5d04701c800e01dfe0008e6a4d8400300a4cf0b00000c8072646d4001227103e40030080258100328c8028080057701c32c804a080075500afe8807808098c3005548801209ef7400d20ca28003121b4e1c0036150d30000a23622c00020809ef5000ce8804cd848c0000e08006d300deec807608018d902e488800ca276e0005a080e071000bdc806c,
  0x81833b001804801c082b001000a1480780802831004a4c8062d73aa00016499b0c00120800aa900183080f26c51ec078c246154000c100b4c0028080136700321c80600800665042234800e0802353002290801c23bb78000c0bac00007e0804f75011b5c8012080028d03cf60803c080240b03e3b880ae17a33c001406119c0042184e200060608ea0007c080015dab8c58800607566c000e1df780002e0800829003024807406cfac00940801ebb00159c805c454b4c0082080062301cf98803208005f30028dc803a080485b049080801e0800083b3bd4c80060800d1f0050588024080b201004830801208024d9001b0c801808002d70be89c801a080023905358880821b69240024073f7400549a6a7c026408000c501a00480ae0800d2b6a2270820691f36c04d806bf7c0006083336b000048801e080dcd500024c800209fad800661e9c140024,
  0x80187f0009c0803ccb3c28006608031db00048c80263a393000280202200038080018503fb5080667c2fa407122dd98000a403ff08005e2389a400245dbae4005a478c800024027df80014080007f08001190216b10052360834003e03a81000100800025080002b220a110030a2b550000208022ed03607480f437dc94008c02969c0042060ba8005e0800d8b01b1a48008080074555a95480340800259021684800e0804a8901c738802e080287501cf2c802608005030049108012068ca40028124ecc007a0802803000da8808a0800a8163c2fc80ac0817ae9000594838a08002ab023bc881b20ca4e7700000480c60801871000de881080800bc30053688058080580f011448809227646c0034099624000801f82c005e080006b06b40080740802b6d00b378803c901ca000540800b650c0218804c085d8b1000120800c085790d00007880086483880036,
  0x80463d0135b8800417f22000cc0800b11002988801e08000170cdbe480380808131000cec8036043cf0016601f98c01ec080002b085a6483d4042d94002e08001a501df2880029e4c4c005202ee60001a08023830294948042080151f064c2880120a7744000a0802bf304e210806608005930c783c80080800a57005e84811e0a07b80002127fdc00460802e0300ff78803233494c005a08001f70800223050231000a08002e7017124803019bd5c0032086493f000038809608003fd057fdc80720564e8000647893c000685f090002206231c00a2089a59d0000788158563b4802b808015910014c8810e01a0a4024c0806ddb0045bc81142de4f40036081a797001f00802e080326b005afc806c384024003003690c003008029f30b178c80540828b4000608033250412688018afaa18003c081d41f00009080560822e8300010c800c08344dd00017c8016,
  0x9eec84000a09d0819000018800208185e1001324800a08002519478208066577e24008a0800137012c00805408004550195488270080178d198288806010273800500800133080021d01bcb900a6080028100e22c815e0840a4b00019080122d62b400100802135010b54801408013d50049548024080159701642c80480801d870029bc80d208008a500ef68800c0982f57000010801e18e81c007634e1380002080063d002bdc806008001074058bc8040097b3c00d2080038b047a00801208015d7002ebc80c008079ab00203484c208008694b4848810e02250c01dc082ba7700061c805a080121d001330801808001af08ca20801c080017b08003a90117d900201dad48003a0801aab006a2c80840814ae900054c81281ce7cc0006080100330f3108018042aa00052080268308640c8020080fdf30027a4803a5558e8005a37fbcc0030456d44001a080742d000700800608006474f1474809a08000d308005c90215410060080026b08002ef00a501002c,
  0x80d415001378803c65276000fa9537e400ba08002510d8cd880300800e9b00ae48818e080033508003cb01000503880e811c029008006c5009efc80180847a5b0000d480042c8884002a080003d08000677e4141005408002650800329032359006c2a18c0002608016d30083a4800c6fdd54002a0800481012a28803a080399b00041480d4066014001e768d30000a03027c0036080008908000e30203d1005a08217f900006c805c761f74012a1e38d0017c080c9eb0065f880220805ad3000954802407d634002009b5b400125f97580064081bae5000240806e05f3ec00180805bf30019ac80160801271034098801e01fbfc001a0803a4b001f18800a13e96c00b6bb8b080034d18a10016808000292ba3a080b04000002c1c820c252641b24005402f47400060801f0d0009c88012080dcc700025480a20a0840005808006173be0b08150baaad002de6c31340114,
  0xa215750000108022080664d0003cc802008020ff044434800a080313904c5a8804e08019a3008d3c805a09bd1f3000018800208001850d8d0c8208080205100aefc80cc08cb323000024804a0844a9b000038802808001150800125013e79001e080102b1b423c80140b39bc00c0026a7401680802a650028fc84501a89240022080016701fb6080600806f4d0002a08006080baf10011ac804e08009233b15e880120803d7b0577ec802a080018d00f9008224081d869000c5880120856bf900004480cc0812ce500061c807e06560000220876b31000024803c080030503bb2c8012080010f158a608014b6a418001c0805d31016ec0802c0814863000fb8804e6a3c040058479484001e0803fcd02cfa080cc08072a30125b880120802beb03a854801e32ef38000c857a3000140800455507578801609ef640018023b8c00368db9a0006e08000df080042d02fa15006408000e506db9c8096a34730008a250d64012e080867d0009208024,
  0x801b91004074800e080017b134c9880a6280b5401b008004c1018774800c08001b7030eac80080802cef07b67c802e0800e5906ebf88048686a780030206f580038039f880006177604007209b288006a32e25400e031d914029e11a2b801f42d8bd00028031aa0002407dd48000808000c104d888800c08020a1002350805a7f970c02aa08003ad00c978802a0d8174001e080269b095d788062576a6c0028080029502c7b4808c0808ecf00bb248034072f540026081ea450004e8803c04ce80003c0804fcf017b18807608002e300c6fc808a03ef880032080d3a5001154805408797c004e08000ef34f4e0807647235c005405fcdc003220e6d8002403a76000fa67112402de28d2300132a0711c00520800aa90d36f88002080cf9d0003048024081c2c7000124802406ba34002808cc5b300006c804a,
  0x800493014f408036762c840030020cc4003e08003f13c5fa8800c0e612000540800599549f08805a0484c400224c3d40001e03cf8400122927a0012208003f51d5de481020800d85305ee883225ff94c01f4080089f002b0c80660c4ba002ce8a1d1c003e080160900708880162200d4001e080011902e0208036150444001a08053f301be00801e0801d630035ec8042080146b04394080705ee5a0000613b14400984aaf4c000409c564005a1608180054080007f07f5c08018343ef00014146a080010080010708004e101f4b901dc0801d75014cf081da0a89d401eabb35180036080296900a764802608cc300012080358d0349b4802e08860e9000150820c03d498002a080003d08005a704444500d608006170422b8822a04f6f400180802aeb00b344800607c5b8000408000df013b6080304aa9c000120805c3300de54800c,
  0x301e0004a0cf50c002e355b3005961ee8b400f0048efc000a02775000145d3778005e5ef89c000c080085f06c2dc80360802e7f0015d880360800373218f9480060803afd011a90801a4398c40052080049d3496c8806006f37800844dfc100020080bb3d0041b080a264fae40022080007f172d888084080177b0030c08002080da1d000e8c804608000959a2ed0800c047b380024080011901e69080140802be70092188046080913300021c802c2ac764001c080042d00b22c809602dae0002a0804505004a34803008002818b0be4801e130c500038158a8000460801c2b058be4866e0800dc751a058812a080025901dbbc804408020ef06b7ec80302be7fc002eb32c800096080116928ba74801aa5da2000160804483026a5480320924c1b00001080941da58800500898375000028802a080268f0568b480486e1d6400fa03c0900018,
  0x29f1e40026100d98001678d49400300a0d62900000c8084081682b001b6c80e00cf614005e1b3948010806a63801920800959003564835c304ce4001c080008b0429cc802408005d116494c804a026b18020e080787900027c808c1a045c00a2081037f000fa080840801e1308a8f8800c0803d3f01ce4080240800871a4f7b8804e03270400341e1374000241153000340947e8001213d8740012080089b4a31c0803004b060006008185ff0004e0815e37c48c01960800ae5166bd88134044ff0001608002771387748008049d0c0090563c6c0012092630009a0800a6761f50c800e080399b00250081082568b0014a21b74400d203e3680078080a8e50013b8802a08014590f13cc806a080468101ffe0800c02722800660800e8f517fbc8012080109101999880300808e01000f78805a0801ee300486c800c08006c5002dcc8066,
  0x8001b7042c9c80f6080069d1ef780803c08000430d5a98801e0d62cc0014a629440028080051b07b714803e080d7b3007e88802a0800277011bdc80280800049080006505d93d0006080675100a398807a0800e9b0094cc815a22458001c4080005319a66880ea72d93c002ea110a8001293fa8c003c08002099801b480480a6a7c00d2320c58010e0800b29017dcc80480800137080016700d4c500326de268001208000350a742c80546de57400420802db504e778803608f1f40022036af8032c0802c87005c30825c094a52700001880060800c9d1ae8848030993174001a080fd85001a08805a03de4c005e0cbb080060107088000e0801b550009f4805a34d288000a0808995000f9c8038080ebdf0005e48036082959d0004288132076ae4010e07731800240804121008980806c08068d7002f4880a01f38480032080006708002b305365d00b4cf5554000a2f8788002a,
  0x268740008027e240042080024101cc70800c085bc9f000028805e0800e6b0fd40480960923f3d000030800622086c0044080c7bd00016c80180c298c00240807105002f9c80181d03fc001c08024cd11d294802a2dcd380050080351705dde8807008000491560d8828e0806f7d0003b4805c28f654001806a5bc007207712000702a1d4003d40204b80036088458d000074801208001753c83a8801c02067000200800bb7269cf0800c080a987000a1880e40886cc90001308120080d6e1000f5080361f035400b4128e6c005e0800955003d20802408067850194e8801208006d90049148030483f3c00900805cdd006e94802628ce58015418e58001e2080123714b5d480760862f330000308024149ef8010e48075c00aadaee08007c27e82002300800bfb00bfc080f629ab5c017201b39000140801229017708802408002d7237980800a,
  0x80a2070001ac802208003130240788032172ed4007e0800e17028f8880100802e010007988014080448f0005e080100801bef044e80800c0824ffd0001c8800608067130009b4807a081e62b00011880180800943006328801c080079f0354008074250e88025008030370028c8800208001b708006830137bd002e080080513db38804a0d363400660800d79165d4881f0081a579000f7880fc080017f08002410bbaa101c4081772b00026881480803235005ce88182081645d001c54801008018130ca37480260805b19007e988048212278005e059d54002cc864ac002a08015b50b6e60800608de043000014800a0800059080009506aa410014083790d0001b8801c08184a9000de08036080c9cb000234805a08003775ccf40805617f20400708de7e40020080832900041c80d00800a130263f4826a080008908e9808560033dc000a829c8d000600b93b000284af5e0000208021b50267dc803a083391f0002e8801408005d1071e4080241cc288000a,
  0x800ef9105a5c8128afd38c0618050aac002208202c3000198800208004cd004d8480780221ec00360806695014d6880340800161080017b00c4e100266466b4009c17dc8c00f681a790000408013eb006528800608000e90499bc800c08009430029ac80ba0806dcf0139508018080a9390002a0800605324400243e195400620800fef031658805264d52c004e026b0800243a5300002a0803109005a3c8014054c7c001808000fb00fc7c802e0a6248006608001330236dc8024584fdc000614f1d8007e02fbd4004808012b336677481a4082395f00017481b808655850000348088082ad7900005480fe0800ffd0091d8810c080a69300591080440a63280060093823f00003880120d6c6c0094031b3c02fc080259d000b9c800608005c9080067f002e190172ab336c003601ce4800120802d650112bc8042080013d011a60801a0801b410df0248082027738000e,
  0x3157c00048081aad3000f508066080a2c5001624808a1b84b0004e08016a9007cfc84bc080022d0c281c8052080aa81004b48801a080d1d7000c5c802a06f6d000540800e8f02381880e201aff4000e0801cb50feca8807c08004c145d05080847db518000c08033a1057c90806c08072fd00f6188002080c39d0004fc80bec17da800240800359392eb0802a0800b5102f6ac803008000970a70ac8092080c2cf0090b88210080009511b5b880160fc1bc004208029650333d8807852a9b8015802d45804fc3efdf0002a0802a73026c4c808408007ed26865c805408016691878fc800c080059f0074f48018080392306d38c801a083fb87000050807808001bb08caa0803a85a2a40002080030502a0f880360804e95000bb48036080035f005b10801620781c004e08129d9003528801e096177f00000c807a0801fe1013a3880c622064c005e08017c9001bf080140a0eb800420801a3f005a7c80100800e1700414c806c,
  0x80015b1c886082ee01d27c030c7969f4013e08001bb08001eb04eeb10018080955f0006808046179b74002409fb8a700000c80060801357107be0801e0800d2b0560ac8014083356500010c80880800b2334ee648030080151100180c80b60800a9f008f2080220454440006a589d0006c08005db00f28880189ae97800560b99d13000004805e08248d50002a080060800a57001ecc8018080051b12fe34800c21c1d4001808004a9739f448128d81f5400060802c59056540811a02376400c00852ed900019c800a08005a70bcce88024933ff0015602dc84025e080a43b0002e8829404da60000c0800c1114980880080800fb3001328807e08007451655148010080028700d14c80a2069eb80110080e449000418801c080070901f5c080300800061080008b027421003e0cb0cf50000048034087b8e3000024800e08a132f00002080c008002e70069a08012227b040040080004308001f3065b2d0026083c49d0005f0818a0800e7500afec800e,
  0x7bcb10006201d72c01ae0800061418e30810e3cddf400509ae37c001e047b580012080be7f0002b48072398ad00046080135d0336fc809801caa400182e74ac00280816c43000684805a0800a850053a0808408008f92f686880ea041acc001417575400be0808c9f00e820810e080158f1a466c804e4bd5a8001a8c8d24007853da9c014a6634f002be15ae640046080079f2e99388086080f3d1003fc48030080690b000454803c08000290e7cdc802e080002b88ca28802a080832100bcac80200800c7702840c811e3fe1d80042085a3ef0000cc8014080118d00d40c803a0800d850534d881100f81e801900308580012080121f0081548024080c85300420c8006019b0001400800859008a8080e254ed54006c0807295011e74800c084864005c0bf40400580802ce90995ac80269974480016a72bb4002c084a32300007c80ba,
  0x20caf0001e40d0ac00f6408108002c02e3d0000c087c1cf0000888024081ec73000410804608038cf004164802616ee48000c080062f149380805442f7a8001e048464004e08041b7000d00801008004277d42a08002080109300143c80960806607000910803a36a80c000c080355102162480a8599c4c002c26af8c012c36db7c02a001a65401c001ba14007a08001f70075b0811864044000d808000590863d0807808000a7080031301e5a1003e0805cd70058dc80120800ae728dc0080225438ac00240800655003b4c800e54240800060800a5701d074803491e24c000808007610065a48022183750003c0ca9c80018332bf8002a04250400360212b8002408000650e42a0805008001c1010f40816c08001e700853881a408018c10066608014397168004c2e0fe0005a02c22c00a401bfac0006032c080034,
  0xbe5cc800240220d000640800059080049302cdd9002a0800e5d0014648048a7f67c005004f0cc00240276ec00340802333001be4806e137248003a08013d90066b4802c07ac6c0010080e1d1000dec80060800757b6202080180434d000a2021534002004dc4400e2080051100b7a8843408136db00094081c801d8d0001c08006838ae1d8806008003b9014b98807808018d7028db8804208006fd04743c802c0484940024081884100053c801c5e746c004273b198000e08016f7004064802a6eef88002208092f30026f4801a08064f7011080800a0800cf15e0e84809009975c9000024809208194950001b880120248a400b408001d30800577012ae50034080d55f000ec480d40804f3f000a7c80940820e15000384806608000c108002510741d9001e0ffe64007e0809e2d000660800c25a50800a8070ea800920823edb0000f4825608011c50011e883ae1a846400ec080100f005dac8052,
  0x2363c007e08003e5d4cd80800a080004308002950390e506ba60ade800240808fb700315080020c5044003004aee4002201e138002421b940000e0807d030009a48064d395e400660807d390059708006436ee4002008004eb6106f4807e080009508007b50256b900640800a130a1d00801808005c908006d90027f10044036718005a81356c0058080019109573c814614a54800a8080201d00140880069f64b4008e080164503dfe08002080f3af000394803008004090670ac80580800283005dcc80427164d8002c3b177000188a07c0001e0800e59001ccc80661aeb980010080139f00f9d88002080a2a9002f3c80580802507001a7c80180800be9007be480440800a7f8e2e2c80305bf0cc007608009fdc070e0801a679dbc046608165b50005a081f432ade8001606c21c003859c4a4001608003d1491010803e215774004e080010d01f0b8808a085ca6b0000a48126,
  0x8000134248a88038097a98001008001b101cb48801208005cb037c8c803c08077d50063e480500809887000224804c08075d10028a48006080346900394880ce2b325c000c0ebd2c001c08007bb0c6da4800e080026b03a3f080403d425000141795e800060857d4900002c80b20806139004398803c080030108b140804401cef800a2297904008208020690bb47081280805f990266e0813614d9cc016e3408d8023005a1d801960800dc70a026c801808000c101f5e4811c08071cb0002b4804c08004e100339c802405c274000808f048700001c80ae080fc0100185880520e0fac002608005171c512880300805d3100fcf8804e0807de9004c3c80460802af1001ce08056080c385000164801c08028310397d4801a0800ce523edc880540800c951422a080128e9e8c00168a63900012080107300ad3480180806c830005f480607832dc00500800a8b4c8b3c80960800e27010a908166081b47300183c8074,
  0x26cdc039008030a3003abc8050754afc008208001eb007d588048019728001e01ad0c001e05ae700018080016104da00806e08042910037e4801e03edb8001e080ab110013fc802a0817249000208800c0b74c0000c08003550079d8806008018c7003db8800c080045d04ddd08016080083f09302480ce0807e290042b880b21136dc0416080b5bb004138803c0800d0309778080100e7ae000020218b4007005e854000e1688e00010080011b014f40803c2cad6800260800cf7022c0c80f0083da4008e0800d550040808078044d30002c2052c8004203042400f60c0008007c08003e501d13080060abb94002c78721c001c080009708a9b4806016728c0054083220700015c803208058bd0021c8802a0657c40094080245f01a8a4801408009ad021b8481d808001910fd89c823a08b177300006083801d70e0001608000bf016b248096,
  0x80aa17004d48810620a6fc0206d33400005e06636c0032080013302926080240800f9548b9d880100800713002bf880300800b15005f5880380800ae705aae8806aa5a3ec003023f5ec00921637500024d746b800f654c6bc002a080a3b7000ab8804608002b300dc2c80669e4bd00024080a0b7007c38805c0811213002090806c080017f09738880c0081ddeb0000b8808a27ce14008462e4240210068ccc0040038274003c08021410282fc80420802c4100b9a0806c08000591985288042080038f71e5fc802c08002f90401d480520789d8007208686150000fc816413045c01f803964c01d20800a393beae8800e080025902473c80b2abe71800206e6398003c080fbe90004d0807605988c002401bbf4005402192400420813b6b001bf0802401a418001a205544005e047c58001a08a46c005e08028d9000be88006,
  0x83d54300011c8066da928800d00a399800021e63c4008a22cfc000220cda040008080e7f100508c802a080daf50003c8801e0829d070003c4801c09171c005c3c5e940006089d1ff00002080180804bbf0150b0800c08010800640800a3138a2d0804a06e14c00dc080132d000bac80600801e070c731480420efc4001b80800dfd0011308168080017500a00081f809fceb300001081900808d290034b08060080018525c83080620800ad90017b4828e08001250155b08034082c9470002e8801e06f8dc0014083e1e500005c803008014b100385c80640bcea4000c08085eb0017048042080079d150cc080140811f8d004178800c4b5680003a080353b0007bc805a0800295047748800c083d8250000c0801e0535ec0006080fabb0005b880684fc8980024080026b10e160808e08002571d95d4801408014a118df1c835e08039bb0052e0802a046f5c001a180001f09990880223f197400fe,
  0x807187001290803e080093566970c80480ed67c004608211bd0000a880120804b49003da482c408020a1000aa48132032cb8007808016d301504880082c3d8800122f37bc000c0cdfcc005a6fb99800a60ed9b402b408008e100193c815408018d719d214801e4f97a000188d387000680800209016d608024023f6801028c1d7c007e263a28000a080240500078c81446184a40026081959d00091080660801f4b00188c803a0800dff04dc1080aa08002590184fc80c008c072b00007480d2080092f673a98801608502b500015c8026080011b0757c080d808a2300006080071f01945480466521e800063d269c00c601bae003180801fd30a4970833608001070800335028e55011a0807eeb0008d0802c45a6480024360a30003c166cd800281d8e48006008002f500bb08807a039a4c003c080f0cb0028cc80120802c390022d880840a6c100006,
  0xba2f38002e0cea54001e080019902247080080802735008180809a080289f0032348096080082901026082880800db705f91081da6c8994002c081b1cd0005cc800c080013d0433dc801208bc3c5000068804609382cf00000c80380803139001fdc801c1ac40c001e0e96280092193e4c00100800e570dc98c800e2407d8009c08006650032c0804202e39c0040080010d00d1dc8056080157d01c1b080d20cedc4013e16ce50000c6ad7680058035a78003604899c0146080113900125085e00801609001cb080320804adb003ca4800a080011b0444788042859794002a083a0a90001e0803003b7c0004205f22c001a039968000c0805903000650803c0842661000508801008011590a44d8806608005fb1de7dc805001f4b4001cc9cccc0050080cb59008374803c0800a75001afc801008011d1006c3c801a0856ac10002f880b4100002f158ce080705b8c0000d8,
  0x800c5b00eb008034080022300fdf8803c0801d890092a0802408094e10004f8800c18000055e0d40801823dbd000184f49a0000e6002e400485a68e4000a08011c5067da08050080055d0286008022080025f264f24807e08000c11fb540804a85e41c00660800e212ea0e0802201ade400120bb6f800840c8a900132080c15b00012c80fe08ef0750000108010083844700069080361acc34000608333c10007f88018123fd800b40800b1b8045a0804ebcc13c00123df4a000da1d461c00d203b1b8005426d1a002740829acd000078815c080003508000a70c0f01001e080321d00e88c800e3d7ac80010233568001815d0080012080045d0035ac804485a66c00be0801d750050708002082d8d500017c8048092a95b00001c807e0800161080086900c861003c080010d080014b04ff49002a080374f000d84801e080015d08ba3880e890fb8801b808031f70022a880a608008e105976c8272,
  0x830cfc03ae187f88038a844384000606ef1800180364a800041255b0005a0800ae50032f48066080027713d610801201c9ec005602b1c0000408024b5010cf88032080501b00088c801601b978001e08009eb002a548060034e54006e08bcde90000508018080051700376080040800d87001368805c08007f70047e080fa08002870800397006cfd01da08005e7c58c98828a01d6bc000601b2d80048080077300eea8804c080065305fa90802001c7f000e8099ae0002408027d10b16d8802a085f6410000b480720b3520006202681c009c080005902fd5c80a208105e300032082ee08000b306719c80400800071080013d0f00250008841c34002a0801633021ce080d008118610006c080060800335004ecc80780800c8300e70c801408001af00b4448034080333508bca4804aa6a2a003f0027ac000242b3258001808014451ed6e880c4080009702d9c0800c0485580014,
  0x80062309edd0801c12a518001e49be94006208003ad0078c8803013b998000608041bf0009348120534524001208f2b19000028803a09e126700000c80360801b3b0028f880080800eb7007058803468085000080800347080035900f0a10034739e780002bf8864001008027ef007134800e0808e8d001d18804246d2dc0016021708011a0800abd199cbc80420800fd1008f7082f0549eb000b406b5b8000a12b5bc004e08000a7026598804a0807703003094806c3d3c9c033c084901500006481d808b66630000248002080312100310080040800a57065118806e3f865c001808052b10112048064080107b000e1c8066080510700e028802c0808df700e2008004080685d019d58802a0800b5d09e43c800e8e19c80010080040f012528809008a976b000018804a2f1224002806b2a4004208082b5015d20801e080089b0023f4801a0800de500f490805a080207701be8480949f5f6401e8,
  0x274c400060804229000b80801001a4600042080015b0f632480620801d2307757880ca08001cd17e314805a08017ff003570812c08001d31c04588008022ca8006a2e17fc00a4082e68d000074802442605c002208006470bf640801a1cc454009a080042d0040f8800e08006f7006db480280800a9975dcec80067e6720002408016e50025c8804ab368b400180807d9f00052c813608003fb0039188404047360000c080043f00800880522fba1c00420801d0902ca608014081b353000b68802a09bd1c00c008001eb0107ec80060806dc1000d48805e080067f02118c80180803cdf000414806e080443f0350308040367050005cd85618005a0801ca3000ebc811208002e329afc080e6084ef05000034808e0802051000e88805a0ecd9c001e065ec8003c08009d916fad0800e080042500ea7c80243a6bdc00642d47040036080ae6700337881d6262d740154080088300df2c837a,
  0x8052ff013994807c0a77e400744101c40108086bb9f000214800420d8c400480854f4d0000e48006cb0bb0003c36e1d800361eae540026080385f048520801e054904005211dfc0003020bc200008080444b0005508016aae6ec008a080035b366870800c08003050401b88026080155f01d614809608006bb00280080e808000a708000ad07e691003c08c1247000018800608004fd32040c801e095efa700003080686cb4e0010c08002e30070f8823408928f700006082222f376c01a60831a4b0000d080120807faf00058c80340800773004eb4805c3e98e400cc08023f90b691480fa558e40003e0803071010964802808063f500df5c802a383b2000440803ffd0039f880229019a400320804a570011f0810c8a19f8000c13e9c00014085491d00012880062e7a34008e08000f11be2b080aa0801ad701b4dc82803454ec040e086880003e080027700649c803c,
  0x819c2d000154801e0282f8000408000f10ce970801401d5580028080a09d00dfc88056080006704e64c801808006f106c4ac803c080b047000164800402a30c000c0fc06c00bc83ac4c00840e00740018081be8700025c80040800eb900539480720b0f88008c08001a3021df0802a0802cad003104824a080006b0318a882f60ba53fd00000482da02806800ae08152ef00023480de080296f000630802c030f68002e080080f02b44c80429ffdf80002080708d000754800a0ef940002008d880002e081a33b0022ec807a08002a5071810800604714c00840801dc5062aac801e08020ab0015e0805a0800b89015d24800408005db002fac808c08fd9eb00002c8010080005911b5fc80440805d79004924801801cfb4000c08000a30800827018eb5001c03ea84000c17e02c006e0808d0d000d9080f0100006109c430802e08011e7039fe487a60801763000da8801608edd3f00003c8012071628001a,
  0xabd910001248380c00900800829263e0c80640800139080023b06f63d002c51eca4008408030a9009f7481c608476dd0002288024081dcf30000f0801808013370048008050145ae0002e08021dd0c696c802a080098f198030801408a21fd000068808e080149f0696e483a20807b5f0004c882f4080035f05c1c08110080332f039be08006080137b0331fc8006089488004008007510539b88048081dc5f00007880146dd530001608000e901418480080800dc9003a84801c080045d0ac494804ad8ccb8003008008bf6d7f1880160800e57028a34803e0802849000a408076084bb6f000114800c0802f4b002cf4803081dd040006032b50003844396000f0080002f09df00803c1d8108007ca643d000180815a000d401c9d800b8061f9805720827a9900025482a405fc04005408009a30fc6e4809e0800c6d007be8803008009ef02c1f8804c12c2400038767b90000a02afe40014,
  0x10f7cc01d2079c20017c142fa8005e44d54c003009483c002008006530eb6e480ea6c56c800240802f0b0251b0805e0ed144002a08002e708004270097e1001e158cf400020800a99035c208058100020b08d090803608019330029dc803234366000ee852b64008c08019c700ca24804e1e16d00160080033b005430806e08025ab000d6c80068501780070082be6d00070880120ac73400de0f91c8054608009078fbefc801e647b2000260805f09014164809a0248a000b00800b5701c240800408000fb45361880260809b2f00017c805a080e7fb005168803614aa9400060544c00004138498000e08007f70e81b480d80801e71014c84805e0f47d0010a0805cc900aaec817808137e1003bc480500fb02c004e2444300010290250001a080016100b1bc800c4e3b5c000c1652fc003008006fd4a60cc80a208027af0299d8806c,
  0xb6d2a4003408002ab10e4bc8080083f92f000134801208004930059d8806c0462a0003c080cfc500024881180804d330041e880c008006df00c828809012fbe8006e08000e504daec808a5da34801060801c450139a4809004521c00ec97f3dc00940b9cf400780801fe715fc54801e082029f0009f0807408006fd0216b8817401fb8003a208297a100010480522b42f800480801d5d00fee8800608015f70b2a34800e080246701c5a080720296ec003c4edbdc0046281aa800ec0806d930012a080360802681010e7c8034085d25900012c80da0800c0b00162880b8080011987c1f880ce08047c3011e94814e080279d00fab0803ca20c18008abb991400540802b6900d89c8018080032908009250058a5001a08002f500f8a8804c0802c2f005dc0800869a9f000ba080118301624480545c0e0c00040a812c0032080157f25c708801e080034703863c803c0800eb9609fbc804c080006522c68c82cc,
  0x9672400b80892fff00005481e219046801c01673e801320834b1900006c805c22f09c001608000833b8e30800808001a501d4208022080011b0389ac80060802ddf002a30803248100c005e0709b000500801181000fb080cc080064900cef88096049ef40040081f5af00051c80a808236e100021c81f2080038b010128810408053e901e1d0808e08000ef0b2b9c80b6080599f0003b8800c080062f0672d080540805117003b78800401cbc0002a08029ab01a88c806ea6bf50001c01e1080002310fcc002807eccc0026129c08017e08019cf00621c8012b5bd9802d80801ff3004e98800c07a1d0002a08024cd0088c4801e0800f43008e4080f64944f4001608346ff0006d880261cce4c001c0804dc9037614803c08014990c6ce481ce0802cad034350811c272b1801c008009a900f288815608005cf141e3480f80c0f2fd000004801008018770489e4800208002a5033dd8802a,
  0x90cbb8052ed36ddc0014080038f47b97c803c065aa40012080023b08005270102c900640428d0000c080025700b478808a9083ac000c08000c5230f64802008002690a725480282c0e8c00080810c4b00035c801608035810510c0801a0801b0500773c801e0e74d0003c0800a7f002638806008016b5181378800408daa9100003081a00801e3d000b3080360800281016e4c803608013bb0030088082082bc790004a48344020b0403482dec8c01e0080020b08002f9040fad0016030570001208024df0e2f5c804a08154b7001b98804608005fb0d4754800815c94400160800815004ef0802a617424001a0809737008318802a05b7240010080013904920c8020080e39f0029cc801e080552b0009888028084764b000078803c08002330c7bf0805a1f87a4002acf36d800124a615400c60803cb501bb8880aa08026b3009b6c80900580e4008e6f6078007875fa9802600823a1d000c888006,
  0x8001f70439608030223580009aa177bc001e08002a1008910804a16ca5c000614d7d0006a0323ac000e07b380000a03009c00da095338005a06583c003008024170262b4812c08fa85b000014802a089981500005880280817a7d000be88044d60420022e080ace7001e3480220800d0f8cfe80852a080d8110001b4803c080080f107b948010d5e2ec001e7a7c18006c0800dff08a78080fc080546100520880120ab06d500000c801804782c007e0819f4300049880201d41d8002a0869a1500004480640b76540096043dd00056af816c000c1b0d3c008e166470000644b11c004803285c00542270c400560800dab01b9e0803a036c84009c23fe4400380805f57005bcc800c61780400ba1f8ef800a208b8d7500008c8136024a6800200802419005318807008316c900004880f6080092b3dc9448162,
  0x80084101b2b4809a77b470002a0832f590005f48032307448005408004497dea508066081544300323c809018dbf403463153480008080a1c5001a6880040805deb000420800e03edf40024d07714002e08009590961e0809008097c300024080fe0816e830008b4810609e2c8007a080376100852480160804cf30037388054983d3000500218300028091b00005408035d5022bd882245fb810001e7daba4001608000c501b5e8816e487fbc0056080ec7b001120804203de1400046c7b0c00240865b430000b4806208004e10ceaf880cc0805f35000f7080100802bfd0023d083fc0bbde8002a082b24900012c80320803e11036e2080225d9f84000e4ca8c000060801b4f0469b4801e17c37800060804243009e84806c0802395005f4480067e5f3800b408022730008e0806c080946d0002688042080bac10014cc800408001c904aea4801a2036780054,
  0x8ec6510000208028addff000240802029002388802c061870000a080406d00f4a480360b50b0009c08030590016c8809810cb880028060798001408009490055f0836a0802fd100269480140819f510002d484ea01e300009201f294003c01a3cc002a08000b30d2d70804848d580001002dc60000208003051019548058237da40054080ed2f00372c8024040d34000208022b703545880348b59f0001a0853c150000bc800a08033a1009c7880320805d05003fc4800a08002ef041010805c0814e2d0005c8800c2311c0005203e5d400300f78fc00080800c112d0794804608001910306608002080007f04634c802e8286c00032081559300277c801839626c00108696f40002156238002a08000a343024480a60802a9d021be880b4080153701530080201165c000ca0a5b53300000c8096354c0001d6080263b00380c815a083dc37000060806e,
  0x800191080041b00aa9d000623e62800840803ff100ec808024027908068a082b9f9000be4800a0801615003870806e0fd36c005808007550024cc8018093c5fb00000c801e0be308002c100016f106840800c080033d0142a8803a96d74c000c502a94000e08b900003a0800e71058464809c050de400240838aeb00045c80600bb7c400300809cbf00a1dc81402d23cc001e1815d000160801ead0e2af480720801ca300a0e08024080a34900bdd880261c1d5c00422a78b80060296288006c04c3f0004c0801a51001d288258080fa21000a08836e10000530edab4813e159230000408051a10370688074080350901162080160800b47022764808407695c003808e3b99000014806c01e91c009a0215d0000c053ce800560364ac0028053124007a08005db0457e880100800d3f009be88090032838009208028bb001c6c80ba098b0e90000108018,
  0x20788000c08000710cac70804e08003d7540cf4800a0800175060180808008001b708001f702a281001617a4bc01c4080079d17a66480ac0801d3f0010ec8068056684000c090c963000014800a084918003e1752bc00be080021d051a8083fc100009734837880440800107048d00801e028b04001801a5dc0082080098504929080d80800a670e86208026034b8c004296a9d0000a08001a5019c14801202a678001a0d12c4000c08113db0001cc803c08186c008a080044302ed008466080433701b2648024697e54001e080a10f0004b080360805d47013aac80441bad5400240898ed900002c805a08a8e9f000040817e31581c008c219b0c000a08046d301cbd88090080cb590004c8801a0800923d2e63c80042c5a04000e06e7e00054082a05f0000e88304086c5bd00009080180801a2301aac0801e080062f0078cc800c08016eb007a94800808083b100025c801808001a560716c800c,
  0x801d3501c6bc80500801bf700151c801008001a500e484806216ffd80054ae2780006c096118004808199610005088100080051100334880c208bf2a3000044806ca5fe74014a080020900b79881120800d2103d41c80063e92980036808b8400320902c8009a080045d04128c809c0800f310437dc80aa08050fb009d7880e2b3d95400ae080675b00c8e8817c18ed7000d88c24e0007008001b1263dc080ec035e7801bc48bbd0003c08001cf0488f88016094102300000c80180d51d4000e022e80004c08113ef000a9880d206c7ec01b2019ae000480896883000070801e0801f39004b748040339ccc004a0807877000700800a08001eb410ed4800608006fb168ae082a858cf7000160800815423e34809608000670800089077f8900ea58d06400c8081970f00047c800a9930c000300800185026460800806abd000ee0b112c025208009e30133b08044,
  0x80061f09682880480297a800f803d43800ca09f564700000c81200800293321abc803e08000a7080021d0ad9690018080131900d8f8803439e04000300812227000ba080a4946298002e0a1f1c007202b2a8015e02c39c01d444f67400306d06e4002890bbbc001a0802263065330804208017d50b539c8046080ce15005a0080a20801cf9001a4c83e4082658500027c801a08019330542c0813208001010f3d04800a0876bb900007880140828c9f0000a080a00800b2d12eee0803208004cd44843c8016a86990001e069444000ca0319400c807218400a823890400280805347000594802008033a1048f0480540806c650003f480c008000df08bb14806440dae401d60805e1b005c30808420c918000c1294f0004c080046301bbe8800c0803a63001e6080480bc31000d2083d9310000848326080035f0c03a0800a0845d1b0000b4801e080092f0339f0808a08004c100332481c8,
  0x8074150029dc801a08003fd0053c8807e08025e10016dc80c42d2634016a0800b5d005440806408027c5000b28800c08006d3043020802c087db39000188801008026f5003b28801808d20a3000018800c13092000621926140106081cbcd0000f0805c08000e3080017b014159016e096e4c100002c83c008079690013b48130948bf4009e0858a090000a08034080004908006650583c900300802fdd0007f880149c6ad000cc04e3f800127e30bc001c081f9e500030c801e08009230195008030024de00006080009d08001011124c5001a2bb2e0005209c114001208005cf17fd1880121299fc0158080428300816480820800067292bc0807e0808e7900c6cc80320805e75001120804c08128390001988054083d00300012080420801d53013d4c80fe0805d3d0008e083a808017c91c4c90800608132cd00286480040801bd900d29c8056080017b13dcb0801c0800a8b0716b8802008008838ef32880ac080014b08001d30fbdc1011408015cd00d87881c408a6b00034,
  0x80af99000f14800c0800dd301054c802a02b3780088082599100061880180b2e48008601ab54001e0815ef900061080180800623b2c94080282335b0053c51e3a80016034e3c0092035278002a08025190049048030086bf450001cc801e08026690cfe1880300802173011c68802217d9240156b077f80008080b0050001e881f60800b8905e35c8024080025f1033bc805a0f04b0003208194810001048046045d80007ad6337c0030080028d00f62c801241e4f80004c3ba00006c08000a30a9d58802c049f30001e080160f0e453c803c083bb7b0004dc8040700cbc004a246bf8006c08003cb7fc01080366552c4001c080193300141c8030049764009e59e190028e30be1c02f80a9cbc014020878c00c005f5ac005e0d327800200816417001298803a410a9c0018081805500057c80382b786c0004,
  0x800a6701e7c4802aac74700018187b200004aa55a800e60eaddc010808136e500182c81c20a1e37700000880240801aff00c9708006034244015a0800595017d9081343b4418008408001eb0b02c080400800e7d0066c0801e08096fb008e148030b066c400145878f402b0080010701818c800e080033b00ee00800a080065b0655bc800e0801505144af0807e028e1c001001ad24001e080085904f5d880140800b23001f90805807ec60001e0ec2ec009208050e3002cc08064080043f009a08800608001850374c4801208023270022f8800c080028d0af230804a025f6404d80800dc7032d24800e0836bc50001f0806a68574c0024100001708001510a17fd005402c9040180c5febc01887e6404005208b921b0000188026080107b00e1dc802806381c005407c74c0012027870016e056e74001a077ea000041fa508006e080eed500601c800c,
  0x800dab4e6a38800e0805bf300063480060800745596e10803a0e6fac005409102c000208013450035308024061cd8008408000e51f5700825e7e06f4046e01e158000603b5ac00040800e3b1b1af480f2040cd0008a080071f55f6ac800a0800e590a9068802a08008c30389f4802c080271901f3fc80106259a400b00810e1d0001f4800c081f29500020c801643e49800140801d41000970805e080cdfd000b1c806e08045af0037d880340800fb30013b080120807861000264801e87d3b0002a0805ad3000a8c801808011c528167c80860ee6c00004c67b78009c080e869000180804202dd2c0302080020b74dc8880400800c6d04ced880422e31c4005408c1fc0048084ca7b0000b480cc080387d02d98481aa0800097080038b020df1001808141290002a0802c080142f2aab088016083881300021c83720d615800c01f4b080008091a72b000038801e9d2ea4000c04f9040018,
  0x8008ad01293c845c080060d0028d48020080018d013e5c800a080ea710001e080360804bbb0003b4821601edf8001a01b284000607c0d8002808054d1002aa8c01208004cd01c56c801424227c00484f9d5400640804859002c4c803e0bc94800d0926b980026080181d0039dc804808023bf00bcd4802808001af1ab13480020808d01005f38802a0ac55c002e0803d85016e188014044ed0000c02f2b8001c08001010800397063061004a080ade7005e6480040800577063bf4801a0800f310022f082ce080d6ed000624800808034c90076ac8508045414002a0ef8800108081fbaf000390801a08003f100a3ac80720875180024080006108001d3070fd1001808009770200e0801c9a67b8003c080017f080065b0189f10014080094f4b969880480807271000428804c08001670afe608020035ba00012028c6c000a08007bb5ba478800e04a0bc0012081600f002b1880284b196800080734380118,
  0x801b4700af7c8034080321d014dfc8036ad5950000805bf00000c08069c5000308801c3da01000126b0d3c003e08015970084508052ca11b4001208003d1993ca8800208002590090ac806a4294b00018080062b06e1c08014081b619000448801e0805a2f00108480a6080156b005cd080c80e470007b60807fc900a3dc809608016090621288030080020b00e368807612bfc400660b94f000502038f0004c08034af001038800c02df00001209f30df00000c800c080005308000f1031435009e080047f5eec088036041c2c001c285bf4001409191a7000014800a08650390001688032032e4c0036080098f07fac8801c0800e570151e0807eae882c00480800bcf010194800e4b0ad8002208000c1586584802a0800a8b0625208026081e41300018480400800e3512a1dc8042d2b0d0000c0802add0886f8802a081e60d000f24801e1a305800b608000a30474f4c1d4080098902a8448154,
  0x8032990269e88092080137b000c1c801e0926613000028806c08043e702641081c60802359079b84811605bc48007c1b59a0003c080008972037880080800925002c6880100801c8d0397f88042080e0950002dc803c080336b001f5c8062082e0150000f880280801d95003a68807a019bc402e01d5434005008001cf028a3c80520d00b0000808002b3006860800408003f1037e188014021050002e08006d98a717c80080801a8900151c804c0b045400d804de2c001206430800420800a4977c1cc805420fc04000e080029500e5f0805a08004070800517007fb500f0080bd350093d48118019e3c079a54446800240804d65004e5080100801d690011d0800816be20000a089c01100009c80540ade8c000c0811c230019d4800602a300002006e240001c0223f8006e0807a7d0003ac80640819729000ec4805a08005650564f0800e080114500121c800a0800de501f2008008080476f0364908006,
  0x5f2500044080832d005758808e9cd74c001438a5240010082aedd0004bc804a080082116ca30806a8f9874023a048b880192080038b10cc8c800e080c7e1000b08804e02d2d4000c0824faf000a8480542ef03c003c2182e4003610acd8003408002690571e0801a0373ac003a08001cfbab898802a0404ac002c5b0804001208227b1000068801202d9ec006608a45d9000038801259e19c004813d79400604b392c0078081230d0029848082080026508007370082b1007e1245fc02cc027f74000a2c4f48000e18d3e4003a0f8dd80012acf29c00202bce94003c14a97c011a586b0800e2accd1c0224080e68f00451c81900801f91001404811008004fd172514815c59102c00060800bfb0e9e88803a080bb61001aac802a080022d08002770093f100120925afb000024806636d740003614ef2c0006,
  0x801a2f0525bc812608001191369408006080074f25655c85e803ea8c001001cd4c000c0800cfb082e9c801808048130010148018080093501d1cc80ba0800d3f00fa088038080221b00d9a880280801ef700b1a88078080314305665880683c3e68001c518be0005c05c8d800a603249c003e01e0e00076083bfb300012c80083a739c001608030bf03f7c8805408447e500051080420dc5b4001e08019510064508078040560003c08009d9008d18807a088a5c000601eab8002808000a3080025901a9e9001a24056c00ba080135d04ebb08046081d13100030c808008001cf0322cc81600d938c032409b66c100000c826008018b90013dc80423ff848002808004eb0057d8801a3354d4001c0805efd00309c80840e355c00da081574f000160801008007610252c0802008001019b0000805808033f1001c50805c080006d02fa58801c082e8f50007e0807408023c9000a58805a4fc2ec003a,
  0x265b080004080e761000ba0804e081157f002814802a027ed000380b6cc0000c36ad08002a3281cc00c60349b800660d103c001c0809929004fec801249b9600024035da8005642348400c00803d9d000994812a0845ed5000078801808004c7019ae8803808005770a44e8801601dfdc001a139cb800100801f0d0021d8800e507b5401a401f7ec014e0249a8058808010c100e4188024080004324936080ec3f3bf8000c9bd6d00006266af400162d6888007801b5580014080001f21f8e080043eb5d800506a3f58004c08002cf1701608018097bf000140ba1780018a07588009608419e900004480ac0800eef2c0f4c802c0800185080028d00997d003608061930005b08034080279d0336a880200c28280012080042d00364c80644eff0c000e080166d01b0a0802e0800d3d01e12c80f0080006b0928ec808c,
  0x20688005a08030d100bdcc80ec08005cb0b4f7c800c18688400160fec880030391f980036299c7c009c33db3c00140804a8900512c801e08007eb023aa0808a0802c8100159480f008078d9000f5c842008001c101cb9484920800ae50f44a88024080004308000c1543801003a083cc4000c080019901a25c8014080027700e45c80040801d7d00836480180801999028b6c80780800209405ad4802008039fb07060c8034080021d17b0bc800c080026b00cf9c8056080002b1173f880580841dc1000138800c080025f007e90801813cbc0000e01e0340052177f00001807af10003c080059900be9880380801c2d0547b880660801bbf00119c801025206c000c081a6b90001a4801e033018002616c2ec006a09dcc53000018804a080006708000c110715d00dc21c9e400060800c91039b1080562204fc008e0801ca301ef18813e08005d1002d3c83c0080180703ab9c82000459c401d40804be5004a9c804e,
  0x8021c700075c8014ab8f0c00100800e09008f64806808021e50021c4814a0f3dd8039a29cf64004408053e9008ca4800625ef700004a47618007e0807e410013bc807a041708003c0e7400008235daa403cc0800191080050900b3f50032c0d900000a082a7ff0005c480300805cc300e2a480441b73cc0016b8657800505915c80004763a1000080801c8d005b608010178b0000200830d4900014080180800b4713c2d08010080038f01c2f08078080591b002580805008822470000a08052087e343000084812801bb3c00060f27a0009a08014d501143c800296a6b8001e26302c001601a640006203c01400780802395006a0480700800a3100fb9480502e2af403fa08000251d788880aa803b1c011208005fb0254a0800e1a8bf4005a32fef00016084b6c1000294802a083400700051080060956c1100000c802008002ab01381c8016,
  0x848c4f000168802a0ab5ccb00000c8006081067300361880321b02bc002e0800049080009707813900aa45b50c012c645fbc02160926e000062d578c001ca06d3400780977b6500000c80480811de5002d9c8012080296900adb880302aaa5800d20898a1100003c802acacb60001208007e11ba0bc806608016a90637b0803805be80013611c3f4016a08005d12132c08030080082744eae080dc08071e1004c3881b221265c0058080023b02619c808c080160f1f5d4c805461ba4c014a75f04001500aece000340800f53031c08800c080195b2518208012080055100330c801e0800da308f7c080080800c95010270802a0800af3001d84804c6edc2400ae0800949021b5881520a79a400a0137f7c00a20801fa503f6c0801a08002933d05dc80221508e8001e0f4b6c009c62b2e400740801b6b0017248076020400000c08004630be0688012084f5d900011480f0,
  0x822f8b0009f480102cacfc006202b0b800e40800c078b6f0080120830b630000d480040801e2f008cc4801208000df0716108002080058f00cc44810e08063670033d0813808001df0800223012fa101860cb8ac01d2080d12d005190806608005a70123e4801a08014a1022fd0806a15bf7c00862528f0002808006530a32c0801e01b12c000e0800a750019888016080061f00935480420822fb70001688018080a58b00d398801a0800377080038b01ce950028ba453c004408021a10690c4804c66f8040038031934002a080055d0057a0800a080042518df5c8048a2528c00180681e402840b1afc00c4180000d5e8ccc8002026c7802ee09507fd00001483de08004bdb4bfe0803008008dd0187c0804022cbc000300800053080008305fbe1000c080021da93098804e05e8e4003e15a610005a08000ef13d87c80100803d0d00060c8018080015b8ba6348020562ef4003a0a2d68001230e97c001e,
  0x800089080009768c8b100a408009d9004798813265d5740064080008b08000a35ab8ed00a20806f4d015f4880840865e03000030800e08276fb00016480060800eb900af18801c08002e70066f0804408009f503ac28802a08008831549cc802e087f09300010880240800a7fd4f01080066717cc0096080013d08001cf07eb59001888426800087966b800dcacb540002a0463a40080080022d032a1c805209d6f8007e08009e3014e74800c27cb4c001408074b9005f6c84d4080832100db7c82341dc47c0012087d1ad00002880540ac550001002751000a408edf800248bdf8000460805c7700a08c814c2eb77c00280800bcb88aa6c807e08045770070b080063b54f400120802395001ce0805a081474f000d44813408045c70004248040096774001a0833b000368b21c400640241ec017a0790080236080795700cf3480be565500003c080346d0041b8802a0aa49c0044,
  0x4124580234081bc910003f0806013a25000140800f07557e88809c08558490000b080281205400018081230b0028b080140817275002638803601c99c000c01a62c000a08020b106c2d0800e4a3804002a0803307028960807008000e517a18080c860253000a219d51c00d830a80400280800f2500ea9c828808007b50042b480e608048a10162708078153b2000e8548a30003631575c0008080dd890066a481965a40f800960801a511b5694810e08b86bb000060807a08000d32a740c803608012bf005a408024021728003406c63000d4080653f014d08800608016d300c1fc8022b022d8001a08002e3006cd4800a72939000901aa7b000ae0800f7f62df248356085ebd30000e881d4080fe95000500800c0801cc9003478801c0802a1300c5d080f808027d1003f4080f65389c400280b6d24000608030b902a6488072080189d07d55c801a228ee00028,
  0x28c8f00062080138b16834c80283d047c00f008007610069fc800c5ac2c400780479dc000c0815f6700036c8032080d0e7000278800c04af20000a15ae84000808003f57b79b480100808dd9003054801a0801b31048fe882ca6b3ad4033008004c102763483ba06ef80002a0fb2840018080368f0036f4809608e310003a0818017001014802a0819c810000a8803602e83c000e081395d000f808012080071302adb4803a081b9d70006d8808408016190c04e0801e080061f01271480300801b6b0af494800c161034000c0806343000a2c80e6485438000a084463900006c801e18352800060807669001dac8056bb9340010c08004ff0127f880ba08007371464fc8050080082901e124806408005a701662c820004a9840016262560001a07206400822011c800320800fad0017bc80527e162001865d816c01ec08058030005f4808c080254f05cdec80a6,
  0x80062b00af20800888af90000a2b230c004a4bb758005a08068ff0003bc801c080205f010134800808001bb43da8c80460800b6f01d6a0804808031730006f08008167d8000900a34e0000a08003cb0134c48092093517b0000288124080097106fd2082f0080442900070080063c330400040801945006c248026c05f600082080129702f67c80023a39a80006270934006c09cd7fb00001c814e0801c4f003858801e081325b0000fc804808008410038ac8018080c577003bf4808602b7b0007e03b17c005a080a855003460805a080035901a1dc804208006fd0bc7e881e00800067027b988118080637d00076882de4f601c0006394210009a02007c000208006f72d3e088064080002929b17080300800b2300aa1081ee062f2c00160800821006be880120930fc001433e39c000a0812337003258806c02fa300008080552700bd40804202b83400889d0e54001e,
  0x41ca8402c60615b00060080153d0473f080068509e4000ab6c5b0006e05297c004008005a70da9ac8036080010d842dd8802c080032b032330805808000d3048a8080323104d400160251d0007e0800607b03c6481d64c8d4800400805b3d000a388024080001330858082b808004ff287af0818e080188f0c8f2480a608263800d808006470085c8825e0813799000384800e083248b00016080103b88000044080894d00072880240554f0001e85386400f608011ab187c4880c00801843073e08801c0478b00030080015d01d4f0800208043070012d4801838bc3c0018080154908509c80660802e5b0071c0800c08002b3080065500c1790046080be25000d8c801e082c20001227252c0002c314f8002e107ed4011a08048e5000528841a080004f08001011cfee504c848668400140802d3b0006c4804011ddec000e103ae0003008042dd000dc0803008005cb004b208040,
  0x8013f93907b08030080080fa6065080665547cc000c030e04000814e40c0012c763b801e6a797ec027001d35c003c08017e9039f4c801608068c500061880540800305006240805a0804a390189cc805009f3740100080019106dbb480300800f2900432c80d80800737002acc802408108b3001a7c801e0800a7f0019c880c6080546d01823480181cbb3400080805dad0108c48034039474009e08008e90930f8801895ed380022080eb01000264801a080898100404080e208cd84003c02ad1400301e8544008c040d84007c0800c6101ca6480485e956c00b408d70e70000548140080be8d000b8480a04ff1c4006e080038f0c7d008100080413f011d00808c0801b3b000b6880d024dba802ac080047f1fc9b080f0080298709ac50808c080094d00387880106c8e98000e11374c000c08000a30184f480060b80d8003c080008908001b103926100483f3430006a,
  0x8005fb03b8ec800c12695400720800db700f9008236082b64b00019482b608017d5005958807a08000430e1dac803c5b27dc01a208001015c7708800612b07c00320445a8003610b52400240806341000eb4801c9d44fc0048080015b01cddc801e0403b000180801b55033ba0803208004490b7b4480640762e400140b757db00000480a00833c0b0003e4800629ad800168150d500018252180011a97395c00446bb564003c0801d230da36c803408069b5000d5c8008087d1d3000034820a08001857522408054031c78020408010031a491080a808007cf0025c081f60a871400e4766f140038db4c1c005e0800ed5007860804a0800d2b001a5c804c0802c2305f97c801a080008950b580805a0803b7b000ea4803a05b87800480807b3b0005e88042021c3c00c6083cba10005b880064a0dcc00180800709073704800c08006c5030d2c800e08050a10017f8804c,
  0x800251061bf48042026e60000608000fb039b0c804638614800a808001b10f8b98822a08157a900043c827c061a2401ea0bde58000c08010c903cb408014080043f38d6c880164a52fc003e3ab07000d00800aab0026d08044080074500d4f880160800607159504805a3d567800aa0800b290b94ac80420800257008b90803408002dd016968800e081ec3d00023c8010084270300003c8008080501d00130c802808016190343ec802c41a99400a00549e4003211a83000961f795c02c80800a1f004b2480600800679008dcc817c08002c5199eac8202080371b013c38826c04f840001ea3db84002e06c5e800900621a8000e0800de70916b480b808001330d52948012080092f0255a8801e080065b03ff8480142cc554001c0800cfb0064a4800208006cd003688801e09ade400b808001a502d36c802c05c17c0034080014b00b2d480aa08029e3001978815c080bb270016c08022,
  0x40434013a08003590efa20806408d54f9000018806208078fb001d3c802aafc900009a0801feb05daec803c09e2d7700000c8006080013d080029301156900260ea4dc00060819edf0000b0802808005034eb9a080600819bad0002a0820c08001c12aaf78802acb5804003405ea1c009e058f70003cd00ef800c608001b1015d6480901366c4013e080522700b950803a081c93d0006e480480800f0d0669cc80c607f56000e00340600160158760019a6de374004c081984000202cc5000640b0cb800440800313005000801c08034e10008b8800608002a50233dc80320809ef9000308805408f4b0016c08002e303c97881140800557003db08150080008308000c13f6a51002c0927b80016086c040026100006108b1c08016080069d007b0c80a40e3794004209e09800362edf0c005e08000290800097b45b2100fc2e6968000e628b04002e0801271000c308026,
  0x8001a32971c4806c04e31c00a208007cf0383d8802a120e0c00341adad4001e14b4d0008608000a31979fc8028146394002a080e1e500078080623de524002e08233270002a0800e08017f30023548054080939700f4e482500a98fc02d00a239b100000c80a40c74ec000c040024000c08011c50070348024ba23d4011246105803808f024800160800a97012a5c802a039c48002408002ef0800883005c7100180800a99017580800c08220c1000c78802c080064100cf50803611fefc001ebd36f8000c080a937000310801e080dfc700173c8004c9365400b0080570500a96c805408027c501e31c805409685400122673980334579db00002327514003c5c15240078080c77300025c801e0302a80010192c78003808028db001058805801e28801e007a9e8000218b434005808087f7000324807a400a800196,
  0x5940fc006cb0b37400f20825aa700011880b81fdbf8007408014b7002c6080349567d80038080023b080044f01052900a2b7b63c004e9b6f38001681e7b400680e1d4c04680c57ceb00000481ea02df18001a08546a900016480180801fa504852c802a0803b8901b650800a2c064c0038032a140016080160f001aa080c8082d689000a10802a30dc040010025224001e08166550001e08048034b90006008025270030f080480801a9303408080de025d4c00020800de704f6c0802206a224001e9cf2400060618d80001a0802aeb03954480040814dbf0002f48074080094f002134805a03d6580004034560008c080089b2db9f8801e0840075000254802e080010d4f0a10811cba9b0804840800e8f001770811a0800f590032f48150082332900006c800c0800503029964808008238c10001fc800404a85c001408016cf00425c806608057d30087588042,
  0xd8c750026008003f1021a30800c08005cb4ff9488436020e44002a7575d800180809f77002538806e083532d0006c480103ed21c00b4080824300030c802a0887d000626ece7c00160804fcf008fa080300802ce9002d0080aa1b32e4005208004fd0df8a880bc080103f221230812008004d505e93080361cf70c004e0800c830fe7b88118259d8800680801a891ee2e88040089d74500001880c83b6e48000408036ad01035080484a18a0001a01e8840018065624004283844800401f615800868c038c01a408039af002aec80a208005990339a0800c337918010c080094902d0f080140856d8000473c5c0004224048c003e043c4000ca781d34013a236b88021c02200002fa08007e100440c800c048d9c004c0801dc504e0b4801808066310004a4806c080100f0446c4800c0801087008bd480241b06cc00c0,
  0x23ab7c001e0800277021408800c08386150000c0806232918c002808000113a28ac81bc081d9cb00009c80860824b0f0000888052060d740036080030502923880a402011000ca080543702c84480860e9c9000060802d650009ec800a0298b00048d76a00001201a43c001e0803379001c2080f20800a9703af4c80101e1a4c011cca223c00460802ac500055880660412d4033827ded40022080051b0903d88002c41fa4005a24c6a00036080045d10a18c804820c72c016610a208032c080775d000280808a08067e500ae7c8010082998f00006c8006080d687004740805ca0f088001c0803c4305ca3080660802813000d8c804408011d10078dc801816c8c400040803e0f00c5dc80420803463014940809e01eac400dc080388f0007a4805c0807a2d007eac801002691c00628db4b000223810540008045ca4001c0802bbd0673ec802a,
  0x161958004e080020b04218c801e0836d390001b080540800a8503601880740525a000e8080002b08002b330381100302aa290005c087fd3900011880840953b6500001081e0763b10025008013490845108038080032b01252080048c37a80042082ce970001a481520c8e30004012b13002b808011d1007140803c08017cb0116b8801408082330002e0807e08089cf00121c810022d274008a51f5d0007208069e5000234804e4708b0000e0800511002e0c801e080dd17000358801809a6d80028080b8f9006f48805c080033b00b180803008003350c4e20806608096a90003d480280800581034b8480c21089800096080dfc3006ae482b20801d23002650811206b4e4004808000b502592c814004e23c031801c9cc001e128fb0000c08006a10068a8801c08010731629008048049410007e1dd86400360801b7f020f28800809ce18001c2871c00050033c200046,
  0x802cdb0a858880ba4f214400026273d00010041df001640807825007a688006080026b03172c80303ec8dc0048080215b0035fc801c0290340024080074500e01c80a41d9b7c00dc0b8d7c003e080018d0db6508048080033d0b4940825e080230b08d3f4821c15463c01e40c216c0020080094f01acbc8004065154000e083bc4d0000e0803a08011270ce0f480360807a05002f40803008005179de4e080440803b71011eb880ae0ec5c4006c0800419016204800c27cb2c004c08000c72024ac801e0404e8005408045110094b080243d5888020a081c175000114804808009e302576480b00800985008b2483f60801387007cb8814e08000830800107082ced003208000d301f238801e17495c00220804897000858815c0802b3f0a122080da080c1030003dc80ae0249b0000a080055d00c0cc804e1fbc60001412c0c80030db072800480800151021f98805408003130237e0804c,
  0x1d2cc003c062ad4005e08000c508002d7059b210018083b1fd0001b0800e080191b002a34802806ab5400b60800a57ba5c0880304b72680024080006d0d5d308028080317f0022e0800e0817849002534800c0802ac5000674803052c01c014802088c04643fb8240096085552b0000e880c4080006708000b508e081008a0800097969ffc800e337370006407a4a8005c18701000240800829338e48802a080028d34b34c800a11cb2000380a4b7000180801b31005d80800a0800df300114c804865325c001406b18c00880bf004003208062dd0008c080b80a809000c21096b400184b428c00060348b00060080005942c130801c0827b8f0005e880140801d8907177081540803af300a6c881a6a1f4ec012a08007e105998881c808008230040c88018080026bae0fa8805c6a2e50007c0800be901555880d8081a32d000138801a020d14006608025730095c88070,
  0x802485000a80803c2daf68003e080065b367e64801827d76c000a0812ff500055880120745bc001a0800eed068f508036660674010e08439e10002c8814808002ab054c1880860835a010000ac804e0800e87007150811408ac8bb0000688598080129706790880720800977003dec804e080004905b75880140cf550001c2c8698001205288400360800e9b64c5788008080e79100093880cc17ddc00040080009508001fd2283c1000627183c003817b84400340821deb00015c801a4d6d28003c08032f9003cb0800c090f88013e08e57400460800a93004cb0806008002770936f081e60802a6d010cd4809804add400880953c400185a303c027c0801fb500db5480ba140058009e0457fc001e080491f004850802e08030cb03b37c801a0803631009e6080420800f4710ffcc805a0815dff0004d8803608034ff0004b480720825cc700017880180802ce10bdd28803c109570004e,
  0x801091018a7480300bd4bc00200800d21006f2c80125237600006087116d00014c806408007f72d59ac80f06aea5c005a080303b00d308804a080262701726c81600e031c02b408066b900194c806c7de6dc01d8091fa5f000024802a855960004e0807c93004d048084089aaff00006c8042085f9801b208057c500230c8046032b08007208000592108c4800204f6a0002a08040eb00f074801608005930ad8208054c17b98005c080002f080008b1d8a81002804cef0004e086d4150001d48006836b38001e0824ed50004a4800e7dccf0000c2b3658002a080727100ae148024080100300179c802e0800b9b1b732080304caac0008c08128890000f882220800a3d01e11c8174080135d0019b48400024e1c001e03414000c60802f4500afd4808a080048bb59aa0805a0801d9f00486c803e08000c70ba370802e174d7400ec08174d3000a2480104e9ef400184e58bc0036,
  0x8007e100a5c083f20800fd94b2f9c800608fce8d000010803a08004450190a4801208002a5205968801808aa6510000a8806044149800020803d1f05fedc8028b054340014998a1c006a080035b41ce08800210000b37f7ac480360802b270061888004080149f012a8080a4080150505d248c03c080183b02254080e20a1afc029a02a1c800089e1238000cd0a5a0003a080011599e0ac8030080563300a2e4814008181510009ec84c60800013080015d22e2410020080122307bb8080220709ec002a3f5d18004a08053870009bc807208002415b84f08052080002915bea480189366cc000eb8a180002a080010f08004630139ad0070080c5db000f248024080ade70002048002080005308006f103b601000c040e38001607536c0062080315d000c38809c1774400118037b300108080013901fc808062083799f000244801ca351140056481ac8004c16cec00014080052704ff88808ab9f2240070,
  0x1eacc00c0249a0c02fe080022d2b96208030080749b001b008042311694009c03431400c008003fd01025480140800e570080ec8012aa9768008a0306a4000a080c2a7001110800c080004705bd88805401de500062078af400160671a000120223d4009e080534b00a64080722807d4025608040250005708006080802300a02c8006120bb800260800e9500301c801c0800a63029cac8014055334005a080afd500b42880400e56f8015298c6a402a60212c800de039484002891f7f400500804a5d0074bc8028045ffc004887438c0036040c50002008012b3097130804628d124019203f0600062020fe400305eceec001e3b4f8000de02a38c007c08001510115ec801e1d27d00044080025f024148804c02d630003c0230e801220241c4002278f57000d8,
  0x78a1a400280800be10d3f2c801e1deae8005c09db1a100001080060375a400480801d3f00152c800c081854d0000d480c41d160c00020802f4d0007d0803a14009400600807f5b0068f4804e1b6cc0003e080dc3f00010c80224ef600003e08440e100033484420801169089d00808a4ed71c0032080d6c3000db880660673cc00540801ad50065e48090089398f00001c8010080087100249c804a0475c00006085b9570000ac802208003730133b0800c20f23800d408280850002b082a609af61b00001480c605f5b8002e038ea4002c5246fc0010080109302979c805408001f300ed548084080132d06237c802c0800dc9048f5c80125357480028869bc8001e11273400620803a1f001108805205802c0042080066503ea6080202784e000480805471005cb08010080085301233080c00800599020fd0802a0807357000504804808009d90024e4807e022650025a,
  0x70a6c0004029e5c002c082e37f00019c80703ae15c0098080298f01f774807603f390003208004d50203b481560800f2500238081000de18003181b5670002a06c6e40044038c8400523bc670001e3f57e4001e080015d03cd0880020685540036080669b00107880600806cc700a328802e08003f112d89c812608018eb003a80831e08a83eb00008480f80801997001234800c08008e1001b74800a04b5e800080e42780018024688004c0384f00014080004909d8c8801c08001a3108690802c080031d005518816808006d9037ad8845402d5a000300804771002dc080180800e0901665080ce08035b7003a04800a02b620000c08000470407b8805a07f6d40014080015b49703c803c2b3234004008154d5000594800e916648002a08cfdbb00008c803c0800035080004904ef35001e349f9000de08003010800503008e0502e6080070900247880140331a00006,
  0x80018500be50804a08005cf005f6c81fe02a02002a6080010f0144a4817a0800095212960810e52763c000408000490422f480120561780012084a95100003c801e0a1dd8006230011c004008003a949d064800608000fb06db18802a0800623080062b004705002acd6ec00042080044f011c34803208038a7011ae8808e08271510003fc804e08002a50c3ae08110029180026a0ad72c00660599200016039fcc004808000fb040d348026082240900060880102b6428002c081039f0000e080d0080378d029f4081ac03a70802c808097f70006188018080137b0011b8802608004cf005f9c800a053ad8009809d49f700000880300800eef014138809408011810597908078080033700b5e0800c3cc4980030157bd8002a0800853001f44804e2eccc8000208067c1001b5c8016062988007408001bb010d608004080026b1a25188290080071f95efe8810c08002f9055260806e944fec000c,
  0x8000ad96440083d00800da30052e08074080b43d0005c8831608068b100c3b480a208020c301ce78803c080058f72b8b08002080ab73000814802e0800ef900b4f0802c0d2a58003019e938001008051250259388084080259d001ef080320800665064dfc8028080002f060054805a2b4aa8006e18680c003c0804bb501546480220800be112d71080300803037000ab0801a0801dd703044c801e080006563608080160bd36c0048080067f002e74808c72bedc00781ab73c00c408003fd02724c83f601cfc8021c0800bc3021ff080320e771c003c0a9ce4001c08004a30216248044874054014e0800a210ed9a880de045ce4010e5ff700000e5bd0bc003613a468000671f9fc00060807f790003e080120680b4003c5db65c00580f92040012080071f39c930801a1af594004c599214005a080038b2942d0802606a8f4006a08002396f0b708150,
  0x646ac007c08000ef01440c80961066c80110074a3800363070cc03ea081d3db0001b8803c08001df080029500e381010e1041f400a28acca0001c14638800a2081f76f000bdc800808001f358361c803a080ecbf000420807215bacc005c0800bcb1f45fc801008003c7021534810208016f7000a2080900801fff0033c0801208000ef471e0480144b4d6c0004096e01900000c801e1172d0004a080195b03d594810e,
]

theorem S0 : RSFrame.seg 52065030000000 52065030997826 0x410400000110500114000114100000455450014411154115400011510004051445105441514414441404551000451404411551054551440410451500144440411151110414415511455454515550105515510555555515551404555551414455514555400514550054555145115555554455414515554410555415110510454515151515454544155541515551540554414515555054551415114555150411445505510514555454415555504510541414554154515411515551154050454515451514555415515550450550555514515554455504515515554555515515515554554555514555514505554514544554554554515551514555555414554514511455515555514555555555415554555455555555550555555555554555555555515551554555555555555555555555515555555555555555551554555555515514555555555515555555554555555555555555515555555555554555555551555555555515555555555555555555554555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065029991808 0x0 D0 7570 = true := by decide +kernel

theorem F : RSFrame.finOK 52065030000000 52065031000000 52065030997826 0x410400000110500114000114100000455450014411154115400011510004051445105441514414441404551000451404411551054551440410451500144440411151110414415511455454515550105515510555555515551404555551414455514555400514550054555145115555554455414515554410555415110510454515151515454544155541515551540554414515555054551415114555150411445505510514555454415555504510541414554154515411515551154050454515451514555415515550450550555514515554455504515515554555515515515554554555514555514505554514544554554554515551514555555414554514511455515555514555555555415554555455555555550555555555554555555555515551554555555555555555555555515555555555555555551554555555515514555555555515555555554555555555555555515555555555554555555551555555555515555555555555555555554555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065030 * 1000000 ≤ n → n < 52065031 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065030000000 52065029991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065030 <= b) (hhi : b < 52065031) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065030 52065031 RSData.cov b hb hlo hhi
