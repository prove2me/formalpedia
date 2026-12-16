-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065128
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:30:55.56441+00:00
-- url     : https://prove2.me/submissions/3f8bca0e-29ee-4240-be78-2128ff93d069

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065128. Every even n in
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
  0x803865041e9080104cdb50006609cce400066bddc80018080093502bf3880140800aab0065c08006080dd150010dc80180800e2700142c802e069978003211405c000c0802d4d0015f480660800833086c60800613d68c004808002770378ac8058100001fc1ac34803206f79000d20802a6b03a48480a60720c001a008000f1653380865408005ad13a4e88016080179b010d3480121d0e9800200818dcd0000e8801628a5a400441ab09c000a035880001203555c009e08008270029208090042a00000601cdd4002e082f3a7000888806c1b1a4000143b4718001c080001fc0cf6080180800107038bb0802408002f53f41e8802a0226740008080017b00e984803a08030cb0021f0804a746fec003c0800fbb475624801202576000040ff2e800308b8e880008085c93300002880163e8b9c000c0800f5b64b8dc809c08002a1202ca495fa,
  0x5bd64000609d785d000018805008017d5000ec8806a0e051400920dc19000c6065d5c005408003c72de2c4800c082a4c10007b4801c0874bc005a09a39f300001880ec03dc00002e080568300162c80ce0800c6d1ae118801242001c073c0800e8700111c800e783d7000042e0458002c06edb000e20803995001fbc801e0800fbb24e7f0801a0801f0f0022348072080c149007d688054086acdb0000b0802408120b3000b98800c0804087000d7080160803055000864801209fd80006201c25c001e0890dab00008080280804bdf013950807e0808af1000264802602ca68003c080021d08002f9017ab1002e279e04001a081a251000220805460287800040ff93000b40804c2100c43880660800f7f06678c801adacca80130100033d00a548824e0e38c4006008003f145e4448052080939700028883f2080464300920c8268983664000c080247d00594c80662699d00020,
  0x1441740050b58d7c00480c3b54001c06207c00420803ebd0124c8803608003cb00482480960803f91001bf080387c9f40003c080cea50071688072083caf90003dc81e0048a4c05740a00df700000c8054080310904a154806622a8f800120387b400206b76dc0082080001d080004775de6101160ade54007013115400200800923001f4c800a090f00001e031dac003c08003b90272ac8014d50d1c00700498e40006055668004801cd28000207429400062528a800de080be09000b14805a06e2480048260978007e20af440028080e6d5003534808c0351ec0040d759bc0344050b5400160800593335a00809608000e514691c839608014e7009768814008112270001b88054082492b0000808018080169304f4308028082385d000600800e0809b1700073c80643b46b4002a080044308005e7004ea900780785b80012,
  0x11f4c4009a080d6430003d8816e20f93400a2343de800322e3114002a08019150abbf08028081a4dd001e60804e08008e991745480bc080034704873c80b455b46c0082080024b05c0a080fc08004cd66dc0880f008008e100aed88048036be8003e03f0ec0078b32654001e0801c4b001190804e08baf1f00001c800a0800bcb0019e0802008000a308003ad04106100360807bfd006c7c8006c16b68004e0dacec00940800593007314811022f5a4011808037010018b4801e2ebc18005665ee04003c02ecb40016080038b0372a880c80879f67000028814a027ca400fa08056710195f083ec080345500d298802e5414c4001208016db003d08807a0806b2300051480540800f1700253c806478294c000e2974d8003c08017cb004d2080400644a000200faa200010080019102cc40802cb84a88004c27fab00018c076e00018061ef0001e,
  0xc24ac00280800bb902e464820c0801aab0055f481620800f250f0650802204eb340006869400002c0800101080013d0c723902d6066e0c00420800a85079aa88042179bfc008222533000120286d4000c8cd8f40018080775d002574801e08223bd0001f8802606a114008e01d5200230080006704798080280801933000b1080780805bd500a440807e299ba4000e02d188004c080010f02a03080322c4df40030021404002e08009892a20d0812208016d3000ebc814808043af02a66c80480802d6500195c806808010c9000eb48034082a4ed000384805008e88c00401404cc0068033f1400820800a7fdbe8208308081c4930002f0801e0803c0102dd948028080025758287c803c088eac900011480c2059a5800180800a631eba38804e087b08300010480540d56d4009c1048ac000a08003ad014988804e766ee4010e25ca7000720800e95296ebc83f8,
  0x10ad1800e403831000b6081744f00052480b208135610003c08030080368f000ae0808c026438001808001a3045ce88132080410900929c83c60825cb700035880ba5f2bd4001e05ab18000408059db0010b08060372d500036081b451000114803c0800c11577e5480066417c0002a0ecf4c004440f22c001cc2805c00d80801aff003f248050073ed4009a0808bdb000c18801e0843267000054801a080887b0033388024029590001c08041bf0004f8808c080007103152082c81952d0008a36747c00020800cc7458ff8806c0cad6000280801025007b30806e53ca040066028ac80054209f00005e531534005409f6e4020a0800043080019130c139013e080013301a4e480300800977002454801e0803a15000a50800e0837a350000ac802824a1340026043b68000c13406000240800bb75a16a8819208000c10800287018465008ad507a000d2,
  0x5d37a8001008174b500070880660e1eac0098080064704aaa4810887e8340312081172f0007b881aa080047f1b8dac80220801d7b0039608060044160004402dba800ae0c4b2c000a2d09a800ba8684340068d60e4400e208013193fa320802408020b9006228805a08000ef8773bc800610e078000c08005f3013440800c03e0e8006e082b1d700027480be035f10001202186400a227a278000696030c00205ed1ec001e88f6a0003440ff9800066d374c0072095bdd1000018804408006230079008060084ac3f000440806a281dcc0374088b5d700003480480813bbf0010f4803c4c34d4006408a391300003c803e08005db035668804808029a1043d388012080c1370007cc80288bbf0c00121b5fd000cc01cff8017610001d308cf44805e08009230afb30800621a5b400020215c00012084e91f0001c48022,
  0x804d5100079480c6983288001e0a860400180802947002804810e391090010c72ac6800260800cfb36772c80b80800cf700839480a80802a9d02711480aa080010704463883423a8d6c01980802acd0474f4801e080475d014468803c08005ab143e9080be08007ed008694801208581750002d0801e0390e4005a080039705c580800e0801d7d00b74480063902380028021d68000207133c0010084d79500006c8018080071308619c80200b1e5c018a0802737001320802031b82004e408dcabf00001880320e503c001c923a9c0072080b1b30008b8805408ea1ed000030800e06a46c01720a011000f8080cb090008c0800a0f05dc004e0894c21000030804859b500002608010b100181481120a8810002608089450117ec805a08003ad08ea3080780801ec50876e0800a08040db0341ac80020803b5900a648803a6ca674004e08001a31a4738802a0800be1029f04800e,
  0x211bc01e0084fd69000054802c080d1990007cc873208007cfd6ff88801c01adc000180716d0000808000471e3700803608001a308001c900b54d001cd38dd4006e08300a3000080803008003cb182ae0800c0800db701431880463a9f74001208001510156a8803008004c7098268800e080169f02d734803c06ef0c003a1978500066048edc003e08012290029a8802411a9e0001c2a4728001a0806fc001e30f518002e0724d4002c0893bdb00005c806408769c0026737ff0001c4a73d800c8080184903e698807c208830017a1d7ef4016ea36020042601e03c01da577e600012330aec0006032790003608016d31b032480502ea654003c0801fbb001064802a080020b012c888040afafe800560822d0f0000c4809602fe00001808000e5015b90800c0580e80018a09e38003a080004f080059902e0bd0008,
  0x65700007e02c9dc004a080312d00049080160800b99006a2c808028612c0024080127d112dfc8112076158025a0800c83004f4c80340801381007e848014079b2c001c082d40f00012c804e024840002c080006108004cd0630c900ca08009770ad16c80aa775280000a41ce8c005003e4740058b5ae5c038404728c002401a79c000e0805a130004d0801e08353ff00005c803c4036dc001c08102f500021c8062045e000046081e91700183c80c089187c00f808008db5240ec82dc065c5c010c09823c300000c800608127bd00022880240800c5b011b2080481a2170001a08083dd00046c8064080011503cdec8024080127933d7ac80360808cc5004aa0801a03bbc4004e0802d0700755080dc0d2dc8000204f9f400100803ba704d2ec8008147704007ebbe5a8003c52d350001208001f7080073700790d004e0802e7905e7908018092a800046,
  0x8013d50071dc80aa084396f00015884ec090a489000040821c028e2800547504a0002a53983c001e4c423000ca027bac001e0812dd50001808042080226701a49c801e08000890606c0801e625c440042081912d002400802c0800e2f06e368801603b9ac005408027c509903c802408643ff00012c807808000710349a4802a08007db0094f8802a08015c1000a2c803c3ee5fc0018043f140014080931101136c804c0804e1902ba04800801f00c007046d79c005a0203e8003051bb08038a080242910bda480380800f4f00334c801801b19c00542b1b0c003c0807051011ffc80420e7110006408040b703b92880840807f6d0001e080bc360e0804b001cda80006080283d0006d48004080664100057c80480800815023e74800e083618009608d643300001c801008008bd36996c802a08177dd000a08800c080883d0137108074043cd800640800fa300d0208030,
  0x8011a500336c803c038dcc00020800853014e10802244967c0042080001f080007f088c99021e084ca8d00009484f208003b32d6aa8c07edb142c0042054cb800221372ec001408005ab003664802e0800359053ac0808c08008cb01eb1880282a235800da057f7400340802c2f005244800c0b4e64003e0804c7f035ee880400807621010b18801808002511a63e8802aa2465c001802e17c00c8838e8c00041d55cc0042965ce8009008016150494b880120279fc005a0800d79014460808408002e7080051500a24900d208006df003294801208002bd03a4d08162070f1401d60995e0001008009c700c3008026100002519b65c81ea08673ff00006081a0c8f12000403196e000c204c10c0006080671f0025708018025a60004c906a08002433348000126ca2fc004e0855c000080e12b0008e1207140002080035f4463f08052,
  0xd89268005a0842fe30000f4808a0800a2110586080340800611195c488048065a48001e080ce2f00015c801408003a90579ac81260b0e5801d80809d27000168821e1a8d2c0010384fe40096ad358002824c089c010e01bc60004a5e7114008a01db8800c676c244003499acec0062a0fa00004e080963d001eac80220800ddb0067e0801e0801f6702e8e4801e772f98000804d968001801c2e80082080151f01452c80182b6224000e0806b11007948802e1e6cb4006e1d97200070080059f0e1f00805c08151db002ea8825608014bd012ad4819402d314024002374400580a53ad100000c8050046844013273abc0003a082b1bd00089480444f5664002208024d708a30080260800a9f112bf481600800f5900395480aa6c9e20000408005990051d88020080587301614880280801c33002328802a2a52a40024,
  0x8608a500012c806e0804ab1003868801e080689f005cbc809a0802cff000d08804408002e71b51d0802407ad38001ea45cb400702045f400140800e5953b8bc801c320a8400e003eb64007608008590ab900821cd2e088001408380990000a0808a08555950002748046080189b0057008002189494002a3350a802bc0800bb90230d080261eeaec02c80ab27c001a0839055000520800a438954000e28f450000c0acc280030b3613800061284ec001816fb44005a0a08c270000088024061f40003c0802e0d041c48807008007ed6406688054030b4000500215e0001c080035b091e7880081ed2c80034084116b00009080020a1b0400069358a000a208019c7002ca4800c31b2a4005808002b31ae2548044d802fc003a3d41a80096080df99001884805c0e2504002ac244a0003a081f23d0006548002,
  0x801543270abc801e10000492789e880500802681011578801205f9b400fa081ac150005708042080062300636c8002706ef80012080868700065c800453b734003c08062950040a4820a0800101080016117e4d1001a071ad40004039a740030086c71500006c80d221d35000aa0800c41083fb482a008000bf02bb04805e0800d8700cc00805c080163314a118801e1b9cac00286dde2c0054080289f000f84801e0800ef91f9f3880442b7ad000de0800ab503d4e4802e080010762d4c880503693680052200000d2848a4808c083b06b00067480e41c582c034286fb90000408bfaf7000018802a0802cb7000924800c6b4474005a105858001202d12c001e059448000208023f3002cbc80109118a400420800b23002be0807808f9271000030812009c6f001c2080070900bd84808c083891500074c803c0802069000f5c80124ce578007604d34c025408139670014fc8010,
  0x23cd800156080016708002dd00c0f5003a8cfee0000c08041bd04f2d880a80386e8003008002a1010068815e01c354003c01fedc0022023160002c08004690a68988010080135d00154880240801505010c208096080035b2c469c8008080064d091144802a05113000700cdd10002a032a2400a808002ef0800503006025001e0808911001dd080807b3d100034080263b0b87288168028e78002608017a5013f4c8250080060700ac8c80c60800e1701f4a0800e081894100010c80300832e4f00050c809452c434000e08001153de9e080541658a800ca7cf3bc008a0800517d07bb0808c174ec800047c63b0005c01a668029e0316a400e0dbf4cc00160813e310008708032b7c2bc002a09f27800ee08000e308001a50a878d01880800f07002974800a084f7c30001c88020080023902ace880b44639700244081618005408006fb4b75c0801a05273c0064,
  0x3ef1a8003808000b31fe3b881c60c1adc0026080035b006130821c9a6bb8000c08008c302020080887677f0000c145668008409b85000322fd694033a3594a8012808002332441c8801208246b50003a480300804799000d34802202c9a00050080738d01274080100800d3d2ca7e08066c2a99c001e05401803024d8f54000a1056000198080078b008f7080080890e7b000040802253bdf400420800dd511ed28801e0dd274016e08001670188a0802c3d3e88005a025ccc005213a79000c801b9e0012c080170f048f58806608018a700b09c8058c00954015c06657c00360800a3d003b28800606c924000e019d80001e08002570060c48024bfd6d4000c33ee240004085253d000054805a08013f303c828804a080013700ba1c815057ad0c034c08032cb0051b4805009c094003c080501d00c7648162,
  0x80085f0d70dc80500800061a7317c801e0800301531dd0808e0385ec0096080069d00cf18802a047a3c005608018d90039f880180800a2175e85881d4166190006a68169c009008000bf19e1d4805a01cd880098a426d802560cc08400920abe99100000880a2080010f02a36480460f1608007202dccc0018363b64002c0412040010082bb07000084802c06155c0010080f70f000e34808c080050b0de964809a074f88003e08011ef01bd9c801e080028d080065b00c4710030080089b32dfd0804c0529f801a608049b500a7e481020801e25000f5883ca080197902ddec8020b07e44001808013ed2c60bc804e080074b037ec88006c2b624000409b19c001e25b7f800089b895800220800a6f00b154807e1151e800aa080089f015694803a08003d15bfb008042093c0e100000c80c21419380052080064907173c80080801b590a62ec800452fb5400d2,
  0x81e430004a0800ad9002adc80461a09100006080397d000e4c803c15a7ac00d20800bb91aede8823c080c94100205080a0a616d00042080358d001ddc81640817bcf000b24837e080028d01b48880d82b11e8004608e071100006c800e082aacf000290801e0890ec00160280c8003c08050350002d0804e2544cc0024364ecc008a085a395000288803e05cc3c009c08029f3040cf4800a050cd0005a0800c8900317480080bed6c003408004b102a954802008020ff01261c8034084311500036c8012a535580006081364300014480d2080460100bfe88042a9ffd4003801c624028808021e9032494808808002e300587480440802ea500235480b2329808012e08003a9015634843e10000490dd4d080640802221000b288014080788500eae0802208003e500696c801e0971a000260800de5005974808e08007cd0591a8803e94264c0010115ecc00900821a7900131480d8,
  0x8003d102daa8804c0804c15001fb0801a08002590231a480840801ee304741c803408002a14f209c80080feec4000a08001a5063828806008047dd005aa8813208038a703c66c82fc08052db00e5e480d6269880026474c8f80050091c28003011f098000c040ca0012a0800fb51d1abc81ce080020908004b10210f10012080048111d5c4801e08001391319708038080f0a90001a0803c0800827003ba88048ab7688001608003770040d4802608026b300776080286e9d30000e08003b90800581008865001202dc5000940806571003228823c0744d005d00ec1d000480807091002e00802408006854bbe188042aa80540006080014b0800293011649001c01bdb000245439d800c8027518005e77d63c0098252614003abf3a7800060821f0d000f2480360800a977a6f4080840800623056658800c082cfc30002a08002080187d05f024805408032e9042484800a097620003601eaec0012,
  0xe4910003a1dc61c003608208e5000930801e1156bc0056080098900921880160880f03000084805ab2831800981e749803580fc37802582cf26801883d7f68006c080abf50013108012793a84006438d33c0060362b5c00aa08005d503d69081360342e4005408034010155c4802009da7390000148066040030001208866c001c0824ee900009c80060800c83620e688026564a1c001c084255700012c80440484240018019ff4002e080062f08ef50803e080105100bd74800408005ab2b452c807203fe880548504e4802da08000f1080013702603500980805f33019f0c805806d9d4006c084708f0000e480740800c91004034801c080285d03e1e4802a081979b001848807e080164f0c3bf4806608022250137d080080f73a0001e08000c11b4a548054022aa4000a08001b1044238804a09b8cb300001c80361e3fc80024026920003c,
  0x893f19000034804605d58800f0080071f02b9688084080052f1805d0808023c7d0001e0803d850016dc8012086aa990000508046080137b104dfc819e0b0b9801340803481001f00801e08001252b2b24800a022230002408000ef06985880020b0e3c000c458164002a0b2f2800760800aab08b14c805a093318005c081432100052080d62f0e74000208bbc2100005080120805afb007cdc80060800779011840807c08009e3011358801408c7a0f000020804019116000660805827000444808a0801d3500414080e602126c065a9ee7c00034047ce8002601c97c001008004ff00fef4801e080210d11abd08026080681701261480d0031e8400620802327008e008016057684002c0801e2b01a67480040800eb90b6004812608008dd00418880aa1573b400060b497bd00000880240802a55000b80801c5c4b280020080377503611880960c1b0400600800af10047548066,
  0x13087400060ddae0003c08000ef00f1b8805a2056840246a19b880030098b48006c0801aa7006f70806408005cf13db38807a08089fb0003d48186060ec800640804e1701cb60800c0804e530235688012080092f006edc803608947800140910489000010818c129ff8014a03b54c0016080033d080050b00457900200801c4f001fd8801cb64f00003ccfbfb800240800905004440801e025524001a080020b0202f0800408b93c90000488048080f035006108803c0846c00078080002b0800035398eb1008408036110061388006289c14002a03c348002c5f1010013e0769fc00421fcdf000103ef250003c06cca800600801c3d00d548802a0805f1100039c80fc08015bb044ed481bc47079c00ce0803023002fc880c4080062b3e2470801808007cf008820800e080332b00469c810803052c0006082235b00056884060768e400020802aeb009cb8802a,
  0xd86b10005a0856bc0038080006d08006c5045b25003a080028708002dd006a09006e0c99ac00a20800e2f1ddb08810008000e508002ab0eb39901ee6a8a7c006c0e40dc05620c0300000c0592c8005c9da5f000300691d0000a7fb75c001a16f0d8002a08047b1000f6480580789840018154c8c000c04efcc0024242e44000e0c0488003a0832cb100053480140800eb92b8e248178866c340278c6c4240072080aefd003f388030189878004608006f7006d8c8038282a54001608009230020d08138080a2b3002e80811073ca20001e0800da300173c80460805a290025c8803008018851ceb588006080f8d100015c803e0800fd10165d0806401a8380080ae57e8039a080025f33bdb480360811129004818804e0856eed00026480020805dc70011188004080059f005ca08032080db55000224808808037a3000c9c80d8044fac001e081ca15001a40804a,
  0x8f7e98002a08003c70123f4805809dfaaf00000c80564af158012c08480c70003b08004080010710a7a8811c08012b3050bd08024025018001010381800181ec88800200453f80022b7f414002408003a10ff03c815c914a8402041b10bc030c0807c930059ac800816cfdc0046080637f00049880a80808405006c4880f05e18980020081c13900038880064b6df400041048140008113f8c004e371d08009c03367000040800ed535884880028aaad4008aa5df1000e2080183500093c83740e032c005a0fdbd000522d94d4000e02e37000300800dbd02c030801e72f974002ab4130000580f26d001520a8584022e055ed00004080009502be78800c12d290001801e300002a080150b008ebc806601992000060800c91001bb4805608000bf0150888036d3376c0046,
  0x6c921c003202ed48000608002c501ca448064080c29300174c80540800cbb05e85481dc08032b30025848018d53ddc001c041e7400120803ec9001848804804684800020800e7503333480640800551031b5480a8080125f007b84828e081952b000090808008000ad04cf70803017d3b0004e0d1c5c00720a59999000010802808163f90008a0800808001af081fb0805a0d0f84001e68a1a0005408037f700e4c8800aa66be402720800a8b560e0080d6080022d01e33c8038080020900e9d4808a0870e41000070803ca6a0c800063c03c400880ffb0400121ae4580038080badd006968800402fbe00014080009548ddc8800c0800dfd001220805a1000013654ba480960db880035e0800223946be48006080017f080037702b7b9005c08021f500230080e407baa8006a08025970032c480f60803899005a7881ce753e340006080d979000810803806ac600036080166f00113c801e,
  0x817d7300081080ea0819c87001014801e084480000e0800bcf0a38d480420826dd7000560801e0801e4d06efec82f2080224b0537c08276423774004e52db6800120806d3f0003b4803202ad30000c0b7188000c080658f0003808012912ea4001e035b600036087c6400c4086664029454ab3c0026087f1f300015880181a1c08003c03c430000c0341a8006011dde800040800061176bb0815808000a3082a808018207df0000608014cb01a1d4801e5f6dc800103ce4a8001a036ca4001207c2d0007008016cf0fb310802a01a364001a11ba18006a0802b1303890480144d9cec00241b8a64003c144434018a3c6eb801dc112a6001c086d060006008015650031e08042080477d02996480d2080741b012e58821c0800b8d002d00800e5de924001e0a53c870000088030865e880046,
  0x8015910015a8808c0fcaf001780808587007f8080360473f40026080591b0030b880340801b6b0ecee080240800eef134fe880540801253031a7080bc0736480042080215b00ed5c80068459c800a60802275000a8c817c080142130dbbc82568251c800ec08002930ee22080360800199323b3c80d20b1550001608007130175d4808a41eef000720834c2b00081c800c03aaf400605cb6ec000c0977b9300002480140954f400ca01e6c0001eacb4a4015808016c308b9dc80181d01ec0066851078003c0572e00064080a691000948801e080c4910023c480d202182801b80806f4d00024882042bad40001e0397c4001c2c88fc0042080f52100010880540aede0000e080422f00050c802808003e504242c807e125b68003c0336c0003646bfe402f0086974b0000bc80780cd1e40004080017f02fa9c8018946f1400de,
  0x9f198007a0800a7502f38c806c4a3c54005e67662000ba05a8c400d808092830001ec870208152800020ddf540094b595840048080025f01386c800c5f9a3c006608001a300b8688014080d71100247080040e06b8003e08015cd0107d480160801d7500108080200816997000c40801e83de140042080003d0a7a80801617d2c40012080011b00e3d080020a40fc0078080277f00bc548024082e0930009f480361ace8800107563a80054080464300054081460803929015e9c801e09c78800040800827004cb08006404f7c00ba04df1001ca08002bd007cfc806c74eba4017208038e10005a0816808000b344fbb081760800dc7609c64823e994398002c02303000120830911000334805e0800b2d178890801a76249c003a080006110f1b88024080184306714080380800dc90063b080161bd14c01a008033470053a4801e08004ff21ba588010,
  0x800175046640800468b8a802e808006c508b5a882d608004a3009b1c809609465cd0000308008080007127fa00801c06c7c8000e11c49400640a60a6d00000c808a0d1430001408002a1086ab8803c095db7f000010804e8920c4000a0868800062080a91b005a04802207dbc8002011f3d8001e0801f7b002c3c82220801ca50023c88048080416b007c78806c08076db000410826a0800ab50a4b5483182cc504007c0803ebf02dd1480383c0d0c002808038ff000474800808028f70105d4808408002d70078148082080010100ddb8801808007135b840880860cebf400047cf0a40012108510000c0895b85000048800c08013f93554a0807207a43c002a0885f63000078800e11af0400120800a99003578806a0801a6b04632c80aa0800e710846408010080546b00c360800608002e35492648012358fb0007ed8ecdc001808021970029c4806608004ebc01ea880a4150cd00004,
  0x9f173c005e50c6b80014080010d00e86080400800305012c60807e0b5bb4000ece7e48005a8717cc0174080336b00bac482800805dd301956c8116080003526f380819c3174d800063c9dbc003208265c70009388022d52124001208008230245d0801208012cd02c22c81da08836ab00010880260312bc0030080a1b700058c80300800097080015b0905bd00a2021e08003004b038001e08791ff000134805e08008c3345450801e080007f01dab4804e164dd8012208258a300006481ba01b420007803aad001d6166654010c0800065240c84804a3fe8e8004e080450503514480e21776a8000e047474013226b74800460815205002f7c82760e7840004a0808d9b00458c801c9a3e540020048ebc0012080013d012a7080120801d4b02ccbc800629aca00040080001709efa08006080b28100144c802401af7c005a0801b730c3258808c,
  0x8000350800503083f7d008a2a171000ec9a82f801020804369002af480a608018d1026988800c0802c39092130801e0800083d72bfc8002080016f013210802aa442bc005e239460009229527c00400800101080055d01af95003605fa90013478624800f00800373080049d00bab9032406260000d20807a4b000d1c80101d36340054080006b0800071041f7d0012577ef0001208000fb00ede4800e1711d0003009b872f000010801605574c0060080657d00030c802008004c7005324814210afa00248053990006a08001cd6ebfec800e0357e00040080065b09fa20805608014d500736c819015957c0020078014000a0800083b10300802a6fe5d400c0739cec0060b41af4000c0800c07003d74800c080144500270c8060084211b0000b4805a081275b00016880500800071797cc880b4cb87c0014e0800ab550a81c80c8a0fe5c003008001d3080035500cd95008a0800c6d176ce080ae,
  0x80195100263480f00ba144000c07aa9c009e08013c3000e388004265800005008002e300c6a0804c0fbce8003202eff400b408140090001048238080122903723c828e02b1d001bea491d40052080795d00c7b0800c0803491003618807e01c43400020567e8000c08047390003a0807e08002b308c4bc800608017b9021248802e080004f080017f05b98d00d2081684900016880b4080004308005ab066d51008a08090c10002dc80321e78b8000a087eacf00002480360801ddb000d388008080052f481e08802a418c9400240802ce100419c82340808e790098d480c00832b3f0005d480be381ca8001a6865b400cc01ecdc00e450f71400940844cb100021c8140510e3c015c08295d300055c800a081ff1b001020807e284fac00540ac524005a0801529007bd880420801f8500813c801e0801fff00c4388056405cf400728f47480022082b6f900009c805a0eb80000de,
  0x800823004aa4801666ed000036043eb4008408000e90e838c802c04585c00100801acf1e003c8008080245f07166c800c561b5c004e030950008402ff08004808008ad0156c880060802029008744800608038dd00052080643449880080040cd8004e08d84e7000064800408024050373a48006169518012e019e34026a44892800040800dc7045570801813ee40006008009eb21f600801e080026902cdfc807204836004b2080006506519482320801cb50008b88050091a37f000038801e0634940064b47df4007a554c800030086faa500002080061802e400220912f0001e083c03d000414805a7075e00044097f52b000028800a0800a61485f1c802a136590000622179c000c31ef0c006608003b3009300809209e7c400400208bc00c803b41c005a1c5628004821ea38005445da200052,
  0x846ccf000250804e208f0c002a027ee0006c08003371231d880605ab3080022628f14025a080064d003010832808006b900a2c080146527080028141dc800084e0cc800d6080010115bafc80383c599c0036230e7000fa08007db1e63cc826c086afe10000ac8028080035b00acec80382913dc007002321400020800a13002ec080046e7858003e9a9a84008201aa180002080010f09692c80060801003005368801001e7c80032080577d00e014804601a988000808011590016888064c37ec00120080017f0b56808014080006116bdb8803c080430f00352080664f7a14000686d86800820800d5523a36c801411b2ac000482f56c00420800061080015b06c691003c08012c1024b8880660800ac1008f3482000ee8dc001006dbfc00aa080febd0015e88064457e30036041379003bc08519800280803dc9002478800e,
  0x8009890172c8806684cfb40026080020b0f35c08022080260f00392480baba6558003e080208915a1a4813c05688c051805dab4018c08029a100efcc800c0800925008fd4800a2a2e20004a2d51bc00581fb2640044080089b057224801c2b7c7c006e7aeac0002a2fd2e400f433dc14000eb7f8d8002e261cfc0012406458000c080023329a6908072080214900f32480060809bf900066080320435ac001c080496900d8e48026034c8800f408015410232b0801208011ab2ea8a48006032e2000145a6ff800dc08001b703528080200e114001ae03951c033653d22800d8080158f066df8818c1d1e7000e408012cd000d3881560a22ac000e32f4a0005208008e1001f2c8066080138b003690800c082eafb0001c880386f95c8000c08047230004d080660a16a4000a55f170001a5a26fc0036,
  0x93305700001c82c80e3e2c00c20801d6300596881f008071590025f8804e080b49500093c803208010af006ff8800c08000250ec54080340805789000e28801e124df4003c0800f67012aa4802a081d84300051080068564340068b961d4003c080029308db5c80be080009d08001c10a3681006e0257e4004ec896d80012080edd700196480b801e8c40032100018d06b9b0801c08006070c7bd880420803b8901266c803c0800cc72d192c80b00800647006334807608088930032d080260225c4013e174038013206459402100868e6d00003483ae0805d4f0005d8804615c02400240ae72c00140801b6501b0bc8016080713300024080140802da105e0a880420800599008e34800402e2b40024080a8290021e48006080fa43000138801e080b3f90002ac80e0022a84001603fed0002a27c834009e096a00001c0dd8f80078080110b24d578807e080170f00339c801a0802e6f0073288028,
  0x80062f003780806e080295d00866c83d208001b106400080405107800036080fa5100513c80181b351c0006081222f0000d8800c04ac400194130c58001e55b8a40010021264000e08000ad1a18e080180413b000540801b3b0111f880284151e8000c08001cd0089a080120cf23402820802d3b0005e881400f26f8001c2be600004e0493a4017408002f915f51c804404e6c4001e085356d00011880280800f17009948801e17fcdc01685a0834028e083810700024080b0080055d384fa0803a8d72cc005006739c003608021b5000ce0803004f600000c08009a3001df8800608089810052dc8006c53dd0004e6bac7c001c0800b9902736c808a042ac800c2032a04000a45a05000620805aa900080c80400800bc306a08c8032bf1cf8004c5930d00036593c7c001a08384a100005081d8080051b0126c081fa,
  0x9b416900001c807008007e10056f480120800511008850803e080023323e8bc80341f350c00440800d870c36a4802a08035dd00ead0806a0800239066c0c809ca22b5c0056080055100755880c61b0bec03c02d374c02fa034648006408010730101d0800eb2c00c0004d2d65c0024080eb090010ec80561455c800de0800a6f700cb480460800313005b50801e0807d3f00162c801410362400280804603000d8c811008051cb001b5c80600801933000a6480220801d1b1774f880ba080051b008afc804e080019900ec28803615f35400240802e5b0a293c80540800b470015e4800824091400fc09fe7400240be352100000480520800185026778803c080023b1b6de080360936b3500000c80244af5ec00183b29740008080443f0024c48010121b0c002a080c1bd000528803008005fb5ab1d8808408008530b739080aa080ba4100148c80220801a69007158806002758800a8080099b0156188054,
  0x80012508af6080360802f2900a674801e854da801943168500052080024b0a41cc83e40800de501898480145ca31400180b4aac00120894c7f00005880341f4100000e08016b506c5b4802a080105102a850803604c12c007c080d597001d6480ea080013908005bf00f3d9003e080089b014ddc8090412694000a08073ab0020e8825a5e1294006408005090cbf3480260800251080038f017da100060509bc000a08003c700c3c0809c08005952b8a68801210a85c022a8b5b90003067a4d0008a1327240010080006d08001011190dd002408004c1a51e3c804484d8c4011206acf80026081f943000604800a0800aab03cd98803e023354001e052db0047e7dba9400440801343000e9c803a833c8802b471a250007c08010f1003858800608001f3034b0c8062080b2f9004a08808208016a90263c480a2080478702df0080680296f00024352bb80160026718001a,
  0x38d7080074093d100042a7f60c000c08005ab029474804c0801ad500cb7c800e0820bc100044086ac080089f0d59a880140800097080011b0fd0c1004e0800e170043fc800a080009d08c5b0800c66bef8002c08046d500356080580801cc9007ef080140e4208003a04509c00200a66cc01960800fd10089b8800201a4dc000a02d870000e08010a5000fa4800a2c8fe00050760d800024080005313f2b8805a056edc000c4021cc01de100001d080006d150f91000c1005d800420801b65000d74802c080b49d00020c80280803d750008dc816ab5ad98031c92766001927e585c008c0ce8f400a6091548001e08007452911bc804208026c900cc7880327829bc00060800f0d13e458805208000e501d2448062048bc00022207f84003876e72400cc0998e4000608001d3024a18804001a4a800260811a55001f8480a20891a5d00005880dc,
  0x8001f308003550418fd005e08002e300bdc080600800d0f010680811c08dce49000068817208000bf0800239179e75015e3ea448004208030c70968d4822801affc01b60800107022b28809608445c90002e4802802001c00020800f31000fe8801c027510003c084547b000078804408023950024508028071e2000542e8288004808000e5043a288018080463900508880c80800cc702c0988004080008b182a60804e0801ff30033cc805a0802c350087f08030080103f1deef0807a080082360d04c8030594f040022080399b015d6880b00c0568008408001af1aad10814208018b900eb74808008044fb00b93c81ae080016708001cf0e8171015c0803c89058e18813a5ab22400601d93140052080f06b000b4080120804ac5000f0c80060834eaf0005d080ba08061cd00074481207ccca40014080c3a70007cc802a08009f5001d60801208182210014248100080092b05ef1480620212f80006087579300002c8034080f9a9003e9480142b7c4400b2,
  0x8000e908001bb12bfed001e0f98a8009a0807beb009e4c81763aa078004008005db13ae68860e6ee7fc00240804df9000a248042778ed000300800f67061c30803a080050b014d0c8048499d1c001e0e3130000c04e708001202c364011687ee48000a08018e50092048030080218500a13480b008002dd02872c803a035640001e080026900e5a4808095a77c001608000e9080031d01cff9004808006c5006c78804408002950190c08058080025f026d90806808004690e62408046087c3f700011480f80800b3f002cd4806c0803e4100a244809002ccb401aa0311c801800828c801320804855002b0c840e08028c10344d8800a080115f00318c800c4d99dc0030042084001a0827480004080083f00255080421c4b4400566ace80007c0800175094218804408000131a78008034080055185fd58801e0816b7d00009c80080cbd17b0000048060080187d00836c80160813fbd0001e08032,
  0x80029503b004803c0801e8f17067c801408005d51167448100080076112afbc838a82ad48002a081091b0008c4800603ce58001a0fcd040064080c203001b54801a08000ad0e0b28802a17d8fc001e347d38007e132a64000408002c5102144803e3ff028002e1a28cc00360800b9b004d70800e080783d00262c803608020c300b908806007b65800f4080079d0153c0809c08004ff009a08800e0800223501a3c80c0166f9c02d408084a9014cc480c808005f300740c8010156c0c005008004b1051cbc801008001cf0bc28c80c608c324b0000188024293280006803f29000c088e73001ba0805cc30006b4820408057d1001f4480d208003cb194e50800203c9ec000c8d010c000c0800b8d001444800a020268001a40930400480818e7d0000d4801c5a945c00480800b6500fcfc80125ebac8006e12abc4001e08006b9008200805a0801f97017b9c803c,
  0x800e755e6ae882e4080060d0ecc508228080002b05c8008036080010101fc04801e08013ff0026d88006097a2470000148078080115f006cac80460800043044d90804e085579b000054801a182b0000220803a0301b4ec807e0800223018e40801e41d6b4001a055910000c0801795002f18802808002f54e47e8803e042a3c00580801ae3000e64808016e874000c01bb9c02880803a63003b9c80820801145002850802a08173ff0002dc8044080021d080060700a475000a0cb8e00120080326b0044a081505859c001dc080acf700020881a866ac0800d80800ec300601880de080038b00cdbc8020080550d0238e4802808006cd00411c8026022810001c0daa4800da0806fcb00606480240800985003704800408008f500d704802c0800fb53fb40480120fc698001c0800593173880805a080024b008f04801802f244001a0f0128001e08027770086bc8450072d840066097b40004608010853a14548054,
  0x2164c002a080025101a390805214d4d4001434066c022c0802a8b0b73cc801432602c001208000e5095e00804808002d7156e90812c04049801920804c55038834806607016800220800f4709290481ee060e48002e0634bc004808379090007448096080055d309f30807286b7dc001808034af00492c80020d02280012202924002e08343d50004c880540800d1f04bbd0803c08140590001f8802008008c35bcb8880340801cb7001110824008297d70008d084080800a6102fd00805c080059903b548802a08e334005a4e26c0000608444d70001f4800a0800061b801a0803e080401b01d59480420800a8b023720805208001c1080026b018ead000e08469910000e0801299559c001613a9d0007808450430000608032ca294c001e750380003c336a28015c02a3b0011802a060008008011ab00442080660802e1f000a848034089f4ff00002480cc080273500a11c801e,
  0x8000ef080021d131c8100a208197bf0001e480600800abd0036a4818a0801391012af8807806eb38000c08003295cbc20800e660f140040051a74003e08000711fa038801e0b330c004c2088840078be75bc002c01987c002e0801b651d871080860800d85006db4807608001f77f53a880200803d7b04400885406c26a801ec0806c5f009ec08016cd575c003c088befb00006c80260800233006ef0800a08a922300003c800c0800755197acc80120c5d00000808140d10000b0808401b9b8024608197c900068c80ca080a355000fd88032055cb4001e086b39f00003880040803e810011a0800c06d3f80008089239500006880221e2a5400080a08a6b000014800408215530000fc80540801d7100fbac8144c5901c01dc08055270014a48004080aa3b00015c80601461b40078080019105030482460800be9011df0803c08004430066a8812680a6fc001408005fb092cbc80404219440020,
  0x235ad4002a08019990087d080460800821af002c802c858074009ad33de800780df7b8004e0800425032244811c7c4e340030178da4004258e8900006083960500004c81d40811ed900464c83906b03e400229c2658001e080091d1368cc80200800c2f010b1c800a08003a9182fb880140fdde00030080295d06e8008016d3c0d4000c080033b080045d00507d001a0847b800160800eb1006c84801808214c90012cc804e080026505079080ec0805da30020c881e4cbcd900026080015d08b4fc810e6ac40801740800529012fa0801c0800049862248808a325f74003664e0a800a8080085f234498815829fa58024a0f5f64002a050d000012080480100407480120819f210021a880e60800f4d006574800a025158009208006ad027f5c801008005f319b50480320800fd9037190803a08019a90050f480ba510f780092080277f019f64803a080263f0018f08098,
  0x941be000960379a40080080017b3c9d948090d79b4c001808122ab0039dc802a08008db2415d0806c080373f007618800408000ad05ee90803008511000ea02337c0018073f740002080696500a2f8802a080a88f0006ac8066029b2803960f4084026a080062f39645880b2da1fe4002408007ed00b60480060801b7f0645f0801808ea40002627c58c001e080121f0018f8802a08024f5050edc8036077d880064080276d04d3d08018080029300c780803008006df02d5a0804e49fb0c02c6080109300230880a2081268b000e248040046854004e08031a904d988802433465001da08000c121b88cc030080022328f104802c080325904b2d48012081cf5b001240806c144f88002ab1f53c014804fca40282049e0000560205c4000c08035d502128c80400545ac00060546f0002c3eb208003c08005d507c8e0801e085bdf30001fc8030,
  0x2b6c80048085bf7b0000788018043f9801441ecdb0005a08034d300060c805608405590002b080540808ff9000aa882f40871923000080826a0a3fcc03ae080c6dd004a3080be0801ab1000cb4801208397ff000450800806e1e0003a0a7b9b100000c803c0625ec004a08001670183e0801601e93c0012178a10000c052b78003c08003f101dac0801a1994840034130854007e080048b00a9f8800c080214104e390804e34fd3400ae252e580024c32430001808001070494a080421779e40002160aa8006c08a7d65000040802e080849501413c8072080010132a480800c224fe80138510b8800302ae38800cc08000ef080035901b00100540804945003948801a080dec004e08000657669288424974340029a01b8ac0014085c8610000f4802808007cd05e44c806e0df178003c0801459003140801608001b10111fc80143d04140106,
  0x8003a91ab518817a08075a7008f3480f208005e701d96080b2cc4b24018e09cf20000a080319900087c805c03d39c00300317440024038aec00580307bc00124ebcb800b40805ffb014cd080b6080a2d100050c801c080430700dc1480140804337002fe4802208004fd2f45a0802c0805d17006b38804888bb48006c080090503ad6083840800925001f488048063f880036590ee4003a020e98001e01b03c00480da454003c08f274027e080041b007b0883a80813823002668806608000ef4ed84c805208008db0038e8804ea4bd34003c0804553005ab480aa01ce8000520807de900197480425fc89800480800955446e98804808002a1b43ca8808029dcb800181000025821258806c0807f6d000a90801008054370061508054033ca800020f57c4000a0ad8b0001208001670800359010435001208001250ceb08805c08034370237508010086f4db000150803c,
  0x8008ef0dc4c88076080441701f9d4800808066730010048012081f9f70002c8804c08bb90001a08017b30010f4810c08011a1005e5c823c080079f002a1c808a0808eaf002078806003c8f800100801529004f3880f0080011b142ff8805a182964005428c464000e077a2004320806ef9002e648064081fac9000354802a2164e0002c08046f90004e8802408007ed0ccf8080300802a2f0009e0801c8a6768000cc9a11000420962dc00d40804bcb00125c8064080010d29f69480c00243cc004208ba76d00001880a417333000b40801e950009e88034326dc000c87e175001a218a9ec001a080045d08004a900eea9016c080124702a2a0818c07111801322aa6740008080374900097c806602763800281090f8001408002d701c790804008005db011eb0809c0259c8003c25ef60003801a950001e6ec7c4007825466c00ea023ab0001c,
  0x42608007213a29c001c080051501cb3c802a17b7e8026c33cce00040081412f0007e0802c0804193036ab8802a0800bf500290c812608192e50017c88090080026b0800481006b9900940800b1b0ff1e0803c5eec7800f808083ed000ea88048045128005408035990068c0809c08012bf004c18808e057aec00f22f5678025c0803091010890800e9e2714008a6a5860001608000a73091bc807e0802a89042cd8800608551150000cc80180a10ac002008003b901edac80ca0559680060039ca8055e2ffcf40002080622100fa58800a08033d300d8e4800e0804bdd000658802a080010d02420c801e165788004608017092c838c8044080041900bce480060f0e18000a663b6400780919a400540800c61008064800208018e514c1e880300818aff001948802a080029300d73c8040080052f0364bc801408002f907023483106bcae40168080021d089d54804a0801ef7000d188048,
  0x80038b5469b4829608ee07b000050827008000b3015f108006080468b000d84842c17eff4000c0800e170402a48036bf5328000a26769c000608987df00007880300800107010cf88042082df8f0000fc804a0b2f300028080016f0800373019021000e08fa76900005c8042080364d002f00807c080240b03c6788020081c83700161880580620b8002611920c001e08ed03d000050801c0804a81010188800c0800ad9032dc0801808000ef06a4d080d20807ead0001ec8054080150b002a0c80502dd3c40004080065b0236c4805a0880f8002a035694001808000e308004b101ef850108069abc00d808008cb0066cc8216065da8008408002f92a2e50809008001bb015e70803e0824ec007c08008711d652c831209a128000c0802f270064e080420e6f0400745cdd54004e054848000601dcd400060802ccf014800806c0307b8003008002872276088022080159100269480c208098b9001d00800c,
  0x146688009805ff1802100c243801de06e8d4020601fb70045c08266050000e880060a850c00300830767000164800a08038e1014808802408025070904b080060801f0f0007bc813838141400023e6990005413d7c80022080093518345c801e341d480060080c3130013f8800208029e30005b4802208000890806408062022b2c00820800fe9005448803c083311b0009008026194204009608001f76e36d8807608008590360b48050080f40d0007c480d20803c4301b2a880d808004fd07881884ba0198e40240302fdc0090b207ac002c080305500394c8034019dac011a0819d590016e0801e0804d5900072c805c080155f007ec4801e7bccb00046080028d18cef48008d2f374001e0801387007a18801c304260003c08096a700511880020800c6101c25c800c0d5db400400eda14005a764298000e17bc4c00a2023e28005e,
  0x8358eb0003c480427361800016042cb400500a6f64000a08af67f000060805c0801ce10798e880ae0234ac01b008006d955675c81081380740004080a9430012248018099033100000c801e49cc680030cf30780002038d140016080125f0043388036081c28300026480b008020ab03e3848010080ac15002904806c0801f01005d5482ea0801241006580815c10e928001c386fd0003e02210c003001acd4005e08001398c3238803608921bf0000e4800c061c7400021d1590005a08005d100bcbc801044a4a40054080039701fdf4805c031b4c012a080229f018c78807823a2e802040cfdb0000c08001a5080026500a0c9000c06d8c000065e0c14005c080151f001b948030080021d3b90a4800601acb0005a98c594000a0468a80012082543500018c806228ece0000c67c29800660c06b1100000480280c11ac0012,
  0x800cb906be78801608190fd00030c8014d0fc6400460807e61000ac8803c08030d1007620807a3d93cc0010081568b0000e4801a09f9829000008801c15402000c804af30000caf56e8006a19404c003208024c5001180833c080109d019c28802e0801619000b4c8032080098900a3d8801008a143100007880541147800036080ea710000fc80363b7d68000c03a350005a2ba01c0050085120f000094817208004eb00649880c6080696b00399c815c080034700c59480fe08005cb0daee881e408000d30f3630802008a4d0003408000a7080024b04b04900140802ac500058080340abd6800180800ef961f99880c20bce84002a196f7000120818fc0076080064d015900801413a128000c08033a100a0c0801e080062b006b9c810c080023b012c3c80b60813ed3000700801008001750257a080365bfd34001e080a7d7001548804808717a100013882fc0b3ed001a8045ea0012e,
  0x658f800502597a8024c156770006a02e2e40074080037702abb48028031734001e01da7800262062c4004e0800d3d1d2040803408017a500e7a8803e080f0a30023e4804001b56400060803afd051ed0803201be24004c080006d07e234800e08023a701004880ae08018c70659fc802208040910019088030080807700ebc884bc081cabd0006c0804408042e3004808804e11f17c00062a5c9000640883bf7000048800e0c67807000004801e0f8b900054080160f000ef8804c0800acf006e1080063efb7400300c3084000801a5040018078cc40046052908001e25ca64048c08066470017948014080031d00e26c802a12eb480018086e281000068803602eccc005e2800007615c9080200800371006af0803608033410058c48082080010f08002c500d1a1001a0805a670063bc804008005650e77748060080019908001fd0137ad0032594758029a08000ad01462c822e,
  0x8002f500b140808208001f338568c81220b1b3800be080051108d9e480509bbad400300805903007d44800608029ab0107308046105624000608cac7f00001880060808fb700021c804a6b45d800280807dbf016938800801bf68002a0c312db0000048010268284002003dc64002808c43c00aa0800e21001d80804c080247901e978802401f620006234ae34001008008ad483624800618e3d000a81c812002d8080346d0014f083ca0801b2f00972c80800804b3b0014cc806a0849e770000d88030080f8b300493880ce080032b0803fc812c080391d00c7e48036080188f0067a8800641bb7c0082d2b718001a5fdf64003a080049d0e0310800c0f7f38001409003cd000010805e0805dc101380c801a08007c306026080a008300d1000060802408790870000788072080395b00843c80e45b061403d401ce0400100801c55000aec80060426d8003602e4ac0042,
  0x17fb9c000c08040df00728c8010c7067402fc52877c0486088e66f00002880368e1224001c08098150021cc80b6029fc8002808016971f83188024080006b080011b6d8b7100b62006bc0034176a6c00263dae10001615bd9c00180359dc004a0801c13061c008028080020b0b41b0800603164400f6037248001801a9e800180806580008962008001e080051519a44c8016080e58b0007e08044080543b0117388064080004306a3b0803c076db80026080135d03511480489294c40070080010d0800373049a9500200327d4000a04f9f8002408013df13efc0801e08013d9078fb48080080020b08003b3034dcd0004081aa2f00009c80062871300048080026b8aba6080f0080006503b10080360800107066a5c804e08003b900b14880123b23ec002628400800fc08002ef031b50853a11dd4c00368f19b000106066f00066080028d04b21c80c2,
  0x8004d500e498803454ab90004208019fd00cce48078131034000c0800683017fac80a20a32600044080032b069a28800a080002599f804802a0800e4b004ad08038542d80002a08020e7033a54805408009eb02065480585ef5fc00080803c010208dc802a065690005a82f97c007808003e540e9c480100800af304218c80422eff980014080047f32ef00801802f230000437d808004201b8c4002008023d5042a04805e0800da3007a288054084564d000120800655d34c00f005514c014a08009ef01236080d808013192395b0818690711c04f808082150033fc803c0801459060744802017e7b4000408005b3075294804a083448300016080c6080025f03e92c802a080083f067040804c08001a5080024100f799000c08002cfd2ed3080262f70bc00060800bc300545880360800083080029501f3e5002a08270800220800f471c0f1480c208000890290b0802e08009f70573fc802c0668440084,
  0x732164000409114c000807213c0004047fac003608013931de920807216aa5400f808002bd059c2c811a081361300018880fa0807fc900da7c800608096fb00040880860d0de4047e0800cb5015690803e4698dc00e410000292289d4802408142270010fc805a46fb50008208aff97000054800c10908c0032080011908001eb013511007c080179b0114a8805008006550d5b488028402f4800ba0a5a8c00b408032f30328d48084080059f0039cc8006080069d21c498806e08011050027bc8064789354007e046f6800120800ab5c53cac806c08ac83d0000b480202f9cec001008022ed005964800608008230076b08024083d2d7000168805a08009550107ac804806ebbc0012080002f381300801808005cb1bfe70801207323c00120811b1500025880140800ce5005d20801e08578c002818eafc00f209a683f0000108660082a4190008f0810e08011c50197a4802208007c3010ad0805c,
  0x80011590635c80f0080011b3fe56c805e080155f0103688080b1c548000a15fa5c00021b2800009a047a3c01680803cf10005c4804a9d7278000c066d7000220800d1301788c808608007eb035600803c06f1b8033a0af6ec01c201b4500018080524b02e620800c08004ff023f888014093cbb50000208030081bc73000340807e084effd000164801e027a28004c0812f350027f080180803c1f03a44080ce080067f00b2e48024080096b002d8c80284c0734001e08000c102931080186e98e00008769f100010024150000e0806aa3020164843001b78c00f808023bf0025fc80a8080139d009574804e0627f800100800257034278801a1113040076080055100526880540800e59698910805c0801c2b019268800a14c46c003808cef05000014800a0801ec1001c20802c08001cf1269b8808a08103db00034c80a8082be59000064805e5398380060080dfc7004a88809e,
  0x8016190084dc804807001c000a076638002a0806e4500032480a207dd00003613c8cc007a05582000ee9733a4002c080c25d00962c81680800de500ae2c82fa0243f8018c0801ba70274708012085be610000348006036c200010a5b0400018080392300b67080ce0801eef0009ec82fa774f80000a62286c00240809d5500096c8050080037306dfdc804021da9400420870d6f000180802a080f0d90034bc800c9282e4008a08000431af4008080202300001608000df08004930382d5001208002b30ae03080020803145004984805e080057700a95080e4305da8019208017f30774b4831e0827d6d000738803c05a21000300800761005910800801b7a0001e07ce44007e028148003c08024f70a1cf080060800d4f0060f4806605bac8002a08139c90008b480420842ea1000280803408092d70012a8805612ce5c01560800e1d00bcc080f408027370118688092,
  0x80143b0458e480520679c800b4019bf0025458daf80046b12904004208503800c271be8c00540b738c0006025520007c22a6b8001a08006cd0068e4800c0b5c8400660803d7500d2108010080019957555080d208029f3005ea4801e08021b3000db0800e08049d3027d6480700800869098f3480060e2ab8000208b14a500001c80ac0763ec001e08001150126f0803c08f1780008697718004253e14400c40800449006fe48050080594d000f94801c64785c017008000d305dc1487f0d503fc002031aadc001212f2e0001601fc1400080800ffd04373c801008014d50126fc80361d5608001409241000340801307000c78801a08092cb0007e4800c08647dd00004c80340825cf70001ec801a0920e0002220aa5c003008001d3480d44802408001fd08006ad00e3c500fc0801127005dfc80308f72f40024249f9c002c,
  0x80163902106080424024bc000e152b0000780bf4b0001008001a501c350807208003e5005994800c01c23c00661ef5b80020080a0b50039288088a4f358002005fcd80078085a7f1000038847a01ce5c04ce03c56800660a067c00040800c073583d4809c0dce2400180827c5500084c800e080078d01a14080041025880006db594c002008021f500224c803a0800823080538802a0800e2f011db4800208001a5042f20801208c2521000014800a295f68004e8c0b44001e136c50003608001af05ac9c801e4ee0e800fc0abf3000080800fa130f620805810545000fc08031db001ae88044080bf5f006310803c091168001208180ef0007348084080048b0041b480120b5867f000008801608011451b1b2480680800f0d00412c814e08456fd00015080f20901aef000014801e080020b383fb080520801a89008b1480c6080001308000b566d5010020080109d01ffc08012,
  0x180770004c0802cb7000bb88032031f9c0004080509f031a0480300803fdd00348c803808002d7442c4c807208028ed0052d8826808047830059b881ce4101cc003e08f950f0000108024080049d027de8802887a788014a46b8dc00a232a1e000c0044be000c608c84d900003c80e4080035f005634801427a88c00909f0a54004e2ddd1800704a66e8001e89184c0002408368003c081c5850008f080189edee0011a0803e110106e480ee0812e0b001830808c022d68002408018430721d0837808070ed000440802a1d9d94001808d95c008208006d3005388806e08016db008f2c805208374e30000788084080055d00bb50804e08005ab0bc994808084f28c0310080078d016f2c801a08ea7a300004080163f6894002001c04c000a080007102dfc0800608000c10ae48c8074083c14007c3b664c0002733430004e0801517009494800a,
  0x80360700ccd880721465bc0018080006b2b99d481a608014e7086c6881b08ac4580172021054004e022a8800200800d3f26060880162b1064004a080a153000788803c139f10000a0c465c021e080a2f700d160800c812c18001c3dbf3000081f2b00007c084efef0000488024080016f0261c0800e53acf40006084458008e6d3d64008a0800de709caf8803608027170064bc81ca08099fb001a18810608001c9065b5c802609b4b0001c20f62800420fb604020442e7e401c4082a7990004b4800608019790023f8800407719000920688fc00900821535000af48034080006741f28c807246dbe00032bdabbc02ca0828835000748812c0804f090023b0801e0801f7500c9148052030330004e0f0fe40012025ad0005433343800ce06101c011808000f1080047f0320dd001e08001393d51808062ad153c0006,
  0x2ef38001a080016f05f84c802e0800a21009678804808030c70007988030080002f04d7d88002080035900a73c809c27f7ac000c0822c5b00008c8048021244004208000df08001c101eee100109ced00001206da34002a160d8800064df27400660cc81000140801a2102ee5880d00a7328001808034a50828d8802608005ad011ad48250080098f778f2c80ecbee9340004810d1400120804b6d03c498807e08001e7630cfc814c0804d0f005cbc810608054530002b8802434c020008408007d30115f881581fbb0801e40802d1d001260803c829ea8000e08027a7000f5c80640871edb0000848032080007f080010f0e4c21000a90873c005c08015651f283c80a003551400860a4e53900000880180800a398e7d38803c08029030039e080287015b00044050758000a1a28540090651ad4043408002831225648012081014b000ae880240800ffd07f10080240802e010424788028,
  0x158c8c0004080ffd900018c8054080046301c1f4801ad29a18001e0803b7b00049480163cc3f0000e1b619400060842fb50004d881b0026b7800120804bd900f9c480be080e8db0037c8828e0611c40026070cc0000a0a3bded00000c80080915561000014807835a854005a08c46e500002880180800fd300e37880224244dc000ea2afe8006a37b8ac003c0800f171be904814a080015b015b8881bc06c09002d808063e901dce08030080345702c900805446c2f800240800c3100d19080180800b47006ca0801c08007132887c8802a0805f3500768c8012080007f08000c51f4cd1005a08003f1088734804e08020890031e0807a0817dfb0006a4800ace57e80032087f7f300008c80300fed8c00880ec1cc0078279d14002c056f9c005208033ad000ac8824235874402fa4f8ee000ae0802e6f068e4c83a0063a44001e0596e800320a552c002e,
  0xc5474005a83a2780180080a93900bf3885143c1560023608001070c373480720a62a11000010801e08001e70119b480941da09c0030080048103ecdc803e080170f03ed50801c08079c90017b8802c08007450086c08028479d30004808506690002a0801a5e103c00ac080133701350c801a080004f08003c707bc2100660879601000104801c022134000605fa3000320803ea1005f6c80061f3ba0000a5a551401260444c0000812d8500012081d1310000dc80340230c400060807f6d00a6388006082a75d00011480e40803aeb0011dc80265fde08005208020ff0007ec800604d8980036084c9270000fc80507db0fc02a60800049c39d3082463744f40472080001f080008317ca01000c0819345000228801e1bdfbc001a0800757002d38804c3ff4e00008081466b0000b08058b8e660001e080028305706c801e08016550018d880660800eb91397ac801e0ab2a00002,
  0x88c92f000034803a080009d08000bf0440e90020083284b0003f880701b2d78002408b470003c33b14800e6082b35d00006480160614a0000c172c98004e642ce40006080011977d3608048545d3000c602cbec072c08014e3011d9c80260814da30023e08084080079d0c85e8801208004d5136f848064080da77000da480126d5d080072308ea40024080017b65960480680326d400060e830000040801a89041bf8803808004c1005cf8803008001250116f880245e6a20000677dae40094080025f1cd3dc80ea0800971045978803e82ee9c004e08fb400006082c4190000ec8024080222510c60c8012158c3800426fd90400040844c090000fc80440800ceb084044804808000bf08001a5012dc500060801d411b78c8800424a7d000bc5caff800660c6afcf0000048066c72e80000a08015670289148114080040728c1ac800853110c000a0801733002be08032,
  0x625140006080007f08000b307d3e9000808025d90786e88088636cd800600857aff000078804808a48bb000018804e0805585002f9481942c10ac0006080ac61007aa880360804031007d84801c080048108006f700393d00200803cdd000484803601d7880018080076d0149a881ec0c6e90030c0cba8800720753ac0348071ddc00040801da7030c54803208011d737da68801c08059d10096008008211730002e028e6c001e08d3a6f0000488036080041b004c14804208006fd66c888806c9b4570009c08007790b87e88054932bb000d49a4cf800121d672c000a07f77000120804f2d0033cc80260963e0009008001b76b1c408094080ef9300412880180809de70060788038024fb803fa080101f28b18c80b01e190400a6364ae8002c0800425b0de8082560802d1f001014802008042530008bc80d21e2590004e053e3c0078053d5c00060ac4f80036,
  0x64528c002a08000a308000e5015b31003601a5940004080094913157480543f993c0056686af800b82cacd800442ec1b001a8080264b004020828a020bc400600802a6d01a7ac810c080771b007af481be0d6978001002bdb8004e098b1c100000c800c080024bb8ad6c80c6081572d0003a8801a025ebc00d00801e2b00474c8104284944005808001cf00d05c802c080022d08002a500acad003a054840003e046a5c0018071e34000a11ac00000cbcfe080026a5ae1c008208013690233b88014b2c99001420731f400b625778001c80800b7b2ca770803c080016f07d918802208006410756e4805a08009a9694f80812808003a12560f0819c080004f3adfb880140df9d0008e080009d0800355075b050008081ace100116c802208056b100216081f82e989001be1e0254001c0800095228aec80260801d090714d0807808000fb00f280802217174400b4,
  0x2aa1f0004e0800ab53686fc80ac0817d89000dbc80c6066030007808080bd000d20800c080141b04a298802a080614b000e048140d9c93c017a05c98001740808927003a78805408008c30023908064080017f0c5748803e08004450034e4807869c2ec004669861000080803e09063b20808e03e544002ad4ff70009808003f1393e80810c080e1010004c88170080c595000848803008067810004b8801605fba4002a089b3800606450a8008c08620b90000d0807c08008f9008da880420b382c00720800097017b50806608140990000cc80264b132800a61889c40006080004708001b7033c010008086baf10000d080600b3170005430f4180150c2c8a80324572d200028573990001a3527d4030608006d9003230806c080074508f7288028a736b800849c6ea0002408016bd017da88006b654dc0072365868001411bd80001e,
  0x1e8e005ec0803f5900040880420802da100a9ec80a20800449268b0080625732bc005208f1b2f000018804e08044510003fc80c8ae7ff400a20800ef93f29788006086083900019c804608000df08af908032286c1c002e080083301bf9080260800bdd008924802408115b1000314800a0800655670f38805a08016b5038cdc803804ff1c001208002d7035860806c0abbf8003c0801fbb055690801e080abc1002c24800c0814def000bbc801222de18009a080100f0890dc800e0975c8009a08007db00a314800226fd50024a080009744979c803ed5b9800016080188500a65c805a080049300306080300800b159a3ec080322dc16401060800d550216f080da99787401ce082930f00008080400837f33000600801e0803079000534800e5c2e080082080015d1f7cc480029e3b6000d8a83a90000c1e204800244e3f500088080230b00198080e40800d2100a00880420802867009e6481b2,
  0x80485903b92c8010180000b93f1d48018082f51300011480427fcf38005a070cec0032020da0000a0b5284001e08000c108000e50397b1002ca96b08019e0801e71043504807c02679c001e08152650001f88030080bb3d0054d880180604680044058910044413a7e8030608034e1000df480340800649006414808a080052766f360800c0327a8001e0800d8b300b4c8030082561900018c803e15f6d0004008002cf017f10802c05a728000408014e30320108084080d15d0054188062080b5ab00b00c808e68ddf800060800d2d01b594801e0e51a000b60c8d64006404f6d4006008060850014c48006161d600044080021d03f668801610000530dfbfc808608004fd0090a08040080033d01b960801e02061c00060801b41000a98801acf271400241976fc005808f1aff000024800c08014e700120c801208174d300057080860d37e4013cb3913c00e6,
  0x48ddac001208007e10f2130800c080535d0005288048080017508001c90133c9001a0ba6b13000004818a08004eb0070e081e0891960000c072d68003c81e370000e15e4bc000c02d3ac007297aa88033065e618024cb76f40000a0800a670259d4800e0802635025090805834a3a0003c08019b101a0b8803603992400da029ed801fc0f53700002080fbe90019f480660807633001d00806a0808843000564801208596800180800805216018802a01d0640024030ad400020806b05001b28803c08005951473408010289620002c0800a1369fc38802a02531c00a608003cb006798804e082fd490001d480ea6421f800ec6e94e0001808001513f17b081f00800071080069d04659102cc1d1b7802ac0806f9b017fe0823a08006a17279e4804008003711648bc801405186c001c0800c0b1e5424802ad34808002a420d5c006208001750800239013ca1002a,
  0x9290d9000030800e08004cd0800607007a5d006051991c002e0807973016b488066352f74009608025d9018a808030080013d18f060800e0804a5d000ed4803a081b10004208001af08001b102049d00c00800fa10017ac80b60806113000760812008000c7080010d06c02101da0800167069274810e0823da10000b0800a0b1b1c00060801c33001d1080a80810003000120800c080214f005a7880aa1126b400520800167080025f016ef100560809b6f0022cc804620a8e80006080999100066c805a0801c55028008800e06c57400400bfa0c000608000e51abef0802c1fd2d8012c084748f00004082b8080236b0012b084f808226bd0000a0801e0815c6500080c80124f9780004008000df080043f01a701001a08012cd01169c8018081e9c7000094802a080145900a08880760804e17012abc80240802831036c0c802a080de6d000b40805a020634005408004bd60ef94801808001b7066edc805a08017cb00948080180342900024059d48002405b7400006,
  0x801e0b0007f48024080195b03b7bc801017a78c001e08005a7082e60804e06267c000e08a125d000068802a0429bc00240800e1d00eca4800a080b26d0003488014bd4f70006c080076d101d388042080d51f0028f48030057e24012c08041ab00178c815008057a90023d482be0800d55004f608082080052f003e1c82be08000d3057ea0c0d8c07590001e090cfc1000024805a080004367c800801a0800d13375fd4808a027cc80084480f100040080139d019590801e60c114005c57b8cc0022080c3cb0028f8802408004630e2b3080c059be9000380803d1b000440804202c7c4016e080132d0017208076080177b039edc8018080378d06a7dc8026080074b117bc8800a080064700bd248012937d4001502baee0009c08001a50091c8803e07357400167a3ac00006080f4db0016bc80540800a930a631480421b550800260cfa4c018c091167100004c808208001a3080061100d9210078,
  0x32190003e02de5c0064082e92700006c859c0804d95001da481ce30a8b80048080299b00b528800a7e069c001256b710002c180c98000a0372fc001edb3b580042080110b001a7c8008100005313294480400890581000054803e08aa8af0000b88004080341b00d41080480800eb90c8be0800e0b8541b000004804ca9fd1c00502ad8ac0022702bb8001a080146b000e74803a080ae6b001e6080240800f1702da68802c08000fb13720080660800c952af56c800415a3d400122fbd58003c7db1700008022d80001c08062fb000a08800e29f18c00060880d7d000020807e18c76400300367e400100734ac00b6030ae801cc0767a000ae080254b00bd3c82b2083bae90001208300080463d003ea081c80800199080021d026491002a081c64500099c80122de988004a07160c002a0800a9f6acff080121733cc001208000a7080013d1b82a90012,
  0x1f9c04010c0802b8d00498c817c06b0ec001e080011b019f70806053293000360805149007534802a3d91f0002e03b04c00a208002a1080059f00fc9100020c4b4c00360800c0712a5e08006309a0400d208009ad03fa308028080013300cf6080923f172c000403600c00cc07c88400680803c6b0005a48138080006b051dfc80284ee64c001e08009552d2c708006082a0730005dc802608c677900005880340c4ef0002a08013c3066a74807822de5c003c0ca41c003c08036b900381c8602080042d33aec880480801f390038a8802e05988c002a0bd768004e0404c4001a0802cb70009c880100804555004218801420b8400022063264002401cf5c00085fb774006416d82c000c08461b700012c804a2dcf700058081e75700018080240800f59092f5880d41125b0005409ddf80204080043f0064a08012080a6df0016248016,
  0x5583c010a7ae61000820b6f4c01ac17f644002802eb540062086245f0000a081a21569fc000c08000f1080019901c3a5004402565400100800dc70c1224804a2e5908014208020fb008dcc800208005777b16c0801e080d171000e1480420801541000d008232080091d00459c812cae9804000208002e74da7408016081715f001584809269b950001e374434001c8d2cac004203f3a80042080032b0ba6e48030256644000204c2700034096744100001881220802851000f1c816808b6d17000044823808004d56cbc04800804366c00104e4674006c086b6b700008480081861f4002a086432b000098802a07e58c012a084aacb0003f080060982440020b7190c002a7aaef00024080075502454880341da24002607727000310080004913d82080240803df3000b28801a080f1ed0016c480406ee08c006e080110506c8988006,
  0x8008e9005a9c80aa0db638010c49fb600036081215700069c801a08003b9234100805e08019a900129c800e01f5f800c00800c83007918829208000c7143544805c08149b70001f482a00804e1d00376c817403b02c005e615a6800360849b070002ac801208005b302c8f880660801d7b0520ec80240809e0b00059480929784a0010001a5e0012c084b0df00025880023744740034080025103ad6480501ff4cc0006044570008a0800eef0e9a1c80ae080070900c040800a7f8354003c08032e906923481166812f800f4081755d000ba0801408934250000e880725f33d4000a06ee80001408008ad347fa8811e08011050033fc814a0801d89028608806808038e300cde8831008b22590000188002080dc9f000214805e2eb768003e080abd3006a548012080006708003fb06563900a604f53c000e0804109039d308046080c4c900141c807835da8c001a249e20001008002ef5a8700804e,
  0x52093c00be0b9b2000381485d000ccc243f80160416838002ab876c400600805b3d02535c84ac08b684002208021a10037f8803c08020ab0e5710802c083756d0000f8801e123d6c00160801ab90014108092090934007c0808dad001e6c80440802c23004edc810c0cf7ec001208007ed26ef50809008018d900c1b0803e12fb0c00e46f2c7400160800d8504a280801a080163d002f44808e0800a75a90d10803c03028800020c44c35000004806a1195e0002c080036d01203880b21f623c00140822fb100052c801c0c5ea400de3c514800200ace0803f002b83802b863ec1800280800335106de8800c080bb9d0002d0801ea7a86400261009e80046162444007801e0e4003e6bfad00046080072700201c800e081186100498880540801c4b000940804c144d98000e02186c001e092fd3f0000108022,
  0x835c3c00c4026364001a83c3e000721bf3d402520807dd500245880f0270e1800640800ae50242d0803c08397490002b88018874d8800144b7fa0007611e02c000e1673c80060344b58001e08007c90a2e54802a080150b00194880700801843006c7880360c99e4000604377000080801e2b00146080c0ca8c20002e0832d5500012c805a0803745000ff0823408024d9051678801a080224f00d69c84620803c4f0009508118080351d00468081020804f6d003c3c801e080003b08000a320b5c100206fa100003a683184004408025010246c4805207b2a000200800191021fe0805a092e7c002a339c68004008093dd00ded8803e080010d00e09c803c0800a97016c2480581b126c000608e341f000018804e0800097039f3c80600811c2300330c801a084a6a70002c880cc0800d2b001c40802a628004003a0faea800140805281000b50802a0822cfd0001048030,
  0x39374001e080417b0003c8807835de980022080074b005c4c804a08004077d48e0806609c6ac01e618224801a401d74000d0080035f00eee0801808002c501ad90800674ac9c002a1772d00002080051100577c802a08008cb058858804c0803d2d01d2e08020d5766000880802a13007dd0808c080139f06cba881004fd44802f425323002a008004550588308048080024b08004b1012181000e08012c100f6c4801e424a38002a164a7c0064086da810000b4806e08000a3223c108016080033b0bba6480020800ac11af600800608068690032b480463bddc80012089e5c000e09ba0630000088078b943c8002a0800dbd08a2d4800608016ed01a1f8803c080000d1ae1e0803c768068005208017e104814480200794ec000a3b6b5001e608b2b7700003c820a3d893000980803701003e2080543c1808007e08004cd3fe5cc8012082a109000368800c08014a100fd008072,
  0x20a180014cf5480004008000710800101c9e401007e080ca9f000f248032080116f005c6080302f1640003434054800301af4a800200b4878001e021194002e08000c5900f60803608ccb2900005480442cc9bc00f0089490900001c80fc08015911231f481a44751a400180dc15c032e08000430b46008006080364f00321c80421034d000300800a4900225080140800293013688801620055c00cc08006fd04e474823c08021a10445fc80fc040e7401a2080ecb9003ed08008080fb750005e08046366cb4000208001cf12cb9080120810159001d8c804215daa8004c76e7b0005404eeb80030058d5800de08021e50568d4806c028fd4005a0dd1c0003208076c301975c804c466d3400a41a60b40136d872300098178be000120f1334003a08007c319be28810808252e5000cd8806c0803d03001ce080b49f3588016a,
  0x8100ab002cac800e22e1a80076b7f8f4001e080eae50014a0803c080029504b348805c1265f0006a080005904005c8068180000d13246c801e5cb030004608009f7002394801444c1ec011e08004430800821004fe101440917b3b0000488182080fe2700226480222be570005c4c2488010202c714003c0801085007c84806008db76900001c80e201f84800780800925050d188050431fd8001c08000c50221d08060392df002f40804b49015378810806c19800b61ea9240036da8100000408015c51c9ae88048080114704af8880180b758802484dfa2800fa095bec00140a2c3400700db1140018058b6c0056080968f000230807c6fb898000608ec0ed00003c805c080265909143c802e38eb4800360801e6d001e84817a0814b4b0009d8800ea0e80c000613f79000b40862e4f0002088036080b40b00285482160802c39007ff080c4,
  0x217080020c873b800a60802fdb083c34802004b69400a808041650006a4806c0812f3100067480220816a59001740802402d91800ba386ab4008057412400520800355be7160812064926005ee0808d710003fc8086167cf8001c06330000301e3de0002c080715f00752881180835ae900040880360804f63000684803e816410001e080360700bdec80162a9138000808013af071f4880640804e67000c3080261aff6c0016061ff8005a0800a1f03915c801e021048003c080005908003a108f9d1003008003372358308032086f29900003480186abd0c003c080032901013c801e1a454800a2d897fc014e085d8830001088032042cc4006608000a708001391655a904c207651c00641a802c00fc06723c00f0080176302da14809e08006df0176f881680fb468000ad7cb14002c0816bdf0001c4801208002f502aa5880043154500036,
  0x8000d3045c9c80b6080058f003d4080640833fbb0007f8800c080023902dc60807437305800100803dc100127880c20800cb501261480f02b7e34005e08016d9019ab880d21c5f5401b04518e404040800481147e1482565aff00004a0800a31001b7c80040800a2100795c805c0232e4005408045c700098c8046180000b56fd78801e0801163002334812008022730affa480380fe62c0006100010f030080803c0800295009e78802410001a3011440801608008290022d480740800665046cfc80a60885600012080081500818481980801d5300666c800808009f764696c80480803ec90027c4800c0802da1027c74805808138a70021848026080115f023498855c080018d14c3a080900800ce312438080180da730006808002bd0243808012043bd4004069159c001a222518000a0c8a3c0020c327640042268f1000241d9a8800060802965000d0c80d227c568003c0801ab10775608034,
  0x800049080004f09d0d100f03f0f70028208007272b6f3c80c608001b7026200807c0801f7b0034688086886444002211bf68004809c4423000018801a08130b70001f48082080a9d900069080180800d3d0027c080300802dc50035a080321364b4006424f26400840803929049194803608010912553c0805c059c68009a08016e500d07480fe6491d8000429e53000240216a800380bbe88003c08012cd00ac60803008000bf08001990211c1013e08050a1000d0c800a080022329cbb0803e03269c004c08030fd000804801e0800b7b0136208054083b8cd0001c880241a6d90009633ab84004a8fb3f001020816009001f54803a08070cf001458802a0cf6fc008a0800e0919f350818801b1c003f6280214005a080f02f0061a0806a2f79fc008a0361f800240eb4d0003209b36c000617a98000160801d9f1a504480b40800bfb008664801a0807f870034488046,
  0x80078b5d482482be080018d0edd8082ac0801ce101bc78802a0801db7024234808608006f1193b688072061a7400286e9fac00500802e930ae2fc8172080373f0032d08236b2a6a400060d50e8000a143ebc0020259cc4004e08019ab003908802801d358001e13cb6c006880f88400420802897002878801e08007bb00382c800a08053f30142f8802c2e876000065795cc0052080092302d1b080800800c31253eb0809a080b6e300035480244e20dc008a080daf5004320800e080d0ff00070c8048080125f01296484244c31ac0090297e64000e085150001c1c018800682561180006075d64004808152d7001b74830c080f175000d1c81c2227b9000060b6bcc0010593e1400ae277d580002343a8c001c08005c900d64480480800ffd0ca56c80360425d000720802f4b00d53c80188454fc00d408006d9006b148042,
  0x1ec240004a0672a407680800611ca3cb4800a7829580024080187f03d38081a0085340002a01c004002a08c25a30000688004019a7000200d1330002208023f90b1cb480606a5a2c003c0827f4d0007448050190b0400340800c25163a1c8012140898002c0801ae3005dd08078080d979000760801e461174001c5bb90c0006088118b00006080840808461006f18806c080215b00480081920828cc300099c800e0800761012a408054145468003402f850006804e4a000401460a002d2080baa100053c805a0803ed7003cc880ae084d78f000094826868bdac007ab0c03800ca08010a51888bc802408002ef1ba0bc80ea024828012808002d7005758801c0820e550000908020080260f004010801c08083ff0001c880540800fd1095a9080421edadc000e45a0f000060a18b40040645f5400020802bcd001b20801e92189c0094,
  0x71d7f000480959200066081167d000e6c804e01c4f80030080575f0043b8800a080692f0208bc80145c9674002208000b3034818800c08003fb0075c080062d864c003216a030001e08eafa7000014801c077ff40020080095900c90480d20800d8d06150880ac0818775000120808c01de18001208032cf027c2c801608002810800443008e99005008036ad04fb88801004fba8004808009eb0121388078080095507285881fe33e334015e080015d025e4080cc080026b0a8028840e0807e2f002bdc80520801aa705d858803c095575f000030803c08005cf004608801208116a10016ec80083b070400281b63cc00200800e750013e4800c087df03000074802838c9c4001a04076800480787b8000a0612cc00ba0801f67010200800e0801c550b4254804608022e50975a880200802c870afa688012080062f032d04801c080162500a794802a080050b005f5880388f54c80004083c79f00015080d8,
  0x3416ac000208030d103b308804001cc68004e1e620400501bbbdc0042484528002201f80c001a080008908002390e39510070080004f05c490803e1eae0400060ab3580084336da000540800bf5012d2880c629b39400ee75c8d001c40939c8033c082fc0f0007d0823408002a578cc28800a08029ab000bac803208007c30cd3308012083eb6d00023c8016080092b522120807201d91c00660800b891844d0801e08008ef006b1c805a08002d7c50580801e080045d008994800808533ad0001348042082d47b0000b0804c080058f20479880085b91d8006acd854c00180936e400680918d5d000034800a0800b1b008be0804208001d303a254800208001070f4628807c13176000d82548b00014080654d0002a8805e020fdc009208001f301cc28810c165690002c080015d409858801002c74805e80798d800b40800aed00e6a080de0803e1d0069fc801a,
  0x89f19800b20843cc7000444801e080bbf9009528802a1a717400a4bd745401cc07f95c0018083091f0000e480382d81440058a4010c0030511134019a0803a150005008546060be40124080560f000e048056024c80001099d6e00042084ae010003fc800e08015830064c0803a080035b10374c8014b13ddc000a08001850fc690802a1df9dc008008d676b000044802408008f91bb1d4800a086a4170000608014cd1db8002e08193c003808100c100049c808a92d8d8000a04d0f4005c0881ed7000154803a08011d10141d8811401c5f000f80814059000d00813661673406540806c3501257c802a021ee8007208009490c92f48074055f4c00120b711800761947540048080062304ba74801a08084a9003bc8800c03b060001201cd3c00182e9ebc001011877c000e1a4bf0004808012970040c0809a,
  0x8057af0020b8802a1b5cc400120462f0010439add80126058f4c004c080059913f7c480428d96c0003c08003fdcd3998801a094c2cd00001480280821cbb0005dc809073f6bc0026081507f0000b88058080052f004998816abce52c034e08000a702f3d88016572e5c02240c44a40024080005909afdc80c408000b501bfe4800c0802ecd003e7c802408619ed000084802a0801a210021c0806c080020b00eb6880a4080220f0016a081ba0ab71e900000c806e0a433f700001080400ca950002005dbb000cc0800097080064101d279001c080029300894080ba8dfcb4001879c95c0014083de1d00011c80240810e770002a4805a0801459001e38816008072d7008c28851e080059901f8748016082809d00021080b0192bf0003402a468002025572800128db8b400a008013af26b434803c080016108003fd020ea500121df8c80014abf1a0000621eb7c016c080094308009890019a50002,
  0x300f5c04f6082e21d0000f0804e0800067064c5c80200806c9b0003d480280645b4000c08003b3085bcc803008009e30b25fc801208005c9128628801a08004d505b30c80062e1ff800120817e570009bc806408ea64000c01dd6c002c0800161080097100c2d5008a020cc8000c08000c58135008006196cac0022080101f00f6f080c808005ab3fa3a08006019d0c001802a62c003c08003b90d6e0482ce9238b0003e3cd9cc005419887400360be6c00462080079d0115cc81da0806065002258802e3ec724004e080017b048810800c044298002431a9700018080046900f6c080420ecd9c0020229ec4008810ec54004808004bd00d584803e0800a9300dae0801c067db800780c54180008151118000a09f853500000c804808108af0003fc80020801a11192980805a089de1f000074800c4c173400f0080189d001aec80a8080b17f00091c802e,
  0x806295006ec08138080473902e27082b00e2cb00006029544005073b2cc000a10000435be990808608001c141f93c809c2b3594001040e9e4003630a320001208006f100d92c80085e28ec003461f284006e0800101029f08804c0802983026eb0805c020968003a381534007a0809ea100e330810e09fa389000014867208d72370000508076124adc00745f7f2c006c277bec00340800c610023ac806008004554d5fbc801401db64001c09ae35100000c800e048f20006a121fbc004208005f312e5388062080018d01873cc0a018837c005008013f304c634801c13a39400020800ed50029f88010021018004a069ae4001631e1c800068d453c003c031524000c1593e4003e08045ad0203b0805a08270e900019c801ccc0294004814163c00d808f4e4013e9d6ba803540829f5d0005a08032,
  0x47db44002e030f900038080001f1feac08114080003509ac18806c08570950000408016a1e08c001808005652d33e48012190a400014b27878000abcf1540024080062f02517c802a0800313022e48805a081eb7d0007bc80187764e4001e5d56b800140815aab0009e0801808011a13de2f0800c0d4cd8005a0813b250001548022330660003608112e5000bac833053d6fc033e050ea800940803d000322cb214000a1c57680026ccd184001e3a0bb000280815c0d0010e081ac1ba11800401844b800c8761ff800481f33b800462feca400f80801c81000cf4806008000b3080011501a0d500721e221800280b4c18000c0800aa902f4608054080ff8b000228803e080109d01a2848118080002f06f1bc80a4080931f00672480ae08ea780394080025939e7008014962b880028034b18007e08004c7079e3c8026,
  0x80038b080043f0071a1001408002b308008dd006a49001e1219f400a0081510f000b9481a023173400e8080599f000984806c071214000e617d8800900801a6b01a048805a1b30ec007008017f5002b5c8018083bccf0002ac800808005d5003284808e08001bb080035b00ca69000801c558008a790acc04d20802e07007ce0801808010f300147080020803b9f03918480400801b911047fc80540805b0100027c80aa0828ba700007082a0080001713a510805a074c0c001608098b90045908050080092f203ef0801c0800cb30348788048036c480060d04dd800f2108614000408000712978dc802c15671c000a2e8090004230dee40044081154f001e1c8010080041b004e9c802a1a62b0002c02d4480036085f01500022480281e1d7c00900588840056080044f00449080180800c83018980805808006472c655080800800b47003190828e080f1a50009148292385ef00212081600f0009c481b0,
  0x80045d06aaf0801803ec80001c08000d305b428806e080d6a500062c804030c4a4000e0804fd9000d108034030408004a4e637c004008006f10069fc83c20801b37000d70817208005d5128d24800e08059b101a750801209052c00a6080009708002810178210108080178d0024f0805008002bdb87170802808000df0211e080aa0801cf310472c80e405099c009008007db224b5481c808068bd016ef480128238d00022080025700611480240638c4001a3892f0005e08001f30a1cc4800e371678004632b9a4000c0804adb0007a480120861c8b000150803820876000520774fc01086c4bb4028a04739800582b7e0803000800c6106b058804808018d10009a880380856065000088807036b028006208622a90000348018080159b03d7748012080fb17003070801608010bb003b648006088b47700004880c2211c1c0006207208001013fb18003c08005b30f48f08078,
  0x1d7fcc004872483c0020145ff400460802d4d00141080184fff20020a080a22f00128480980b7871b00000480a608000f14164308038080059300742081de10bbdc03080831b310000ec80068e8878000a0800509009264808008221a10009f480342e322400ce0803599001f90804e0800ac101fa84804208003a9019d30803a08000e308003a100faed00020806731006f58802202310c004a5e168001ce19106c00b80800dab03a0a4801a06074000240357c8002a080254b001fc4800a2bf950002a080232f12b994801e09870000243b92c80012080059301265480c80801ef70020d4805e1f1e3802cc080944b001b1080827444bc009208004490ec8188172080010701a13c815e0f73b80118162c78006c0800067080008ba3ede100601d93a000020f18c400ca08020690057d8806c093b70000e0805df10022cc80360800a936a5a48800a0802a8900339c8032,
  0x8005090c5760803e08000e5032e548238bd42b4012202657000cc030aa8005808000df024df880140800133080043f016f41002e0820c3f0000e4802a08158e10000f0809610000c5034ddc800e49ed48000a0632dc0018080119b010df48014080049d080089b003acd0064084625900036c802008006d992372c803a08094630008a08032080107b032d1c802e0beb6000ba0800a21002c4c80b6080015d26e040810008001af64dc4081b21384340430080164f1b4b848008021394008a0800e2f06f928804808010f300942880060a973c007c080b0fb000e6480b00809c230031dc8006080008b08000a307c14900040803325073170801e080bd6100171c80020806b41001630802a0499640016081a8ff000ab0800e0815f9100018480fc0a94fc008a08b8280040120af80014080142f004940801c0a7b98000203367c002aafa0300022080247d01608c8006080296f02b92080060801b05002a6c80a80800e1d08a744800c,
  0x27291c002a0800071080031d050dc10020080002b0ac0008088080595d01e5d080d211a39c008c0811c9b0005848004080019902151c8026080149f0019a0801c056988002006e0c8000c0806343000310803a08001af028c4480020805bd5006028804e08012b9341d7c803c38cb9c003a851eb00098072ce001360e59d40084080020b8f724c804204b378009208046b100064c86be0800b6f717e8880320b63b400480809bcf00e65c80107e449400560f3788003608999c0046080238f00093080181010a000202142a00004081e4130004f8807a08000ad08000b501ad4d001208010a30280c0801e0800ab500199480c4080a3e7005874801408195070003c480040950a7f00000c8018d0eb0400140804e5f006a84803a0800cf18a4080805408062410094688030250218003208100790036a4805a852d6000eebcdc8400020800a8b06d280819845d85002b0080010751a4708048,
  0x54edf800400a4ef8001e68907c001ebdeaf0003c0252a80054080e7d70029d0806e2d889c0058080103f2def4c80200807f79000484800608006792481888028080177b003fa8805a0804283003564808c08176390004cc80d6080030100a2f08056080014b080019100e865002808005272ca324802008000a7080016f03e1ad000c1b575c001c080003d495da482004f0594039608013ed0e6d98816810443800c608007cf113e94800c0b9474000a0809c970002d0803e02969c0084020e24000a0803ab704e4c8803c08011a1020b80803608008e10b5f8c802a0803cbf014640804a0802ea502d64c80760801ce1069cc0804e080266f0e78c480180b208c001212fab0002a08005f3004f448078080124102a0fc801a61460801986a2f68005e0801afb006bac809608016bd002ac080963a87440042279450003208004eb08007ed004c4d00d6028e00024c0800cc77322888242080127d00476c8028,
  0x56848007804b8c8002208071ef001524805ab54f1000180801a3500666080485ee030001a08011ab39b174803c0802b3300debc801e08055c9001c488040080935500391880600800259080037300ddb901ce0806e9501bf0c80f60bb4a0014a081a3d10000fc835608009fd019de08046086a14d0000548084d494fc003c08225bb00006c8026094e38001c0802e0d011fd080180800029080018d151fe100560800ef91d9da4804008013452470bc801a0804159001b80800a0800277007fbc800e08023f303f970808803264000c8081518d0027108022dbd3ec00120a1148004808017b9003ee880140840e8f0002b08072080510d000634801e08038650026f0806607d88400c6128e8800180801475004e2880f608171130000a4861c91b54c00f80801139000d348046aec978002c194f5000287f9da00024068448001209ae540020046b04000c61eb3c0024029a1c0006,
  0x6e8364002408001c100bf54804e05b2b000700800cf71626f080f0080005948fb70816808000c13e7d8080f88f58b0032208010fd01910480aa28f20800de08002ab00a054801e08510000466f19ec0008080f04300058c800401c29c004a0802cb300d2388022080281f08fe14812c0cfad4003e080130d00557080f008044090036d08060082299700037080be0802897002e2c803604fe780008029578001c546d200030080069d00e280801e0811cf900026480ec08004cd054f5c8166026be0023627995c04620fdbb0009423c808000e0bd1e40076080017b00fb40800c0802e570027a8803c080cfb3000e70801a3aab94001002d42c00363a3e900006d6d4e40030080944f01085480080b2034000a08052930041a0803c366348007a01ef9400348fbadc006c080a32b000a74801208e71000080806ff5001d808024,
  0x3f4254002008009fd0150f480040800a1309b40c800608004273da568800c08e884d0000308048080092501ac40807805a9900086328c0c007c0801b23000d4484b8080032b04b76c801e08002f5744aa0800a051b94001299d1280006629c040054334374002a080010f0848a08020023620005a0808003013634804c162c0c005c085def5000244808a6c71a8009615ac7c0196080037301983081f808003f10135c0801a04dee400721df7580036082bf1f000074802e02b6200066116b7400da986e6002aa08024fb0ceff480d407733c00be0802cb70059b8804208009715aeff4809601d3b8001a081e151000344800a0466b0001a02b0ac004608140dd001b30808608aff99000034800408093c7000b1c800e08008690b1380802a080a4ed000d1c801e0f80f0000a9a9974004a08013670030f8802a080142f0036ec80be08037a90008e880c2,
  0x309a800aa081ea1f0008d4809a080049d006c90806e0800517073ffc8082226d10016402e658030608032a7003e748028468a8c000613ec0003740346d8002e0803a6700d9bc8026436490000a08002f968b9bc807a638d2800363c5ac4006a08005f3390198802a0295ec001e0800b65082c68804208001cd00afd4802c080d6ed001264807e087ef0700004080e80804f75007530800e1905d400d0030d74003c08000e901f9a480560800035080013904ab9100100809f7d00b25080bc18c3e803c6080538100320c839c026ec400b2080020b010770801214664c003808014a100298480120ca62800100808f8d0023e88002080032900bd74800a04c4a000f00800047226c80800e08003df00c7ac8060080071f009ac4801808ac8f100005c8040080028d01293c8002080007f0a523080cc08007790196a8803a03a8b40020080e6ad00307c804615fac8007e040efc0030,
  0x13389402b6080008303f8d080260800463015284801c080049d0093fc80aa136d680010080157f000fd8805608825c00220800b1500d8a8815e08001eb0100e48358080003d051504800c0690e40056024bc80006081a7970005e4810e1c0eb0004208314c3000064803008003a100622c80ac133a9400a80c61a40042080055d00402080e6082aab500014c803a0804bd90193e081b023ca00002c080125304d608805ad3b5ec004c08025430085ec800e0800d3f0029c0801808e293f0000708058050be000502a7c40002808021dd00eb50808408007e1573f48832c0812b87000e90804c08001075a71e880b6082b393000a0480c4050cc40254c639d4024408002ef2c1c84803008004fd0089ac801208003fd017070806208080c900478c802e08000b502edd08018ad628000240801e89003bb88030537be80008182b58003618a08400c6031bd00006080069d112e048016,
  0x973c9800120abe3400662c6f880090020e98003e080083f69413c801e03d7c0001e06809c000a080006d08000c59a7a91005c0810e2b0004b8801c080004318c18080200a81c001242cd49800b45748f0003001af1000240800fbb0cc9d880480882261000078800210272400b40800dc70447bc80160282c00050080247f0007a0801208052a5003434803008cdf21000014808e08003290d7e80829c080d283002288832208015f705e9a4801a080277f005e708004080062b00df08800c08093e5000e7081aa061bfc02100800833d3fadc802c3ee06c0024080a7bf0001e4801608000c10357f0808a080008941e38c801a0244d8001008000e917af4880440815d850032808036387d3c0006080dded006148804245d5ec00be080061704dd48802c080285d008d708070879e70005a8bf1dc00320808ba3006dd880121efecc0064080cbd700129c80fc0800191043bfc80bc,
  0x8003a900a5a0800c0800a8513e29880300803aa5015f6880a8084ed80042092e5db000034809c0802eb700238c80d60802185008850816e0801c4f000a148084c8028c0020080541100259c81982d520c02fe080094f1006e08002080064d037244800a0801139152c28803008007cd01f7888018080051700a218802a080d721005f7c80ba0800115070710800808000612a06e08048567bb0006c0803dab000548801e042fac009c05ea8401300801307235a3480500801efd084fd481a4080bbc900a55c801676a9d0014c08002e300e878808408105a1004bd080400803a03005f70800e08021f50099448046080095f00f7c88008080012500f93880a005a258005a080023900684c803c01e12c0054080352d0061ec8012087462f000180806227fefc005e08000650af800807808009f5094b90805608022e5000a3c80346534240224080001311b0ac83c40805bd50006fc80684152a40022242cb8000602409c0042,
  0x2f500007e01b92c034208007571f5580801c0823a0d000648800c01d910002c08000fb02beb880a60852c310000cc813a080eee100170880c418000111b40b080cc08019310898f8820c0801eef0da320808208378d100024c80448ac08c0016080004fc8c268802408004cd08bf20804a050c540006088c4000100802ec100a0e0809c1ed368005408001f709d2c0804408044a10003c880a243bf1c01d4143234003a0800101012408802c08001b1080023900a90100b80819de10000908078083d7a100006081080424b0002a084cb01000084800e082bb6b0001a08018080a0d9000e5080940802c770044e880120802d1f000c3c84700800d790016f4805e080017b01414880360820969000f6c8066b6c9d0000e0c52fc00220800c5b847050802608005adbc500c801808d2a4002801dc1c001a084b2bf0000508012080768b005114804608029f301efc0801e1be034004808b3bc02640800edb1b00848026,
  0x8de929000048801e080069d004104801a01b2180094080035b2d95d08014081b59f000908802e080d021000ccc80d80806e45001d64801a806e4800ea0800c7704897480ae08000e914e108807e7c0a3c005815ab84001e02577001fe08010210429cc83c808001b113c6948078087261d00008c801c08064a301f50c801e0eb080000e135bcc002ecbb5a80024080008908001250579c100306e8e60004e0800a9f9040d4800e3ebf7800181db808001e85c3f4017e080260b000b4080d208060e9017cdc822aa04818001212ef2c003cbb7174004e03c23000b808089390002a081500800013100003b0ec401023a080013d2739cc800209f45a9000008804808020e7002728801808002091a66c880827940f400500800119080037103815d00660246f8012402e8f000aa0895fb100001c80100834d0900006c8018080161303327c800812190c00040801741273bdc803208031210005908078,
  0x81caa5000244808a08013f900a9c08048080102500127080820305ac00c0093e17f00000c807848888c007a080026b080059300602900dc08005a73816f0809c0812e47003d6880300821a8d0010c882de0800d8d0c30bc82460800b9b1aad708184191f58001208ad12b0000b48018409bb400ba0802abb0009608012d71e34005a080047f1a9f58803e5983dc003c080175d0092cc800a1ed9800032c95284001c08539e100009c800c08001eb00e31c806201c0d800344bb9a0003e1d039c003008d7107000014801208d3bb9000020802a08005e701ee24806c080071f039efc8046080f319000408804806169800c80801b31005528803a0801367018054801809f1fed00000c80f808004690a53d48160080058100d44c86500804f91003ca48004c27b7c00020b9f98002808000c101ae0880b00805c05001658803a0ef5a4006e08028bd002a28800c4826500036a92fbc002e080083f03e4188030,
  0xb2b0f80006362464002808002bd008c6480120803f7d00073880200329d8003a05ef5c004a0802a6500095082bc630fa8018c077ee00068081bc130000b08006070c6c002a43ad500052080a1e300048c8056080183500182080360c60a400d8080f0ad00031c8096080555b00c06881b40800e092e20908116080ce93002a0480060699b80048092690100002880ac055a7000f2080021d0b8ba480100e6a3c004e080073715c6f0803203d36c000c70bc1400705c68440002026a100010486cf0002a080064105f1248096414c30002008187af000170802208036530011dc803e08031990435d080340255d801144efae000aa080094f0e08fc80280802f05012dd4805c03affc01203ddaac0040080e09500215480060801c1304ba988054180000b63201080144f34d8000a08001cd03acbc80200805ddd00131c803a0977a00026,
  0x68b67000640cecb8004201eb34013abee910070c080380b00058880d430cb5000220801b31198d5c800e080443f00f0b080125462e4001c0808d23005394800c08021f500396c80302f4d5c00320800aa9005d68804ca55160004a9fb9a40088080443b02bfbc8054041f4c00207677bc001c140c4c0032508c580070029dd800140809ba1001f908046388a4c004a0800745006890801cc6c4f8001accbabc0082a83a20001a078b3c00960803a2700088080068cfadc004004d6f4009c080035bd6824c80900802b6d00b7e480320d5f58012a080653f01dacc8576084624100007882a0080745d006138804814fe080018080138b02281880380800647003ba8802eb02494001408037f7000a3c808202a300000803bc5000065cd29c002408011272168bc804e081a3bd002200801e0815c190000c48006,
  0x803eef00c2c48026084140003616c94c003404605c0012080010708005ad01f2190012080095f076c8c805a080010d0c3ff080320801ea100607c800c0c330c100000480581435d4006205ae80031808008ad02d410813e075cd4000a0fa2c00108089ecad00003080246925c800840800fb502f760806216dbdc0028964014002a080006708001af1d1349008639717400300801ad70226f4802a182528001e089059b000034806412653400b419ee04020408004a3005dfc8048080017f0120cc808c543334007e08000ef00ede0811e08001eb02882483de0805539002208806040fc6800440b20a0003401a4780008be36b8004c537270003808468b300032080782032d00054082c00f000308802403368000ac0801087146898801e0ab433500000c80140804541035a4c803c080028d023c1480466bb440000803c410001e080a6910047cc8012,
  0x1e754000409d2ddb00000c8050080134334e6f480be080368b004d28805633fa4c01aa0805293002428810808272e100015880420801d0900629c840029661c0002080a32b000fa0805e08013df0cf834805408002dd0800761008dfd00020ee5e8003c08009f70cc380801ccf67f80006094c9ad00000c801e084a729000300807408133cd000b18803c90a7e000360d67bc003a0ee2c0004e0802b3d0077c480b408001370521ac80480501fc015243f328030008001bb339cb8802e0803cf10046d4805a0803b1b013d28802653473c003408002f907562480806c4fac0028080766f00ec1c80120817ee1002490803c1d6f28000e25cf0c005ea50300006002604000e061e280000a08030290023c4811c08181f70004548246080b4b5000ba8803a080df5b0002f4805a080015b02c280803028776000b4081ddd1000078805a080246702e7ac800c08ac0a9000054800c028e540024,
  0x800647003cd88026443824003a08000b53a4d18802c6fafd00082098520300000c801208001c13677e8800e2332c4000608002f9011300803a0806b1101eedc80840800f4d0b4e4c80500a2223500001480042012f4014a46cf3800a408000c5058d0080ca080821500074480f80393f400e86dc20c00fe2d379001de080006d08000ad4b081d000c10017c007823466c00120fc13801ac1c97b0004008008db2c073080744e56d80046082626d0000b480480800d2100c27c801a626a0800ba08004d500ce5c806c0d72fc000c080dbc7002eb4808a0802ee703334080e2080013902c07c81e2094868002208424c10002c480ba1b300001c2080011b1080248108080007f01de2c805008007db00534480e2080015d37b108802a0d5384001e098c25100001880d2080028100624c805604d138003604aadc00deb2090000181db250000a37df1c0050,
  0x811365000e4c801408001af034a6c80a82ff2cc0052080006d099de082a20800a7503b51c80ae0814d530014c080fc12ae5800de05dddc009cd29c1c0070080ace70007bc800e080a745002678803a08019991bc0848096080021d0141a880aa0e659400a208013573453e080100801655003480802a071a24005a02bf68003c0b820000240800511004ff88054080072700213080440dc7f8008a080652f0009f48360080635f00a324803a08006ad2bb24080120800cb90093b4804851d614001e0804289001770805408002a100673880240d61a000660800269020c9480300848cb900003c80180e9634004e08003f14ed1b8800c1524900086088de4000c08016750184848016080385f005100802a08005b30035c48032053068002805a01800440b8e50000a0341dc0528080201b00bb748008077bdc000a02f05800662b0a4c003218f7280028,
  0x72c8c0024080116900c0448016061f50002a022cec0272080268100b01882140801f670f55b080020802fdd0030dc8010060cfc000c2fe59c002609350c100002880b40835fad000320801808003df00545080224f03a4002c08004e10235cc80300804ac500364c8028084237100030c80480800251008ed480781e5f94002608050d5002d28806c080567500034080d6029d3c0084080102101b90c8162934e4800180802d9d002c58806e0e847400660804ec100a1b08072b8537400908cd1dc00700807187000b3480320816c39000338804c421170000208c29d700004c803c080041b35057c80f6ba708800e2080121d000f2481866214080146a24dec00fa0e84b8000e088d3b900002c809408004cf009f0c818c0802f51007884800ec96860000609136e100003480341000013db8db4800250333800060816af900029c802807728c003e0801bc50055f0800a,
  0x8008bf0d21f4803608018b317ad708024080087103ea58802244cf4c000806f15400062d4468001e080103f0fabbc8016080000b080008b8a6d810014080121d0085488082080179500533480020cf8b0007e05b5ac00161ca0e8002008022ed0013b8802402f9200018086198d00007080e201df7c001a0705e80018080024b7dba988066083abbb000604801c0800ec302bf2c80660801d4b00d9f88068225f98006a0808cf300f9248180158bbc024202c53003ac0802011163308800c01c0e0004a21386c002a080030102ba9880166096fc004e080002908002ef0c2971005c409be80030058b38000c9f5200000601b9ac000a51f2a00020668960001e05053c0046080043f00a84880480800d2b0285188042704c4c00020809043002e4080903e38600004080017f0c5ef8801a08006d9003f7c83d2080102b01fe4080ee0805323000c6c80e0,
  0x8035710036048034084fcf7000054801e04f278009008000fb08002650332b90024023ee0001208008e9007494808c0800edb06e38c80306a7a3400040801367022794801402a5ec0004080844f000264802a08008db020d78804823d52800ec080009d02a7d080ae156f1400a60800dd3017d4882660210f4049005a294015608000f11e00908008080016f021340800c0836f5f00015880100802ed3002a188024d8f840000e080051701bdc4805a1927300046080063dbe581c801a080149f0032b08004082a5ab0002288014080177b001d8080540753b8002e03fbf4005c0efa4c00580800409016b3c807e0800da30048d8800e4b3644000405e3a40006082179d000198801474704000405d7d4000ba080043f1aafe482fa0800565035fe8800c0801aad101dc08258080215b0009f084da08001010103a4800802cbc4005a0800761002cc8800c0803d37001780802e04b2940014,
  0x1fd2f4000408000c70391a4806808480d900020c802a0800049036dd080520c408c002a268968003008021f500c34881140f9b7006ba168564004a20ed48001206e9fc006c080066514c864803c08007f703082c805a080d88f000be0801c0801727009f18801a271afc002212e190007408007eb587678801e0809f3b0005fc8024080059305684c800c444f8c008e080010703087080a80800061044580800c08020c30b02388014823640004e5fab8c00160802c2f013ae88006080075501a43c8018a3cb6c0012147d080014390ef00012080063d497f3c80120800e6b032b28802a0c74fc001e080640900912880300802903001e08800408000ef0d2210801e07c79400922dc6b000f406ef580278289238028e043f4c016e080079f023480802e084e0cb00003c811653e268000a15bd54007208000c1021300805c082888b0002c8804e,
  0x6ae5040018080007f04395c801a0800241043478800408007450023d08008080035b63e48080de0808d91010a0c801003c09c003213c640003cc989c800540826fd10004a080820803a790251948056080f7d3000a9080180a7240001e40372c001008139270039b4801895ac840138112c4401821b6ac00228036070002e08012b5006714810a08c480017808000e90584d08086187844006a216e700020080327504967080240805a77004bf8800a03369c00140c302eb000004800c08001eb03954480ca06f9c0002405ba8800180cdc68001a08008591f92c480520928b001560801867006354809803aa8c02800832ad10005f48042469a1001681b24c0009e0804c570013e48108080103d00324480640807ce500735c81320806f2f0006488038081aa71000f68811405d61000123f69640018080402100efa4801e0800a630369a08012,
  0x86505300006480160d6e18001a08d334f000034805a080035fd783a0801008072110004808036080013d0183fc804827243c005a08003d108005090073510260080e7dd006070808408da27f000028800408000171ddc008030080002b09a320800c02d4f8003008018b300247881700826f8f00011880720845a4048608066eb000c38814a080073701eb3c800a6b6a90003806c4c0000a08002934b9f6c801a0809cc1006958804c101ee00054819ee8001a04a3440054080517900adcc800a030648001208156590002f480429a8a20001808001e7a04550803c08039e5007cf880060c7e6c02d2081357f00066880581787b8002a09b58c0018080a6d500bb14804a03b800005e181e8400060805623000b88801ac705d4002208015f7012e4080140810967000278808205859c061e02c418006008003d71fa838800208061550196fc8030080040935bde480125100d0000a,
  0x802e7900f11c80240826a1300103c804c08000c70d16dc81b090a88404a40804bd9006234802c08b711b00001c801e803ae80010631398002c080aaab000580801844d79000460674f400206b74fc000c080660701226c80160800cfb00414080120949e03000024804e114180002c221278001e01a3e400042ec6bc0014080017522158480d23032c800240805c0b000710803001ee300066080b4f7007ec48058080bc5d00168c80f008004c703734480260802b5500db38803408000b3080058f02412100060992cc500000c8050080085d0167bc802a0800cf72cff608030019c00002a082889b0000dc80ae08093190025f0801207552c003a057a080032417bfc007808005290037b480dc0cc45c008c08022870530d4806608009890021b882d00800419058118822605d06c001a08000e901017880700800d850886088116147dfc00100801127090d8c80620ce0c80102,
  0x1d5ec00de080acd900027080081e4a60000c080a6ab001558800a083f27500015c8020084250300028c80120804c0d00e4d0806caacd280012253bec003cd0f4540028080658f0049a4809c2c00ac0054c5d48c02a041cea40140143d7c000c0e9434005a0801a2d006260804e08000b308cec4802a17ec9003fc856ac8000c0800d7900166080060803cdd0070948054ae6fd40028080031d01d784801808001510ce3dc80b6341980001608004eb436b8480300800305008f3480020805ed900e2d0804ca1a43800720834fed00080480204e64c4005e034db80024c865b00050080c115000890801c080029500811880660804c5501062c800ea182d000280830df7000060805a08101ed00066c800c08008e90075e4811c423e14001220d3f8002e08002e70800407015ad50036096d50007e60720c0186081338100013881aa08004e19ed6b480e0,
  0x31088002a08003d700492480060433880022080035f4d13b4804e03469800680fb6d800040806e15001c80809808091bd00dbb0807c0801c2d11ddf8807e081398700146480fe27b8a000c60302ec0078080521f008ef4801015585c010835043c05880808f2d00134480c00800a610053348014127d5c002a295fd800240806571005720801e080606b0052cc800a031110005a031d64000e0816b0d0029c0801207d2e4000a08007450513d880cc080555b0311d080740801a7b002cd8802208014cb146844803817d0f400c00899440048a041d400780800443012e5c802812d3a40012080307101e06080140805e69004fe8808a38d7540028271a64031808000e3cd803c8642084462700012080080fc43000120257ec0004350754000e08000ad038a58800a0f1d94002c080c97d000d1c802a0808e15000748801c080403f0241508012,
  0x86894007808004631ebd748018b4fc0400288e1f4c03c00d40dc004202a7b0008c0804b7700269880180802029001088804e87f91c021a0800ce538362881100806f4d00729880460804f6700045c806e081d6330000d08024080003b0619d88006035f2c003ac1744800140800611006e20802a0812b3b000df480580d6a7c00440802fcf021854805408092d500508481c601bde0001808000a7080038b01ad310044023de800300811f05002498802808269b10001c88036070524013208030e5084c1881da0804be9000f9c805c0887d2100002c80180801f9d000e8c80840800a130179bc80040804f7b00045c802608030fb002890801608008db2a897c806867c0fc01d22b2270038443fdb800380827ccb00011880125bc97c00107a87f40042037410005c080b8a5000958801282fba4007201f010001008016f9278a3080324f865c005405d1040006,
  0x80a05b002c54857ca5115c00100800685011c0480260843e800a60800257099d14802a087087100007880720800d2b00bf948012074d90001208000ad080052703ddc5005a080044501d808819a08008a50058fc804005133c00080245b4000a79b18000020800fef02647480100785dc000e08af65b0000408010124620003e080c5d70002b4801008167350002f4803c0d7544002c0800abd120ea4804c08005bf049fa480020800071041b18809a080006508001754422cd00540804b65025ac48096041670039008566e70000f0827808004a301340080dc081352b000108814a0990b400260800a1f01d768808a051074002a914600000408000b30800185118339004a7f67a400b4080189d008104801006abcc000e327a40002a17d5cc009608009250c5e4080163dafc40014c81d8400480ff52c00d00ab36c00de085e00001a0801c1302c074809a0800c95001e18801a,
  0x2ea000024333ec8000a08001df0086ac8036080073701a5f8801403a5100016080007106813c80484d3acc004e08000532a5328803c080052f01be408002082ca1d00088c8024019d4400e2081b4970000908038082943100014080301722a000460801a0515fdbc80862a2d68001208000a7049da480e401bd24009a042e88070432c0600024078ec800361f01cc008226d648006003bef800421c4184000e08027c1023f18800a082af9700017480900800fd14072748002080232f012f7080460801b41001af4800c1a6cf4001e0833ca3000090803228a66c00340a3286700000c8006da53680048080006567bc78806e05bdfc008e0807d530003f0805a49f62c001a08001cf044b88801e0820903000104805433c46400300417d4001e19ec38000611d7dc000c87adfc0028195b7c007a080072705a9408282,
  0x5921e800123b6dfc000e0b44e800280800e2f10f5d8803205f3cc008a043730004e0bfedc0396080474d01e9288060080723b002308844a083e551000074801608032b70103988012670c4400840635f40042080157d04af88805c0d5ec000660d8c2c001c0804c7900063c808a080219500d1888090058c08002672dccc000608001993b5bd0802808002f9005a60802c086d9eb0000e880601819580010055ab80042080017f388b3c80620fe5a000280881caf00003080060845bbf0001d480060834c37000078805a70c3bc00080893fc000408003fb0045e4800c058e3c00ba080004f080028703e3a100120807dd500311483c208f67eb000028803408cc5f300003084f80800b7b03102080086ed71000100881c0100003080320815b4000606f700005a0681340058080020b6248ac805043c7bc000607b6d00022261b4c0056,
  0x8066b90009e4802c086a00f00003480e237402800fe08021f113e794809a0817113000b5881320802d4d00e9f4806008153b9000504801e08001cf05c3e8801a09fa4c0022047910001402ed180076082385d000aec802008019b11a92f4804e2ace80000a08002bd00690c80141c71d4002413411400068a68f00040185fd0036c01bf18031e080011b017364809c540d8c00e608003cb03bbd880240800829533e9080060934f95000014804e081098b00059880180746c8001e54bb1c000608009fd03a970807e3c46940006080032b007558800c0886519000070803a16ef540008082e357000904803c037fac011808005290286bc800e0c23c800420618a40016080e383001c98800e080125f0027a4801e08003b301da808024080c491001928802a08005ad05c27c800c908414005419817c00045a29340026080392303b0b0808208011ab13fd94802a,
  0x31eb5400c60800af104242883240801cb50199d0802208012cd05cd0c803602da80004408003ad007508801c08038b706fe40801808004631cdb508012089814002a0803e63000888800c08000470489008032c2041c003c08012bf002174802417686c001e3da3600018696fb0004208055fd00ad0c80484a0cfc003002d4c40034092d88b00000c801208003131378b0834208018ad1db4f481222d6e0801b608b886100001c83d00226a4001408024d701f114800c030a34000c0850dcd00013c809408004e1020904801853d834004e08010fd025e30801247976c004a080007109443880420801ee31785a4801c75d434002054ebc4005a0805639003a48800a5d366c00200f8fcc0010080008b0a04dc800c0800e27079a7c805c7bcb5c001c080048b1ef03c817c080100300b41484241188fc00080825f1500019c800408000130fe27480745a934c004c,
  0xc45b37000004800c0803f7900514c80360379e800160203dc00322ebaa800460800d2d001a048176073c60014408fe78001608024cd00729c8026023ce00018053950012a12285c012e03b48000a0025a4001160805c290003348160080b21f003fe480960fb59800960801ab1000c0c8062480a580022080166f087eac8026080003b12ff0880341a1540000e080187f01030480ae081ed130004b8804e44139400820323e8026a0800a7b014c04808c22ef04001608079ff0159f08002328814007612a3e0002608009550022e480421d215000100800565015db0800c11419800e6080795d000224802a0800e270035d8801208006fd049ec4808208000d38cbc5080080f6f40006c019be8003c0217300078188480002e0800281080060700665500420a15e001d003e9000210080069d1c3160814208cf40d00002481ac,
  0x804223008af88078020c48005e82e3cc0006080f233000cf0801a0834cfd0005b4803a080049d01f03880180800ceb26ae88801e08000ad0fabb48006080191b0108f080541af268001e0803b9f0003e48200080042d00b1748004080dab30002ac8032080048b011320802ab64bbc000a0316c8000c01dd600078080240b014c7080420269f400600fee44001408005f311dfd48814046ac4000810cbec002a0a4ed5f000008802a08017f302576c800608013273c9b78800a099f0c0012080017b00f660800c0800097215d18802608002dd00dacc802a080010f0800239012d19003c0800161017ed0802808145e70001e080481083900020246470002402f788004808a1bab00003880100368880078257f5800500804f670176a880a203a12400b208081c700f7e0818c0801feb003678800e266df4002a080045502262880120804b13008c2c80ca080127100b5e080020422ec0078,
  0x73be0000c08a3079000038811808038a7000498811a080019111807480860d8968004808000c108002a5022089004e084a4dd0000748028a9eec4001e08007cf001f208032080023b04012c8034080007f088284805008012df32116c846e15dbf8004c08003cb120fc080c89b1c70009a080fcc50000e480e002dc1400400495e4001e08016eb14fb8080140821a0f0001e880a05a0468004e08022f7017bec80140801af320579c8066bf4928003408000c508001cd0f7f2100540313380068180f9800c0085e6ab0001d881980800e4b012da880120800853a01b1c8064082a343000ce480545483c4000607da78004452dbf0009a080ed6500014480061d24d0005436433800248da620001846cf50000808025cf018e20801ccecc58000e08002a5036a04800a0815ae700013882d80801a4d00e998822810e908021c2465c000d20800aab271a2c801c080018d08001f7027f25000e,
  0x1102d8016c08016f71e06c0801e0810f1900138c801808005db00decc80500db99400a00a13dc01a001ee2c01d4312d1c001608002930f1ce080060d5534002a081028f00018080140f701800060801475001db4807c0800a61107c04800208101230013f0807208ee7b7000044802408005d1002d7c802210c6e0000c0f65b800180647b8001408271c9000430803001b79001660da73c00e60800b117e01a88310026fb800060800a9f919e84802a01aaa800fc0800d0f1cef00833c0832b2d000048809c08007730036f0801a080ae610002ec801c0811167000b348060080501b0027cc80741ed574002217cec8002005fca800360267ac002e08008e900a7d0802a080130701365c80083455bc005810b1a400500802ec1001e1c801e0802f4d000e0080180ff8b0002a080047f0207f480b8097364b00000c814a081ccc7000e28806810fc5800e4,
  0x667e34007659b6f800b008000df02d9c8817208007ed00bd6c8080080019902381c80162a2058006808006850257a8804c08548d1000060808c0800eb705edc881027be5640076169d88001e08011c5023ab4805a0840a80008080d15d0001d8806a0804219001c4480060806e450154c88176090539b00001c80904406d4001e0812adf0000d080822020bc049208013190bd708819208024f500da3480300801567000b1c8038080049d0053ec800a0808491001c80801803ced0000e01c094004e167038009405883000c20867f550000bc8010100002560df5c80480803d1b0306248008bb48640046a27020002008057a9025760801c184de801b008002e32b49b8800e5c806c00780564ec000a080446f00b2f8802c0289300018024b2000520801a4d0065ac80380801edd0089bc80160805a770065a0805c085eb4d00003881d40800683008c80836408009eb1441c88050,
  0x80109d2575f081ea33f3cc009e080058f00bfe0803408006fb0408188008080027701e488801c27ccf0001a0279bc007208001611c9fe88090623578000a1ada8c00060805e57000a68804208002c570f344802408fde1d00003c81620808c9901201883560802821005bc480e20519a80104032db00100cc06f000202782d00030023e10001c0424080002081a0cb000104803c1962ac006c080039715b64480780800821016424811809efbff00000c805a02b530000c50e1280002041984008208009430137d081d601e844000a0aee1000b603d19c001c1088f4006e1002d0011e0932f11000024809608016f9006408832c08d74050000508036081415b002a7c8006067fe800042820f000060800f59009114803202d64000180553d00064080065b0ad718802c08106730004d0802a08004ff00d80480360a91900006,
  0x53719000160ff714001a0800277080028300cd91005208398b30001a4803cccf6b4004e092e3800240804b770021f08074089698003c08000ad08000e312917100c00dc5700016028dc40008073d9c002a080450500efe0806408002e316ab388068a9b6f800ca0801475008034808c03d34c02da0802051020328826a38e77c018c08044650402fc8036080076d027b108056082a72500025c800408001f3107274800e4cc300006c84aaf8002a693bbc00341e660c0032197ba80010087a46700007880320217b4006c3a720c00160805fe700258080c8080a153000af080e4082a68b000538812608007cd0ea58480a85d83240040079b9c00fe0800be92c951081541c975800060800dd505cd24805a2e0e4804a61894cc00100807225000384804e051420005a0228240014080181d024c74802e19e8b8005016cbe8006c,
  0x80060d00650480da080062b1476f880340800071147b70802a07143c003008005ad0353f4802a08005fb1f9c68801a08006df16c5a4804207d270005a36754c002801d87402060801e2500124081240800bb74551d880240808d79004290802015d6d0002e2afd5c055e080105101cfc8805c024260001008000a308000b5034081002a080f3d1000fcc806e6848b0003063bb9000660800f5302cfbc800a099d50003201c75400a60801faf000720805c0804b43000938801c08090b9006ff0805003e0f000240804625000b7880420801ce100100480d638c088008c080005306c1c08018aa7790000c08aed55000028801cc8a84000061e29640056080759d00084880040808365000300809008066b50004e0802a03413402606d34b400220f2dd8055a08003710088b481064437d800380801181007648801e20d3d4000a0801aa7002508807208010c951d35c801a,
  0x27f5800ee08023c902583c80140d4c74005a1e3bb0003008009d901a33080a60800737011154806e03bab8001e317bb40076080026b005c4080602a40800060d5e4c0004ac044bc0024080b3a500016c80a0080017f08002dd01806d038c08015050041a4801e080044500f83080347ab1e8006208249950002a4801c08079910003fc815208009e3003f0880222c9244004208002ab059b808174080008301b46881920850f2100006c803e08d95070000588010080109d00cfa880320841d970000dc807c1239cc006208000bf974c78811808000df0e5f088020080058f73efc8801e0ff0440060080003d080015103f8a5000408002cf018b94810a080280d00b45080d209c2d402741d38bc014607f8880120080036d206ab8801008089d1000b5880c20801a6b19480c800a04dca0003e082e12f0000ac8010097374006e0803173031da8801808151a9000b48804c080068300b2208050080b8cd006040800a,
  0x57ba0c001808079930010bc806c40a604003e028688007c0802dd3058ec0804808010692dc5d08026080035532744c8006080091d001e088042080004f04d47c8022080006d15f390800808002e302d100806008172f1001e40808ea1985c00aa0854aa90000508360b752700028080795d001140804208181f90008ac804a155be804926ffd6400f0c9e78c004008011f50073d4800208013bb048260800a08211a9000384804e080d369000b70800c08000ad080010f029659001e03f87c000802585c0006080092301910080be080006d0ee08c801805b4c4002c08001c10479e48052359c58000819a5d80028080059307e678806c104820003608022e1014cdc807e0800d3f03af98805c0a21000064340128003c08042730006c0805637980400d21430500214080052f020418808a083514d0005f4807e0822b7100019880540809de7000450808608004e101946c80160800137080023b01ccf902d8,
  0x2e8140018081784b00014c800a05d27000260801a5100853480164920480080080082105d818804e080467b02752c802e087a78500012081520819841001924823808002ef045e3484b29dfe08000a08300230000548122b6ccb000a21cdb0c00100800089080009503366d00200e519c00240824b39000b8c806a080da9f000570804ac65b54002859a21c001808054f70062048002080aae9000718804c080585b000960801e0800e8f01bbac80081bf28c006008021fb008104801e585cb8003a0843601000174807a0a4725900001080280800de50107a0805408003a9197478804208032c9001a4c80300456e4003008004a900f5dc80264e63e8004601fb9c01a008076b700baac861608002810185d081b80803b53005d808076278814000c9630540002080ba29000e188012080f02f0008e4800c206284006425f86c003c2eb234001a23c698002a1ee78c001c,
  0x8000d308006bb01164100201c73000030493520001604058400140829afd00007c807808ea9dd000044805e080230302ad208020080359b005d20803408001611135688014436970000608004198813ec800607fd68004e1fda8c000c1e115c0012769460001e0f839c008802604c0036a9a56800140800a6f0db50080342c749800120800d0100255c80505d493c00160898e1900001880e40802351038520803c09b92800600cb32800720803cf1033204807a08002237b8f30811e026d5403b4033594031205506800a402554000180a4c5000e80510c0003c0199080080229768008233755400244fa244003e04b28000040800277017e98801a0801b31006d9c800c0807b37005b8480240354ec0018a114ac003008006c54fed7c801c42c14400420837c3900004880b02641e80012,
  0x80025f0277a8802208001bb01095c809e034b98004e0802753002e64811805f7b4003808127f7000314801c080138b1318a48024374d3c001a0524c800280801087499ed8803c05df30013263897c002c0512440036080c311003fc880040919e0001ad7470c0052080003d080004fae8b99407808021590008e8809e08083b900127c80dc8bbef4023402148c00d8080067900234c83860800985053840800408be09d0000188032081544300010c80a004745400260300880024080097114b6008006559ebc001e08009ad084628803c08028970749c0801eb7c1fc004c15fb9400120800ddb0017b8800e01a6cc00a808005993e52c4803a0a57c80054087af390000c080d408079d50046b880a006c9d8025408728b100005080d60801c810031a4859c08407e900017c801c08000a3016764800609c468006208088cf0061dc800a080102b020d30805a0802597001254801e,
  0x8069bb001dd8805a0802fed0070e4802208000c702d6c08242080cc91001cf4802808019450051e4803e3db650002e080e1830001a4800e080089b2427888006080067f005f3c801c230a5400420ce61002d608004b1842de4800e0814035000968805434eac00066bcee040016080ad45000468800c077eb0000808000b30731208088107130009608000c50198e482522d15c0002004b700000a0811fdd001134804a068ea801540926a19000030805c08082490020f880d2076e44000a080006702274080984b65f000e403ac7800b40800059080062f050aa1002208601c0018080017b08ebb4801e08001fd1bd8908036023d9c00f201eb2000fa04bfe400240802cdb00272480020803463009e6080ac08098810099d8806e0804b0702ad848058533e7400d269b26801b61c265400bc863aec00ea0800071356c6082d008026ad000ec0801c08006d916c2188080,
  0x8011d7080014802e080022d0ec83880660516fc00b40800287027c2480061258080014029050001e09ac4c00400800b99001c148012082bc970004b080324ad0bc005e08019a3026cd080180678c0007a04f22c0090083a1b900046c8018080015b080068301208d002401f88c00288046e4001e45dcc8000e04823c003c6a073c006a08025e1001bc0807ec9edfc00cc0800bdd0073bc8012058a580012ad3f04004830b82c000c1a40fc000e080c613004520816c081dc51000498807a085434d000044811202901000a20801f9d003ad480201c11bc001608002f906b10080a80831f0d000090807431ae5801b4387360001e080042500f93c80620800fd3002320801007b3c0003c3c2b3800780801e2f152088822a13d01401a239a440002042bf00002e08003f5080048b00c1a5001a080025f01bb90809602f9b40006,
  0x80876b00023080580803d7b012420801a36dbf400420993b8004e1107ac0006657080005a081140b0003448072080052701fcd8810605dffc00660800a6100279080de04bf6c001a08150fd0006e08034c584e8001e0c8a0c00020e8ec80018080119b03bcd880100852d8d0000a88060080121d1180c883720801c2b020a3c833e08067c100059881a2080058100bff4800208070c7005a40803408156a90000d8801a0800a3105c29c801e08defdd000028800411946000181b5310003802bc40003c08029d7000bf8806c435010002e080121f2e376480740800c310bff6c80960e2e80003c0802ff9001058805408005db00b42080240802e3f008068801e08020c50b018c802e0802fa50025808012080076d07599c802c084436f0000d480e2080017b87fcc0810a431bdc002808016ed00123c80722b4a18003e081435d0007e4803009b464004c08002ef00753c83f83925c40270,
  0x80109d0018308060098490004e082cea30000cc80860a55eed000008801eabb11c00520800ffb036348800e03156400240b6a8c00780479ec0076024a3801020823b2500047480120c3060001a2029dc005eb5ad90005c0ae6c800180363c80006080007102a74c80540d417c004008009712707bc80382dcd54001e375c3800a608000c70256d4849408024f5001e5c8012,
]

theorem S0 : RSFrame.seg 52065128000000 52065128997580 0x410400000110500114000114510400414510514514114514100004514414514414504104514514514514515105505544555555104555554110555545155555155545155454555555555505555555555555155515555545545515545555515555555515555555155555515555555555545155555155555555555555555555555515554554555555555555555555555555555555555555555555555555155555555555555545555555555545555555555555555555555555554555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555155555555555555554555555515555554555555555555555555555555555555555155555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065127991808 0x0 D0 7570 = true := by decide +kernel

theorem F : RSFrame.finOK 52065128000000 52065129000000 52065128997580 0x410400000110500114000114510400414510514514114514100004514414514414504104514514514514515105505544555555104555554110555545155555155545155454555555555505555555555555155515555545545515545555515555555515555555155555515555555555545155555155555555555555555555555515554554555555555555555555555555555555555555555555555555155555555555555545555555555545555555555555555555555555554555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555155555555555555554555555515555554555555555555555555555555555555555155555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065128 * 1000000 ≤ n → n < 52065129 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065128000000 52065127991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065128 <= b) (hhi : b < 52065129) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065128 52065129 RSData.cov b hb hlo hhi
