-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065013
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:14:34.601682+00:00
-- url     : https://prove2.me/submissions/697420b6-fdc4-40d7-87e4-132968badf3b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065013. Every even n in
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
  0x8009e30030dc8118080576d00cc0c800c0808a5b005f64801408002f53cd64c802a080003bd7f9688016092064004e0e57d00006080022300bae480244222d400681edea4000a26f6e8008408000a706045080480804541000540817a04a8bc008027bfa401da080023908003b3009879004608000c5017cf480204db4ec04ba080024b1a149880f8676e680058080059957dde8802002e088000c093f2000060801f49000f1480340bc8740132080089b022d88801a080222b0026a480400808d7100390c80d8071c940018b54d5400060800445018f18802435c460002008001250fe020802e52142400020804e5f00a780802a080aa5d007414800a0804045002088800c080349d0213008072080630d000d8c801e0800083036a2080180803e57000390803808080c90066408082080059347292c801e07d4000002080d1c3000154800c5a13cc00166825d8009c08000e51231809604,
  0x335d6001c2080db170010a4801886c2bc057c080021d063ffc81280e52ac0030a51a9c00120de3a00072080080fb180ec80064fc310002203234c01520800dd50d1db8803450b020003608731d5000024801a08006d33e5540801c0c60d8000819994800220800cb3056a8480062d1068000e08001eb008eac804e086b8bb00011080c41302480006080229d00683480a808024410100d4807e08220f7000210802a01ae140026081ca7d0001f0802e080013308002ef06bff501faa48120001e08051e3013eac857c087a65f000094804028ea44001e0489f0005427eaa800300800dcd0dda18803e08b3b0700002c800a0804fa5000498800634785c007e080040f039f9080080800301036e80802806d1d0001e64a754001e08004eb47d108804801a8680006047e8c0020081b74b00190c801c2d2634000c0800b8d001fbc801408002e718a67c8024,
  0x8045f7008d24810208000c5013ce0802a0455f4000c09f0840042443e5000020a702400a02526fc001a05c07800101ac74800740aa41000760803b89000aa48024080269b009abc80387a0fbc001c465864007a08008bd011260802a19cb74000c08032e900fbec801e08003a10048b880060801ad7020bfc804808021af0ca874819227836800880800083059628805c28cf10015408008bf016188800c081bc550007b08038048f8000de08013f90e06748354494024017808ad4dd00003c802a0236e80026084ea4000408172a9000fe4803c081553f0019ec819461b16c00040803f7900411c80da0d95580058080007f080040701ea3900020800f7f04c2ac808257c15000260801afb01b14c80100817207001cec8024080c64003e5f1ac0000a0802eeb004884801a084e9bf0000688004080ee090012908042081c9c7000084805608011ab0016c08010,
  0x1fe2e0001e1d83fc001e3ff2a8001c8c967000060829a9100027c803c04560c001422a32c001608007eb0031388018262968007e081b20f000f3c8050116d2c004601d4c000681f5fb0003a080058f109cd482ba08319090001b88502080163903138c800808215ad0002bc80702da6d40006080dd5f000d688068080017b0095188006080f38f0020248006157760006c0a8bf8002e025644007a023f7800040806f5300021080240802a7305809880a2026a3c009c080293f095d9c808c29ddfc01060802fab00fd9880962032bc000e080134f0077c0800a08018d906ecac802c14203c0022024b7000500a3b0e1000010802a07a72c00420800989002378804e74ac14002e080015d0d32608012081fa4700060c8062080092f88e48880962bf3f4010e08004c1174350806408002a1080b3881e0c154f80062080dac900011c8400,
  0x80062f0072a0814801c83000f808002830083e0800c032998001e08001751a8f34801e0dd870006a0800b152b5a14803e0808f8d0044c08040080017f071640801a08006c51d5b6480723fae9800300802d610015088094080051502616080481cebd000f014abd0027608010c10767f481ce08001d306dc388032026c9c000a9c02d00024176448001408051c1004c4080400800209009840807e080041901a8ec82b4080189d002494808226869800b0082afbf0000b8808e6e7684006e385180008a0e4064001e0745300036b13a4c00dcb0ae4c00020800c89083cf8800602fb0c0004080062b002d6c8350261404001e083eb6d000308800a050a540062080015d070e40804e55b06400040800bdd01a9948014080006d39ba9480a036b094004808c79e500005481a40801fb5053a6c80e012f1940042ac5f68001809c0380024,
  0x11574c00680ac3cc006a08059b101501880680807fc3006368800a08033a10154ec803008001bb0756e48012080002b094890802612512c006603374800c60800a67127ea48016199ec000da098990100001c806012456400240801a0301f8ec805e0837d80258cbd9a8042c03414001522d170c00580801c8d01bccc80203cd78c00041d6274003208003710073c0801e080098900346480305eb38c008408120c000608005cbbbeef080180808c9900c160807c02e6c8001a409d6c00120800a395297f081d40eb8e8005a070c4c001c034374001e68fac00014080201d01ae58800420db1000020803e57044c2c804c080205104e534808a0808a1900a7a0808c1d32a801780839b230000a88096080006108000c50634a5006c031d34013ea48878026693094c003c0813dcf0001e481780820a4d0012fc8066081aec90002e8805c,
  0x92c6800548958e0002e080008908000c553fba50092080004908000b307d6e1008a1ae60c00c0253e74001c0770ac00240853c2100024c806e08068590010f086120697cc00a2019b68003c080015b1117f0813831e0e0010209a484000406377400128107b0003007c0b00008081c8d9000380801e08135e90016fc80040800095080025f0b88fd001401e0f4004c096152d00000c805405f1fc000c080007f02b5cc801e219180001e080dcb5007254800608005ad00a5788072082a81500024c8030405f3c0008086c54003ac6a5f0002403d038001e080edd70041c48086081b919000260800a080296f000e9482764369e0007208006b915761483b608089db000e30801c083714b000078800c08019b10fef4080301cd5e000b4648c78006c08000b31a03a080840800029110e6880201e56c8007008008db13042880a4033c5000162bca6400b4,
  0x26032c004086b20c0014080011b1d33bc8042080064900fed8803408154ab000120804808067850088b0801208082bd001dac80480cd0a4006e0a97c0004604d8bc07e0080036d0050dc80b4080075515212480120a7028007208032f30245dc8014148964001c0831b3100021c801e08000650e3d78800e0800f2500158c807c3aa5a400aa080103929cf00804c0867fab000048801a462ecc00547fee6c00460802363041d0080260804963001244800608a5780022080006108000ef040675001a08181010012b080543669b80006689b6c00240802b3d01ca1480420b29d000220800bcf002ebc80120800e27001cc8836808017cb002758842408007c900a890802c0d4408010608001f30d0764802a0805ffb003918803c08001d30800251055e010024039c18003e08083ed0002e480280801e6d067944800e31201000420a8e4400520801c2d001b488008bc2ca80034623a3000d4,
  0x8004070108a0802e08002cf00882c804453356c00040999f1b00000c8008080021d03e92c8034094524001208011690013388090239fe80018080da0b000d3888fc08233a1000070805a0232b400a6100001164923080300805c6f00795080060817c2f00122480385c5994001e9765c800060802db300e9d48004080ae6b000444801a0801b4f0dca5080543c23980076c0e40c003e0801d090200e08010080493d02c8808032080045d02a29c80120aa03b30000088070140c580020080222b002b88808e08284b90009b4816208001f30084d880ec08099ad001d20801c0805035013398807a080f755000de480f004489c00420803373011ad0800c08007c94a0468800a9e850c023017a4840364080c32500164480620655a80042098b3c00360800d2d03341880660a60f4002807202400a2086866300010880240ab96000241642c8000e0802821072214807202f0480012,
  0x8014d5020ef88054068c10008a069f3c01162d5bf00630153e50003a0800061080024b056a5500c617fa30005606ac640024b0cfd4001e08001cda3fa20802a082c00f00028480ba0801669015698800c080017b2918008004084a1e90002e880183af1e800365b326c004808001e70800503009265001a50700800340801a1100e1308026080037728a1a480120801d71006c408040ccc2400026080059f00d91c800a080009507eae0803c080031301588880968005d40018080034702073c80180804b6500a2b4805050dc7c00047246bc001e0809c5f0006d88030026ef800661e2f04001e080048b74f5b080620cf79c004e02425000d608004451ec3fc80b4080310300dcec85fc7e175400be0f6168001a0b4adc001887ba8c00820800949026dc080a4080510700588880185e5cf800a6080d03d000444801a080038b0079788006080092b03c2e480ae,
  0x801a6b0ae54080440759c80030088dd3f0000288046080560b001a0480a208002e36da5988006520d1c000208023dd021a48807801bb4800480801d5d001bc8803070064800c0146278004203eeac0016cc7f68004a08296510000ac800608003e5c30a788018a0d9180024080038b032d70800a0804d4100eb1480da0ac98800cc080062f2da15080100800c77040ef0825a080546d024374800c0806cb3000b748042080415900038080420800581008344829a0803afd00197881d408051890002e0803c0d71980034080fbc30012c0803e08002bd05acac80a608043f9000888805a0ab156300000c800c080007109002480360802d07001d40822e08008c3351d2c8044090d9590000148052031d8800060409a4000e08000d30800269093d310064099798000808053ff034e68809a758c7c000e0800a3903672880360815ed10004e4801c047a54005408007130fb40c80e0382d84000630db70007c,
  0x13d4f4006c0800c1101b8e480225b3e1800262103a4003a3e3a18001a04deac000499b34c0050080ea110006dc81260804d6b01672080160f58ec00300800b51001674806e08012c1000ce8812a6cb04c00180801271004734802c0800373080044f0050a5002e19d640003801ad100124079c3806aa08001d308005b300d1fd00e87196340008087c9210000348006801b680004080006d0800241021241004a01de6c00a61caa6000203206e0002202430c000e463940000c14f75800180811381000238800401bc30001402afc8001006a9f8001a08f30670000148016080f4450001c880c0723d380024080002f176100806e080044902518481380800a610023cc802a0eaca0008202028c004e3ba84004448896f8025e0802a5500e2a480e60800665034c1080160ed12c0002c2e880008a08015250030ec8016,
  0x82664500024c807461c3b4004827a024014a072178004608002b320f90480180800b570383f480067b9f30008a0804f25000e1c807208000ef080028d012f1900a808001617675c8800273839400ee1a4f78003e022f1c002e0801c81001110801a0262cc0010035034001404d29c000c08028bb00818c804e0fd840010c0812d9100367881b808012d1002a68816208032770141bc849c1566b4001a1ea9580016578ab40030080215f00090c800c08008ef017a84801e08000a3080013d054a39001408034e1021980801e08003cb0d028c80583cb9340084043e54017c0805a7701d4d4804608002cf5f638880080aeec80060aff4f8001e055484002e0848a000eac1a544001a08002ef07f558804602196c0008045e9c0010046b8400a81ef3cc00300802b4b01dcf482a25dbed8033a404fac00b6174ae80012,
  0x80128f000f9c80742cf6d400a608000353813788122081348100152c805a08002e70127a08048080e6f30012b0802408307bd000448805a0801949000b84817408008710800971001c8504bc089aa8f00002c805204a430015e0830307000934804ea2bc98006a08015b50ee824802a50cfd0001208023dd0ba1a4803c080005908004a30709bd002a08071210113a080020c7bebb000004800a9656280030080006d080010f8383f9002c64549000463e132400440800df300211c802403259400b802a39c004420a1340028083afc10003fc80a408019fd000bd48226080069d0024a88030080078d1f20a8804e0c72540090080d72100449480300894951000024804e08013f917ca00800208016e5079424803a080143b059718802a45f594060c08073e7004ca480660770d0002008374f90002f080120800a811b082480060803551000c20801e080432500121480181ba24400060801ebb0319a880b40806c97008e0080060265640058,
  0x80a17500019881140805777001c20813a080265301b844815c09155c000c0807e9b00533c803c0558a400301af3840012080078b4860208046137d24000c0802f7506fd2c80aa021e48000a093903d000024802a0813b8900060080382e29d0009a0835a29000144801e0803c1701dee0806e20b5f4000a16d0d0003609f042f00000c805c0816c6100049c81623878d8000a1b9b3400600802fe701d22c80025b74b000e8080a5dd000ea082d63426b402281a351403120800dd34f008080e00800d2d046e40801e01e31c001c0800d6974ab94800e0803e65032e30801c08005290126a8801408f3173000010800a08002e300c4d4808c078ea400280b7ef4000603cf480078080016107e348801a737464002404f8bc005e08031ed0127e0801e989ea4000e02ef88004201ba34003c080048b004804800a0800c5b02d678800e0801c4500778c8028,
  0x801a3f000cd080162f77ec0048083af3d000054800e07a758000619ddec001c133c8c003008003ad33a02c802c23ce6400040804bbb0006b4805008007730397848010080011500d68c803c08020e7001f14801808006fb016584800c0484a4002010f73c006a081989100084080024dea2c009005e8d4005a026078001c0801c2700dcb0808008008f50de170803a08005fb17fa3c801403eec40054028c3c003c100025f06505c83d0080139303b63481a044a2bc037e1842f80034040fb000480800167080020b06dfe1000608001af9af7dc803608079f3008ce880624a252c00160800095018be880d47b9d90000409dc6800204eedc8007625af040084081fa030003fc805c080035504a48c80122c16b800040800d79271c50800e0573ac002a080006103a7008028080033b015f9080180800d218b7e808012080029502889c82cc9a6c0402fe,
  0x30fd7400920821600094084e6cb000048800608000710265a4800208008413a52c8807c7582b000060876f9100003c808c0802735020044800a5367180014082e4b10000508028080019125da00802a0809665002214800801a464001c094eb400360803e1100292880b6c06c1c001e023530005a09484c03340801c8b003d748024992b2c006eb2fcf0005a035674006c080e9630045dc826201a940020c080893900a0a880242b022000b82ea5b0004e08009ad118cbc8002107cb0004c1c9ed800180801bd7002028803e082c64000a080c59f007fc8801a080017504d47c805a080004308000d3079c71000a02763c001e02ae400002080078d012a6c806603e05000103176d0000c0474d80042baa95c002a684660003c07da780014055b4000180824ec900119080cc06cb98026e08001f3014b2c8776,
  0x8039bb012fa0805208000d326f124801408001990227a480162cfaa80008080144d03225880540ba4d000040802bbd0009a880420311f40024082b0c70004ec807208003f10ccbe8802c138920000a084d82b000054807a04dcd8001e04612c005a0800eb92500a880ee0934f5f00002480320805a290008388480589f5800280800011187e788002052214001e83f9a8001c0801085004ce0803208006ad006f2c8058d5dd6400ead6bf18005c08055f3002740807c08001f302227882a29db4c4002e08006d91003c880020801d89005974800c8d862c0006080024b021d00806001c1c0001c10f90800a808001c91d779880300802abb020e38800608025430099cc805408055ed02811c802c0854b530000c48028078eac001e080da29000540806c080026900e71880aa08003010600a4803008048b901079c819e829228049c0823ab30006c080b6080015b02656c80360898d80172,
  0x2e8bac0036080150b1e2310800c08009f71d5d58800e6356e400120f6fc800a241885c0012080253d000a70800ab4843c00300871ba900012c800c4f4fdc000c5c66dc001408010391b7ba480040804c6701d814807e100000d6930008024080007f080023902203900722f940c00300800059056244809c08003a9007284800e8ea2a00042037574055c2684dc00cc2e230c001436a03400641be93400da080e717000178802e0800c6d009b1c80140443fc002a080103d081b50801602d0cc004e3574380044506c80000408005d51f8828803c080128f00570080120a80fc001408037ab0009c48052080017b080028102e29100380800829b45da0819e0807ea7005e04804c08008bd002b44818208004d50e5bb880067f26dc0018080630500df3c803a080332f000b5880260805b87002b8480b4b88d64055208164000ca0800f4d11160c806c08025d900c444801a,
  0x1a198000406bac000020c0cf40004cb9acc001e0800f53432dc8802a08006536f488480142993fc002806f6e4000c0800119037ecc802a0805a0d004440804a080cc0d000a048124082146f000ce480180f048c007e080c4a5000708800803bb5801560800241c3e59c801621c6f0000608001510171b4800608076b5000df8802602d31400a00800125475ca4806c0800641002a6c806e0249280090080096b719ac880c62cee1402284d1f8c021c0804b1300310c819654ac68004e0a9be4004808029ed074694801e08000a70e8ad0800203d83400065b3ae0002208161e70019748006027a50002c080f95f002ae8803c0802be702a280802e080060d00a47c8020080025708007eb00814d002a09115a1000010800a091e6c00320802d4d009bf8807008058c7027d38805a8cd24c0054080008905e1ac81e208019810810388048080ab0700ba9884a20b922c0024,
  0x8001d3aef48080aa083d7590003048036080035b009340803c01cf18000c0800599019df0801e4ce6bc0012080011b0f5d50804e0813ee5000514801c08008f50024fc80320800be90471e8805e080f6ad003b3481160804cf1000af080300829b870007908034081db1f0007088050080d4270001b8802808001910ad77880800802ccf008f388028080ec21006a98800e3a147c0010080e2ff000114805c080004f08003a10351ed001c1ab0ec001a3b75c8000a08037df0023c4801808a5af100008480e0080a6910001848012080020b05d3e0855e08004b1080058f009d8500100802f570903e48080080a07500023c802408014cb0025f480300827b3f00005c822e08029e90076c080c05ccfc0001008000c5127fe0804232250c001e080006b2d012080440800751002de8802e0800dc90350c4802a080628d0026e880180800821009a688072080092501038c8050080e4b50001e4803408001370220748012082376b000648801808447e3000048805aa57074001408468a300010c838a,
  0x801ea100194c8010080240501b4448092080037708004250086b1000c2c642801142219f0002212927c0006578d00000208b1389000014807208003977e64d8804208001d3081ed4808208001bb08007c90089d1000c0b5ff8000c02a06000e608029d5087e8c807208308f3000590807208638f90001c4874a080135d1889a880ba080031d3bd0d480060800463003ef8800a6bee3c009818c76c002a0801d630dce20803c08015170200988028583938009c08006f735e9e0800e0801933004abc800a0800bcf1241d0804abd58dc00102d5bd40012080ca25001c6880500800b153890f8800c3246e00030080187d111100802e65e83c000c020bd4000c03585c0030080622100acbc80b455f26c00483103ec008a05f5c8006c0c579000724b1fd4003e08013670068f080221c48d4011a042108055e0817489000594825e080112d3449a0802c0801d210f7c788004,
  0x12cbf4004a029278001008003cb042c48803c038c7000a4742898018c41d4d0004e080307d00694c80c060868c010e9c8218001c08000710b7000802a08002591caebc803608000e908001253d68c100609c7980003c081805300025880c00800d3f011448801e0806b9300315c800c639504001409f83c00ae5886b001f008034af084ff081d608995f500004c801c08008053cf45c80921aa5f8004c08006bb00c4508018080059f008d00807a336a6c00409ee3d4000608000bf75af80808c0800049080075705615900de0800a1310accc8076080c491005640804a08061e10023bc81482cbb8400ec0800a390170448142080000731704080020302e40094099bc4003cbc2dac003e5aaca0017aac126401fc0804eb5001314802008060e900eccc8034080108700114c80382dd0e400b88d617400c6ab4aa0001e080741b001e3c80020800eb15007208006,
  0x80ca5b0023e880240800097080028d03f8d100ce086b7c50000bc80be0809cbf004f688026023944053408018c103d55c80760801c8b00a038804208081190012b4806801bfdc001208003b3095240803a08182c500014480360cab6000080802807001450800a08103270004ec802a08000590800251063b59000609ba7e900000c80e0080affd00127480a8583fcc001604afa00050080002f55900080100834c55000120800619cc44000e02e648001eaecdac005ec300c0012e11456c00b8080eacb000e7c802c08032c9004c3c801c0335f4000208007bb0020e0803c143dc8000c1a8cd0001008539450002d0801230ae54002402e3d4008c0802f6f00217480181f951c000c0edae40052080055100864081ec5b5168009248eaa401120800b15170820814608089cf004f9c811a08114890002e0801c31495800080804603000bd8802a08009f70094fc80460800db7018858801e,
  0x33084c00a436180400b20803983000e28803c082574d0001b0800608001fd05343c8002080060dd647a080340801607095958802a25386c006c080b0bf003d8c80c813fa4400d871e32401ea08008e9005ec8800e08023ef006a0c80120801a51001798803008076850043b88016d16c1c001221eec80018cfa758004e08025f7031344806e089aeeb0000a0801c488628000c0800d55015bd0801408093a7001108801c0d263000380804e0b000b00812616e6a401800800ef9001454821a0801ad500ca808050080d4590038e081181e6090003608256b70002ac803c0831193000174803808009ad0065cc80520801e89005c88802a0801f390068ac80620802f5700ac6081500f3b0002dc58e968001e080157f0015f4801808006c5002254800a040338004e0565ec002a0f46f80006080ed3d001644805a39dcf8001808100b700256880923d5a5400120801741003fa080f4,
  0x1fd1f000a408003b9006a4880cc44b07000de08010f30095748064080004908001f703744d00de0842f250001b0800608004d508006d90038dd002c038a5c002e08031d50006f0800608004450fa9d480ba080020901d5b08032080e3770010f483ae08300e5000250821c08620830001a880d80c85b800ea087392700016c8046080023901f9f8801a080597500379c8010082c85100078c8014229684000a0801445001b48803c098340006008015050582008054a5b8f8001809fac80014512900000a0a0c25100000c802a0800047099138802a0800a4903e7fc80c00801e1703570c81200e409c003201c460000a0801ee311fc3482ea045778006608ce24004608007cd008ca08014051158003002ef48002a0733ac000c95d93400340801c3d171c0c80420800851053700808658f15c04f608030790065e8801808009850791b8800e07b65c007e021140000608027c101c4748010,
  0x800c890038048072068fa0006e08001b108003cb008835002e080baaf000ac880140823251000a00803a06b9ac00720800b2300736880b008003c70eed9881960b43b4003c082f5910002f4803608004190b9c88802003b128000a080d3150006cc804a080af430040f0804012e07004c808000830474c080a8029310004a054cdc006008008f52847a4807201e8180042da5354003c0804f8101a5cc802a09e14f3000008805a4f35f400460800a130114a8810e080072700200481c20811b6f0003788056080ace100148480240382f400a6080023b211a8880ae48543c002405a4ec0020086768500004c808802c55c0002058750000c7d913801aa03a7bc00c008001eb32b4148036081cf8d000388811e0809c9d00909c815e08001cf08003cb012701002208011f5001a1c801407a284007e0800e4b22760882763e6c1400040800f67200a3c800e77496800825affcc002a,
  0xcea98004e086a4390001fc805a086e42500012880a608033350203f48266084bd130000e08060619fa001800804ffd000520810c080c437000618803c0802ff5007350809e362df4004c0801223002034810e082ba05000c60800608039ef02cb8c80a408016eb032d74802408ee3bb000014800c02b1cc001c080062b00c8dc806e322738001c1b55e0005603f9a400760802f0901a718801e080f93b00284480320800551199bf88006080bee70004dc80ac3a6ac4002c080562f0228dc80464126e000303ff54000420bdb4c013208017b31c78388248085f24300003884780800c915354e8808402be9000080688c0003042da60001e0800bcb002224802a08007f7003b3080160803607003fcc800808043e100a084800a043680006e080007104012c802a0801051003bf080b202550c00ba0740880050080059f0064b8803412d950004408002930617c88034080081501d880801e,
  0x33c27000a4428888002e087dec03e403dc8c00380800a75006a7c800a81498000124e132c00240804219011c7c804203d7700054080b28b0015788012080591700098480260806629002af88018070a7800880800cb3014c588018080350900772880920fc634001c47d78c007a0802f7d0197f8805e54b724016221235800382c5958007e080074f003dcc808408006fd174d948024152c84009a0801021499ed8803e089b4cb000044802e0800827005cd08026080038b28ceac80360804f6d0007b8800c08003a104e9e0809002de8000160666fc01b00559d400fc0eefbc02ee0209a00032080dd7d0011d4810c0c87fc01d63bb26800ac0801a4d02fbe080a80800bcb01cf508074243118001608000a703e5bc800e08001c9a2eaa080240979d010000288030164848000408028610007b0808a192774002609615d30000108024,
  0x804ac5005244802a08070cf0067508050080052f01f690804c0801fe101e768801e1026b4005008033b9000df48010584fdc0032080a279000238815a08020c5048d14820a04e5d00290021df00268080155f06c420811408137f50009d8800e4c7dbc000426f81400380804a8901270c80066a5248007801fdd800180800757003b48808a22e9ec0010080017500db84800c168c6c0002081bdf10003b880101bff78008c0819d27000290804008005d1c973b080b65f000c000639d3480058055278008ca81b70007c85960800260803c0101fc0c80d608012bf01ea80807e54c75c004808021af0096e480080801d0901007c80300806e93016f24818c01f3b4010c080332b04bffc800802ce8400dc29f3c4002c0813f6d0000bc8036080122306eb288108091622700003881feac405c000a0858d80008026188004602a7ec004e,
  0x608f8000a080085106f3cc802008ccbc008a0810dd1000290801e0802273003224817e07eb5800b60800679030694873c08323d7000444807208002a500add0802c080082100fad880520823fb100018c8012c048f0004e0800065971c4c803c080038f12341480320308180036c62c3c00061b3a00003a0812c8f0002ac802a05b1580002205da4002e0801c131317d88042080c51d000aa4802408001b71a6274803cba81b40026088c185000038800c080061f1807908186034d14004e1feab8019601a904003808072fd00b0cc81ea0800ce500ddb880020c02b40030038a0400040d8714001a08000bf066328806608053ff0017548210165d3c01b002aba40010080019900df74803c5b02b4008635c2d80058cbe1e8003c08003b963ff60803c081e527000078804a0801ef7011ee4802801e0e400146b2b3400360802011041b108016,
  0x20259c00440815aed0005ec802a12c7a8001808037ab037a0880300800fad2f9b18802a78a6dc00ee08012af00b028812209cfb3b00001c82f83cb3f400020849ff30000b080240800851002cd880900802911003a28801c0b71500026b58f74000a0801a7b0645f0800e080118300103c802e080b03f000348800208083e9004db480660807dfb002ea880180804bb5000da8802a03c49c001e0e8648000a0814dcd00189c80680439fc0058034d7c0066080072709e478800e08119390005cc80ca08246bf000078815c080351701d8208236023bac000408057010097ec8516080018d2adc8080540bc4d8001809c7d8b000018800608000b306909c80543abf3c004a1e22a000ba0800f5b061e1c800608008278ada6080249b1428007002cb68000808000efcf90b880400801feb121578807ed1e23c00144dbbc4007c1aba4c000e2234b0000408011d7017fb88038,
  0x80ef2f00064080120803ca701bc2c80044bfad4005608036e9006cf88018194d88004808000c70767d8801c08d94410000308050079610005293d554006e088f10012037a6f003ac080018534edc881ce08019c7041e14806c0a394fb00000c8026a5def80094080026b0178508006080d51300306c801a2d749000122641c4001e0829d890000d0806a31e474000e9f85c002b8081d5e5001a5080d0028a700014081adc7000568803008003b3020a08803a080031d009c6c800c08276e300021c80080800119080014b05240d00240868ef90000ac800a47efb0000e40555c0046080063d015dc8802c07f8b002e208000ad031a2480b88267c401640802ba502047c803408c7ca500006c800253a47800400802467005298802028a438001673a0f4004e08185b7000b4080440800265007c48806401ecf00024096866700001880124c574404da01ad900006,
  0x4584d8005005d1b803420816997002bc48426080433702b408800c0300b0001208033070081c480160287a0003e0377ec00301052cc00160800bcb0c33a880b008031d5002788807608000b5027a148014080188f12379c800a080164519fa1080247618c8005a0802a730007148074065aa400160802e6f001bc0802a080bd8f0002dc8024ab83940068051d84000a08000c715984080380800ffd0018108034022c0800060f90cc004201bb880036055cec00560800239589cc0804008003d135db40801808001f303855081c27761fc03480800925006864824601a490001a08001b7428434801e5375000048080642b010df0802a0802d650ab074802e08005770030c08014a4a8a8002a01d3840058030e94021609304800ea1bdbfc000e038618003a1ba40400020800065080012513f00100ba08e349d00005c80400609240026,
  0x805107003d38802c034310003408029ab01f8d8806c081d41f00009080020805db90055dc805a02b0e8006c0803b71000a4082708ff1a0008808005ab002970802008001cf15c070801e0c2254004008002c500aaac805420ebcc01260800a750038a080f212b6e4002e0803d37040ce0800c08000e905d498800c0802ea501bb10802404bbb800440800a391f31e08082080040906ae54815e0806b59000da08052080020b08003b900830500480800b1b01860c82ba0807c730013888028b3d918000c0800fb3006510803034ca100248029420001c080003b0f8da880209f5bb80004080735b0044a080840800ae701dda8801e289344003e92bd2000889b57100020206cf00076108a8c006e034d08001808053150011d880a20800acf33604c801008000bf027ccc802006517400847b3214001e080546b0006d08006a39774005e0803e2f0364c8805a08e75b900006c801e,
  0x801877039cac8076080022300994881209064680158342ff801ae12720c00480803e63004044804408106730002148006080007108002bd03b939004025fe4800380a299800340595b000780f690000085c4b90000c065108000a08010c9002db480844c6794017c080283d00958481de2520d8015c0e66d000c00c7dd0000237022c0084c04b8c009626ce18005e080260b001c4480200800125080018d0880050160020c34000c2230140014080235111071c801202d09800120801529002b34803403401400d425df84003608004eb0465b8806a0800a3900384c80320800053128de0807c93fac803c608274c900018c816816b1a400260800745018d0080108918a0002a08006530102848086137d80002e75678c008c0820bc10008fc803408005b3008d0c8080084592900008c82e20800649055ae0811a0800b032cf36c8022,
  0xb7c45400a84f235c004c401784005c080040754991c80360811da7001bb8801203f5240046080042d00d3f881e8019a7801e4080c39d0094b0801a028b04001c0531b4002457b2740068d3ae0c000a0800b9b978b88803e080aaab00026c800a0803acd001f68800e1a8ef400420800c8301c138803608002950800359029495005408006d9026404806478b9f4003c0fe184011a06c2a003d4080af990002f88018080109d0654b88036080a9c1000224800408188750011f48050021514001e0861d29000038803a084615300003c80020908efb000040800a08011e70d5c0c80060817e150004e0801a08116db0013b480726006280040030d980038849f88005a01b9ec04500c0ca4003403ff6c0006080170f13281080de0809ef90059dc80d208032990049508026081970f0006048018080016102624c8010257a24000e0e0068007c142d40000e,
  0x1a5ac800b21bcf24027e0aae180040080399b0040f8801a0f381400de301df800180ee1a8004008d0d8001e0cca44009c03b6c40030023dcc01a008460010000ec802a0803b1b012ac083100622e0007e080137b01c764805432fcdc0060a202c4006808581770001e4800608fde0004e25e2b400c408060e90052d4805a033348008a0803c43045bf4801a027a40001e0824cf10008a480420d0b80001e1a0924004008027c1006864805c080040f124d14806408013270d2d5c8426138d3800f2080b053000374800608008f5023ca88018080281f002588803c1391200010080001f0a9ec080b408061b5011e6881d40800c0b00381081320800d1f01914c80800cd234002a080210d0008a8801c08002690dfec080ec0800e170036e880541d47400010080187d1064a08002080a6510009ec80a8b86684001e084b6d70000d08006,
  0x8192010001a48002517910003a08008cb019794800e083edd1000260809a08006793851048258080181d023ff4811c05252c002a0828c79000a90804608000d306ce4c80b45c99c4000608102df001d10811008002ef348f7081ea080b7cb00089480260800cb3001e50808a02e24c00c4080bbcf0009cc803201a65000be080017b01b72c80380815a5b003304815c080469d003b0c8078020824000a0800071032e688014080016701a1a08082080002b08001f32527bd000608005c900ef7081fa0801073001504814202b488004e0804d8d01200c81340823e430000a48022080010f152a308032080cb17001a0c804c401a0c021208001991e11b08016181d3402646cb28c0032344de8000c079700004c1a2458003205ba540052080102b26e3e080d20800185063d14802608000c50541f0800c08001bbcd5718800a22407c00b60220e8009008014e700170880d805fb88000a08021410008048026,
  0xcf78e800100804bf1001158801e081165d0004ec801208004c15e654880420219cc001a3b4340002a080a81d00a91c807e08001c9066550801e080074b0108948010080013d0352a4801e0baaf800423807fc003008048cd0063fc805c01f69400300800b151f8ee480880b5fbc000e261e50017e0c18540168081e76d0006cc800c080735700636c800208033cb00cbd880f60800fb50407cc80fc01dffc00307a29fc00ea019ed000220801e170195cc803220cea8006408000ad062c40805a0810dff000684806e083d700252c71e94013818cea4003a0801d211c1958802075dfb800060801e4f00364c8004385494004e080036d06676880e60aaf7400128955580004022bc000c808369d100007080107152f0008c0811a1f0006b8801c080029526484080c2080b4dd00219480fa081d3ab00028880e61312fc01481d05ec003c,
  0xce608003a0804ed70172bc80240800cb50066248042080062f013c68800c2dc7e0002a0fa254005a04345803f66e6d0c00200804aef001c0c8058053ae4000e0800295080044900b121001e0801ead0012dc801ccf1b24008cb94c2c000c083adf500012480ac080035f0239f4803807277c0208080004f2871848032080017f016a80819e046a6c004c0f4614001e0800eef0011d0801207d70c00389863bc00f036d99c007611577001a001fcf002520c33c0f000004806008044d70014d48048080026b010cfc802828f08c001808032cb0004d480600c8c9400780810753000dd4802a1d4f78000813da58004608003d70800517005d0d00120800c77042738803c080092b006ba081e20be6f4003006b2b4002ec157200032c339f40010641004005409014400fe0944e6300003881d21da17400aa0800515039e808384,
  0x80005304c26080020805dc10008cc8006147e900034080bbed001458801a080006502824c8048080144d082ce480de0802ddf0007b8801038daf802360806343000f1c81960d91700314c85fe8029409716ef00002080d8b5f5700010063330000808001b108df80808208543b900006c800c5781cc000c01ad84002a0800fad01d7d880428a3d740002c5b670002408021e9003cb8804608002390168cc805c0801273001e14803c08009a900c1fc801608001d38c1fc0804808001df08002950081f1001e0988b7b00000c8116080029322d7f880ca080064d12360c8030080004f05dfb4802a080d535000c0080bc0802a6b006ff880e208004430cb85c814611e718034808000c5107378838a08002330869fc802a25d240002808000430800239159571008c080025f0078e8800a080080f0169ec801e072618000c0802a55023070800e0803b23001cc48060080657d00022c80045e2ffc00480800067080056502522501160af270000c,
  0x8008cb015d2c804a2189300024085506d000358802e08018c10936e480c81b43cc001e0800281031400802808012730051f0801a052c24000c0800b1b99eb5480a0089f5b700009c8026081db09000488803c083af2100032080542ca778022008003370498788590080b821001378800a1c39ec00620800199030980804013e00000384aef70006c1078d800de0806cf50002e4810208217750010e880600813c970000f880243bd530001c5248980024080253d00e550802408001c1014f28804808181670000a880bc08001150220608004080d63100094880060800c9500ddf48008d1f99c007808021a1039d9480cc0818eab001354802808025f7001584802a081069f001530805a383f7c00320828ec7000418800a08002b305be9c813e366af8019209cc78100000c829408000a308001070657e50018080247f001efc80240650dc0024080015d080016f029695007802e98c000e264110001808002bd0519e08040,
  0x4e4ad000180800425013e60809604e744002617a39800665ae42c016e5a6a40001e19d6ec001617ea28002a080041b003d5c80aa291e30052e0880cc022e0d8458001e4428dc008e080094d0a33e0803e080789700136c80460803d1f0010f8802a037df40024080f4bd0004ec802a030858004802626800180800869003cd880140800493397cc0800a0802485004c74803c27b7b400020269300046300e1c005a085939f0000f080320bd04c00400c54e400060c3000004a024bcc00be08040b10030f080325f6494001202588800f06237380010064ab8002406cc6000925fbf54039a0800761007248840808002d73f088880300d59d800060802a25002d54801402189c00240801a5106dda480240801549007a44805e14701800540769b0007808003730348c0801e,
  0x27c08004e0800a675b142c807001eb1c004408316a90003ac806608007791401f88042080038b00d97c800401a364003c0801f0f00d2cc803e0a3208003a36faa40062080137b0062c084960d1ea401b247d310000a08003fd01e27c80cc08013df0ec13c80c8080d51f0006d4805808013910291e4803c02b50c0078080665b00c7ec808a08000e9190218801e1673ac001e04abb000380800089138fa0803008017d50098008012042b6c002a080ce99000178805ab37454009c0abc1c00780800ad90d996c80220eb728001a0311e400188174a4004e0800db70016a8801608014d5006b4c8098080075501235c810ca13a8404c4080b1dd00380c8174429a6c004c08001f706d614803608009fd001f8080142eee1800460ec97c000e0206500046083de4009801fa2c009a081a6b900084080260e4964001c0800eb700120c8096,
  0x8048470015b88030080890b000598803608097cd005c5c801008003fb065a2480144777fc0040080038b0155ac804404b6a4004626b470004808004cd011280800c8e6c08004208017b90106bc805ccde03400c60818d5b0000a08028080a1530020d0848608031990043a483d8080534500d8e4800c080003d08004bd0b89ed0080080c9df0077fc803a0801c4f0040388032080ac61001504808208000433b6be0802608011f50833cc80060800949294b9880040804d1b0020408108601110007a0800f0d018e3c80b20bd3d800320658e40042057bf0004c0209580062080156500410c801232ed30013008000d329f670821802ab2000901d51c0031008019ab02bce0817ca18108000a08007cdd86234807e03be68000640ccd40014080115f2427148070081106b002004805a03d2f0005608015d7211e4c8028185a6c002c0972e1100002c8016081e64d0012908008080c005000440803c,
  0x2d141c00ba0808c6f0069f082660809a13003d948018245a5c004006edcc0044c96b84002a080e4f5000178801c080035900f78080da20d124005e0357300006081c840078080e3e100758480380800d1f015d5480ba082e5fd00005080c60c856c046e08000f107e488801e0f88c400280806857000a5c809c080008302d0e4800606b718005408012bf0012f0805a2fc9c4004a050098005219eda4003c098176b00000c801407919c00cc075d1c008e08000e508001a5012ed100ae4e6f840014080166911f3e48072370a68009a0b18ac01e208000c501a6f0801e080058f720ab4800a07f3e0009008022030b57408066377a6c00c008000f108fb2c81380800283199d7c837a08047b101f670804c082b5490000788054023130001a0800eef10ba1c80584f764c0098080115901c69c80dc080002f0aed44803e0800755a8ff688076080ffa700030c8032,
  0x62904007e080c3b5001b308014080098909b938801805daa800880817e4f0027d881f408003290047e082760805a7f00a3fc814a08005270159a0803a08bb50b000024809002b5240008080510b0006048076080028d00a830802408049630040f88014080676f00d8a0801c08c5d7f000018800608000e908b74c80e608007c303443080100e9fd0003c083a0a5000048804208003773af23c8008081f8c7000bec80520800b570ccd8080540898f0b000018802c080009d02f78080040802a8302d82880380866f970000588034080002f15afe08066c3e634002a0800607120d80806c099af8004205a27c01fa0823201000130823851ffc00008db49d0002a0800cb30018648042080380b000da8800401e450008408185270003788050239828000a0714fc005645bf780118acde38006628947c002608007eb0800971001ea1007208883400100859a8b00012c802c07f9ac0028a72a340078,
  0x80ae130005f8800a0801c27001cbc8060080045d081a148006080d0e7006c7880060803f5f0005dc80665478f00020080d4f50024d080280317a00134099668007e080254f01caa48042080009708001c9034ec900360801aa700aebc81c8625f4c018408000d3080023b020fc5004ed2ba18002a0801fb50074ac804208002e7922440800c080011b08003350641b9001e0801afb0780b4803008058f900048c8048081a693001f2c803e34060000660804bcb00057480760e2a2801ac08013490016d084680800ae5062ea08018ba7ab00048080049d018760801008015f72e6440803e0821cd3000094800605162800285a09780002080a9390001548028080076d015d74800208431dd0000b0801c080008302bcc8808c08015bb04ed408064081092b000168806c6c4fe0000e0814ac10003648240047e940016080187d0868f8803c08dea000c6c2de1c0042080072757ce108030026d30001e08000e508001370182c5006e0b79880016,
  0x80032b0fb618800c9b99c00018081e425000d90800685c99c0022ac6ec000720a32e400b402777400240801d5d0104c4804405cee40006080307108951880422e30ac01000802fcf00099c8032080f847002b70802a083b6e900019480460807b770089708008ca3640001e740f2c0034080378d000f2480e4990f0c006804bf040508156dbc00ce082cccf0001d8800a389cc4000603a4b800440339d000280804e5f001ce0821208035b7001384803a1800005a09818813e080017f014c4c80721068d8000808000f10249c88030080361103abc880040893f29000030806003ad10008c0800649007a48803454c9f000020f6ed401d20538f802c0080d0c10001e880160c081c002c2d76e4001e08001bb008ba880400801537055788802a10a67c0072067ef0002c032e2800f6d297dc03a20a5ff310000088090,
  0x8001bb080010801a02d85c00720361a8011808002f9062028801408019970ac6408024080177b003ef880780800ae70186c8801c0de2d0005602980400b231fd400104154bf800480257a804d403db800076086184001e080386f0299e88024083d1e7000210805a03768c002408494bd00003c8036080581502aee880420805b490014dc806e18a678007008007cd0025388050080030109efd880422bf5c4008408081af00993480181b14ec007602baa000020bee129000004810008005c900ce7c809e13eaa0025c07ab380002084a90b00004c80060800f295e2338801808383890000e880b2082e1ab0000cc800c0801a2f0c78548012080080f012288801a08115b100025c8028080a58500063c8336080029304738880180806ee9000be8801a08185f5000f1480520804879003ff0801a080074517c8cc8066080078d01b2b080b20fb3dc01bc47105400bc0805c770003348012,
  0x8000e907630480160801655000d0880ba0800ae7001bb4800c05a8ac001808068c500582c804a388a78002e0806d2b00be7480240803335002454800e0f6e980004081300001808000b520cc708012080013d030a5c80487032cc00b4033c6c00d41e927400543dbb3c00780862a710000bc80be080280d009738800c080004fda322080020801145003d34800c080036d413be4801c08004cd00a674809c080c77300087c80c20804c0f00133081a2088ad7b00003c825822caf400120e7558005454ea90005c3c777800f40b235000fc0ac2d800c62dbae400e6080020b011e60808e1ebacc010e080009701f42880020800bfb016d74802408007cd0337b4800404872c002a1383c000a4080d40f0017d8801030268800560b32f4001e08003350162b080900806b2d0002f0806c08283e70000e8807808010af07f228804c080029508005d10068d10032693f8c002e,
  0x82920010e083634003608020c5027eb8800e02f39c0006082296d0004f080540b514800065ae85400962ae0b000520814e090026ac83aea9b51000de89fab40008b5a05c00420801537002000800a02a18c001a373268005e0800cfb0384fc80247cba2c002c3e765c001e1a0f60001808030ef000cb080ac0878abd00004880140805111000fd0802e08001a5080033501ea8d000208171b900029080c6080326b0004c4808404eb5c00dc08008530032ac801266e220000e0ce014001208002ef080035b02b42100d2080236b051bcc8066096fcf900001080180800a7b0461c081f80808369000770803a080152b23ed94803c0800029080010d12fbc50032274e80000c080017b033578804606528c001a029a28010e080094900e3d484f808002510ac88c80280c06fc0012284e38008408000890bf5e0803c0805ad3001e788012081f1ff000d74800c08000e508003a10123550014,
  0x8476290002c0808208006c5029244802c080bea900266c8028080450500e5bc804e08121b10012488096d7f514000e0802e9700f430801c08007bb00d998802408001375b173080720801d71000a44800c086305f000054801e0803ec50041e880320800ffb012b3c802408004cf144c7c8076080024b00b16080740808819004e88803adbcf6c02c608046cf0009b880100800047080039704fb19002a36018c005407938c006e8525800010d6f92000020808981000ac4801c08002230272f4801e080052f065298800e1ac4dc008808000b312698480300805a29020b4480b033b3cc001e0803fbf00304083a00807d8f00678080424baddc008c0801edd00357480280804789000594805a08020b900a1a0801a023174003004b3c400160800bf500642080aec433ec005014f9b4000c080f17b0009ec800a06ef28000e08005570141ac805e846120002008004e103fb60806608003fb9d641480460809b1d0070688354,
  0x22b08004620f5d400147454e4007201afc00006316d74002e55da78004a8628040034080357b07c614802c08011d702615c80400800133011c1c8018080092562fba4801408000f100f12480062c7da00010080006504c500806008000ad053340812e0bdd4c00a602ce6805a60a5504005608007d3096fa080c00800fbb00cce0802e080015d226df48032095fe00024095408001808476d100003880420802b97089374802244c6a00032083aff300004c802e08002e70922e08006663b7c000c08006df0027cc802a0812be90003d880560e82c4001c01dcac008636219800fa08085a300033c810a747a3000661d63840082080001f07a760800e0800971a962a480246220b400580800335138c84802408017cb00399c806e080035b004ce880220801f1b0899ac81ec0804c610400ec84b20b5cc2f00000880f6080728f01900480108f0424000e,
  0x93b8b00008156080005e08033c1000a2c80369ca93800de080062300585c801208016e101201880366efb8c00aa08028df008ca8801c25f08000800800043080008904e28102fe06a7dc0074980684002a0889d8000a4329b400da080828500de80834009360000125b3d1c001804b2f40062080454100095880c6080ab0b0002bc80c01e00c4001c350a0c00080804b49006c04802a080006708000a7035d4101c2070e04000a080157d03ec888054074700002401ace8000e08013af07e8fc800408013270026648054080024b025434801408000bfc48e54806a032c7000420800977a923e4803c08003a9005e2c80800800bb701a90c801c6e12ac006608043b5000f30812e02f48c05ce706f980044875a70000a314694001e055620003c08068d70003d880200800053040b2880ac080044501935081680803325030cc0802008004cf08008db0034010054,
  0x80145901c598801e0233fc005a0801cf31b1d68801606e664003e080529300068080600800025080004f115941003c0a52a8002a0802ce1005dc48024080a4b900016c8156047900001603840c00205a05ec000a6aae8000300803cf1000de08006789ffc0014211bc400246ea61c00063ce6c8003a0f699c01463d1d98004c03840000123c7e9c00b40800905009804806e136378012408061550020d0812c11005802c675aae40018100004756247483e208001330f0df8802a02b41c01040814f47000884807c08000e9012834802c029e0c002208a74790000488002087ea4900001c80362c9c38007208020e3078d6c80345c3c4c00ae080016f03945080380368000012089704006096a78c0034ac0a9400187a487c000e0ac092d000008802408015cd077260807808002511b9df0803c080663b0131a88094,
  0x18d9e400d2910e4000523f9d14008c080f3af0001548082244c8002641352e801ce086078500008480a8080d3fd0021e48156244b60005008002bd00e980801208029ab001754800c080011b6da8f4804215d24000223ecf0400385b34fc0154080035b96846c800c080e9e70005f48008080485900035c8016080a4590001b080500834997000430804e05986c02460800a7b02ec2880760803c1700927c807a02b168000a50877c03bc081307f00027480ac01b6840078046f1400a4060df400220802867071b988020080116f0027388048080252700a3b8800688ae040016080008901fe00804a3ef67400b8081babd0001d48072041d1800601543680018080b0e100199880200807f790168e8803a02460c003e14307800100809bb10003488012a298ac01be021238023808007791f5768820a08001af01077c802c02543c00a2,
  0x8cd6400d80803145000dfc80640804c2d0053ac806208133c70000e0800a08002b308002f90340a500060edfc0008a08052c70002f48084080564d00456c8108089ddf30000248050120d6c0070080037102745c855e08004cf124e7880c6082aa270003cc801a08073e50026d8800408003d1430fb0803c0454f800620805e1300062c80120806b9f0007708072090ca410000348016cbe020006208017770009ac8006093f9c900001080961b638c00107b14dc008025ab4c006a651390008601b97400a608001070f38e8803297bc1c00060809df10002188024081dc5d0000a080120812efb00016c808408096d30023148058103494016405191c030009e6fc00a808c71a700008c8046080ba7f000d2080020e74ac001c08000f1038f0480121ab740001a08173710006bc81de0889d35000030801448e918010c08000d32580f0806208001250d5f1c800408019db0116dc807808381790001ec8038,
  0x616e30005a080010f32fba4802a08009ad0020e8800c05fd900090080025908002f50410d1007a080b609006d9c8048319edc0118022b0c025a08fb1800120808c8f0008cc806a08000e9096e7081100819a3b00127080de58b6f4001ec252e8000a08000ad080021d05358d006008b374003c08029210017f48006080037103b46080c8081594d000130805808000df08001af1acb210050082268b00008081982053f00052080299b0374dc801225b2280062065b64002a08000fb288bb080a808009e300f7a080700a26c0001e3e72040008cf16f400100813b29000144803c092e7400423d81c8003602e41c02c606592002d0058940016e080010f13539480b21d0d0000020270ec00a808043e10008e48052080703900d2788014080101f03dae0809a1c5b04001a08047c3001fb88054080085104ec70801c0d9ea80012cee17c00188395a40014,
  0x801c45001340841e08016b501a49c801a0f76d0005e080003d080042704395d002a08026ef0021c08030082ab45000ae0805c086378d000028803c08004eb004b50806c39789800ac08000b50bd600803c08092c30004388012080ecad00543c802c0803f3b002da48016313ce0001a01a914000a0801d7117e7888026abe86c000434f5cc00980dd29400f60d7e88012a09ab9c007a0803581001d6080220a40df900000c804e0801837042300801a2012bc001e086449f0000b0805408258070010e8800a0800b1b0feae4804e080009d018c18801218080400063bb72800a4080033508005d100b8c1018a94a01c004e080022d30ec1080623c90f4021c080acab0012c480f60800eed03348880580807eb90003188084022ef001b8132a0000f6080045d00a60480480d4c2c000c03f2cc0240080095f001dec8016086685d0000c0800c080149900cfd880421c7604004808540cd0000848012,
  0x833d0f00053c81200813fb700388c80480f634c012a080092b0fa098800c080016103ae30808c0800923249d48801c0e84a0000e08009e3007f0c8024c7abac00be0801279042c0081220805a67003284817e080121f01cd40800e0801a050060ac8028080e761006bdc807e148728004e0220bc00020804e17004948819c0801ef70a81808012027024002008041ef0312bc804206dcd8004008067510013c8801a080019107b38c80de021f98010e89be1c007208016c300f0e8810804a07800b80e6aa800f6080003b3ac23c817608028ed05fbf080a20803b5f03fc0480460802b3f01ad008030158d6000420802b97004674807a080048101da38804686af9c009e080183b00836080a005f5e0000c0804045000708801e08008e1002ea480c60800053034d4081c4080015b0714f8805a08007794bcdb4804e08057a9000718804203d64c000408003c700ec1c8006056fd0004a08f2cc500001c807e,
  0x8007270f080883f002d98801e008218030007588034027de0000c03304800ba0809b45000d5c804817805c000c0e8df400120a43e800080e6fc800b22c7ad4001e0895c05000018803c93006000320800d1308f0a4800467c5540066080686300037880da080008b03c82c80de08007b53f65688018b909980024080048b0c1600800a0801ce10bf3dc80240639fc000296ec200096080189d000cf4811a08007eb0034c080107f49a00018033570007808000c508001cf0225010006082a2f30003fc80b408001af080030100af8d003e029ed000160800b1507d91c80360800d03008d7880fed00eac0132407948025001fe78003c1ee100000e091fcc00280db6cc005a080025900c3608054080026519fe1880ce13c15c000a02b398033008009770232088020080062b013e38801c08013ff0022b080bc02760800465c3b5c0020,
  0x841af10001188018024058000a080034702313c804a0800071374d70804812412000582005500020080167504f3d080281800005080003d749be1000808002a5c48c1080289d4ac00072080f1e7003c54801470854401cc08007130b2dac836608092c50001b084a408000fb05af78802601ce74000608032f900a3908042081b5d700008c808208331c30000788054080007f01e600801808085a900ddd0800208003473d8664801208014a106ac7880ac9512d000080df64000100665a00030080b1650002408002048afc000a09f6fe7000018807216cd3400600971e2900000c80247372ec001466b084004e046408002408000fb0b3ff080e40805399003538800c08003ad01d570801804aae00018080013301e670806646a504000608003f515849880960d735c003611900000d8080032908005ab00b771004e08002d70861c4800a1082a00006b03afc0068083a9d900020c828e,
  0x40b08001e08016e100dd9c818c0704d400ae1d4c0800360620540006081370b001fa080780801357047ab080360800b8d2d0d4c802e080118d001bd8800e080311901222480a6037200000c02b728000e0c74805000004804008004250503c481b008017f300a6a4802c4748b4002e08002d77359d8804889f838015c0802cef023190803008006ad01a670821c08086410004c8829608050a1000a6480c608027770264a0808808042730008108014154768002463ae200064291af800660828b5300020480145c72d4000608045ef00b1b8802e082f95f0000cc8290080013700c3dc8016080033b19b7b0801a080063d0102948010080ca9f0010d4804a08035c30016488064100002f465c008068080811d000c50800a080091d024cb4805c08002f9469c84827601bcb801aa139c6400160800b577f9cc880960da9c4005608005292a6ce0809c080044300ac28804c080139f01851080c001bc900044,
  0x800dc9001f8c8002080044f2637a080a6210e1c006c6e2a7c001e061c80001a084efc001e08554db000310805a04f92400829d88b8008c0235c000460830c110000cc80e42ad98c03f0080035b08006cd007e55001208008a500385880140800fb511bdc0803c080006d08000ad059199001e020b1c00040730440146080d1bd000958802208001990200f482dc54f30c006295e978005a08016d90f2f0c801208001e7080045d01a3610016084fc1f00018c8074081b6a90000c4802a061af8002a08004d508006a100659d00e209c120002a35db94000e071870001c0600a800420800d2d08d7ec80020801e2f1869b0805a09e58400ae03c020042a080010f05049c8020027094006a08502f700010880320826f4b00088c80161c77a8000e0896aab00001c80040f8c4c0032080035511b46080362483a40012080026900e150800a080b32d00756c808c084afe100017c804e,
  0xfca8c008c08013d5001814806a0755d0001e08702b300003c803203e7b00052080006d08002830ecebd04680801583001374808c080048116e284801c048d74002417ee6c001838c3340020080664d000c94803608178cd00074880240800095024f408030237fe00024125d8800600802063001388809616ad14049c080014b0247d48026080062f405658805e0800c951af214800808000bf01c4e4801e0474a0002a08003a91b75f48012080051b0b8628805808000e91caad88018080166f006c788048080440b002b3880240801f670bb170803c0801d39007a58807808009f70a2eb8802a7aa02400020800b89008690804e5c82dc030c0f3e24008808001b739bd9c800608003fb003ae0804a074b040028089533b0000fc803604ea500014b6c2480352086ebf1000054801a08045f5004b108016080018d4484dc8008167c14007caacbec0030081dc9b00021c8008a6b3ac0004,
  0x80127313aa5c803abee2b8002a080004f469e548008080486b0045c480221cab20000685cd34001808000a703f1d4801808030a900dfec800e08f49f900005880a80800a85038338805e080fa210055bc8012080059f0d13e880200a738830000088132b707dc00480803605010c6c80fa0802c57011c408168080aa5d000150823a08001a504c47c801208004a30293888002cf03a4000c0a26a4007e01acc000040731e80036081b877001d1c819208032c907fa5884286ec42800280d8648006855749800280801613000c788050082cc4100006880040804a39000540809e0813f2b0007e480722b0460007e0800137158d948066026b28000a08003131955f4801208006bb225420803008001f7013bc0800c081af65001d88803e080acf9001334800c080021d031ab480d2080009d34cb7080a8080134922fc6081e6081249700254c80de0801159008d68801608005d521b24480c019afac000e0802eb7000650806a,
  0x806485000d3c8136082b1d5000c4882402457d800141c9750002a05f5dc0040252ef4000e4e05e0002408011a50041488022080062f01209c80061c849800728520e40024080021d080035b016dc5000608002935dea30802c3f822800960470440042080e68f005b18805808006fd986b688024ae6270001e0810c1f000bdc82663ac2980220b44a28028808013d5000d98801404d8f0003c0800427081268814e01aed40198095e64100000c80080800191360de480700801ca301e6b480322956d80016080bd950003cc800608000f1080021d017ac1003008000d30233a080200802ce901d42080481aaa10001c0802bf900d638804e07d8140020080010d026ee4801804a65c0006080295d000dc080a20802f6f00478c806a0805f33003d988014082aee30004008096080a1b700221c80820800cfb00525081a60fb194026a08008710cc490832a139c0c006008658cf0002548030,
  0x804eb30055f88030080013366f9488006092bb6300000c80720801a3f04228880f212aa2402f40800853054f4c80360be6d000100800107017bb0804e080026b030c24803c0803cb50086f4800c08000650f074480540897c330000fc80e403f3fc003202723000fa1041b4009e52d14003e8cb07f0005cd2fbc8003413b2700038080217d0a2760801e080286100df0c8030080236b000c2c803408003a12347a4801808000a70d0af4809e08000df080014b02767100280209a0009c01b3180014080166d00bbc0800a06858c000ca7b23c0002080062f00bff080523566040006080e0530001e08014080a0390003988078080006b08006110419390018080058105d8a880180904a800400c36d800780805fb30005e880801d37380184ae477002961d0e8400780818ccd0001548022080132705dd50807e415104000e9e3ed8001c260f400032c520fc003c,
  0x80ad81000228804a080686300351480340804adb01656c81162e516000a608079cf0044c48116080149f01ba18809c08025cd0fb5308096080049315d5dc804021a56c01680800425015d2c817c080037317114c82ee080060d0036208138080350902fbf080040315a80050116c980010a740d8004208025430032dc800e177da8003a080220f008ea48062104050001258d5dc002e080059fb418908024a32bb8006c08142810016508092080085907571c808209a8d80006082db4b0000b480120800b151b8478800608019db0098348054044ea4006e7120d802b207cb1c03d82092e4014a07036000660a430c005801a9f4000c0806899000354802c0808405001f34803401bbac00180801e13000abc8024080d41500012c808a668ac0001e069aec00540ba8dc0012080006b08001f7059719401e080001d091adc80080c2553d0000048042b5da580028,
  0x802ba9085f2080a408018d9002a28802e3d3614008a0bdf48002a0800d55008dcc801417c35c0004081cbaf0000fc800e089bea500003880ca08014b7007ddc806c4545cc037e9da220003808007ed04447084ec052748005208006550113dc80140802a8306b83c804e0804045003ef0800c08089db000898803a01c6d40002080002b091be0c070080031d006e40803e4370d400460804fff005b988006080062b00ef4c801e080017f08005c90096f1001e2132ac006c151ca400560f2830000631d06c000a08002230379b0802012eb1000d008054370002d080260255f40052054240000c0c130800020800b03159c048012083fce900008080120812e470000dc81ba0800107080017b128e9900bc08000d3015130802201bb7c00f6100003b080005903bc4101e2080064707879c80840be8837000004804c080008308001b703000d0030080017f24f204800206a3d80028080195b051b58807804b2580018,
  0x22f3f80002021874004608029e3000c18805002369800e8080aefd00247880c80800d55001438819008044f9001f08831a337504000a080004708001bb033a81003ebaaacc001607f638001e080254f0e8bb48038d7a68c02500a8e9400180800ffd03b514800e9a994000060817a370000a48094080096b005394803008053e9011e2c803e0804159004f908096580754008a25085001864a1b2c009a0b1e1000540805e31007998801a2b421c002e0806ffd0008e8801e1bda6400b61f6150001226131c003a08006df006438807208003b3016c8c803ca00314015e1eb9e001a408045110121a881aa0405d401c895db4400245244dc001e5b9370001291195c0042080363102a3b880d008010690f7938803c0807eeb0015f081824db1fc0024029f84005e0804c01002808802008e5e05000028800a15525c005a,
  0xa61844007411bbd4003a02d55801be0316ac02649e20b4025ccba054021832196400d60800509003960801a01d18c000a1a56f8001e073adc00260834fa90001f0805233624c0110194914001e08002c501717080dc080063d0262f8801e0800e5902f784801e080184d01fe608006106c8c000601c1e8006e0800d691213c48036080051b023240801008000954ae2608014089207d000058802808001d30e3028812c115dd0000808048e5001c408204019d780040260538033c0800b9300384081400800115123f40805408002930d6618805e29af24002a0802b550406c8800c03a8300014020ca800643edd8000bc080107917ab3881360802dc700e04c80b61e3dd000b20801bd908613c806608005cb574500801a0800665014774802a081e9f50003e8804808969ad00009880fa2f9b7400440307dc00b2090a78f0000488048,
  0x80384b02c618811a0800dc713312c80900805d65007394801e080e9b9003968802808004550b002880361a1edc000c03b8d400240922d4003e02560002a6080060d1a818c82320800827022d7080200624100030080037301ded08028064920001a0845bbf00007c801e055d50001023ead0007e0800d8500198c800c1ac784000609047eb000030802a659d84002a0b9238008c08000a701f930802a08046d50300748028080941301187480a419a1bc00960cc0080208032fe80150085651f000108800e0207d400a60802c8705db408012080eae5002eec81b008002ab06876c805a0809ea1000228800808012b5053b48801621d9a40014ab911c009c0d30f4004805b6c402620a0278007a4254ac000a54d4d0004a04051400281cfb0c001a5a9758001c08003fd0156c08032080079f005e048006080139100269080be,
  0x15cbac00200fada40004a1e284000e8e37e000a0080130d21fba080e6080f7d30009a4806a085fce70000c08036080035f031adc8062080098f0018b080222232e4000608000670b70c0804a0cc10f9000004801861a0b400a20268b800cc0817a3b002660801e08086b30022cc804023ddec00420c1da00024288b8800de0803481012b0480122ba8680086080024b0a91d4816808011c50e1a5480b21d98c8059c080f02f0001c0800603a30c00124cd270007008002230800773009e110006090b35b00003c803658de38003805ddb800040800be900b3408008b95b50004606519c001e080060d005b3880e6080d951000b5c8066080341b01ba90800ac768e4000808003d103b96c806415e28c0024081eaf70012cc80aa080bcab003a78806a0eb1dc0132080031304245080f048aad0000c0847411000048800c786a8000b0dbd8a000fc,
  0x89dee300007c802208004a909cb708018080160705a840800832fd7000220289d4004e3aee700006080af750006b4802402b6bc000e2e5ee000342143c801760c395eb00000480282f8c2c001e32bb00001e1fedec002c0801505003a64800a042e880024080285d02c730800ead6f54005e08016e500a188802a08041bd04134c800e09e258b000008800c08000890cf67080d016ad9005420801147005d14800408006d300ec64800208016d306068080822df03c002603af10002a2b6b14005e0800a4904c92080360800c2f0b100c80421a9e50002417cf2801bc08003c7ce5830803893cb00001208020770e01c48018057694002e251850001a019db4003a220f0801640801f670007a080a0af5ea000ec08014590365f8803009750801fe080cd9700031482da0845f1d0000a8802603affc001808004b1010684801c,
  0x8000a308000a7389d810012080276b05272480362f35d0003a09157d10000248006084b48700003080420a0ac400062fac60004809f0f0000c6a9a88001a08021130058ac81260800dd30bd15880ba08024290ce11c800429de7c00240802ce30437c4802a08016f7000ae08038307b50004c02cb38007e08089ff0012fc800c08006d9023544808a08012fd3c5190802a0801e4f0689c4804208001254dc2f8809c080007f05742080904323c000a40800617007cb881a20800269007bfc80cc08039bb06b16c805a08012710b7948805008075d900141882560802c17000c54803c080085f05acfc800608000b311cf58802008007b5039c888040be6128001e4105a4004a041818000a03e94c00140699d4002a080421f0015b882621672a40036080045d0d44a880620800239008414801210001f3048760813e08188050000d4831201f6c000b4080c3670070b8806c08043af004780804c080068507e678801a,
  0xd6fd40020427c3c03401d8164008c080d56700043c80160800fad1467f0809008004c701dd9082ae082968700059c804008003ad014d9c80540801a230049ec8024082d9a90002048032664e4000060800233056c3c800604a498000a080014b015a2c807ad03de000660a3f9400c40805eaf019bcc801408001a308001bb0ed5e5000a08005cb2148f0808a9ed984007e0809deb003f0081160ae50c005a0800647827de080065a1e4c001001d7fc007408222df00067c801c897c3c03b61651180052080008b06de84804808003590106d4806604def8007e02a60c006c080024b5d489c802a0804ffd02c4c080c29f53ec00640800b111b809480180805341010d1c81384e58a40026361e0800f00296c8000c08000830264d080300803bc303275080480800ed51f18a08052081241b0002c4804408002f501aa0481bc08118e50016ac80f60800301080038b0084d1019e27a49c026a,
  0x9e0d0f000018804208009fd091e848008d01c5c001e042848001008004810348a8803608d29a900002480300807f1301278c807a0884bc900003880a6db98940014080883700299c8018080094d02c7ec801c08058d5002904800c080bf6b00050480240812c7100062480504b43b40018080b6d7000be480c40df6d400aa02bd50011e0806d5d00048c80e60490b8004602f42400ae080881b0052e0801808003ad046a1085b254a86c0008081d6bf00076480960619d0002a5ed7c400840800427020dd4801019f6d4000e01e1e800060bbff4003408029210058d4800206688000280245d0003801f34000364a7cc4009c3b4f6400520803983011d78800c080009776b4e080740b2348008805308800320a0e140094082c153000594808c080487900047c811a0c15b001ae080341304757480720845f59000150801828b1e00006,
  0x80044f00a7d08002080018d00c3c480dc080243d0093fc80420801e8f17ca908018019d4000840800a8b1d87288024080006b08001cd0359d1007a027bbc000c04eacc001c08010f1009a8c80125b47a8007a0201f40076088591500007880540807edf000d8080420804357000b04801e0806d2500ce40800e92b81c026a659590029a080e8690001348450083198500007c80100800c890030e48006080002b08006790939f100180217e000240806c2b013f688018531dc80036400af4000808071c900058c8016080aba7008580808a0801efd000bf480020d3ac8001c085fd530000f08030129930002c0a7c480028080018d03f4c880140802419001000801c0800d136320b8808c6dd350001e12e6fc0054080800b01385c802208e999f0000188036326b2c001208004e107c12880140800a7f0091f081fe080db73001c3480a00800047080004f0896ad00de0805f1100628880f27d3e24057c01f31c000a,
  0x8019cf050e3880360800e8f0085ec8144098666b00000c807a1d4b60000c1f44b800280801f0f02170880560731fc000a0669d8002c4013600030080010d088400805e03a04400260872923000088811a08070e5000ddc80100801ca300d05c80b40801e01152cdc803e08033d300b74082d605ff6c02be0834b7700020880b808002cf1d7b28807e08002d707d4248140080170f05a604805208008db0270a880f00801a69000a3880062d789c003e9bd0200028080476f000690800e0803edb016acc800a69072000a4080052f0cb1988070080183507d118804e08000b306fd4480741183e40078080433703f17c8010021534009e080082334a57880100ce3e800920800d2b02f3b4828853a794038836b2d400140800cb9057d54801608011d1329cd0822a0879dad00005c80f002cad40016080003b08000718ef711004404f38800462a37d4000208005150f5348801c452c400048,
  0x800419068fb480280259bc01c808036230007d4809c080078d05a4ec82820ee488027c036480001408050ef00e93880b44119b000ac0d1538000e0ed4ac00060801a2d00613080480806efb000f20801209760e30000148012080074b004b388028080050b0052688024080005916380080c88583d0002e080161307ff4480544f6404000eaf61b0004c06a638003c60594002a808005110bac50807208001fd03248c848c6691c4013ea8cc08001c0867c0003c080004f080008b1337e9001e78d224000c0491c4000c060b04002a286368001a080d8fb00053c80181e1ab4000a0802923001f508038080229f00c76080d0026b80002008002e30051408040081e84b0000c08032585acc001208003ad035108807608025b1000a8c815801c4d400d20802afb0087088292080314b00104480920800427003910822653d0b401b002e194001e,
  0x81feac0018080123100c6b480560805827000be080768bdcdc009c080164f0020c4801a2707180012080490d000bb4806631cc48001608007373b6a0c8038080ecb9004e8c80be694d4000ba080006707edbc80ae087bd0001a08000c508000e50aab6d000608011f503a57081860a1fd33000014813017deac023a080804100edf080cc17887800140801cb50012508022a1e824006e0801b730049f0801e11b21c003c04c3e4007624b490002c080064d05dc6883240dc850011201ab8c003808e510b00001c802e315e4000180800d0101221080020800265035d04800408102830001148026080ca4b001a4880a60a083c00de0809ebd002c10805c0822ac30004488016080094f174f9c805008103e10039d480d68f7900004a0b2f4c006c081fb3d00008c8018100544003a080022347d75080aa0820e4b00016c813608632390000308008082527d0003208004080065b038b9880c2,
  0x820f930003fc802008009e3030b0c8078080044f00383c826e2876a001200d02600002080356f057b3c80467f0b90000804e580010008002ab03078080ea080025f1f2fe480fc0801ba7006e34821c080578902895c800e080151f0054e08046080067900c1ec80ec080438b000584811819197c00060800b231eb7c08002337a8c001208004936086c8803c0800133ac2e20803a01a394005409f65fb00000c800808a2457000064800a0a3f200014080aa710001b88084080009508004c704c871006c08156470014c880460e8a94000e080103f01f87081020800c5f02780c815608005cf006880805408064f10087b88024080177b005ab080120800a670029b485da0802fdb00ca088050af2f58001633474c00420800049cb2f3880060801c8b035db4802c0800577449cbc802a0800a3172691080162e8c0c00143d7e64006a079b7800b6cc6064011824a1940020080022303b6848016082c5130004808042,
  0x80457d0093508040182a3000380801105000ec08022080298305f6948056080013d26d19080880800481b589c080cc081b70d001b1880420800f0d00891c80c84991fc01540800313279ffc803c04e26406ae08018ad008fe8806c0802e33032940804a083baaf0001e48006b913a0004c08001c10395b8801408099c7004760805acad57c0046080ffa900036080722dab84000e080312d0006a0801e20e21c003c08001a500cebc804e374ab0000c08022e5013b08807e13f6f4000c080010d08001e70e270d001208008c31fab00801e18d6940028080118d0b5d04800e080051700bb488034080002f38b8308092112d440076051a2000b60800455015f2c802a2c28a00078082ef3f0002b080781cb44000e40365d8014ad0456c001e080002f08001f70efdf9003a08000b531bd44803c082ed59000a4480f208124910025a88058080045d0b3ef8800e08005d5013c6c808e0864319000090803c01b4080006,
  0xa00d005ce0a01f40008080011b03087480220d344000080352f00018084120f0000808012080017f01cde4802808015830035c48006a95900002a080035f02f6348036080e143000e40806c0800175080044f0184c9006e08018130097c4801008002235bcc2c801e0801181003330804a080062308b65480d036287400fe0804c4b00200081c00bc880002a063c84002c0800a21001a4480781113d4000c0474dc00300bf92db000004800a08022870054a88048080060d07d3e8801208002e3004e54805c05efc400280801f7b000f3c8012080157f00af68808609127c0048082a479000094803c0813a9900010c801c081881b0007ec8020030a1c00244d119c01c61807f8030810443802b203571402c40814b7b00013c80461451d0002403cc780006080083f0033cc801e12c000000207cc6c000c0341e400120838c2700004080340626280014,
  0x4ecb0001201a09c00e4080009d029a0481060801cb5000c78807494e73001e6080221b0009f481020fc50002646cd9580018080a03300125881cc08018d701ff50807803df8000d408018770024b8809a2c59ec0036250e4800480214f80026115ba400520807c07001068802c0802e030041208046dbb48400600801c4b0056f4801e164bf8005c4625e000dc080098505ddf88042080065b00683481320801247240d80801a0803ebd00bb1c802a08066b5014ae8804e0809ca30002e4800cbe95d400303b697403e80800185023ba481ac0802f290030c480062e8b30000a080425500618c804a08002bd008978803485a160004808000e51ca4f0801a08013f90014bc8072617ac80250080159102cb68808601fbdc007e08007f70137308022035fc4005a0d32d8005c5d44e000160800a99009f548044024b440082080368f021d68811c,
  0x82c6c801b8080c7f9000c8880400800f590a7c5880120801ab900c954801808000b5048e6480b008003a1004c04802841c79c001eb105580072085f7770000cc806e0801fd300933880820c4764028a02b91002ce43e51c0084080ffc70001ec80447e9aac0046082f9ad00055880260226b400340802d8909ff848014b95cfc002e080613900a620807408012df19613880c40800727008f70806c0200280014080887b000710802a08004630b65e4801e0ed9e0005e0805c29002cac80240800377006f54805c0826fc30001ac803c3022fc00c60800cbb0604a0822e1336c401c8087f3090000ac804608005930029e881dc0a4ab0004008000a708000c7099f31008a04fadc004e0800133016800811a080030501b05480600800b8d178cbc80c02cb53c00cc01f8fc0030080274d002b44800c81f3b4000e8333200072080a1c5002f2c804e080002f080085f062b61000a28bb1c000e,
  0x5a194802140378600050080364d00a180802808002d7023850815c080290305f8f880980b5a4800127407bc000a080155f029910808c08003130ff4188016067cd4001a08013270034a88066081df750000bc80161502a00012080092b042aec80020802e57011cc880580800359017b68809e08006f759a48480120801999024a88814e0800e87036594800821c9c400963e9090025208007e1007034804e02c7b00076080009708005bf01c85500e6080079d00b60882e20800aa9b3177c804c6b1e4c00501f3b9400c408005cf0137f4804408007d308c1dc807c03c51c0006081cb8b000108802a01d40c0048446fac007807fd3401520800b1513e2f0801808017e90166a0802451d1c80004b848b0002608016b520f7bc8028026424000c577f44000e81884000100406e0004e080337f0007a4801a0f8bd00004043a2800960801de102604c8042,
  0x6dbfc000c080148d364a34801e6a2cf00032458fe4000c0800287012e8c801c083bb0100003c8012097aaf1000018800e080041b00f45480120800bb70084f8800c0803b4500052080b208000433140348162079a2800ec0820083000be081a445a8580036080417702ca8c81028321a80088080433902380880240998d0006c4cb7c8008c08000430800161054fe10196082df25000804806e08015670b883882fa0806647000334800402a1a400146eaf4c002e080da59000618808403d5f00002b0958400b2080003b080003d046ea9008a0806fd301b24c80720e6c10008a8485bc010e0b1cc0007a190e8c004c080b051008f3480a426bc0c007e04d3f000700801b55001650800c168b58000808045a3002d68800a1641cc00260800337bdb438830a080045d2242bc822208000290ce1f0804ab9939c000609018e7000010801e0810933000b84804c238aac007a,
  0x17be48005a090dd0b00003c802a023d300038081aac50009e08024771968015c308d20001e076a9c00240b9624000a080608500091882280803209029838816a0b4ed40286427848025e0843fe100006c806c080025100c3548024049a04002c0841fe300005c801cb9b734008c12cc1c001e084094f0001188004d5add0006004fa10000e05b0b40058022a1c008a0d60b0008680f194001e08003e5008a0880120595cc00061dc728009c0801867007100807808019490127108184080139f003f7882c606445c001002bddc002c0856159000044808e9041b8043411cd8000520802aeb00194480120800251317b0880020a343c003087643c008a08054df0007c080640800c61137628802a8048dc001208032c904c800803202234c00060801633274330806c7b54c800580804e370025f88012,
  0x8254c004205c698001e02bcdc0076082aa2d00009080fc0804dfb022e48800e0800fe90ed3ec801813870401260800c6104748081fc8bef4801ca11b3b403ea0800a9f14492080361085840010080134f1e936c80620258b00046080085f1250948006081635b0003d880180800151043db8802c0823623000490801008003010bce50805008002f90d24908082081653d00252c80180800b7b01233c800837b644001c0b711400900e7c24000c080930b0015e4803208009d928a228807c032e2002480818f730008508010080a6730084f0802008001bb0800281033a910040080009508004cf0185d100b49f6c7800120800065027594801203d2c0058a0b12d400103d86cc001a0ac648004008005e70050e880140339b000585cf100006c080a5a700b0b88032084da0b0001cc80300802851001e94804c08002933053ac80240804e17038d9c802c44789c001e080d1d50012d0804c,
  0x7c14b4000e1a3030008e0804955000654800858de1c001e0801d5d001918801ea10404003604c420002e14253c003c7be0dc002093d9c4002a18bfa800a808003d107ece881c608017e1017064800802f95c002e0803b5f0014708006080077900b91c804a080db4300157080600800be90022f0801e080028d71fc0c8018188f9c000408010a5400f5c800c9b0cac003208194bd0018a0806c08198f50004e880283db3480002080410b00091c802e348f7800ae0806c350025a4802475f33c005c0805227000674838a080c7e100333880ca61658400182fcfac003005169c004224c00000aa05c03c022208000a30222e8800a0806b2d00096c80240803ee1001b6c806608005db0324c08002051df4011e08012af03cf00805008013ff2b5b608058085f28d000090803e02f83c0040042594012008006f161287c803c03de840020,
  0xb9eacd00000481e410ad5401200803fe904ceb480fe0800d031fd6188024623090006408010250e3b9880480801e8f008088803808006d310ab88807c6bc190002a080024100adc480120807e7300616880080800de5002cd88004162720003210f00c0028080011b99b30480060814d370001e0800ea90144007e1da998001608013ff19e83483680802abb005b1c81de4eba3000500801c4f00d490801e038e540052021270008608378cb0002fc801808080470145fc8160422424024803403c00060269c8000a02463c010e0806c7d007f38800608000c5080010d0effc5005a080b7c100acf8806e27304400640801733004254805a0868a770000f0801820c64000c208009e30016b4800a072f7800384ebfc80006084b88f0001f4801808006f100712480a80805a2f00a93c80583c5eec03b6080044f9a835081122444ac009e337850020810bd20002a,
  0x740540012c49aa8002e04c0bc002c08068d70037c480280804e79003c6c801e0876b4f0000488024080003d08000d362d661010208022a30022a481824c7eb8001808004435d8af88192202cdc00400800dd300cbc4803808194f50001dc800a080ba250048c080ba095cf40054194f7c00180800a6721782480022242f0000404ef780078157c680030080024b146148804445763000c008009590020b0816807f9c001488182b00134082402f0005d880d80829599000308816e08007cd4ac914804e8112a0005e0815ee900020480120819c0000e093524007608080ab001db880060800481c1d8bc800610d4600030080008908000ad5fa24100800e54c0018055d2c002100327a000a608018b30016148020080061f0232948016080015108001af042c79001208011e700189c802ad76b50001e5297f4000c4a988c00c6080689f000270808c080050311e258807e,
  0x80040907fc7480500800223006cd48070c8e9ec0020d01104000a0807591002220801ec3a11c006289536000460c0dd4015c080194516be9481ca089ab80004080546d005940806006b28000140852b8000a05ee3c009823e5740136080043f00c828821208129310007e4801e080016f0eb1688018080078b0832d883783a4858001c068b50000803b4a0009008001af014e40802e080899500e58c80063d9458004a52fdfc0052080d169001fe0800808012b90105b08040080704f000e70801e08002cf080035500f4a500380807a59005cd480100af2540038d49d4c008478a3cc00100937d1900000c80b6a7594002dc080df69002398822e13e1c4000a0800223080041901dcb9000808001f7142958800a0800fb500ed3c8018080775d0004bc802a08001333ba570801208000ad08000c7051115004807b42c00d297fc38022e07caac00ce01c420002a,
  0x8003c7297808800603bfa4001e08008150b1140805e080476f000abc80722dd92000c6080009715f9b480260803bf50633b8801e1000083086ee4804c100044000e082824d000098805a29cc74001608011f5017778800e0823b85001264801cd16de400260805f3301bd2880b408027b3019cd0826e080f835001f14801a08020ed0ee5e080040805a7f000df88030257178001e080003b112b3c804a2696c8008a0807d090001e481500ca12a7000004851a0836a9f000240804e080076d03075c8006080017b00acc8800e08006df24988c8016185670000e08019810011d4800a180000d2a59a0803202408c004008006490ec4e4804407e00400ac1e8f7c0002060188002e04f4ac000c080b213006abc8014083d7b900004c80d817b594000a08019fd05743882c0080047f025948800c080260500062080641291f80090080017f25c908803e08032ed016e0480124ee36801e40800de50046b0804e,
  0x8004451eae60802c080c0d90017d8807608022e512c3b4800c9c7224006208007c301804080520afca400260a5c70001c08baee900007880a80845d97000048800e394a8c00481f09540046d33ef0001208004a3069e7c806c081718b001f2c801808108f50028ec800603f7c8003602f3ac00600838a8f00056483420800727004f98808c46a590007c60fca802160800c5b00228c810e14241001680816e8300018080d8269790000e05407c00120ea010003cbed9a80018080015d200bd8802408001df0092e08040080026b02d06080080801df914fa708006091b5c0126083091f00062880a208053b90005a48072543250000a0316ec004a1f0e08005208017f30a4e44804e07b0d800080e8148006c0868fb700004081963e55840006080a6250034f881c202934c023c17506403ac12353400060670680050,
  0x8000ef08003130714b1007204a44c002a080031d00cd2880460800f5900326482120801f9100c8788022083de4300008481bc2fff34000c080854b00f3fc805c080269b09fe6c809c44984c002808049630017c4807809198c000c0d1b8c005c058d3c002a0800d3f7b88a0800a080079d01e5f48074080ceed0017d48076085ee5b000108805c06acc000f0080a6bb00866082c40802d1d000ea8808e01b06c00020800e1d001a38801e080d9450005748024317674000aacfaa000029a496c001210316800100826a550006a8800604284c002a3f94c8026c0802a250169608034052db804a60801aa70a9e94803c022dec000a8f6520002609da240042080094d1a339080160921b8900003c80180c3bc400240803565045024800c02670c001e07aec8009c08000d3ce2860800c085345f0003488030080010103c1088014085b9c10002c0802e080179b02058c8042,
  0x93748c00400800ed10b28e4800cb76e34005a0800f4f02965880180802f41001e4880081e2938003c2f0ea0000a080127900de2480020a0210b000008811208001913cd80c807e2ee138006808024b50008c8800a080148d002dcc8056080139d36b88881de2398740020081068b0012dc800618b7d0007c42b958008602bc84000608cbc00030080233500086080600a162000040805f350005b8815635e2cc01bc0800151618a74830808005110bc09c804608058d500f6d8801a301b8c0058133e24003e080055d009e4880040328b000d801af400026080017500b85480602f2e9400189fdff400360802a2f000928803436ecd000120801c8100315c800c0841c0500042c800805569c00d803ca4c001608015f70075a88096080023900c77482000800acf00a2dc81a218f0d80126037164004406158c00120806ebd00f0a08018,
  0x8046e5000d388002080030507aaf4807e0800773003598801223333c002a080003b0564a0801c0da17800060985140056080ed550041f0806602b2c40132290240007001b12000c05fd1200038080222100a61080660800c61002d648076386b0800de086d8dd00003c8002d2ca78029a7cd5f401d878eed400720800c5b445ad08080023770004c166de801081e6f78001e9c1c8c00500b92adf000004813e08000e310eb90804e3400ac009a4531e000200802e07001060805808006f117ed70804808050770007208170267e80010207a2c4000407188c006008009f70056f4800e0800dbd755068804c080004f08002230dd4010012b7e43c001808001c96b71d48092084bab1000058818606e90c00720801615000bd88016081a4fd0001bc806008cccc500003c808c08009350603ec853a08003fb0066e0801608000710951b4804e0f0798001a,
  0x3e1a94001e71a800003008ea57b000020804208247810002cc808481c9140292050970003e082470100076c80221f779000380ca6c0005821f210000c080003b3fa188804e0800a8b745ddc80ba153eb8004a18a124025e080474d0227488394051bd0001408071210002088004059ac000124cc884001414dd3400a6080374902a1f881620805585010854802408012b30023f48024080038f14829c802651fe48001e08010a305d04c8010083e5c003e0789b0001233e63c0096080050b5f5360800c0800df30d16788054d57ea00004169398000e05c01400d2080019121f0f8806c64bb80007012b52000660a3ac405be08002e758ff0881f402ea30000664ba04000c378484000608001df00e6c08004080058f0d5dc88050d56d18001227c69400460801f9d056388803e14fc74000a,
  0x5d8a0012203574400de0800125017a2080de08039eb0021448150080123132e67c803c03bd04000408003353987548030080066501ba44804e0e8de80014063aa0005e4f33a400a8adf304006634d448028202e68c000608025270011588030d427280024be101000240a0fc8002c080063d6f27108082082707f0009fc801428bfc40078109b44024c08008bd0a837482e001b36c0018080f0ad000114804e080011b00e970801e08003d71b3bf480501038bc001c76cfbc009c0824439000a5c800608000df0431e880140244f0006c3db568000c0814129000a00801208018df054c94804c081a99f00195c80ce13fee800d608004a30358d4815c12596402d8027e0c0052080077317a6f0805c075808001008004eb340a58802c01ef4000100800a810058208002067094010c0801fa5002a6c80a2a506c00002,
  0xa4d438026c08037d500068080c008002570f73008030083829f0004a0800a083c09500027c803c080c13700117c803c1994c4002a247bd8001899bb6800360a1a22f00000c801e22aaf0006845f860005808002e30800373010b31000c080064900ac98800c23124000248ccaa800260800a5701aa94801608000256180008020080039700e8c080a001b780002ad79dcc008c08764c01025a7190007e0803833004bac8376080b5ff002cb88026080a765002b5480460238b0001a080161b011dd48018081f585000074801c9e0afc003208008cb6dee3080660800c3100f0ac80c4080172300129c80360800679035a30804202568c009c08015110406a480260801d090afdf8832806fe280030080025157f078801e025e0c00022bc258005e082b519000114804e0800d79113c4080200800b6f604400801c0800e2f139de8804808009250029888032044efc01200805c890016dc815a,
  0x5c4bd0005a0f2e2c008c0330f403824d9a0000ba14070c00500cd7ec003c0804b43002ffc801e54f4280054021d100028080064702994080364a387400e46a4fdc039615cf60004a08041bf001294800601afc0004861913000540214280040080a2a900cd3880327d159c008e0f9498002032ff08006c267910002808000df07206081a40800bc3026598800ea96acc0012086d553000068800c080032b722000801808000e92e7270807c1d0748001483d6b0006008009f51f3990801e14885c005408021970015bc80160800a8b255660800e30a664000608001b7024cf8806a08008dd0314ac801813368c002608012b920d9f88048332518000a0985a4017c09192a500004c80240904e0f00001482640ae9640246084b30002e0be5b400086cb39c0054b8ddbc00e2,
  0x800fe900172880180fe958000208001f79b3fa4806008020510024a48004129294001e083c8050002708078aa53e0006208638630000c4808401ed5400760802c0f047d4880d4080183b04ef8080ba08045a30015f4800a100006113576880841b60f000060800edb0da31c8006080038f12e02880060801aab1721f4802608017f5002780803c080164f00252880640802fdb0008408104080a0c9000238813c851dc000b43bcbc80036080bd17007854827c5478b4022e0803517000f1880141fec50000608004270800529006035002a4b81b00028080017f09d4408002622364006415843c009e08000c108ea08800c7f0ba00082080a8a9002c04826008139970006a4801608000c10800209084ff10032042e74003a4e3a68009608e3c7700003c803c080215b0229d4804a85af6000ba0806d9300125c810e080067f34b250800a03b394000808079b1002414800a1154e8003808000c7c0dd68804c,
  0xf42a8019208031d5000bac8018080078d00d4dc80c2023f8000300506e000120804a390037048006395450000a09c9c9f00000c80a80802291000fe4801a08008e1001a08804c080364f02e5c0800e08010b10199ac8018103f7c00120800dbd009650803403d2a8004408000ad019fa0806408000591251d880c849919800a857911800841939d0026a0b98540096085ab17000130827001f030000a165984004886a6cc00c60800943003f6080e605d1e40024377adc000c084042100044c805808010850571bc801a080296f0009d080220800eef00d6a480180800517067d6480602269bc0084080010f02e824801808017bf0018fc80600800e1d0031ec800c080bc83000174801a0802c350020988028226f08002408058ff005b80802408003f11f0158810808007d31692d880ba48059400201a4b5c021c06531400de080238f01708083c65f89940076,
  0x806ee30068248066080023300bec0800608313c900011c80ae2d35080030088e8a10000c8801c08005f3043d408024080625f001f988072027b94003808004b13e294c8018080f4a90034048016990a98005c4e41500046060ffc004e08007e102b9f8802a08024790009b4804e32ec6800442fb6f000160800a7f025fbc800e08006dfb0dfc880be0800e9503c06c8164080019100c36483be0801cf90019f883800800f59003158801c089529900009080623ca4740030678e840036180001153fae080160a03bed00000c802406ba6c001408007276520ac80be080373f00f8e8800e07555400241c6f24000408001af0290dc801208002236fa188801a47e7240042135dc000540b9288002203b60400300801e95040e0c8002080207d00865080d03f2eb0004e03720c004a080035903d52080b2339fb40078100004f0a21d482060a0e40016c080a6f10039188348,
  0xcf36801aa28ed1c02b061d5740072080033b004860800c0801c130054a880420808bff00056480021f6100002403a16800420bd694003608002092c8748802e1cd10c000608004935e4ca080781bb250008c08007d30657e880a00803a1f001608801808003fd2228e8803208002836be6fc8004191bd4000c0801835001dc4801203e3400020083c24d00050080342eaa78000608000670dde44839205d668013c08035bd019c50800e080bf8900565c806c495dcc000a045c1800120800cb381ac8c804a085511b0000d08006022b4400780802bfd00121c80160be5780044080049d003f808034080d58b004128800c23c10000020ba341b000004801e0800ab513d1408072621e24002e0803b71056280813a1a653c00ca3b0268004808004b12ca228869006163800200fd658001c115c5000240823c80018080002f075d688026,
  0x80543700b628800208003ad0cbabc8018080115f010514801e0801fe70007d8801ea45c24001e08004c101eb3080340803d73000ac88020080328d00f4a8802a08006f11957f48028112a1c001e0800e9b6e4a98813a090fad500003480460a198800540a95c0002408c3e89000018810408029d501489080665f7d3c01840802ddf07c4c480e008001df080049d0149fd002a08079af00fd8880e20801d890093e4800e08021c1000aa8803c09cf61900001080880867b190001e0800c0806b75000dc8801a05dd0c00240848cd900003480580800c9d1cdafc807808b0d400a80801b05008afc807808003e57462ec824e02c29001c008009fd1b207080928365c4005808006ad030a2c80a8080177700cb3480262ecc6000247b99f80018027908002a22f04c000408001f32b8a14801e08002f567695081040809c4d0064b88006b4fc940018052a5c00360a1f20005e080464503471c80246bbf2c0092,
  0x3470bc002e0800b1102c1f0801e0ccf240008263dac00240d6d3c004008007c990dfa480180800fad0055ec803c0807c3100039c801a1b236000281604d0002a1d7324001e08002cf72b280800e25873c024004996c002a4e5f50069637cccc003408000e9021ffc801e08001f71ae140808a0804d8d00cf24804808007550109148014092dc40018082270b00077c8012034a20003c08001bb4fcfe8800a022fbc00ce1b5cf80018113048002e6ff51c000608003a900c7208038047b3000581083c00018080495500045080140800da3006d1880a8080821f000c58800a080026940e69c805001eab400b299cc0002280800ae706225080ae1e33b402362d94e800300800265006da8800a19f56c001a080c27d0004c08004020868007a02e2ac0076471948038008000590345c880be080c1190022bc8102,
  0x800eed00257c803019edac004c08006bb008e2c80ea080018d45a50080f8085d869000050813006a9b0042008011a72096d082280250e000140809127000ec880a2081ea4001e0b505800769d26e400060800a93349980803e08036bb001d748022080958f00024080260808d2300130c804e08007ed0020a880165af4140012036b2800323e8a3c00120800883052900801e08001f701f5bc80280801f39003bdc8038083997300004480360805beb018758805208005cb23d00c80480800af3026544807e08001b7022548803e543ecc003008094670002b480840803079000ba4806c843be4002263cc1801023ec574040a060fb0023a0809e3b00384482040801c1301488480340800071123d8c80060800b572f322080ea2845bc0038082710100007480c40a55fd700000c80440803d75009cbc803c080ff71000164800a0535800042080031300531c804a08002d70805d880dc08001eb1bd6b08002,
  0x80059f00294c80489f76ec003008017ff05c61c80082e787c000a080009d019d70801418d918002a2d2b4c0070088c5d5000084800808037f300040c802e08de99d000018801a08001610b9614808a080085122246080dc08b178b000048843a08045ef0022ac81fe081885f00203880be02e92c00264203d0003407a65800443fd4c000640800c11006c1880266f5aa4000a08002dd1d37d8802a5e61dc01020800df3033cc0808c080009d098af8803a6fbd240084a3b02400082d3164007ca45644001e08046d50013f8806e55c004004e073e1000d212a124047208074b10047e8800c068970014c0803a6d01d158807e080013dd1f4ec80ea08014bd0263a8801c080019102f49080360500f40038445bc400220801ab10b7e708008080096b6ce0008016258084005408010a30064ec800203a958003cbc11f000400252f00032,
  0x8217450000908066088eb401a60977c8036c08001390402a0802808019450523b0802408009fd01b798801e28ebc400123e49d80020080028d019be880a608008e9020e2c800e06e0c00024081012f0011f8806c0801f9103c4a080240801a6b00f0888088080016f053688802008004930067a8800a080811d012204804208005c95463f0811a08199f300030c808a080022d00889882e8080033d01486881ce08018f50009e480606acc8c007208024f5004f98800e08019a921a07c802208015050e374880300229980026100b04001e13cff000180811abb0001a080a85f2990003425f818006206154400180aad14001c34e69c00a808024a107c704834808016e500648c8134023d8c002a65b12000540a334803e201e5c400200804c6100100480160800265073b48801e08005bf0d119c808a08002a5294f7880a81b4f08000e08016eb00572c801e080013d00e8908046,
  0x20374001c08008bf00e64c803ed18268001c0800c912b98c08006080007108005f302391d003c17577c00060806d99007e30806001d01000184da9c000300800d850164a08026080022d01acd480b40801073003dcc800420364c00800910281000044802e08008f50aa8f88086080fdb700375480e208026ef092ef8805003b37800820806781000bc4802a0800151af9b00803c08032f3011e688066081ec3d0008dc80060800101018cf08098080011b2d118080160800d8700bfac80d8020cf40156080033700aa2883fe080139110af0c8196020d30001408047fb007088800a0391a4000e01f8c8001c0b9dc0002a08000ef012c0c801a081437d0007d8802e0d5d5c006033f504004a0a0b667000008804696357c006e0800089114020806c0800b7b02a39880e8080019106e8c88128080a30100147880700800bf50119588050081fbb30001d880d20803fe9001ed4808208043eb000480800808000df0122f080d0,
  0x820a190004748012080c4bb000e2881460801655000f4c80400800517009a8c80204500c4001e028dc00040080019901a94080265f6a7400100801273005094800e2e80e800a2b74e14023a08878000d0a205a004748003e8003e07d66c00060c64300022080059f00ec1c80960800685317d0080240801efd03a0988048199548001abfa524005e67df5800a20800a973dc0a4803208001a3019f108082d5d6ec000e0814a2b000470800a96fb6400725d499800060802e9d0062dc805c0a88a4009a080ecad000a8080380e8d50001e08003d18b031c800c081ad31000754801e02f980003a906dd40030071154007e090ff004a60805a010151f4804609997802a8379eb8004c080010f080030504a971004808001f303c060801e0fe3c4002a0aab5000ae0991cbd00000c800e941398011408001251afe108042,
  0x41ee7c000c084abc9000064801c2255f400420809a7f0016c880442899900030020710007c0e79d8008a05fe5c0030081157f0008ac801ecbf868003201de840022080004f03d980801808004a37b9690803c059e38000e7bb7ac003487759c001a08001f70777e08136080841100021c800c0803d0300078c801a03c218000c0302f0001e0802ab900fd8480580803b590005ac80020443e0002a08011a10ca90c802a2072480030607fb800125cc524001e0dcd4800ac086a5df000120830e0800e754b8b3c84d808011a50112d4801a052c60001208001b71436a4802e080033705d420800e0cbe64004c08006414600ec80380803a030014b4803c01f234000c080174102c29480a0027444003e080d523003a908018080373f01c280802a4eb45c001608002ef124b00801e52ab2c001e08003c732521880480805b79013fc88006,
  0xb92c1b000004801808192470000d4805408014b100825480120800ad9002918805a080025701d0ec806c08028d50012a480060811881001930829a6ce86402fa0678e8003408020ed08bc80807e05dd2c000208013eb006280802a08027c1004f34803a08138c70004f8811651ebcc01b0080443b002c14801e01c1f00010080b8d50006f080181e2d60000c0344e8001e089292f000054809605556000180800e21635190810a08000c140aecc801c084654003c3411e4002a0800a75083538c01e080067904f74c8012083f8710002b880380800ddb483748809c9eaef0007804f8e0019e0801b4f0062bc80220810d6300012080660800043045a8c800808972c70000a481060813c010001c880081ecd48008a08020e3126574803a02fbe0007e06df14001e08046df047fe8800e0805bb1002dec846e0806e89003fd08208080395b00732080484947300090080a53b00135080200800da30092908012,
  0x821a8d000a2c8038080007f0541dc801c4c7f7c001ab3592800a00801f91017328801e8e85f400780800e5d06eae483566e8e5004ba08005bf1762ec800e0944c0000a075ec4004e08000171a757080480800a3d0d8f0080080800a6f34427080160800241235d4c8026051bf8001e5719e4003a080296509e5c88002401744009607c6780052084ddbf0001d4803c2211e40026aded5000400588f0001e0804fdb00a64480420bd330000e7f9594000a080139f00cfc080300238e00080080102b000e6080ae080cde5000184805a080021d05545083c40803d430006d88432073a04000204c2e00004081edd500091880240814b000300223b000fc080028d155778812292bba4003a0801bd905e500804819df10003201b77c0010056a540018080e3fb0005f480080a2344001c0800cb9043a94803e08006bb492ea8802a,
  0x80099bb25930801e08005a72a7bb4808c5876a40082080023b497f2880f808062410073b884d417948000b808001a308004bd023c11004202535c001208016bd001788803e081799500073480d2080031d0094d8817a080235901970c8024081e2290001fc800483996400661f2ca800540823ac5000150800c080010d3e8a2880e42135d00038080a9eb0007c0807e099df4004808016c30307c4808808002cf0240848048082f60900056480a409929c00064a27c000640800a8b001ba88078080115f001d88805408003f100bfa0801e080016701a154815808013af000d9c8270080041b003cbc819806433400ee0800df3180618823676d314007808042c5000b3c801c0803d97001e24803208004fd127c70801c2adfc8004a080004f4c54fc80100803e33033e6480780802bf9010b6c800cc944f4004487d4bc001e08000611f3498803005c0c8000a07ead400180801af30347dc80c0080949f002e8c8078,
  0x8080c9000dd0829218342c023c0804273022d14811408003cb02ece4800c04b334000c0800335006314802404a7940084080ab11001c848064025b8400120800f6b083dc080ce0814831000b9c802208009e303daa0801802bb90002608022850073dc80580800bdd007674800c0738840012080005908000fb03628900380844ec900029880100801a230290b8801e080b8130006cc8030080116f00e37c800608131ed0009c0801a0825cb7000104803a0802e1f0006a8807250e74c00780800c8900b57480260804229002198819008001a3038fb88342094aa6d000024828a080262700994081080844f17000110823a041d7c001608029d701a4f080120801319011cdc800e09138f9000010802a0803b11039eec80403fe9ac0042080403f0005e8800608011fb026bec8014078eec002208005091bae00802408c6833000078805c04eb0000340803d370006d8806e080319f00b6fc802e080374f0005a08018d36e300014296278004c,
  0x80074b026d608122080057700d3b480c001c7b40046052530002a080055d472404804e080008903c1e0802a0678840006080080f01530080fe08001390201bc805a948f10001603a62c005049097c0042080025f016d00800c3584a8000a0808233000f6c80e60802afb0764c88016082c041000054803031f7640008882ebc000a08002bd01d178804847b728003c0801337000ed080d40811ccb000218801c0812e2f00027083e042a7b003c4080019902d9188002080011b2c365c8028aa427c003e0a55a8001c08006a3732120811008010a3091300802808254bf0001b080c6083a1b90000b48080030a6c00041986540032081b1790001588006100004348937c8036087177f000040801211a40400400200dc0056080138111c150804005c3d000740800f29486c28801e84e9b40066d15280007048fde0005408099470005588096080011908001d308db7d01ee,
  0x2032800140800745002e908186080118d00e45c82520a2c80006c084ce4d0001d8811809c13800b40800277028d108008080655f001900805808007795cfa90800c53a22800500800599002a088046080175d022a4c807808000e5227784800c08000c702ae4c8042080001d193380806e0800f0d559bf480f6af6d6800f63b39540054035954017893f95400020801997049d50803c568a9800be08001011053b480a8b02c1400fc0cda4c01ca3d6120009a0960fc00ea15994800f2080358f027ed480660887bfb0000888058080e59300034880a40355d00024041a280048069518005208002bd459c84810a0801843000be0824c080017f013838802a100025104243c809a0806f110045008030ab186000143b4cf8000a0850a4006001a8bc001808002cf1916f48032080649f020c90801e02723c003ab9b4a0006e14251c0472,
  0x8034810594e4809843a60c00be0800067080016f0faaa100364c9e84007874f58c013ac67cf000060db3ec0018262b3400840800bfb03b6b48064139f5c00320800b2d0038e0800c08060f500152881248e6140027c0815aa5001338800e1acbdc006008f96c0018026204000a1a21e8003c080cd3f0007508012080037705adec801208023e300151880260803a15000c5c805e04992003cc0829b3d000978803c08001510705f080381208e000e81d1b1001aa0800e35002f7c8006080052f661170800eb6176c001608001f300958880621c2f34000c0800397003ebc803a0672a800206c64480066411ed40006080159b087700801813a2f0001205d05c000408099cb003bac8042082ceeb0005a080da080094f0022e4800608001a300b120804e60150400e239780001220807a11012fec8084080ddcb004b14812608001c10846b88088,
  0x82fa3b000414800c3b9b74013a08001250a6958814e080151f353ebc8104080159109da54803c15f28c00700804e2b015b94806e080c2ff0008c081d83240f0012208111eb00421c821416758c015808f7c9d00001c80424a6f3000c4080005908006850405d900180824d7b0010c880320684bc005817681400020800f07019ee0801808001a33924d0804008007cf011d9080060802f4500723c80389096a40028024f9c00d20800af1002a0080fe01b73400cc080048b21502c8166080a5d3001c208018431df001d4080c88f00013881c4595e40002208003970238ec80900eb5fc0014081e38f00148481860804a39000478805808008e90809588020080036d00a328800606754c00226e20c8006c637b30002c67c92800ae080085900dbac8096931e100016080b7cb000474803c080003506a20c819a080fc410005c8844240b6cc00c20c2390001c102d980006,
  0xdaca48000603fffc00080460c4015a14bea80146183904016c08005f3549e7c82885d76d4020608004fd0fed5881240800851019650803cab2838001a10ec34000a080004308001510432f100025b52d4005e0805beb0008d08024088e0190000788020080102b005608805a08270c004601c87800b6076dbc003c08000df08001c90140ed00fa600e1000b461e918002c08001254348308060080035f00f83080580245a000440802405000cf8812408092bf00099080800800c7300721081f2228c44025e080492b003f10801008a1b00008082fd1d00008080e8048d500012046f2c0006080028308002bd00678100080800f6b1730b0815a080035502fe74803c080062b007e248072080006d02b6e080aa08013ff16bdb480b208137c9001158800808003d1007ee88018562af800120801bf700107c802211ac00004e08000df073e54802a0800da3265dd080260819f9d000e8c8010,
  0x23b95002d80802aeb002ec0800606bbcc000a08004ff02f52080b00242c0000a08004c19fdc74804408b989100001c80b808106550000e48140080250708ce1c811413ba94007e080254f0eb3308244704178007803afc80024384c300194adfd58005811abb8009e052774010e2cff60003a080081512566480243374ac002c080058f004f94801e081ceb9000850807c52d38801320800fa7101fac800608009230649088024080007f032fa080140800805005758807c0b910000420800edb0016bc802c429bbc01480804fff001f8c818808026cb0006dc8006109d4800120800cbb02e42480e208002abce41508080080052f007f10835408000430694b8801015d998002a08002931ac49c803814d614000a08c310001891674000240816a9f000df880503f2798001e08013ed08d1dc807e151ba0009c09391a7000028800c0349100124,
  0x8256ab00007081a812c54000140aeaad3000008802470cbb0011208542dd0001ec84b60800ddb040a40802008003fd07df0080a0040740003c08001b1a9f8a8800e03c574001e09281f7000010801e0801b37001b5c801c198f3c00600b51c400f008d429d0000248032125c0800100800a9706a8488006080201d03440480080804255019a0c8036081307f000130803c9e4ed8010c1352400278020ed000060b9b00b00000480060800d210019e8804007303800140a27d0007226f36c002e08000ef446cd08002080063dcdf244803c16349c002810b1d4000e01a5880054080009d26c4408324083091d00023881d408377000b8900ea0006008043c7042360802c080135727d268806408002591075808054080007f02a58880180800c31008058800808074b7001b088028080142100859880305bea68003c03dc50002a080040700ede4806c0800be98c8074802a,
  0x800137034620803cadc5c80048951a38009208063d9003e0c809c01ddd40244814044006838407402e008014b7000f9c8008068eb4001277e7500016d1a39c007aab4790001e081a08d00041c80108e39ec01bc0800a6f1672748060080004f0388ec800208019fd0f2e88805801f068003002584800563c958c0072b52ab8001005455800420800c6d227964805a080de3b0003c0802a01df34008c0ddf24009408204a700074484e2081c26d0012e8827008286c10004b8809008004cf002e2880340800301425400801808d5d00018b92f200036080014b2e9314803008002a50187a48008c3286c005408d0ce700001c800a62b75800080accd801f608000b5045a2c806c7e0f54002c19306c0004088d719000084803e0800425004ad8804e025b4c00220801f75017118803e2502dc0004080121d008f948032,
  0x80b609004650823a080032904ccd480de08003ad080074f003cc100aa08025010185b4800a080e375001fc8804e092b44000ccb9b14000802b78c00180806b4100584c809010f96c001e051878001e203a44004808174a10007e480360803b5f0282b080040802cdb00643880680fd9d80082080009d04931480440800c5f0021ac814a030688004e842e5402260805ed90005d080602136f00026080049305bd54801c083c34f00012c804a1dcb1800040803173004950804a06b384003a6fe11802c003c818038e08005db44c574808c08002ef01beb48028082ff4d00005480180800239080025f03f4a5002a080098900e880805a0800f3102448c803c0803e4100d32c805008032b3005e24801e08061cd000f28805a0ff17c0048080118301e7f4801c4fcdc4000c0714cc001408000e301876c801e0826fd100008081201816400040107c400044a4ae6800fc01bd400010,
  0xa4d24007e081a3570009d8800208000c7080023315b7d500240800329016fb480100803215023ebc804a14e888006a08061ff001854807206762000140821e8d000a1880063e083400180746cc002a1b4c48000a080006104fd94805c081b8cb0015ec80f6080013908004a30218f102463ab344037808016a904730c82281146bc005842fccc000c080243d006c84800e0801c1307b080809a0803b3900c8ac801a0812a370024388012044e9c00667912b8003a060b3400c09e787c000e08055270045f8800402fc70000608048b9000abc806602c088001801e9780012080fb8f002754808a080014b00d89080020a455400c6081414100014080be08045110052bc802a2f3310001e0806bbd011d248002080181d01067080100816d350000f0806c05989801c408001d39000b08130d8d59000260255ec0042036f800028084d591000030821608005950084b4808a,
  0x800fa104dc50802408010910076e88028080015b016f08803c080018d012de0803c080add50008e8804408079930012a08078091519f000010801008032cf002d9082d0080073700d41085f60662ec00a29df24000121688840046234ab0002c080017fda32288030080040900a498803c08061c70009a08046144e7c000661dcb80108040758002408000f1385a70802408082450120d880325e867400301124cc00460800683046a888024d28730002a02745c0098019e7c00d20800337026c3880484e5968002208019790100d4802a0803e81057e408014080264b0050c8809a10311c00800800fa704adc4808208017330eb0e081c2080014b01389c828a45ad380006080195b03dc1c801e0811dad0001008018a624f000100800a6f0147908050d5cad000040800151047598838a03c84c00d208190cf001b90801409d114b000008805a08636a3000044800c080539f01331c8004,
  0x800e874a50b080260800a21001dd4802a0801933084fd08048884f20003c66aac8001e37d86c00340806c3100246c804ac64e5000180800035c3580080120804ce100044c801c089afeb00002481a40838a0700009c831208002590eb0088032040ef400220c1b9000200800101392bf0801808098b9001be0807c080b053001db8800c0802e3f0377d0804408011d1330718803c01f93000060220fc00460805f4700310880262240bc002e080a4d50036f080187903e00044080011b0917088022335f4c0026aaa538007e083dac0078767374007c07aafc00f6080137b03e29884580e675802821018240078080e48f000e6c8006080051b005e28801008021f50fa308800663063c00aa084a4dd0000c8807c3b83b0008c4d78d8001008715fd000078803c08000c50ba72080080803e05000f708078080564d0003e08004080285100cfd880ba0e5b6c001a,
  0x8024dd000d20800208004a300731c80643cc324000c10c44c0036080064700e850807431b9c802da08001fd008e2c81d408b51d7000024816ebc517000020fcf1c000a406de80012084798f00014480b4241c4400421000017be3578808c14f470002208036b9001e9c8078080145900cffc80860618100060080dcc700029080184e5140002ec4ab14002008001cd00f4c480300804bbb001e7c812416218c006608000470765f081b0a0713000080813627000a40804e080015108002dd0157fd002812f44401580801d95001db48112080113921cc0082e80800f9500243081ce080191b00a94480121d4e70000808024fb00b36080046f0258002c041e00009008008bd33e120801224becc001e0800c2f275d80803c0811fdd0002f88016080049345ddc4801a25e4d8000602cb5400cc862dd4002211e140008a0804f6d00074481e08c62d402ee,
  0x20574033c0806863000dd4838408a9b1300003c808a0801a2d09934880027f248400660d8598001008083d50012d8801a08031ff0067f4801c0808ce900033c8026080010d040010801202a1c4007e17bdb000040802875000888800208011390046648004080f75100068480c2086846d0000e8806008007e1017af88036080b04700aa84802a080b5e70028788022080016f080033702f0c5000804e0f40052080c8dd000120801e080037700488480a8350784029c0808dd3000e2480306a3274069c0cef54000a080df4b0011d08008080107b003e60805204ebc4001e41a7800044070718002e043eb400126600780042532ddc003c08297830007ec806808044c9000c64806608018710012a08028080103f387d508008080130d016e80800c080013dcc8228801e080ae49000a8480c46dd90400120800bdd04428081080828ea9000150801e09bc4c00600800b15500b14802008d3273000014800a,
  0x80004f0800083a94629000601a61c00085c6d34000c136c1c00283ba63c001801991400c808033c1011d0480460801ec50d61e880a8080844700118880080802bf90129f8801c08095050023d080060800fbb3265bc803853292400a20814a170035508028080062f3dc1a080020804f670035e4806c080473900055c82d046912c00520808e630015c0859c08000b5080040902de39001c08006bb006ff0800609f60e500000c8006149448002a05694c0024080204703a59c80180800851af7a9c800c8d5e44007e08040bd01c368802c963a00003c081eea70000f8804608016bd0009cc8044080b983001124802e0929e800540800281099450804208001b104c26c805c08041bf01a1bc8012080af330034f08006363014002202d5400024415e78000e0800a6f010b04802208057af01fcf8800808567730001b8800408062fb00cf008056428074002a08001330bb000811808002931eae9080300803ec30004b08192,
  0x835a490001148054c5549400480800a1305ea648042080723b005280801e0800359a460dc8018081381f00078c80d22ab13000140801a23019058800a102bdc000808007e10023cc802e08009a900f22880600808f45000588802c248b100054080dfab002db88058080007108000a7083299003208e24c0012021c70001e81a76c00a0080025700b6dc804808059db0030fc8002080204d001dc080ee080001d2f646c8014080005308000e516bc150016080139f00b670804808006530027008038080181300c490812408008592bf0c8850602de54008e1a9be0031e0be164002a0800287080037301f95100140800bdd02eec8800c0808b5d0016908010a7be9000067249d400ba105630004403f038005a08003d708005d50042ad00420f39100024080476f03ced8801808011470023188024065950007c09f818d000018801ea62a740006080a74d0004b0802604eea400520df200003c08013af2f56988018,
  0x8031d5013214806408bcec00320801b4700272882ec0802d1f000c30806611d71400380827c1f000db4801e244e2801120805b97009fe483cc08002331124c4815217c728008409e5f2f00001080040800a3900856880020804e9500157c802a08178c9001430802a05e6ac0022080002b0800119382c0900060801a1109dfec80e008001fd08003a1027545002a0396980018582a88007614c214000208000e30800427011f390036a1d4e40154080444502541c822254e6a000180803c8900045080060c2afc0050080017b036374803608002095c94b880222ca0b40110080285b0012a48024126ed40016080016107b3c080780c129000145c7698002425e760001608006ad2aa65c806e0803b89006568803673e314001212030800280801f7b00e0b88278080184d006cb8806029f6f8002a080585500028c8010080637d00e01c821e748fd80288080103f02ba0881fe080b6a5000a048028,
  0xd2a54c00483e687c002208067ab0050e880601d2c9800c60800577002e8c800c14aec4003e080756b002fc8801c03c870000c08006bb7fd928811a07c32c00a408bc107000094814a08018ad0050d8800c08007e100c850805a080099b0b098c80460ba270001e08046f900c24c802009192d5000034803a4d3280008001c78000040800a7b00efe885521dbcd4001233cb7000500802e7f000a10802a1bf334008a080085f001d488058729a98005c0801f3902bc40809608051c10004948076b7856800025ae924001e080013701163880100802987026898802c080009508000c124dc110088066660003604b09c00120801615002670801808027ef025e60800e19a34400420801ef7009700806acabe1c00502ea1bc00467aa30000360732b400680806b870016c4804c0609fc005627e480010c080003b08003b30545e9000201b5440048,
  0x19db000906e4a900042cc04e4017808007c9006f54818007cc5c00fe0819865000400807c0663180050080170f13fbf8812c363d10026ec54264003011eac4018c1f941c00060800af30d95908006088616500003c80020396e00012080a5c1000334801e08075b9006f40802808203d10000f080140804ffd0004d880cc34c7f001de41c55c01040826ef1000224828c07ac7c0060080582b00317480140802d7103889c802adb61880042080118d005ca480100397a400080c2136f00000480882316cc0066923178005a080001f074d248018080fd7b000204805a05b89000aa1257ec014e080044988a10081dc032d28005a08018c100448c800a0811a3b000180800e0809b6f00034c80523f69c000623c1a7400c046aa14048608048f7000610800601d0cc0082082da0005408021fb02aa68803c9293400032,
  0x842a80088100010d040e7880487d05c8010490308001b60e970401300800e7d001dac80327b9410006408056d5013c08803c0810e2b000db0815e0809017005404846619d6e8003808006cd2381c880126b6144006408131cb0002048024080025f063294801a0804a6b000e50804615bc340086022a680034080037722d670801801b180001808000f1076fb08050080472f000a3080240e5ef800220802b31028704801e4a99e8007202b914004208015b502088080367f5e1c00f20216700370164df0009608003a901e9b4801e14e518002c03d670000a1937ac005c082506300085c807608114eb000b58815e08098c900713c807803829400a608005fb540de080e0080e6750008e08054080045d0344a8801e08505cf0000d4802808030fd007494800608003d100af2080061275e4000808005d1197fa48046082515f0010088024051cf000b0,
  0x8000b303a0208014080120d00d1d88018080026904e7b8807e08004c108006fb00463d004e08174b50009d080360801639003ac4803a0c8370005408d35f700001880320242ec006038449c0064080045500d6ec81620801a2f0112c880ce08119cb0002bc8124027d5c04700802b6904b8448060080047f3f2414806004e994001e03383800040802203062df080124393a4001a08003473879c8800a3e64240050097b7c00880800cb907142480b00807c8b0002bc80ac034584017c08205130008cc802a032530000a080052f02cf6480320815c8f0003c880588b36f800420804333000dec800601a2f800180810dcb0001c880cc08008ad00a4d080440c45b80166080063d003834805408001151bef4c803002916c015c13a6c402ac01debc002010132c000a08016f70543f0802c026a88000c081f69300046080542c56b8002e081e58300021c80620803a670056388018,
  0x89d0c9000080800602cc24001e080bd1d0035d8810e20cda4002808023f30006e4804a0800d03004b58800a08023330dfadc803e08002bd36198880300f531803c0080111502db7880040803d9d04b9c080260800b99058a84803c13469c00220801a3f003f7880b0081459d0002a880a203c434000a08008db017a00811408011a10eb968803e08025f70dab9c801e04376000542b8cc8018073d16800d2080aca90049548016080282100c558800c0804e67000510801e0809b630012cc80240992d2700000c8054080356f0027fc802a01b0f00006080179b053e4480aa082603b00091080300803277000610804c9beae8002408007b50064508036080041901f14c80d80814c6300030c801e9495a802640802159005a90828a807ee40006080055d124570804c08001c108001cf00ab7900320b22ec01000844a400260810e170003f880604c1188005a0807591000df48028080009d01ee7c801808192d3000324802a,
  0x13d128006a4df39400aab1e6c000100800a8b5047e080440800dd5001778800a0800337439fec800c0ae90c002aab3408005c0802abb02bee083f608029f306be2482b80c0124000456c43c0014084a75300005c802e08000f1080034701be59004207fa1c005008141a300010480ee080019908004ff01f03900f203f9940064100001f41bfa48002352e98002a08026d5001484802208003fb39ba30802c08067910224d8806408004692eb9f080424858a400480f459c001205a6d8000608110d70001ec804e080338303f990803e4db844004e48f54800e208014e7000f2480b00801ca305f504811808011690f2c0481fa7d1c70012a080136d002b8c804a0a910800887dddf8000c0800fb50666c08078080060701cc5083483a6740008a05619c002c9bf7d4009c89ad1c000a08001fd095d7880180ba828002608003550a63248064034d640062,
  0xd9ced80008080d7a7002f08803a02bf8c00a20807e550002d0800ec14dac0024082f2ed0003ac802808006fd1ec684805cc5776c0024080089b0067dc800625f3d0000602119c001c080042d00faec80020801169017f48803a2a1104001803903c007e041c280024080017f01b48080b020b8e000e820ec50003e08493f7000434801c080330700e61c800c2789dc003c08006110e610c804a08015410206c880be080046902294486a801c5cc001e080080f02acf08062c8862400a8080204d00263c800a090a269000048805608001a3012f4c8036080676f00193080640262f8004a3b78b4013e0807a930007a8807c081dd13000120800e045494003608006550e054880460198e40012d17978000e04ab240132ceb828001c13f89000480801d890a9ce080487b1b30001246ba2c003c080015102aa44801408054f700049c8012,
  0x32b180016ad2494000c0807f8d0026c4801a05da70000a080586f026c648050bd149c0052080059f0b7af880080870673000028802a03c11c00a0081160300152483d2080074503fb1080720815e39000bac80f601c98004627c12d400380800e35009514801008008c303ac5c802601af20002e08012b32552dc800213df800016080012504019480800802f81000dac803a0344a0001a0800d3f15f97c8006126e20000c0218d8000c0344b00004160548002008007d305d368801c2253f00020068dd0007c08040b704e918815808474fb0000688004063900002001e4c000540801da70064d88060080249b069bc8803c07dfe0007c0853cb30001f882f40800ed10fc000801a075b0c01cc04cf2c0422081000f0016f081ec065018000a23cb5c00022f9000001edc200400283a82dc00080437240016,
  0x1ffdb0014a080d157000f14830c2b7adc00a20802029030a6080302b0700000ca581e8004608005cb002eec8030da979c000e0654e000280803db505b05080bc99ac88006a02307c026610c088000a080136727ee74806e0800f17002a688024080020b2d41c0804008013ed000e4080320d6e6401244e8d6c00c62944680020034978009a080006b025dac80420279900060036ab00044905728001608025270662c4853c080006d06ffa481744c85d40012082f8930001b880b4397f1000c608003a1017384805208019b50ff000802a08135e500045c80383f3d3400240801b8300a10c8012080ea430027d0800c087cbbb00012880541ba7f0002e0800e1d10251c804a0801387003ee0806a1af37c00681857d400461b0f900078080006b07b600807a0ec504002a11bca80058246378003e080069d187bac8012,
  0x735734000a06177000d8080154102ec80801e28b90c002c08a406b00004c803c04184c013803ff34006408008f900a104819e08000ad018300805008002414131a080be02d57c00f803ccf400760802e97000d9880020808e7f000f04807e0810655001718806aa15704001a080015106400080900829c290009a080280800e3b0039f08062080118d0d999480be04f230000605d294006e080d1c30005a8808eb13fb403ae08003ad08005510075f101a60801c2b03da8480100800c910cd88480ea09b130001818eb80009203c91c00060806e8100037080180504a0002208021350099b4805a2b0698001e026d3c01882980c401a29bd528005c1f7b6000640800397098c8880205bc888001e32d4cc003004ea0c0052a349e8000625bb7c003808007616c7dbc802e080949700a8c080547394b800f60800aab8ed7e4806e,
  0x6d974000219bef000120bce3c001e1f6570005208358210003fc802c5b123c011e080139d0035e880320800b6f012b9c800a035160002a191154001a0800e090dcec8805a0830c3b00064480a208005f3175ca080340800ed5334698806c0800871003a208062038164019c03726c01e2080867d00326080d00800623221640802a128ea403c2d5558800ee080d259000c548006080022300d680803e0849e0100006480340800cbb001adc8012080006108002810b0ec9001208004933996fc802009723400525d6270007402f2b8000c1ab9900048091d7ab000020817a09284c00c00800241080026901731500427b01e800040801c13008a6080c62ffdb4004e08f992b0000188006178704001a15c188008e0805c7d011de482e211a648001808025430b8fc880bc081b6c700013080a62ab76c00c208103ed0009e0804602f214009208000530498508096,
  0x2b20d8003c22d55000320800ed50c42dc807c08059b30018cc8024080080f153d2c81f408005a700433c8268bd5bec006e489ef800060197bc0082084892f000348801e080010125083c802645bfe00064080047f02e4e8803608003f101c6bc809e08006df01397081f8bdd60000040806ebf00643880320809b27002dd4802a03a84000343c73980078817848005c0802011042ad08022080142f004b6c804280f9e8008c08005fb7bb630809a72c3fc0084080692900495c802607b158002a2c0bb401ba04c5000008c2b0f0003a0800773116364806616d1900008080d597001a208042049774000a029f8800da03a2d4049e41888801e4471a50001409632800ba0801b23000e8c80b4c81a6c00461c9a4000361d74ec002a0800ef91e960080200800cf773ffc080469a70c40030394af40030,
  0x8000e908001fd078a1500140802e3f000ba480540800ed103845c8006033d880034080005308000c70a52a100740800b99037738801608006b92569bc808608a7c810000408042047f2c006c197e9c008208003ad2b96e08014051f0800460809e170011048054080074512b94c813808003fd046ddc830c1a004c02f439c72c000c7d31fc003808028810007cc80420af5e8002208004c7242d84800e747178006c0800653041870801c0a6968002a080011500fb7c802003c41c00a67ea308002c0800469004960806a080002b0550bc80961234e000200800281011c6080542b54280054080ae4d000310805a06b8fc005408086d700943c80fa08004cf5cb800815e01c4240006080074b001e38801e080004906a91c80d2460c8800f604145c0100080368f0070bc815803979400420dd2480030080609d01bf2880a607edd40026082237f0001c080280806b05001ad08024,
  0x2b8ab4001008012d10d359c801e0800f0d0126a8803e1286e402ac646d0c01fe2aab08004e10fd3c016e171a70002203a4c4005a023fb8000608009f7026b14802a08001b1080080500a3990050080486b00048881720a22c40072111e70001e400e54002c080430f00469c802808080bd001044801a1ee0f8001003b9e80032080090554f1b4804008757c004e0802303003b28803c34bd8000c0080063d238e00803230eeb400d87f79d400de5bacf0039408030ef000b5880020806e95004844807c3e29a400f6080131907512080840805f09002e08800c080004f04ad00803613ed74006e0803367033508803c080013d04edc080340227b800264add84000c080293f0007948016084138001402c8a0002a0877a7f00005c822e0804d2703cf1082760569a401000800d4f18929481320824e95000120801e2bd2740060,
  0x3b49e400e61e2300000c868ee800be083753d0005ac8008080653900114480cc07d314010208002f5030dc08264080026b012da8811e08011ef310ac4820c08008c30d94848024d06ed4000a0dd5680054b9b320006008003376e13608030080005908000959d7281000c3c0ac80044b475e0002a08e10c007c08d05bf00005480aa08484190003408222080069d011d64801c7727f4002408019b502639480060813b6d0000f080360809fa3000c2480425665800012080040f160b6c800c01e9240098,
]

theorem S0 : RSFrame.seg 52065013000000 52065013997674 0x410400000110500114000114100000414410014410104104000000110104114104144144545045045045550105505505115155045141414554455515505555151155141015415555554554505555144545155554055105145541545155044444555515545555155155554145141150554555555555154541155455155155555545545555555545155554145155545515145055104545555555155155145145555145545505155055555155545545555555545155505515055555555145555141155555555155145155145115155515155155545545544551545515155155555145555545455555544555555155554545555555555555155555155155154555555555115155555515545545555555544555155555545155515155555555145555555544545555515515555555555555155555555555545555555545555555555555515555555555555545555555555555555555555555555555555555555555555555555555555145555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065012991808 0x0 D0 7526 = true := by decide +kernel

theorem F : RSFrame.finOK 52065013000000 52065014000000 52065013997674 0x410400000110500114000114100000414410014410104104000000110104114104144144545045045045550105505505115155045141414554455515505555151155141015415555554554505555144545155554055105145541545155044444555515545555155155554145141150554555555555154541155455155155555545545555555545155554145155545515145055104545555555155155145145555145545505155055555155545545555555545155505515055555555145555141155555555155145155145115155515155155545545544551545515155155555145555545455555544555555155554545555555555555155555155155154555555555115155555515545545555555544555155555545155515155555555145555555544545555515515555555555555155555555555545555555545555555555555515555555555555545555555555555555555555555555555555555555555555555555555555145555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065013 * 1000000 ≤ n → n < 52065014 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065013000000 52065012991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065013 <= b) (hhi : b < 52065014) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065013 52065014 RSData.cov b hb hlo hhi
