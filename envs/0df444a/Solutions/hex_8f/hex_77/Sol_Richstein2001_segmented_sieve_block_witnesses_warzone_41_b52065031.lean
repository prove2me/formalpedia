-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065031
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:16:11.475998+00:00
-- url     : https://prove2.me/submissions/652ba5a8-53b6-4fb4-b451-09f8308e9dd9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065031. Every even n in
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
  0x2987c00160800a7f0056e8801e0811173000fcc803808004c7019f6481f8353dd400888e470c0062080041900d7a880541a2ae00042080013d08003010199ad0006080142108f210811e0800935028c44815208039ef006550802208ee8970000248006033960000208011ab0335a480120800c25001fe8801e081f9f90000d48064080505300b2ec802a100003b14a1e0800c9f20580024d8cb4001082ba790022408212110001b8814a08242b900044c80e408001af08002dd037ebd02c2080020900d7b88008080b65900038880160cbb14005008074b10081d480360800377009340801602655c0054048b640008080e621006e2480107f086c001e08006a302a780806846c07000c408010510ba64880500b177eb00000880280802089001548805a080bdeb0002048042aa7000000e08000c701510c804008007e101a994806208005933a1f6080120646ac007c08000ef01440c80961066c80110074a381560,
  0x80f52900505c80360806e77002848804608002930104ac801835952c00440800ed1007954801801bbbc00460a74d8008006f8a802ce7d240401c4ab0f1c006608010c92ada18800a0801c330083c480081fb9ec003a080075504b1e080540920c7f0000188024082548d000690800c0807eeb006cd8801e0891031000054803808000351ee1f48034037a6401021638000392289ad4006c080020900f9c480040800283a48d34800e0d5da0005a081ff8d00014c802e5646f0003208007e100235c800a649f08005a1d1ccc004e085e7d700004883c0ce785800d8bbbe2800201ae34800164a8104001a114aa8002808002bd7cab688014080033b0800427007cc10006060e7400063d0ce8003008006c528a908804c080121d036ff080080801b4f02776080488bd8100060bdfbf0004001d7f0045c0a6ba8006e0800f250063ec800c,
  0x802a130027d0804602a834000e080016700ec78805408001b100b44080762be1d401b848f88c0474414754001808040b700124480280859f1b00008480ae080062b0328e08036080024100c39c80c0080359b0184bc80320813ba3001bb0804c08007bb06dd58801408012af00965080340800061046ea880060800bb900de9c800608003730be5308006123dec007a0411b00012084e4150001cc8028087ea3d00003c803c04e9e4025203eb800008073ab0001c080561700acf88020261418002a0801271018c4c80960800af135dda88022081a5330000cc8066080001f0fc828807217beb404702cf2f402a60800eb72236288004080268f04e870800208000671060cc801c08010e7000dec8030080035f0044ac801406fd4c0034081eb150005f48032080010d0356c080940800287140208802602e4bc00063da8400054056ae8000a080094f05d45c8024064fd4000e01c7200006,
  0x6514c00d2080cd63000130805808cb08300006080c0149be0001209d374009e080006562fd4080703f8e2000061c556400380803d210024d4801e0846a3f000038801e080119b00140c80180911fc000c08174a1001a548018081279f00013c804e2b542800460801591004b2481a00814dc000a0800ab502cb9882524ec54c00b6380a98000407f3e0004a0f65840328084611700029481520801ebb00744880d80805dad000298800672fac4000c08016e50563fc8010ca64f400660800e9568e9f8805a080029311f184810e0aac5800020f0d0400340202d400720829d350007c8800e0d40fc001238993800a80c52780082080103d017a9c804a0801b3700da50801c02adc8000ebd5f440012080062f021068800a08f564d000054800c080156b028fd480aa4318e801500800713009e98800411919000260803551036d84802a,
  0x82124d000738801e88a6dc00320800b7b005d88801c0800d8512af20808608004bd02824c80465a1ed800443d0940049208c11c004801a47c007c0833c9500054c80ba0bfca000060802bcd00065480120803761000750802a0800aed0c5ae4801e080011905a5a0808408009550032b8801a08004cd0b6c5480240838c0b0001e4802e5aa50000c00800151013f808066081cd4d0017f4806008001b7080044f0109150062595c1001da080689f00273480347411bc0012080076d0aa07080260801d0900323c802a131d500042080976f000584800408000a30178bc802acb9070003008002e300df5080380800f0d25e460801e82c174005a4d4430005276acdc0036038b2000121439c4008a080149f0341e8802608001eb04fba4803401b06c0020b478c4003a0800af1005a0080180801a7d020eb0832a0814e0d0000cc8234080144d041afc823c031c04003c03a37c0018,
  0x13be98002802f0b8002c080919d001460809c08173c90000b88036b0fa8c00184775cc00760813b2500096080e0028ee000f6991754003a8c40c00686081caff000e44801e19fe680024bff470007e055e4c000a0803335000960804eadfae4002a3fe490001830a50000602aabc00002080026503457c80060801a1700257080282eb1e0002a08017c927b94c80260800277022ac0805e0800a612602748006080010d00d5a8804208016f710a8d4801a080307100f8c0801c02b0f8004208005577b3ec480260801db3006688824c082dc4f0000a080d203e65c0078080031d44b45c80640803701011274803c08004070161ac80f80800ae706bdc4836c080015d15d634802208270a70000c08002081de790003d4801c094554000eb8c418002e081e8ff000504800c0431ac007201cad0001e0452dc000603f9a8000208b569300001c8046,
  0x22d6c005e09f491b0000188032080082703001c80189605e4006a18315000320d2094001863ecbc0060083409d00004480060800751038590801e0813bbf0005b4807808000fb57b96c803a080224b0a84b0800e08000a704a9548312080035900bc5081120ae0fc02460800c6d00990081f4081b10f0008d880580956eed000018801401f94000600800713009980809c080217d08855880760802a1300062480080810b950006a4812c0803067004cf4802808004bd00d32c802608042730005388072080061700a3f48028080433901e9fc802436cec4002408439b5000444801e0c6678007863a18800420800e1d00576c819a080652f011f3083900800125080032906d1b1033a080a70f00390c80cc139efc004208001cd13b60080387d9db0004eaaf59c00066c16d8000408000c1022260800c122418001a2e54dc0046080165523ae88802c0800779005bf0802209138c00480800fef0012fc804a,
  0x800e5704f0b080c808024cb03a700835a080052926511481c21226f80138080d6430022d8807808007555bec08822e036134000465e674000c08003b307067480180418bc0018080028701760480a20800ac101f3688062021f44002e0801fbb0072a8800e9837f40042c84b380034080155f0032a08018085b6af000030803608025070dab44800c08004091ffbe4800c08382d500024c802a08000b501f80080568805f4002a0838c77000100800a8dedcc006013b2ac00aa08017bf006bc88466062b14002c7fdd4c000c73beb40034080003b080016166adc5002a080003d093d2080740801d41068d5880160800469008454804e080137b08a9308168090f60019e19482c00268afed8002807eac800060800c310d026c80141a2db4003c3d6bbc005e15fba000f008016f905a6c0800601c824003c3f0a2c0002caef68000c10000e302e8a080c6,
  0x21f60000608015cd002214802608001e700b13880100997875000018803e8524240004302b4400900803e63001584800cd02dd4007a09cc29d000008803c476980002808009430c03308050bde09000300868deb000050800a080199914e86c802c082edc002802cf34001e080972b00e65880061193c4000c0252b4005a08001b103bb20801208002ab0053ac80660e9490003ec6930400220807219000510802415e088001e082bfc00060dbba0002a080c28900117c804408196e100053c8028c0de9c04b2035090002805bbc0008483f3580024080074f00a9b0800e0802e39041dc480b80804c8d002b8c802a0801b55040290803c08002c501114880d43824f0009c0b2298004c08006df04c260800608006fb4bb7848036d735f8002c080a3e5003e50800c08002333528e88072bba614000693fd780016080050b070c8c80c6,
  0x154fec00d208050ed02c2088024080003b08000a710b12100783d6cb000480800d7901f92080420800c6d007af480a20800481a444f8802a080919900045c8026068b280070020f2800501fb74800820800b7b07079482100801ce1012cb4836606ff1802c40c03c0000e08029bf01801c804866a964003a080000d08000fbbaa3e10032353bac0046cc7350000808001cf08004090083e1001eb1fa1c004e080413b0132e8802a08091d90003d4801e0803d1f00089880040801f0001a080310900fadc801c116e8c00320d86e00006081a6930001248006080018d08001f70953f900302a8038001e0800dc90029148006080e7050002e0804019a8e0000208005fb00260c80120cfce800180249b8004202476c002ab35e700040167430002408009490a0398800c080763d0012f0801a194df4009c081607f00205c83842c9b540474080092b004a2c812008002a5057994806a,
  0x3be0c800240800ed1095940801808000f101221080484c2d8000780800e95043950804e284e7400060800611cb0a18802a0800977009eac800208000e928b050801603b9640042223da000080800aab00193080180802b69039e60803c08029a7001858802e08021e9000ccc80360800fb3143820802408003b30081a88006080298700149480243e0904003008000c7036c3c805cc633ec004e0800a21015850800c0800101080028701f01901806d9b0800dc08070c7010140803608005db06a8b4810408fca6100005c86600800e3500238c804604b780001e080728f00ae9c80360b2f380030037ab800060800047080017f033aed001408fce400180805da90072bc802a080413300134080b8080116f09b4f0800232f1f4002a0ac4cfb0000088048089140f0000e880046a5120006608006df011f1c803608002771c74788006080621d00102c80140803581006cac805eaf09f8004408418d50001d08034080006b0800095031189001e,
  0x80194922da38806a3bd42c000808058d500a5bc800608006b90ef318805e0800685027a1480687a3414000c020c54003c080954b0031fc801c03354c00300806c0500821480c208009f7012dc08024d1b2f800163323c4002a1519c8001a01a2fc004003479400300ef364001e08000b515ecb8803e0800335955784800401f80c00de0ab3d8004802d46802f6080146f0039bc812608001bb00f62081c608004bdbb953c801e1ecdf8002a080049d2f934c802c08034d300151c814e0805419000330800c080089f0096788008080266f0056488040080161513a6b880740810e7f000100802a0c9824008a090861f000038800a040cd40014039434002e04b90000b4080e171000108804208040b100120c80680803ae5010214804e0886e8001e080227f014d64807e1d33b0000c34e7e8005201f104058a080250700e060824c08000c11617e88040,
  0x8004c7508f348004080151f00f9fc8182267848020806c138002a15b6c400127daf000008302830001e12043c000608456b5000058802e042aa4002c0815221000dcc8004080045d10ee94802408006f7003f9c80321c43c0005e08005ad010a1c80364d4858005a03edfc001e01fff8003c0800a93015510800208003f50180f4804c08008ad0381e480c0080283f001fd482b408168970000d481a22d454803320b3204001c12d01400420800d2b010038801408069b300b06080364e0acc00101b2d2400360814db50000d8800213fdbc004e8f47180046106e24003649ec90007a0801ec7000b448022080028701d838800e081834300014c80580804f25006f54800259f1580016080078d418b3c80f8030b5c007808300df000904806428c2cc0296a445f805260802b97005ea48140080127137b1b48016080002f080025923e5910014,
  0x8002f9004e94803a0835425000048800602afb400860802635001d0080d00800c0700f5a0801808023f908aff0800e5ca11c006608005950031d881082c7cc8004206b5e4006608005fb0181a8804c08008290742b080900800ceb0044d0802431525800180815bbd0000a880560bf53c009a08003f15f92388024080bb610090908018d83120002609512b3000014803a080033d08003a900eca101b80964a830000108250080008b50faf080202fdad000de0806e450015ec83a82a326c001c0d22f4000208005abd87408800a0803aeb00477c80020808bdb0022908082080009d080040703770500320d67d8008a13a4d4008e1d0b68000608090af00a1ac808c2dd61c007c17c1e4002a18043800c60511a4000c0803c0d00c0cc80120863a0006608007f7009324806c083d68700015c801208243cd0000788030808638007a358cfc02c4065654016208029050b1a888012,
  0x8029ed0023708006031cd40050454dbc002e01c728001808953cf00010880125f697c0012080048b5bb5d080080877c830001608016b8e3cc00020f841000d80521000040080036d101e8080620d415c0084037ea4004e0807fc30007a88036080ee0f00068c82d008005ab08006830034c50334026f0400f608008335f971880324fd774000c05fbfc003c022afc001008046c901cbfc802a415d70000208788990000ec8076080003b0a6fe0801e06a55400360800a311a3d78801e0800065080033d02375500560800bc3033770801c028db80048084d425000258800c08007cf0317d0809e0801df9005ec4809a08006cd111d8080d808020330400b0800208249e900016c808a4b5b180028080275501759880720227ac00540448d40150060864000608062e900af5080680800d69045be08294081c4a1000548833c0800c896e33c0804208008230570ec8064021d5c0074,
  0x3a9680008087620d0000288034086b1290001808020067e40002207ef9c0192080006d05d228803c0801f0d00096080084572d0008408177350005c880b2080011500f41480c807b554022002a2f40074c4d35c00dc08083d5000c24804a0b09e000a00807e73000ae0830804edd0008e47b7c4000801f97c00668ac208005408006f7002f508082080037328d8d480b09f54ac000a01d088005008000d392f6f8800c08004fd0091c0801608011f500393c80120350d0004e0801b2f00099c80a22e0a70000604163400245af26401ca0800bdd062dc881b609379c00180800779002354807216a858001003523800360924f1b00002480ce08020c50fef00847a080ef95005c44804608000530bdd808096d044cc004a08bbdad0000408004080a4f3002fe880480800df30ccee8800c299d90001e029dcc0060080496d00e21480d2,
  0x80136d01e93481ba080002908000715fc52104502cc700000c08006fb05f5c880500317180004080067f195e40800e08092030001dc8018080071f049c24803c0214c4000c4bee6c000608a9f800b208316a90000fc803820c104003c046e44006cd5194c004208000650b3ff0800608a68c00a6d8f5b8008a0308c40032139220000a23bfec003608021c105eaa08026880f5400485f16dc0030080010101a64480a029b8b400140800377a2f3648018dad314004c080307900092480c20764b0018408002c500d6c883020810d81003e5c801c6b547c05a0080373f00477c8008075d54000608004eb0b8e50801e166b7c002e08001c900bfb88012024dd4003c7118dc000e0f4a80000a0800665abc294800808001df05d23c803002612c0036080871d000b3080520bc0640054030d8c00de097f680048,
  0x1cedc40006080074f4333908004080b17900a0f8806e0629cc00160499e004b662d75c0072080139336a8f083e408000c70146b8803608015410201cc805024220c003a52c8480002021de4000a082071d00099080745ae5d800120801fb50bb82c803c45d3cc0004080469d010ac4804409b86e70000148004080089f259cbc802c01979c0018080093500556c802a0621f800468f664c0006131460003c08018b300223880680d3b3800040805bf30060f080141524280084080014bca17a0816008060df0004e0806008003df06a620809c0265380222080332b00102c800e080b2c70001788018812bd8000c04fd8000040b7eb80050080349100065880043ca950002a08036af020bd48086080535d0003d080060800301080061f0080fd002ab0df50004e080010f080015d0c022500221015b0005630f944001c0f99cc0060080005308000e304902d00bc,
  0x800dcd0361f4804e7324b8000414fd6000300b274000380800755003290802e019e54004a068f20000c08003050311c8800c84a8b0001c81148800960800065026e448090080008b036f54807408007bb0c088c8064ad86bc000e0801ebb01e7a0806404dfb8001e08010870011dc80060a6950006e0425cc005e08095e3001788804a0f3904002a08078850025d0801c04d74800420801247003b1c801a0800137bcaf2085d608008ad245984818a0827473000720802a0b276400020807f610013a88060080017b08001c10cbcf9005ec02bbc000c0800fd100282c803c080050b08f1fc800e081cf370000e0804c082ebd9000a08801a678a04000a7fddc0001808000b50160b08164103e98001608003d10800443004315002607927000120803dc10340dc8022080ca37004848800c08030950159308056080d52300067c800403b2bc0008080146b0091cc80fa02ba58006e,
  0x84d893000048806e871c64004e080031d014560801202452c003a0802dd3060f78802c231c50002a1578ac00ae10d8c0000c05f2a800ca088f14011408017b300606c8014080e2570002cc802a0801ec706ec3080a2080048b08008bd00412d003a08f59800500685d800ac06f3c0001a08011150338b4804c0be314015e08000711827388088080003508001519bcb9904820d09dc000a0800c5b047b5080425a378c002c080174100df3c816201ca900028d2af20005c08085630001b8805808001679e29f8801e0ca50c002475c93c007e080042d08004d50047b9003008075d9000228802c0800ae57ffe80800a699d2c000c0800fe90bc3948074081fbfb00017c807008087dd00041480600803925071cc4801e5c41b0005c0bb418005e471a2c00a40803d3700074c80340808af1012e1c802c080006725d62480126af1900042092c9c078a082f9170001c8804a,
  0x20c0c80006082a5b30000ec8156080179f037ff08004080020b013ba88036081a8c3000174805608002ef0097d08010080004f08001192d8f71003c06d308000e0802be7022504800a080010f1577b880cc30b2b000020801e130caea48046dac820016206e1fc02424953e802280ba538019e08030a9000a04807002f72400bc0816a090019348028080083302b92c800204286000ac4280e8000208225c50003048022081c201001d4080485257b0005c395528003c08001d30fdb80800602a1e4005204551000181d9ee000380223d000be3a29240084068c3401f20804fd900223881080806283000a688486d3904401ec08008a5002d9c803808038350493f4802a0800aed00a4f08006080098f0056e4802a0803fe900ebf08018080028100fb80803a08001850271d480065ab100002408100b5005598802c08000c10321a08042376e2c0054214f4c002e,
  0x1ebe8c003208025f7000c58804008063410012a880bc081e265000c1080760b2df400441fe84400044ff7dc00740198dc0010084c50500018c802c14692c01502f57840472080797300021080300802a0100c7b0802a0800d69844674827e08283e70000a0805a08d04c5000014800408000590b91fc80380c344c00fa080014b09b640800208085a90051ec804c0801e0100537c8024080357d000a2c80ce1291c0004ea63154006a08095b10030f0806806b900000a0801f0f060fb48042090f0cf000048802408003fb10ad608002080a55300018480340877393000144807208090b9000ed080860808f6500112480780831b95000074804615cb5800bc2695d002141d66e8008c094bbe5000010848002f2d0008202744400060800029080e8080200cb6c000940800427004e488138088368000c1b1f50006801bc40001017a96000180800bcf91509080a4,
  0x800257017dc080a8080033d13a5b080140b98e8004857c608016608018df009bdc825840ce3c015c897cb4002008009eb01372c805415bb2400540898bb50000c4802246d7300008034c600004b3b728001e59b92c004ab6baf8002e080116f17f25c80ae28f11000987b88600030bec9000066026ee4008408153c500211c822e114c70002208006cd01eaa4801e1a39d0004e081776100165c803e0800815359fd8801008177a70003488018080044f15eef88038147698028eac53bc0012025048025608062170016bc800c42564c001e1f6638002690112c000408039290004a48006c6a54800720b751c00363a4a1800740802fdb015f20822c7375f8000e5e9e040064080b213000444802c08b6c8f00004c802e1568d000741be1f8003a0800b8d001bb480540803ba5023ae48030,
  0x82d30100015c800e080475d002d988078081b6d10006388162080013910db9c800a31bcf0001e080296900177c802008118bb0000d4801e0805d05002f48815a09324c0062080008902522081c201f0c4007208003ad026f788088081c96d0011b8802c0800f5b018530801e08b6c1700002c80dc08009ad074a0c8012080224b07de38806c080032927eb20801809073990000308042022e5400f2080111501556881c6956f7c0090c10a0402b208039bb01276880d81776d8002cc00d90000c2d7be8000a08002bd05940c803c0805bfd00128480360688200068080011b0ecb1080342c58a8003c08003a1210cf0813a0812a5100395c804e08339610001608006026ec4005ac80620001808103990049f080520826ebd000174801a0809113000b1881800800b3f6bf0688150080159101385881ae08024cb003f8480080800293037084800a0ab64801740860a4b0000f0800e05a7040024b430d40016,
  0x2d4e0001806159000c60273e4003608001cf0d8558801808001a30efc58804a682b64000a02b62000381f1cf000600800dc703deb080464715ac005a08001f3074850807e053f34003c55224c016a2ecd780352071c1c00020b5c40001e080028708acbc803a08002ef987630802008004d55d99b080760809f3b0004d4800c080146f0014ac80ae080b2c3000270806608018e50155f4803250884000520800a3d06003c801e080011504e7e0800220d8b4000a493758002608032ed00a0f4802808000c708002a102a57d003008043f1007ddc805c9506bc001201bc100220091fb002ba4f9a3c00340233c4000e06d418002e0803c5b00c894801e0336600038080badd00901080f0080165507a5d08004084e49300010880242b4d00004a08004a9008d7481960800745ad91c080a802a1b0006038dcf00006085852900003c8018,
  0x8824bd0000e0811443f9e80058b9428800140902c65000020800a03c024007a9437c8041a08257a70001b484180800167080070900c9b50008107084008a941d1000100e85f00018046e00003c346d28000c7325d0003203ecec0048c7e3d4001608004e11415d08006106c740044080668b00146c8016080079f398af0801813b2a00062080d06900587c803402217c003c85ed74001a0803b23000a7880781c3ce80004080009503b13080240800be902d078804e080006b08000d3107a5500561f7900005a080058106dc64803c023af4001819c1cc000c20f4f400188482fc001c0800a93177f8480f2080119b013e40842a080058f0293c4805008001d307de9c81e008f738b00001481bc080738100057480ba080a76f001220800a3121bc002a51aff800320b94f4005a0547a0000a080026500840c80d8b54bbc001e,
  0x801639003eb0802a3d03e40040081ddd100023480c808006cd610ed48090080478700762482aa0d1238000e08065ff01b67c8010080481d01aa84800e080267b001e20803c0800115024788804c0800fbb01bc908014033a48003a8ab334006087e43c000c53799c002a055608005608344350003a4806a290b6800542abd60004a51fddc004856672c000a080001f39a7b88080040a48002408199f3000560805a08043a5047d1c8036080025101ef4081d20237240050080039700450480fa0801c09003858804a08074e101260480e8b823fc05bad156f0001c061758000c08000e90880e0804808018fd002c7080200800f4300f4308100080368f0013b080140800a8b706958800c08003fd120550807808dc9e1000020806408049b50348a880303af638003c0805789000b40803208013450027c4802802009400366e18a000300805d470042c0807a080040901c5bc8036,
  0x80477d00d124801208049ab00b530801608003590062ac8014089665b000064800a03a458000808000c708000e9028eb90066080092500788c801c850b5400140805a01005c5c80340ac47c003c080013308003a100e5ed004e08054910006f0800649467c000e01a0780048136988003008542b7000368802a092a3b70000148018081b3e900032c802240bb10000c03c9d8003e080189d000aac8058191d9c003003faec00320802a8b01bfc8811804c548021e09052400a008003c70a8a5c80fe080037700a9408292076bcc00440811d8300152c817e08004811a29988026110594000c0b170c003a080c37f0003c08018084e077000030803601b05400323f8e40008809bc7000060801c8b00738c803c08111bf00047480263e2fa000240ffec800102622a800b40c54900014522448020a0800295005e04836408010e701d4fc80200374bc001e,
  0x8009430072e4800e0273c80034505170004e0808ee7001a94823c01b854006012cc44003c083ecc50003d4800a0813e65000e10801e080006703d824800c08004cd0034ec802410d2440180084b1c001e0800c7700400880d40800455194ef0805808002dd03bd60800808249c10007d0805a0802dc500184c8076080468d00105080c85e5c20003408178cd00043880f8083664f00027880e80803dcf003e588266080052f029f9c80a8476d44029209b2f800020801ce10046fc8012082c135000190801e08018c702deec807c4bf9cc0018080033700660c8018020f7c00c608001850a45b080360801b5500084c813e0782b8004e08000bf08000f17f5f6d00300b015400a408026b30b68cc804e085fd4700002880660800851007a2c802804be04004e0800e27051f90801808510a70000c08050ba2320001e085d3790000c480aea365680088222df805ae02e8f400366f2f90004e,
  0x80374900717480b2080b82100033081b0185e50018008030230544508018080f763000840801a046a9c00840800b6f0041b4805a0801a6917e2b080660800b0355a57c80160804d65000b8880080b1b080010080142f01f638802403fd20001803b370003c080556f025488808c821920016258298c02ee080009708000a301d90100c40f42d8006e329b9c002e080146b100440806c08017f50014b88026081a6b3000334800a0b29080098080002f0ccfb8802a030104001c08d86400b41d1084000208449510000e080287d58f000143296f80028080021d52d9b8806e0800eb9076bbc80540983f8300001c800c1392640078080169f00229c805802487c0042810f48005a08000bf14295c810403466c00363412d0004c0669d800a4899a100016057abc000eda01e8024c2e781002c880ee600008083b12b0002f0802e,
  0x8012d1015468801e083b2ed0000fc803c0802f290523ec800c081037f0028148018604c74004e136f80011003ac6000ae080297500140c800608007137e13588006080cb05002cec800a08038050008e8800cc8d9c0000608018a700da7c809008c0f11000084802a2dfe4000080800ffb1893b0801008000670f75f08042082c24b0004a48006d7b6800054084062b00004880f65ddcd400fec7c75004a204626c00d2080959f009768805c08000e50fecf080300800bb900893080040803f59000498801e080006107e7bc801208374030003188032081b4970000c48034b62464001242a4880038080081500e968803c08013930133708006084874300023c80d860971c002a0804c790003a0800a08005db1ca1b4809c4633bc03380800f0d0351ac81540e6d54007808000f103b37c80260802f5703c500800c081bec3000538804802eac8005a2004dc002808004eb004f44804208000252a9270800e,
  0x80075166fd18801e0817b910003bc80242653b4004c0bbe5400320800067080016f57c08900120800d21069b6c8046080a6d50001988038080036d045c58822c080008b132cc0812c080042508005950063d9064e02ae4c00960800ce3104160804e0801a05005ed4803808014b700946c800c08007b504b9ec802a0c4868002a643814000404ac94000e326c500010077a90001e1621d400de08005b308007c900322900140802be7045fb0804e0806f2f000a0c8006080356f065fc88024359f8000720800ceb6a5e448004043c5c003c0811aef000a2c8108081a85d000264805a08001eb080037302b159009215c35c00a208005270800959002f31008438bb8800e40800059080010f0d8d6101560f70fc022e08005fb006f6883962d9604005471bedc00522038e000120800161053724800215fb180028085dbb30000a880300800e0924820880420801357094a64801e0802aeb0111d8804804297800260802e3900307c800a,
  0x801a6b000bdc801ec2d90000744cbed800e202ce5c00e6a071e800520667bc00b01f9954001ebaf89802500f034801400884dc7000118805a2c9714024c083273100046c828e080026911f9c080100800f7f4892a0800608e254001208001fd0a4250802608123e90000dc80120800b930ff80080602200c00012080120d0d61fc8052080035f007038803803ed2800586b1918005408002e3bd62108024083e04500019880020800c837a7484801c1974e4001a1d525800f4184d10003e08068e10065a4808e08f2af700001880c6100001d2d7b84805a080a2af00115885720804a1d001ef4818a08002590141c08024080a5a300082881d06e1b1800160809bcf00dc14802008022b7012d6c805a0259d8004e080033b16709c8016080341b00837080380801f9101be00800608000b501661c8010080345702b0d480ae020a78001848e328004205ab340086,
  0x80008b05ad4880040c7d70008a125ea40038080c3070017a4800608005bf0335c0808208057a9000594805a0311e800300e71c8008a080981500a80c81520e495000f0080771b00643080900800a6f008b70809c09bb8330000088082087820f00002480240803eb90009b480360802c09005100805c0b5a68000408014bd037740801a08086a5001144806491c74c006e080035f018a88803c08002932e69908012025a3c000401d46c001e245f28006e080080514498c80460802a550232e08078080183b05b7d08152039bd4045a080011508001b70238f9013408002dd029890800a0812175002c7c80bcbbf6ac00a80822f2500077c800c204a04003a8556480072080b93b0042b4803002b50c009608006f100304880080e4248000a05c7e4000e080102b0722f8809c088253d000020802a435a940016041ee00038084cd000287958a0008442ce58004e,
  0x853fd500004880242160600066084547b00015c801a08010910479e0845a080d7bd0001d48168250d04035c1630340016080032b13ff988018034128002c080e1b5002230804c0810c5b0000d8803cb4a4a0002008010930033e08018080089f14a8f0800a1c272c0008080c88d007d44806c08008e900350c803601eae800121a761c00d0080513500c9cc80269a1ba8002a083635b0001f4805e080364f001f9880188a9498002a18368400c003854403c6080483100ec2880f60312e4004e080013717c0d0806008000b50e13f080147c98e8005408028970019c0800c79a28800187a0e28000408000e31deb9080440800241080025106e66900a85f9fa8038e08254b1000e1c806e080139f08c3608060082ebb50006a0801e08008f9002804800401f0d4000c03c65400360cda8800080801ab905f3d8806c080817f00b090801e081106900015482a6178be80228,
  0x80b1dd007ad0803608001d3080022301c0ed00180806c35001b3c80680802fed016f4c8058128f7c000e0810d93000718806a080028735c3ac802c0803bf500077c8046080259d01e0c080686e4d700016080663101fcd480b608017d5001588813c080065395e6e080fc93631800300244f800060801aab018b94801a082a479000398803011e0880036080069d03b5b48030146cfc0034ca21bc018608018d9004f6880120802e33001374800e0800125154e08800604180c004e0879b2500004080e808866710000f080140800c73050258800a08062210077c48018cf4e2403b02c42cc035408bbe7f00008c802a0800d3d2c8748800c08001c946e6d0802201ca7c000c0800281008bec804aae7960002236906c002c1dd8d4005a5e0490001c1070e8006e16f24c00480876bfd00002c803c0801e13000824804c080636d013dc4802008004cf01354c80040809ce3000174802c8f82c4006a,
  0x2e0270000c1e4e68002a06e72c003a080cd09000210801a323f44002e08008dd007920804208024af011544802a01dd180012080028308003b900bc35003208141a3002440808e08a81f3000054804860c74401080294840110080cfa9002fe48066132638014a1522cc00c48fc16c03f2023e78007c080038b6ec16080bc0800095264328801c048e1000181a27400044080128f002198813e080080f0056148070080002b0800137199705002048a064001e869920004e08aad8f00008c801c080bb2d0015fc800c02cb14005a0800139090240821c6a411800140801c2b0a9f6080220801d890e6e14802608008f9065cb0805206d01400866bfba0005a3078a400180800f17008f2c853e080018d114e408062080257300e8fc802a083b92300021880122c0e6400420b0a800036080416b002fd4801c08000e908003fd0276b5004a0803161078bc88004080618b00b9408048,
  0x800239021c24806e080319f06c380806008000e508001190235c1002e01a88c0086a84b080010082a9f700010880080802965006638802a0807e7d00144480b2083e66500009080080800283011c60802a1ce7fc000a0800a6325fed8802a23ee3c00724311c00086804e9c002a08000bf0295a0800a0e774400440945c3700001c80dc02a93c018c02de0401f454f0dc018a0800061051288812e080146b000ecc802808001af01c38c800858d684001e08002a52fcc00804c0800269849948811408009c70a3ec080260803bd7000bd48118080a72300020480740bea6c002e080739f004f80800808006c501eb50804c08003c7055968800c0803b1100a140801e136014008a08006470161d0802c02eb88002408016eb001490802a080026b0954348066080c20300175081145684a8018c0801021001f3082c202592c00bc0c4f3ed0000048100080003d04773c81be080433300be788072080648d0004948042,
  0x8048470014648120089dc7b00002481a025fc7c006a080238f003570809608000c708005cf01a43d0212081b9dd0008208040080014b019020801a35726c00043007d400500802501082b348012080027706a420800a0800b471a3b4480ce0800449020090809089a430033008004c12964b08034b0a3d800721f3a64004e080fb8f00013880120f846c002009b8ced00001c804298f06000960807ce500338c805201a4f0003001fdd00014063c28001011ee18001e08157a90020c48012058ed8001208000350470f4802006f134004207ba60013208003fd00958c812a080075706a938809e48e46401566ff640000c08000d303cc6880820802fcf030bf4809282a5000618026cf0001608008530025ec805a0290100006080457d00141c802408f467f00002480360801319011af0802c0800851007df88012b9a71c002806e064000e3f62380076,
  0x8227ff0010f88120028908000608002e36cdbcc802a0804043031f3880140d1ec000165f3004003e2a095800580284e8006c13b8700008020500000409ca78300001880061d898c000c02e3ec03f20800f6b00541081540840c1f000078815608002c53ad8a4806206d678001e08019310090ec80767e3a50005a1cac04000e2448a000240802e3f000778800a1658f40072080031d309060806c080041b1e07f8800201dd5c002407cb94001808006832820a480a20807faf001e6880a808c2b21000038806632abe4024a3b6e3800a803fd98001a08038a7032404801e02c708006a28d19c013a01b290003601f03c005441068c000a0801de1000b8880560803ec50003f480360801147000f7081fe85439c00fa08000c51349a0c074035c3800960800655004ce48088080609d00105c80180800ae50057fc8084,
  0x805dad002e14806010898400f84f88ec028e8b59a004021a233c01da01d198002a081fd5f00059c801003cce4003c0220ec001e0800fb3061f80800e08002dd01e87480040801807004c8c806601aa9000360808bbb000aec8012080122313bc00801e0822b13000a4480066c3ee8003c24ef400006148e5400320843f4b00007081a201cfec000808002951609cc80702ba97c0026a2d91001240d18c8002a23a0e4001a080297500f28080640800a8109b3e8800e0800bfb09e734801e081f76f00052080100387c000e60800fbb1af6bc8034080854b000354800c080c75700060c801803485400062da7b80018080007108001b102278900200800107080015108cac901bc08140570001f08504bc1508000c08001a50514f0801c0800dc7003b58805a1b1e3c000e01ac68001c03c0f0004e080016f02bb6c80740a9c1c00f03e8d9c0082,
  0x80014b1c672881fa04f934006c08013f32d5f74805e0800827025ec0800681771c00024f3030007607ad6c001403af5400461890f0002c0bc64800340801543005e508024080045500d6388014025120003c081fa690000c8802808000d302aaf8802a0c3c54007e254268000207dc6c000a080040900ba9080020803fbf000e44805a022e280024080025f00ba70807208013273690dc84607f001401be0804b770008308010c35c1000900800a7b0017d082de02f3cc001c080007f07b44480201c48cc000a0802da90178f8800251bd440010020ae40032138d00003607f70c000406b784003822070c008a864008000c0802185000bb08006080041b00968c80160ec628006208012d1009d6c807025284c00320809dc30002f080a26ac01c0028080e2c100057c801e0d0da0004208006550029f48018,
  0x80ed41000744805053b09c007008000c7194694804808011e71488fc809201ad88003c0802d65021c50800a022efc00901e1aac005408022f7073af4802a08000532473e0808a0382a4001e0800af39aebd0806e034f840006a211c8006c0800425300710802a7864e4007c0d902c00c808170d5001f9480de080032b0fa89882ec08003d105e4a08104081227100233881ec08002e3080041900e74100188704d0001c48f7f8004823cb380284080049300d3c080b808004cf0d6b90803c09187800081f65f8001c21da700090080002f080007f04e2710096080768b00453c800c2ba634003808006b90026fc804e081bea7000220803c0801a69182548801e0800d8d34d5cc802a08c6c31000028802203de0c002608013f90028e8806008001cd080028d018e790036080064929d694801605991001b82ca44002b01c3e6000b007b8000100081cc7900120081fa07dcbc0022,
  0x8005ab2779f880548afd500050081b14f0004f080cc28b968002e0801fe70166ec80840800af10065f4803008103990001148036288e88006208001751065448046080076d0730c8800e080595d009824803006f95c000608011a500f13080040811255000b88804254000c002a080049306ddd0805a0801dc5001a04805c081d843000cd4800608202210000e880e246ebac001208007bb265cb0801e13fb0c018249e2300060080e6ad0002b0811408007c902d2f880b8080c3130003188224042dd0014a1a849c046c029d540018102204000677e788003008002f50684a88008080006708004ff0822090036037694002e0800f5b3de870801e0802e3f00fce4800c08026ef092724802003ffec00221e6828001e044a9c001409385c000602f3f8003a461e2c000c547974006808006bb004bbc8024080017b02107c81aa31b9b0020a038f8401c0,
  0x1fe800102080082303befc804e099a6ff0000208028080159b0080d080720e019c001e01e45000bc081c8d90000c881260802353019d9c814aa78f5801182529a8017a080008308000b303c1150012044d900008080049d00d7c0800c0807051001f18801801c078002208018b9014034802a02c6a000022595640042081297d0010288016054eac008a0800a5703d038806e080127d029bf481ce0802cff0038e082c80808a4f00d3b0808401f308001808224b90001f8800c08001070765c0801e080ed55001554805a0800eb90c21f0803208000a3080051501930d009a1b8cb8009e0300a4002408005b30b2954806a080021d01fce08092021584004e08091d90123a080701ba440004408008690be4988006081d131000afc803002acac001646bd2000ba0821b750001a4814c29b4b401023213b00046080098f0034bc84280802a89001c7c807e08082810001b8801e0800e4b1fbecc8022,
  0x495a800365428bc00060f1e30001e08006f700720c804a0b5e2000720a90cc0096080064d08f5d083fa380c34000207e6e8004e080071300cb84804e080005308000a744ee21000a047d8400722fe128004813f8d80072083cb330001ec8060b194bc001e0804d59035a78803208010e7000dcc800665f2e8008e0800f470085ec8044194434001208012d10070c080c00bcd400052080c1db0093548012619c980002080fa5b00064480060808641012158802808000c10800115118e1900725c343c0084080063d017844833245a5b801060802e390188ac818008005ab0148a4800c4c6224006c08065f300050483dac378e8001247042c00820801a35016ef080066a9434001a080079d12a6908024087c2a10000288078080300d000b688004082fa590008d08044080154307cac88030080565f001108800408016b500e580802417de2800440a5f7030000108018,
  0x80220900185480da1303f0003a05c9f40008080001d07e47c800c01d68c003008016b50259b480420800035080022317bc71005460a07800c4080071f004c20803607953c00245c0cdc007e0805a2f0004b08014080006108000e30255f9001c08000a7069c90805c15c548003009eca8002807b1980018080025100f0a8806e08351550001c4806c08023c910db648054080028128313c80540808eb100c80c809a08005ab00f6c081341b31b80148093313b000018839c1b46500032032cfc001e08006d90dcbb08048080a24d004ca0801808012230011f08064080940900a6f8810a080ece900674c822605a2b800061c389c000e5db1e000120b116c0088080f94f001254803c22436400020868077000050801e081f65b0001cc800c68c5c40046081d51b000090813e02952c00500fbc5c00e80d42d4015e08012470c995880a80810e710001b880a804c9580010,
  0x865cff00013080720807f15000e8c8052118e48001a01e9c40016080007108002a503ebc9004808000c7030498809208008cbc500e4801e11d6680030080247f002c48801608018c7004344808a01a328003206998c0054873c4c001208034a505d90880400265c8004257ba84018e080008b024e388060080013d3c0b48801c08007e100291081be04efc40010080480b0031d4805048c82400760813dc900022880260808f5300033482ee080457f034e408174080d04b001ef8801c0804b25001fe08080744620009008005f30d83808058080006703aa7080800800d210800908018080028300dd208016081acfb000b4c8062080082100517080700804541017730804e5662a401386dfe3c000e080028105a598801808017e1002f788034080c827000330801e0c318c00363f052800740820647000380804c2d25f800a40801f85158d20800405701801b0086ebc1000078817608001cf00f0bc8424,
  0x83141d0000d8800658ff8c003c080161b00b76c813e0802737017988833209aba0f00001480360801edd01b93880360f50cc002a0800b930166e880520801b8300249c80a2080427d022d10800e026dac01e4488e5c00240801ab900cb94800620581800142480f0002808000fb35f040800e080204d0010e480820841e000f6050004006e081596b000278801208a7a8b0000d4812408476750000fc801a0801de1009d58806608005db085c54800a08014e7130e188060701f8801a04bdee8003c0ccfe00270616a00000c0b2868007225370c020e0800c110046c8800c31e5d0001444f7e8000a080064d0023ac80802b762c000c37417c003a081306d0003488002193f1c00a608006a3adcbc8800c38df60007208002773bef74818010146c002402f1b40018080006b0f11ac8032080028d118360809a08089ff004554816e061f500500,
  0x2ae21800340d9b30003808000b53064c0801c08039b3060228806002a1380006031d94003008002c50087e48144080159b17a54c8134080099b008ee481c2376f18020208005cf002b2c803215fc8001a4967fd8000401b2700006080615700036c80420800923037aa0817a08073c900a8b4809008001cd17ae6480307d166c00800801e4f00afc4800a080177b010848805c080021d080076100d161001802c45000049fd068001408009f7011e00803c08073bd00c4a8805a0bf36c700000480360800f7f5c90a880e87d0da801940229d00352b9a0e4022a2bcf88001c08000c501be40800e080062f00533c80180e104400c463003c00a4c460dc002a032a5000960803ee100cbd4806408007bb02c6dc80545be51c000883e354004e086f32500002880221152cc004a080015b08007510125b100100813b61002730801a08004ff002c74800a4a2d880030,
  0xeac2c00480804111001a7481660c7a8800320802605059f748076080041b79d4a880680800dff005098807e02d07c00240803c1104b484803a021b7000c0549e10005a0a61dc0090080469d003ec48272d063b8039c408e000108288830005808001b100b0408014082dd490002f8804002563800360800593068c1c800e071990000a080995300062480120800151080028702dd99000869927800420c9ab4006009d0b3100001480f4085b64f00009c80080805aa3021c948094080064759f13c805a05d570001e08bd97300003c8008080188f017f2481300cb2440764080067f074d6480e4080078b38f29c801208015972af71080180844bb70002208010564f00000808026350bcef0809cd5e548002e09bba400480800b6515630c80300805689002e2c801e080088300d89080501530b0008e0801d890015b4800808005c00280800b1104877480300a6709500000c800e,
  0x32e7580036d216a4001e080006d08000c515f001007a080a05b00aa8c8004d2f024004208042d3002580802c08001b705d9c8803608028d500073c80fc08008c3008e94846ca976ac009203e2e8000a4bb9ac00320a459e900001080700809d0002a033e1c00123cf52800d2221f6400120808c7b009450800cbc5ea8001408011d1045790801c02fc28004808cb6800080b09980018528568003c080260f0026f0800c080963b0022b880720abee4008439bf5c00c0076a24008e080062f6bccd080081055c00196080001108006a11d7ffd069c08033c1002f1c801408a24d50000dc803c080c613000a3c800c21970c000c0800f0d07e65c802808001c92db15480380b1f94001c08011e700414c804a01b700008e080690b0029dc804a2fa47000a008a3d0f000030800c3875e8000c02da2000060803c650494c480920806c670085d08006,
  0x8003df008f048012084f211000048802408007ebaba320800e08009050a309c800c08085f9001354801008000fb22a22c80aa0801471249f2883f408016db006c9080060803d1900228c804208000350b05808126045084011a189c00041a24e1cc003c091167f00003c803e0809f91002a28800608002d701a44c803c0802ce3009d24803c05659400180801d7b002a7c800a08001b7080061700c1c900082149b8001208092470009f4801e08020ed00072880420f35cc001e02954800047dee60001a08022ed03269c8058310bfc001a080035f004b6884002242080060080016701180880b4080570b0065a08024080169f0ec2f8804a082976d00032c803c08004694a696c804805bc34000c0810133000a34801e08009f500aee8802408021130e1ce0800a08244f70003cc8078085154b00032480060804283008e508014080043f1a47b88072080063daec36480fa080026b69b730802a11655c004e080023b0260a08218084e14b0000708064,
  0x800d3d112f3080a61f335c001a080753d000eb0804608008ad01bf6c8012080007165c6a0803823ea90004c0d6c68004a0acfc40018925894005205a690003c0800035322e1880a40a2010005a080b40d0040548010019f8c0050080078b04bb54803608001fd04c3908004bf79d8002c055db0005236a914004e08000b3080010103f871002408003f506e448800e4b400c006c01d5c400f008006df027cf484aa08002ab04fc00834e08062e9016e0480300e0d7c00ca0ea15000081226600052080a4d5003534802a2612e800483af998001808150fd0001f8802a04608c0012057f90001814c1000056821dbc00100800641012d748008080015b0a3c94803a08005d5106170803694605c0008047ac400e808000ad51e6dc801209f84000481d0670000830d8a000641ea4b800600800f250047888006,
  0x4a413c003c0bb604003413c4340018081bb1d0012e4802c100007123decc801c4e37d400360828cc30006a8801a0afd0c0016078c18000c080085148bf40807808007ed89a6908068080035976b40080b808b7d0700003080b00bb31001260caafc04f2081725b00290080de0804ed7010aa48046d03c980072080156b0017dc801a080018508001b701cca100a803401000040808341009f4880844bc9c000060241bc0098080b52d00454480120800b7b2c0920801802ad30002831c320009c08018550117d8801e60174c002c5861e4000a080016714e9808024080298300b7488162024714009c080012501728c800c080013316fee4808c447704001008002a11a3e44804801e7bc004e0800c6d03f9c0802c08004d5081b48801c08001c9007cb08018080076d014400808c080011b011668803a080f12100026481ce0800a4903553883b00807277017218822018b1480074,
  0x1ab560001e0801d630729e480f00803e330490a48002080005308000bf34648100340804847037158803003d15800980e7de802e202590404f601e7f800080800989018a78800aa7141400920801025056c9080120800b0303164c803408000e50298bc80680829c9f00029c80040800071080008b04362d0002c899680040080011b08004a3023839005a1f9d940050080395b002a8c800a080132d001ec0803c08000e30238f880387e2f0800c4021390000c080384b013cc8802a08048ef00072c8008080619d00054480ba080152508362080041a4b28005610dbc4005208004e1003e58802c078dd001000802c2308b6508066039b1c00620801dc5002c6082da53918401b6083ba5900048080500cb3600052080743f00594c800808019db000b8480dc08130e100039c801a08034ff001fc0807228ba9c00ea080546d0054e8803c44a9700048080017f010280803a080092f175e54827e1fdc900066,
  0x8168df0005e4804c080142100138c813a2181280006080fabd00253c807e0b8a6000900859c0000a0a78a400ea08020650747788188080177b00318882e80800755219b38808808000ef08001cd17c209016804cba800300807a9f002ad8803e102ebc002a04b958004608025cf01677c80804d81a400ee08003f100f480818c0800b15a95b58803c0808509007a10800e01c63c003c040ea400240b8c1c00100805c33008ebc800e46c97800ba08064f7000d84806c080035f08008e1004dfd000608003e500e68081a20a1663d00000c800c0800557011cdc8044080008b0bc21c81140807dbf003d6c81380804f6d02a7c48118080027721e1fc80f80804fff0012bc814208274870005a080fe0d112c010e08278bf000298801e08008c302923c802808039cd02256c800808ccfc100002c8010080092300a32c80cc0825bdd0005ac801a02efc0005a223a0c00ae082b6b1000a70805288cbcc001e04a2500018,
  0x7458c01520803cd10017b085a0092e59d000010800c08001a50800581016f490010a5f438003c080009509c360804e08003b92a2a548074080038b46f31c8198373a4400f60800a7b030040804c08f61a900001880122d3dec0024080057713b7a480062aeeb00032758ee40006080191b0c7c4080220d818c0060cf8514002a63772800600442f8000c080006108003a103cc3100f8081216d0024a0820e0908f4007208000e5c1cb608476032974000a0801ebb011ee0800e080a3b70003f4804045d7dc000208000fb080018d127a01003c05057800180815daf0016b880400800b47007998801eaef1bc002a2fc17800300ec6e8005a0805b0f00c7a480c8080013d17a6ac80d606109800064598ac0024086f913000084800608019db015b58802a09dac400200800e5708cc248006080080f006f68807018013800062075640014070d24002858eb4c0050,
  0x81150700012c80e608000c5249640800408004eb1410a88018091812100004880020979b400f40800d1f21185481280894357000064804632eec0000208289cf000134801ed850800010030ae0007e085c60b0001148044083561b00043480100a4e9f300000c802408055f3002ab4801405a16c007e0802b3f00613080b40b05b80046080018500936c80080aafa4002e08005c931ebd0806e0358dc00ae0826a550000e885466163ac01fe045fd0002808001375971e0806801f6f0000a08a692500006c80200356140022ad1648009c0800313015fc080420f56f40018025d4c005408001b10781ec8006080158300d0c88006080016f03d4648048080970d000ef48042033c180054056730007aaceac4003c01b614004008018df00816c802a08001cf01bf30801e081f9c000e0e36a80022139cd400060800e7106ffa8804a17f2240010,
  0x2af9c000e083fe510000d080460ac9fbd00000c801a08023630037d0805e08006d9003b7c8032080800300bd70800a080399b00d6d48026ad2a5000a2d58f6c0030082951b000dfc802a77b7c8000c0801e7118eda0801e052564002290de6000c2db4694002a0806b11000e18802405834000183310f00102080260b0431ec8190080100300140480fc37df4c002c0a43fc001e2b2ce0001608000df05be3c800e0801bef00135880a80801d3f184a38806408024c5005400806c0802cad0161e8807a6440b4029e0f6af800300988c8000e549b8400240802f11002fbc80180801433000e5480420ea880005e026a3c008608015c529ad1881300800e95153708835c08109030011e0806c10d768008214562c004408003d10229c480060870700006c540f4005208010a500198080a88ed550001e0800779057c9c803208002c51067b08082,
  0x834cc003808013ff00355480be08000a70f2f40807808058df000450803205150c00060ff6e0001e502bac00480800097170974815a08006c501e7e082ae080313900280c80040965940020082308d000104801c08d1e87000024802a08007eb045330800c5eea08004208004491f6aac802026bf4c00840802867022e6480ee080298f00195080fe27116c025209a21f5000010802a2f213c004e44f4e00010080008b08001610621c1003c0804aed023d78809c08d9f0002a080062b45bacc803c0549b4002a03861000180629400020080003d75d00080300981729000020804808003ad0067708046080dfc300012c8018080035f09f7d4808003fd4c004608001cd080026b01c2a9009808000e503b7c880b8080b44300af0886f60800c2507e75c81bc080f8ff0054cc800808274e50001248024ba079c000a2185c8002a0803c43054ccc80b40802b990021848032080a7c90079b8803408193030001b08042,
  0x831b890000e4803608000e90f5658801abe939c000c62320c0022765738008008056ad0007e8804208000a70800167030cd50028080867d0112bc801e19102800d80800c91184d888012d40bec005a0800f7f0033c0800c2558e800920801ea1000ab480a8080051b2e3c6c8004080b4bf0018fc80141524ec00c699a7c801662567f4013844cd84019804202401220e8a78007c02b770005a8bf89c00c0080098501b414800e08008ad20c20080181a72300024727028000c08050b7014230812404ca88007e31f01400ce08113570004908006080156b016d3c80184984340022080061706baf0811a0800fa3010af480663ba0f004e80807e47000d40801622f2540030082d54d00026480320800737051bb0804c080017f1df328811c080184301c880813679914c0014086ad0f00002c80066723e0004c0800eb15471588002024214004c,
  0x8051c100050480a2080258d0e1348803c01b1200002080d97900089c800c292d3c00f40802e0301986c82960806d61019e1083b4331c58015604301c006608005030773b0806a0b47ec004208004091492f880c20780740042175b50000a080046306627c801208016eb1d860880200bec48001c19944000b03ae8e0002e08006470042248042145c80000c08003470591a8801205a21c009e0800061141c68802a405d1c0028ae73ec001e0ef80800846fbbe000f8080107b01969080b2080102b02f61c80600802405026004800608005f3003c008012080b0e900144c8018087b9b30000248024080dcc7004bcc800e13b6c8001c3aa070002a0816403000c2480060815f670001b0804a2a145400a23d06b8013663d88403f00805ddd01e804832c0800d6905140480960809b2f00111880424893c4001e0803ebd010798801c038af0001e,
  0x808cdd0003cc82401353e40012080009d45c7e0808608003c70046248024082a791000c3480dc080120d38dc9c80984468e40156532388001c892380001413260800a008081df007c38804456d4f0000429a0a800141402a0000608015d702b6ac8108080f2ef0001dc802a08000d30af85080100800fd319041080120800b5704308c8020439edc0078080024170a8b48208080037104a7548242031928002e07d91c001eb82b70010a080307103f3a48048061a7400e8080e0050008c480da9b9378017408001fd6263c08168c79e10005a147854000a8caa980030080029300b778800c080065b00fed080a8080025108002590076e1002406ea18002a083e2b700003c8012082c200006080151f0883d4806008025f9001eb4800e2079c8001c080092501080080084730b0003a45198c009818b834000401d5d4003c0803cdf00a6748018,
  0x8028c101b5d0800804c420000608026b30066c4802209da700018080038f006c60807e0801ebb000aec8020420694005416ea6c00240803565000a3c805808006ad002a54809008037c900072c8026080008b080010708b1c90004139050002435158800320aa03c00120810bb300164081120800d0f152b1481be17a860005408054130004e8801c0800f29004740804a4bc0a400420800c3100a25880041135200086080005302c2ac800a0800805048180807a271f3c003608abdd500002082760707bc006408001e7b2698c80061b6660005a0803835058b9c820008499970000ac8028d14e4c027201dde80046ae114c001402226400100866f010000548026229a080016080fa99000a74802608063c50054e080487e0f1000d201fc3c0024080a279000eec801608050710012a8803272695c004e0593a800e808000ef4604288048183c48014a,
  0x80328d011ae8820e04db5c007858bdbc005a156be80014047590002a080316700751480787f346c0024080059967f22c80ac455d6c0044080275f0005d483ac080002908005d5056b8d00d8126cfc001408082150013fc805e0803dc9002628800e0aad04000c080663b0019fc8012c76160001c3ce538002001f3a8007008004812d86e880440800eb70028c081b60493cc00e8080009703ad64807e582288002a0800f7f00120c83aa08412f70000e08088b4993000060801aad000a14801208002ab0cf4208090080046900918080c60800a310021fc8152b5c5d000b40833aeb000058806008000ef417a8880d20805aef00a09c80060801543007e6880540807ced000790801c081885f0000d8802ab3d84c000e5ddf78004002d5b8007a02f944015a735f00002c0805921005858805e27a29c00540813a810002f484103e789c01f6080286100acc88024,
  0x43718004c080017b00bbe08018035010000c0800089080024b02bae900200802513025fd8814a100001d249bfc83220523800224597698003408019510023708006663d5c00145b1ecc0118087e85f0000b4805a0801f910028c880080f551800480800a6706e438800433fff0001a04ee44001605ca9000500800f950026908024080bb4f00042880044d9940006c08000b3017fe880303e4e5800c2080a3db00989c80ca18e73000920b5b9401080802b33007214804260b3c80046218e140020080254f002744806c080bc6f00887c83ae116ac8001e0804aed0013ac815c08012530026d4814e0800455083c28803c080281b008790802c0801139361a3880a0d23dc80018169de8006c08227b90000f080080800d1f056600800410a8f800061dbcec00ba080016f00a5a8802609e9fc002e080019104d250807808001010194a080180800029145bf0823c,
  0x8058df0172c4800649a5400016173a54001e039828000c100009532274080240765d8007e7e44ac000e0803e23000e208046344f4c000e05d4d80064a26f9000920808a6d00043481b4080066503894c802c08000b301d44c800a02f088001e0801c8b0a7f04800e50c1a0002e02417400b60800ad9002378801e18949401da09d251f00000885b808001f701847880480800acf002f08801c0800623003090800c08023dd0019c8801e107a0c000201b1a8004608029d5002bbc801e100002b685350805008003ad006190802ebc0fc400b49db5c4014a08017090299b8812e080d369005b7c800c15e764001c0b0b4400723d3908000e08618710000748010770afc000811a70c001e060380001c0800b9309b028809e0804a1d04426c807c080e58b0003248008082a9e9000a3c806414e95c001808015d720a39c8006080003508004e10654010044,
  0xc7480f0000048094080038f04dd2480240800d81006fb4802a08000d3065ce88048080245f09ce88804e10a16c003635913000860818307000224808208023f3000720803c0800065059f2880420d655400680a423c015a0478e000c6064c140336080089f01297880b023d818001808003f11b2348801e080033b00d4d4801e08046270095e08024d3a1f8003a081676900246c80de08e00800c8080227f084508801c033420002a0856e0700003c8036080010f4ba9e0801236f78c005656bbd000ae0a3694000c8997a400b2080085d263f888038081836d0001e880420c5d74006c080269b03a32486ac037f14000c4bcc8400240806a690060b4800c0805fd5000a1480205a65d4002442920c000a081e9910000c080200801777038e00807008003a1014d60818e4c6ae401f208000591eb7a080060800c8303aa3c8040080042500c48c805a058260004a,
  0x800bb9140f7c807e071340036008005d500558080740802fed0005788036044a640054081b947000a7c8006080202705f218804c080156b0808e080c6087272d00015c809c08002d7013b5480060800265007ad08030080045d024690802c08001c106d168802a1b397c004208011e7008480804e08005810b1c1c807e082f1800ee0a0943d00000c80080ad2dc005a1330a80112078bc4015e080033d03d7188024080080503962080840831819000088808a0805eaf002f4480943e033402b4080082725653481c608b754500001880800ec4580010529998002a08f918500003c803c080277f0007bc8012080030540fde880b60800dab002b34807c51864c003c035a2400c2028c88001008006bb00a3f8802601fdb400a6a14fc0001405c218000a699b04003c080083f00cdec806008036af0014048068074adc00780b7f2c0006332180017a03676c00c0,
  0x80357b002138800420c7f00006093d7a700000c800c08003371aa0cc806c03ceac002a1000e0002a200bbc002608001b74aefc080280fe5b000bc3f999800400d34e8005a09d82400c00804bf700c26482103086f4000816f3b400760800f17010e48800209df569000014802a029ad000a208560cf0000f4801208269b10008c880581101480012080be2500573c8216028cc8024601f97400f6080002983e41080720801bd7000fcc80740803c6505927c806610b1580016176d0c000e1d4cd000340b722800680800a9f0030888078080786d0002d8801e0818b2700020c8036080007f08001150e78c1002abc0764001e08000ad080010152ea91001e06de5c001806b77c00600237940004080009506441c806e0800f0b27e4208018095f68b000010828012f150018808000e508002930891210012081f5d9000694805a08175f9000bf880640891abd0000c08042,
  0x80b88012c661250003c164888003a18d5540024257db4004208022ed003408801e084c42100003c80300b86a4000e0826aeb000520833691dca40004085672b00018c802c080067f0b275c8448061164008c9d729c005e3203d0000809af60000402c4780050039748001c0800a210e3ac080d2459a44003015f75c00860801fe700aab080fa0800907360c24806e08161a5001c60801208003b90bc5c480124f4bd80004080aef50052b0803808000530e70e0806408005513512b880b61c255400b20448680014088a2950000a08028378ed0003c0802aeb0008e880c834bdb80270327e78021c0804423004490815c4c3108026a08030ef017e1c81080801f4916624c801c08001b70861848006269910003608000c51396bc80060807879005bc8807808028510b179880e6080235100155c802e0800dbd417c008006666534009e,
  0xb315800e8668bf801d02f3188031808ed78003408003a9003d50802016d53000060800c910024f480180801163000d9c80540883c5f00013c802aa5651800820828d09000b04802a08000e90dc38080125879c40020080569b00506c80340801a7b014994808c081651300082480309d09b40046040950001e0858e97000054802a080042d09dfe0804422e48801b032ff480042307514001608074e1000738803c02a810008a058c8c003675159000fe0803571000f4c83ca080021d02340080320907bcd00001c807c4e500400662d1368004e3d509c003205334800527436ac006201c210018c1b2bb8000c08002c501dec0803aacf554000602604000300755a0001e24e57400120803b23004b00802025f2400060080058f01160080700800067172320800c080018508002390273d9003c062af00134,
  0x345c50001c080c047000fd8804ebc0994000c0800b1b004c8c800c087925300006c8074080c665008c8c800a1b0990001208023630010bc801a08036cd009818803008049e7000da880760cb37c00680800dc70031cc80780800b29001dfc82ca2720f800ae0804d0500f094820a080c27b000278829a080058f02029c8004080085300402c806002aabc001e1491f0000c147bb80038080771d00045880161b0abc00204e0ac4010e08003b31006608046082f0e100042c8050049d24004c080c595003aec80065c56b0002c080026b0b9608804c0800011224a608008080018505fc90801e128e9c000a082fb19000180803c0801445002cb880a20b05ec00240ca74c000c0810339001b9c8098080018d0489ac8010180000b0800029536d6d409808369c10005cc806408b284010e08003ad093600804e0809c23000834802005be4c0006080072700f518804c044280011408015c5000f788200,
  0x922abb000018801a0803199000a9c805a03b3c0000410f8180006af4d0c00126507d8003005d5e800200802f09002c788058816f78005034e338001c080092f216720801e07482c002c07331c02807f089c006008005cf161934840267d5c80038aec158000a4cdf4c000c0217bc008a159d9800140561d0005408250e7000aa880127650a40012250e400058100001179449083380994383000020800680f86c0010165da4001a08002bd02a940802808031db002c10805008033250009b0802a0ee70c001c0800a130f8214805a080f377000a50805409d36d50000188042080b6b3009894800e0858e2f0000388022080031d08003d100d2e500860802a890084c8815c080440b00d0c0835e080155f01fc8c8012080110504c860805a0800277a85a8480082387a4006603da90002805af0000fc05e2780012080032900e6dc804a,
  0x8025d904a4b4801808033c100075c803c08034690049ec803208003b902dd58804208008db00502c808e080052702857883fe080375d07a69c85b0080041b009f6c80200805eb7005bcc800c0cad03b000004800a08004a3004050804203246c005c218374001606d338000808024fb00228880041638f000422e4dfc0008080101f000fa48066291490001e080243d03ca3c801c27c27c0068aa20f40012205288001608034630025ec8066191df0001206d974007a0804fff0002d88022080179b000d4480320810b61000850808e0d569c002a08005fb01e6c080420800223488c4c800e09eda0003008000a3080042d031241002a0812dd5000164804208000c108000e30128d9001008009eb016518807808006850023e881e0cde558018e08011ef00675481240a4858100000c852408000fb3f4a6c807208030710266c880ee08836bd000024800c08007bb0025748014046c0400060bbb20000c0249980010,
  0x77cb4058c0800edb004fd4801e080032b00ea1880201b03280030080288007267ba6c0034080051704aa0c804208000c5080013d05818900121651a40006080ce2f0004c8806e0803ebf00046481de045de0001ac2bc9c0022080002b063dc8802029d24800100802cdb00e4488018161a78000809f5c800a2080025100d484805e083a4230001088024089dc0004408ad2800480801f1b000e1886721f7c6c018c389d5c00180807d3b0024ec806a1444980002d87c94003a1cc9b0001e023eec006e0800fa10f2e188004540cf0004eb51bec000c0803aa50167ac8078c43a6400360801a8721558080480801c33000ff0800817bd6000a00800683006960805001f1000036082e87f000a5480100801591034f8c803608082150002888006080029314e7dc8050079b34008207fc68000e0f4354004608009a3001ad08006,
  0x2eea00118487dd0028a5d9f9401745550bc00ac08086c500537c800635e350001e0800d1f001dc4801808001b101db74802c0806647000d9c802a050fc8004e03f1f4003408001cf00d50c81087db854001e0801d7d125118806e080052f040034813208c7b61000028821608cae3d00004480420823b7b000e38800a01d31c00300800fad04973480b4080092b0dea748096764070002403ffa8006008001158bd8c8801e4ccb24007a080044900e9d8802a72eb94004c0eb01400de08185f5000f30805008011a502e910842016c25000160806c55015054800c5b72d4001266b77800207465d8003c06205000340807a11001ea880cc08000250dee10805008052eb0023b080460804417000c9c800e10fc78000a0835a53000264804e027948000e02faac00104facf4001802211c00060800c11050be08048080017b032e508092,
  0x80013d08006d900e721002a080bea90096f4801c0803cf70013a4803e3383d8003c080cbdd000fe080046371b8005408013370041708014078278002a080673f0044b4800413c614009ca2e42400241057d4006e0805e9f0270b08034080061f14f9b880a80811ef3000168820c224c80003a081cab3000f6c8014080049d008744804608007792330888020093538001cd970a0025423dff8008e0871a4004e080118329f58080f08b0f20035608268750003c4803a08000a7080011b017e8100260e48bc00280804aed00384c801e08e9c8005408000713d7100800201c8ec005e08007b507e240800618329400141d9cd400c60800cf7013480804e08089d100cf94805206c3c000ce080025f0800503008a9500b80866bab000024808c081cd4d0004fc81181f7f7c013208008bf00925880b6080009701aa048018045cac00040805afd006b4c802a1718d00096089588100003c8122,
  0x7878840008080886700117480840806dcf00cd6c803008009a302624c803cd0bd340012083b9d10001908012169c3c0028086b7730000e4809808091f30109b4808e159b1000b406e2980092080023b76d4ac8010083f00d00006c80080ac99400120801d99001310820a08013f31c1b84822e080ed590044c0807208005b302bfdc8046194df000740667d800640800059080007f7a21a1404e14970c00060815155000d6880805dbed8000a9a040400c02f4c6c00140802f5100649c8040043fa4000c0adb7400480802e33004044802608005037e54c881de161b44015e0af9d000be080a3e7000174802c08009fd131e3480100800b9b1d1054801808004ff2cef2c80120800fd917860880020801fe700a4cc806408003f5033f84800c112eb400060801aa700d458804804b9a800b008003c700942880186187d8006c7c5e2000840800151013d4880f69be25c04e6,
  0x2d768001a027c7c0018769de4006c08082cf00d7fc801c080a421005eec8014821be4011a0808e730010a8800a01bb4c0060080635f00a4dc801a0800ae7001de080040800151080015d03d909004a0c6b493000004806a08004550096908020080046906f3b082a0081be7b0000b085980a0bc000181da1b00032a3eba4001e1e8fb000c40df4e8002408024af0ce9a0803608022ed001a1c8050d63034000a03168000060808df5005244803c05efec003c15075c003c0800445009894800edb10100006080060d00754480360820ee700056880060800acf08f23c808e08002ef0155108060081e7930008d080ae072a5c0002080158f1160b080cc080189d0039e883580800aab6a1c288330c26c58004e69d92c00380a1d140024435404001c94128c003e080dcc7000c8080d0516a2000180805ced000750801489ac2800240800a75176840802e,
  0x249f78000c08025bd0033008084080038b080044300a63900120802513009a8c808a0b8740002c8132c800a60800493026214803c080013300d41c833c0736bc005c0800dc901e064801653fa7800142644600030080083f67c6408046a080fc0108027414001a9dc3d0001e36e7dc0040080007104a97c803c90be2c011c171b0c00060811c17000128803a01eb1c004408019790011bc80a804d55402d0085582900004c810607e1800044080b69f002d8880421a842c007e47f1f80004046fb000080fb8a0006a061fec0126080159108fc40804e29a2ac008c063d1c03c4080120d0117cc8008753184002e0625c8002a397efc000e019ec800820811da7000b9480087a0d7c001008013af022884801e0a3398003608017950ea3fc81b60805d3d00db60804e64dbd4000208000e908002770768410004,
  0x1da748004204bafc0244080275300060c8090080146b17c3dc80f20811eab0035f8809c08001c907337080465a8d5400de01ad1800080802597015518801c3d43400032082e79500007c80101b5dcc008a0804b43007848809e08002830184ac800408020a10010448060080091d05e434803e5d5428001213987c001c11f604004a08002f9080052700cab900700864b910001c8808c0800649034540809c1d5a380004396d80003282e70c004c0805fb300210c806c0800301b1cc3c809601e480012e083554f00049c81ce0800cb50180b88330450278020408992000100800bb712de0080204de4c000d00800e5902e0e080661e087c000608006470049f8800c02dff000320268cc00ae0861b000040b81e8001402f8c00040212940002608001cd02d3d480160811e2b003948800601a5440042233628000808000df61c6e88148,
  0x1df5c0094cac0ec001408546c00de368c90000a01c25400267774f0014e0800c7302949c8018084856b0000548038080028308005d100f6dd0018b5a1a40016858d38003208101270001cc80124c5c10015a080675b01985480241c61dc005c080005903d3ac81000f621c000208004930800617003a49028c5b2d8004b0b71c200026080c2030005b4808a0ecfc0009c06de58004008032c9000c7880540b15a00002080273700eb248010080067f00981c808025793c00420d8998004008017bf105d98804a0800eb7003314803a83f4f0002c094348005e08010932bd58c80600801a6b01cecc802c081a55100182c80361c755800660800a31003e5c80366145a0004609d11c010a08046a90016c080d20821bc007c454fbc0066100001d08000a7269c8901700800a2128c448811ebf226c00901a2b6c008c0819acf000d648036,
  0x1efb4000827922400b8082df1d0000e48032080975d000290807e0df9f40052424d7001f40800de559927880900801b3b19a15881321784b400c008093b30064e480060800a93001be8802a0c128c023e0802bf9022a5880ae1e987c000661ce0000a45d3848003c09e9c00004019ba80006081d15b0001d480b6081a53f00104080c6080015d16118c803408687a30000b4800e0800f4f0016108064019ab80060080019904d5f8806603522c03ae0800269080041b006f01005a080015d016074801408534f10000a4805e081f26d0003188032085217b00011c806a341310000e08bc25100001c8006081ebf50003c88004080032b006c0080026c81bc003c080b0fb000b2c806608000b302c668801c41e38000142d1b5800120802acd0019fc80fa080269f027b40823a08007617aaaec827208006a30b12f880240452e000ae080045d05bd8c801c105a74013208016f90922c88266,
  0x800443007b488062585fa40006030c080064320df0003808004a3005780801e24002c00b403ec9c005208001eb011a1880600800c91001938803c08088f30015008018080064d00831080020729640012027898002a081235b000224801e2556c800a608004bd00f8ac800202e0480016080006508000c7078f55000e0800e7502c180816008000950e754080febf904400b2080103f00eb20807e02016c008632da1800420b82f1f000004841e746b0803546c8550004e080013d04593c8002080491901caf080040c3c180002080098903172c80a017a3540002080004f0ab100800c0800139080031305be690010c38e08005a080183b002454801808007eb0221f4800ea107c800e20800e270067ec8006080134f0026e88078080679100f8e880bc08002690070f08006080bf7b00031c80181dcc14000c22c93c0064080048b6d601480d4080085d01575480ee5eecf0001e,
  0x1ddc4c00484427d4000c02f70400600800fa70039bc81ae080652f0063d882b4092d7b9000020800c083054b0000988006cde7f4000408499af00017480bc079d440028080028d2ef9ec8024080ea6d001ac480607baadc008a08003299ca23080ba08003f51190dc80604aecd4006c0e2224008c01bac4024c08757cf0000648064080032b14ab0480c808029c30077ec8036080715900065080460800b9301176c80540800ce523cfac801a0803103000ff881e008001eb0571b880720cbd64007c3149dc003e068450001c0275b80042107334000608000c171c8c8801e02f84400260805f7b000d4080760801c0901e654800208127130035f0803408010030970f880560800a6300184c800402e2cc001804a4540024081c289001e0c801e28b4800092081a99300026c804608002a104b4b080fe0be2c69000004834c8322840492080303b0062588006080a10b0001bc8042,
  0x80058102b1a4806c080f02f0061e4802a178f60001004cec000380802af1006670807e08007cf003d54804608004d531fe4880080800529014968803cadc6c0002a0801079005c6c869c4ffa2c00640624b400140ca61c001208003291c17e0819e7788f400b2080003510b180804201e32400aa0466a80016046014001803201c00c26ae2c8000c084e9070000508030703510001636441c00a2080474b000660804e0204cc001eb6686800200800305017b58808888e768002a2746ec0044095dc2d00001c80ae082e59d0000808322080c2e300291c80f6080c07d0002d080780809ba100096080020800a7f25cd2c8028064ecc009e0800151010810838e080c18b00030c800c1cf35c008c0800a1300edac802e098fe8f000018800e08064090033d48006080855d0130008034030048001408001755ffa50801c0800e9500b2088092080dc7b00028c8024,
  0x85eaff00017c801c4dc1cc02842a5a4c002e08003cb01ad9080486ddb20002a17dc9c001e1d109000121e5d84001808000d3015984804a229bc8007809ff77d000008802e080158f01b444800e736fc00018372cd0003c08003d70043d8800a2d1c2c007e0eaa08000ccec0700002080220302bd44808a1ca81800c60801b2f000944803c4b916c003408001d30800281022d95001253df78001e080167507c7dc80367b0720008a080ac4500882c80306b6844004a080187d02328880460806f0d00045c8056334e200186080127d05f77c806a2f6100005a08853ed00008480062ae04002a2834c040244080049301026c809c0800347016cec806608f3700098080463d000c4080580800355319b908032080011b01022c803c080094f46a77c80520801021002610801208013eb000edc807a080d2e900026880dc06384000d808040b1004fb08002,
  0x2f3f54000a080df990007e0801a080089f00521c806405b5cc000e08004bd044198802225e924005c0802ccb002b3480181877440006080b27b0007d080161bce64000206416000581b55b000020825c40046080039700b8e0803210d944003c0804b1301be9c80400800fa1000ef4803e129f58001e1d3b34010216df380286081e0b300035481b865c2e4038a028ac8008a451b940006080393d054748804c080095583acc0802002a700000c08006170133e8801e0809df100bd1c80224b8418000e0800c6138d71c802e176a90004a080958f0009148010080089b1062b480363a8e100048084617b000240802c08008596eec5880340801511010680801e0800a1f001cd480780800cb50013ec801814cb1400242a9fcc005a08007b5044fe88030026508000c078e1000480430e001b86b6bd0006c080aa6b0040888546,
  0x8009231e5e44802608023d5000980801e0801ec50026ec807608064430025f881bc8a7fe0008a080015b01212c801e0804627004ad08020080366d017210813608008f927263485c4208e24000208118bb001688800a0800f5b0018b4803e08164030000f88012080296f00103c800c0c5614009c1ea474004eb083d800fa08000b3080010710e24d005a045d50005c08010691a2d18803c2832a000180aa5d0001008030ef002df0803e053fec00420800d8d1081908054080022306e458802a389d7c006a080023300ce40800e080e6150045d480180801c8b0030dc80420bd5f0002e4ac43c007a03a3a000100800d8b03ca80805008010a30025a0802e0803899001d7c8024067c8c000808006c501013c800408006cd24303c80c6124f08003e1858ac00fc0800b5d7afd9481c2080163900f76082c20825e5f00074481d6084c69d000190829e0809ebf000bf480b41286940012065b98001a,
  0x80015d0b10b480660800c2f39c06080d40b62e0100000881664c58c400a8ad2bfc000e14aa4001aa0964fc01f60805ae5000f0081ce0dc0ec01aa08000670868b0805c1db8e8001e71375c00405758bc0038080206300698c80120802231004f7880460270e4003608006bb685a70803808001a5175a6080480800ae500a2d081842675b800189b3538001e0801ca50018e48012891a9800e44101f0003e0809b9500c4f4802a080c4b7000920802a0838cfb0003448072080fe750004288096080f59900023c805a080bdb3001288863608031c30091fc801005d72c0030080041b01d5a4803e124420003c2e4908001ea632dc000a03d008001a1f834400180daec40040059304000c080478901845c80903e4d5c001808010e700bd3c810e1cbed00020083aebf000050803409ea18007a080095939c094805808010930d6e24800c,
  0x1af54800c408000c10800167012ed10180a343d000e00800a6f0037d080047083d800982a1108014e01b984028401ea3400101925ac00380801e4f001eac802208034af0029a0804217a15c000e6bc780001608010250938dc803e08142a9000158813c080014b02982081d002f0c0002e03fd14000c123f54001e08001cf08002e30118510032082b73b00008c80183fc59c003c01c8dc007e0b62d8001808003f50f21b88040081db6f0009a8801a080100305c1a48028861abc007e55f758004a0803b8102ef9c809c3cbedc002a05193800f6208e44047811550c001208001f3026598803609abcc01028e9b1800d208210f10001bc822e080033d0d216880320803feb000424803a0800cbb925d70803ec55b5c001802d3f400120803491032de0800603aa9c004653fbf8006608002f968714480300807d1b010b9c8078,
  0x1657c000220c468c000c08005cf2d369c80ae021af8004a127414000a0e03a0003e16e1e400580803995003a2c81da042480003c454248001a38c1a400180801319001a3c8024080006d08000ef02d14d00461feab00006cc369c001e080005908000bf1b9499005626d55400a212b4c8009c08203330004a08006a149ac007c0801a0301f8cc8002033ba8004003e74803f608077b900d34481e61613a0017c060448003c10279000a8080017b0974608058abaef0004808022e5110e20801208001910106448044123fbc0046044f2800c8c382e800ca62b164003e038128004208061b5000274800c04568c001e08002ef0228d080121af80c003408000a308002e703690d000208036e90302e080e43713d8004602916c002a08044170003d880600809a8b0003788020080011b057d28808208016f7005334800e,
  0x8033830360b88696b22ae4000a0cc138002c081a957000200801e02fc3c0042080425b04dcc0807e08001f30aad8c803a049f50002a1ed86c0038080113900ad0c80160c192000440a2f5802105a9b380016080705700120c800e08127330005b080100801a35097b30800c080013708001f71068a9000608019a303e844800c08004cd021e94808a10908000f00800fa3041b208104047f98004c0234000224083f5f90004588034080068358ce30830208000df080014b2c338500a6b478000096397fec00204279fc003c080116f1a2ef480600802e3f02c29c8070d5cc6c00a4080d74d0001ac8072080115900769080460772bc005403e9c4000c080276d05fcc4800e08007cd00a01880361ac5e40076080e4d3005370815201b154000612d9600004080970d002d48801408127d30000d0804608080ab00ecac8110028ec40066080b6470005d884ae3ad964000e,
  0x8006830047948030cc6834006e081ec7f000c0880ea025b44024001d54c00a208039250005e080580800aed03fed08062cdd324001608000599a6500804e04d6940024129114006008004cf08005cb006fcd0062080a075002d68807e03141401e6080125f0066d0804801c940001c0314e8001e0802b6f0005dc807a684aa8004c081497d0000c080d80805597000b108056084724001e1328d800b8a98b8800bc080205101e74080c60802fdd00cea4801c0647ac001e3000003d614c0c05a08001151b512480660800061285b4080e408285e5000c78800c08001a3d5822081880801543002230803a0802263045d4480f08d624c006c870e64000208030d700302080540800c9d3ae8d8801c080882100f6c08050256120004208012b517325480fa05704800c03762480014080363103188080768d86c40002080032b0273d08084096a88000a08032c903ec7c806e,
  0x80006b08001151a4aa1000a0800b3f00cd8c808c0812deb001144800a0776a0003c313f08001461d8c00070555a20003c080024105f5f88024caeba000140801d390012c88004080102b058b308008079220008e1cefcc03c2027040003a2e314c000608001a51d0dc0803c08023ad000c48810ac9826c0018080017f0287fc8016080050978ee98802c0800fd901f880802821d530001e08817c00a49e1a0c001e0803d1f000cb0801804834000420c6cec002a08da63f0000288016080132d0dbc8480c608064f70011d08012084016500009c804a05e82800a25dd99c022008000c10917348188080f7b1000e74805e01f69800783e4288051e08af76f00001c8058093f60d00000c800608012b3035640801e08002bd0db48c800e08399800660588ec0004080297507d7fc803c0e8a4c0014081014b000274802e0816465001bd880080885f63000038800a,
  0xd1a480042080244d0476dc80d408000fb02407c80120800239024c88802408005f304829080120693440048021a240060096dac00cc05935c02b008006230a136480bc0498a400046151a40008080037330c844803a08006bb008ca0821ea055cc0328080585502dec48138080e1610001bc805687a048000608da9c002408432d90000dc801e08086090020f8800a0800cf700111c800c0869b5d000054806604cf500068026620005e08002ef08003e500e67d0200198a1c00a8080568d00744482140800ac100de24813408086a500334c81146e7dac00661b6bb000040808ab500058880ce11920c00220805f110288d88018022248002c080044301f5208046080fda9000fcc80260219080052081040900566480241bc6540018080090700534c8032692ed8001e080127d0014bc811a584908006c01e580020e0242f401dc08000bf03c6448006,
  0x80036d012bd480e8080015101926c802008013450014e4801c080025f06a20c8062080050b0255a0807e02642c00820313e0010a0800067080006d032b7d01f61c932001ac0801ac9007aa8801808cd2800a808000fb02e0d880424f87840010d0c29c000808030670051bc8028080d70900110480e6089de1f00006880160800101062ba480720807f610072a880600b10d80068983878009c080d17d0005e0806a08010f100891c80360805a5b00036080120a6e9c003808000c701619c8046080001708004eb180e410048080006504a5b080203a7a70006a08009e30019ec800e080d891000380809608001eb00e75c8016080153d04bc78824c08ea7f300003080240808021012a088014090450d0000208010080634f0003008050080222b01e860802408092750006b8843605ffc401e001bb4c0006080006db3df6080920800bf5243b14800c08048a1000d24808437d47c001c080051500f81c80084bf3d4000a080028d08003df007441000c,
  0x2dea803300805999019618804e08001c9080035b024f15002e0803b1b000fc0806c0800af300349880302d8ef800120846d99000084800e2a126801780b71f800180801e01006318801e0826db50000cc803808008ef005c74807e02180000580803bff00045080304da3f00054080141b001a888006080014b0112ec801e023a00006e3d7d0400229781e0001e0800abd436b848036190ab8004808485570000788020022b8800240801ae31ec020802e70c17c006808077cf010d8c80040813ecb00011483bc0800fb500219481c6450e88038c0b563000409f927000741ca22800120800ae500837480400800b030276fc807a0802063094910800a08043c7013f8c80065453d000320826aa3000244800c083c0dd0000448028080075700816c802a05331000727657d4001e0804fb700bf70802008002d72d25d08094080ed41000408800e05285c004c24249c0014,
  0xabb27b000008800c0800a8b56a9a0805e08007cd63519c8024080025102e20c8002080244d03cfe881e005f4b8012c01f3c0000a019a94001e08000e5bba97080120802ed3006cfc800c022b6c007a08005cb0069408010076f20005a08023830fd23c800e08233b30003d0806008016c301adb08016066e64000801fa5400766c2fe80098080161901187880b20803469001f14813808045ad01a16c8014035da400180803259002b3c804c080139f02c574814418615c03c0080613900c87c837802cab4005a0cc0a8003808070910161f8800c08007db0062c080182ec2b0004e8dfa4c0006080065b00fab8801809efaab000008803c4244c0002a1a30440036080030501190080180800a61b386f0801c5ffd48000c0803119005580807e081e29f00018c80060382f80054080026925ee70802a0801ba7000ce4802608dc54d000070800608000ad0800265053e8500ea081a6bf000170845c,
  0x80047f0140e080162fe26c000e080020935fcd8837e0803f6500a204801603003000144d2bb800940800481031da08024080003d045078800608007ed04b24c8054080230b00795c800c08ab4c000e120dd0000a08003ad07086c803005d68400260802239001bd08072080619d00532c80dc080050b0800511007dad00180805f09000b34801490910400a65378d000746b3488007032752804b05b3de802640800b6548cfc08014080ce8f000e188010080011942cc7880261816e4000c08003b906df24808a08006f731250080221c5eac002a080538f0168d8801a0801b2f0eaa4c8028080019900bb4480a2083b7bb0000608006d56edc003860d52c001e04a3980028083608f0000d8801a080462500530c804e0804dfb0187e8805a45088400a004385400c20202f0001e0801349003c34801c27a52401ca2fc19800ae080068304f7fc846c08006d303b5d4800e,
  0x80112d03892486541f32ac02040801afb00226c8010080166900897c802c05101400043c7434000808242ef000604803408092570003e48048082dad300027c804a0800aed008fb080046bc8380024080c51b0005408054081c4b3000888801e03d32c006245c06800340800527026850801e08001855ea85c80120a07d000080802fe704c6c08064ae3228001808008cb0215288008080032b004ad88034081bd990009308030469a10000c08004cd11f2c88030080149f0f1ab8808403411001400801b050599b0803a02781c0206080266f02c6b08142080ceed0069b480aa08006a10059d88036080058f05e24c80dc08cb14001208001f38b9d10809e0812c2500076c803608029e300990880a0246858005608007c30b9e9c8028080025702e02c8012080035508004250054a900200807c9300101880640801acf052bc0806608049d30194dc81b84173ac01c808008e900f0948066082016700011880340800bcb0269408050,
  0x801c0900151481080807a590030ec802402210c000a023508005008000d304a42880160801f51001284803208002a50183f880044cb630002624f56c0010080fb2d00078c801a080050b0134b0801085bc90001e0811c1700030c80980801d3917f6bc80060cccc8024450ba1002d60f28d4025208008270366c0805c01f29800a8022118001e0810a8f00013c80040868c35000084807808067e5002f6481d4080089f03b8bc808a080134f010b1880188d46c8002608052b10014b48066080a723002380801e01f79c001e1e94d8002e5f22cc00020800d21006bf88016a9d8d4003c080042502792480320e28a000240800c5b001c88800a78f48c007808005f300f4a480d80fc54c00260802a5f009bd8806008006f10025e8801e24b89c0054080275f000c8c80060800649255c98806008139bd001d98803c7561900054b8aeb80022b1b0dc0014,
  0x80428301c6a88004080014b290a008014840c08009c0801d4107d4e0847408004d50043d881d203b934003c5c6994001e080028725b660802a080bfe1008a5480060800ce3065d008038340f100040080334100a8f0805c080033b09422880dc0800047318c60813808026b300093082240800355d64728800c3d7bf0000a08ba41500006c800208068ff0092f8802280043c000ea75c78001c0800757006360801e080013308001910e3ae5006215782000340262c800544acd3000080802b4f00160080460801091020c7c810e01cd58026c0aee80000c0802c77076f788054080032bb69b40800a080f871001f8c800c85203c003e080138b004388802e01ee1c016808066970143f4802a0805afb0062e8807813dd78002c08223f90002b0801e080033d02585c8042160fd0002a0802be70019c4813607df1002185895a00024080031d01dcc8801e08002510454dc80220800b57004b188032,
  0x86d1bd00018481cc02d62400980801f4b00175c810e0762a000e40a514803d80a7e8801a40965e000160800059080040903854500063ac398008002e7780016080008b6a9adc80120394380002080f5f9000334814249eab0000608007b500d5548024080b5df0067ec802408093a700021c80620800a9f03319082e008016d30102908012080006b10a9ac800610000a730fcc0803808002871793b0800a4d2b9c00360801529019dd08038080191b00a06080600fbfe000dc04cba8026c080160f15b8f08160380610000604cdf400aa0800517003490804c08006410172f882ac6a0380002008000610a9c408040080069d8031c0801222db44002615b21000840800859002a98800c081eee3000250809a0836913000264800608039bf0081308068416660009c02f338004014083800560807169000284804208d338000a029ff4000c157bfc0002,
  0x32bf38003cbb34d0005a08196210001ec8012081a4e300169882120ea9a4003a08002950448e080800dd920005a0800ce50128fc8016080244d004740804e1dcfac0020082600f0001f480120d694000422ee77c0012080a7d100d418804208201d70001e4804008129e30000e480327554100016021474000608012af066dc8805c0229400016c28644013e05932800120801093000dd48044a8e66c00420809319001a788216080826f005c8c80fc0806cf500d6c483ea16acf00070353d900090080016f08001d3130951001e08000ef080013d18960d001e218268000608c1e40032115c78003a20f13c00f2082089700053080821877940014081402f0033448046084919900004880420808b570003fc802c0820eb700011c80ee1151400048080055d00d9508036080017f04263c800e080069d25cfa8805a0801813000d4c803a08000d3013380802c08032b30542d88072,
  0x388f44007e080007108000c7029c71001e0519b400080800fd9009e4480220800fa7015240810a0809e5f00868c80225b2c1800240800a490b4c6080360800277015474806c0204cc0018069a440042081dc1b000168804e08018d703315c803c0800aab00848480680ca635900000480a20800ceb005300803a31e30c007484336400161414c800b4080609d00f690808004657002fe080018d0333fc80a8a45dc402d00800f4f0142ec80840800295080050300d7f501f2080110b0101b8800808013190049488036acde3c0022079b48000e08025e100109c808a0806ef9000988801c2e78b000320831dc900004c802e0b0f10004a710d1c0018046d740006033f800036c4d3cc006c287abc001e0800071080011503b601000a08003135418fc803e08003370391908016c17c6400080ba2c0500000480762ecdb800c21344a40586080a2b300136880d4080099b00bbd08004,
  0x8049e7038fc08054025f78001809be48003408020c3000c00800608000c706b1fc801e08d4c80050080010f291968803a08002d70b2f4480021cd4a0005405274800060807f61002b848058080bdcd007eb480380868fb700005c809c8796dc000c080072720a25c801e08000a701a9c081d2080349700f48c84ee027c40003a0800175372174814a57df980020080135d00db38802a690e84002876f2cc0038080670301145c80b808003d7238824801e080786d0004c8805a1717bc00e404fd1c006e0831ff70004608004080684d0003188024233bb000080800017635800805a19f8bc007004446c0054d7e974002c080021d080027700a4d500182dda140010037a94000e0866b4500010080162b9f2c008a080c0f1000cc0801a268e04004008069e30003e4803e0800971008c3084a4339a18007e0c5cfc000c673c0c0030080032b03330480c4,
  0x80020b006cd8802008091030036e880a82f68e8001c080002f080010105208100360805471001ac4804a184180000a84942c002a7fdc58003c0806b890005a08002081c43b00016480c64d5a30007c08030fb000d38812c0802a97003e408168044a3007760800e9b00ae2c801e0fb9a8003a080044901fb24801a08003b9010ca08042803e6c00048a042c00200b1a94001e0805d650278a8801608012b30e2044803030e4cc000808710210000c4800c080a9bb00682480520806d0f0057c0805a08000ef244e0c8026082d4af0001408066080cce500020c802a504820004208056f3000b2c804608000b50800281072e71000c080105100d128800808033b9000de8802a0ef4dc003408001d3080044f00aa4d005404e7bc00aa0801f99005ad080100800ed12e143081820800c73003a0c81180813e970023dc816208018b9001398850a2bda0c005a128a30006c0ffa980026a69eec000c4bbb0c002a,
  0x80521300909c803208001e70257b0808e088638700002480e6ae12c8009402e0e000800839a1f000620800a0807e4701412480500803707002b048034080c4d300945c831e082ec5b0002e8800e0800a13027f8c80165676c0002c08001bb02c3c8800408002d72829608066080bf8d00615c81e00800f4701a274802601d968028806a1f8002a0805dd7002edc80300917bc0046045c1800a8080010d080065301bf19005c0800133070a30812008003a100a9d0802a07eb6c00160236d0006e03803c00060800cc7001ac880ba022b04004e13b65800ee080006d080051705fdfd005408016130144848012080021d01bb1080380345a0004c080655300ab78801e0895140356092d9a9000020814e0800a8b04a694838a08004c700d230800e08009d9002494800a080030126a780807808010790010b0801e458a9c006e08026690013588006080f44500343c802a0801ab9041438807208247a900010c804e08007c94123a88028,
  0x2d7d40078093adcd000024801a080010d0a9e98801e0809e87000f8c803408003f1045c6c801a0800061122bf080100801e2f02955080600801fe70020d08050053c50001808005959c6820805eb368ec00f6041238007808018c1259308804415eb00000a0f045c000c080b52d005fc4802c08004c1009d3c803ca439b40018023704004c047544008407efcc00a4090a9750000448030080d1170002a480660800773913b40801c0800199009378808c96029000e40803ba5000ed88036074f6c0078649dfc00e4081b991000c3486661ee858028e02fd7c000408017330a2264801e0e4f78003208058c7001894800408407e70003248012085bd8001802ddc800180801f39000d08800c23b770003c0847dc50003488048151818000c31e150004447e9e80052080038ba0e12c804a7234d0002a0800923035f848034171f3c0030,
  0x8019a31dea28800629016c0026116540000608136e500257c803a08000171635c08026080008b021dcc801c01d91c0006089dc6d00009080080808491002aa0804c05a138000e04bff40012c1fa98006c0800b570055d0819e0801c2d000ecc8010082279900081c800c1afc3400120835b370001f8801a081753d0010e4807208000c108003130365c100521667dc00a261d298029033f988023a080035f27a2d481260800125354cf8817e08019db00c1148024080041b842f4c801e08209a7000348800c080003b0800065328261004808011690018f0803601fc2c00020800f29165ee0806c835118001808000a3020608804c080021d01fec08024035d78006008011d73cdae880080800737002948800c1ecfd000f46c3768001e21cc240056042a4000dc08005b302974880480800b03003078800808000430587c8805a08000d3018ac4800c08000c104fcdc8376080157f0241b084a608976a90000ac804c,
  0x8005d5008d00800208005bf004f24801c08072a30025a4806008000d308001df0144cd006c08009770064bc805aba9558012c02eaa000ba089e74005013dc8c000c08003c7072d6c80180398e40058080041900462c802608000e3010658801c080ca37004cb0803c1d8578001e0304d4002a0cea18001e0aa85c00480800b2301551c806e0800cf167622081ae081f3fd0002c483360806607008da881822152b4000a080015d01770080080ee33000d808028f7001ac080580bceb000f24f37a400c40802905014dfc803207a44001a218357c003801a2b400120800053080022d13ac49004c0b3190000c0810549000f788018080127903a5d880120dded4000608023c5002118800208067270037b480120800167047f50803c272be800f46cabf001640807d7500266880460800eb7389bec801a06fe48041e08014b709a944813a05aae800d004ae980270,
  0xa1e38001a04c6f400060800c6d004b68804203bd9400180800bf59f467c803c0cf14c02fe032cd000500214300016080704f0005948020b0b45c002438190400ac08010690642b480120814f8f0005a0801808005fb002bb080180800151080050b00cc01002070c4c000720800a7b00991c8132080245f032e88831e080de0b001c7c800ac5cf2801b201e02c010c0801e6d00c684807280abb8002417d180004a0804e0b002d2c802e025350014a5bc584026c077a74000c533084000ad9306800260807e55000794801608024f70ea4808014080534b006d18803c08001eb802520803408028db002928800e39a9ac000a1ce438000e0356840046022260004862a27000680803c6b0037c0802e3aa40c0344080013d08645c8138112c1c02b822736c000a0db318005015b818003c0564100028,
  0x8006f1005d88801c137f40001eaafc1c004e080aefd0010f880361aa3fc003c08004cf03b3f480c81030ac04ba08007c901fb00804e08000a7015e64801408001f301d3e4801814b62400a008009a901686c805a0855d8001a08011810020e4800a080055702f49080140800a6701eb68803aa6c374009008015670432e48020ce9bac00f427527401d6080337f003640819c06916802b4191620000c0800829001e08804e1e59440118080102503c6b4806e08122d50006a080d00800445092040811a08002412bab4480020b7fc8005e08002bd09936c800c164e14000c0a2d38d00000c80969e835000502177f0001251421c00180f8564000a0c1c9800140801ba70b60c0806c080405d00fae88028080042710c008802008043bd001168802e08005d500b78480c008000fb080024b045a8d00c0080a80500ae6c81e83ce08c01ae0800dc90023d081c80800ac10024c08054,
  0xc85de8000208003c70e6174800a08246dd0001b0802a02fa8400cc08020ff00defc8018080094f058c74801e02dfd8006620928c001208006a30139f8836c1832d001440800257016d5881d4105360003c085fff9000078830ec99454000c0ba664004c081573d00012c8002083a07b0003f880300838c410000c88028080008308001010291a900080804db10010588006025834000478e12400548e2c9c009e07a120004608021b50292d480c208001390a02b080124d629400660fd8a000be08000c713a4548356080420701571881720d2aa4014c1114e4002208017330b17688036d0efcc00066a0f80000801f2100048022fa0019e082655b000b7480068dff28002e08003370068c4806eaf38e00070296280001e080972b001f5c804e080146f08ffe881ac70f150019c08005cb12aea8807a080042531efc4803c05f3cc005a,
  0x1bdcc007e450998000a080730300963c80020f96400052026eec00500805fc5000cd4801e08002ef0d1e40801e20951c00121247e00028080151f006e10805c9986d8001c148fe0001aa3ee84001012e4b4003006e5440002080013704ed58804e08002cf06ce7480100562bc0416081a3d1000e8084d44e2d9800ea655d84005a19a8d00054080187700b008801839407800280806fe30111788006080266f0084b480429958380012084663d00015c8044cd918c005e7e6330001e080062f015b7c801a3df5400028080540d0011d0801e05067c000e081285d002458801ea84ab400466d9bf00018080017b08001af013c21003e0800ffd10438480461306c8003c886620002a0812a51000144801208d3d800260801e070008cc8016030cf000361c1dcc0072080049d0292e08002b5cad4000a,
  0x10200c0194080210d0024dc807e08023ad021f98810808049b5000f388058080016f53a97880ba08367f10002dc809008305510000cc803808023f9018ff4804608005ab031a58804208000a312102c8006081ee17000e88800c06d71000242309e80036030ce400c6080074b02b6b0807208047dd000f248266080122b0ed400819e03642400a8a3b9ac001c09dbb4002c080007f01c4ec802e08007ed19d568805008046df003058800408006d300d6e0802a080457f0052ec800e08eacfd000010804c01cc9800cc01d7c0000e168d5400240807e9b003b84801e0206e000521bdf8c0036080015106f2d080f008000b5021c908030082308f00021080ce045adc004803ed64030a028590001408041bf00c218852c0803ae5001830802a3d3c8c002c0800e090539b4800606fd58004007e9a800840802077045150806806058000546edd88002e08142190000fc8014,
  0xce12dc000808009c7002d2c808808034d3003bac802c0803229001b8c800c08003a100908c803a080001d1728008038b2ac90006608b957f00001480782b064c003c100000b797f84802a0332c8000c022730007826a400000a13b1ec00ba0d0098003e7fb95c002817ac0c008001a19400360800b7b002d40801e1202a40012080059f00326080acc369a8000808009ef0041d8801e97f984001201c688003071673800100800463009cd8801a0803bad006a54804808001910209d480fc081b17900032c804608001b1030f90803008003a1080052f009ff1035085c0f000c05f84f001ec080658f0129e8803014e378002a080033db3bf4c803003742c0094b8ef0c001805f4cc000e08003e50063508054274978000c08011d10aa630801008000ad10b030801e0807d590003fc801e080bce1000d98802608001330215a4805e081421f0027908102,
  0x5fffe8007405ef10001c080314b016de880140800c890bfab0801e08095ad0007248072080158f01fa30802a0866ee70000c4803609158bf000010800c486868004e041ffc00280802d1d01a66480a235cc58000e0800b5760ec8c800a0800b110691088050080020b03c448804208b9f0300001480ae080363100107887b004fce8004805ae080042d22c74001e080050b002be8802208001fd027dec80260803cf101ded8801c0805117002760801860b7f0006c0802fdb01c33880420ca62c007e091368005602533c004008005c90937148030d32474005a08000a36653e880a808023b10145c880620801cc9130bc480060801ee3033d188010080b867000168800c080033b7549808062a10f5400525daff8001a01f0dc000409e199300000c802a080011501207882ac080457d007f5081085689e004927723a40026085d203000050802a080070900a6b48094080018503e01c8018,
  0x800f6720e320837a0c0a80700000480360800db756050080160a383f300000c803001bc3c003008000bf3dac34801e08001010205f880fe0801fa500cfec800a01e76800060db09c001208070bb0160c8800608007d3014a84802c08003fb1d43dc8006045d180054084ae0d00008080f4080011b0e9e3881700501b800468d9564007a025df80066080010d05dc1c8004137bec0074035774000408002f91382648006080279d008ec880141eddc0001c0899f010000188008081073f0004d880a00800b472f794881ee90dc84002401f4b40082080024103aa708336080008b087d1482940266dc00800800223787e7c801c080092304d0c4801a081fc150000d0807208002ab08005930096d5400c2358ac0022089292f0000308044586c48001c08000530dfc50800208200c003408006fb0c15e4803c0800d1f0f1bfc800602e860002c08015cd0045e8808a080045d07679c80a2080a0330004f080dc,
  0x8001eb021480802c08006f196f6388064080011508001371a03a1001e44219400260ac188700000880e802a2280092bc53cc0004081bd7b00009c804e0801f7b0204c0814c080260b01ed28800a049efc002608016ed09ca488010080321d03cfd88014080003b080042d1477010004081439f0000d8806c02b3e0006220612c002405d31c077a0803217015e20805408004a90055d8804e812cd4002801d7cc009e07f630000a080c06d00093c800c080327708f0ac8012080152500630080060200ac00781d9c1c001806588c00420218100038080e3750024e08048416b70002e0268bc00b01ba3e4002e0800119237dc8800c08002f90172e0801208b139500003c80660207f00098202c00003a08027b3000c3c805ab1f258007408029e3004f70801608004810dee0480080800c9d2288a4808825d00400120802861092e80806cbf5338002c1554d00478,
  0xba14000284897b0002a080120d0275048036040710007808002330066c0808408494c9000168800c0800eb13789608012051edc002a0832b7f0005e8802006da180028356988001e1bd254000608002770a2f30802c08007e10026f8804661350c007e0819c550000f0809e078e0c001e03f1e800100803119003d388078080008b3779e880680808f45000638802e3810b400f8080483d0044ec800a08000293f5ec88026080064106cd5480164ea8c0009808004bd01e430801031c590003201d16401bc054f2c02e8080edd70048a4807e0a6815100000880c608a58410000c4800a7ffe78006c08004cd113190800c01daa800060801bd701dae48048080068508f4e481ce23cb8001860800d210b9d9c8020d39a0c0022120e1000320814707002584802a0800161080031301b009001215263c00160812bed000528803e9c302c006408002810493748012,
  0x55bd58002a08674d700007c803001a32c00600803b2d00bf14800408000fb2f1cfc802a0801d4b0e51b8813e080031306f8ac801e0bbf5000c607353c001808002bd4e95ac801a054a60001201e634002a0803d0d00174880180824c3b000308806408000e5049e90815c08686030000488254050cb00118030360004a28316c0034068c94009e295aa8002e15b2d4000e082d7070005b0801c08014e300a0c88002080541900ac6480ac0800b7b01e66c813456dfac0238c326ac00200895dc00b41ea91c002a0808b0d000698807c080043f01eed0800c08058030008e8800e0801d69040a8480d0081dc4b00009c800850b78400224d5e78004a0965440042081d9000240804d33014cf88034041ca000d257c3b4002008074fb00029c8022080008b0db9a880e0884248020808004632784a880d409878004380f155000a8,
  0x25814004018c714001a757ba0000a08013eb001be4804409bdf4004c08078d900066c8008080115f002624803009867e7000014801e020e40005810dc10001401b66801da0279640102080804b00b630837e6c739c040c0803cf101ad9c801e080036d67f0208044081ee57000308802213b204001e080564d0004c8800608006653a4c7c800e14b3f00006042f74001603784800540803a31023c70804e081cfa30013a4801e08001b1c3c7c8803e0f397c011491af140028080329905150480540800cbb004bcc80500807a1100136480641eb994007e02c8f8004a95ea8c00ba080008b15685080400801faf000bd0800e0b560c0010080092b00540c80360802291001ae8803604dcdc0254082183f000344854004d104001c101364003c2e962c002a08014331096b080060f2de400600944ac001aa70530000c,
  0x132d4800241290b000d60800ae5001adc804e0800aa9003d68805a095ed400020805b870042d0800c0800e9b00c8688018607768007e342afc01e608000f1331c6082383b7ff000d40d6f88004e08070c7001594802e0800a61029a30801e01cc2c000e080024b0861588040027288002072fc9800dc32748001403ad600014e080249b000f548032080033d13f700802e081c2a30011648006116fe800622562d40070080521f0003fc800c0814e090005c4801a080078d058268802408005f30039e08010114cc00020080045d01d800800a03ee14000c081908b00048c80bc2af5840012a9a6c80094080146f004ad081c40808963000848804608010a500b34c854e47ba600006a6cdbc005808000611c0284806e0800313080036d01c2e9004608356c30000cc808a043008006c0391b000203c5f5000040355c80012083d3450003e48008,
  0x87d78c00120805f47000ab880820800ddb01b5c480c2080023b0e6db083f0080033b0328708016c5c2d40008d616a4005208688910001b08008080025100b4a0802a0802f2900f7ac802e03eeb00048080e25b002ee080121ac1e4003208016b50018b881440a993002460fea440018023b1c00520835eeb0000f08026772b3400282406fc000e080be07000c28801c080002f080006b992641004e2d249c004208000bfd903e080720811f39000aec81440a508b300000c82dc31f644009c2aeacc0048080002506294c80440829e75000adc80040800089080026911957500560801073215bd8800c08021a1000d608016050a24006209b621b000010813608072b300072c81a4dbf03c006e08c63d7000020805801d1f000ae080567500045c800e174188004208205ed00084480b40806cc7012fbc8006080022d3c9ec0803602453c000a297cc0001a0800c0b06449c8022080195112d9388008,
  0xe290801a601b7240004024bdc003208001070140908022d31a2400060801ac9001740800e370acc001e2aa86800a29ff31c002808003735a25bc804e0c718802ac078a2000080a57300054afe0c8000a080004f1b35c4805a1b066002b8432e7003680800167080026502b721001208002930243c4801814b7e400960466a0004215a6e4001e0803565000460800c0758d8000c0805c7d002db0802408111b3002918805a080a0bd00535c803ca8f9440064474d5c00180800fd900a0bc8024082a8390007bc801208005d5005a488042080038b34baa4801a7f7ba0008a081a1d1001bc4800a08019ab02392880380803b89000878807c0e24700014b619e8000c080279d051590801c0cc8b8001a080043f01a8e4804e1499a8002408000971fe20080fc0801327025aa8801c08006853fb1308020858ef0004008001cd08003f1032011001a,
  0xd7d5400120829203000c60802408aac770000488002082d7bb00026c803a08000c10f83a0802a08073df001554803e081f0930001d0810277287402ee0800dc73ff6b083360801d9f03953c811a41ab50007e080018d080052f0203150046080271708d7988002adbc840016080016101cff880720e1c3c004202acf000126c5784002608004fd02cec0801c08005772e888880062f50a4001e07f740000e3073dc002e02317800124ae01400300802e6f000a1480a8068214000608003fb1fa448800608000e3a91fdc803e08043eb013220803a0576840032545b7800160a377c0050080a6bb000b8483820800397009b2880fe080058f01e07c80420803c8500593880400802f7500b028801808021c10721088018045168008c05af4000be0800cb900132c80aa0a6e6e70000108012080041b004c7c809408149db000abc80023b4ca000a2080008b04043c81ce08310b10001c0807c,
  0x8007c9062cbc800608003f108005110068b10016080055d30138c802419527c00060800097080017b2cda5100420800ffd001be4800e08039a70026f08018080189b0c7ca080063420d4002e188058002608219a70001e480665947a0001c08017e1026d48801a04e1540024087d0c009004be14006c080038b0847ac8006080cbc3000f6880c008000c508001af037079005408007db158180804609adac0062a15d30000a08006f1004824852a361af804a2080038f00a4c480080804c8d002ccc802a08004a30114e08034081aa8f000d38800201a74400242ba62400042702dc002408024190ef934802008019790009bc803c080ec51000f44800a7a13f0001a0c431c00602e8f64003c080119b0651c4804c084072f0003fc8020080069d007aa4803c05fb240064080d481000144800c3ee80c005a080040908006ad00420100e675e6fc00100801e71000834809604bbb8006c0800edb39e0108006,
  0x8001fd080030101e649023a06696c0006080a2d7003fd8806e0803055002a8c802834017c003806cd9c0012292e28002a181c4c00467345f8031a080af9900070c8040106d7c0030080436903f96c8002252b300030080491f004b50800c0800d030019a8806008024d7008338802e03f3fc0008080143b1e2564834608143c30007808212080047f0041b4803c08000170a067c80b4080f18d004b64800408012230d635c801e0800e4b005658804213d5bc002a04f3e0001a088fc99000094802a0800137a330b8804e022304001648c6f0001e08001af08003e5010915000c0805e31017c4c802002d96400460933997000030800654e124005c0c6b871000004800c02d824001e0809e470028d8806408009a3757710804a080052903769c82f80800a9300eb44811403605405c4080018d105cfc802c080484700088c801808003591518d4807c08003b9049a94805a08009350ebab8802608006fd06557c8090,
  0x8022db001ae080220806e7500287480140eaa3400780803071006404803007d7dc000a0210f00002085eab30001fc80120668f80030177988004008003970478f8806004b348011a581c64004232e710007a0800611015374802a081a5df001f8881de0842f9d0001a484e21f2a48000c8274b0002a0801c4500e554800408008db012b64800e0801aff001c28806621170c0054d367cc007001c1c400087d505400600f34cc0010080e401004b3c807207d3d0003804d12000ae08068e1004474803a6afbf0000608006f705e0bc80140809b1d0001ac8028080f03500330c80180807187012054802608008230232d0802abd692c001c080007f24bf94806608d14c7000048803c0800779042d80802427b7180014147dd0000a096e1c004a63b88800dc0bbb9000eccfdd7800dc08017f50012608276358c140126,
  0x2bfb24000808006ad00f56c805223c148008008008bf02eaf8803408027af0005a080540ba0a8001a0806f8f00c79c801e0800f950078c8801c08104bf000210801e081714f00153c810a0244c00276a1503403a20802b31013bb08054a43068000a06954c000c0801df9010e3c800c080af4f00096c800c70ef6c007e08000df0ef1f080800815aed000290803608009070a76b4820408031ff00255480a019581c0086d1d410001203e0e4000a08003130083b8801e0816add0004ec8018080ca0900054c80180818d450000cc800c0803b5300ddf480620647e000462f9b2c006008c1393000024804a080102b327dc0802807cd10005c080221b0016a880ac080033776aee080fc08006551b610885400805111002928802c0806f0d000350800a593334002032fc9c00220dfcf80032080012501f2c4800a9dc980002c080b17f0001488028066d38003808051890241488084,
  0x84bce5000084811c46333c003408c43c002408000bf0d94f4805408005c90194f480ae01fff80032082bd0500011c86d20800c25006340801803c5b0002408002c569fe98801c0a2bd000080800223219800800c0f9458001202f6d4001c0800377080041b006ce5002a9708d8002a08276bf0008f48038b54c5400420801aa7013d50802815d4a000720cf984002408014a100336c8042035250009e52723c001e067bc80028020bf8002c2639b000300d72d0002205586c007e0e1e10000e080e1c100142c801c08018eb025bcc805a0800c07008b9880f21b81bc024c080024b889e3481ce080f8cb0003b0829a0fcd3c000c0d049c003a08070510013b080120801d99013b2481fe080214902f610803808078d3005440800608018c1000b54802808050470004ec80363624d80044080060d004d90800a080ba79000e04800c08024790085bc8024,
  0x800d0300c138802c05c2d00022d48ecc007e394290000608019970052ec800e080008b98fd5880f0168c2802801356a800a40443800030080097100bae08078083bebd0005f0805e08016c312e7e48036ce6f28007e0800617826134800e08217f90004d08004244728009c0801df5001470802a0800b47006e64802a08018df085b48803c0804337013e3080480803a4b000c00814602920c02200800053080006702fcdd006e0655e8006a080010d0800425030a5d00200803e33002f2c803c07778c00700800e8f00a704807237ea08007a080167513872482c4080944b006afc8180080055d7b268c80107f3bfc006009143400360294c00038c62d100114085370b0002088004084868300012080860801d5300f54480420800b57041450801c0801e25010c68801208038330686dc802a0805f3300252080140801dd70059c8802e40debc00542a9b34003e08889a30000e880220800e5707647c81e0,
  0x801d5d0245e4803c08000d30ac22c802e080000b220800800e38382400100e68a40012a62420001405c0c800a8049318007c361830003c030198002c081ac990009e080040704e800081eb7980076080003b322bb4804a16f2f8002808001afc716e8802a2819ac00081def5400460835e8b000288804403430000dc080812f0009d881f40298600172080059900533480ea072d380288080357d0095b881e60803e0f0501e48032025c58000601bd54001e0802beb02c3e08022ba5ae400068544f00044081302700023880344501e0008602a0c4004682a1d800960a903ef00000c80680805cd1000e84803c08024df01d4648030022f9c0012080b6e30002508040085877b000090801e0803d1b000714800c522e04004a156fc80036687a2401d40818c490006a4819808026810009d481140800509003434800a,
  0xaa35a4002ca45264020a06c568004002c3e8003839bed8001e6e3954006408071db0167348080080c013000a3480460801e9511a708806c1e6db000029858f400520801fff0015a8800e068794003c01a83c000c15895c00360265d0002808005db1c5f0080ae0809e870025748024073b3c01d402d05403b408014bd048b3481bc1bc30c006cae17dc01b602337000500800ffd005c30801808013d90fbec080720801d7b009454801e8943a0002a080d0ab00503c800c081b90d00011c808a188da000040808f690013f880120800d2d03fe3480380373b4001e0639f80024050c00004201cb74001c082999900006c80c208021850032c0801c080064d3496f885c00938a8002e08036f70005ac803e080044f004010801e0803167070c24803a08006bb402d80801a081ef25000134801c0805f770002f48128080769f0059b48078,
  0x8020b90017ac801e080f529004fb080ae080049d19460480b01764ac000c0e9c5400c6080546b00091080044084c800240b9be000c6021fe401087dd1a40198080057700b8ec80c601af28014c05ab9000341218d800440800125056e0080360c98840042080566b0007308012080580d0004648070080047f0fe4fc80622678a8008e2f961c00b6080abdd0005c0801e09f5bc03f408027a700314480240802b690adafc80260802e0d0047f8803c08023a7003f10802204d85c01040afb94004e795b08003c0801763001450810c3daf280002080cd8100355c804003d614009e84977800a208012c1164bfc80ae3cb8a800406824e8009e08005ad036cf4807c01e93c00ce08004550cf058800a3ac4c400320801039568010800a0800a8502fd3c804e0812ff50000c0801808000e95006d0815c060d3802420801a6b00c61c8280,
  0x802d43000e14803c08e7a400460d5270001408be3d5000058805203fb4c005a0857bb90000f08020085c8030000d0802a08019b506455c800608005cb2b0430806408000d3080015b02adc901f40821c2b000a00828e3099d4013ec8fe58003c080146b0bac50800a081763b00009c80020809215001778801c3352e00060a11d20000c0810999001d8881260802a4f00251480c80e0e9c0040935214002408007091fb984800e08045f7002368800408009f570c80080486b901000e09efb90007808011fb22b940804008018350039c0808a13b744005a0324d801ca2bd3cc000608036b900267880304b56980198d30798018415744000b0dc07e000f69e924c00720316900064080585d0179888062086d0090000f4807008d848500002480080802a8b000fd4801e02bce8026e082dcb50000e4804e252a20003008002577b6d80803010b360002a,
  0x104e640018080ded100065c8004562b54007808152470008948026080e84b00093880d001c668020c080008310db3082ee0f3f2c01b0a7b954018c08187af0001cc801242c748003c08001cf00bde08084080094d016558801c0867fd3000060803cd5841800142a6b0000165dbb14001e49db080084080042d01b450805a22575c007e080044569a7a08002086982300006480120893a80064081ca21000090801e080e14300129c803e26162800528b830c003c0b4144003004c1940012087198005c0800e2701df60813002e980021808001d300b3b08016a1d864001a3e50f0003c0800ed1025798800a0803d6f008d9c800608031a90011e8801e04a46c001e080d6000140bca280036034c84011201e6d8036c087e43f000030800e080115900947c81a2342330011c080004f080041b0b1e9900580800371080052700cb29001a,
  0x171e88068c0800c0b0f51e080765eeb0400d208073bd00c1b0800c4865e8001e092a54002a0802c2f099a38805a080060706f09c8006029208001408003a90c95808010080295d00c36080181000013a02930803c080024b016818803e09426400480271cc00280802ac500b8a4806c71b614000c08013df00bf9480140860d870002248010085537300009c802c080049300450480421804580046080134900c69c804808a3db700003c80141d29b4003408076b5006804801e0811f8900042080200831fed00022080a00812ec9000ea080bc391a380076347664009e08041bd005240814208001a508001f301019500989b587403340800c3113e72c82b208040df0018c08020023a80000a11d504001e083008f0001b080600806dcf00b8b080080804e79007a60800a0644dc001e084dd59000090803808023331045608012080060d00589c800c08febb100004c80061376a8001807a7980096,
  0x8173ff00118c8036080094302135880460800125080019104d94d001a08008e9bdc088802e2c2dc4000c073ee400ce0800bcf001ac881e03de4b800e2083cc3b00054c80240ce8ec00a802819401b25c819800161b173400329f777800123b3e640052080082372a770800608005ad20f9f4802a0800d0f2f5830805a0802197001854814608097b10068f080de080007f080009506618501540809e53000474804e10209004b208045c700035c808e3512700030080036d2449b0800c080005308000b305965900080800fa306de98801e0836eff00017c802267be8800420800397009204800c08022b70024b480c60713400014080b2490002a8804e081378d0011d480a60800f5302e530800805a9a0000a07dfc4000c16578c00360822cd90006a880321436b40046080349d008088800e06c0bc003c0a5584001e081aa110020c8806408000ef013080806e080426100267481d4058e1c0022,
  0xba4d4002601c4a800662141b401ea08232a5000e5881ce080086901ee1c8140080130700182c816c080258d00d1048020080049315d18c800a0589800050080017f77b960808208312e90001a4805a1ebce80086080bdbb000f348022458fe8006e0b43a40028047b8c00200801bd100222482dcd53ed4001201aef00028080017b69b040804408032cf0034188010107bc8006e08005990227b4802e080892300906080122671d4001808078d300e7fc809c080015b01b1a4821808177c700034c835a0801b651b6b5080f008006b9005ed08024274dc800160803feb00e0c4801e019aa0001e02b50c0026556a780022c165e4000c080017b00978c80680800c310696d480105631540032080ca39000548804002f4a800180802beb03e92880240832909000450802a1fe99c002a08029a7034068804808011ab00253880609963a801f4049b100216,
  0x80142f002f58801e100002508000612e8ead002c0800565004a6c80dc058e9c003208149d50017c8808841e6c802b409a36002d0080102100454082c808001750790b081500809b1d005af080187d8c20002c0f90f8006408000890800373028a41000208002ab5930bc801e08000b506c200806608091bd00136c800a23e8600024053cb8001408019b101a570804c040548002408006830156308008080018501ef4080060800425053efc8022033a50002a294564003c08008f503eea480360800511105cd8802c147ce001962efd940042083cad90000f080b60803637079714813208022ed0bede082280802813000910819e02c8b40010080028708004810099fd000c08080c900159c800616c890006608169ff00030c800c2fa57c005c3bca14007c081b86500051c804201aaa8000806f548008e05271c01d6080041904b92080042ba208002c0800607010dc0802a11df4c001c,
  0x2b4f000184d9660002e080271900c18c80260800c3104ac98801002c328001a4c45e40058039f2400200800f070032d48022080345503b31081762e7074002e08012b9008508805c08003c79c80b0841e08004070e47a48096dae638005408001a3008d6080480807f1900c3f0801ebb7c7c01080805f5d00053481f208002410235208150080033b00810080140a85ba7000008800601c57c003021c73c0006080028d00c0a080640eaf48001e080155f05d6b4800e083d4c9000040800c230138002806460800324237ac004208003130064f080a22988ac001202de380156118b5c048408001e701457480540807207001074801a08013c3002428800c01a860005e0f0b64002c0336a40010134b44001804394400b008028610088fc80cc055f7c0064131ea400060b39d0004408055e70037188006593e8400ca,
  0x8003fd0154088038921c5800100800347006c4880fcbef020044408011d70c5a78806c08009fd02c5808008080014b65d650801c080094f043908801a0d43a4001801d044003c08025130080b4801e08002870292a080461c6f440032080092b0036708118311700005c080174104ff8880e4080364f00a180803c156e08002a080004f08001b719058d010e08008bd00476880f403aef000920e8bd400365ee2e00004080007f03bbf880060806caf0002dc80240807d390086c4802a155850005c080008905238880a80a24cad000008812a080002f265d7c822408002a10223648016080f7910001e080903c7680000801b8b0003a6ad2a4004e85cc20000e16feec002e0800db7404aa8811a080224b00533483500555d400de080143b10c138801e061e040018245084007c0800683023e8c801e080047f06fe88800c08c460000e08091c100254c802808010bb00366c8032,
  0x469e54005a0800a570193e08054aced6801c8080026b1d740880800803eff00a268800c08026c908b2d08004104fb8005650ca74001e08048550005e0805e080125303acbc80d2030e4000540373f8033c132360036e01d96c000608ac8c1000068801808003f101017880720809a250001fc801c134124000c14c49c00060492a8007a081560500274c805e043cf800320800a61002054810008006ad01098c8048bec2cc006009351e500000c80681c78640024080024121863c805408055fd01bd9c802a372eb0004e117d2401f003527404322b4550010272018c000208058f100344880423cd1140022080014b1979a080b00567400034080753d012f4880320826a5f00008c8012a4eb70000c08193e10001b880b808145c700013880265075d4002a0800b651c09d8804c080001d080006743d731015608025cf001d648062080629f000aa0801c,
  0x1ca1000060802507001c74806e08018fd0032d8809c0eeb10005a09c4aa1000014812c26276c057653c7e800460a8232f00000c801a048958004ca93260002a0800133437f1c80126ab558000204627400284e183c0020080016102593c804cd13b5c00080800dd31d6a5c803408009eb0032648012131520003801f250002e021b4c007a0804207002920806c61c1c8003ad530fc003c092e56d00000c8002434108000a0817ff9000ec480485661b4013e022c68011c080125f1726c0803a08003b9080082700426d005601fbe000220801ead161c34818ed7f8c0029202715c02a8083edb300012480ca0800233990e588002043934004608012290f94688014080142f23900080520269ac006208001910dd5d880060800c419f3a3c800a0804e3d003888804808004eb007ff8804408065ff000560800608059450244348024080178d119b1c807c,
  0x805461012b3c80160800191270cf080120800107025824803002a0e4003c08000c10247d4801e97c818002c080058100de4080102df96000a4034bf800220806c2b008c04802403ad1c008c083dda500004c80a0080085900347480080800b6500d7e4803007777c002208002c5005c4080060999e400329069100040080052f027a50803808a46210000a080220813a6900051c802c08009f503d49c8052080c731001860819a0801d95000dac80341fff5c002008000c12ce504804c0c303c004a1e2b5800cc08006d30144808124080011b331ff8836619d9940294046cbc00840a85af700000c801e0800043080009732f101000208001913786148004080024109e5bc808409b514004808001df080059f009dd500140800be901a08480a80930f4b000014800c08b79550000ac802808677450000248032074d6800a22e2404003608083290041388004023160014c8b7c6800783ec4680004,
  0x8844c000c1b594c000e09b8180010080089f023928807408000ad08000d38dc8e1004e080a475001564800a08021af078570806802cb6000760805eb7000dd4803e080260500ce98801601e114009c0827b45000834803009ac74002aac4220000e08008515a51dc81080803497001f4c8016082cca5000078800c06dcb0006c0800b1b312888811608003cb0084ec802811f4fc07940c9a4a10000048046044aa80024180001d453ba080140807c37000628803a031734006208000e9080021d010cc1003cb39278000c08046d30004d080340802eeb01897880180802e2d00dd88802048bcc8003c08004ff013f608066080f79d0029ec80c402391c00060800dfd08fa008026080135d02c324800a08001a508002ef0269a1001e179fc4000208008c32ea020806a08001610c948c802a081016b0001f8801e080121f0d6b6c800c2c0ab4009c080025f0099fc816a080132d2af1b88070070ab805d833fab80066,
  0x8005e7034af4803008001b7080045d00b1e5005a08067130010e080540b9bc800060efb8c00480801a23000f9c807a349178006a04cfa400a22dd7d000020800017794df48024080e4470002bc8018082607d000344802e0800301d644a8802c452c6003ee08007c9058e6c819a0800d810016d082d414aa080044080585b0006a08148bbb390000e0873e2f00002c80062e2908001608057d1000684802412a374003c080092f1e755480361513b000141517f8005808000a7099138800e1c86ec0042080028309026880a20807b7700086c801e2c0e28006a080134526f3c480240806f8f00b1b48060080295d05dffc80a408154f100173c801c52d0ac02420809a1b000848857c10a3c0000408027b30ad448803e08002e708a4e480720229b8007e2e0b4400160382500008080276b0008208034055158001208002511abecc801272c69000b008039b30013d0803a,
  0x800fe9015bb4803608046df002570805231857c002c06c2540046080972b001698800c08023dd1277d08014679b98005e1a24ac00600fb4b40012080008b05df78804a0f7ebc0136087c7690000d8816a085356d0001fc801808093a700abd480fc0800fbb5af9c4816c0800e2737bf2481ee02bc58026e080008bc45edc8018039bc4001806564c000c2529fc002608068bd0100a8802408013df008ad080420800a6102f8b480820800065080079f03ed790014071f20000a0804ce101764c80a401c5c400ee08a2b8f000048806e0800137039e84820402a5ec00220800f6b02c7c0800631989c00c00800cf100db9c804e080006b1e95b8801a0801381025d548028082825b0003b4804e08434dd000048801e099120d00000c807e080031d554f4082960800287080028d0238ad001608058d302b008802605693c005408198bf0005cc80b413ea64008a76e8380006086715f000044802408067190023248058,
  0x844b5500008c80120ab1f000a008343a900027080020c5ecc01b6080384b0270808016053cdc00260887f8005206381c00c62f22d80006080034708008ef0058bd0072080092b041808805a080015d05ddec812e7b9058008a080021d04a1a4819c3af67402de03763000b20800e17007d34803c638c1c008006868c005a08026dd009ec080340800043080015d052f99008c08018430016c08064080d0ab0003188050116038001208059b3001504801c139f8c006e4f32a000045477880048178e18007e080037305d534803e047e10001008329cb000150804808621950001e08026080c72d000b14809a9c29a0001e080150500a65c80920f4780011e080098f00339c80b00466cc003601d64803a20805273000304812a08013f900372080200801a050228a080c4080028d03be98802a081888d00110482f4030234000e08000973d3840801e080ebdf00538c8024,
  0x2835800520a74e400720cdd10002a498a2c0054080629b00039c80720800d8b002250808608018fd004144806601c8f800ae0814a970010dc8046080025902e890809624ff3c013208000e53f1f8083301eb9a0002c0faad8005e16500c000e0800d69009670802e097b24300000c801808087cb0090cc800c080025f06dfbc801e034a10006c03ff7803fc0816595002c40810a0812e40006080eb6f0007a0801213319c003c0803e57001c0480304cf964002a0a5c10002898898000380802653004910800a04350c005601df5000220600b4009208038d700e758818004d16802140576c0006e080085302d5b4801853bc94000a0801fd317baa08086cf7bac008e080128f024d38810818000075ccc28803808007f70c3fc88004126a50003615d7640002080098f001b808016055a0400140b2fdc006c,
  0x80302305a3fc812e0a3c6000287e24f0003c08002ab01af28802a080050911028c808a6d1c10000c0837e3b000468801408037f101c190807caf9db8000c08024dd089ee0801e0818eb7000ec4800c08000e313854c800608429f70002408048022a10000e0805e49000a0c804e1292f8001c01be40008c0d87e8002a02228c000c0f0a6c009c0802b5503974c8214080026b039f9c84a608000e352e410806c5ab9780018080561502c968806a08004fd158d6c80208c2b7c003a0800043080008327a3810014385388002a08097f70003dc803008005170a733c817a081d5670001d0806a0de4440006080045502e1d08018080360501abe08006080ba7f00021c8032080076102fb708018081219f000b0080040810097000c78801808075eb000408804234f0d4001408004270d3aec8072,
]

theorem S0 : RSFrame.seg 52065031000000 52065031997314 0x410400000110500114000114100000414410014410104104000000110004010004104000504104100004554550445404455154514105504415514551555514514154515514515555514555515514515554544554555514155555550515514515554555555514554554515515555555515555515555555554515555515554554555554555555555555555515554555555555555554555515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555515555555555555515555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555554555555555515554555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555554555554555555555555555555555555555555555555555555554555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065030991808 0x0 D0 7638 = true := by decide +kernel

theorem F : RSFrame.finOK 52065031000000 52065032000000 52065031997314 0x410400000110500114000114100000414410014410104104000000110004010004104000504104100004554550445404455154514105504415514551555514514154515514515555514555515514515554544554555514155555550515514515554555555514554554515515555555515555515555555554515555515554554555554555555555555555515554555555555555554555515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555515555555555555515555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555554555555555515554555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555554555554555555555555555555555555555555555555555555554555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065031 * 1000000 ≤ n → n < 52065032 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065031000000 52065030991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065031 <= b) (hhi : b < 52065032) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065031 52065032 RSData.cov b hb hlo hhi
