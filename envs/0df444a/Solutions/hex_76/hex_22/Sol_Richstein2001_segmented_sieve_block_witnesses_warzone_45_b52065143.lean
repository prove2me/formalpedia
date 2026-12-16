-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065143
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:32:15.071061+00:00
-- url     : https://prove2.me/submissions/5013784f-4966-4312-8c59-cdb8f8005b1d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065143. Every even n in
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
  0x8028030008ec807c08001850b036482e808004491402a4818c2ce08c007408009d907db4c80580df92c000202e918006c080149f2aeb108042080166922d77c8022358ed800324851140010080d12f0002f48018080060700e25c8030080044f00d67480200829ed50000d48070358e8401760fa448057a88467c00480320ac00381ab08400180803e4100128c801e0803635001f88807808023530019e881c80801709112e3880368c7c7c008e080064d00a860800e10c94c004008003fb79d3f4800c0941d0300000c804e01deb000126eb7ac006634c6e0003808000f1080026b0316910046080aca900024c80202d06a4001c0815a510001d480a205d6d8002a30597c0008722554004085422c001e443f88001808a3d9b0000188032402f74002e0800287058c68809c052620000236f7dc0010080074524e45480200801f01002ddc9622,
  0x80972500582c800e0800be1002de88048058c780022080908b0002c481802be6e400cc0800c11034f7480120d5048009e08017330026a481720800061060be8809c04daf0000e2192cc000c080101f0168dc803a0a4838002001c1d80136080017f07317c802a080044f01edc880780802d4d097b78829608303c006a0b26380008080838f00113880064880e4002810146c0086080371b0004a08084080085d21dec8801816f568006c08003c78545f084420c057c002a0808d5b00145880ce98740c001c0b87ac003e0949580016699d5c007a0f6988007808047c3005eb8807202eafc000a08003fd2ca8a08024557b68001208792830000cc801e091ba1500001880c605e074014060efb4014e03b490004a23cf0c00b4021f1400520815c8b000c30804a080059900e0fc805408063050007fc8022080015102f6d080b6,
  0x803f65000678803c1ab6b0001847d3c00096056c6400200800b4724f5a4800ad8a2c0001e4ca61c0014080016101195480042a564c00380800313058c3c80220ab6600024080062b002aa8803608b914022408027af0e564c82b851a28c00460801505000b58802408001af0626a08038cd19f0007c50f5f8001a0801a2f00422c803c6ea35c00160881a27000060801e081075d0008dc802a086730001a08cb0bf000064803a0843d210001f8800603594c004203e50800de29b434002601c7500022302d6c004a080b5ff0059c8805a08006b9018e4481ba0800b1b015450801210dbec002c080b8bd002a2c833c0412e4000a1e78780032091ce40040081270100471c801208000350e64c08042087d94b0000248054112b24019a08007cd011ae0821c080091d0037d88150080160f04725880160a2c240048081bbd7000a5c800c,
  0xa6f4400062cf598001808002a10358c8806208f0f8500001480185a2894004c165fe4003008462a100006c803c0a362c003c0428340098080006d039a1c803a08004c705887880540845c43000090827e086434022608001250169688020601178001c1a80b0001808867cd0000c0804a080060d00a094829808d6540128080c7bb0005cc802e09b4f0004408016a910e3c88078080793f0001e88006081631b00056c801002fa840054080166d003d74800c0305ac007208003ad0320b880bc02d290001208320e900008c801c0803e2f000ccc805a0bc280000c0802fd1006b588018080082300ea4880621eceb400d80800a9f047a14805208006c5081ba08036080006108000e305e1ad01143fedb40086080205f0f128080882b11f00200080092b004550801e0804c3301550c857608047b101f4c8803c08001f310d330801216ddf400640801ce1027624807402d0a4000a,
  0x2cc66c004e0800883018ec8805a08388ed00005c81240800fa70026ac8048087dd9500006c80120811179000168803e26fd5c006c08006ad00f9c48040058b5400f834df540016080059302fc28801e8c010c020c640f240036040fa8000c080428301ab70800a122ed40054080238300156c81b208069a3001cd0803a080095f1ec684811c1a092c0010080006b15956481e8285b840046031098004a085f91b000044806a049fe0004a8ab74c00760800133171060801808012c101a0708050080116f1945d0801c2937480002080060703cc8c80760800e8f0f3a3880c690432c023c0842c710003dc810e1b84680064a39d40009e08022e1016d1480940d2e1c0048da5b9c00861d8cc0020e04518c014402150400380809e3b00562c812c052abc0012030310000c080486b001fb8807608005a7007944801493884c00b8,
  0x80204700612082fa08005cf00a3d4800e0803b9f000590807646566c00980800c41077dec8022d8b1f0002a0800517004f74800e59f7800060080022da783c0801208504bb000304807c7bee44001e7d8e48004208017ff0334a480a4051a3c011e04de2002d204b6a400160800c730075f080440803d7b001d38805208080cb014bbc8074080179b0479e480ea081e6710017d8816e48859c000c080102b016bac802a0c34a0000a03b3c4017008236a700071c801c0498fc00180830cc500009c804e0800a3997bfa8803e08002410800761008fed00461150e0001e0bcba40012080007f07bc00804808016b50551d0801a11daf4000408002ab01f104800c08022b7000aa4804402ec6c0184080fc730005dc80da080074f0088d8807ca691a0054808012cd0012b080100220b00012022f2c003e08a4bfd000050802206a9a4001e08063d90043b080060fb3c40050,
  0x2a558000e2cd67c001c083f9400303c15540066051af8003c55656000060818dc90002dc801e08936790000188060bdf6d8001e3aa574008a0800bf5001ea880d208249c100009c802004132c005a08001a500be30849c080872f004728804208294ef000294802c2dca0c0042879998001c52ed200020080017ba5afa0800c0214d803ea080129703a56480fa08005030284408030080065b04ef6080140aa1783000008800a081e4f30001ec803c083a6c000808da05f000014806417c1540014080194900503c803608032b300304080100804021001c2080480803b7b02c9d0802a2b5c9c001a040ee8003408003e52c4ea08020c8c3e000360602b401ec080446f0012ac821c03b90c00de08a08b5000098806407cfe0000c091e945000018801205a75c0030080010d01ea14804429a3440010080b05100351c80f809201400a6,
  0x73650003c022c38000cac3800002c038708003608fbb40006b21e10003c07f768000a08006d3015a5c803e08024a1070828808a08041590121f4834e0800a21017f18804034b288002a08006170a8444801808015c502424c801416a75c007e168b900454078d08008c0810f7b0033b080be080a6df0073a48020cc1fdc003408237f70002ac8006080017569e220807a026b9c00280e8bfc000c16dafc001203d860003c3132d8006e080970d0021ac8012080260b0228e88016d12fa4006e04e16000580804c010036f0804ab85a0c004e0750800036080022d4017ec804608016d9029808801a45f4ac005e08000a30160c8811604645c012c71db14007e2c6df800a208012fd0db70484f8a27edc001c8025b40002080417b01c588803008010a3001018800408018070c1ec0809208008f50083548082,
  0x8246a0005404bd6801760817b87000c2c80ea1e4d4802dc0802903011d80807e149eac02b608013ed001398807e02c7cc00bc0801091002074800408f5a8900005480428c74f8001408001bb025ff0801e0800e7d1b7e94801608039eb001ab8809001bc180008084c2ef000098804e080097742a61c800c30672400887100f4001a080fc9b000920805808003cb01cf50809202692c00a00802af10009cc800e19ed90002808020291019a080320c0584000a13a0e8003008040910034f88054104160000e0800b1b00d3b48022080006b0800599033001000c57cf48000805c3a80028080cc41001368817a080018d0f33cc800c08015b50021cc81e0342b1c0566080009d0800199243a91002803cba0001a082bc7f0005b4801c080020b0c426c802c1aecfc0030021944000a080101f1fccc880202f670800fa963fb40002709bb0006a0800a850d8cfc8066,
  0x6acb4002ecd64a0005c0c2ab80016170e5c00320828b2f000128800404b930003214b6cc004803049400460801271019f50802a0800b99001c2c80a208ce8a3000018800e080795d002aac80060800061082d9080eea27b9c002a063d20001e080026508004bd0102e5007e080e2c10009d8803c0802e25003cf0814012043000486ab0e000de0834865000224802808015290158dc80181ed374008402ac9c00325b2ae80016203874008424e4b4009211fda002140802303000e288470059a08005e0804c1b00a1c4801a080113900e5588006080c311000a9480300806367001304800a0805dad00fee880068b3e0c008606e5d0000608002230178dc800c08153e50000dc803a08000c14a66e88002106f1c000a0804ac3003a20805a0804a39010af4801e42dfb0006e18482c006442d07400260811bd5004280800a0801d9f19dd848066,
  0x80022d0144e48014085b9750000ec80720800935015ff88004080094900213080260817ba30026d4800c08055ed00640c806a081ad13000be8806e31c7740060cf320c050808c034043e080004708001eb0374d100746725180004080b663002340803602d504000c080480b01b6b48014083bbf1000194801208008dd0f0e50805a134fb40052080008b0377e8801a08000b302df148030080363100b41c800a143490001a080ab110003448024062ffc000408027b90065c4805608002b3020bc0801e08003fd00f58c807618b688006007075800060800329007f44801402c86c00ac0800f25009e04808c08005a701b3c4808a08001cf008a2080220800053080005907167d003c080207d0130d480fe3169280034081205b003c00803e0801537003d4c80a257824000302458a00034080cd3f000f1880625c0f5c007608000436cb808806e080176300c4f480ea0802405093188844a0809bb100b204802e2cd6180056,
  0xc720400521815d8017408057c50068408038080082101a090807885cfa0000496cbb8004402e91000dc07d2980042d1c664003e3fc2f80078081ee17000208800408742000500800d1305df80806a080d655000ec4801433377c00340800b3f0093cc800810cad400840812b8100031c803c0b618c00605e547c01e602ae00048ccab2f8001604bb0400720921d8001e08038e300357c804204f03800020d3b1400160805f65008ad8806e08a19c9000034800a046038005a08023a70029c4803208043bd00e0e081fe47035c00466870780006080020b080025707ac4d00300802a65005a2480a2cc7ba800120802065009ad480860a0377d0000088064080aceb00c9f08062081b38300125c802208229a300037880182e5468007e2f049c0018c4b6cc00ccdb7524000808006f12439ac8030028cac0010,
  0x80033b15d500800c0af758000808021c70071c88024091a367000010801258cf0c00060802e5b0043a0800c080bea9001928809628a80c003c08005773cd444800408341db00018c806e0199c0001208c4e9500003481ba0800e5902086881a408001cf030ba080140803577047728803c088f1fd000040801e08c38f300002c8012099220017a0819bb500157c8072080028100f69880a60803ad500263483fe198dc000100853125000060803e080c9eb00017c8018b64df400060898bd500002880400801c13005fe8801208000c104bc0c80320222a0006002a4a000a2021b74002ac18cf8001074c508002ab181cc005ad340a0011608196390000bc813c10ba14003208005db003d28801c0800035080016f1b05a1001a19b094002408195df00014c803001b514024008185e10003ec81600800a57045ccc809e50108802440800883003540805c080092f0fa98880160660cc0008,
  0x8034630023288008080020b00a3188018085917900012880ca0309cc00360806cf5006588807408126670025a080060801bc500349480040802717035d0c802403f80400b408005570168b480b6b63350028815892000b4034a0801a40815871002210807008001510247b0807e0800101080031d04488d030c08436c0072c620880056083ab350000ec801e11ff90001605d35400960800b6f5d7b18801e01ba44000801a7a400060803199006c40801e08041e704177c80420807f8700050080ac60ed7800200829d41000358801cb53ef0001408007e10048b882ce0801df502ac2480de08008cb258d50825808021f1017d008002060efc0022085e0390001988014080010f0add70804654dfec01a407da84023a4cd0e800aebd4a940002080166f00b948803c08001674db2b0801e083c9a7000694804e10e638000c0800223007780801008008ad2218208026080020904b59c800a,
  0x223d94004e20f37000aa0c877c001206a6a8005e0801ba70138548062080062f05478880a808005f3003818873c08007cd0245d08030b2fe30000c1942c80002587d04003a08009a304440080020800d2b0045f4805ec288c00056080016707120c800a08131710004808050080b249001a60800417f71801e00800a5700d0088014090b83b000010800602b7fc00240c3154000c0800823002b4c800c12dc1c003a17887800240816d3f0002708006080fadf00465c8024080091d001a7c8068084a3db00007c8006080016106b080800a08002ab08002f902934d00d2082db29000438807a020fec02dab7e0a0023c08003c7043298801208030a90a2bb4837819b98c00720800443007930806447dc78001e0800751019be4800e08485090000b08006080019908001a305ca8d004c080220f02583c801e08000c1080025709975140309daa900018081f3fd000120800c02c29800061d3f94005a,
  0x5ba08003a0800e7100ea9c80fc0803f7d01f07481dc0800f590ff50c825225e07000820808eff00d80c807401b7cc000a080151f015b7080480800065b3be6080cc08018b300f1f8802608004c7004b748052080074500a4b8806e06e93c00223b1cd80024092e6050000308032062bf4002877700c00b0073bf4001e0800d2d01dce0805208012cd0053dc8012080019901f6f8803c15ebe0000e080011b0b8acc800408003df029a3c80fc17235c04380801fe1132a2c809e080665b00ac1880781c99d8000408053830070e080020a46ec00461676d0017026891000120e2ff4003c081fca300008c803a084c1a100042080c8091b1002aa08008bd010e3c80180c97bc00120ad5080044080df87000460807614dbf4003208001cd080073700881100600e8370002e08001c9049c14800e08009eb1f7fd881208b75a8003408000e3021ab080b008000438851308022,
  0x4efb8005e3585fc00200800a9383845c8096cca9c0008e1620b403a20800e7d0c79e082780814899001070804003e190002a0a5ce4003c1f3a4c0098474a1c004e2957980012906d3c008885b21c0032088e6ab00004080a0d1bf80010acb4b0c00ee08126ef0005d0812e6cbca4000a080467f005be08002080010708002f501cded00520656e800440800d8b0a8490811e04d87400363977580044082b40000c08022030012c880d20b167401c8086e3fb00007c80cc08002412ffbcc801c080099b3c567c800e17c4f8000a0478a400300807eeb00105c801e5d574800260800199b6d794803608058ff0026e0806a179454000808003b30095bc802e0257a000cc080008b02f808803e1ba9cc00542404fc028ea4f57800220801421021ccc804e080332b00ceb8800c8b98f000660800ed100ba6c8026,
  0x80025178fbe0802808002a5a7ad50801208000b3043074801e032a90012e0390bc00b408014d50148fc8028594f84000e444140002e0c0abc006e08040a3016648808201d754008c0801a5100885481180802a5500297c807a08035a1004ca880060800f7f000e6c807004ed2c00a408001cf01e19480368e0a6800826d2bdc0036bae92800421d0cc40072bb18b0007808000950800139039661013408052c70003988094cbfc70028e0805a9502d5c480c0d96b0c015c0800eb7069bdc805c0822b8300011c80360b3d25f0000088042080007f03d8a4800a0814bf3001140805608012470047cc800a8d4c8000b410777800320bc87c00f40803a15000c3c804a0808bfd00489880280801a2f000b2880960800d1f004c44811a04ae9800d2036f9c000e2431d8001e08001e708006fb00a0ad001801ff9c003c080521901cd7480040949dbb00000c806e080f1fd001100800c,
  0xc5548000a080030100fcb48006080082343c308800c0801ca5005c408060080025f007380808c0804333050b488150129f38015c2dcd90004c090fa8001a1be7ec00d65c97d8000c08021b300078080360804d29006d5c808c073454004e080030100c020801008024df002dc080380803bf50008f080ee36aaac000608012710b8e78801437a240001e0891e590000a48040082a16f0000cc80380840c1900034c822c02ac84022e080decd0002a080a806f270001e0cb7b4000cc1c3a4008a08017950595388014026200000c082914d000158802401d3e000e8080107b00d6b08086081c30300065c81a20802ff50031808024081267f0000d8800e08079ab00138480700802fa503e7b4828a152eb800120809deb0007fc80ba080006508ea508048080007f03070080c008000e508f08082dc0800aa901fa3880420dbc2c005827723c0036080010f00f0a8803008001b108002f90185890014,
  0x35b038018874cfd8001003ee9800380813205000178800408000a308001e703f4e1002003b060000a080b04700684c806c11e4ac008602c908006005f0a8000a080e98f0000fc8020032d5c007c0a5830100000c800e080079d022840803603e8ac01ea08000710800119057481007a08016a900731c81b62f2a20016e8a6a7c00de0803605003368821649434400580808ee7003114804208004cd012fa8800c080795d00069080aa097cfc000aba5ce8004408000c10180a0800a645e6400240dcd940012081a7fd000ae0813410d3f800ea080220f039a2480a608000c108a408803001c4e8005c0821721000500804e08149ef0003bc803408011a1213144800c08002930c23048066080039704a028804208007550b7a5c800e0811489000188811808008a5708df881460801c2d0014b48166080081536fbd0806808093730008e08304c83ce8000e08005cf003f0480220f1d580020,
  0x20b4f801120802a25039504808a083bc6b000060812208022e1020d1c8096088cab30000d0804608003d105c0348078086237b00011480de0801d53073e4882040800f0d01b7b0800e080033b039c8c803a082784d000060802691e22c001224a750000c080013302ed38802a080003b082f84806c080a93100044c808e1eecd000380800c770736a0802e0249e4007295142001e608027b3023e8c835c0803d9700088c80220804f07015b88800208000b3400204801808072cd000704802e0801db3005f28804a080be9f0014d4803008008db0dcd9c80302a3334002a03e1e0001c08003f101b198805401e6c000180801a870067508032080553900037c8084cb825c00d6329fe801dc081ef3d0001408046092ff4001e0801645002d78800c23a7e0000211548c00604d2ed4001e0808ddf00f82080702f4300005010000118bebe080f0085e7c900008081ae080034708004cf011785016e08032d103769880c0,
  0x975aa00046063b7c005408009490159e4809619770001b808001cd01e4708064057a6800ec1bb0f000104e141000120800e8f018dec8008091b537000014800c0c752c001c093cd1d00003c803e0594b000100a5090001e0bf754001a080010dd572408150080f409000be0837c08000431100e883980800bcf002d88802a02527c001845b224001618000073a57c880a4080274d001a808004088b5350000a880060292140008080122b02569c80640800c310e67fc816a080064101084080460801b25072a8c8072080550d000510807e080048b0c8b74803c03117c000608531910000f0800cb1fd3800080dcc58002a66afc400240800e954a23cc802e3fbcd0008c06dac8005e08207d1000114800618e130002602d65c00c00522dc00dc108624029c17826400a68d4d28001a1a3ee40046054bb80038,
  0x8002b300ae1882341dd6f002f46fcdc8004a09673c004601ecd8001a08009c7001f1c801e556688004c08000e5051180800802dbf00096089abe900002c808808003d708cf7c800e0806401002ac8807c082d4ff000060805001df80000601bb24000a0814aef000360803208006117b1aa48004080038b0055a4801410d74c000c3c89b4001808002091bcbd480ca0815605000a50809e08075eb008edc804603427800cc2b13700026082d41300008c80180203e40006131258006c030950001e0363740048080507700d71480120806b890007408004080016f0ca84880140800c89321470802e3117fc002024ad74002a0800cfb0036a08088087aaa900003080ce0800b116595f48054080671900023c80242d147400180804d3300f6bc80f60801d5d000968809c03b83003b4085f58000401d1c0001a076db4000a069978008c,
  0x83a27f0004e880242a5740000608003010130e4805a0862e4f00010080820411b4004e0820d110002a0800608000670249248032089417b000070800c08069890009388070025e78002a0b6b2c0008bf0dbc003c0800bc30538dc8042082e567000728803c90d6a00018ad14d0002e027dec002c6f81bc001e0800eef049f00812408ea9df00004881aa6456cc02b4219674052e22432000400801999183ae0803c674178000811eb58001c082ee2f000060803c08012af14c6288002093d70d000014804e03a0a80006cb6134001e31df00003c9c782800040800167521280800201a2340004294f0c0068080023900796c8028080a9eb002de4803e080160f09c608804037b34800aeb02464006e33c76000601e8ba00028539f7000960892afb00006c80305973b401c20800a930a8000807a75e7c4000a,
  0x12f75c024602ef6800500800071020ff880120800829012f1480720804a7d000d30800c0803e09003ec880420801c2716dce480220800329011eb080440f92480034080079d3f29a0802c080155f0051e8802a04b334001e40f678000477faf00044080016f06e9f8806c080134f0087508004c9742800083d0948001224ac34003a0800595200e208480080dc850001e0816a080025f007414822e131870011808024d9057300819a277fcc000a080043f0324d8800c0803cb505e020801237871400020329a800063d816c001e0d1a50001029e770001e6b0e74005003c49400040950d3900000c801a0800445014728802e076e6c005c0f4f0400de02c158007608020ff001134825a749d88001c0800943565e9080480800a99002040802408000a7078ca8800ed453fc00460b16f004d4080016700f16881083fd6c80008,
  0x3a6ab0000c08172670008a8800a4e61ec008c080069d0224ec802e0800bcb1139d0802a080207d000f3c80fc02ee54001e10519800060abdd7700000c805008e76cd00004c802a080235900fe38805e081727f0023ac80c208023f3055d18800a2f9c640020069fdc00043f38f400620800a990018e8804c031e90003c08001b7009f78821e0806b950012d484c60801b3b079530804235577c0018097b7f3000024800c08008338928b480420800e8f1fa22080b60fc9bc00821d88300050019f300012db12bc0018080f0a30006ac80060800acf004970800c0324b8010c080018501374080a439d948001e08015c500270480600800665004934803c080184900d78c80761c46b800601fc0380078070ae8007ec038ac00fc08d0fc03f0080003508000b36a1185000e15ad680054d95590004c767d1800320ca86ff000004807c08001333405cc803c,
  0xabaac006002d9d4001e0800425884d588028150618001e0f68ac001408725350000ac801e08010f1003f5880b87ea368003e08000c1017a3480120873b8001608004fd01f02c815c0800175049a94800c08013eb007e548036080051b004f80803808005fb004f108078080022d00e560803c0d42d8002213fdf400320800829256d0082e802357002040800b93003e9880780798580132080186700152c8154182694000c080b25b00017480326aead0002e08276610004a4801e080bfd500415880060800fad0083c4800e08003df00e110804008006531a7d50804e080263f0114cc8020080040f00ed8c803a1d0e20005008000b366328080340801e010f02b8806c08000291ee4c080500801ec50033e081200803635000e20833a0800ab501644c837a18645800960806e77010bdc80a60800d85014280807808330c10002d0800e0803fcd0364dc801c08003a138b11c80240803f5f002d9c80d809d30cf00000c801a,
  0x800265012834811a0800607007e90812204ae3400220800f0d00b8c8800608000e508004b1012a5d004a92625800c6043b64000a0809feb0001f8841a0805f0902451c852e07a1d800020800b89004eac801c389cc4003e08001614560a0800c080bfe1004e088016081c98d00018c8006080010d08001910de21100080800a670065008010080010f0ab2a0808608007ed04bb3c80b4080ae590075f480340802f6f00a26c802c08244f7000a24801e085a6470002b08024271f28005408c659b0000808054081be11000098801603c744000e080229d01add0806c129658002a0801ea1005344801e038368006a08002a50182f4801230add000a225c7f4003c080017b02259c8062083d3f70005b0803c08064f700177880641e73b0000c080064d029dd8818802090801cc081fd4100009081b00800161382fb080440a3858013cc04b9002460819cd30001a480b6081183d0010d8801c080ee09000d2080901d4f00000e,
  0xb7c2100014336ae8003405bb60001a1c6aec0066b8f0a0000c0803f8b04fbf880280806b9300a428800605ab0400300801357063d2c801408002c50966c48082080d315000660801a022a8c004207a28800229ce1fc00302136cc00b00c5a9a300000480067b1a6800100e36e800181aa5580054080b1e5000ba0804808000a7080014b449a3100020534140028042d1400200800b8d04370c80285d6a1400a40c0691900000486dc0800773105c24800e08023dd00ccd0800c9530a800040800377080045d009f31005a080013d08002c500c54d000608000c108000fb04e1b1004e0800d8b0010448018080071f00b1548014080079f0028ac80e2035b0800fc0801a51001a40811c43b2980024051a40001e286c8400120803e2f01a7a080be0d88f400200d8694004e08040f7009fc8809c096f74b0000108010bf01300018080155f021900803008010b11678e0807e,
  0x800407011464802a0807dbf014b30806c20996800300bb238001cc36f60006e01e23c00340804f6d002bd48336080b59900a8908008080033d1e6fe0800c0800eb90012088012080017b032cbc803c11b084005a0801df9004358809401a67002fa0db36c01ec51162c00440800061080021d1f4fb5003a304488003c08002e32d80d080020948f9900001480280de864000e339520000608003d105457480c608003592b376880783e09a800282c70a800020874fab000064801608000a3541ae8801a082169b0000a4802422a1740012056e18002e069594001408000e9609b24801808048a100d1848042080080f1cd50080060800fd107a02480240803cf7043fe480b803687c0038080273501237c80580802ae3004cbc80ae0800139021e408014080047f00437880fa0445a400740801c8106660482620f3b2800360c2b5c054e08033eb002e90812c8c93080034,
  0x6576640030080055701967c80be07ddc00054076b18004e0800dfd128e748048078084002608007450040a081380399d000460804a7d000a2c817c0e36e4008808045af0095c4804408012af3ea4b4806a0800b15050c40807808011270117308030080024b5e473080260800ae701ecbc80284ae50c0002083710002a08003a13a11ec801203bff800160903cc004a48a80801ce080060701b54480660805c2901d87080780803cdf053e40842408003a102512880120804ab101674c801208116ab0006308006080012508001d303434500240a56cc00081993ac002a84c3080028080035f00958880c6080107b0028bc80020805e8502820880120800ce502705c80100804577001494805a118da000080801607009b3081660332ac002008007cd00bf24823208009350148e080780800d030cb31080f008008cb26cd90800e528ae4006a0829d1d0000608018080078d037e90803e0802cb30177148048,
  0x8021c7014604803c141b940050080269f002c248016080010759fbf8802016e8f8003a080017b18758480060198180024080012500e730803c0805d470040088038b0a298003408001af08003c7012f010006025f8c0018080972b0012b480060817317000108803c08098fb002340802a08006ad03078c809008003b9165054805a0804ed700301880b0019e8803540847cab0000b0801c35b6c800c80b8d08006435c280002a0824fe30002dc8002117298019e080235101333c807e021a900042b3969c00642cdd8c00785a4e8400120dd250007a01c8f400340801ca300d3bc804e08002690ad598801e9f93cc001e0800035080008325aee1001208001151874c4800208013bb09f7188052080069d00af2c80c688213800b60804d290017ec802408114dd000d3c8072080c7f9000470801219652c001606e160006e05957c0382100002f080011505550100f0080065b00bd608002,
  0x3811440030440cdc005a08093ef000a5080088d5a200006147be4004c080131941bfa4801e0801d950f1e00819211b7ac011648dff00022080083f01ae448086080016f51b06080360800727272954807e080011901b488803c082e921000380800402a2e8001a0800a9303676c8016080004f032f288008080bb5b000b08801608006a304ee1c803eda8a20001e0800b2301657c80b20821e75000b40806235a52c00420800c9d095138810ed8fcf40486284ed00028080136901620080960814f5300261c8026062cc8001e037604007c095a7e700000c809ebce618002a01970c0076080721100fd0880081f64180040080009504a5c880d8152868000e080201d02c2dc800a0dc1e8001808098b9000798800e1fc394006a0f5d1800cc080044546bc908006bf7414001808005571ae43480262346c800289efa480018cf74880006,
  0x8006d900988480760f0270004820f6a0021c27c858023a01a904000608000ef714be8805c08197590004908046081b34004805cc04001e080531500073880680801795001e58803c08047dd0281308048080009d0800107053fc1011803b5b002be080bf3900024c80620800aa93f395080361ee0fc004e512af8005a080067f01af9c8010080155f081234808c55035401080da9d4006602078002b81f10300046080016f0800239032dfd00540804243007944806208021fb00a46880160803581001df480ba10399800e6080024b1a4c44808e0800bb9023670804e10f914004a073ee000461008cc005408016e114b83c807e0818341001830815e0806fd301173480540801a7b0063d481240800c6100506480202c7904002409b42c007215b408002e080058fdaa36c801a03fcf8004e080013901519c80882bcb3c0020424564037c4e9d5c02d0,
  0x866cad0000748078080f4550005cc800406c30c006c08000951a93ac80720801db3090d5080620810f030002b483b4080341b00781482e602278800560813ab70007fc8006130ae00108080037307a8d080061c219c002208036bb001b0080240802065001128800e0dc454002a43edd800460d965c004e08000a701c9208002301754000a301d5800c60804d95003e4c801a0806073005db8802e10000438bd904806c08331750005c4800c08025d90008348018080088301fa648062046948008e08057ef00195c8006138120006856e49000a0086bb0002608154b70003c482c8af96a4000808066f500340481b0136acc03a0024264002a020310004208007f70157d480cc0441e4001808001a30086ac804a08025f7016970806a08247010011c4800e08000bf64df60800c081e925000ae880248d004000160bd2940006153e2800204ebee80036,
  0x80098f02f9b880140800f4702779080280800779002760802a03c114001202389800505c01e800580360a8001e029a840096080611b000270811a3ae42c00bc086c3190000d48196043ae8013e0800a1306d65c82ae0800259367780800c08070790002f8804e05b994007ecf6350005808000c76358e080b69cf04c003a080fb0f000e40803898be10002a08001b7c649f480fa0800067029568803607bce400600ac4f4009822ad140240022d54024a080b6db004728803008005a700385880120802947002bd480a40800c3172a2ec80280800fef01e54c811408037030005dc82a004d574002a08012b503ce40804a0800bc3066ab48048082d56b000104801808005950036d4809c4f3d3c0028080013d080042702ec5d001409c52c002a156458006c080041b66c0b0803a0800a1f0024fc81c808043e1024b4c800808439f1000274802a08079b1008d08806c08005ad0135508006,
  0x80fc010001b480104fc7ac005c1153f4002a2e9c7000040800cfb0014b8807e12e154026a1d617805d081823800b41c7af0002008001df08001f30924d1004c080335b000cd8800284f8b400480856ac000a3dcd1000080866d010000a0806c0800445087808804208007790b96bc80060800151a3ab88805421d9d0001208001c1053bfc805a072b4800160a4214006c0b919c0008096b779000014800408004fd00bd54800e08000a70ffb80801e0e37a40040056de4003c053f040012114888002c04bfb00012064fc40042082d21b000b4886641f9b6003200e5d60003c0dbc88001008308ad00025880140803ad500a820805a0c0b0c001c2d79140020117f74001201f730001e0809113002344800c09572cb000014800c0cd1157000004810614aa68001a08001a349361c800a23b3b0003c,
  0x8000c508000c701a78500184810bc00120800067069b70808a0800a49004a4c80360800fb3056af080864b847400060b4ae85000008812008042850344088198ab8948019e21a3c4005808018d900f1bc80740802a8b000bb4808e08000e901a658804e3eb9ec00f008037450007748038085fa8f000044803a0800089080022d1cf5a900300d414800bc0800335017fe080040b8e18000c021cc0006e152a4c010e2095e8013c08001a500de3080c807c2400036080457d00475c80460800071080019103f16900e405d00001220804be900f3648334d369d4001a38caa000180800a610c1f3080c664da5c0004080fe750022a480440801eef1734348042080040f14c410800a08015c10a7c34804208014a100634880180804ec1000be88020cbbcb8000418f0c00038080f679003430801c58f128005008015430156388070156eb8008a08009ad653994807e08011692a52f880cc16a970001a,
  0x8011d70fcb70806c0800d2d34a0888056085338d00007c803a856398006070ea98003e08c5951000014800413749c00e604e518002408006d902c9208036083ba59000044806a10e1e0004e08038ff01563c801a2294900028082ec3f000600804e8665a400300801ec502e98c80140a8cdc010e07954003ea080290300fa948034080a7ab00018c853c0801de10007b4800a080a7bf0035b8807e08003f500cb348008185ecc002424f04c00060800f2500881880340800047080031d06a2f1004e080121f00bff4800c0803e7700156c800608008bd002250805401c33800140801bd7000e20801c5e0218002a12653400260811c230000c8800a080534500137480440802c0f009d64804c080045501aa0c801801d064001a08009550021b0800a023634005001b07c00421b21280028080020b01588880300828c4b0001c880420af38c01be08003550070a88168071cc8000a,
  0x808c990001f480040d0134001e3ffe4000aa08004937331cc801208253d3000838804808000a70216f88018080074b22ab88805e0804f8703a8fc804e08137e1000a50806e0800335069014805208005ab0088b080b4081e4310001f8802008000893e08b8807c080004707be10807808002b300822081040a307a9000008802808064c1017ad8805612f95c004001dc6400fc08334f90006cc802a0d9650009871c72002b008014e308f1c081aa080023309ca148248080a49b0086a4800c4f8f4c00542d72d4001608002f91509f0800e4f4b540060547b1c001e125d6800e40b2df0003c04c6280046030dec000e080028d08aa90804608070ab000f6c80aa06aa5000160333b40074080010f1b128c800a0800d1f086088800808007c9a401f880107cb828004e04d2bc00c608006d3144e7080d40801871000bc884e408002cf080085f005b2100620817beb0014a4824608022210201508010,
  0xbee20009a03615c00321d80280060080b0e9005888807c080029301e6f080620800af11b42ac800a0805eb7002238802c0815bdb0001a0806ad6158c00300a0044001e09369000380800017310000801c93f228006c081e93b001770803208069b3000b54808408609970000a4803c04aedc005a08670800060802a89013364819c025b8403a20803611000870827e0800977044bcc80a60247c80144080008902f700801e8a07bc000e03cd280012080101f04072c802a9e1350002a09b7c40022080a1410086e8802c0bf0c000166d1e8c006e08228a9000ae8801c080082100a2008080080128f00eb008022080009d080016722c29d006e3d9660005408061ff0006f880160804c2d005ab480200364c4001208018c7002dc88036083395300010c8012080178d0042f8802408029a1000a10804c68e69800241000013080006b474a5105a80449e000f6080079d01150c80d8,
  0x1b918001408002a11e1270800a13aed4000e0801ff302438080040a747800200802bcd005488804e161abc005a835c1800360801ea1000bbc81f208034bb04d0f88070080236b001d28800231b0a400e205cfd001d609210a900001481ce081cb730000f8804c081d341000990806608007cf00d32c808a08001f700dcb080b408000350575e8807408012b900602080780eb3d0002e08006cdba237c800818d52c00540808a410011a4804c053ba400600800e6b678174801e04096800183a86d800b602650c04b4080922f00ab9c809e368a88000a08002f90251948038080297500c2cc801e2f655800ba6a77f4003c08019790246ac8022020b380018081611d0004f880022ef354002804f20c00ba0800a31090f60803c0801f8500c558818008af0390000488086603c5c0118080992900060c806819fc3400780801357017254800a080d5490004c8859c,
  0x80b3c5000c7c80069a2ee00078b953100012083c52f000284810e0804e790008f0819c0bc6e8001e4d142c01f8099f2400aa0247d800fc080023b02f080801c080139d0443588090618588009c034230005c08702800762383bc0182102008002ed5447c0018080086904a034816e0800fa105e1a080200815b570012e080522704a4000e0887e39000020802405a8d8003a02dc0c00ceb80af801f80804bb3004ac88156080177700210480181c9b1400106465b400185c0214008405616c007a25835000e80b172000600801d2106d56083ec0808b0900a28880d208012b5002d2c801004ec3c000e080013708001fd0c6839008803004800661ad4ec00380c67840040080b7f500072c803c0801b4103860480d8083b51b00009c80200800e9505008c81065d71e800840355e0005a526af401aa,
  0x8002f551fb0080180800c410028d0801e08000f108003d1014055000c04450c00160201f000240399480006080150b0062dc800e08015d7007ba080422e04a40006052490007608249e9000354804208013df2054a0803c08b47ff000018800e0e9ddc004608350dd00024080020801cc900535c800a08071db00025880780801085001f68806c0807277004f20806098a7e000260801f9901157c806408000f1080060702a6250066117b40032408e7b8900001883120818edb001b3c8102adc5b002a009a710002608009055984ec80a80ca01c000abd4b60002c0822c37000ff88006080091d015f2c803c04fd44007208058a90003a080220ab383100000c800201f1f8000a0803509001a0480025b1140005a085f4f50000a48010d60d7c003c034cd4001e080ab0500a24880142f3930005e2a6c6c001a7b8020001e080aa83000994802408327e30004b48012080024b04c9588006,
  0x800c11002220808a44c424003608322b500012080247840380068080d03300332880ea04247c01081a9284004207aaa002f277fe8c001e08012b30cc180830803dd500024080009501f28880b81fea98001e0804c570065348084a92e6400260da82800a0123258003c08011fb012270801835f7c000024b53cc003012742c001c0800259394eb4809802fe94000a08000ad08001b101c0e10012080038f08003e5010d4d0072080015d02a048806c08001fd17238080aa08975cb00003480880800f17031d048060742d64006e0802db5076b80802e080158304fe0c8050080010708002e70100f5001e0528c80012072ab40018080e357000afc80100800125561a74807246b5d000262051840058080102500177c801a0801b9d0cf7c0801e0b8bec00b41c89ec00b809c96c005c0806d9300049c84680802b69008adc81720800bb90714c080d4a96bb800cc,
  0xe0eb0001a8be064007c082cac5000174802c080010f02a3d480760802335004740803c080508301420882760446c402be0800515009ea08080019fa000ee08001cfa2f18c80d803a7f4031e0e24e8000808cc08001c7da03000140c3098003652bca40006080a45900c65080060fe06c001e0806d61002d08801808005db006a8880040806f0d004950806208ce861000014801e084df0000c080aced000b38804e080474b01750c806608026f501bb908060080146b0011f0803c081c843000088802808f1d1700001880380608180094080281b00a2f080300805efd0004b080446d2758020823392800fe080298301076c819002400c00121e8fe8000808013d50066e8855c080000d1806f080720e5134001208009892a3198803c095799700003080084b2080000c0811f87000568800c08001bb015550801c2f5248000808005991721188018080155f001538801c,
  0x82e8cb00013080180801543011d40800c2e5c8800900801ca3000aa8807837b6c801ec22b640011a0800e57007e8c80a008aaec0012160008004e0803161000f24804208397850001f880120800295006e1c802a0801fb5002f70808c0844ab90000988028080028d1d2de880240800be9225f6080300803daf006300803c03feb8004a080484702ae5c80940caa940032080003b6335a880ae0800815009a84800a08009a37ba4e8808008003d102fc688078a40a080214081117100012080ba51be2c005008018430067fc80163617a004d00808fab000b00804243cb1400180800d1f00eda480d808123e900229c80401fac9400c60803437007c508030080048bba4f508084080025905e2a880daab73cc000a1b04e00068080c6410006b080060805a950049fc80120800fe90099a08046084e5830002c4802405dcfc00120801327033258801464d240004e5f521c00340801aab00219c8006,
  0x8007bb004ee480322997680016080025904a81480360808261000240805a02dccc00960800c91001260800211704c000a080139f09bd48804808007732ddba880140243d00070080e681000570801a0721640072121898006a0800161080040701dd6d002c01a4f40024062b4c00221a93a00018080edfb0027908014805508000c17b7900034080010100edd881827345e403a80cb5f8d0000048042080008908000ef07ae9100960ae77c000a020c10018608003b9362a54806c0800b2d0641948020080047f05044c800a03ef580036080161900276c8030d0ae740042080bd71008e68801425dec0002483ba480058080402b014fb8802a082fa5500045c8026c51ec8000a39d23c008008006b9645d0c80940801a1102fbbc843a0880b3700002880460832ca500021c809008029a701635c80420ac968004801a9580038b878e800b4600ce00078,
  0xdc1f50008450fcf80030082383f000bf8805408007b5002e00803c3470680028412a88005027131800340800eb700507080148d1018001c080116f002f10808a02d1a4000e11e6a000a008024a1000a2081c86103500048080187700174085340800971012018804403f1f00010133dd0000e083c0d900040c801001ca7c007208009d9001a70806208bf4d100006480360802c0f02032080640688980026025894000c08002e31a5db48010080aec50001a4807a0814fab000560804c0822cff000138802c4a14300088080ec4d0002a0803c0804c73003fd8801a0808215016cf4801808025f90035e480060aa88c9000008802208003a199d944802008002cf00ab2c801803482c0040080a4e100015c802c0e321c000a7a812800620803f670005b480ee06586807524798f4007e0800aab1fe8c880284e2a48005a08005db337524806010128c006c,
  0x15ea20008825a4f0001a080027701e31c82ecb02e24001a0800527006af0807c080062b01b978801aa72bec003408000950d33ec803208636970000288040080022d00acc88038080048b0800557004f89005807c72801dc054980016e45de2c002a080570100065080760802ae3054f24802608ff27700005880401a7d080038080fb170003b881868b8e440136080010d080017b0580510014044b58004c0801efd03339080380a0780001c08015830160c8803229798c00ca0cfd5000e60805d6d0035848022080e54b0015c08018080098f019a70801408149c5000128809026691800e2080257303539480420800a39001f80806e031e2c001e08022db006cb8803a1292f40024019d4c00960800acf022f80818803e17003b804c800014c0817d8007c08000ad080013902fd31011a0802c57000654803608026ad00e070802609947c001e3b76e800286719580074,
  0x28e6800540266000006076ba4006aab4e60003e882d9400f008019b1012a7c80a608025270130c8831208020fb0243cc8164080aba7007c4c80f4082248100009c801208007eb002b808080192f800028080004734c0b0808a08019ed00915c805a08009e300b6e880a4080074f118b2080240969280024644d700072080150b12181480360289c0011e0813447000e64815608003fb05bba880446f1430005a1a581c003608ebc75000010803409f2e80092472da400dc6f6e040086190760006c0813c0f0001788016080036da0f1ac804a18c3e8000a055b3c001e093a980018080a55b00055880320cd0fc005a0820cdb000c1080100879ebf000150802a080236b0b043c80bc089499d000094833408002d7b47d9482400bc844001a0811cc5002648801808001a5080021d00ca190006080079f04d4048034080001d0b3ba4800208013f303c9808012080631700217c801e,
  0x8026dd001e9080382c2480014a30d76c007037dd540002132cb80012083f275000154800c3a445c0462120d48029a3219dc0028b5db8c004a0800de53be7308126020fd4001608001197103b8801e0801c19000a8c800c08001c1016074800608001eb091878800c08000fb519f00800c0801f91060708801a0800bf50016cc800a0800b15002160807a080018d0132a480580800f6700404480061755900038118780001e01c214000410c92c00420800049080007f06baa90138cb26f8008c02453000e8080061f022620805410a8c8028224480c00301e6da4001a0801ad7044f608030080283d091c40802425ad58002a1604a40096081bfd10002f88226100001f08000970e76e500f8a9124c02260815edb00015080060d0a4c0054080026b00665480862d4db0002e0851737000204800e08ea0d1000058803009118230000288004080051b0287108014,
  0x7dd58000a04f8cc0060030f0c002a08229370005d0800808014750024e080820847903000294801808029ab01dd3c800610fc20000e080023913ddf480280801a89001854800e498638000408000b308000c10b7d51008a080442900812480480544ec000634fc2000143d8a18003608011d1028c3c80e808ad7403f0080079f01422c8408045804004408726610000348016080271900f1c880140801843000970801213ce040028297fb400386b66cc0066080e6e300014080280800ac10044708078617100003008001cd160c2080021ea3ac0084028b44003045bec400120ac070002a60200c00182e67b4005408041f900a2ec800a01da30002004df30001694656c003219f100007e15bc14004608dac80038080a3fd00128880182190b8003c0800115080035f047b610048042d10000401b498006c,
  0x7d39c0088080018501ad8480360d6878005408fbc6f00003080445d2de800580809e27007c088042073284004e080136d004f08801426a4900058080010f64e60080a4ab8d68003a0808dad00603c80080800e570f7cc480b408000530350d480283fe1fc03fe08037ab00fb80838e08006c516758c800850e8940016080ee4900514880601f34b8001e138d44002a29326800080802d3b01406880280801fd3027ac880863156d4006005cc6c00040c4014005a0801a5100fdb08024080051718c9d8803c0807079000810804a0444c4000c0800427193d6c802208004a901f5c0802401e1c8003808112a5000898805208000e30149948024080ab5b00027c802a02d9d80050080025fa66648803c063b5005e00dd550005008025e1033e30802243c0a4003c036da402f00927ac001e0804e0b0007a880360800119cc368c80100801ead106314804a,
  0x19d7f00026084d7490003bc809c0442cc000620062000160806ca1002d9c804208046cf031b30804808018eb0144608012080543b00a0ec8024080406102ad5c801819e03c016804805400180821c2b00060c8818471a040006060338000a0801ba7000ec4802003cbbc003401cc5c002608099ad004e80801c080061f161d18803e0e00cc000a08049d30181f8800608001cd05c214802c08009fd0019248058082349b00102c804e1b9258001a08008cb010a6c8042ae08300016715404001a081ffc30002b080160800277080051500936d009e0a6eeeb0000088018070438008408004492838108028080217300ab0080e408017b30c4f08805c080015b011480824c0800191080027701b38901600801b31001bd881040807de9000260801808003971ea790800c2c97c8008e2e038c002608033f100091080c608169b100034c81560803571000848812c08000e500fbe0800a5b1ae4003008018c701080c808c,
  0x83030700022c80a8080e76b00046480467a43f0002008021b5015070800608028c100ed4480221285800030081d747000360804408000350609288166088d7c002a9ea8b8000233d514001206c430019e2b472c052c07d3f401221f8c0801300804e9b006fd88002bd22c4001c2614bc001209a7b80026d1632c008e080327b000690801e0802eb102ad8c801208003b9010d708032098442d00001c801008026650009e480540bbd1c002416ca3400260803bb90016f0806c0800b3f002198812420000079b4ed0801a08468e90004cc80102731bc001a132ab800be1553c4012e0802cef00085081b00805fd50003b0802219728c05420dfe28001c8fefb0003c05161800380867c8000608065e3016d24802850568c004a081576d0023f880a60801147041bd48012082802b000eb8801201cd7c00140800a97003c8c8046,
  0x80055d0029b08034081c4470003d8801a08010730015a48034080050b203f1c800c5f388c00260807c0700b94880b203e4cc043808005810d3b6c838c08006a100364480b8086e11f00011480060806d5d006de0803215fca400782d1ab400368978e0005a4c051400100802d430018e48072136878005a080804100aeb4804e0272b8001202bfbc007a04a60000360801241001d548006080232708bf88800a080005306569480960800a6301f51880140217a000040802e7f010ae88012090db6d00002480b659ac58006c080a8fd000e50803c080864d00b308805a081d47100011c829e080133701c57882a653a53403689a14a400060820197000b208024631f48001e0800aa900a1ec80c60825b0500007080100801f0001a0804a5d0042d4805809293e500002480442141fc000a080006b0800133890671001420b868002208021af076e9c803c0219cc001806735c0038,
  0x13be1c00560c71300018080dee30013c0801008003355d03608042437a5400a819a3dc000896f44c00340800905a2a41c802a080017f04e180805a08000ef037ca480d80340bc000e1e1d00009c08000c51d4548805a0801ca500ad84802808000df01647c800821d444005225f530005c08030ef003398808e0f1c2c00321fc47800420800db71e44d4801c08002bd0fc654800608005b32ff070801208024a1031eb480b008000e90395fc87fe0800ed10046d0801c079e4800667de5b4003c1156ec005a046da0003608009850b6b44800c080840501485c80020849745000038803a0800e590039e480087ea36c002a080021d01cc00801664719c004482fe74000c080025108002bd02faad000a792360001408020ab005c38800c080d1ff000620805817b95000420823d37000e1c802003587c003401c08c005005b304001c0801de1001c5c803e,
  0x803f590053dc802c080089b08abd480880800281baf384808c0800d81001cb480f6081543f000128804008070750020b8802408003130209a080300800a5700378080140a8a40700000880300803c8500a6b8803408000d30227d08182835ea404d80800c9509d074804a080b5bb000278825608021f502c31c801401c5ac008a02bbe0004c0d5e28001e08009eb08af9c801ed93170000608d46f900003c802a02faf000263de08c000c04e0f40070b45cc4000608000bf1dbaa0802008034af006a6080121132e4003a08008ad002b08804208001610805a4800608002e30104288002080228500435480342abb14000e0b41f000ac08915b300007881040800f0b587b90802832cd00002cad7d78027c07337006d6080055101836c80120800329090a20804a0dfb14005208032a700901880324466bc005a08039cd00ce508004123e58001e35e9bc00140853fd500022c8004,
  0x80022d0619a0800a01e684002a0801cc9001c0880ba0800b3f001a04804a05c1100004080159703034880180abd0800e60b5b2c007008012df3b0424815e19cd3003fa06f0fc003808136b100023c8034084a7f700030c8012080041b0cac2080743fa2b8003008e9e80094171ab000320efb3c0118080023926307c8278089b6c50000bc802a080011903726880580aedc800081c4558008e6dca94000c04da9c0018228c0c001e0801ecb014a4880380839f8007e10534c00122781f80034083391d000780803c08008cb6ec23880121d7f6c000c063dbc003208018d904751880760800305022e6c814c01e1cc012a0805d190254d0806e0814940010080557900852c801408002c506d7d48024c30334012408011c3000fcc81280813ddb0000bc804c08007453909848222080521b011df080080259a0004254c4fc0004,
  0x464afc008005ffbc000608070f9000290800c0800ac10484b8800a080119b046dac800e0801c73030008801ca556d000060800493206d8480540820491000714805c080ae7100047c801e08445c9000058803a0a62f2b00000c820608353710000c881840800089080018d0b328100c8121d900078041e00006008002690655c0804c026a4800de0800833400974814608006bb00f220804026c8e0001208c85c900003c800e01d9e0003c080c9eb001588802e080279500378c801208026cb016458800e081683d0009f480640805e210018b4800208037a30004c0802431c88800ac1bbe2000200800c11031c60806a043c7405ea0803b890381e8805802e038007420cb600018559c70000a5b4e8c0038a3c2dc0016daf340003c080004f080010d2f3b69001e875064003ccbb254000e14e238003008066d10074c88030835838036616e2d4005e08061f1000db08008,
  0x81693f0001cc803c08010790062848048058b140084040e4400a0081d86100009c8012089af750000608032948e74003008033ad00305c8028025e5400680803983005da4800a0815079000768807808002330fa1288062081919b0000c480a0080058f003d148024080011b080020b01689d001e4a229000420803f4100315c805608458001cc08024f5038bf8804aa0e2b4021c08002f500ae2c81540800ad96c5814821808001a508004490151950244080013d81f6b480120f0b88001a0824b390003f4803c080375d001424802e08167050004b08008080dbf70003808004037ff80006080116f003b04805008018670f86e4803c4b67cc00a202e27000400a5d50007e0800a5700648c806e7ca12801e4080fc59000630805608381cd00017c801c0a8762300000c80f60800449026e2082060807fcf0025f480880c14f4003208019ed1070608018aed9f0000c02c9f8008a080052700979480b208013430c62a08252,
  0x2fd6fc00c00277bc01620811e990026d080baaa6154013408007f70035ec802a05f8a0003005d64000120807781000ba4801e0800445078fa0801e0802a8300060480820815aed0005a0807808000c711c010800e94a75c007279bf1000360198c400605d700400041e85a4003e07220000960c028c0120bc887c012a08003010747c0804a0d1e6400e2038ec8002608066b50200ec828c0f32dc0032be0fa000940800eb921cc7880200801a2d030098800c080051b009220801008000a308001b705bf8100240802e1900469880b00800ad91d3008803a3423b4000e0829ef3000338801651dc5c005407a694003671593800e608518c00241bcc740082092f92300003081860801d3f002ba4842e258c98017801fff80044134ff00028080101f004440803c08005a79a9788805c0800d1f263650802e080085304b12c8050,
  0x802ff50738908032082f60900032c800a08005ab23794880120800185080061100b22d005024821c009c0805da3002c3c8006230ab00076082ccbf0001448020192074002e0805777000ac88048080017503ac98803e325ed4010c08658e100005480446a4b54007c089ee4b00009c801808054c500b7e480b403e7e400f608072ef001bc0808c026eb8005a918694003ac41700004e080085907c2cc800e0813045000a48801822a00800720db37c005823814c01d0044104008a0800125080020b00fdf1045604df74011e08002dd01927880200b376800040800509030060800808001b10cd990801c1f56a800120800af10025d480245be2c400120c9c78001a0802ae30020b4800c0800b6f001c0c804e08142b500016080780801a230097d0808290372c003e08269b1000190803008000b508003df03ac91003c08129d900132880400804d6500073880de3d6aac014aaaabe8035a,
  0x807efb0010e08068086b6e7000130804008006d3003ff080fc1ad7680014056f90006c0800fad125d888174080f0e90019f080ca02ca6c03023e53a80156080a21300d5f4800a0cd33800806e2a78001008a16d100001880d2113bec000e931e28013211c5b40028021b1c001adaa3700058023d6000120802f4b002cc4804e0805a3b0007e0809003aec0000c1ec5e800500800a1f002248802203468c001a0800925006df0802836c6c0001208e80c00421e517800067c89fc0078080364f00063c804224d4e80012080041b2823e480c0ca7a2400500804f6700602c802a085e969000200842406124802420808f6900024480180283b4009c6bb124009608003470222e08058044c10004808000b303c96080180fab300056336b0c01300802c2f0618e4801e080015d080026500f01900361d25e40006,
  0xc2bc7c02680800599002f64807e08030230478688014080193101bdc0823808d0f0001eceb0ec00120c8cd0001e080101f09b6f4805c02d3a400067be77000b808001859270008008933cd0003602441c00280ab5ac00083248ec006a0800065080058f062371010401c32800dc1dbd10007e5802e400ba08006a1024720805a048864000208006830028e8801e080b1310003048060080061f01c4ec8036369e00001c080eb9d00133881b818e72801d8b3593801b84e2d6800300df688007208000e321c0bc800a3a9c2000625b936400062b28f0002808002b3c336c0802003bd800022262d1c00380803325010c0c81062238c000080800853028e1081020801241004454806a0800167044c888170080946300c2a881600604f800c22ad1fc00100801c1900221480420802b7b03dd10806c0804541000918800c,
  0x80033b08006fb00603500781e731c002e056ce8000c0800b89004c20802a0fa8b400ec2682ac008e041fe8022e0807c670105cc803e08004438c9e00806c080013d394a18801e0924f25000014801e086cd4b000050802a05402c000607c2d000060811a1d000904800a4b23d0001a0802cb7001694804e080033d005560806a04fa64004407942c00be08002a1008aa882900804bf7000d78804808157e50008988034081792d000150802a080230900bb5c80180801cf900eab48218081ae670000c4809a0806475001848804a51eca401c80a2a840178a1811c005608005bf008d68803a48f1ec000e080049d00fc38801c0800003080001752080100021853fc001c087e83f00003c803c1222bc000e06a3700040080232f000e70802a080a1a50001a4803697c170004e08000c1080016702811d000c08a3240038083eeff0000dc807213593800a610674c01100ce4a401a4,
  0x800bcb01425c8036080013700cfc080fc08027b309bbf881220b081c026804ed2c0002080bc6f0004d082da4c1d54004208357ef0008288084084e7150000f0805c08050710005688012102d0400540802dd302a8748024148d2c000a08003133435f0802608022bd003a1c80040803a2b02d264803e0802479036f40801c02e09800021054340028082d62f000084805608002d702d2f88048081dcab0000b882da0238140006170508005c08005d500398080b208129e500285c80145ae9a4007008147c700012c800c080078b2c625c8006480db0005c093aa800b2080058100530480ea08003f501e90080020800971001b8c80040bbbb4001a08008a500674080300806253000c208028080125f0038d08080030d90009438ae58003808012bf00f29882ec579d20015e058244002a0800529004db08040080156b009c30803e08145c9000424805e080189b1e7d88809602f76c0014,
  0x24f020000a08030d104154480060801fff015c00804408015b5001d188052214d3400c208486cb0000b08070073050044408008a51c30388002426fac0004080085d51ec048072083b6800022751bc0012080e9b900121080460800e7d03f18c81881334b402380803f6700cd5c808402c3ac00e608008bf3c12d0807e095f139000014800c149b0c00100801dd700ff8480420938029000018805a08004eb003144800e03075800220800293056f1c827208033d30011c080a2080173302ce0c80c640aed0000c02055800340b00d00056081453900029c803c08237730001e4804806b06c000a0802a5501a0b8802027cef8000a080247f001d34808a0801b370b5a40801e080041900b61c8018080352d016b6c800656b4b8001e080009708000bf0e35bd0036080020b068be081b608019ab03ca5c80262d642800a201f7540034080243d01e72c80a80803085026ed4800c17e1c40054,
  0x421dc400360811f7d0048488032080302300137c800a08001f703cde080181848f00014bc14a804ce0800347010514824003da24000a0b389800020807ef7001324802208013eb0340b0803c0800175538b1880742e33d000828a1c2c000c270abc004897c5e4005408049df0105b4800c08f777b00003c802a7c5cf00026219ea400469a5a38008008000ef010fe880360800a8100d76c8052080899b001728802413f740001403b3f8001e117344015c03c484004608006b909a0c880ea25788c000608079d500094880780acc98005008045f50006f880285e483800840803bad0676b080200800a850089b0803a09ad94001201a8c8001e0800c9d0019d480320695f800045819d000120804d6b00cc2482c62bba6000a808013ed02c9b081ba081a5430006cc802a0800c0700a2d880060800407003b948060b09034000e,
  0x90bc00004080c5fb000b2880a80630d8004431d420007839e11000520800dfd026cdc80ea085ff800140800d3f2fabf08004080483d0464e8814c08003df012c5080580802e85005700802c08013af0180e8804e01c91c009a4d06b8051e6b960c00043adab4007e9dfb7800068cffdc000805e5a400700a51a4002690ae50001e1ce344001608000131138988066085abf3000054806008005ad0218c48006069ab0000e0dfea4009a080033701530083f2071ca4003008697e10000dc8030c9c454003608172e70002f0800c087739300003880060354bc002811c7cc002a08d1023000018809601a64c0006027870011008068ef0090108012095d4c007c0808f83000e1c8056081fac5000ec88034aba0e0003c029748003c02ad5002a87480600018080d355000350809c0805b67018c68809a,
  0x1fef0012e01d66c00600802225067de48064081b4690002f483300801aab000bdc8132820938000825616800420803071058ae48042080060d017e30804e53f9cc0004080015d308b1480140f9c4c000c11a05c006408001613ddb5c80b02ae284001e080043f067408803a0800fb302ea1c8270080f1e70008f480987908ac00780802911001ba4804e040018001e08010f10b4ca48048082affb00031c800a08dd68003c0802a250008a0803208018d7002d7480100803c1f008214806608006110090308026ba6ea4000c07cf6c001c203154000201d090001e0801517000de4802e135798002a0e577c008608078590002788100054ee800268ef58c049e0803dbb005410812608018fd1a3f6c813e080d37b0025d88034070c80001e1ac25c00060800a8584ad288018646b4800120813eef000174801e0800257009168803e0c81740036,
  0x85fecf00003c801208041ef0005b88098080f0e3000118811a08f3ec0160028ddc00c20803e1d00e20083100801279000f608074148f7800a00802185001c68801a0800a13030a54800a08003b300cb10809208005a71200348012080d945007fd8807e8fead4000a0936beb00001880362ca414004a080a57700aec8801c0800017080016f75de610096081e44b000fb480860800043060e988240218f18002808028c1069ac8800c07d940002608030cb0150f480900801c8b011bf480b80800a490193a4805629586800042ae73000565fabfc00600801327001d9c800a08051d3005190800c033c78002a033294005408049d3000bc4801808003f51a757c8042080c5510049c8806608004256518dc802a080006d08003cb05f479004261475402be01e168010201aa0c0036bdbfb8004408002cfb1be30801e4eec9c004e08009eb001f8880068f3024000a080013908002f902d979001208141b9001b0c8012,
  0xaa0a08012008051b9002e488118030108072e0825f4500008c8028080006b18c8c4803e4ee590007608050290390e4803218000050800065717be1003406e358000608001fd0954b4802491f7340006248e980030080130d050778807408460210004f08012db20b4004e5abd1000e4041ff800700806b27001e7880305ef4b800320804de10008ec801e196238006a30813c004a080021d039e80800a08032c9035f4c804808000b3d86954808a08023f90022c880381bcd7800c408012291653f0802c2d65a8028e06b834008201bb2804100804327007598803c01fc40005e089ca67000024805a0806409010230802008008f901c8708004224c58000e0804ee90004fc802e1730d0002415022800180427c8001a0562f4003048ad6c0232714060001a0805f5700141480de080045d2f2670801c087ca5700007880360260040060,
  0x806d270024e08058046710004a0801db3002ce48096368470036c080b98900050880040802c3500a650800c044238004252e66c001e0316c8003008029110d5ca8800601cf74003c080035b00d704801e080321500358880aa06eb4c002208009f504da0080380951a4d0000108036080151f0025ac8016085e9b5000078803e09580c00780801d53005fa48006080013d0dbe80804c0db2e8007243f794005c08034c906499c80be080002908000e90fe01101d4091a5ab000048815e08007f700455c84c005ee9c00240800251d6d1848086080a24d00063880b408161f90000b080820800c610019ec806008005990688bc80080b710c000a0199c8001e60a5e400681c03e400060845d6f000130803621f0dc001e08011d1021848800a02fd24003c0801c27031a048062022498003408006fd1f0bf081460800d3f220b94802e080035501e8288018180000d31006880203fa6880018,
  0x800755284708801c0806403000a5081d6023e24001608000e9080017b29bf390002057d9c0004128484002c0d3d0c001208013450095b080ac0801a6b004c08814c08268610001a080120bca1c036418b0640008520fc400880802b7b00122480560801a03002198801608083a70013d4802437a6dc003829a1640060080014b08c384801c080028d4687d4826c080a0b50034b48138044d7c000407287c000e048320016e08053990004e48010080481d0004ec800c0846477000084802a100003d6a3f68807212e394001e08c4a80020081762d0000c8802208010250015b4802408d90f900003c80080803ec3001b7480ea08018e507f5c8803c2987b0000a08112a50009b4803c0800305035ea4823c6b0a34011e01d0100018080008940944080060800c0b23efec800e08250090009f8807c08003f11396e08002083178d0002e481422c557800f20802e9300b624807e7b2258012c,
  0x8001df021f0c802a541458000606dee400206f647c00164782f0001408023a701922880100854c79000108801e04c3a40042080137b01aef8804e2479a4000208005a7007b68800a0ec55c00380800f4f09e804801c0805597000684801e080e3510001b08018829020005a0cf3e400080d159c0004d2f69c005408001331809b48042b44c08000e081e31d00047c80480295f4001e396d40001c033678001468522000044b35b800420800251016df480180800ed52bde5c80060800d2134be88802c08004630040c081840805449001518875c0800269016980803807bf70000a0815ce5000834800e0800c0b00ae20806008022bd08d4a0801c0beea8001a0f2b3c005a080181d27ca00803cd0f828009a080071f0362348006049ed80024080001d080049d08e801008408002ef0782e8801e0800f292b620c802001b7dc00243eba5c0066,
  0x8015bb1aa2dc80061000685045ab0805a1b2cf4001208007f700f048802a0a5b7c001424854c001c0800dfd009cfc801e05fb08000c080012514e83080c8080089b006860803c08000e5080052f033dd9000a0cdf8c000e080062b783ce881540801b3b0119708006080f3d700146480020ea2c000d008001f7cc9a2080720809ebd00b03480a40804ccd001a6c80ea0802e6f0030e081c8048d1003161987a4028a57e2d0015674615c005401a2dc001e24bb40004e64519400060800e7141d398800c0800acf189200801c08307c1000108801e080127900179480180815e47002e5c80120800fef01d8f880120800a97001e0c802a080000b080069d2727c10066080038f861774805a0800b2d0081c080260802b4f00797c800a0358e0001208038cf001494807a08006cd270da8802896679800181962a8002408000e30e5b0080bc0937b800a20823f930002bc81ce0dff58042c08000290b5090800a,
  0x104684004608003712c9dc080f29057f400840802507003614803a0b20200140504a60000c04b68800104d8218004a0a1ca40196027198003608009ad0062c4865c080030104d774808499a4ec002e077ee000600800e950019e080120804f91008334800217d8f8004608000c1140a24800821a274004e28000058168c0803602f6a40102080048b02a95080060427cc00160df9f8001e0c1a3400300c2b44005a0800b93001c688086cdc41400d8080f92500046480840cf4f400160803f0d002dd8805c06b2a000dc08155dd00073880440808a23006be0808402010807f608010c100c44480320803325000aa8802a0801a2f00ab4c806c083b3570003a4800c08000c108001251217b50010081c14b00030c8032122b40001212dc94000407fcbc002a0a23c000080ebed0003a080017508003c701f7ad0072080032905bdb8801e,
  0x96e7e8002206f2940038080020b05bc9c80ae08023dd001498810c08062e900276083660800d0109b064803c0c3ec4006e080008b08001c10341c140960f18c40022561090038c049148001c0c9180001462f40800160801337006c3c80261e78a000640804253014d488002080033729e05480343a55f4001e0855399000210809605fc6400600984cc006208c494300004080c004eac0005408000e30c59d8800a0804b0d015a44808a080006d021e1080200805ba30254b0806008005a71026b0803c0f5438009a1afafc000819988c0012080669b00e47080160801d7d00a5cc805a179310039620844c02760801bd10c901880086eccc8013808007d390c83880160c7a94004808003a9170e74803043b18c0060bb746c006608116a50020d0800208075a1019bdc8066080122301a7a080420809ef500328c802a0815995000148801037ab08006e,
  0x1d3a801840810b9500039083e008010390bbfd0801eb7db44007808149e10008fc80640800bb9018894801e08000675c97c08036cbc73c00060803c89060b58800c01b750009c084dda90002e880062b97940008080026b016ab4801c08000610800107cae0550044080309504b964821c2d590c0006466aa80058316ae8006c02a03000720a7ff4000611bf20000e03d11400060800c9d06263880480800fb3003c38803408001c900a2c0870e14e614004816791c00240800985002934800ea896b000660817573000a9c801e0841d970000688010079ba800540800301005ee080560803feb00508c801c0258e40014080059308aecc8082080028117fc1080b0a20c700004080025712fe28807a37bd24005801d97c0038080092f022fac802e0c1548003e080092b03debc8010091b6c0056080010f0800151047111001c0800cf109e4788014080006b086e108024,
  0x800ec3001038816867b8280330048c1800b40cc810001e0801d750ea9e480020800d873474708036080c7570016fc806404c9bc00440c128d9000004802408012cd000bd480409258cc002a08000892ed298801a5dcb54001808552d30000ac81861db138006c0800209025ff0802a080a9a30003dc8030080062f01388c80480800dd500740c808808000b508001f301cdf500800801ca3019dcc804c5a6b64002601a438000c2308400054084cdcb000328802ebca18c01a053e594022e080079f15f020801023ad8000560804c4b0206fc800a08007eb09eac0813a0800ae5095dec80580805c1d0002ac803208f3d80042080f42b0001b480420d069001f808001d300f740817e0800a61001c5c801808058730004bc8018938ed400180835abf0000e48020080010d0180a4801c0800b89052884800201ed2800ee23235c003808009430f18d4802402d9ac0094352ddc0062,
  0x802b27057b6483660800dff008b8080320800593005eac809a080662900022881560813d510003fc81a408d14402e808000b508000ef01afdd004208000131195e080261d272400f064640c0060029bfc00060811a23000ed880120824c3d00022480244644940022ba9498005c073640001c0800f5300bc5880200964f6f000028804e94f72c001e03f850002208081401dc0292dc00280454a4002c192794000c9d6c94001e134b48007e09ff4c006cb02d24000403a8e4009e080051b100220804808052db0029b08048156ac0003a080452b000c9c821e6ee7b0009c01ddf8002ad7344c000a0a1610003c081bff70000a88074c019f0000c080033508003fd0050c9001204f34c00069dc5f8001008002a100ceb8806e040b64020808086a70004ec800e0818ee90000e0805e5b05b400660803e1100b4788048,
  0x800d01155b3482bc083bf7500009c82780ae8e4012c0508340016080006b03697880020517c4001c080a27d000714802a0b1d98001a732ddc00284441d4003008130af00261c802a081b97f0000f0800ecd8dc400302e295c003a080051149a70080126c1c44033808010210d8c64800c08002d70109c4803c85cda40010084e04004e9865e0008608004fd0a151c81c011c40c0014080004f080013d03193500f458b954005a080ea85000ab0833c0800377071da880f6218ed40014050c24000c1f3b6400122039480052080450500173480e4074cf4007a2fe4c800820806bdb0006cc80081dbd5400545d5b0c002e080030108004d5014431001a0889aa9000034804e769cc0005a081b6a300061c8048083fdc9000214801040fe0c000208016070d27b8805a081f5d30000d480060803857015c8880480810631000758801cbea3100042,
  0x804831002db48018080bbc900066c803203a3000088082d2f50000f080080c6fe001500804f9100db40803008c774b00002080060835b4000a084f4510000c080660ea9fc004eb08ea8002408004a9c41010804e074364010208001a503db30808608028db038b54803a08002e788647080120800427cec4e480366542a000b0084347d0005008018080e25b006bf0836a8b3efc02b408000fb07e9648046163c0800f0031218000808fd0800967d3984007808106d90001b4800608bfd000543d28c800662ab49400ac08015d7001254808c080241900a09c80645fba94004e0800557007968802c210550001c080022300f5e880c00800335080074b0067c9002c03f8c0003c0ec1e80034080082900906080de04278c006e081ab9d000418810e080015b0800209023e1d003a02eba8000802d7e8004026bfc8003e081d701001bec80b802da44008c,
  0xa1812f000008804e7b340400460804819000330805c080055700621880a69eaf0c01d408040b100138c80ba080551b000450803804a240004e08000652b9574802a043670006c080040f009f28804008000f100fd3880380803929000a8880160ad03400a208020290e8038803226389400843624740162040408018a11c49c0014080215f00ef14803a080052724f108805a0805615006fcc8002da0d80003a0800e1d26dc0c81400803145000604819c0bd2ac006608082d50073f880320802eeb031384805a0801c2b003c10813608001af080028301329d005a080088309e8b08206080b75500196c80880800151018cb480020800b0311f53080180800da3003400800408003df1e7f98802c08000c7018d60807e4b095c0018c87394003a0f5a00004a036ebc007c5c08a4001a08006110043c0803c0800d2d1087788396027a7c013808003a90145cc801008002dd037e9c800802e7a40034,
  0x44ed34001a08000fb03aa0080120800f950015d4819008011a1055bb4800224a6d800100808b09000528803205300c00160802f27004ea880080839a4f0000c8807608021c10191ac80186966b400441a1d3c0058980ba400504941f4005a65311000a226e42c00fc08030c70007f4802e08018b30052c8832c03412002460801a6b001fc4814a25c94000060a07b4005470de1c002e0dcbf000680800119020ce0801c08b36e9000078803c080fff1001d1080480a416000020804aef007de48046080046300405080ba0802a6b000d5c808a093b0e5000018809601ca9400ba04eac8004418e9e0006652699c000608000e5083ab880340800a852bd8208282168d4401340827d4b00009480d80800a3d05bd5c80240f6c64001c11217c00060800d81008cb881280828fb50006e880244e962001c63b4a8c00380341d40036,
  0x362a000449405c8001207653400706fe00400080800a2101a02c8022080020b5403c08024047fb8000c08064c101eea080c6b82dec00d202e59000fc654fa8003e197a7c001808015c5000cac807e6a63d000048604a8001a194674021c0801af31e262c81da0801223000c28823208008a5021e9480b630e3f8008205fbec0044122f8c003c080028d17a73c800a10000134dee00802a087abfd000054803829581c000416ea7400262ef7980018080094d2471a88118427a2800d8402a68006e080004313360c803c77b474001c080723b000f0c800e0df0f0004609e1e40048082223d0008f483c088eaa4045002a5c4004802b9440020044c44002a08254f3000c50802408040310006b8800c08543b30000b0801e580004002a080075126d820800410b25800b40800b5d053970801e,
  0x807b010004f880240853549000060801828dcd000444e0cc8003408001b70b5c80829c080003b06c2c880be08053990337d48372029088022e08860e300003c805008181db00017c802a0664d80046044ab400560800ab5002e60804208000d30800503018095000443f77c00980800d5502254c801cb4780c00020805a01000e38801208959f500002c802408176f300257c801c080003b2f214c806e08038e3000928805a0800d3d00485c801e080001d0810f8800a080fabd000f6c800608044f9013bd880061d2adc001402d5bc001eb39488000a0dc1dc0018834e040068080141b000e3c807e0ad69f7000008809609aa51100001c800a091068011c0801ca3000b60810e082574d0003c480a61141c805ea0238f400060800665af7ca8802ebdab9c001a080006d08002871dc3390012200374000c08028d9002044801207eef80036846b8c001c080052f045e34803c052e540036,
  0x86a32100004c82401a8174040c0804ccd002ed4800805572400100800af188974c801808001a501745480780a5804000608001256bc400805c045c68000a138a44030e718c1800580841a53000078802a01a724004452c3940048177ae4000c23a34c0042abe6e00018121b100004082808d0006a8801419c600002e045e7c003096c2ac00080a0a8c0040483984001e08036af0059588056080156b0013c481240b162401b004e7bc006808001c106923c82260845d39000048833e085592700028480c40878d330000fc809c33c084004a062398003047d868002a0c458cb000004804608018df12910880140332f00094080213506e958801a0801051014e6c808e0800e750195788014080035b02639080180801381082d008012080cbc300859c8084080a2c500b05c8004080038f616bcc803c972e4c001e08084050007688018,
  0x80116f05d88880266dfb8c0082cfb868000208029d703f11c804608006ad00aa58808c0800a8b001be0804602f9c4008a08012fd00b040805430ceb80072080615500e9c48024c3207c0032080055d702028804c0800209d1b410807808000f104b780800c08d0780062126b3c0004023a6c00180800f29205b3c80380807e29002ca48010080003b08003ad1070350036030d500036083a6c006819bfac004e059d5801360729fc01ee15bed00028080044f491700854e08c9c1700001c80060800cc70080388016080002907d334800208eb38003a58346400148b7cfc001e080082700e65080d00819ab10010b0807a0800d01030ee4800a08001e7640c08801e10566c000c080042500753c803c7b5064003c080146f001ecc805a0800089021c90806e080037700d0cc801228000056d2df080a00804d95005cd0800808006170036e0800a080015d0155948018080475d000e948014,
  0x1d6e08001ac66a040012080015d00d300806a08a53fb000054811c8dc9ac015a080016f154440800c08002650075a8800808011390b11588006079a74006008054550004c4800a08008f90034088054028290004419db78004616485c015208000b31f8e4880128f8084005e08012df08f9288066080141b0873cc809008076db00b03480540827bbd000444800c08510df000084826c110854026801e47400c008a6cc02b20a02c0018c08018d9003378800e03a9f4001c080130718f894803608240d70002e880304cbd980008080166d015f68801802b7d8001208004cd0062bc801c0800a3901d40c8008080605f00085480660815a1f0005f0801808008bd00db20803602513c00900802ac01fe088de750000b8802e080229d003f9c8066353e500026103a8c0096238108000c08003a900c3a0806c11f34803ae08076630170d4806c080065502e4cc805e,
  0x845ddb0001708010127410001e08001b11e378c801408002a500a56480220800dd3534018800e080029311be14806a08003a10089888018080b005008268802008002dd1f4348801c080033d4d4990803e08003c78b2a54801c080064103b4b4802a0e521800b41ba4400134080cb99000ad880040ef49000ba0a626c002a0801f4b00dcc8800801c19801780803d73005f8885960bcac40040080266500591c80ae08002dd283800801a0800683166e8c8018080b9cb009bd4806a08089950008888006080039702e77c800e0800a9f046360800635ad9c002e413778001208000ef08003ad04224d000e28046800664d43940030208d140064030e640006082154b000378800e08004630b42ec80120800871004da880fa01b684006808045c7000b84809a08255a900084080a20809bbd00df5c80360b5d7000a8080028d8a66c0803207bca406100d0fa40038080521b002b84802a080041b0281d88010,
  0x8002591b7160805a08028490017748172080125f228528839e080137b00166c818a08004ff0061388042081449100021c807834a88c00a2023c40001e080110b3bf76c809e07d7f800360802dc7000c2c804e0800755059440803abd621c000e08016eb00413080580801edd000c00801a01abf4001e0388300010040e90001a08003351ee3bc806408017cb000b0480180811ca700372c80083d51fc0024080421f011644801606edc00012080925700789c8098082946700008c806408455ff00003c80b408014b700155480a47e8a1c006c08009eb12539c85800800a9f02259c801401cc3c000a0801505002b20801248dbb4003c080580300090c81100821deb00024481840800a81134874803c09a794001a0800f592454d0800a042924000e08079b10004c080be080057700d314800208001372231c0801c3562f800200366c80066085a87d00016c81e60726b0003cc26e280114,
  0x9b07100034594e2801bed373cc0048085f21f000224800608201350000d0800608089110005ec804e08001e7025d3881ec456bb000e48efbb80052646e0c02245f705c0084080d68500010c801c0803bff0037ec8012072a3800fc1aae4000e408005d12412d8813e05fd5400360907879000030803e04a9b4005e0713e8001e2c3e5c002c080396b030d3480061edf18004c3514e0003286445401aa01dc68004602324400c2402398018a08168130014f4800e0804c3300dd7880460f51b400ec0804c1b03473c809a0800ed500309080de1bb75401d008005d508452c825e152608004208005cf01686480700800269412e24802a0813ae3000540809c0ca0f800083566a8000a080033b6c77ac80420803235003f608024078168003e088ab21000094806a19c5d8000e0803497005ffc800608025f9001fa08060,
  0x807b9b0004208050147740000405cda800380800cb9003928801008000a332d078801a7271e4008206ccf0015602ea4c00bc0948f40018082bba7000284804c080010f0800373025225007a02a9700024a969e8001008013070046688006080002f080006b0e4a5d00140800527cfa88c828005c01c015c20a96c00ce0acde0005e25c7dc009008001df05bd0480805da03400180802383090e2c8036398a98009608008ef56bf2481863febf0001006c630009008002cf08003710133b1007a0800755004934807693cbd000f614cebc00500801a890014d4805402b30c005e080004708003d7116b2100b40814f9500019880020804337000e3c80600804627000d8480a28c8150004208011e7001bac808408003b9004c7c808204b96000aa07501c0012051538001004501800140603e0007202909c001e08007c906cb80800409cf5e50000188014,
  0x300dc0016331c38001288aeec002c8842fc001008b854002402c1fc00120cf1800002202dd40126081967500013080240899bef0000b8807c746d3000200800529009b5080540800745698ca8805aa6fc5404f00fd7ac022803654c0282190260006602fb44001a08001c1019960801e207bb4001e0555c800841345600070080005946f440803808bf8a3000050801e080a5dd00166c8012080300d002ff0801666f60c001e522588002003d7c8000c428990003aaf8564005004f00c001c05328c002c0803d750067f481c023d27c00a808006d3003d2c800e08000fb24cc20810808006c5005b70805a1c99dc0252080032b08003ad01355900c408044bf001ad0802c0800cf7008df88012080af6d00bb1c800a080378d000d20820c8e2c8801c0080fd51005ef8802a01bcb40032219ef000b8,
  0x81a8d90008c080c6080172301be44804008001a300a1348008080078d0029cc812408004d5080ff48032612938001e416d64017e0806cfd017dc0801e08cf9400180802a9d00ee8c800cbd360c00020861b59000038803008032ad004e98807601a22c001e0800eb905bf508338029240033c0800edb00408880220e5cec008a89163000620387ac00302e8f14000408155e30000fc806c01f6bc002c2d946c001008008e9006dec8030104c34002a080135d0d41c080083f1570004c080006531252880080801c4f037cb880420800455009244802408020a100340c80280802519003684807408003e565e0dc8004087bc3100006c80e0c4b48401ce08194890019a0826e080035b010c44802a080718700fb70809c080002f3fe32880c60800377007d1c80900801dd700188480f6023220015e225fd400e2080a2070062a0806e91a6840078080055d016dcc804c08058c70010a48044,
  0x810c87000310802e0800503005cf480240800abd40a52c808008c4d4500001c807608000650baea08014080010d988988800406e490008a82d2bc00600de7a4003608442930000908006061bcc000c21a05c00660fbe80004208003f50073d480180800a8569b7cc80020801b37001b98801e08003ad00e4ec8006808180012a03af140042080018d0633188006080292309a434805c080095902576c802a21ee10002e1aa054004e08057b5021b58814c0800067064a0080a00800a570021c0807a08020c303e2b481d208002390600a880b00806377004ef8802208023bf01536c80360802afb0042d8805659a49400280804679001e2480509a8e84041210e52801402000005d3bae88016080045509ccb4802009c6f400040800b6f02d054805a8e6470002a08000597b7a6480660801e0100f9f080b00802acd00517080ac08000959576a8800c01e6c0002008016d3240f80805ea917cc0002,
  0x8006fb002b688038080f44b0001d88060080243d000cf8801e080028300e5c4821c08001e785f08480182632b400d2084a6d10000d0805808007139420c08042085a39500020480740804255010a8c823e22cb48000608000bf080ae480b008003cb0ed3dc803a08012fd02b66880ce080630d00070c8010036dbc021e049d00004c040f98016205db04004ebfcfe8003608030a900237c80069dcbf000140806aa3000a7880122d5b9400fa05bdd0008602a554007e06333800f60e4b5c000408574c0024080004708001cd032c4d003c09501c0012080637d00027080b60807be90003748006035e5800cc89b12002f402cf38021c0802abb0008c080700801237006120809838dbb0003c0802cb7006c88808a080a03900028480580ccbdc00cc08020270009e4803003e96400302966ac005a080406d045948806c034b90006008002a50092d08170,
  0x803a79031458820408a150009c0e0dd800f0086095b0000a8801408018fd0137508030998fb000941830a8003e943da4001e08002091916f08030080015d027dd0800c50927800280800f2503e3b88002d7b38400e208018df17cbe0825a08018ad00232c800a08067df000a688080cf53c800780871653000028801cbee63001d615ec8c0336082f8d30006b8817408e6f65000010805808000a708001511b2c4100120802203008a54801e04f7a0007a09787b7000014802808001cf1741d4800e021080001e08005030bbe8c800401991400362c121000021000011b4ab3480360b29a00072080c9110059e4801c080392500c594806608b45c5000018805c0db64000b20802485000984820a4709b800800ae5bb300000881c00800cf71512d882f00807ef70004e880106c09180024837d8000300802089096f60801a0807e2b0001e48036080076d006580800c08004930168988040,
  0x1b91c001c08000497538ac8012544ff8005c080018d040010822e0808a770008148174080215b029f54821008065a5004a44801e08002330691d0801004959000240805975002f5880900800301004a58803c54f630001808000e9080071f01566100360812c7100059480662a9078000e08000893acabc8010080de830061ec804e08046d3002b5080023aafb4008a0802027000d58800a08014330052a48012208140005408026650aa2c880060800647026afc8030376f74005a300fd800680801273039ec88010b630e8000c022290001e09a4ac00480807033001a94814008003df134434812008024190135c480406c912c0012840840001eaef77400600835a7100009c802c088c365000044808a041a2800160802bbd03a0a4808008005ad4fd65c80640a3e6c019a2aa210003615dc1c003a036810000c645eb8009c0b0400002a2f00dc005a,
  0x801a8700a974803e084f3800dc0806c31000720804e080224f002c4c802002e04c0046048018022e042e6404b0080049300549c800210b688004c085736d000060804a080188f13808c801e0565d00012080083302b78c801c080f17b0022bc8056082d137000178804648870c0008080e557000cdc80249d1d1c0066121718008e2c868c000854be9c007666ec4000900800293008be0807ec720e4000e080187d27e528800a087ff190000248062c73490000c15e28800a2087889900005c81c69795d8011010eb6800120544dc00040e640c0008081f5dd0009c4814e08003d10ccc3080ecb95e8800fa080293f000e4c80660800c91006f78804260d92c006e2efd7800ea644b9c022843c7d4001e080033b0049b8801001b0a8001808008a5003078801e0c26f4004a09ef35300000880cc0802ccb012640801e,
  0x9b7b9801ceb736c4005208006c5006318801808000a3025998807206d8cc005a0801a3f08bc20806209a4d400781b9194001608275d1000600800c0801a4d003dc88018080004f08000e306b959001e0820753000c54801a080079d00c668802e4e80f4002c0800cf1007dcc807808016db0239bc803a080f743000210808095dfd00034080116900202881b6086d50d0000b4803208000ef02b59880408a59b801040800935002c3086405703300018080008b08004b1041f41002a0815be10001a48080c870dc000a080150507cc088048a075f800bc08011c3002e30802a0e54d4000a39019800500800ffb0643e8800c09fa87300001080240f52e8004808000e302fd28801c5026e0001a08004274687948126033560001808687a3000070803a0800a7520286c804433e14c0004073194002a0800161d688b880444dc93000dc0873d800b6c849640046a015200006,
  0x2256000da0801169026fbc80d80733dc02b60800b150145b0800e080017b05c3e4802881d2e400800819583000334801c08129610000cc800c08003c700c4a48032031ab00004080014b0680e88072080049300f81c80cc0800851040f1480c806916c011a52367800601f8f8803b40800e1d003a4080467c397401b8080107304de3c8016025698008408021c70033f080020806367004a6c802853d8dc00180800745003bf4800c08000a70219e4803c1737fc00120800dcd04d478801808004432ad69880020871ecd00004c800408044d700e0dc8006080040f0039908080b6a950006608057ef00469480460584b8009c08009a900ac8080840800067080019909a759003c08001c11530008098080e177003e9080b2080064d1664f4806c0800035105d74803c080254f00102c808608020ab012a90807608038cf05a26480260800e09007f5880fc08007090041e0836c08008690060e880100800853044568802633be34035a,
  0x80048b00d0d4802cc5b5ec0006080cdd3000668800a080321702952c8122080007104b91082d0af0a50013808ed26b00004080700802653013c20801a1e4754002209e291100001880300809751009af8802408f4c00048082dac90002d080fc28d0b800ba0803cdd00ee7480d40802a6500080c80ca082bc2b00040881f2080023315714c804e101988000e080093532cfd4801e8e8010009c0358a8003401e2d00002331cdc002808156bf0005ac801404bd1c007e545b480156080bc3300017c8156082349d0004c0801625fc5c015e0646a8027a0801e2b0e43b480600846cc0062039560003a0800b11001554804a08262d300008880b40820b3d000710822008009d903bcd08014081f4150009b8804208003cb1426c4808a09f7f0001008010930047d080027c66f4001607abe0003c080107b162d9880260ff24400040802c9300e27480f60801d531ac4a881a4,
  0x800dc703afbc803e194950007826d260001e082b7770001648118cb606400720814ca7000150810e08018b9004914819208005095198708020082162f000350807e033994000c19cd8c008a0820b6f000ce880360803037002e4c804c0299f400423a0c20005a4feb64001204bfd8007408072e300ac60802e08003134c13048050080ddbf007984800635144800180699f800a80801d3f02e208803c083c1970001a080b403848803820815b69000564805c080008b01a92482a63b51f002104d9cf000160d9bfc002a0800ae50023d08026080029300634c805a080068300dd90801607374c0008081b27d00132480300af844009a01f740004208006bb04efcc802460816c000e04086800642524b000020802ff501807480640800e7504b474803c02088c00200826b670000ac81380816403000bec80220826f8003e0e761c0028,
  0x83243b00087c801a7b8330002408b5025000088809c08078fb00cfd0817a0808ef700086c80ca08079f700bce884be7f58d4001e0800517036670804c0801021029bf8805c0801d350c458080340440b8003c16536000080802291042a70806a0598a400b0032c8c00043c801c0048c3b61c000c19e62400920597e80004080045d04e18080fc0840cf30000a88006080006b0bca84805c080169f00e444802e100a580042027a44005408056830047dc800e6f1d6000ca04080c006c08002abaf0854800209fc70001808051e300038080460811519000984809604db3800b61108b402440800fbb00918c80cc0803d2d0007ec80680945cb500003480400b0154002426e3ec0002049de000340d4598001e3ab534003808207ef0001948048378dcc0460080439302072480de138780001a05d16c0024149a8c001c,
  0x3b2584002c0e9ac4001e08002bd0803d8803408006470040b08036a4fa0c000608041b705575880540800c83894cf080600801efd047c708012080737f002c7c80187c026c00029095d8001808016d3002048808e7a4c0c00120803a6700eb688024082533900024080b40802e5b08269880fe08f7bc017e01ed20023018b000004808037a902c0508016bb824c0008354a24000a5612a000629f29b4003a08013d533d728816e035db4000608000d306db0081e80493d0010008047fb020e50810a080089b0026d4815c08002ab826894809a125f1000300807381000c308014686578009008002810319d88012370754001c080010f08001510152ad004427f60400281c3cec01080b685c009e08007370e4728804608095e3001644802008af43b00005c801c08001eb0095c4806209310cf000040800607baf401c00f9ffc00061e3e880072,
  0x804aef000654805c776e54003008050450136b4822008013930bc45480b008000590506548034082496b000f8484400804be9005b7c810e082c9b900037080300803707077390802208024fb003144804e08013bb001950801e08007270973ec8020091c4c003a08082b10001e0810e141c84011c6fcbd40012022958000601cc1c0016080748d001ef0800208007bb070b8c8082027618005a05412c003c02dbc401dc080263508afc4803602ac98003408005cb09075080120803bf5007e6c80380874f3500003480e20804d2f0190088008080003d0d353882e265c96c00c60801a35009e08808410739001980ad9c0000a407394000c4b9a7400360801003391488809c080004704b0f0800c0800b51166758800c0802ba300084080087ab81000846ce7b800f07d7028031208058a3002a1c800a0800b2d034530802a02151c001e0805a0d006000801e081c1ad00078c800c,
  0x58a28003c0e77b00008080091d008f6080123d69cc007c08009ad25fe9c8128085636300006481cc01faf4000c086748d00015c80d40810ac0022221b08001a27d52c004c08d75c0014080d711000884803a083306100021080420801369058a7c80c803d264001e08026ad075820809608008e1001a4480720800ffb004df0802a0800eb9005974801e2506c0001c1585f8002a08015f700639c82520fee500128080002b08003fd0eefc14052081fac500009c809208004c7062018809c08000e509b5c0805e08007c9004b548194080035506c70481680800ce500b6ec802e08005d56a0290801a080025708005a700df950028080019100c1a4801863ccb400de0818c7f0003c080a2d06df4003e080033d007b80800a0a7d0c001808b1ab5000024806608003cb4c01d0802c09c2f800b40e785001a808020c50155a0800ca951c8000c080003b08f79080020371840004115d7c000c,
  0x6272800660369a4001008111710026dc802a0800e4b03dab880504e5188002208120e9000da480d8080021d0800259006a2d003e244808004608be7bf00009c800602af90002a085026300021c815608065e301be1080480802b13046ce0802c13275800a2080094f03b074843808015170034e480ac08e06d100002480301821e400904768bc00b407422c004a10c5400072080204705699c8028065c1c00320826cbd000158804808011c3014af880100800f4d0617888012080ddcb000264801a092a8250000208030aca7400076579b1c005c5f21ec038a08001a37af5188126080076110374480ba05a518001008011a50063a8807208009893b366480c208008cb660c4080300c9220014e0804bb50031a48344080bc03008aac8028913d04002a081a6ff000318800208006cd004fdc8004b02be4006608000b303354080120800dfd092424804808129470007bc802a080224f000e288048,
  0x2944f800200ad4d69000008800a2f8d1c001a0604a000720af6e400b20f5e980026080139301322c81da0800a1f02f4e881840803c01000e70809e086c62300006482ec021a44014608078350004d0811e1ed3a4002a0803e7700156080fc28bf4800140801aff0090408072080035f1d41e4801e0802225145ba0800a161f04000e052bb00046527e44001a0805689006cd0804c0807597000828800e0800e7d00e8848016080006d04ab50801e080060d31cfa48072080a529000bd08044083271f00005880160f8c1c004a0a114c900000880420e4eb4007e6bd578005408009f780edc084140808e8065a080035b034fb480120804f6d0007c080880800409569a30800c08006410044e8805a4df79c002028b74c001608bbd1d000048800e021b8400400805437018edc8002090868001271f2c4000a08001af080079d0085e1000c038aa800080801d750018088030,
  0x559b8003c080222b087ec08030080013908001af00fbe100360e6b1c01ae080010701f66882180806caf007aa88142080023304898483444b7cdc0006080065b5d1f90801c080110b004bd880120806ccb005154800208001a55bbc7080a004f5f0004808028bd013fe08120083cef9000060809808008e902b8b0806a080229f02a7ec8002080f877000428801e08198bf000d9c804e080002b065900801c040ba8003c4bef70000204afec00040805efd0011c4804a8992d0002e22b7ec00800803ae1008824801e0a467d9000008802408004d5143b70800467a9e80588146aa80320080552b01c178804c080071352db2080303ebc800050080469d001b20800a08a751900002480022bcfb8006408008690738008042080031d554f4c8054080004f08000a333d2b500060806a4b000258800222616c005a0800509004b70804c02284800740814aa90000b0803c0806f850007188006080078b00e3bc802a08022670013b88028,
  0x3a2f00048722820001208017d50392c4808a0800133080028d011da900fc4f191001048f4e1800300801d4104aff880040816f6f000480803e080016707dc74818a08015c115ae90800205df340036080004923dc8080c43a27080030080003d045cd8800e08000610834f481660d0c50004401ffd800280800c83004ea8807413ba10001c0800611004788801e0812bed0007ec80560a031a1000010809c0801ee310779881840800125080017b122e5102e402b76800280806f7d0002288020080c0290005388018028d0800400800557003348805c0855a59000070809a0803dab00a46480e60800cf705e55081f0367830004a01c0940028122bd4007e1fa610001e08013bb0017dc80440c814c01420800d1f025488806caa3f100024083ba2500031880b40933c0000225a60c0016258b100062080311900733c8036080017b0189a08078080cef5003d10804c6b9ec80110,
  0x809161000520805ebae4e400181e5acc010a0801613012820806a11c0ac00260802e330739c0803407cb48005a030b94004a081799f0003b0802a029af4000a62a31800d40beb80009c191968002e08063e90036548006080024b259860803608419ef0000fc801808185ff00023480a2171600006e080676f0198ac850ab771900046080028d0057e4804e08002ab1337288014080741b00cec0801008001b11bf7e08008058c90000a095f80f00000c80060809b2f001890801808131c500024080f201aa4402760edbb001200a50b00006080157d001544800a08002330364b0805a09fd5cf00000c800c08152c900021c8036068778001a0801c33000974807018ed84001208000bf02e4a080080800de7006cb0808204560c003c0800cc72f4b3480a4080445100119c80d8080667d00191c807c6528fc0078253ddc044c083fa270001fc804e08002d7015e008028,
  0xd12e340058097824002a08000ad08007db0212b9000208000c1cb7b3c807c08005d52bef5480a20d6038000e08002d7006e2c801808005bf002f5c808801c6d400960800b6f47ae70815c08000e5024918818e08001670b002c801208003ad004328803406699000260c1e88300000481d80241bc03aaa2bd2000480851a6f000050801847006000ee08002d7009fcc801403c61400580803f5f0010a480c80327bc0012080d0bd0005d8802445d430000408001a5019f088018d03758001494643000061162fc0082080151f027b40806006a080007e08017b3000bf481d69876c8004657fb34000c0a71d0300000c8024086304002c5278fc001c081719d000834802a08023330377e8805008027370069b8803c080179f001d5086d208415c90000a480100801a89026cf4801e0800419004d7080307fe2100014080f8470001e8801605de34000604ad300068,
  0x8004cd073a70807802e9e000fe08f8e400160800a6101a0b8801408371f500019080162c205c00fc7347e400ce0820a11000910800402a1f80026b6521c00160806b110007b080d8080c49d0001e08008168c10000a0800f4f03a2e4804802f88c0062178328000c08033d301c930800a0906a1100003c80201aad0c0048068f6c005e0800e35011070801a3964f400ee031fe000b00800a63029b4081f8b9d8b002640919995000038828e0f0e8401a4080069d002c2c808208007e12d4aa0800c375168003008006fd1f654880060800c25007464801208001b705a9a880060802ec1000ef480185b5ffc00020807e410003f8804c08000f1317220803c08015b501e8e8800c08003cb005c708014617f48004802b798007e08014d50066948054085902700004c816c01f41c000608006d315d9508006b4fb0400a8334ac4000c0ad5d40020,
  0x80042706826880ea08016930016a480ce74d44801e092f7e8008e02de34007a63b288001008000532abef8803063e478000c651030002c08011a1470678801808007b54715c8803408001b1304800805a0807be900425480c008004690036cc803e25d0b0007e0802a8b0630c480340801a21000e948012046a2800300801ead004098802a08007c349c9ec80980826aa30003ec80ca087a10100003080423ecb8c0030062db40272045778011408e8a0000a0800a635e6a6480ea0800eed38e4b8801232649c000c08018df04a78480420831e1f000348803c063240007241e17c0290081b1210009c4801602595000142ee058003408059f5011b80802cc7e788000c076430001202596c000608013693220a0801c080028700e2f8800603f3fc00560aad5000401e30900066205c74004a08091510003d085da97e4bc0066,
  0x80036d0800653008989009630dc140006080071300645080b6022c0c00c408001c901529480aa9def98002a2b14ac00045426dc003808008ad0081c4801608001df02a2708006b158bc003e08740990000288016133fec001208043b501cea8809810917800c40801c730856e083fc1abcc8002c0801147000df08006080271706460c80340819ad50001a48072063558001208006cd1adf84803814ad1c002a080091d005050807c080222b0025988056080063d9862dc804008012bf000f6c800e1aedb00358409620000e08003051867cc82080808bd90005f4800c0800175c7c644800e0e0cc0001e5532c40024107bc4008e08011591f24208044080020b2a89d880ca09de39d00000c8002463d00000609dc4c005a08aac0003008063050174a0804608104450007148002081209500041080160809cfd0009fc806685282800e008038dd000bd880e20805035020bec8006,
  0x19490400680578e40048080249b00871481860b95a0014a080191b01e94c836a08018fd006fa880240800c07004bf0800808003b90093e080040800ab5003dc8801e080062f0221f4803c3943d4000208059e9008da0803a09b97c001e27f810001e080085d01209c804e080062b00cdc8801e08004bd3e565c8068051a6c0046892500018c08006111c7028811a0800cfb02b7948012088c6e30000f0809808247af0000e0800a0349bc003e8aed1000a80806c77003f808066080f96d002cb4802e05e998008408000bf08002830e13f1002a08003b96762248038d91d0400160ab960000205dae4001008005c9006aa480300a2998100000c8014080013d0f484c805a0af60003c4081027d001a28805ca213c0000a080214900d4dc801a0800d810a38688048489178007808036e90130b8813e11b4e4024408009eb002184804a4fd320008a08007f70238c4801e7222100034,
  0x8001a313db34800425212c005a020628007808005c900526880300807ea7000468800208024a1018eec80a0607cd4000e02f1b8000608070cf001774800408000490a6aac802a037c80002a080193300c2948026080010709b320805a080020b0fcecc803a080074f003378800e081618f0000bc801609a05001040800067126c2881720c2ea4023008001eb0089a4801e080059500cb38802e0800443080065300738d005a48a1e8004a0803259011af4804608005a7381b58808a0810283001074801e5888e803000808f69000528810e090794500003c80980801ead00633480304f04fc0012230e28002e22c5b40050b2f5bc001008004a9438c6c800801fb8c00049fba8400c808047c3002434800a08004e10156c0803c0f6768007a0804dcf0004fc801208001bb00a790805a0227b4006a0802417002e9881283ad458019e08005a70a88e4803c08db57b00001c801014daa4003c,
  0x467a40008e0800da30090cc819a174890001c080448f000d6880b67eec1400c6046cc000104e7ce0000e085814100004c80a20800089242b40800408002a500a5488042080080546c02c807208080f5013e308108066b40000c40000035c89e8c0ba2bbf2400320870de30000508018099e60003c04e2d801d40807211000680803c11c968001c08991810000f0800c0802aeb0b28d880240801fa50024f08032088bded00004c83ea0342880138080565f005b88821002f198001e0c010c0052020ef80060080159b000af880360800599016dc4803237bf2800e80804ed101e46880120246cc001208002b300d7a08012b2d0dc001e056640000c08106af002e68801204f6d40002080803f0002808054082a2ad0003f88064080914f0047d080089a9d000046028b24005a082102b0000c081f4080065302e9b882860801f1b09666c80b60802f6f0240e08186,
  0x8b7c8002e76425c001e22089000600801d631b3a5080480800a9300a62080a2267b1c000616adf000b40800089080009701bcd90062056f6c0070442014008a080015b038d90800e080127d01229c819801cffc017408004bd02828c80880803c0d001d7c807e080003d5e2870c06e0d7594004008000d308000e347a60d00385eeb8c012c0805d4101559c80ae084bdb70000b08054080c4f7000448808e0800377021e04801e2648700030327690005a0801a2f00309c801e0800209d0fc2080d819b75001221ca93c01601b9b1c00e6080004f080006b03502100900c128000a609926400200b312c002a081ede1001520801c21ff78001e700b54000c080f30b0008048024080008908000d3034b0d00300812a370019a480660d16a0019a05ea24013e5088b002e608012df018d44805435ec5c0008080a94300021480280801a2d04d9c48008080079f119edc8066,
  0x800bcf010d408030080001f0c53a08086080421f03637c80062ba728002a07904c007e080219502588880160800a7b001c5c800e383b70000a080115f14dfb4809c423984005c0800bfb37979c80a620b9200018019e90003c080083f02dc78805a097c8c01be080076d004e8882c2080a3510083dc801a0804c0d000730804095397000c60de1ec018c06834c00240fb9340044340bec000a02ad08002608006410023b480120815f6b0007e88006080e8a50007dc810c0800907022a34828a0c03e0002a080006d08007e1032b1d00360800d6912e7e080a0248b200024080fa97005058804481bc90000c28d33800b22eb1bc005601aae80010080c77f00280880380801acf011b4883d80800aed285f38813e080c4bb001f9c800613cba0003c0802159063818800a0812b6900134480060802f090371888012081444004e080012501b198806c4643700014,
  0x36594003c03ddf400420800a630097c880b60801ff301b224848002045c00f00800b2d0324d48016080316d064d40806c0ab3a8000807d938003caf5aa000b87afcd0004e07f7f4009c0c4fd40042cca338008a9309240042080000b264900802404da4800b408030010020108012c94f44000c2efac400540801b3100449480060280e0006e155bac00420801c2704c90080120b785f300000480246bf12c00d2081268f0015b0826a080008901a5dc802e35b140008408023dd007e188030080749b004458801e2f8a4c004205f32800f808b6b80024080085d007ea080460804a2300651c80981ecb0c003412270c000c036bf4001408f9bb300004c800408003d7cf855c80ba033a8001b26c778c00ca080018d011aa8806203329c052c082369300018c807408000d3080019101276d001801b214000a,
  0x82a4d9000078819e0800b1b00233485f01db6ac007c08007d304fd048066280000534276880200806a75002b58800a08000d355992c80500800c1100f34c800a08012fd00b0a08066057f0c002601cd98000a0801b3700d29c8026b27ac800040800119012d208024423c18000804a66800103576780060082c22b000078814a08001f708003d1013f75004a081c57900034080401680c000140a681c50000088054391d30000c080738100fc38803667579c001e027e50001e11be2c00720801bc5025f1083d208006a100710c80b8080efdb004a1c81f80800d0301a37c80b60800a6102b660800a080015d080017501b2c5002a080183500295880742bf210002808009491461008038144e30019e08006170928dc800a6b934000360821ac70000cc802687d13800641d7cc0000208014450013e48084085f3b3000044810208008ad0442708028080089f099120803808000f1184a30804635e5fc0018,
  0x800989007964801008000c50138e48078365d6c003e26989000821028dc002a32632800680918c80010080d643002898808a03792c007a080127340958080120bc684001e0978d41000020800a08010b10833ac802a7dfcb800060801e950258b48066028ce000060876123000174808608f9480024080033700f98080102f45a000540804e37000d0880aea40fdc00320800a9f053a5880d21a1ee40786d90348005e3bcb74006601ddc0001e0805b0f0007d4803c080349706c54c801a0806e890002f8801e0801949010cfc801205c2e8002e49b42c000616c830000c08035b7046cc88008087c145000028802a0807aa500091c800608085eb004778807001bbe80054236100003008038d5003960804808008150e21708054083398b00022880140804a89000940807e378d940054919abc004208013af0192b8800a023ae4007e,
  0x815adf0006548014080bdbb0018ec80700963ed100000c8038031154004808140fb000e7480340800355093054802a080001f080059f100981000e08001eb034234804c0806e750140f48060080ddc5004164800c7a8cec00487e3d14000e08017e100366880960800b9312c4848070080e04500362480360804eb5003c3080e06d43f001ec08004c70d34c8825808005cf018808817e07ee4c0170bee22c001617bf800006198b1c00060801d7d006f48802cadadd0000408003b91855088096080014b080022d0857c500aa074588000c080158300d51080b229436c00140c1fd1d0000048012080f805000dc0813008000b303b760800e04204400340867ba300003c801e0800107042720802006352000480aced000d8935620005a08004bd03d66c80182ef90400281d1f2400aa136aa800125f798c0096080022303c0f88012080a71500d78c85dc08019db0639d4805e03333000aa,
  0x81fc270009b4809c086001f0001a4806605f598000c0801fe705cb50802c08032cb05a9c8805e0800eb101e2ac801423f594003406c3fc003c4f7304001a080156700262080180800bb90fc5b0801808004eb03c20080340becf8002a080056500db6c8008b39b9c001e0c35c8002808009f71550b886f26f99bc01d21828e000f808001cf080026b02b81100486b056000642bd2f800140800b891aa2b08064080d4ab001038800605e0ec000c03210c00240a5f7a700000c802008020ef0031c48012681e9800420805aa10128bc8012029b90001664d7cc00300ed4ec009624a12800061fcfec00d208013df02ef38806e0801ba7073214804021d7f40062080fc9b000a78807808005b3006748800c107e60017abb3fb4003a1a21b8012e35b3e400ca080013d06a6388134080037101612083d8080050b095030817a2e4ef4001c,
  0xa0019700000c80140806dcf00054480100816ff90000e480248ce68c003008023d50024248018cb499c00200804f6d00110c8018d7af740036080275f06fdc0804e26e864006c0720ac00160800d810bcca08048080dbcb000630801ab97124030417622c028208000df01a0d080480801f390813c0802c0289e80060084f363000128800684ae2c005a08004b1016be880300800b3f002cc88096082e97500010c800c080300d00233c803c08000e900f35c8064081447f0005dc804e06bf28036c080006103879080a4080222b003218806408343d90003008002086406f00010480341c4f4c001e080163d11bd588026090b0d3000014805808001a5aaefd4800209a858005408121250007108028080042d038e20805694afd400220805ae5017c7080320808baf007a3c80b497fcb401a43ca8a4018c10106c01fc055c1400cc02a084001e08008ef065718808c13022000ca,
  0x84a88002e6ef8d4000806586c0046108d50006ec2cc4400d60800c890197888006080285100692480980803e2f000514801e14b9f0012c022f8803b8129708000208934790000c48286080016100c378814c080d23b0001a0800608725400062007280022083607f00045c80388d1034000a7b4740003603b1e40006080006b08000970ac489007808010b1000eb8813e0802af100062480de33bd600044081495300326880ee081fb3100012c802c08002dd0689ec80180804511003fc4805e266a1800380a3b98005a08d291300007480f60805a29001b9880820803749039f9c80f80800257006ca4802e25954800d88bdad8036008013d902bb78803c05289000320684f4002a08003cb006a188012b4a7ec0042080009d083e10801808258590003e0811e080610900eacc8344080b327000244802828df34002608041f90069408004080025f007068807e,
  0x116a8400680ab27400280801bf70538ec806e08012af0032c080540800bc3001ca8800a0801ac90f4ee4801805e3740030063bdc00a2085799b00027080980744800010080008b065d60805c0800d81038578806452f3e000660df95c014a0800e09036780828408ba2d70000388096025ebc02520b23a730000088150067a7800a6021d14002c20958400a208021e503b06080180800cc7008950800408058b50003d8801e080dd390002ac803823e744007c3b9334003e0c7ee8000a082d340084643f440002032858001c10c8f0038632086c0028266004000612a278000c0811b6300015080260f5fb40226080024b091cf881020800b1b07884c806e0802add006508800a0803ae10008dc807408022e508872c804008b988b000024806608019451be6d081341a99f800161a6b5c000eb54180003014be20000c,
  0x8001335b9928803c2bfcd000340801f0f00f438800208004c1558a1c802e023328009868eb38000c0805fe7009640807691c92c00143e81a4003c084900300008c801e08006530f9038804008025bd0928688032937a5c0042080a427000af082bc0800017080059516e10902940557d0004e0800f95023844805a080c88d0019e08002082bb07000b2c801e080017508001e704af610016112554002a01db200038043f3000362484f4001e08049e50113d880e408001cd080032b01760101c81fc3f0004c0800a7f5d8538804408062a500025080164a66c4005011d3a4002808007c301704c802408043f100102c801e08012730020d08036080156b0c189c80bc401c24012c080015100f314813609a5a802cc47a4700042238cf4003c0846a5900016c8046080025102c56880060808461013a4c8030084b4c70003b48020080289f0dc94c814a080123109797880e408023450a74a080489d2dd0000a,
  0x4940400078081bda3001470802602116c00ee0800cbb04021880a208331e500005480c608046d301d628805008001bb08002410564290070080340100d8a880600748c80084080899b0008708192080704f00569483d2080055703b8f8800e01c79c000487ad040042080970f00042081c8080035f0303908102080075500d3148020082c6fb00008c8018c242d400300f29e4000c080015103ce6c80100800c256f075c800c042ffc00740a2974000c08000832dd034807208005b3021cb88006093e3830000148084182614004e7336d801200801d1b002e48809a080202d0447e4803e16ac08003c07c0f0000608012710bc00c8046080045d06d99880080809283000188804608018d7002afc800c0800d3d2b6a4c833c08000efb50b54807408115e7004afc80ee09ad44b000018813208027b3003c6c80026cb38001b00224e000be077ea400260804aed02ad7880fa08004eb00387c817490c594001a,
  0x800ed100180c80321c14380010646db8003c01d9a000140805d0b00300880463968dc00540eba1c0002080d28b00400080420fdb74000a08004c7007a58802a10736400e408000c70bf07c810e08038b700087080440811695000aa8853249811400740199fc000a080024101750880321b211c008212e5e00036080496d0003e4802008357ef0001048016109d88002a34a43c00180800617002a3c800e080100f005b4880520b11ec00682902c4019c08001991a21c4806608001f3033ff0804408009a30200a88018091d6800462eea5c00600817321001824801e08000df0ab09085ae08089810001b4800652c2680070267dc8005a08ad4400ba08000e52d0e408020019a0001440801381000ec88012080bf33000694801208139f1000af080120651a40010080094d00321c80300800aed00764480440801ec704eee480160809cd7005a48800c,
  0x11d28800180800821022d8880bc080068305866080b808321f10002708104033028008a07c32400282c091c0006080230b036ca8802a080071fd4036480620735e000483211d0004e05ed2c000c0806d0f001aa4803c080002b08001d308f85500fa09e0700224080da05002db880720800c9100d574808a082705f000230839c0891bcd000038800a08044fb00b094804e08000a7044328800c08016150023108036080043f3f6414800c080016107c3bc802a123a0800a208006830280a48122080c34f003cb0806008000a71137d08018026620001844c630001603bc7c0066080ed410015d8801a0803167009764803404511400360801093018210800604da6c003608037f305194880600bf0b8008a080834d00141c803235dac001e608396e90000c480102f4cfc001808007f734b684804e4e24a8003c08011a51858508074479a9802820800ef90028dc806408004e10032dc80c0,
  0x4b3314002a1075d8001208042e300065c804c349bb401a608001af01fdb082a0caa110000c1545e8001e08015650050d480300801d7101dce4834e0815a5100010081746f2a980028080029306a4288048080055102b938804e0801c3300882c807208017c9013068806e081d58100055c803c031ebc0028080637700228c801e37765800420801b830cf6fc80022e2350001628e83400240800511003e9480300aad3c0068080048b015634801208243cd00101880040ea1800024080050b08005cf006889005a2fb5840002608180004890f7d00058080089b0f1ec0803e080023903cf2c838e08004fd3d89d880ea0aca98500000c826401c0d4006608025e1000e40806c0800f29006798819e44733c00a80802440050025c040012080037119f348803008001c10d2d188066076a5c0016d6fbc00002ce2574001e0800cbb006e80804e0273dc002e,
  0x80227300dc9c8010087a56f0000e4808c0801949091aec85923765900014019e3800760801459001ac48020065824001e080adff00154080f0080028d9fcc20804e9fbad4005e0360a8001e0801c8d006864806208003fd0093f880644e3cc000020801af3000ebc804e01c16000b20800745007b3c81946ea61c00060805d3d0042c8807e06184c003a080071f0889388020080191b001d08801c1db860004e0874e8d00012c804eb4e9580072080025908004fd007a3500062945e8000eb408bc0028080022d00dbfc829642ca6001140801583001108808208012b309cfcc807a296fc000ac0800107361248816208060bb014d54828229df60008a080b1bf000ccc802a08007f70b8c688026080050900608c800a080080f004188801408634330001108028036660001e01b72c002c0806023000524800c265fcc0046090f181000048800808002230e5888802808006a30afc98806e,
  0xc3e580030a871b80008080d8370002988028080002b08003ad0a0a590006aa35bc005408007b50024b481fad34d50011809504000d8080e58b000c308020448670006408089fb0007988012082657b0000b48012080050b0177c080681df8f00012080049d00611c802a08001e7018868806007b508008e08003975076fc81ac080fe6300021480f0080aee90006148106080307906961880a815232800f609a53c007408005a700727480160801d2100097880300318a800c0092c280050022b38026a25c7cc00b41b3adc001608031d50042608006380e2c001a080045506b5a080e40eed08029a03bddc004c0809b7700066c8026751280011e08011390039b4805c0939f4000a2be7380032798074011a5d3e200178080010108b59080366bcdfc00127850a0007808001150f195080020576a4002e0802da90014d08032,
  0x52068005408001b100ed6080022fc554010e0805a1700238080060803a5b003a0c8096080009516a6988022080045527b0f480086a43b4000c143384004008109b7003f9c821806e57c001e0220f0001e66e8f401d401baac022608001f701fec08210b2b06001d44544b800380800e5d00fb98800a0800581008acc805a080052f0acd408030080007f035e2080a22f57ac000e08004a3249100802408001a334e238800608012730f3a34803c132c5c0012b15d1000100801307001050802c27f7d8002808023bf03424881380800e950042188276674a6c00cc080067f065c7c80060800f53228fa8806608008ef00aaac803e080f97100010080540806f4d0043d8800c080102b010f40800c075fb8004e0801079442bf4803641ff20006c0e76c8009cc375100150080152b001550825c0be5180024081a2a3000ab080ec0dd42801480800773c289088018,
  0x8008c318513080180802065002700801e08002230f917480083c84bc0034080eab3004ddc80200800d8b05c63c82a602b9c001c208109670039dc807608008db0825f080300800959009f30801e080831b00839480060800a7b0ddfe880140803cf1000880803a0e4a440026080015b046b4080b222bf6c02ee01998001da08000c702eac480200cf5ec006c080206303376c801077d4140002080a39f00ca30805e0a8cc7f00000c800e08004c10151e880400806f6100247880080814e5d00129880360d58140010080036d0a7094802c76bc640024081def300175c803408000ef0799bc8084321c9c000e3891d0010e0806401011fd481ba2000005b14560817008000c127fa0082e80803c1700079084300804de101e5108014081762f000f6880044bb0a000184efc300044080039708003ad01a519000a08008531113cc80200813ad7000214801c01a5a4002a08041f90005e880060c41ac0006081023b001bf08054,
  0x827ded0000a88018080015d04b76880481d2c9800320800f7f0932ec801808025cd000874804608179bf0000d88042080118d0094d4800804087400ea78b98002862c20d400e671e4c8000a0801ad704ed5c800c8d69cc00a408074b101888c80060805bd50034a88036080109119474c801832f1c4016cb2ebf4009808004ff0e9c54802404879c00a2083f1d900050880fc027d0001e6080276d00337c801e462c38001c0802aeb0a6740809802f5d000040bffe80060080b6d7000258805a0808047000744801808000290ff234801a441010001c13a7d80024080349d024870802402a73800980801d410523b880600802d1d01689884d4080230b0d78d0808808051df0021c080320802db500b93c8022031248002c082646d0005c0801608c135100003c801409cdf6500001480040801979006894804ebd727800a8080003d08000b303b3590072084d9870003b4803c08051c100057c8036,
  0x801ea10b519c8034080465d01c9bc80720800b6f0e8cc8803833b738009a08018d9017ea4801814b104001a081112b004c10801208000b3179414c006025160000a080023300bd0c801a919c88003c08014b7013ea080424e7eec000a080132d00a848802604bcac000c0807de900026c802a12e470004c08005270030a8809c14afc001080801bc5004b3081ce080002f069564808637a368008808001f30109c880f00800bcb0057a884aa0987ffd00000c806237400000240844443000038803c08072b30004c0800618b444004208001b7051a90803c945cc80004080043f1d5cb08012acf86c001a08005fb0060f8803c2a4ee0001863f490004e08008dd00251c81a83c18cc004433970c001208152a500318880340a233001dc080064d00baf880060244540006080020b0092e080820803b9f00d3a48054a840a401da0800a1f009900809201be3c000a,
  0x807861004554802409abb400440800b0300167c805a061b0800520800565005dfc80020801273022a90801c0802e93037488802c0800959004b80804e097081f00001c800c081de15000cdc8010086c91d0001a480024deee800be272f3400120800199061d28806283fd8c001e02e438000c080169f12dbd0804608000650591b4802608075a7016d0880060805fcf0038e4802e0801d090077108258080001d168000800e080429d0079dc80ea081683b000310805e08000b534758c80323c66b0005a080032b339b9c81c0080f7eb00012c818e0800dff04e1a08060080015b080017505c4210042091091700001481300800e6b003b94825808000ad01e81c80321db3a8001e0806317007ec4801c674754006608f144700001880180800061b5a7d880200863f800160802cef01176c8008100006b11f5e48016068c10039e081a6ff00034c82f208004e14179f0808a080009d08001253cb43d0044c5a3d4003c0801b7f01d0bc80180814f8f00100c8024,
  0x802f090503a0807e02aa2c001aa5d970004c08000c708006b90198490054025e3000300807a5f003690801e083c1eb0000848048080127104aea48050080063d0b621c8022082f43d000120802c419018000685dc6c003c55cde402b89010e402700819513000224842608002410d9e68800c94523000660804be902933c801c06a1ac002a1049b8002661b904001c2f4a2c006c0800cc711415c801e0314a0005608017331b5a4c80580800ef90086f4804e0a6068000816c528000483a5d000120800265006aa4800208168d10000f8803a080009518117c800c08047ed01ee6480240801db70dc6ec800e04b1d8004c081b0d70008a0802008002c5010ea080d00445800786094bd39000024801208007ed01b870802008022390be2b080040a7808002cc05dd0001c08013ff046ed88036826c740042067ae8006e0801c99000c448096080004908000df369e810022,
  0x8021b30050408018049b90002666cac400480a8314002a27ff20010c080c3070009788012ada8f4002617eb38063a6cd16400080800e6b01d204800408005fb4ddf9c80120c193800960801a690aec0c80240929a2500002480141266d4002808040610068ac802c0801d75064c04802a083b905000110801e04c4440256080fef30001f880620801b6b012d54804608001eb04ada8806c0800233036a8080143a8968004824b288005e0801ba7004e6c80146634fc005a0811e3d002870806a080035f08003fd009c5500680aeea4001e08007c90c34308022080043f145344802a0800463041e38806208030550228f4800a08043cf0025e080f627ca7402a840eb5c00be080637d00e958808a061d0400aa04d74003960801f0f00f6048046576a98006c0803e6501a3d080240800815030dc880080c419800160dbfb4000e1bd79000a0080467b0074108018,
  0x8013df19af2880207ea37801f208003b902989c803a01bb40002a0800b9b1ca19c801e080612d003b1080369f4194000e088e3f30000688024021e2001fe08006d91357948198297a3c00700800301208ac4807e08001fd00bb088048080061f335688800208000b308002230b53050006c21d48002208053b90029dc806208000c7019090803abec38c0030080159b0060b4807208000b3020268808008001b713f2b883cc0801eef000b20804c096401b00001880020800b5104d594800a084b70004e0fdbcc000c08000590acd6480120502c8001a5c0b040010ce0d9c004e037a880002080051700440c800a0800a5780e5308032049084001c08001afaf686c805c054754001208024050636088016072eac010e0800167080016f08d27100320422d402264978200176083442f00013c806439750c00060a6fe00008292c30001008029f3008f10800e0801bd10c8264800a,
  0x80ac9d000f28801e08013810655f4801e0813ef1001ea080660800d8700ab1c80160878b87000048803009e9e80102080902300119480082ae4bc01ec05071c004608030850015908012080031319494c804a338cf8001c01e5a00012c3342c008408005e70afc4480180c962400860900529000038805208011e701b1d480480811b31000ccc803808043e70044cc80e2080071f0136b081520440bc01f26bba4801e0043a0800160800125010494804808010a31f8f54801208006df010ff8807a08005652f4a8481960801ec5002d78802c0a99d000a608001d308003970301ed00142dc4f4006c080075702665c80820801b2f0067e0801a0305ec00240800ae5002d14800a080060d002850803c0822855000078819a273b5c00d208005ad038e008250080263b017460811408009490f52688006080179f00adc4804401b32c006032266c005208000e901be4080300800139036c60807408044bd0016788010,
  0x800167020c74801808003b305393c80f6084aa5f000050800a08001850ca83c801e0800db70032a0807a08013930186f4801025f764004208126ad000f488006080110b263ff4800c66f9e4009803692c014802c52c007a080788300077080ba0a13ec01980800283574bac866c08150e900068c80640805b6700aee48006a6d8e00078130950000c08bbd1100007880360bfab4004e6e09d0000617cd6c00060800fa30021d88062080e46d0027f4803a80a0c0000809aba470000108022080478703ec1c8024080d4890012cc801e080070900b3288014080241703b0c080880811a3b000270803608000b34dc454806e0801acf0a20c8802a0800c110025e48160080115f23835c80260827af90005c8805a08005b308aa0c814e08003e500bc58813e517c2c000608006b91f35f0800208016a9000e9c8018080011500f404805808014330087cc8120080448300549c80fe080020b0800511013b71022682596c022a08008bd0022d0800c,
  0x82277d000264801a08016e1000b308034080293f03dab88032080153d0c9d4c801c0801079001164803e4f7bd0001208002e70064e4803c02ff0c0066081459d000f28800c0809e870009d0801e08308a700059c801001d3ac00ec0a3fb4004208000d30246f8806c0b5420003408034a50106f8803008026f508254880241f64d0000e080065589887c809639d6e8000abd384c00de38cc28001e0800115041fdc802a1e286800b00626f8000c1784f0000c08079b1013e288048dae898002408008ad1c5200800475526800420fff3c00840a1724072208007c9019a6880880806f6500055880ce080021d012d7c802801d04c000e0800bfb12fd10805405f408007008002a594cc08800208002e3011c6c80160800a9900ce5880386aa01800340810fb5003d808020057740003c094cac7000038801e084d04001c08000b313988480322ecb700012,
  0x8010510027a8804250c2a400ba4e1080028a5a82e40090080102b0651148006080049d0800551003f41002e080022d0aad0c804402566400ae08004e10cdc008016080800b0017f48122d3ec5000100802113012b10806e08003d7140104806c40b40401ea6e4708001a08088eb0054dc801c05064c0024075f54006856e43c002804e75c02f60800511080055700926903c0223fa80012067b3400160830e950000788030098770b00001880a4245f30001e080015b3b90bc801e020a880028025c68007e080008308000fb2141dd002c0801c81000d64800a08001670244808002080c4d3004ea4807209bdb110000088018275018001008001e7084ee88020106c8800beb6e194001e06207000180818ffd000a208024080651101bdc880d40803b23001970801608001a59087b4828803858c004e0805e1b0080e881b006d848045c08012730336c0800c080003525ad7880a2,
  0x4f11b800a008001f3087348805a080166d00963c80f008005d506543c806601ada801b608316790001a481ca063a58003401ef0000840801d1b1ae188803001ed9800440a03300036080055d002b6c802a080b8d500031081146c9a5801cea6b5540198020c2400160809b950064b08024080a65d005c888056023c74004e4a9ea0000a1d0a0c00260800f530105408082080018d0173f4803c080052700549c80129346e0000e08087c7000284802a080081503b410802808000c102cfa0801e08fc511000054806c01c31400660800097279f00816e08000650dc3d4811604f8e8002a9d4c0c005e082298100040880240801d7b010fe084ee0807621001774808208000a3679140800608010870014f4800c5b962c004401d824005207a8500008080247f0009208006d371f4003c0806d5d00d72480580993abf0000248014152114003c1799fc000a,
  0x8071c3006f24801a080bf87001dc8804203d05400de080d02100054881cc080398b005d9080380803f670003e080ac0800dfd001158811c08060df00c590824c08146e90006e880240357d002a0235a50003408153af0001f88030adea580018080158f000af880123333cc004e0a2378000c080179f0139e0808a080055d009dbc802c03cbec009c19a65400365f275000060801c8b001bbc8034032e14034e4c18800006080629f000ffc801a082bba30001408046a0d82c000e08565c90000588054d217f0002e0c447c000608006470a066880f24c1e64019099225c04743794dc003808006f115e65c804609be200002087af650000dc801e496f60000c125c98000c0800b6f005cf080060854121000244800408002f900cb0480080820c7d00047c800c080089b01243c802e84dde8000208053ef00065c8034080398302bb3c804a3237080048,
  0x805a85007a64803803bf8c0508080074b005e2c81ca08013c30183f880701f10e800260a69dc00280800a6102f63480440801445078a548070167394001e080008b08000e31673590072a83aec000e080689f015bd8805a07142c001e08001af023ea8800c08000c506f40080404f8180003c61a98800d808024c505fd4880d40804d590018d0803408005f30ced78802c0802635000e3080460800b5146be04807408033d30037fc80280801ecb0bdc8485960e8600007e4b4204001c08006d31543748032080795d009aa880f4133380003e3bdd7c001206aa60002e08022b7001e9c8024ab74f4000e0804a41000b60801008028d500510080260800de504b274806001e49400c40804111043e24805a78f468013e08003fdd491cc803c3132fc0012080016f066120808aa4cde400680800167014ccc8010,
]

theorem S0 : RSFrame.seg 52065143000000 52065143997346 0x410400000110504114000115105001554411155410104144100144111045050004105100544104041044515040440404055110004104040111510541104400114105101054014111411004540551104500145414105045101404100050045404504510100054105045514000101100144150415115001440114551140014400504101114514005014001144110440154005045104004150444055010040104444140500504014055415505440150540155404114504010554511155410514105011544114144010115145150554114110005514541541514014154005105500150554501154455155545510155555114555514545515145555515555154555555515555555145555515555555555545555554554555555155555555555555555514555554515555555554555554155555554555515555555555555555555555555555555555555555555555555554555555555555555555555555515555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065142991808 0x0 D0 7591 = true := by decide +kernel

theorem F : RSFrame.finOK 52065143000000 52065144000000 52065143997346 0x410400000110504114000115105001554411155410104144100144111045050004105100544104041044515040440404055110004104040111510541104400114105101054014111411004540551104500145414105045101404100050045404504510100054105045514000101100144150415115001440114551140014400504101114514005014001144110440154005045104004150444055010040104444140500504014055415505440150540155404114504010554511155410514105011544114144010115145150554114110005514541541514014154005105500150554501154455155545510155555114555514545515145555515555154555555515555555145555515555555555545555554554555555155555555555555555514555554515555555554555554155555554555515555555555555555555555555555555555555555555555555554555555555555555555555555515555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065143 * 1000000 ≤ n → n < 52065144 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065143000000 52065142991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065143 <= b) (hhi : b < 52065144) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065143 52065144 RSData.cov b hb hlo hhi
