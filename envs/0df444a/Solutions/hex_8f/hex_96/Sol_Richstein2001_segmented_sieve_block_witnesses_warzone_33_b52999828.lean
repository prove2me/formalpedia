-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999828
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:05:44.753538+00:00
-- url     : https://prove2.me/submissions/3676f21f-0f5b-4410-89df-8b0354ba01e7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999828. Every even n in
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
  0x8003d704e930803c0800c411191a8806c01e420000c08015290fbfb88050028ac800d203d48c000a080083f076c50804a0800107080020901c2f5002e0800101122dc0824808000a7080010d051d71009a1dd084000c08002c512c30c80120a38c00096080160700851481860e2fc8000e4483ac007e080067f685df0807e37145c00581fd6f400601f3a6403720270600048d30a70009c080064d077b38800e080475d0005d48016080615b015e1080080800047054d00800c0800ddb0069b880040803fdd00a0e080140800161011588801e0800cc70fdf9c80728d288800100806d27000558802c080008902ea20806c080215f0c7768804e080071f032684801008121730003b480080800eef0332bc800a08000b307f1588032cf239c004c0777e4002c082915900088c809608020c5008618800c080106937b5b0804e617cd4008402319400ae08006490330b0805e02a2f4008002acc4160e,
  0x800577019f80803208037010669c480040bb16400f6037ea8007e0804e9b00ea248156080007f4e4680810abf66e4002408008db011dec8060bfebf4002a09f8daf00001080280801a2f1491c0803013b960003c08004d5a70328801808001df65c3e8800e24aa5c00540815a5b0008248204019fcc00cc08192890002cc80a26326b0010e02268400180812ac100247482a008038c9000f64809a08004cf08391080740800083028d98c03408035710048008012020094004e080224f020dc0801e08017ff019d048006038c5800a858cf98014a08793c30000248210219e7c004808010a505376c81280821e4d000224801608000e90293888036080432700045c802c08006236654bc805a0e4370000c066c38001c3d8120013ad79a8c002a284488002201a7e401c424f7340126080a47500a940815c08004c70a4dc880a80a91c800340803cb50274b08030,
  0x29b96800120800223204a74800201bcb0000a0805579027024801e080065307ff80803008008334df8208024080008908006b901e3a900180809497003258805406c3000026239a74000a08002cf03d4a080cc103de80018080006d024558803c080ac1b0011a08018114e100066a3e8c404fe0835e4b00073881462c0f3c00248f39a4000408031430015e48002060bf8008a2d379c003408084ef0010a481040969d75000014801845c19c018c09016400ea080026902f8d88058080015100aea880320622f400520808a410048f0803c08000a3080011b015e59000808001df0328d8801c08003131bf3f0801e080094300eed4807208001f300a6b08054082353d0000a8800216f51c00520e070000aa0f9c94014a365f0804441a17f0006a0800e9500300c800c080050b134c4c801a27c350004c0804f2d00169880a8086f9590000488012080d8cd000a8c806808382f90002ec800a,
  0x558a2000b606a484003c12907c001649adf00038080193300b3608102032494008208014b100172880481b5e68000c072a500042080467f010f74801a0800eb902ec8880881f28b8001eb9229c006e080004f0f2ad080b208002a1039834802a0800347005988804e080059f0040d48018080130d00d4f480b6086ae590000e0801e13b29c0268080d95700012c82b208005d535223080128ffbd400240263640026038818000a0802231015a74801e0809f9100a3f8804808001a500b328804a2dab4c00181fb5ec002a08000ad01730080220805ced004f8c81be028ac00348cb70d0001821e480004808029f30124308004087c403000138809e0802d7103be64804e0b5db00028080003519e24080c80806c7d000cd0808a1d1e2c01680807991000c5c807e08191dd000cb08030092fefb00001080e4088f5630000288106022b24000c0ae84c0006,
  0x80834d012ba081a608069d300055c806408114f50002dc8074083602b000064802a08440bd00011080e80805f6501b9008272bf408c0066536f300058964ce0009808008dd3b3870801e091624004c073a0400540800a6323ea1c802a08038ff0679e08086157d8c0070080030102e4dc800e0802add0027c88046683c9400a408014990012ec8234080dfa3005eb480340802aeb066654806e0fea28008a0800edb3cd5f48034653acc000e1c7480000a09d8cc00c0080010708006c50115bd0020040fe4026a9c06f803d2080358f00117480340c8a3c00125393580020c56f980040080157f1d30b880061e72240066080059336495080426bd35400ba08e188002651a78c00520ee6680038898e88001c03ac8000fc083a1ff000438801e08034d300b9dc8008080401b005e64802808003fd08a9b4801e0803b2101ccb080367913940012,
  0x91cd8000a0800347080048b00e2150018080428300aecc805008001510119bc80120800287082d20812a7b365400b401f0d4000608a85b300001881400800d0f2d140880ccdb0e8003220204cc01b60800779359a90805469451800f80800f47015ab8800430393000380802bfd072ec0805e24d20c00900801bd917ef5c80720b8e00003e080eec900022c8030080035f05b64c800608002dd0062c8808e08006d90454d4806849429400fa080038f03baa88036033e7c001a14e5680036080357d0024bc8016b5a400002c08001fd0d7be880a8080010705621882bc0800647007ce0811008ad93b00004081b6119cb4001c32c544003c02cd6c0012080176305f8808078081aee7000090807808021850ab8a080484e2910006c951378000208000c52fdd84801e031268001e081098b001b1c804608002dd146c7081681f0c20018e082538b00007c80603320bc00b2,
  0x801e1701d7cc8054175bfc006008018d71f55f4804808026c30016ec800c0801faf0bc8ec807204dcd000140801d2301a5588016081147f0008ac805008040a300eefc800a08015b504a8f880120cc9b4003c0959c400360800e1d051840808008009855e0c40800a08ed6400a82890d40002031678005e081c7d1000144801e0800e273199208018080018d093f908006663b6400860812c470034188054189e9003ae080772100b1148006080050b13e54880400800209020c588038391e58000410daf0001808000ad08001a32713e1000c03b80800120801c27000c3c809622c5780024233910003c0817113000fa8804e02d89400a81425e4002608014a101c000815a0801021001a3482a224aa7800060878f4900002c80d80b101c00ca0811cc5000108800205c80c00a608007090042188002080123109916c800c18ffbc00040800f07120ccc8054080241700a764801a,
  0xb8f6700018076760000a08004b1003f24801e080028d0412b08084080020b01f068804803e118001206929400200800f0b01d5048030036c2c00ca080045500966080240801b371b7bd880680806f4d00047880480ba7b80040080e53f005c88810e02e074000e0800151023d808028082d21b000ab0801e08025bd0fecc4806208048b9010bd080a2080c9cb000eb4806a081f66d0000d8827c33bbe0028a93de1c00180324ac003c11023402be183f58000c08011e7001cf080462820b40006080032b3edb28801816ff98003008001a30a2828804a033e84004001a2bc00240805c0b01605c801a087f901000028803408006071be730802408021b5055f988020080ab4d000d4881560d19b400d20800dcd3925a884560800b3f17a34c808ab485480078089c61300002880220422f40026080004f05576880dc0800565005760802608000d30c1624800a08003fd106080801e,
  0x8032cb0088ec80140809a570023cc803c32e79c0004081468d000e7c804208018b30062d080f6080c613003f84801e08008ad00cbe8805407c44001d6157fcc03c008004b1dba8dc80b410b6bc0108238ba4004c08006ad227814808609ccc8000408005fb282e1080060801e0b0018e4802408033410110ac80427edc6800d2023d8400200801a51043cac803a043bc0006212e2cc002e08000c7080019921daa1004408064ab003268808808006470327d880425885640054145bb4005cb5b094004e08070c30155a883220803217001194844001f82c00a2084d0000460800b570148d4804e0800aed01cc08802c08012971b4880804e8a613c00780800dc91d6a64800c2edcbc000a097968008008808cf0001188004080089f3623408018080013303b4f080183341a0000639735c005402760c00c80804d830044bc802e080011908001cf00f9c100140b35e9d0000088024,
  0x7f4b4000a01b3180014534a900052080100f0167648008080de0b0001b4804c6ea864001a04c030002802e440002c0800281049e8880406ef958002a080033b006894803205b990006408043f1003558807446b4000004080267b0220088056080128f026a34801ea7b430004e36c88c002a01a0e0003c0355e80018bd35380006104bcc00b80971c9700000c800e08001390187a080060ac4b4001e08001bb2c45a8802246749c0084cbd84c006e080f47f0034d0803c080026901010880582e8198022a01dffc051a5469c001620805f3b0062dc804e08001a57405e08018132e70002c8fd758001009a2d800800801a350046488046082fd2f00006c80620f7238000c08b6dad00007080300800107080011b3d8fb100120804d1b004d9c80060811015004540801205bb04004e366a0000180800b57042710800a,
  0xc4e18c0128083f2c001232d64000100368a0007803aad000900805999009870801408334cf0001d8801808070ab013c4880280804393011a78807e0800059080025705046d0002081cc790003e880400810817001de88008833708002e08002810435b48048a5d23c003008031c301bc848014080137b2ab9b480b4088e9e700002c802e5a8be000261e9b5c002a0806859007b8081d20801645147f6c85f008001d3014adc805408be24f00001c800472a0bc002c08003c7006e2c80300800a2119eca481983efaa4000c29cad40046174e40001e0802cef00cd14801808867070000cc80300802777017844801a08007cd0067408022080139d005a548008b33a44003c083acbd00051480340804417001ddc8050080cb1700043c801e43eeb000460804813014de480320482c000160800ae500786c805a0830e2d00006081e80800611037e70813c080105101f57880d2080047f08b374851608008db6295f8803e,
  0x80066500483080a808000c108009890128a1004208030fb02db3480187febf4002a2323c80054066930006e081f23d0004dc801002709c006c0e5a7c006008116fb001e8482660cf2900322695334008608004fd033580803c4b06080004081bd93000600800c080baaf00b3888044080011906f9e0803408005fb01c90880a20926b5100002482cc081b9830001b480182cf0b4002808002b30d43c4801a0803145005ff880602aa9580006019ec4002a09c681d000008804e01e2bc0034080785900096c802013726400040817b850000fc804a080006b08000bf0476c9001609304fb00000c80300802ab9067b3c8008080f4df000104803a0806d25005b38801a02bc6c0006080bb97000758807808001b7068b288064080003b08000610eb6e10026082aa3d00010c803417f034003e0d32b0006002e25000880802405112da0806208001f7080026b00eecd00300804d2702c344831808005fb07fd24805808000970d24748414,
  0x8003130073988008081a69300039886d0080044308005e7009bb90006059cf4003013fbfc005c08028d9000eec80482e879c000c08016690d1c74801e0801f4916fe50804c0420180066044964000c08386c50000548062083cedb0000708042443434005e0801639134970803c080f2bf00109880085d64e8000c0459d00012358bbc004e1baab000d2219d84000408010730dbe648042080051b02dc60805a0800133080020b00c47500b608002e3479f00820a01e1c400f60803983001100830c0800923004408800c08000a7083db081ce08792a300007c8006692ab8001608006df0095c480200800e09052c0c8012170548000420a63000e40800a3d0159d8802a10998c0030080b1b3008e8c80120802287001b3080481615e000060800119010134801a09aa4bd000020801c5d6438000c080c71b0018f0806c221178009c463a40001e019e6c001a0801ecb00bab08010,
  0x80c86b000a608016203b2c000e08003d1015a8880108c40d800e418b490002a0801c3d01d8448032080006708000f1122f79000a55c47c005a080087125a0d080260803457061f4c800a9005d0007e0b2e9c000804f264004e080009d01bd288052c75234015623503800620808ad70068b4849008002871a6d3c801208041cb00c390803c081cb0d001968800e08018d106d73c804204cd98002a0807907004f4c801208049190038808042080307d0018d4801808049450009d480420800ad9466fa8829e08003e522d1e4804e030ff00002080024b08002f902ed55005a36c4880060020ff800fc08013450053008028080571f01d310804804aca0002c083fccb00053880a0055158009c207570007e6a3ca40044c7864c0016080040718cae08026c735dc00180803235011adc801cd4ca24002001b6f400481ca48c00283a7e1400a4051f74014e,
  0x851319000288805008017f3005ab8800a558c8400180801b59007e84801e223ae8001a0319e4003c91d2f4002e08104b30002708036022fbc000e080067900af488030080090507c858801208013d9005374803408000df0800241029ff5006608028d5001e3080e613e064004c08062170016d4801e0800d1f289710800c31459800687fa84801c008018b9000e28801408001d30187008006096648d00002c80100c749400722550f0005c0801feb001fb882760800d550019b4840806ac6c007e0804681002a40801014856000140800a6302ae7880183eb3a800b835f3e8002a1ebba400540802c9f00aa94805409f2ac002a0814ec700036080182c181000140af1d73000008804c043b300014080004f0487b8811808430190001088078064248005408610cf000180801411a938006a08006bb2c79848012080121f064920805a2d3f5400840b96c400c2,
  0x808609000868800635c65c012608030c70265f0800601a4d4000c08009fdbc5084802a080022d009908801e080148d00164c800c0a1294009c0994045000014801807d9fc00c6082970000c675998005436d1b0000a0a44cc001e044d60008c08003fd01157884621dbd0c006c08043f1000bbc80e83cddf4001e080efad0050a080300800755007a408036080002f29b68c8002045730002208002f91e561c80060820f690001808038466bd000c001a15000fc0fe52800040801307002f1080180812bbd000a2080143b9b28008e0302c4000e0800515016c008022ca2c6c000c09012c001e258f18009008004070ea5e8806808007eba9aa9880e490b410004008000650800071279331000608005b327cf548734b31c5c000408000490e60048036621be8003082d0e8003008b428001e08007451cbd5c801812552c0042,
  0x800ce508f44480dc02dce400e4abf90c016808000e91acf7c820c214b4c011e020970016e09fbc7300000c81ac0f53540006080028d9ccbf0805a080085101a47c801e080057739a0008034141f180020025d98003401c530007801aa00000897795000240801727069f98800408360d70001208066b6e8b4010e3a39080024080253d00861080440daf38002a100001308000651ac585009601a06800120efe04000c08007b506bb34801208185e9002578817808016450028988240080b5fd0048a88336193d1c00e4080004f08002951294a5003608008c30038888032080075502ebec80242989ac00281a958c00023d3e28005a084821100028c802a0800b230020f0804201b22400303f863c000408aaa400120800a6701de2080cc0801ca503f738810a072434007c08206950001d480080f30dc0042080187700216880280b03e80068,
  0x23f58001e08017f50e0694803605fc4000181c5a50005a04e4ec004408001cd028ba4818a0c23400074061d780046037d34005409b81400800802965000ee48042080352d01b82081320802519001de48294083562100021480c433afa4001808407c900015c80060800cb9011c108008187b4000480f9650008e01f26c00d4547e94005e08024af0c6270800608006231d5dc48008cbc89c002808b7ac00800b361400160211f801389132d80054259800007a6ea7e40184d780bc001a080229f0106f08144b49958024624915400220800ffd02afd8802c0801471119f60802808060d90056d080540805ea50030a880120801e6d05c6ac8036b1b98800060448a400120ba5580054055a4000bc08046d3001568806c08005db76b070800c08000590fc2d880acbe4a00005c0800647024f8880ba,
  0x80011522af50804603660c00300800449008f34800c4ecb94002603eda0000408001b7019b48809c08007c900f5a080445282c8002e0803c53000594801e08036d100df80803c369918009e01f37c013c143f94015e1f05380010080363500922880740810f070001908022080136905d45c8038036d6c009a0801079097878806c0805dc70008108062080017f01afa4806404d6ac00f893501400820800043080025f05c731001a08006d300f28c801021e88c00180838749000264802408000fb2158a480aa0801a7d04ca9080040800dd5438f4880c62a6fcc01a60821f4700007080360801f9d07288c80640c225c00060800e2103bdf0806e085684300004c808869506400de0809ea1007158815e080477100a204803a0800035080015d0ddb0900260853ff50000448070080016f13d6ac825a08002a505c1288024080045500521080061206ac012c08074e7003184802408daaf100001481bc4e20cc0082,
  0x1b966c003608007c34a9e20803601b00c0054052a7c0080080003d08000830d1c2d008e02301002904f5370032e2cdb0403500584e40018080253d02044c802208005090163e080020800c6d0fac6c801c08052c902db64801a0802f57000530800467ca580038084f7fb000238800401dd900038080496d00074080423f10240078090f23d000014800a7591f800301b1d58002a080988700102c800208002b3cde2808010082ba77000120801ec5832c001a1636d0004228783c002802f3dc002608008cb002a508036305b7c004e1007980040080014b1099f8801402a0a000281af970003c10dc2800261a50b4033402601c032607f588006008014450088e8806a08020c303555c805008002c50479b48028027f240104080082137dd2c80c003e354002e080b70d0008108054080867d000a988044080102b0c4cc08048,
  0x80325900095480da0800137c76438808208016e109c1448008038f7401380800125037f648078316fb4005e0806b870019388012096d14900000c801405665c00480800053057df4800a08001337819f880543555f0003e23bc0c00341a33ac008a0800925043e18803c08000490800409137221000e0802e9d001894800a08002c5005d308006cf59f4000e088ae5100009880542d79a0006608126890012ac826e922878021c01fb00001208223c30001a48054271a1c00360dde3804f208036f700090c804208014bd00276080b408573a1000168803294177c001804f964006043097c000a682ef00008080032909f2808042080020b00a4d4800608006470054b0801802f3c0001c0818929001b78802008014990d9a6880180417e8002a6a9ba400180b9e7dd00000480d208000f11ae5b0803c0800f070032a880b80803661005628800e080481d0068fc800c0a647400c4,
  0x80175d01ad60805c0802681021b788744080016160652080340377b800aa08008e11d82a480220805d4100f8a0803c04ce180018244ae80078080152b09b7d88044ad7c8000be09e5d400120811bfd00102080240385980018080570501c2d8802c747ef000480821bad000f80807648612c002a080125302a3c08032426b6c0018080114701f49c806409500400728e3800000c080150b21c318800e373fc40016167a60001808008bd004e908074080259f05fca880c6030c4c002808000b3a5a74c800642ee20001209c7a4003008316c001e080422900df20800c15fbb8000c08b369500009080424833fc0018080010f01812c80180f70a40024080b93b00054c801a46a7d00018080002b0800425098321002e4db8cc00debe993800f20d696c0604080039700624c801a08efacb0000288034080385f028080801e080748d000c3c803c,
  0x85a13d00003c801408021d700413c80160d8a3800a83ae73800800803dc90006988214100006111df0082c64c3204001e081a6b30001b8802a080a3af005af48006046ef8005e5d8724000609d0b0000eb1392c0016083655d00004880503d87a8003c08001eb0800407019d51008208032e9036fe480260c412001b6082d9d90001048244427fd4000c081040900063c80a808630170001a4805a08053e9001b3080a20426cc007e08000e3080018d0457b10018044220005a0a01c4000208113db000368800a080027701491c8074080009d0b433481de08ee11d000030823c08113810003e8804e0817e370003a480101a3d0c002c0f8644003c0800f7f0012f48016bf70c000180ea3f0000804f9000016418d9401b80800d1300590c806c02faac007e2916d00066363e540064080ae4f000ce480120807d3b004878800609a6d4001acfa9b800dc,
  0x84c5a700021080260432a4001e3248c8003013a7b8000a0fea240018085dd7f0001d48012080001d08000a7240001001a080008908372c81aecc675000480ec220006e08001910128cc80ea4b6af002680beaa00020527ae0001e0cd88c0100086e7bb00011480360805d6d002e98800609e358300000c803c091ccf30000248072080149902f43080120c62dc004809bf30d00000c804e08011630bc340839c08021950add48800e0801c3d004f7c80068568e0003608000c708001510dda5d002a0805cbd020da0806c0802be700243880240800b47045080802e0241440170024e84003c2a5fa40024025c7c00760979345000018805a0805a3b00113483960721c80002080403f0018f4803c0804d2f00dde4805a60c898001c1378b0002c081bcef000218802208723b500009c802c080132d001c4c80c60800161080029304a831001221335c000c08002f505b69480581e7fd4000c,
  0x8004a90164b88018918198003608260d70000fc8020080008303bca4801808527570001dc804c4158840032080005303ee4080ea08013bb1951dc80780be33c00ea0a71c804aa16eb9c0042080084100fc70800a340d1c002c0c924400100804c150023c4800c093a44000c08005c904161c800603b118000cc96990002008002a50062908046080017b1f677c84b008001cd1c9f5c8060080259f015174804a0ffd90000ca96bc800100802fed002f58800c0800071071b2080740800a6108b1f8801e2c8834000a197388000e08005d5022a3c800c082f01b00047c8036039268000c05f410008403eb88003a0430bc001e0800dbd0028c8805a082cf450000b481b201e6a0015c0c9da80088101fe8011007889805a00802a25000b18804e08000d3016ab4800a08007bb016068804808019ed05c8c88002082d3c004646b078000c,
  0x808d5f0042b8802801bfa8000e0c8d9d9000004802205446800383f3398006aaf3df400e008404e90001fc803c0800a6f12b95484fc080009d07ef54806808000b50f9d6480ba093ee000340578e800480921ceb000048801a080062f02b96c801c080068315f33c817c08009f5003cf480360812d0d0000f8803c50a760002e0800305006c2480480800035137cac8020080033d00e5fc80a81cd8c4006c0a72e4001606342000841980d800b6084ff3700003480dc0816e0700222c8060080003b05f76c849e080067f2da248802a0a9683100000c804a08006c50132108004080161b00184880020c683610000048042080871d007940802a081e87d00113c800c45b33c00540816655000be480668b3b20000a0800089080037102dfb5001e070ad000442a671800400c3378001e2b518c00320801525276f88806624c5a4004e080009d29c50080280801ab102007080b0080093500ba108304,
  0x800db701604480361fa1780090083bf7d0003a880061fa79c0006a41b400032080085f0e9444813808000e508002ef01996503400800185080042700da1d003c084366f00020482063d71680024080074b0f476080ca08019fd007d64806608001f701a940801a08001d302e92481f80802dc700a264802e08003590261c08018082ee610002108008080013903d1808052084b70f000204805a08001eb080033b00fd39000601f2b4000c080033d0a38cc80b60bf0980012080145921e4f4809a2105400032534c3400280804ac5019eb4802608004d5053ec0802e76599c02003521a40018080edf500075480a6083eb210000788152021844031601b40800240800f67001650813208071830013ec800c0801cb704a54480aa080013701c880802e08002691f8e7c816e0c2688001a7b2f140012d0e1f000060800e8700884c8010080028702b5fc807a08318b5000110803c0800c2500b948805a07520c003c0803daf017c6c8012,
  0x8025e1006270806c08a6aed000048800608023f3002fdc800e2f1fd00016476364000808d364b00007480404d070c00120801a2f003ed080360806697012edc8012033f000048030b700018180cc0009634bef4009c4f110c000e08001bb080065b00d3c1002e8b5d8c001e1a6b080030080060d768fd8808004afd800221bffb4001a08011a70064f08096180000723a5b4808a0b0cb000100805e7501125085f60802e0d0038548036254a28002e08002cf00a104800c2df39c0020046a44004601b8e80018081008d0014588006080006d0edb7c80746b2f4c00b2085209f00003080a20801b65001554801408083690058fc80cc080080500a57c800608002230b4dc0800a188f94001e08004cd03291080305fb5f000540b81580006b87a3c00020800c5f00c32880220800e57517c7480420800335155c70805411e4e8003c080002f08000bf2271910006,
  0xa25e4001c08001e7080048b007585001a0800cc7003ad080360800d0f01858c81140800d1f17dd64801c0800815603cfc804808316f100039c80360802a730005b8808c01d6900016080006702bd7c8020081db7900043c80ac0925d400560505a0045008000df0aa6808004050fe80006021e7c0018080d04b004044807e5b3440001424dcd800100802983029388808a08013ff0013bc805a01bed00050080008908000c5049db1004219118c00e208006070e4d6880660800aa9332f9480440804b49001cfc803002c4040022080101f007a7080020806c350207dc803009bc240084068f140492027d40002408006fb073bb880700801e89020ef8807e0802e1f004c7480680b8b30d000004801c0801f910457a480360801da7016338801808594df0000a8800c0800823232da0820008114f50002e0810e325b8c000608004bd024578808e08003a909e2148002081800d001588804e08005d11b4c8480220803145028c388024,
  0x80f341003cb880160e202c0014164914002a08029ab010e8080340f31c8006e04e4fc00125ddad8000c04b800004008001190800313017881009602dccc00aa0800e590f1d0081c808000d301f570825c08004a301c428800c0814da30010e0808c0801e6d003f988004080005308001cf0f4f81001802f07000140bd1a80072091b1400be4155d8020a0829c2d0000cc81160802bcd001cb8806a08323150001bc80741ee92c007c046c2c003226063000d608015c101fc8c80020809a0f0022c0803c08c2e80012066b3c00604ee9b40034080041905b914800e286760002e080266f019c44805a190050009001cf500114080006713198884a60802b9700779c8004080539f00098480bc081667b000dcc8028080003b08001070429cd002408a170b00006c80900800dff01257c80b0a9151c016008005cb1617b480020feae0003c0808ac70082488088066a98003e,
  0x80148d0035b0805e161a54005408005fb009684804e080003d08003730791d1003014c01000840802e07027d08805c0824e83000590803a0800fb302081480c62f0910001e080052f00e514807e0df4b8007ebc2d3400503dc4e40082341958000e089316d00007c80889db624007a73ef080256029f7c00b6080099b0058a080a00800161c46c2080b02db780025005b4a0004e081952b00069c8006044aa800120800d7902c27480d808012410011c48114a1526c0032080155f000b0880540c3490000a1c251c003e052120001e080049da3f53480ea08000a308001390231b100ea0801993098cfc814e0800da3772260801408104bd00393880646744f00038380bc0004c024bb8001808011831ee5c8802c25af6000163f7734006c09a06a500000c806e165740007008309290004e08054082ee2b0002b8817603780402140a7bbc00fe,
  0x80040f24802881e01260a800c80817035000a188196084f7230001448126080013308001391b315104da08008e13c254480200b8f6c0030cdb25c007206a1c8001296ddfc0012088d565000050807808000ad128ae0805211607c001401e5fc002408003d700ebc4802802ed04002c0db53c00160c0d68000e572b6c0004080136701644c80142d7a54004e6cf7f0006c08109e70000e8802408005f3c31cf08054083e1290001888022080219500306c80a8080832901476c80260801a7d001b9880900809a4b0039e8809401b1200144030d08006e080be750006ac801e08022b701430080180800e9b003350806408007f70b905880020800257040f4c80160800a6700a7e8805c8f56a0010c0801d0909c7f8848e03d40c0016080397d000b40803208003f1103d44804808c48d100001c80b4081dcf3000a0c802a0800509027610809c243128010820ae38000408052430168c08038,
  0x8011810047c080420cdc540078083913100005c800c080031d0e67448004080208900351c804a080a41d000b38802a15b1340004080017f08e62c806e0231a0006a142d640008082e2c7000754801e0815c230002c0801805d590002e057ccc003606082800381022380088067c3800da0ca2d3b00000480600be0f8d00000480528e80f00002034894003c08285c1000d9c802a08025d90041608468080017b00b05081ce0f953c0058232d34006c080076d007b0c801408020e702ea548018080132d003cbc803a08003970443a0807e081e5b10001148002084a4190000a080340800ddb009e88812eac8acc0004080982f00039c803e04c838008a0b5dbc002858793400b0cb2a6c0040aec7bc00020800265080074500aff1005a100015d055c6c8016080017501cbf08032080033500ac7c804602d9c0000c04f788001e080edd70004448044080357d003b5480a6,
  0x8015b5001374800c4cc71c0014081084300093480641d205c0014398c14004e086f6650000288054080d5590034c080400800d79008f40801a0805fb300083c8024080077320d26c802a01d350000608d5e4700004c803c080013d08005e7011c4500280a5ff0f00000c801a28f62800060802807012afc801e08007275c242080180805dfd000310801e080cf890007dc804208b2247000050801e227e640090080534500b1d4807e084cd99000208801c39dda0000e0814ad90001e4817208018b311cd60825a080154115d084831606f9c0001819df10003c7cd8f80020080462700ce18800c0800823564940804e08410710002e48046356448001e08007c30b115c800209ea24f0000088088037098002408059b301368080689020b000a2084094f0000dc801c0802485002b14807a13d6c001080d931000b2080071f52bdbc801e0801f4b0063f083fc08010734bec588192154674004e0466c8008c,
  0x2845801d00816105000658800a0bbb3c001e0cb928000e0ad9b40016080071f0045c080625d595c001c2b18bc00a2080025fcfb400810e1a3dcc006c0800d2d00362480a40e7e0c01bc07b9ec015656fae0007808e49000e8131520000608548c500036c83c20803d1f007b70801c08083ff0012a880200800049080006d0fbc9900c00800f4f0416d8800a1922f40002205ac0001222ac24001608000530c7ef0800ed49e04000c54e5ac00a03b6424003c049e6c0026080229f00914880dc04e300007e0801b311c1604802408006a39d6e6c802a0800d6900a6f880200210c8001c052bf00012046a640002080e455003bc8801208059db0015f4800c6a7e9c0118080d7fb0017c480300810f0d005334805a08004a30075a884140828d6300006084560800329030954802c02a2a4000c081898b0002bc80120362200016,
  0x80ebab000e5480120801bd1000a6080640800f4d001908801401cf30007e02914c00ac0800641068d6c801e080047f010c2080020803835004b7c802e05ec800072080a4cb0005f4800608016bd065610804208020110c504c80060801aa7069f008044061fd8000aa3574400480800a8b0052448140088c05300008c828208050d5009b30822e0803d030041b4809008006a3adc084803a0807b9b004620809621e61c009c0801da7004884805408ca4e90000548092128bf000349961c8001808008cb01c308800e0befc630000048022a38fd8004208961c001a0800c41004480803a08036af080d9c80208d0ee4002208eb23100001880320800259a1cce480a0080a7b100474c8006080358f0007c880e4080002b073a10802418d9080002080fd550020bc8004080031301cb3c80120807a5f00064880080803b9f0595d8801602ca3c004e08127010003c0805408b45801500421f800200215a80160,
  0x1fef0000e081976900037480940800bdd013f44800208010a3001718809408005030721e08032080052f024e2c809408000f11b0fe4810408271a30001cc80340643740002474860006008000c50b84208034080a7ab00b7788032b71d0c000c18d9fc00fa08002f929320881220802b6f0005e482f201a82001820803ec504fcb48064779d3c005a080074b084ae08030c59700006e06248c009608011a7000c98804c08000c708002cf0685e1005a08006a102a45c805640cd0000b8498690000c080034706f8888086080a59d003974801c1190c4001a08010c105e00080220456fc0008080232f0ddb6c80ee56c5b0002c0804f8500cd888052084b05900006c800e32ef280114080634f0008508028084458d0000c08008b31e3000580800025080006707698100f003cd20028a0825b3700017c81f801a9fc013e05b2a000e4081574f00048880720e2b4c000a08028490bd660806e,
  0x8006b9009dd4803820df34042c0800e6b0019048016080442900b70080540f97c8002c08001b724f800801e727f9c007808008dda8f56c80940801aad0a628480b4a81254002a05049000440800edb00cc888054080edf10001c0803aa0317c002a08020b105443881200802e570197b8802608002e3026c3c801c5568cc007a08024cd0d444080360800a57045d7c80640800409003a44814a08063770099a884c86365b800fc3100b0000833082000480802d650228d0803c557b48006642db5c006008006df7ac834800c07637c001839898c00ae0cfc680040080445900076880067f4664003801eff4004c04f61400cc07a7fc005695c810002a08024f70069d480ba2ee088007e0848d430000348078032b9c0030080586d00160c8010080309100237c800e08a7e4b00008080840806409000368806a07d1540134080abc0016,
  0x283f400580a51ec000227ea38000a02ceec000e0804fbb0045c880460800071229bb4802a080089b17ac78800e09a9f4007c0801307004b0c80020800b9301e3708022080010102d78c8068025eac00900817b7f0019e480420801541000e68801008004a9005dd880360800d85030d5c80140800097031bd480dc08fe7404aab673d805880800a8515a4e880140801813037e8080060809c2b0076b48006080043f01b6e8801c080db3b00027080200802ce102cfb0801c0837a990000a8800cadf160001e09dcec000e0803d1b003758800a08aef4001e12fb280044041e7000160801d2302cd0c8026080187d03f968801e075a34002a106928004208002d7033f7c803001fd5401ae02f898002008005e73abda880f402b800009c08003a1007878804a7024c400120800c9d00239080306448d00108080244d00f4a08012045a34000608019451555d080be,
  0x844a6500018c80068102b800780800ae506df3880360255cc00320808927004e2880360802a8b0021ec801e08008dd020150807008052c9000ff0800c08025730006a8808c44a46002a040e2e0001c080013d062a18802402c820009c082dd15000228801408007510518008484080f1930007088014080285100073080280800649038b80804808014cb000f90812808030df000ca080fc082f21300020880160801241002e4480480810b5b001df48056080f3af000140804832e4f0004608129c7001e0c80200802a2f0cc124801008010bb27063c801208c69f70000608018080c07f001c50800808002ef00e4208004088f98009ebb80a400129b8e0800303ddc48006a080099b0023f480b0080154901eadc80e808004c10034148302053d5003fa0801b3b002e2c8008080f5290001b480041afc040002080a62500068080640828c870000d880ea0813e7d0000fc801e2e2078001e080058106918c804819b93c0068,
  0x87eb4d00002c801208a826b000038808e0808acd0016ec80187ced4400f008008ef04ec54807e0586e0041a0390840216080bd8b0008408168080fb1b0004508020080229d000b90804e1a2634001e08033f100266880ae068a140010080073702f0c4802008053b901edac801208d0b61000038807c08008db07e780808c0800cb91b3e0880242cf960005208002d700648c8014080dfc70001cc808208004090b1990806e86fca400721b33b0000a080c1bd00093c80300805b670005c4801e01f32000020802773001774822e815a80002408e0d80672bf3c1400347cfe0c001242d5a800d8158238001e08015c1005004801e0801ea10091e080060801c4f04caf4800e08003970c2f18800403b850004a08002ab01e3f4802a520a9800040804513001380802a0620ac003008002dd080048b008c05000c4d556c0054080006b085b0c800608007eb011d0080440805e8b0061e8806a,
  0x8200f500009c80540800a930d26b480e411e98c010e9cb508033c1b0de0037a08005f315ab64807e02f0f0007e080135d0671ec8034080098f08f7fc810a08019fd01b3b8800601f6dc00420803ec30051b8800401aa60001e080aec5008fc48014080c0b500937c806a08af1390000788014083356b00014080ae0810fb500272c802413cb1c00161245900048083e2000248df3d8009008042050057188104021b30003a07548c00261fe41000161c00bc0092080259d0058a080162c4e1c007808033cb009aec8032080e4d3004f6085f4082f0750003f882100800049080025731c899000633c35c004008012b3007a648030d46c6400140843def000064800402046c00080bc72c000a0802527005e9880740800f7f01235080045d91c8000c080783d000db08044080148d00ecd8803a0800e71005ba4801e08007090fee98805055e7b8006407959000c2,
  0x14b04c007c080075700315c80b00a6e44011ea3b330020a08021350038c4801a0819e770001488052b31654002021718c003a0746d001260800709002b2c804e0c607800aa0801ae313aeb4801009c0b400b60803fbf02ab98806c0804ee900155080420809fe50001e480420800dc74be30884140801bef012a40800a07e3fc00780801c4b0095f480260e27f0001c08003c7c354d8827e0baf781000004809631ae90008808000e301f2008032032444000a0ccb58003c0821451000750801e0335dc0030080438d00b6348006632d18003e0804b07003304800a0800821274098801462d5900016123dbc003eb1bac8000408005a700390080181b681000122f457c00ea080042705ff588074080116f009bf0801608019c7006b7c8012080ec5d000d2080a405e4a8003c080034702212080100802b4f0092408032080e72f005a8c8016080a8970030f08006,
  0x143d540324080040703da4c83d208053ef004c3880560824337000a0480240800a7b00877c804e081177f001f48803c0806f1f0087208078948e30006a0eb07400140221bc00404310dc00300801087006edc800828741400160800065080024b02ce9900d4080008b03ca10802a08476290002a480101f1c4c000c444f84001a15b2f0008408001192425e8806608052bb004e8c80100cf72c005608009a305939080180801f490129e08046080052900374480a4080271700145c80ee0757b00084082883b0002b8848808015f7002a9880c4337d1000ae3b75940060276ad4000c08014590103ec803226dc98006c080010d0df42080360823fbf0000c480b20800061080059504a9710120594c3000c00800607041370802604b91c003c0800ffb013e2c8036aa0120000605380c0018ab2d34001c0c45cc0062080041b010f7880420809e4700cdc4804c08005cb1595dc80a4,
  0x115ec00014053588000c0800ec3667780803a02bcd4000808002930967e480307724cc005a0a9b54f0000088040887268003208001e703338c80420abe80001e09a76c00f408008dd0ab98480b608025b100edb080240804a6b01aa6880360833b0f00034c801e080007108001cd026301001c0334680008087d8c7000028805808008db08b6f8835c09db48f000010839a357474008c057544000ccc910c004c082f5310002ac807e02daf8001e0ac0e3100000c80a408089950023cc802802a4440006080518f01a778804a100009706760c801805128c002e375df8002008010c1001298802208000a701b57c80420805f09004470815c0810aff000dc880060aa81df00000c8044080008b08000c130bd5d004808601b100019c804e0800551004868800c08114d300124080280800565d227f0801208002ab005e2c813206b838002c08000d3080010d0133910034354b8800bc080083f00f8b081000808a5f00027081ce,
  0x801d1b02df3c80a80802a2f0032ac80140811a130016248142080f5d10000f0806202beec000401f5b4003e200f6800221086e4003849b554001e08003b9006b6880f408003df060150828e080413b00305480244e495c01f8c4abec002008950a500001c801e08067e50003408010049f2000505d610000480803e2f003490802e0800a1f021f54806804d9d40214082d1ff00080480c227fb38020a0800b11005294805436f92c003a3af008009e0800869002abc804e08006df004bb080220800841002b1480325d7fd800060828b53000464802a080621d00804880161b7df40044080199700e2cc80e8080127901ec9c80300800fb5014514819a0805215000eb08004041bc80014074fc00022081093d0014c480185bd3dc005a080065b38041880301f3e4801c20817e250001a4833c077ab402d608213a30003f08036041304003e172ca80034,
  0x800a6f003a08801aaf0ab40078080049304f7a481840800481011934801e08a535f00009082402e34d0036c02569800020800529019504800c064e8c001e0612e000422f96e4004808042050063f4802a02d71800240800551004ab080160808047012aec809602521801a002abf8005206c1740036080059f0030d88038080346d005848809058d1c800060815aed00206c80f0089c7400304c4b84004608129fb003d208068080169f16597080103a1a900072a5bfdc001e084e3af000390805c0514a800ba08038d5070abc805209cd80006e19fe1c006603f2080646080046301ae1480729ac668000e0375d4001e136330002e4a2bfc00ae080038b004008802010a6a800286f1008002a080018d02b74c80380817ca10007548018080685d006c4c801008130ff00084c8024080368b00b9348014084d84004c,
  0xe63280018080254b03754880920bbf24006c0800595018ebc816806c394010e080062300f2008120081f75d000140801c082cd1300019880020806f2f0083548028080068300b3c480860828f1f0001e8801019f1b8000c0812be9000330801e08013ff1c6bfc80325d4ff0010208000e9080017f0c7dbd01c04304c4006008699050001bc801e08682d5000030805001e01000a60800503027aec8018389544001e90afc8006e03962c0022082e253000b88801a3db55c00f008113cf000d4c805e080823f004068800601d52c004e080b053004860804854ddd0029c08008693dc6588102080082700bc0c8018b5d9b4001e08001c9014858816e5b60e4000a0800de739a698805a08013c30a28dc804e084a8c9000108807408007db013b80806c02c4c8011a6b70a400e208002bd066d50801e1c4724003208c3a3d000050802808006fd006cc080aea91c0400120800293023f408084,
  0x800eef008964803808dfdc00160800dab089940801e0809a7f002ae480120804f6d000a2080421a988c0024031efc002008000e9010474804208093010026f08034080022d2eace8836603000c0002023c78000a0838bc0096084149b000108800803a958003c06bf300072642c140190080076100c29481b80804b0b000e8480d008007f74a328c808a07bb8801f20800cb5137094801e06c738002c0ce6b0000a0800f3100294c803809330750000348006bb68a00012744d0400be2e3980013e056d2400c0080037346c0ec8260043e7c004061e27c001a08002d762b330803608003e5003a7c800a047b50000808003473a8980803c4906e8004c08004b101e150823008041b7002ab08052080003508000a30e2195408c08021fb00094c803a01c56003561ff484000a08020290029a080028fcb94000a083718003c080000d489510803c,
  0x19e7c001608002e314b68080180242100056bdb474001601f2d8011494f230019a130054003408065a100353480083cfde4000408012af02061c807e080023906e160800e08fe04006408002090fbae4812e0800e090063e082b0082fabb000600803210786401a23e29980050080094d00471880b43a507001de08033fd018234801473104400164536c0000c0800c8300fc188014170000007e083263f0008bc8088080183b05ac9c805a08030fd0501c0804402b8280024080a1c50009508046044244003608b8dfb00004880320801b05008a0480a208119a5000df0807c01edf800062dac8c002408062db000924803c0800f47080afc803606dda000da081ba390012bc822c0800ae7003a7486680803d1f001f6c805a8a0970002e04c7940012b39130000818d5800022047dcc0008380174001216b7280016,
  0x8096a9000360800806f4100016080855d00054c808c08005150108dc80361874e0002804c7d0001a08001e706be0c8064276b4c00240800665b5b9cc80c8084c7ff00008c806c023c9c004808003b3003fd4801e9d604803cc05fd40006002ff000084080024b006b0880a22a811400960805c33004a9881682c0708011a0814c9b00145c8022d53b40004204d7fc003c162a14003605fbf80060080099b052e4880180801655012a38802a0800a570465b480a20800c890eceb0805a12813c00240804a6b00096c801e0803e810003d8805c0803b7b0038e08004080059301e37880683c767800a29e9fe400220800b51008a00809c0404e800544c07a00312c12d5c01161c4ef00084080c8d50012e8802801a298002c381e2000360860eed00004480540829d4d0005d48012033a18002a94dd6402462584a800ae,
  0x93088b000034807808024a101a14c8022cb18e800cc063cf00030240f900008080cad900016080060315640046091e583000018802674b31c053269f67800927077bc009a080150b1f890080243d342800366d731c001e08d5017000030805008112a90001308012080443b00f49c802292f17800720801b3b0d7b8c801e039258001a0800e17004edc81da0800b290c8c00806008000a307514081725445cc0018cd68e4001a0d7428009a03f33c003208072ef00c220804c08d2c43000048803205414c00b808007cd0786fc8038080fcfb00271c804c080c00500198c80080801e6d00594480160800a99a430d080720836ac00361d0ca0004208039bf05b41c8038170c8c014208004fd4fb978821ea840fc0162028c48000a081b4750000cc83ea176100002a049cec0030080aa71005ab48020083c0cb0003a480120807ea70070a88004,
  0x6777040178080d4ab00054c806033444c003c08000e501988482ba08013d501f1d88048080001d08000e90c465900640805455006630805403f7080050057808004008c2eaf000048818212016402e8084cb9100005c80b808001b1014034805a080636d0047708008080006b33af40801608013f304fdf480120800a1f0476d080c01000013080002b92f611002408018ad00760880180800577183f48802a080428900072c80800802047000944800c0448640042080023b00bb58802807618800140a64f000d00801a7d001110802008139db0005f0800a080004308001910d3be500260d9970002e0839c610000548006c3151800840206a0001a080c9890010e4805423230402f862a774015208007bb013f10804008017770567f0805016787000dc672fa80290080006508000d33e0eb901180800d55156468803e0800a57005b9c801c080637f00990c809e080249b0b670880460801d0903e84480060805deb01254080082075f0002a,
  0x23cd4004651d17000060803d1900c42c804e06d0c8000c080017b080037102fa3100180800c9500408080300800bc37e9a2081f2020f9400081abc9401ce0816543001810808a08044f90024c480700c1c8c005a0806f65000bb8802c09fd7000ea080056501b00481cc67a484020c080134301c3c4808a5c5328005e080006b08000e309a08d0090080f65b0051e4807e0800821403aa0803032d9c0003e080065b0502ac80be16777800089a89c80076080001d6e1aa480624a74b800229ea32400082ec03400640858e2f00003c80127b7ff8002421ee80008c2c43580058080260f0013088014d560d000a00808e1f0002708044080137b00a6b882fa0828b0b0000bc80e2208a100156080026b02970c802002014c00462f290800021b023c0004080a83700d3148038080010d080016704e845005e08faf81000060800c08007790209b8802c08006859386b08036,
  0x392b98006245fbec00640d5744000c080c9170003b480120332d00062080269f0a86c4800c0800c9524ee548016080017504ffc88080084a7790004288364080013751fae081521e0c8c002e0809f2300eca080300800eb1004c80804801b51000180800c611545c08024080e327000858801e83b2b400080808a5f0001dc803c02b57c002a05522000c6080009708000c11b381502e0080ca8d002664802001d7a4013e08007371c5dd88046080016100e6ac80b4080035523cf4cc0140801e010cdedc804c0803995062b8c80780228240018080042d00d644801e02380800c0080005902d70880080a821bd00000880a22c94bc005a080063d00f8c082500800cf1003120800213d26c002e080023b0f56408048080ebab0025b0805c04859803ac0292e0000e06f91c003c081092b00043480280800b9300b9ac80d20800b99005568802a0801d390b26ec806e0a6748003008024dd01bb788006,
  0x800ceb005408806a08005db1035548008080005302c8c48048154e340022771bd000181306200008093530001208000ef080017f070f35002e3f0e100026593adc001008e81d700002480960808ef70002b8803e080025f0553fc8172080006d03cd9881ce080552b002a0c835c0802e5700ae94802a080033704c2b0801e0f6fbc00240802d0701241c80040817d2b001fec807808040f900537c80380eef0c002aa5169000100818d8b0001b0805c0802a0109ebd8801809f0cf900000882380e5e780066080297500063c801e080065502d810802c021aa8001808059db00153880100804627004578802a08060bf00bf048020ddc734000c080606b0047bc8072a042a801a80afe18006647e044010a10c4f8030022a1f801780801b230101b8807409f010000c08033eb000c38804c320b8000140800a3d166b08800415b13000200800f0d0756108006080047f00d96c81c6,
  0x38858005a57abec002a22d47000300800f17039b50802a080183506b28480042d3bdc000c08011ab00a71c803208018d7019348802a0801ddb0186a4801609c4f8009e08011a7147ab482f4080ee49000184804208f87000180803373082b80846e5f913400fc0cd804000a243be8006c098040001a0801aab00086c8046c573000036080737f00020480600702e4000608071510184688038aec248001c080266f0179a080540800529002b38809608006112cd6e480c615a2c0014017ad40001e080062b436bec80181b5a2c0010042b940008080010d080024b0527b500a0192fb4001e080223900925880ae080385300057c803e3c8e10005a145664007c0806c9b00186c804808003f51cc35c80e0294b3c002208008690070b08090080bc8f00093084041a795801fe759e3c002a02ed4800940801e2f00339082ee08250090008348026,
  0x80022d025d3c805e991d280012080a85f0013bc808a080050930eee080a21260e4001e08000710800199065ca1003c08ab63b00004880023156ec01ea6b31f00030080082701deb080148e31a8002e12b8740006080022d017b2080300800b5d044b8080f8080005909a15082280800d8d05e8408186724d8c007809e75c000c08019a31ef2ec80a008016f7002dfc802408001e702a684807208005ab0b88c080121cbfb400080805ebb000bcc801e042590001631e894009e080102b040678804008010e7008d7880060807f5b001c5c808406f894006c029d9c0036080178d16ee70802c0806dcd00a4f8801008250810005e8805610c64c005820b11c026c16075c00f40821a63000114804e08000a7080010d3213610126080906d00773482940800cf10220148014080a1b7001aec809610000655f1d48805e4a9d6c0096200000308000898ec171005a08059ff024d148150080508302319c8024080013300bc34803e,
  0x1b84c001e08b0f4d00003080240802395003a988068166d78030c877b4000ba08001510128cc810c094cc9500002480146ef5c40036080340f000ce080100802077012900806622ca0401160801ee30029c88228055898026408004c7044e708048080c133000260804c08014b7001ab8801808022b70b10d8800e2692f40046176730002408001d306b6b8801208001cd03f7bc80840800e5d2c9de4806208021f102bec8800a041dcc000c0800aa938ad8c8060080030500b004820603ed4000242d73b80004080095502c6108020083f6ef0005508064163a2801ee5521b4030c15940c00ee376938002a70ba14000602ff58013408002cf1323708064080025f1ab188802a03b934000c04a97c001408423a90000448028081c763000e64803c0ebf740042062208007a080020b00a3ac80d2345a3001440bf87800a80804fff00da188012,
  0x80060d027f08805e080080503b16c80240811d110001d482a003daf400cc01c29c000808002c502eb4c80660d4ce0002e83412c002008959bd0000ac804c771f2401da087a380096080349d00a1dc81c841ef2c01bc03ae0c00562d1fa800361d04a4001c08001c93a7ab4802c0c21ac006405ccac001a08011150019a0801813a53000244d604800ae04777c007208652df0000388010021b2800e408182cf00198080140801345002428853a08000bf376d24802a022cd0000ab7255c007a09d67790000088028080d0e7000ee880740800209007850804807d5c0001e0217040048c512ec00a00800133100f7480060800223024888803e0c7d5530000048096080125f003e00804e5f97040090080413303637c806423e6440018080e43100087c8042080427d0004c8805a04737c00180800da329b0ec808c0823b8d00016c8010,
  0x8185d10023d0802a0c9354003202d728009450a8d0006c7b2988002602c9cc00160800bfb00ce4081f40753c8000c3830c00028080132d0030f080320813b8f0021f480a2080232f137ff8803c080127900407080401269f001762d50ec00fa08009eb05949082a00255900018080013929970080ea07c6d4024230cde80096cf9cac00580805f27005844800c51f054004808000f17044cc800c02511c002c8866f4000c0824b3900097480400be86c00140f75dc01080800fad000ee480160800985019fc8802c0c1ee0017808000a70800137026611003692f5bc007408023ad000bcc80a209858800fc08000b31332e0803c1ee878000a08002832a60cc800e0804e170024888010237a38006208020290e50dc801c47313c00780813f270003fc803c0800ffb05e3bc813a08002f509bec08018080018501c87080101ff5f0002c,
  0x81ab9d00058880380272180016280524007801b0cc009664b0f001ec0805d47000318800e0383cc00660800b2907747080120801b0500700c807e5889100006080112d027ed4800c080a033004e44800a4a7d980026080118300691480900805cbf0004848036b0758000845ed788000a0803d0d0012fc801208000bf0153c0804229e2b40006080154108a57080c20801e0b000a6c800a1e61c80230628858002e0801ddb11880c802a043548004206a29c00a20800f431b60c0803e0805347003c4c80760228a8026c90b00000480807b17006cb0804208080d7004814807e082779300007080362b322c0022080753b0006c08060080002f08000e904c981003c08006b9ae75d8800c0800e5909c63080500800b5d0122f0802a31ae3c010283fa68003005d3c800169bfd840378231a8c02a8080006705ac04803c08387650000ac800a3c46e00018,
  0x28db8002a0800bf50bc1248050080226709f95c807c08160c900018c802c08000590376b481080804aef000a24803a08000971c5a20805a5d0f0c0008080939500dd44804208312230008d8805409253000781cf300066c08615e500023880242f6aa00052050d84003608002332f7db080ba080181305dbc4802a0802263000fa8802a0806fbf003924804e047088005c080094d00d3a080065bcb4c00580ccd2c00b008002bd00e9748010083b63b00021c80a20804291000360801489277800065cb85c002a0801acf088dd88016bc8c44000c0a364e900000c803c9fcda400900800359033ef48006085879900003080240789d8000e082cfb1000c1480220801115003fd8803c08000c508001750521d1002a0802141002f94802608042230047f080060c1ed4000a1206f000360803b53019ecc85780809cd700bec4817e08000f108007d300ef890066080215f0751bc802a080092300c078806e095b94000a,
  0x3a04c01420804997000708804a146c44002402abd4001c1ab2fc00020800e874fd0808016080010d59cc1c803001b0e4004e0801cc9029b68803691e5040074080eec1004ba480ea09cd6e700001081781cbcc000ae080076dd67a0c808a30a11000622f604402864da000011608085ff005a7480c408000f1141c9c8068724e6401504b93a400f604c510005a064dbc001c080262900d9d4800c0800be10234fc803011ab940002b3334800a00d393800180276a8003e081af6500026c80580800445004824801818222c003e08017c9000d408072080388f00907c82080800cfb00bb2c8566080002b080018d12688100040801ab1066ac880425cf18400320800d2b00203080ac080055700fb288048080047f005418803242d2ac000a1d49f00024081858002c02c270001008000b5784dd0801208802e500017480a208146030002588030,
  0x99ab4800360806d2b01667480482e101c00020800107080010f0204e9001c0819675000d20800e080202d072824801805906c0040554cdc003801eb3c0010080136901116c801205322000061bbf7c00201641440036081a7710001d8802408005810033e0803c076b38032a0805ddd009cf480a82e8274014208000178bf740803c05a258000e66ec3c007642dd400042083ba6d000234800c01e5dc000204dea0003c080058f012298800ab42ff4005a2f02200198080069d0acad081b803c640000408074e7004488804201e8ac009e080179b0049888024626210011808008bf79e180803214b604004c080160702cc0481100800de503253481929101c0004c080017b0425b8800c0807b01003c9081c808013270201008024080769f001488801408043f1000a90801c9ea528008008169a500020880b40801675023b9081860801c550ea1b480e4,
  0x397d04001e353af0001e08096c10002f480380803d21006b8480ee08016390033d8800208234f50001fc80281fec9c015c080684d00242480bc0800397236cfc803608009a30082d8856a08329ed000244804608005273bcbf880020800b6f001eac803008016db00184c8016023c88006e213b3c00a60e0460006808000710de250805208003fd4d7dd4807801a4240012080fb2d001d28801201d2a4001208003cb0a23908002080673f01c19c80360c9920002e0802a2f031bb4801208834d3000060804256799c0012163cc8004ecf4b6c003c087d25500003c800205642000e20f9b7c000605f010000829e70000240800989001f48804608026650008dc800668226000cc09a96800fc0801f9100a41081ce02e8840014080440b0161a4858213c82800c00803ffd000c3880282e23780038081a1970004d8802276a154008a08000df080017b06ea91400c,
  0x8ca1e1000084800e080819b0011d880be13f17c003e080ded7000200806a09b6f4014a0800347023e38870208001610886ec800808004eb05312c8006285ce8003c08032f9000800802e0800df317d3cc802c275df40006a294c0003a0800ef903662480320cb9680010080a0db00be388002a74ff4003609c3579000008805e04f65c00322c3a38005a08021f100212c8046094ff8002c080035f08005ad00d12100460aa70c001e080dfc30001c8809e15c05c0030bb232c00de080285b00eb0081ae08001150301ec805a19f5f0002a0811ae500015c800c50cd8400d2b49960002408058a30115f8800e0809929005fcc8006082ed59000050816c08ff10d00004882f60a56340078076ea4004e0826b6d000460805804d970001e3b2b9c008c135bd4013008b6d4007e08017bf29b5c0802c169fe8009c0801e4f1501f080700807dbd0028508012,
  0x8001d309c540800c4f69080014034000000a0800a7f184a6480740d70840010022eb40006080157d018768812e1f0bc4012c02cb8405f2a3bcc000b008000e91fb3a08022080062f00273c8024080307d0004ec800c744e7c0012108b28001e0bc304000c0d9b6c001a55b19000060805945020dd4800601de48002a239b9c001008003a904782c807253b7a000c60800fbb005c948062106130001004887001f40807f5b00459884840800bdd00bf40807a084793500005c81140805c1d022cac80fa08000532b3470802a022f74004a0802849000b488042080144d000dac801c04647c0140063f1c004c05502c004e08930430000d8802008002f54a0188800404a7f00020264710004e08004630202dc801808009a907c5dc80280801c1300159c804808011450027b48042053ca000500802e0700050080280800f4700c7b0804e,
  0x31b7c8066005bf68000824d8b8002a0800f95002044802a0800185127c70803aca7fc4001801b924002c07c144002208146c50006f080600801bf7052b3080681811200006d88fcc00420805a5b0051508006192904001840697c0022107c70005c080aac50005788004a48a700024a3261800300432a8006e08007511a90a4807808035090632d4805408405590000bc80120802e1900c710800a081c7390000b480800e54e4001004aa0c0036080164f2172f080980b6800016208008f50548a485280ad2fc01da14edc8001e8e0c940040080d1810011dc802008381b500043c80b808004250133d480020f1928004008001af080077300892900121affc400420809a910002a080480802795006090800c08005d500ab48800c1f3aa000244304b80018080006d298428803c082a485000d5080a43b2598001008005571e5ec88024,
  0x8016090ec13083f0679a70035c080028100b318811e080015d05a8648056080015100d93080840802cad00fec8802a061eec002208043070009908018080107b0013e080300802185061080804e06af74000208361b70004608004095d643000018805048de580018083752900009880181226c80012021944003a0828115000240802ac73e54010e08000b5078a508062080e42b007394800c08050830385cc8076d921f800380805d6700b82880220886c5d0001448180285b34043408036af006674834c46d454007e0800bb915e1a8800ccbb740001838a5d00090080c31700063080500800ce5009df080540800bdd002b88802808003df01aad880081f1468001c08008f501d310801a03322c00240361dc002a08000a70160c0801e08073e7000d3c800608005b31f71688028080463d0131e88002085fff300017c805e08a946900001880263a33f4003c080568f000454800a080bf330010b082f4,
  0xf67fc00040788640050080004310f564802408008c30130248216bf4380012a0368640246081abe50020a0801a0601e4002a17bc78006008001eb1a22e8801805e6d8000a0837165000144801408cae3d0000448016065c4000b41ef10800063026f4002c080890901266480283b72f400c808012cd0024dc80580c0f9c009208a2d850000408142cb85cc03ce1194e0014a080364d0013e4803c85a1f400420801fb50054b0800c08009f5004eb8801603f74400260800167c5180080660ec5b400fa08009c700c0c0809012e820000c1fe348001e080036d0adbec807a6e94f8002e080097712e3ac800e0800f4f4383a08012b38f6c0030082c5d500016480280808f71000444800c618ec40020c01d5c00968544580010080035f080078d0075790072c9090c00202dec24011858251c00c20800a1301cd508070,
  0x8021c7002e748054342fcc001e01b450004808010c900b7c0802a16467c0012316ed80018b463a8002c54b84000420f6b2c0024027254002a0800f471140a0800cbee1d8004052b168003c0806521009030803c8e56a8003208011c500835c802a080059f0ddc2082e608000fb9dbc0c81ec0813f9900051c8032053378002e08023dd0008348156080f1003a808008e101cc80807e040c14000886c23c00060800b4722c62880240998aff000020800669cd3c003602d6880024109d20001e2568a4000c0c479370000048012080004f080009537e12900360c11ec9000004801008017e90a2bac8002080602f000308802a0800bc3016ed4806c0800e172bc2ac800608001c908006f7011321007028a64000140800377004628801c351d200074093f51300003880065518240082080010f08001751bbb394102081c28300033c8372280000308000435da201000808003c7022570802a,
  0x80474d000d8c81ac0800815114c7482382009f401ee08002dd06bc908210080020b0310d0802e0800a7f0208d48072209970000c80d198009e0f0434003a4d6c280144080044909126080aa86e9b40018080951700e3a480042e047c005c3636ec001c0b823c00066d2ac800743c78700006129224003407e06c016e05382000380800511010c30802e0802f11002db4807a0c7720009618091401fc0e14740186080017f080019103db3100b60801b6b00280482c208052e5007b00812224284c004c08179e30000cc801a1341b0001e0801d9f00b75c801207e8900054036d4800420891d7100005c80820890a69000060801808016f9001c508012d0569c000e0802e03008470802201eeac000c08001b70570e48030080ecd700659480244832f40072081cbdf00082880740800557009be085f408194890000b882be2e68640004,
  0x80cc8040608001a5179bd48246080084106060080380ad9f00060287630002404689800f00800d3d00c4188058080524b0011e880200816da7001928800c08024fb018f20801c08006b999bda880b4080139f22b000800212757c001e42f8c000a60b7894013808002875b58c480320807d3300032080b8080007f080083301fd7100120aa55c003215b0d8002407d0600010b0c940004203da7c017c01cd54024608008cb77897883e433da30005e1a2cec003201a410002a10640c00220800f1715d428803c0801b5908e14080200800f6b51c70080721054cc00b208003051f852880961f48a400de0cf090004e08022730dc05c801405695c00168218e0004e08064c90170948002082504f0001c0800408120370032b88042080a021001a9480540d9c5c002002c9d400367318a00024082431300093880780800d0374c048809a,
  0x80417b0003c8802e0887c4000c0ab8c400a408001f708004cd00a24d010e0802309077620813e0c2c2d5000004813c080059908005db00479501dc080041900b744807208fa50000a0c812401282107f400105395bc001808001f3cc272480ba1612c80030546678002008004090101f88082242b7401860800755001e788030080041b00b14880500800125017248806609bf8c001e246350003c0801cb503dfb8800408001330b2ad0802608020e30061548328080250102b3a481ce9f574800201d42d800549f7610014408010c9002d988006083d52b00038c805a0802fa50112a880240293800004080061faa2158806e12c29c00280e1e64005c0800d8500125c804e11c828002e0846c3100009c804a080030510320880049bd9000026080df1f00067c800a0800af13988208032080030101a32480160999f0003823116000240780e80036441afc002a,
  0x803c5306b8d4800c081b4d90000848042080e761003390803008bdf4d0000908002080c8c0040d5282c005a0800af3056628807801f4b800fe0bb4f67000004800408010210015b48020085988d000034805a256f10007c080775900e3b881ce22bdd405dc080062b0052bc8066080047f00337880a82c797800126979ec001e08025270007988038b096f8000644744c006c080096b0962a480420800f5b415210801208799a90000c4800608024af00466080181d2ff0006a08001330191ac805c0f2e7c003a083bc7d0001b08096080728f006a4480f20df16000520a21f6500000c80260617b0003a080907300144c8042080013d00e5988038114bf8000c0801471001d3080c60224d4002808b459900003c805c1ea14400241eb4ec006401d19c001a08140330001e8807803ea6801bc08058df0016f0817408043a9018f888004094f800030483ea00014,
  0x804b1f00d854802c02c7ec021608022e500371880a2ae1ce4000a080033b04e1b0802a080af5d00324c803e0800d2d0070a0812a08111fb0001ec820601d380011229b98c00086542d4001c080055700803480180808ecf0008dc800e08c7543000038802208630c5000174808a484950002c080903b0001d88088080074f028a28801e824cf4003e6733f0006c080276d000988802a1029d400ca080003d08000831c0fb1003637fc5c007e08a7f800f00800407003af8800eaa0e94021620c90000e4025288005208003590139bc806e02fd68009c28ad80039c0804ec101b1d8806c08001011b2c908046080127d00891c8030074d8400d2080035b01b96080500800425509a4080220a8e4c003806841c004c0800355061f8c800e0e2e6800221c9af4007e080d45f0013c8805c080132700262080720800a63250d548004120b3400060901399000018804e,
  0x3c1e0002c0802ff5009608801c0800095227a308032106514004c080e72f001fec800208001070df9d080280f25800032076d54006408009490459fc802008184310000d4804e0801a51007828802808083350036d880080800aed05c67880420805a4d007bec802e08009a339eec8800201e9440052085830003008004ff005bb0819808001bb080047f02850103ba080009d09f7d480aa02ac5800d006eb38025e76134c001a186638001208039a7000464800a080161b002e5080205e0930000a0814add0000cc800e08035b7002f008064128d780002080028108003f101f48d006c189c94001edd6ea000104fad00008c080b795005608816c080177b00741080d208003df004f448006024ba000060881a4f0000b4803208021b502e090805208057d300f45c808c081ad3b000b3c806608001370136d8801216fec401023019c0001208000bf0e882c824a08003350441a880680800f7f0074c88016,
  0x800a2102e5188054083d3e50000c0804e08005e704e51c805009fbd4003c080265900820c80340ec94c002c0844e75000304802a0802bf300d9588040080238300904880900806a370162a880380e4938000611588c003a0807d1d009918801418e240011a0800407638954801e080611b00929084c208002810a92448042172198013c080002b05cfd0801e08181f900012c806608013690881e8806c08001c9026070802008031a90006d0805808000c70a7580806c073ae800020800d2b4293348040034bcc004a0802b33001150801008062a5000d50800e270f4400641e0edc003e08006d32dfeb0805e0b6844003608000891117388084080052f075c608026080143300580480160816849000d9880180809c5f006e5880d818000050800083577cf9015e5594fc00480492a4001c081c2dd000834800c0602f4002454de3c003671b338030c544c2000846605280206850e640256,
  0x80cd9300303c80420eaf6000120843133000054800c082acdf000b04804e0801de1172728806808005ad1a70b88084167b3000605b0630002a08004ff860134801e175ba0006c024d8800040fcf000006080800b00b874803e08014210015e8801089a8e80048370938006e069ab4065e03b5b000120815b69002d9c8042095c28007808007510054188008050548001c44ead0004e404cc4004a0972d5300002080100800c6d138f0080b4080172300103880180800e4b0053b881e6080057700cf9c803608032ad051c908062043a44005ab8076800180800b9902a808801222021c002461cf1c005aaf7e7800c40ac3e0004259525401d0050a9400b2048a38006e080119b0654448048a5b614009c0803ebf0459d4809a0800d0f00c18080c2080060708006fd0051ed002e3803a000440805c47005b788052084c73b00024c8006,
  0x24977c002a10bdf0005a8a032c00701e5c34001a3a445800c0080006b08000ad205fa9003097fbc80004081814300036080260ce2fc002a06c140001c080009708001250314e900aa02d3d40052b83650001210eec400a408014bd0bd25c80b8080015b0389ac84bc08000c10800565020ae501564a2ad000f03be410001a06109c001e8b2d40000a0815151002fdc806e6724700072080366d0072ac80580bd45c005a08005d11e48a8803008019930038e8802408c9349000060800e080042d005c54808402128c00be1be0400062080016f0414ac80060a0ac910000108006bedd7c003006bd0400240801da500202c800a09191fb000018803002074800980800bdd0252f8803c2023a00054020b7800ac080030102e4a0813a0801ae300ef148256553c80011408203db0010c8834408014b1002d70810e734a340010080044905904c8018,
  0x80006d080010d26a80d001608026dd000b58805607ecd40052080058f004698803e11f09c003c08000a308001bb2dfe8d001207f510003408129dd002bf8806008002390171d880720801e8f19f6d4800608000ad0742988032527d94003008d44c00ac0fcd8c01b817627c04ea08007c95d9d9880741dcbf000360824a3d00022c8036080708700042881ce082119d00119c801e0800e6b084020806c08017a50515a880645d4a40000c080101f001cf8800601d8bc003207b3b800400de1f8003c0811aaf0006c08012080170f0010bc803e3315a0007608005f3064a04800207ca90002208002e702c91c8020023e9c005e0800fd9001830800858a360013633c09c002a06c5a000240805c39015e2880c80801a7d002878805e5c355c010e08002a503735081ee2a13ac0232080001708000c569d4d101740800b29003678809821bf680154024cf000183d6a40006e,
  0x8001f73417708006080878f00082c8054080356f0062448016080050b00555080023d867c001208007eb00f938801c0e3d3000140a0200300000880245214e0009a2063ac00140807aa10019248070114b1c0084066ccc0030181e9c00e4080010f16c08c80c04c809c02c402028c00500839ab10004b480180800529003e0c80160800dbd0270f08594a52f28004e080232905c18480360800455210cc080140801727007048804001f87800245fea700032080b7a900780480120820d2b000ae8800a0800e35001d0480080802a6d00baf4803c0804be300bfa4801208020e3001768800608004d53f63c480600284ec00786a27b4003004a9cc00e202bd280068035578018a32db04003e071e18009608009fd043fc482fe0800c31006ae0813a08000950251bc80be2c1d50001e08f79d50000548074085b0cf0000dc80160808c47000420801e08004b100c7d48050,
  0x800b11c15638803a1ce9840014080bf33000484800c080019927c4dc801608009eb070a888020081b383001628800aacf46400060800e9b2b1718801e080ae59000f3c804a08022630591e8800404eea0001e080122944c52c802cda96740048084817b00004c804e0c232001144cce28010608001397a790c81e20b4218019008000674d8c98803035e2d8011cd73ef0013624fad4007208293c500036080860802fcf01ffc480340809640128084e71f00017c803c0209a4003a080067f012d50800c0233e8004e081d30b000b34812606177000080804bbb000e608030100004903cb808010047e2000140802ff900b078805a055b44001001d31c00de4f75f80038020b28035e30000037608ccc0264b04f000fc3a0868040813872800429450bc00400393240026080035b16c2b88004080006d08003011755310036080293f01cd6480aa,
  0x80010708005ad02e6a9001e080394d002abc80400805dd300b364800608001d307e720801208001370186e4805c0e68ac00460afc08000e08031b100258481500800a6f008a5c817e08108cd001ec0806e0802fab0ad3ec835208001332cd3c0801a08007eb00e144803c030484005a10000c70258e0856a080570b000764802408251a100008c800a0806ac90002d08008080434f00d0608046080072700356480361bfd38000c08001b106c870805001e470001e2463c4001008001373c94d48012085774500009080189a2840009695274c00020813ab700047080102af0300030b16c90001a72953c0046044e5000080df1c0003001bee0003a08005d1025f1480d20e479801c808006f1002178817c01bdc0019611ad1403740804bad00343c80cc08005bf0049b48046080310900f1988002874a2400d0080122301fb548032080033b00d88080280806317000330801e0805d7900f60c803e,
  0x8000e302eef08044047308001001a1d8002c0806241000f10802a0a7594000a0800fbb03f5e880e008051f7002db88096043a5c0040080031d05d90c800c83e62c0002080093536ba208042080686b001c1c8066080009710be90801c027d98006ebfaca400900232c4012a0800029080009d216679001404c22000d002afc0001ac28b8c0190080229f086e2c81b2d243d80024080c0130001c080ae080232f00298480c4050e1403f803fbec000c03f064001c03708c001e0b3a6000121c4c9400360800137075bd08020084c38b000170803c03c4480006541064003408059d1009edc808a0e23b000a8080bee5001bc0801e0492fc003c2ba3dc002468055c0012080029533daa08002d15b9402020800a7f15e7d88186080fbb7000624801e30a050002a02978400020801faf0a54e8800c02cea0009c,
  0xded5c006c134a24005c08006f10068cc801044a354000c15288c016408001cd03e00c8066b4f14000580801073002af0805a8bdf64004825fddc000c1803540026085c525000028801e0800f0b01d5c4800c38299c012a0800641029f4081ac0801e6d1418a88162080d96d001f6483ca080137b0181b0802a05dc5400060800e8705c670803008000970800119021271001e0802aeb00810c80020f9970000c08006a303f1b880a80813a410001b8805a10151c00720801a87032db08036081c4fb0013f48034080152b00c8648054080944f0003248036b5009800960800409014bbc807a105ec80016037074003208026270009f880be080015b152f6480a2080080fa05d088194080127d000c5080100807bc700ae908038081893d00230080361203dc0024080023b08006230066bd01a80b7144003008019b101dff4830008236c30001a48282bfb72800248a9db0002008009f724a6d080a0,
  0x4af5fc0016081443b000ba0802407c2180048080375d02698880ce08006534d0b3c80160800139080018515e281002a08000bf08001cd26595d00a20808e79004d2880da0671bc01aa0f0b6001749b5c580046087b04002a08014cb1396f880780398b80020081f1270006f8804e080871f000c2c83be08008694fa3d081bc0805e39002028809008001d3009d68801a080c7e10044548054022ad4000a080079f01b5888024069600007408075a101b968805408018b3014e90803c08002f9184918804c0b2f2001b0080002f055800800808004cd00523080e808004b11ac76080b45c98f80006080025192057480020800871008a98803c0802e39000d70800a02ce5c00200801ad7022e7c80780818a9100124c80460800c5f0d542080200e4c20007e0da08400de08747eb0000b882dc1365d00270080010d00e630800602a82c005e0801cb70226f88002080ffa9002a1c803444c46c00a808004192d01a48018,
  0x8000d30800151121129009e096ebc007808004bd07ee5480a60800713006ab080fe026d9400480226dc017a08006c50b83f080160812d25001b6c80200801ec500b5e480b20800745366960804e08063050013448036047d780200080229d0007e8801008a90eb000078800c08031b102d12080140801e2b060e0880820e25e400bc0805507000c44804608041b70004b08120867150023a032274005002cc0c000cb79b84004893786400120803f91028cd0800c08005290030c8809c08003c7015e80803408456850000788066085127b00009c80c6080046909eac080fe01e82c027c02af1c01e409c646500000c8140021cd4001c29c58c00300517d400180826b7f000144801a08023d5002ff881a208115e7003fcc806e05bdc80034081a91b000f0080084e5fb0004c08004cd0034c8805a053cac001e08002ab04522880bc47089000120801f0100350c80a802fe9c0018,
  0x800a49028728807202d444004204f7d000980800d850017c080fa04437c00f80801d530010b4813c04f9740162084e1b700006082e839075000780f1560000c40eb58001a05a064001853dc2c0042080354106ee60801c4fafe80020259a68003085eb080108080821f0002388012443414002a080334700a480805217ac84027c08091c000815316c009c14d0dc008202f1a800320829dd100007c8010037794000e127768005a0cc96401300801b6b002b2c80cc020bbc003e01ed9001000807a2d00681080180800bdd001620804a0ce3a5b000004800c0800d3d0177dc80ea03cc2000300802f6f00b8c0804e0805713000c94803a08008a5081f30808601e72400ca08017950322b08104909208001c08018eb02e29080a8080109108fe80800e07dd2c000a8c013000e008017b90f5ef08034,
  0x85839d000030801835a6000048075f30001801cbc000fe08070ab004a0c80d20800ed50175a081600825d7b0001e08066d2e82c043a40e62002a40803eef00bb088018020f2800120800481020dfc8062a553c000660813c150000ec807e0800ed100602880402595d8002a0371c4001a03a250003c0810a2d00011880180a33cdd0000088024080091d29f18080360801bd70e7b54801c02004c0012028de8007a080038f0671d480280801073006d4480840800b2336d9bc800608001eb0079e080d40621f800a008002ab851b988120083ed7900034881945f94b006c00821d850000b0805a0805cd100074c80100807e6b00714c80860804f2d001990800c6f4688001e0a48dc001807cdcc005e26f130002a146dcc000606a770003e5e51ac00100800dab0e9964800c080189d002a6c800808a15730000a48016080006b080051b039c6100540804505050b388090,
  0x526fdc00340800b5d01674c803c081c6690003fc800824b704003c1d986c002808003b900f27c80020d08b800721f22fc00960fac88028802c96802380801bd1000d98801208002cf064c5c801e022d88014c0266b000760800679004194817402c9ac0198085cec001e08009230033f0806008032170016b0801a08007ed1219ac80545904640036080d2b3005d38801e080298f004cac802a0800083052828800c08000fb08003d1034521002a33211c000604d80000647df208005a0809f23000b04810801e26400060807bb3004c6880628f0284000a7b0bd001fa080fd6f0005cc813e0803d1f0282a0841a4ed0ac004e080035501adb080ee080329f04dfac80b6500ed8002a0800de72b29ac801e232948000a0801b4f0c035480980825fcf000214800a080b46b0019e080380816087002f30800a0801d5d015fcc8020086fb570000948010080038f08003a100ac750006,
  0x5499980192080065500a94c804608602ad00007880500800e5d16a648801c08000a7245eb080c88dd1c000d208185b70000d4805e0523e00138039f9002fc381b38001609a59c00360800cb30070208056151f94013608237f700007880fc0804dc90140708006103e24001a081651f001c9080123e630c0030080392f00049c8028080161b003f0c80261c5010002208004d50c48fc803e2d38300006080021d13b424801c080151100179480d40820b9f000154808a0806727002590800609b2540022670da0002017be20000a08ff63500003c802a69c3a8005023f6d8008e082f1d300024c80ce08250630000a084543a35a8008407fad0017c0800a99234cb88174080009708001d31c4831002e40a0f40036080096b155e98801a08696b5000134801e0802ccb038168800c39b200002808007b5026d9080620800e57068ffc800417c754006c0804c2100ec0480bc,
  0x56d30001408034450007d8808208016bd0024fc802408001a50b15f48014080038f5083e480040802f4d012474802608000971f07c0800c392758000a0262a400a80f218400200807f6d00110c801009da34007e08004631214b880320f00ec0036a65f58004808004cf008228801e084d0a70000dc803c0801733015acc80de0805029000928801c97086000800225e000461f4ed4009808033ad00233c813608005f33b73d8804a0801505004ec4801c0800f6b025aac803c0ee86c007a0801391011e00807e080033501294481269d7728004e27259c040601c9b00024071328001804a5f8007a4c8f44004c08000b502268c8048080610f000e7c803808008f58cfd94805208096fd0033188108082d1c90006d8801a098d1400180800fd10061cc807808006ad009d248042080062300e38080040800dab06a728801a0803275084404808e026e6800788339b800b0,
  0x300638001e06d54c001e080001d080021d07f4910018080247f02dac0802e080c3070001a480bc20f4c4007e08002870317b08328080247d022da08168091836f00003081201c197000441b7e380006221fcc00100801c4b001d4c800808009a328ccf480240800ffb35ea5c800a0815a69000f90803c13b1f8001e080064d080067900351d006e1698a00088279cf0003e05629c002e01efa8007a0a2f9402820803ffd02140081140800955002848808e0273e401ac505e140060081619f00019c8096080045dd61b8880120819fab0014a4801e080002b06a9d8c05224e2ec002c0bb7b47000004802208022250f544880560400f4001808517bd00019480160462f0007e01dc7c00360831d1b00097881141000011625d4080fc0803d7b0005b8806e141f34006a0800b930069188042081f4d5000a2c821608001153d6518816218e51404860236b8016808020a1017a48800c,
  0x240f20004c080bafd0016c8813a6a8cac003008001b10755e48022514650000808069650051a080120801e1303a46c802808458870003fc80140327440034080351d0601ec815cccfc540008104174006009149c1000034803ac640200014080035515ef98802e02f3c40042100003dda19d8801e080eeab0000fc800e08002330a4f00808208000a30213fc80c208003351f63d880a823d45807a2096b5f300000c8032080058101178080060814ae900044c800a08015c1002b208026082fe4000a080006b080055d04f501004808000590489908068080f3590003e080180d55f0001008098a70001b080080dcac0004c080df550025c880ea029db40006027eb8000e7336e4004608005095eec60805c08002a54ffdd880180803029009a28802e08079f70038c48026080076d002c50805a85f1b4001008001c90121a4807208005110d0b488014083b6a70000b0801c0331f8004e01b0b4043a,
  0x366f0000808000710c790080060c7c047000004804e80c8b8003c082e5cd0004a0801c0800f430cb598811a7a67cc025e08038d700244884a095b4f800120caa6c002808038e100bbbc800808d1fc0070080e0f3004efc80180803379008964800e08019450009f88016080044f0e59d4804a08002c5131f68805a0ae73c00c408180490023dc800837d8840052080c2800b408018f50494d0801208005090cd8cc805001fc9c0046162ea000c80b24f0005408022e10b4748800c2e8fd0002e080022300a4c4800214aa300048080e95f0004a080060800cbb03a96c803a08000ad1aaba083362eef3c057208005991351708006080154303325c802208003fb2e5000801210f2e40006319b30002008012470e76d0803c08012fd020dc880300801ab1020ca8801e08a86d700001c801e0904cd1000040800408000ef080014b2e27090008083ba4900011880280800119138918803e08003d1077f54801e,
  0x801c3300508080640800b8906e718804a0801ebb000cdc80280279b4009208023b1001610818004f9300132ac57cc02940a780c017a22df90017a4dfb0c005e08003f1010380803808010c90140f0805a080128f00d264801e0594200012080486d0007cc802208003d700cb28803c419dc0006e0db3ec008e0606780024080001f3552008066187bfc00d8c9b61c0024ce01cc003601ef30000ccf5f5800300800b51017d78800601b7bc00c2080243d00eb48804c08001cd9c0d50806001f950002a08008ad0154ec807a08007ebcbb65880580800b65125cb88156083059f0009cc820c080015b080059300d4d5029e080abc500019880720800bcb0843fc8030080760f0007448122d508900004080824300661881d408009432610c0802008003d7006200801803c97000400b229000320802f83001264801042315c001a18d838008a08005e7004784803a,
  0x41cb2000980800aa9003530833a0264b400540a1a7db00000c80420800ac10124b080063885b4002611c2a80088024c78012803dc1801a4143030001e080025fd2979c809402f0c4006c0800d2b001194806203d790007801f8e0000a219984000202a148008208040b10192e48008081da0700100c80481398a400640801945042c0c804805daa4002a0e9ec800180b6ad8001a7938c40040080240b003c248042080038f010a7081e65f7e04003e0802527043c4883fa0800d03041d8482be081e5890000a880144289b0001238abe4000408000c10800191034c45001a081b179000b90801c0f6948000607356c00060801b9d0b0400800e0806b5f00e65c80540841cd700018480100dfe3c00548fb2b400560809043006628809c080041b08005b3004331001e080024108002ab03f91d00220fcb10003808006f10915a08004080095f0af6c8808c,
  0xe32e4001010afc400420800acf03532881fa4a2acc040608004252f3118800e0c058c004c1731e4004a08000e501814080cc08047cb005978801e08006f1009fd4801602724000540816da1000ee8806c08005ab022bc0801a08633c00e20cee980086080139f001e4c800c080032900634c8052080156b174d8080c0080011b080025101bc0100180572d0000c0803dbb045ee8805402235000140d12880270080107345cc2882583aad28002a0a1b1c002808016eb01683c8018080040f00411c80620800f43001fc0800608087bb001b5c802288809000060806ef9000b64802c08006b905fb3480760800029075120801e8028fc003008065b9007e3c81d0081209b00016c8030161fd4000a18add0000201b23c00641ecc6c018eaf05280076038dcc00060800a31056f10806c08016db01810880bc0c0440000c08091270039e88024661c600160,
  0x401ad4009c1d07340048080002b42ca0c812a02ce38003808005f300701881ea151494006c44328c01380800a93005c6480061989300068053f0000180818215000170807208021af00bb2480ee0800e270375f0820c080474d002d6881c60800f250033b480ba032e9800860802b3100155c80040801091008634806e0827bbf000248803c08f735d000010802e02121c005ab7858000020457cc009633e870006602bcc4002e0800e3b0059b8815008155fb0015788030080150b1484b8801409700000420810453000b6c801e02fcc0005259a7a40020089b72f00004c822608002810831f0848008017c901a970802608093110044ec80300ee64c004e3d8fc8003c47d6b0003c08000e90495288042080019924ab7c802e08d4c8000278d6f4001c08014332b668c801206e238000c080004f40c6808080080930b000e8080ca080368f01b3b48020,
  0xc4a7c004e0390c0029015332000540802c9f011ee88016080293f056d24800e0801709001990807e5694c4003075a31c0016312c48000804aaf80016c1eabc00440ccf53d000004807c08011c50056dc8048080663b01d724812275362804d40800977040150801c080138701846880060827f4d0000cc8006080044f0212a0800801c6f000240807b550034788036d860f4002e4d430000240803f6700c82880140e53d000a00801a7d008250802c080b5ed000ea882261aca3c00a4080026908002d70093c500660c7808006c61e9400010080024108006bb007fe100360800a611599e4801e0801d391780c8802a08005570425f480a801e36c010a0902c0027a08002930b2bcc820a080064126d01880540812e41003b70806c080356501d6e880660806a670009fc800e236e300042081154300212c800604cf400070080025f1e7320800864faf00036082e49900056c8030,
  0x8003550fd608803208037f70013ac8024143c8c001e080016f023c8080480822b590000d08060080736100aed081601a42d0002a0800c0b0020c480d20bb2480002080148d007a1480ae0800be1314c38802e080013716796482482f915c048c08000650b2384801c080ac570001a4805a080009d080013704e5e9001203ecf4007408007130037e4803c691b8c00360811b63003e68801008007731e3ac8801a3c0bcc0058080091d002d0c80d2080217d0010b0818c08000c708000df524629001408006833536f0800410000533ee4e8803c08000a34c4970803c0555a80020055528005408002ab0d9750801e080022d02f9b4801c02afcc004e0803d91000d208048080d98b0003308038080890900f760802a08057a90014b481f6080030100516081400800a3100e020803c0805bd5023b8883b861bd38002c08005cf00f8e0800608071690002548058066c3c000c1038cc008665638000167e1404001e08002e739e298801e,
  0x80fb7d00129c801e08000b308001cd057871004818f42000020802e030029bc8070092cffd00000c802412cb0400ae08668590001088018080648d0022c8809c0800a3d00a11084a602aeb40012932c00004201baf400160800223096690801e0aa8d4003e0800f0d046d0880d0080219700eda8837408009eb00c230809a0801ef7001764803208008f501958880040832b3f0002708008986660000a23913c003e5544d00024080062b0027e8803c04f6300070038a90002a0d64dc002408000651a06648006080044f04ad1880560a017930000148108c1a4d4005402f0fc005ad9507000c008000bf017390805a022ccc02560800ddb0f23d0856a08682c00422f6688013808003f546360880140a0b2000247141580018080051106b408800a08005d101b81c805a08002a502b320805608006a115866c8018c62e340016726b28005458d6100024,
  0x80aef500cb7480160800139046d7080182deee0004a080220f000ebc80060806b87000d0081180810187000570804208000c1139d04800e08003b3005830802207181400600830c49000a44801a28a938000408031990126f0803043c6b000380807dbd011920804008052ff02cee0801a044c44001e0801a2102cf90805e03b0ac004847c064003208023d5007e80809a080147500249c803238e088000c08003fb398b908136080309100899482247948dc061208002830077088030080b62900197880640abdb0002c0824965000628802808000c101c6c8800608004ff0052bc800c0800815b1ca44804208000b5813d8080500d9ca0001001bfc00068445550002a080c4990067ac80ae05c8c0001004d7600072031e54000608002593d10d0802a08017cb021a14805a5c59f8001ac1791400100808843000c3c80060800b7b0084a8800825d0f800160800fb305913c8030,
  0xb5a97c03121125300008080560b0002c0801e080042500fe54801e080006508003fd076c49002e0803b71000c0c802c0804c1b001d4480241d5c94000c08049e70075bc804008000650daed480e4080046900ea3c80560209c000060884673000034803a08013f9001440805a08037f30009fc8080080049d00de9480d6082de1100036081e80803e3300083080480650800078080094d059870801e08007790296ec80120f90d0002a080076101e5ec80a00c7e6c01d6073d30009a039b1c006e08011051848a0802e0a96d4001a01ecd0000a080004f08002e70a3f5d003e0802345006ec0800a08024f5013a948050136f9c0102080052700c698801c0801369002310802a08109c00ae080005302f5e080320801e8f0010c4806a08e788003240a63c005e08010bb02b9c8815e0c40e7300000481a40c98fd7000004801008018a7050c1c80500801e7100b1bc803a08000c508001b70d16710048030c000494080017b08002bd046889016e,
  0x802a89000f78804408036cd000a4080102cb1a0000808000c70210108028080017505d540809e086553f00017c8036080138b071ed8809610000b515c724801c04443c00561796f800640510c0007a138e2c00f408006550508a48008095f3c00420c5930005a0827b0300052c816208000a3080013d118e59000c080016700de408010139f200002080022300826c804e08001850800355035c0100de3571b400480698cc00d608023e30052c880420800a670050ac82e4b56fac0402049138005e0441cc0042094098000c0272a00042080166d09e814801490c2cc00160801f490009d8800c134f1000120800cbb00aa64802a08404e900004880740801ea105fab08078080038f03b1e0800a5e221c00b0db226c00061e0be0001c080c25d00037880320ec4d401daa5b4b00012b4cb5c007c0802e07033ec480c6c6184801ce04323c00cc,
  0x8002f91ab96080120809d9f00c374801c4a5c2c006e48a14800a008033c1089238801e0800049aa7d14801805a684001e17f10000560801aa704775c83f00800089080023b05737d023a080221b002200802e080468d00177c8012080009708000ad51ca81004208000c7031884801408244d500118c80706ee8e4003c08172a900012c802a07bd9800120fefc402460850a770001f8807e0e09f4004247e638004a08072950046fc802a08000970a77b0802a2cf2240096121a9000120801a17004574818608001d308004c701b2610064080001f37903880b608001b72f67ec8010dd7abc0002066008006406f540000c05b39800300801d4100a488808014c4e8006a080074521c18c811404ade402ac08006658317a4800eb2fe38001817924800420803d9100a6648006081e1f3000178801c0f3c600078080189d04d250851615d134001a08011a5001090800a01d394005a,
  0x9e5b8c00280800c614ca58c802a1e65d001160693a4004c4ebb5c00a20804067002b9881047f7740002208427e700042c8014081ea6f00037480dc080012508001af0f7cbd000608002c52f02b08110086f7a300017081020803d0d008cb484240807525000b7c800e02b928002208025010094ec822a080089f06d210808e0800b030dbf3c807ec02718001808001f3039c78809009b0e80032080269f006184807804ee0c00c021f7dc00520800259cc3c90805a02696400500854b400640808641000b4c804e080010d0800133387139000eb02cf40018080079d470b7c804ca687d4001a1d7040004808082b10003d080d8080008b050a80824618cb6c037e0800581539cf880ea085a4270001fc802208003710133e0803e5ddf0c001002f3dc008408118210022a4800c1def1400420646e0003008003d1022440800e08002bd25210c80a04f4e7400b6080041904c688812c,
  0x212340074144f04002a0c5878001c0808663005a308032080561500119c80640809f7700045c803c655014008408033350017ac8002080232f010d80800a0800ad91eb2bc80783481140006092f0e9000030802ca09af8003c08000fb029e60800a08045c7012e4c80020803be1000428800608019c700e43480160800593793cb080480801feb00084080784c82d0000808020ed046f4080760800c730061bc80480293f4004e0797e8003e1c5544005808015c503260480020801cf9001d4881c008015b500223880781a2098024cb9589005d8080061701e1c0805e0805e39002574800e12d358000a06c324001a043fa0003401c6380032a6d344001e08003f10b984880125a2824002a0839d610003208040918120001eb67d2c003c080ac150007d480320801d95022d38800a08007cd1cb5ac8012662d900044080028101bc88801e20b4bc000c,
  0xaa3eec00441d4304001e080158328c0a8806c83a43000d8080a1530068c0802208002ab01e954800602a870001e3f831c004a2c35a001aa86a5cc006c01ca3c0010080a1e3000ad4800208002f93605b080343b7588016a086e26d00007c8072080dbb9000fb0836a080093504359c80b40801f1b0a284c80021e3cd0022015525000b40800083091ba8800e080036d00541c804c080025f029de4805a09d0e0002c409e88001c080113901833080360800e1d00ee4480080803df30025ac802808b3a8b000024812208011630016c08030080026534bf208004807f48000606246c00365a43e0001408007270020788030024f0800a2080021d006a8480ea084261f00004085e86df3d0000a081cd2300012c8008080033b0a7704806a08001cd374d48801a0800083032a648058080254f0320c480c00368940044065e2400be080358f00a770800c08008156fb9b8802a,
  0x586740032080003b06d088801c08000c123a720800e18124c002808207cd000774804e080058102875880140816b7d0005f08040032970004e6dff5c0002052f10002e0811237000d5c80900201b40006068448001ebc127c005a08005db0039a88002080078d0277e480d002f18400a208002e30b079080300809fa3009e70810e0817549000b7c800e080026502dc988382080ac8b00bed484ce0800f43008298801a080330701563480a210b1c0003c0808159000758803c0806bff000f50800c080655f001c288024080062f017ad0802a08000c701d95c805e1d10600018140df0002a0800517029964803e08021a101f8a0805a08001df02c4048006042be000184e3530002a184324001e27ade0001e03a1a4003c1ad9140018080557900679c80162ce6b0001463206800120a730c0034080614b0007bc801e0806193001fe08002080f2330015ec8028,
  0x8002f903f2708006080025f00783c805408017e100aefc802c32df2c008e08001013d62d882c4080121d01ca408330039420000e0387c4003c0828f790000ec805e0800e4b1fbb1080145b1e88001227ee94001634d8c80048040db80006081b9b9000c6c80080a41ec00cc0800c0b01be5c802a080004f1160808028867870001a01c2640048ae0d7c003a7da61800a4083cd6f000110803c07ade8003651630400b4080d53100707c811e13def8001208002ab0dd5ec800c08002398278a4c01862c79c000e080268102b0a0802e080ca09000174801a0bd8900042058ad400ae080a56d0015b0801c08ba389000018807a09969c700001c854002099c00040818bad001e6c8048080110b00cbf4807e023730005a7e7944001416c36c0030092baad00003480d2109c70004608a3e010000cc8110c6d1bc0138c0aa2c001c,
  0xa6b42c00860d5a1000060b566c001e08003050dbe48805e036c9c006e037970002808153a7000240803c0b3fe8001808000c101d898800646b2dc007e798ab000784a3b20013474dae80040344a78003e0474d4008a0a1c11f000008802e64650c023c03271c021c180000b5ea25481020804f870062d8823e0829101000b64802a08e2525000018800638b0440026048fb0001e0800557224ef4802808039a701aae48038080133705c944807c11f244006e08009eb0098608010080260b000600805a082b31900027c813e0a0dd0006c0803bff02d34880780805975005e388002081681d000394800608a725d0000888048083ba8000a022efc00500801127000d84804e6bd6e80018163a98002a08000fb2bd6ec800402562c000c08f5e0f00003c8066082e60f0003a88062081df890018c4815408008f50051cc80ea02ab58003c,
  0x800199080025f0153c1003008015831c8ba0800608000c1018b9480ce08000b503ae9880100803e770531d880180808d5f00d7588032080017b080026500d3650012106060001c08000b384be08802a0804289000b948020105ba4005a75e920010e3833d4038408307810002148006083f90000a0800a218bf3bc80120800fd102d798804a0cbd98b000004800a08088f3000db0803008005d500f870802a0f5f7c002a08000a3bf02f8803608044a5007d948048221c1c00120817d0b0000d8801e1d58fc003608005512e74008008080050b08006c5003a71007208015d70c368c8078313b8c002e7e3240001e076ee400120800e270368a08060041220000e0808c7b00334c800a0d30b000422c6cac00780800089a31ae4847c0800047481924807e5607f8003c08179f5000490800614fd14004c08002bd00594c803608007b513cf80802c01caa801ba4a5fec001e078168008001fc28017e,
  0x62b9c01f2134918013208046d5002d3480cc03eeb4034e0d01e00010193200000c0811989001398804809eeab300001880261e460400822f7cd80012123414000803e8c4007c1af064004e03c3c0001208001d301c914800c085279900021c800c91cca4002406cd8c005c0800c3100157c8016080015d0330c0801208019ed001a04801801e09c000608011592086e08014115b9800223553d40096022668008c1afd500252386e0c00a202ea68019008018670009d8800e0835dc00049fe2bc00fc08003050551f4802c61f3cc0022080037306a2f080cc08002f59f51a8803207040c00c07f98dc001208025b101841082b80800bb90024a0800a0809ce300204c803c29f184000201b0d00022080277f0044648072159f4800fc2be3f000c80399e0011a0465a40016,
  0x83a29d000510803281ac4c00345ef9440014080397d017c74803c08018b300092c80ea0805707000bf080ba08002d70349b480b408000c504d64480760800617010ff88008080c433005fc881201c5a180022080152500ad04801e091847d000048804e08046c901505480368c54d000440ad288001e080388f005894805ab4dad80010090fa8067201d334005c08011a1002c24802a09e888001c0881abd0000f0800208006c509dffc800a1fa3b800a2081e5b30005348006080179b076818801e0805387007c74802c08001c109fae4808808042dd013d1c80120e46000090080610900bbe0807a033f940028033684002408003fd0746948018082ac6b000114806c0a5e1c005a1b7878004e03f00c0008bc584c00060800241045620801c043e78000c20e6b0003c086da690001f8801a080037713a63c80120801d35000f40800a0783e400ba0802fdb01435880ce,
  0x1e2d84000c0804639004764803057348c000201ee080100080399b001e788176125a0406fa0208c8003c080363100ae60804a6410d4002e08003777dbb3080022df82c003c080189d00703c80160801b4104528880505f9a68001255ba3c00340800bc310833c8018080d99f000414803c08006fd0029ac8018080085d55a484803c05b9bc002a08b9380006080044f09d56c800e2355b000240801de10021e880ee1d6634007e0800aed16c230803008002b302c4f08008080008308000b5030201003037cd200004080592100037880200803379004408808808001994f3788803eba550c02fe0800083080017503fe11016e0802ac5001d34803c080102b04a16c8030b7aa940014081c489001abc80120721f0005a08001c90145b4801c0812f79002dfc833e0828a030000588004a2cc60001a075784013208002231a936880c408001851737c080ea6387840008b8bc340046,
  0x8849a7000050800a04e69c0062080a83700baf8807808c15801360822cc04dc08031f701576c807608002b3008958802a080440b0019bc800203c580001e08000ef0997fc800408027ef0011dc80a402cb1c00065080d800060801763083a8c8024080235902ba0c801205de50009c0800c3100645880cc41e4e0002208036e3000624808a4de6f800325cb534000a0801d7b1a1b70800c0410b8004808023c503a9388014080352d023b0080760800241420e04807e082b021000a688054a37c1000300883fd50000f081580800503003920813c64471800ae0829f2f00050480860801039003680807e0809b2f00a6fc83e4080059f05ec7c80d008c1055000024801e08001af080040f01abe1007a08e546f000014806c01ac74005208004270559b0805408057c5001c08807808b4f71000018801a8acf140082080002908000473c23a1009e0805b87004d2c805a08025430010108004080008310a268805601d17c0004,
  0x8380390002908028080004f6f53a0806076bf60001e083f1310004ec80260811fd10002c88040737808004808001c911e8488068080144d075ec8803602c174000a080010701bca8800c2258a0004e0800c2f0821ac82f6704018005e0800fb300c41480560811f000ee1bc26400b00356b40018080118301001c8010d4aaa400f8080335f00d564804808056f300281c805408c5db300002c801608001c11e5550801291b0fc00de080c46f000c3080e40800133080034700c7f9021e7bb1dc004e836630000407a208008c25d630001008007cf003150818627ac1402641923b401f804cd340012080010108002090bd4c9000802c308006c5f1a0000280290d0000e1dd37c0066351b48001801e518002208005178c163c8050082143700021480067a3228003608b26270000a4801e080102503350080580805413000c3080320800b231d87ec801e,
  0x41399000b409e4dd1000008815a08016e505ac3c819a842080002a03d39c00221f21c8001e4754c40006828a2000a43d75d80204080b435000b9081c6081908500033c8006029748000c08002e701a160803010006f10111c080c21bae1c000a4c14d8001a080fa5b00010480400800ffb000f9c801a6818c0002808001a30179d080500262f00004170f580018968718005a08015cd00a64480980804f7b0095748130085352100018c800819224400240d9d740034389fdc000e6368d8000a0804a6b0042fc80240804ccd00747c803c080a91300864c800e0803bd10061e8804c08004936d74f0815e0803b7b01a66c85d0080028100938c80040800aed00345c8026080010d0580c0802831335000320800a6100797c801c02b29c00660800c83001608802a0802a550464dc802409929cb0000248108080274d0026dc80800800175ce2f34801e077f600018,
  0x9cb12b00000880120fd91c00580a0c74002a08105e90000f0805c0800097080044f045f59005888b738002c0a3831b000010813008005ad00567080c808001c93673c080dc080051b0066188066080a0b700a0148086080b2490065f08036277f1c01420800dbd02544080de28e744003206af600010080013d16380080180800053090810818608016eb0282cc803caa8824001408003ad0fbd8c806608002410075e8814e080446f006864816e08261670007e0814603352c00dc0801ad7006dec80260802653000df081563d214c00b8d938240008636ff40048212b1c00a0b3b704000e08003b300731880f608133390001348100090179100003c808008029d500073481180a5885300000c80ae57c6c0001e0805ffb000444800602bff8002a3b13fc008408007cd06b19c800207be180036d2b9fc01005fc6640012080009703eb3880e608036af007f0c81500dff940126,
  0x28c5f8026208001fd342204813a0839f3100016081780800301082050815c0258a8005608005513ff394801c048c84002a0800713007380800e08007db0024348028080a8c700054c80b401e71400e00829b5b0003bc800a053c88001208010510013ec800201cdb0002aca48e4006a68b0c8004a08020a1000bbc8054080316d00082c8018760d3c00c008026b301823c8670792a140174352bb400781a48dc00720813bbf00060080320800cc70993bc801e0800b891a10e08040af4ee0006e30c644004c08064db0002ac80560808215000a4080100800c07117ba080020801cb50023a4800c0802c77000a9c802203dec00014067fd8000c65ea0000a8080085d00991080240805dd3023c18800612affc000a08380d7000078805c05e090002e07758c0002080094f0055f0802a05b354004e080022d08002a5024a41008408c828015a0800f592de6048176,
  0x815e3b0000c88186080badd00026c80ca0846c6900019881e6082364700086481d608028810038f0806042e7700108401ae0009a12576c000c08000c10c11f48012034fb000140804cf300171880580804417003138800c0a4a00000c080011b0e73188080095f680046080aec5002de4801e45bca000800816217001d6082c408008cbc53cd880d80311980028080014b080085d00d15900060800017162dbc800c1901c400505fff24003a08001330862e0803208dbd6d00006486365e7810000a1ad204002a6357a8005608082c700090480180ba10c002e058350001e036f6c006806cd3400120800ac101e14080040801723041478801876bf78001e080013d17e20c800e1aa79000c408e0680002080006d1d9534800a0800083023af0800c0ca0c8002a0837b9b00033c8062a17c200028080059f042930806608002ab0071dc8012033ba00044,
  0x803bd100cd44801808002950b90f480ba7d4a98003c020910007a70d17c0276080011b048c108250156cf0002024a670004008f12ad000030805a0801af3006b34800202b0e800122dba44001008004a315245480da080336b018ac080340593b8002c02650000b4361b9800100824280042080025f02e3ec80540acb2400120948d8001e02bbb401f424fa3400d208062210014e0812001f2200520038760002408001cf205e78800e08008f906a12c802a27ea080004087156d00006080920800c7300fac48004043f1400060806439000288801401c7c00082080006507da2480ec038054001208007b57106c0800a0821e2f0000fc806608000fb023be0805a0812ca30030fc8008532b34002208461510002888020080a4ad00096880b80dfc080060089da8008c08000e382e3b0818a08174eb000264800c08004c1014d0c806e,
  0x8007b500ff14804610000650d6dd0816208128e3002eec806e02ad700012054fbc000a0854b8000c03c840000e0858d4005e082f3990004f8808a3189cc017a081a66b000660803608004cd00333c801a080051b545cc0805401c5080058080006120acd880440870363000020843008000354a7900800e080a3ff0005fc801807705c00360c57e800280805cbd001638800c0800185080023b013da1001e081a37100009c804408008cb00f4e4807e080013d08002d70459e1008808010c1009390808c0232e8033c080360500b78080d8d32c70000c080083f2ec5e8803c080010f4a95c0800a08000c70d965c80200801f85089d4c80a66008a00006afe1d40072761070003c03f558004a9471ac001608036af002bf880120804bbb0008f480c60800c731b66d880360801b2504497c80189065940006b05020000e100080f003bcc804608020a1001b78803208105a100091483e4080016f01a2e48040,
  0x350f580012080b791000bdc80c01ab1f400140800fad0021448018080778100055c81da080170f0207e8800c0819e1d000ca08058080e0b9000150804208000e90800a4900f63d00020d5bd8004e04316c0016100001d08001250ed12101b8080107b02f1708316041b2c008001e0ec025e080bb4b0097d8800a080e83d004a7c80123bb53000620803f0d021e6c803409642c001e02275800480806dcd0014b8802c193f00007c1d9b980044021980007c045af80056191e3c001e13e1600076195b940054081bb69001bb4809e15d510003a08159ad00126c800e088eba1000040801e143ecc00b4080c307000ac4809c1757bc004c080051700b99481ac03e9740264080009510252c800608003a137276080160805c7d00044480120800d3d021b10804e08043b500045c801e5d67c8002a3c46140072080015d01b9c081220621f4003a08000b504e0d88026,
  0x8215ad0000a8806815f788001c08006d9101b2080140804e5f00066880e40800527341830801004f9b001c2349efc0006080001f080009dd7604100840801ff302a5b8809208ba42700005c800608000b302966880360800305008164815a0801f7b03145882a208002cf016334810003ddac000e9e35d800de04e5fc0046dcc440005a0800b652b3dc4800c01ab74008c0fa9dc001e083edef0004a0806c08bcba300002880280800025167e98803e11346402281ef7dc0024080002b080003b08f23d009a08132f1000210803609f5040054084d4250003e480d446b09400280800233017e2c800608011c30019c8800e37f79c001008a195900003c803209f03800c0ac9628035208000fb08001670136ed00ba08003e500552080b6b371940226296148005008002ab010658800a2e7124001202907000360800ffd2b27a48006d843080050080006713b0688042080158300787c8046,
  0x802c0f00a92c809e08000e50b9aa0801c0850b3d0000a880680627880088081b433000138800ca6e87000540800593160c68806e027b8400941d8254010edb15a80260077ee8005e0e7e7c006e7a0830018a0806f8300351c800e080121f0085a0801c0803f0b001e78801e0800c7708c6048012046f080042080012502654480140689e4006016432400542fe30c0148096d7400da03e170000a17172c00b6a51610006608040430532cc80d80809e51004e5c800a080074f008520800ea2b5f4000a08001b727fb108018080404503fb40809c080017b00a9f8803808107f90042b881180805551004b7880a40800fa70dc120862803f1b0004404cbe80040080359901f1b8801e81e76c00060803bf5000600802c08029ab022cd8805208002a5008ea4801a0804973010090812003d57000880800b1b09d6808012080107b00aa34807e01bd20003c,
  0x13177400109da97c0036ba7b180114080850d00096080d20fec04003e08001c105d7c0822608003d702cacc81c4081176700217c802e08005c904fbf0802c08021f5002ee8804c0800dd50023a08026080020973091c8010080345700e19c80ce0804be9001ce8800c08002dd00d78080840817bbd0002388028080d531003d088090081718b0000d8805416a5e000060ff114002408000c75bde8c801410708c0078088e3df00005c805a865cc0002e05777400f208002e764bb0083180805539003a10813c487f38002008000e501ef38803c0800af114326080dc7ff51800a803e508011c08001070620e080884b6db001b20827ba70000ec80d85aeaec002a324668000a0805ea501227c804808011d105e5b4803608077030004f8800639342c004208000ef08004cd012a990066080250709bed4801a88d6980040080a28300055880c608002510dd16c813a0751a8005e080060d00dcd48018,
  0x81fd2d0000b88042088e1fb0000ec8072080094f0b7a00801805bd90004202e83400420a9af8004c082a8390000f0801403d658000c0801a7b0c45d0801608001a5035f7c808001aefc008a407f900184080475d005bf8800c0f8d90000286273c0006080050904eb8080be4048bc005c08350dd0002bc800408000e308000e961b36d000648ece80050080517101a5b88012c8418400461e7c9800208d0bf800c053af680012082c3e30003d4801208005a7da5be080a208009ef00364c812c08c35c01360206e801e810d228023ad8f10400fc080158f03b704801801f9ac00044c84bc0006086f0e9000138800601f82400360802d49009ea0800e03df4c004c0800b930119ac803c09723c0068803474007208000bf08001a3012d01001005d1e000600431a0006008048130005a0806208b34cb000074819e0801a21006be08066,
  0x2645c0066080f805004fa0807e1412fc001c12da64000e12ee30001008200e7000d50804a2152fc003006438400b4080102115133c80481c4a7400461e8bc800064d2cec001a060b48000a08075a700707480246acaac007a08009fd00257881a405a16003300800d3f03e78083520d697400b40800d0f2d45b4805002414c001608002b3018588808408002cf011fa08024080aa39001818805408000bfd1d510803008054d100e010803c08000170a9308803c0569a0000e080569b0004648024b6b8a400a80381140022080d4e70021188044316460006408000c104a53880f00471a80014081d27b00131080f4162348000ed4deb400060800337029000803c139c18000612b524004e0802e39011fe08004c57a6801aa0800287042e7c855e53ec68002a08289cf0000cc802408f69a100003c80300492240032,
  0x80ab710041c881b00808c17010e3880520801da706867c80140809793004544805808000ef099d1480c608001071790d080200800acf0b5c90800c08005cf0998c8802803b8c8003001db68006c0802b330096f080260c7e97500000483ca080005908002b303441102a258892c002401d354003c0477f4002e080141b003e1080720800305008064806008116db00090c81b20805aef000e08809cb458d0001c08009a30019f88006080083fb91d5c800e30a870000c04c288000a080109100663c8042100001f1ca340800271ed84000608013d90e5df08040080de3d0050d0800808014d511b2a080949f5e3800180cd518005c0512b0005808000c18e3b60801e3fefac00aa080130d005810809c020d8800ac0800623007bc08438032cd002ac086a3730000d88092075f94002830fb4c00020800239080043f009501002e085c9e90002648006080563f0002b8800e080266f002174805a08070800ae,
  0xa732003ae18923c027013d43400580800af1010b84800c08000e536e5a4801e080006735a1e080240b66e800200af208500000880160ab54c00120976380038080015109ea28809abbd70c007e0801b9104bc18802a08006110550148062a63a500070080059f22bc30802c08003590143d8804608023c900de3c8128b2ca14008e0effa0000608002330c7aac80361b98e800020800e3b055c84803a02d33000020be7b4000a01d1d800740803ba7005f50803a080122b23ff0480563514f0003ccb963800ee10691401200800abd2ebc9c83de0800089080035b02df010198080ba5f000750801808011a7004e60805a09aba9300000c80023e6d2800421448e4001240874000180a2c69700001080120819841000adc80120801c4b002768809a0800b990039cc8006096e28002c6df19000ee0800067080009745603d00e0080370100275c8030089894100004c804e,
  0xa6f488000e0800f952ece1480241818bc0042080002f3f7af0800403d03800080801159031598806008041bf000548800a0a112af00000c80920619a0004607cfa4003c08026ef01ee3480a4687b0c0070c976ec00c8067b740096228ff80004094a100042080021d022a4c80080ca8ae300000480063eba5000287d010000560800e5900472c80400992efb00000c80500800223050a5c816208262630000b0805208014e700344483000801069019efc80d4021d0400ca08000e5012870818c0a28b800a4864550001201ecbc003008002cf04e98c8196080da29000180800802af50000a08028070b1c3c803e02f5a000f00d9a00004008001850e9580802c080094906dd38800a02a84c00240296f4007215d818006c080652f001ef0817c042e78005a08007bb04af9c8012681ac00064189e2800020802b3f025cc4808a,
  0x2a09bc003a0298b00020080115f008cb0800a9befa4000208224a5000f5880240800047080015b58d631001608007cf8911a4804e08006f700d548803e026564078c06e6ec0222080052f00a91080340810efb000858800883ac98000a02d12c005c03a31c001e0800509042710800a0e1d14001a0801c1300c728804c082595d00057080120964b5500000c806e08003fb060dd0804e080a0f3005d5c801610b258004e08006490029048090963eac001808000df080010f0345b5006010000650733ec807208000ef0edc488006080c4d3008a3c8012c7066800481012f800ae060d5c004208002ef008a7880ec0c5a8000be08046090009248018129a2c00080803f65004ba480c608004bd01277880305c09d8007c08021f50766208042d79544003e08005e7b613e080460c2a9c02a608009e301108883900a3188003217659c00840804b4900059c803007006c0022,
  0x75f698009476bff0003217e5c4000c066f44002a5d0fe003b4cc27e801ea08000650800185079af5002008009050018bc803403e9dc0054037b0c00860c7fb800282570b8022808001b10800239058f0900180800371007398803c2b2a80003e080026b0156448054080687100027480361fc670002ac5038c00dc0800751004ca48054080601100036c80240805c0902a15c801402db54006c02234c00908f82dc00460806da50042d881020800c070012fc83a4d3ce2c03a0382c14001e080038f64fc80804a080359b0004dc80065ff320001c2efd58001408015f70ab98080240804133001958801e0800679013fb4803a4cf2780008089f8cf0000288004080008b0392d0800e080363704579480060801fbb008258800604eb9c009402db9400d80772440030094a1c00260805d0b00129880180800647b26c788004189180000e,
  0x812eef000c0c8060064794018e816bc0001808001af32e130809602797c0258080076100465480c0c0555400100838afb00012c80a2080795d0090f08030080017b045150801206b40c00240800fd90094148078031ddc00360807e010068b880d42cba00004e0654f4011a080041b0059b080585a7380002a08072a3000fb48048080018500c89480120829299000078805c08004cf015d4080ee046cbc0122080001308003373d18a100d005a300001408000432ff4f8c084104050003a08188ef0009cc801e08005db003720804a9326cc003a19c3c800180d3ff8009e0801b6b0042ac82a624e1e0002208016072c304c80240800239832854808408096c100129c8002080321d0005688042088052700017c800c76b9040010080224b00a16480244df73c004e0801ec11325e880300c59b80080080095f003538804c080890b0025b0801ebbad6c00a408000b503535c802a,
  0x8534e3000378802c08005d519da8080040803c29001cc88002bc03ec000a08008cb01746080080bf4b00010161a900056080247f01d20c802e080016f00ab1880320884ce3000064804807f27c00ca2abb2000c2080060d00c62c8228080588d000eec801c02838c008408010af009b6481da0800a3903a48880bc080035903b26081d20801247001ee4802405916c00502a85fc001e511078010807551800de08007cd239984800cc18a9c009c0349ac009a0800b5d00cb28801208005cb17ddec807202cdc0001a080017b00c3dc8048082e43500050c80280800e27001aac802a08022ed0030a8804408042830044b0833008083ff000bf080de0927621000014800c0800259080033501379d00c408063b30014ac800c31392c0036080078dce8d708038080064900a0a0800a0800dbd001dc4801876505400aa039e78003a0851ba700027c807e049b7800067d295c003c0fcf54003c,
  0x802a8b000c4c800a6d36800018080147101b570802008129fb00017080640819775001db88086021e0c004c08035bf010bfc804208000df08000f1042721015e0803e770003d4802a0800a7b1cd0b0806008010f1004fd0800603d9f4000a0801f97077d90809e03e88400100801105004fd48234087790500006c84560808d37000540802a080013901731c801a0800751004b2880547783300028114240005605d6ec003a08005cf007b608108c2d330003e045464003a0883cfb000060801455f9e800ac0808a49013b6080180cc69000b601b0440016080006d0e39588020080dbad000148801e0843787000074804e08003df0f1b4080240804f7b001f48801e08416a5000164809658ef700072080010d02f17c8052037068001a0800679005c4482d00666d401620800c734fcf30808808017630079e08044086e371000188800c0800257cf2ec080360c4954018a10c44002ee08033cb047f348006,
  0x143700007a0800503461c5482fac0db0800cc95b18000827dba4c001a23397800120800419005804806a08039410003f080b608002230357dc801c080035509b6dc802a08019ab0009d8804493e6b000460a7dfc00360801a030ecaa88002080157d12eb5480a645b988003c4f3cb000300800061080009504ec91000c0817dfd000bb880bc0803a790496a0836a030e340008417904008e08001010760e080020803df300108480123291b803fa080006b080010d3daf0500206ef434002a080051b3521f08024dba1780016c61104004202194800cc080c6a10015608008080111500127080640800b6f0171d8805003ab3800280801cf3078ca8803c08034630005a0800c04a778006e01ee440052080020b186af880549b6520002a06ca5c0278080b569005764807008000ef029334802c0801a35000934818669f4580006a66304029802db1c0104,
  0x8005fb00bb1c800a0800029080010109f58900500806dcf0009388004080b6ed000540804a080286707f03c80160806cfd005a008012080015d12c3e480f2082cbf90000c8803c0801e71001b80805e08007b51b729c807822a58c001e0808c8f003b2880543a16d000fe080048b02044c810c08004eb00486c800c08013ff00d2248014080cf4d0003dc80340801ba70012e4806c6b9f340038279194009a068ef8000208004077c0b7481441160ec0552080103900f7a880640801e2b04c2c080120800095019e0c80de5e48e000020800e4b00af94808a08089950007a88022080cea500320480120860d4b0000608048050bb00044080433900686880168c295c000e0803d2d006100800603f0140004b6a6cc000e08015910959908136080821f009c3c802a08000e50800115157b31001e144d5c0018023b4400e60709a80114080266f037e5080d202480c024c0a0a2c000a200be0000608000e538f334802a,
  0x5f9a40042087af6f000020811e08000c1019e24812e078bf801660800e71031efc83562bbb3000600803ae5005050807caded58003c01eae0006c64dc880078081825300013880d241112c006c6c56c4001e160da0006e08005cf38e2bc802a0800f4f00f8f080a8080183b0611208004c58278001a0804c2d00229c801c082694d0004bc8020025ef4001c092a28300002480320af3100048332840003c20ded8002a080150b09113c802421241c005a70e628003c0809ef5000d00802e08016e50262a480ce1f416800709ff9a8004e0800239010f2c803008005810b703c8126080092b0106e0802008919450000e080e408040f90139a880d206df6400f0081164500093482b828aa44001008014cb07eaec80060801a35038ec8802a0805d130002ac8012080004932c1c0808a03264c002cd0bb44004c09e274d00000c80380836fc03a8,
  0x8608801020809e3b0081548516076f98000e083168d00004c8046080080f3351f0804e0594b4002a080026b6bf5e0804e0801e3d0014c4800208000df033bc0806c0a00180042080184904248480060801733002f38801c08003d7043fe0804808061e1026a308006a20c9c00500803e810005b48012138ac0002a0811fb30008d4805a0cf058005408014e3000b50812a15828c008aa22718057c04b4500006122ab4002008004fd054c94805a080490302b790804e0804bdf005b548018c86d940012c050c0000c081c08b0001d88030080715f01386880060800095080022d034a55000402a6e400440ab52c00d2080003d05fed88016b822f40014081fc1900079c802a2718e000600803979036560803c1524f801b60aa0fc001e081ccd9000100802829eb30004208003ad02861480300e77ec00060801e1707dc40802a032334002a4b3cd8001a,
  0x82913d000aa880100800d13033438801a080db73002d4c801e080acf7003848803a080676f0002dc807e2edb68005a055374041008021b30108dc802e100006103d0c884ac081cdad00073080222106b4000608000ad018600801802475000500802fb3006250807e95617c003408001b101761c8002da20180004d4a8400018080625f009990801e56d7ec000808016d300a8348018037e7c00300863cd30001c48010d21d34003c093533700000c801a048e0800f05be74800100800277053688801408001df00adc0800402d978001808040b7006dc880140803ed7023de080160a6554004808000df0d02248006271ae8002401a2b0003c08036b90120788006080332b0007bc80aa305318003608002dd0f29ec80960801163002aa08040080b0e100a020809608001eb08004cd01251d0038083044003c08001d300c1b480b208018711b7db88048080249b001fc880066cc0b400d2,
  0x22c16c00120800445037990803cd375d8000a5cfc0400741b0c3400dc0802e7f001434812203ffe001304ae740001802613000560812ee70009f480ac1b3f3c004eb04990010429d0c801680802479001b9884446d871000a2bff27c0012080013305f7f8802a086cfc000a09f6c000560801f750038d480400ae354001408026350032e48016c989400018080d32b000b708018414360000c080c48700865880120446f4001e0800407d6b288801a01d2b4002e0800bcb512fb880240a5ff0011a081824d0002f480e408031a900dfd4827808002c59c592c8426083b13b000638801808004250217b88018080366d03c60880580800be10251e88176026adc0004085102b000054802a08000ef0106808002081fac90002748016485970003808005db4abd20800a536c7c00080800d85722d7c8018080783d00110c80302e093c002a,
  0xf1ae8001408004cf16be208010080010d1631408014080042d1ffb58805e0eaa14000621c690003c0810fa30025f8806c04a40000180810e650006f0802a0808423011a0c81dc568114004e3c5b48001024e298005408001b710896080b4080183b001e188074adf05000a603869401026666c0003232cc8400e208000c502bc38809c1e09600054030fa800440800869125dd0804201a6a4005408022db0144a483f41381bc00449dcd8400120800e271c10b08034080637d01d1a880bc041230005e08002d70062c481521d38700024048838001e08011453a787c802a0801b65001c48816003b5980030490188000c386be0009c0800679544cf8803208015d707f5c4800a08038cf001710803217b1fc00244a3b1c001208006ad582da080940800241a0f1b8802642c49c004274a9f8009a0803533015f3c8020,
  0x8023bf001158803608050a1000c0c8018080064911aaec800c08004930052bc800e08009f70022a880be6f405c01340c5174005203d65000ae08074e7018aa48032049850000a080100f05496c801a08002ab007708804c039990002c0802ed304038880040d1130005604120c0190080013d040104800e021cb80082100000d5a92ac800208002a50127a0809608000830824248054601dfc001808001fd04be14803401b9cc066229b3d0006c0fbcc8004e080e419000104805e08008a5679140801a07cb8c00285f0514001e0589800050486b6000220802a2500fdbc802412d02c00180802507001a348012080009516200080125dd464007208287590002888054080143b001ad08020080012500d930800c080993b0003c8805208000f14829f480240800ae740572c8012080092b00631880720800ddb318c84816a9a157000ea9a2f64004c01a274001e,
  0x80006b820600801e048d1c0162080118302b10082b808002ab704ab0812c27938802d0d8bd380144aed0100016a8b5140012080002b1203c0804824f57000125f13b4001e080028101a1908062a373fc0028146e8c00482023d40110080089f030d648010082f5d30000b48032039e1800780dea58000a0800eb14c3ca4801e01a388001e08001c9080034700ea9d009803745c026e025e00012208078a10001dc816e1068a000ac0802a0100d4288012080008305948480500809743002314802208020890f498080e408ceb610000188074082579b000530834e0870beb00004c804e080036d0058b88024081774f000850802a0808c5300060480340807ded001764801408003ad03b3ec801602a840001218000077c83fcc00c0803979060474803007ee7c0032ca7a4001a40ec468047e08008f5035574803c3e2a3400380801c8b0ae7dc801025e4440006,
  0x8233fb000448803a1d748c003203f0200054082577100095880042a4bf0004a01e4dc00340298d400745c4cd4006608010850015808016a4e16400783a88640018025e6c000e0ceac800a80800ce312aa48821639bdd4007c08000e317a3e4802a080035b0a81b0804808020ff00324080564d333c00b40812b81000494805208082df000f7880360804ad501cdac800e08205930003808034168e88003008006410381d8810808008f9040d888066080b4dd00309c81686503dc037e08020ef0029d0800c080085348fcd8800203049c000608001cd010678804c6b6f100018084b37d0003608060089f57b000060802408001fd2cd5588002080d6310014e480960800d1301c4488006101fd4001008018d701ebc480320a5d88001e0800b2900dbf480180800517002e8480540842a1f0000ac80644d90640116844270005a0811cbd00067c800408011ab0022d4804a,
  0x80028700f320800c0801345380ea8802809af98005c345700009a5a5c64003208012fd31f3e88064ae35a000720804165008a6c8060c885e4005004f0640004291dd400f60edb88039807b2d802dc075f800058080101f00723080183c2520001e352164003015615c0048080014b41fcf480e40801d75030f84801e0800b2d05325080300801237075570809203e2040082080048b00cac8803618e0c4000e080267b015520802e56487c001808631bb0000848030080672700fce48002039bb0000a60c06c00080802b3303eddc80660f6f80004808a21ab0000b0804208009e3822db4807c13c59c000825d4a40034176bd400ec0c9a7c01182809ec011a08001bb06e9408240080076d44694084649baa18016608085fd001f2c800e05971000123ed8cc000608007d30036a0802e080184320c0948026,
  0x80017b00b1c480480f0eec00dc0805135000a8c8048081909f00053481ac084ce8300006480180805615000d9c800a0ce010004e08099bf00084c8060365724002407122c00543772440014022a0c05100800053080043f02b9cd01080805e8b01012c808205d64800d8089e4130000d8809e054ae400ba0814e090002d880225deb1400260800ae7203708801e08007c90d3fcc80220d5e2800a80212b8008c01e5b0004c08000df46d358802a0812c2f000294801e080026900886880360271ec003808003fd03131c803408000e303fdec801e080011b48f438802a08030a9014fac80360f69a8000e143f5400e8080085300399c810257c43804a62ce70c0016be6e6000320800c831bc26c8004db530400023a7a50001c08044bf008ce88020ac08c8003c0800b990046008076080303b00fb34801a083157300016080280800bcf2022f0801808004a92df4e08020,
  0x1993a800dc1b70b000aa080fd510010f480b808001f703a404802608178e700022080d8897f5007960801ae30fd94480debeced8000808011e705ade88004080241702a630803008011a5006390802a0801d8701676480240807f870018248012080cc61000150801403bf080040080089b04ab0880140888ca90001008006056344001e08002c50783088034080008308000df2d7e910030080048b4388d0802a10d574000e080594d015280806c3c6448002804f9380026135c2c00fc73246c001235f930003408000e9080022302551900c808003ad00a5f8803c082b85300038084cc07b04800680801357003fc8819e046d9c00e20800acf12484881440805ea50023708018d79fa000382477b0000604c9940012023cc0004e080013719337c805213ae80002a9180e40032020e2800c408084650003c0802a0d053c00b404dafc003234e560007e,
  0x6cbbdc000a026160000c0ef1d8006e133ff4000a040cc800060813e970004a480029e3428005e0816e730011ac802408004eb06e0dc8002049d00002a080217d004334801e3e063000b808018c71aeb00801808005cb0bd750808c870f98010e563fe4000c08493c10001348118080080f2f05ec8072080015d080074b00e8b100360803aa906978c8080080567501a89c80dc08071db00e4fc801241e42800780800cb5001668801448ccd0000c08001c92f951884a809a94c1000018821e080116f001bc4807c13c50c002a08016cf0488a08018090630000e0803029032434805a05fda000100803f3d031e00801a08003f501552c804803c29c0010038f1c00c27194e8001e261794001c080122301b06c803208064f100064080469a239c001e080006b662088802c0800eb7009ca0804207664c0018080443f00a9e4802e1d2ef0001208f604d0000548002,
  0x802383066f6c80b408396670004ec80900800c2f022764801a02b700000a08069a3000924802c080357700119c800a08001c10112808030080785900042080120819ff7001dc48054080d17700027c808a089f40000608000970800337027cb5000613c818005408002c50226808002026d2c003408009d900174c8006111bb8000e5ac46c00ba8456d801900800ad900e4a8808608005d100ba34808e082813500015081b68a2f4c023a0840c2d000150814608215050004cc804208001f36b77c080d6028a1c009801f7fc003459ae64001287c73800261d033c00245c108c001208451810001a0804c080a795001db8800c08000c53f8c70807a46bb8c005808abc400301ab6ec003e1ad79001740891f4300006881a208027a7004e0c80b41e2bd401f25d93d8005043520800160a2864001408044450501f4808214118000b6021a4c03f0,
  0x857a43000070842c08001fd0bc81881a40804ad5001a908028080951700636080660800a130f696c80a802d4740014080061f298a9c80cc1afb9c002e0800e3b002238806c095a2ef000030800e083412100005c802a0803c97000c208004080001f080009d22cb79010e08005d50ffffc800e08005990149e08048d2f350001c080b1dd00acc880a808002930250f88080ba3bf800400800a7f0769c880060800115080015d010a95001e08022a3001800809208b168300002c801e466660000a08000a3181a1c80f80cf91400460800f592e0ad08030230370002c0807a930002d8838408078e50085908132080013705d85480900803a79031cac80280840fc0018080015b065154804201d2f80006,
]

theorem S0 : RSFrame.seg 52999828000000 52999828998092 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410414414000114510514014114104100414410414414114104000404110504514014114014504404000404514400504504010110504514400414551550514515154111510415515155555555545455554510554414015155545555555555454510555554455454554554515451550555555555455155114550555554514455545551555555551555515555555555555555555555555555515555155555515555554555555555455555555555555515555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999827991808 0x0 D0 7631 = true := by decide +kernel

theorem F : RSFrame.finOK 52999828000000 52999829000000 52999828998092 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410414414000114510514014114104100414410414414114104000404110504514014114014504404000404514400504504010110504514400414551550514515154111510415515155555555545455554510554414015155545555555555454510555554455454554554515451550555555555455155114550555554514455545551555555551555515555555555555555555555555555515555155555515555554555555555455555555555555515555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999828 * 1000000 ≤ n → n < 52999829 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999828000000 52999827991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999828 <= b) (hhi : b < 52999829) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999828 52999829 RSData.cov b hb hlo hhi
