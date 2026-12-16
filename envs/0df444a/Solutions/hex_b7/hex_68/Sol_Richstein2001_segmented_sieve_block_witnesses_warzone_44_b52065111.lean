-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065111
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:29:32.607751+00:00
-- url     : https://prove2.me/submissions/befcded8-98f5-4a33-bb6f-5f2d69345bb3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065111. Every even n in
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
  0x9a588900000c801208008bd43f33880b4080834d0020708032049c1c00160318c00018473eb000063e17d4005475405c0056091310003aad022c008c248fcc006a08026290074d0801a43589c000404c50c00964471f800201a844800540800abdc2ad00803c0802c81001e98800a0806dc00740800a63006af48250080006b74517c833e02df7000de083029f0000f48396123a7800060801db3007cb4801008002bd024864805608c90a1000050801203715c001608003f5cc34e080028fbce40016080082900fdb0802c0626080016c17d84003c080033d282594804e045b88002a08010f10ed3b4800c0938c8500000c80020b00ab5000008800a08209750006e480360803299009438800c08112a5003750800808000b308001bb024281001008000ad017d60803c5a0d080030332ce8010a76af3c001e0c0c58003475d7d0162c,
  0x275e800268bec8c000401e444000e0802777000598800c611890001c0805e1300184880ae08007bb003ef480060963d33000030809808001df08004c100c58100a85816b005dc07e7b8000c308fe0001c080158f190728800619b114001203dfc8000c0c67e0007e081749700038480c616453800a404fd9001b0082e285000770802208021130155dc80060dd1600014a44f880006084ea400960eba00007c0801039074d78801e08065b901f05c80240e4264004408bdb1b00002c8046080052f023a90807208003e585269c805a08492fb0001988006080ada500b85c8002080373f021278806408006df2ba7008036080017563c0fc8054080d4e70017f4801e08001c130a77081380805d5b0003c0844c166688025c0800e71009e10802c05abf8000acc68640014bcafec005445166c005a02ce00000603e2f4002a5e4b600022,
  0x80410b008db0804e15edbc004c6cbebc000e2e97e0001008011a70492c080380802bf901d8f0801c081a0a50005e8803808018d9056648800c0812c1d000370805a181a8c0030080efad0005fc80720803161005ea8804ead8e8c005a106a0802b008fad800aa0e6dbc00460801565002da8807a080058101d4d480580abe2d700000c8060085a4bb00005480122341800024080014b080028101603900660820a3b0013ec80020aec38001e0220dc002e080026903ef10800e039d9c004c080122325d9f4808c082c0a700011c81f60855f31000348828a08001b7081fec80ca080010d00d950801a080035b2b1da48010576aec0056070850005e08001671e5d54804a080210d0014208028059df0003808c4ac50000208120080075101b860801c080352d000f78805c080028132045081fe0da834013c195024000601f11000240804973002aa88002037c3c003a08000df0384f0800c,
  0x292e4c006c025c4c00820800d0f1a3b5080f008005954b0ff08590b16d30003a0c1af400260800551005e108004080064100307880180807703010c68802a080017b35154c801423484400840bcaca900000480280c852c004ebcd1080008049eb8005208005d53451d480020800acf0076d0801c06b5f80002020114002a08004ebbcf4a080060472ac001208013d90039b08006025a84004602b8d8002608b785f00002c80600bd31400ba08008538bcfa881a2108fcc001e080081557cbe880440800515030d908022080a65d000e34804e085d3f10000308008043c60010883233000300992581000010801008021e5023670857008025f90755d081f808013eb05cb80801e23fd54009e8daaf8000a080047f26f87480140d8a84000c09512c00120411b0001c0800097190ed880960804ccd00038480b60820bc9000a4080107b18600038,
  0x8007eb289894801608319c900048080080800503016990801e080064d0d7c6c801e14a4d8000a08040210016448032080510b000c80804e080074508009d9001ef5004801a3240016229e180030080134500895880482f6ec800020b305400d81d068c011a08831b30000708006080079d01b71c808446830400646ea8ac00c82dccec04d208017e900da40820429d678008621e7d4004009ec3400200801f0f00896c800ac97098002005d128000a0800c95008154802a08c8b0002671f614004e0e3f08001e08132e900170c80460801931030c008072d910f40018080aa71002244800e686ef0002a0807211000dcc804e08125db0018a0803408961030000a8802668baa4001608007eb0051008026033e0c01720800cf768d2d080d80800d21001aa080660824a73000dd4802a0800265007b00801a2ecdb400484df68400460e50b00002,
  0x8093f700061c80c60802e7f00823083cc08eedab00005884202401a8000a0807a9f000834801e08bc3b100007880540800dfd6d8780801a2e5bbc000acf56e8006c39a4a0002408003131347a880e404a43000140805e73000bf8809c099cb3b000010803c08134d7000ad8802a02c5c400660719380012080e95f00026c8016080146b0155288030082ab9b00007880200856ab5000038802e0237b4001e0803b2d049d7080180ad0a000d23c579c0024478dc4005a199200001808aec2f0000908014083e880006089753700002c803c0803ca7013e64812c08003df01649c803402db0400260806713007ca88022089a7ed00008480609b13cc00323ba2f000e80853e1f0001e0802a08003c70456fc80c0084bba5000054810808471400f01d6acc03020801d210396f880640b3a900186d7888400680802d8901eb9c80a2079990002e0816fc90017ac8014,
  0x8009550af1a0804a080c011004cac804c0348cc00e40826eab00015c8002080cc43000d28800608619ed0000dc80180801f1b0007fc8004080acaf00075c803808098830024ac80060801fff177578801e03cf8c0028084dc7d0000b4805046a654005a2360180084080011519180080467c2bf4000202513000220801e89000b94803806835400d85c31f4050e08000fb015030835a080128f1deeb480264597f000400803091000cf080320800b3f04e0dc8036125ce000341ac86800180800e2101db088012080089f82bb34807a08120df0001d0800a08612fd0001ec803646b990000e026f2c001e0802273009c08802e080fcb5000504801a0805d4f0047f8803c17771000424dabd400b28fa0d800140800251080040901c90100b81b02d0001a177a9400d23bfca8002e0449f40008080095504a1bc802e080148d005790801e0856f6500009c808605a6980066,
  0x111b4c00720b90b8001207ab44001e0803a6701e85880d4150830003608007d30fe3ec800a0802f6f060b70802a0fdfd4000e08016f7053900801008130cf003de080540f220800327f319c000464dfc4002a080029500a75880206843e8001e314774004608007791294b082b40932c8001c0800d1f0043b080480d83c000f003c7e000861e17cc000a080469d020f40801808008212dbeb081ce6f29ac00320800ad92a919080c4082fca70007f8816208003f507bd8c801a0804f3f0036108048080101f02060080482bc390006c0802629021968804c080007f03e400808c081bf8005e084ec170000548002080118d00b468801208072fd0001fc80841cd5ac000608035bf009bf08040080014b0800a5700add100360807b3500a344801e1e94c80002096f8c009a0801bef085f5080e053579001780800fef004e6082880807e9b00033082d602c1cc0042,
  0x800d8d7fe7bc802401f3bc004208010790fda7080d2d3ba4400128062f800060809d610001d480260240d0002808003d70310e08030080cc41007bc080540804e0b00037883a2082098f0007d4821c080094f0056ac800e08000ef11db80803c08000c70abf08822808008510093f881e00800119030f98805408037f10061f080303c60d0001e080383303255480600800b110022fc8090083d27900004c801c043ecc002a087dc8001e04e4a40032080010d080028109eb49002a08006fb08007db002325001c0351b40012444cd800f208fbbf900002c80460800b2d01afe880d808003b901b01880fc0806ae7004560803608026ef05345480300a783b700000c806c1e675c001e08002cfcff300803c0800e71002f5880e0019c18021c6420500580080b3930071108038080a13500dea0802a9fa09c000a9708d800a2080036d004314800608006fb03b4d88098089558005a04e6740120112acc0034,
  0x80078d00310c801214d1a0000c173a8800360800727020fec81a8082f3650000fc8260080025700b284801c1db7340018080083f0e8794802a080075529fcd080080804c4b020500800a02b884004e0800bc303aa7080f00801d5d12651080440814ec7000268804c04275000bc0800191309488811e08011150d96ec801402a6940006080461302337882100804f490090f8827c046610001e06d14400b409d9b40016080010d10c980805a6da2a401ce0805b49002d308002080875900e75c800408054a900be44801e218988005a081164100105c80aa08005f30036208004da1c78006c199b0000200801e710029c080060800067080028d07075d00487d79a4021c0804c9300706c821c08019ab19bfa482e6714bb8008401c560004a0cacb400280804337000594802c0b20dc006048776c0042080349d0024a0819e01a27c00060801337007768801e080011516c1548040,
  0x80032903587483080801a211bd174804e2fd6a000160c6a2c00ae0328080006080240504121481a008c9ec004628104000081e1e10000a9a2e04002023f12c0354080268f069784824408098b9005694803008190a3000474803c0800371050b2c80024d0290003a080059506c53480321a58880012080a6d5000374800c43e43c004808677b300002c80661fd3e0010008000a30800397019e61007a03ddb400120801a3f01e84880340800cb32fcee0803c08023f301ec4880087898f8001808005cfc52e8880d6080102125c0bc802a08007130d77a8801e3a7ba4003208063710007a8805810e5880156080018d0151bc813e712e30000ed293dc005a08005270084e0831c024528015e0550cc000408001850e9ba480e44ac4b4001e0848bb30001e080863ff0f4004c26d9b4003208000bf012cc88084080012528b05080521219140014,
  0x8024bb04a1d8809208000d308001cd07619d00f4081341d002b44803c0800e1d05e764802608008dd034498801c5347b000f0202bf0006e40c9b4012a4681e0003c01ba38007a08b780f00001480280800e8f01af7c800ca8471c00661b1f80007408079b1005bb8800c080bcf300a180801c08081530080e8802c38ecf001960802fd1067c8c80cc08066010145d480260834bfd0002e08096088ed270000f4807e16d2b8020e034464002c186ebc001e08002570878f880221acb2c0032080a11b002660800608adf7d00005c822210b3d0016c147678001e080ef95000bac80480866dc0026055a6000400800599714ae080020551b40030080195b03487480a208007f7142108804645858c00e402b6d400ba08116950018f080421ec8c400c80800a6f0055348058080353b01353c8038c98e1c009a0802ac50053288002b959fc00364b26380046,
  0x15375c0012084b1b70001f8808408659db000030800608003010170ac802046e22400960800355554918800c42f6a002800800ffb004b6080380817b85000910826e081268f00051c801a08003010096e080160800359078ec480021ebdd0002e073c74001e08008db0051a880f00800fa7006468834e6e5fa4004e031e00007403cec8001e080ef9b0030a4800608064670173b08028b0f580001496dbf800180798f8005a1ecc7c002a199ba00028080033708003fd0197d1002608025cf00910c832e08012b917eb78819a637654011e080033b080a78c020a08548000a08c5b6900003c80200803ba700223c808a089ada10000508048080d0e7001880801cc81e280068389dc80022080310303696c835c3ba05c004208005fb087958800a08004d5009fe4806c0db66c002a08027550c74288050284d98003ccf0be0000ad8899400a408080ff007a3c8286,
  0x8000c50dd63c8024080227304dc84804c2a08ac000e08024c5000e18840c9bec5002b2d757f40114080847700981c801404b35c00480c671c000a1a27b80006495c84007a4d4c98007208017e9055ccc80220800ceb008a90800e0800fbb12ecbc804e08001670b3e488120080e7170001e880e808014991e1c98806c0691b00048080010f24cc008032080006b151b348048286e440052223638004a0808a7900037c80c4320a6c0008d5cacc002a03143800722c2d54000c40d83c00189cf05c009a0ef868043a0801877001aa481680800dc70030d48012094bf3f000020803c0804bf1017c68801e0820f6b00018480280811e2b00059480060822e5b0001b0805408016130014e8800c08001c97af490804e080529d00ad7c803c08008a50fe2bc81d6a85d50028c080b867000528802a0800449019cec801e024138003e0800503050914801e08007d315b830800a,
  0x80195b000e34805a0235e0007a2c6654008408018c10026ec80a8c3d69c033c0e605c03d60b59500012c3a1340020080219705605480309909a400a201f38800ae6c0134002e08026cb01a4f08032087d49500008c800a33c048002a47a3fc0008026c1400280427d4001808005a7026244801e0800469039b58803008020b102bba880601950d800ae08016c30363b4805c080008b0800137026c2500541cf564001608019b5001b3082a819e4c0025008036d1024de0814c0800fa10028b88040080040f1cca58809208075e500fd5480ba08089f5007df0813608001670f3da48030c71d6c000608001a3080037701d059008c0802cdb002c00805a0834fc3000544801e7f66900006080115902c2cc803408006232fc6f4805c08012b527472c8082357a2000a8af977000420801885281c048006080024b0f6300800805ddf00028954060005a0680040014,
  0x815f6700010c801c1a37b4001a082617300008880186c7e5800160800b2d003f54801e080d09f006de0804a2240cc01ce08036cd00055082640801475001c2880700800b8d004b48801e080078d006d8c80180af1340006080dab3005a30804e54a11c002608012b30462588004080009506d6e0807208003c708007cf004d6500320e85c8008e08009a9012a5c80020f97880006080421f000a54800a080092506313880180806c830184c88008080abc50004d88070862ed8009203097400cc44055403160806b75000ed081520800b51001acc810808583d900028c81f20da7f801fc080c2a7000b40804808001fd08002650216f1004808017b3084660801808000df02e89080180591c0002a61251c001a01f4c8004ed5ec44001008041b702355c8006080038b082f50802629e69c0048080025701cf8480180800d0f04bbfc8036444898006a043b9c009208000e308d4008052142eb40024,
  0x23a0e80072080165500254c802e0800a970088f880e0080051b0425c882ee080018508001e703692d00280800b110c8f94803c080020b033894802c949834010e0382f000de3110e4009a8985c0003605f70c00780815fd900017480480800c6d6836c4801a08210970000a082ca080068300ce3c80ae0503900016058c8c00480801e0b00b94c8002082cfd10005b0805e097ddc001e080090546a0e8802008409f90002088034036b10000c0802e010008b8802408000e308001a3108e7100720373bc002602c6c0001c081c5a30001688104080026b05e8808070ac5ae00096080181d0261e482307aac1c00a608071db011b0880421e7734003c6a0a34000869c4ac013c080ff0700195c807a08f18430000508028080011b0800137020d01001808018550445b080ce08002e3078d0c8040b6ab6401fa2000005b1ddc0814e04fd64001408012c1001a8c804ca9473c00aa0800397ac39108036,
  0xc50e7400540804c7f01ddb4800283c4c8003c054430002408e28610000288054022d000072081d3b90012ec80040801367005e448246082dafd0000d8813402296001fc07c6c8027e080b1f500046c80f408003470076ec800c673f74000e0800f4f00173080100889c87000030801e080035b007b24808c0898de300005c8006080078b084490808208000c70c948c8030a9656c003e87ff50003a080002b15c48c803e080007f027740800c0800d1f760ce88016080064d498474802c068a34007e08001192cb688801e0b56c4007c08059570093fc802c0298fc0178028764029605ed80011213b54c0362021688003010af78007208007556d19bc806408013eb003d1480200807baf00056c802e20c970002c12e7280028064728002c1bb03000104ba4d00006081a2a300021c801e0800eb900c7388080080021d0800223007499000a0802f450056648056,
  0x2083c0004608008bf0a6cd480182e53e400860849fa30000e8807e3027f4005e08029a7002340802c0b4a89700000880761aa57c002c2660a4014e0800ad90060a88572037bdc001c08026f50005dc8018081304b003c0c80ba0848ec500007880320800ed10272cc80b42211a4013617877000200812083004810802e14e44c007a5000002b5b6f2c052084efb30000fc806601d670002c0669f800601100180018080036d08006170091e9006008030010007b880b40800611288da0807602214c003236b8100184080e879000168800e08219a70000ec81ae08009070250b0838008091f9000370800a08f37c001e08052db01a400801812c8d000420813e910013ec802a08a616300004880f60800137053b148096080e6ad000a20820004d8a0000c080121d03c628804e01b31400160800047067500801a0804f7b01a47c801e08066f5004cf0801e0800b232ce97c80540346dc004c,
  0x8007e18730c080440b95480028080371b0093d8808c14ee5000400802291001d7081462d5dc4004208029d50da74080f61af0540030080161b014b3c805a080f193000f40800cca2268001e08003d7005b04802a14a628001609d79fd00000c8090080025f676f5c8014080f731004474800a08032d10072f08018654ae000600802593000ea080ce080071f02b4d480402f52b40042080df55000c00802c2b48b80028086898005c08001df69dde080c0080085d001b20804c080be21000138801408001fd52e9e0802a0805209003fac825832c92c040803fe0c00d2052a98006602ebdc0012173c08001c04b780005027736000040800241038b9880262d55cc007012a31400122d6438000c08008a50255f0803c70450800120803b23004e3c8006080240504ced8803809d4f2b000008804c08125e7000b4080540c085800ea02133c0002,
  0x78988007208885fb00001c80900806fbb00494c80101e086400ae487518001a08633f500005c8006080cc89000b68800c08202d50004d0806627287c0042080038b00b36080663271c40070080103d31d064801eb1193800180802ea3007a28802a080153d0aaab4800e0801a6b08feb880120817a7d00013c82d608001371c5ad881426a737c00b40802af101190480260800337023210802e0801c0900483c809c20fbd4012e746c20022e08000e3072074801226d32000b8064cb00020080047f0fc050800a088557d0000e48072080085f008cb8800c026ca0002aada86400089f45ac00040313d40050080a6b50032ec806a080008b6f1bc08068080443b0122b080400807c93000cf0804202022c001208003a901b768808422be40000605d264006e08001c9010bf880f004166803700a8c7800ae9d0164004a0a0da81000008800a0805b7900ed84802a,
  0x9de04008e0800a8b010e188042d1867400060be4b8004e08014a100dd4c805a08006550d3db8808a0800755003534800e08000670800137022fe9007e080b3930001f4803a4496580038080010f02cea8800a08001d31ef534801808004eb002ebc801408027b30008cc813626dde001aa08087850004d480240800b230a8c3c84a005e10c004e03e228007808018c7001e68803a087c29700003c80a808028750031bc800e080043f009d2880ac08005cb0c1380801a08cd34001802ddcc0028080020901a334800e081ed1500013080280800cfb2c9760802c08149f300117880661b2ef4002408003714ee40480700800b2d03e43c806202f99003040804ac30089e8829a13203c005c080fad90002bc80120a0bc8007c08005150042c0803c4639c8002010ef5800240e77c0001c080219500c8b880180800f0b001ae8803e08004eb0af35480240800be90082b4808a0202000036280afc00c6,
  0x800ec30512588026084464b00007480160ddc400032058f4c02a4170dcc01ceb443c8009808067c1000ba8802408037f7002080801e0626ec0046371ce801e0088b2910000788066036cb4002402412c0014083db1300005c808808007730a917c802c08000e501dc9c802a080010d013100803008025070054a0809c08003df080062f004d7900060801b250f73dc80469e0610000e2cec4c0036080204700b7588064080b4f7000180807e080029300f804808ca5c8fc002243231800aa0816dbd0001fc82d00804dc901191480ae0c210800165426f4001a0808215004ee88082090ea6300003c812e022388038a01f5c4004208015cd028580802e07bffc00c60611880024080005902bf50809e6ea3ec002408096d300c7dc8036068de00028081f12700015080a80e7540000c037818007e04d91c00206ad54c002a08080e700d288808a,
  0x806343005cd48034080028d05d0b4800608200e7001590806e0800f07007634824408034ff00102c86200806845011434801608000c103c960806c0806cfd014388800208001a336a40c80160800a998cd168800232d8840010092874007a0801bbf0074c08006038fe4002e080166f000be880bc0814413000760806a080128f00125480ce026e10000404078800241d26e000380800a7b003f70800408097cd001188802c08003775103d0805a3a3dbc002e3482400044080259f0013e880961ad0f4001208002cf6f3bc8803c08000c70ecbd0802277cd540072291f1803da01c48402e8080035503c77c801608001750fee98802008361d90000b880600801df9001c78828c080018d1a04008014089b43700002880520802c2300a50c801e0804e950069d880080801813003cc8801e08017232397a480f002722c000402d45c0036080026b03d398803608009e30188c48062080013708005d10167d94066080158312e5648052,
  0x80005908000e94b0bad000803e0e4000a080ca75000348801e1b329400860805053000650801e0fd25c001cd958f400022e2de8001e0830eb300034c800a08803800560800c11017f5c800a094ea8002613e17c00600478cc005408009ef01cae4802a080000d080047f37dc010054081aa55000098801e064b8c00062cfe700028080036d0fdd40800805f110017806e0400060080365300690086422139cc007a081782100009880360d4a8c00840800bf502c36c800a080189b00f000802008000b33f96408024084b1490001888034080010d013dd08014081abe5001388800a0805cc9000a14804e08005db04cf98807a0806a87018ac4800c5df5a4000a0800dff022a58802008006c538e8888046081fd21000a2c8036080a9fd00c420803e0804e1702f314808abe049000dc08329e1000048800c0801763005280804a080011506d76c803601ac800022022df400441938a40048,
  0x809469006c0080f602d71400bc0801d5d001ffc8034080ac930088448008081f2fb0005d48016b842980056080025f0107d4804608004e1008ac08012080631d0008c480420800017080021d12619900320802d4d000a0c80829b54d000140800f0b0db3988096bd9c0400600800529002d6480041d4f9c00f808e35f700001c84b0038bc4006c080224f00107c80704634f4001408005cf033a6c8012080020b009740809603355400e803c24c0062080004f320c8081ba080121d0e393481a60800bdd242240803c081eef900060880304549d8001601aa6c00060800e87004650800e080098900caf48028689c7c0006080701900ddb88026080563f00fefc800434da9c00800824b1b0003348022ce1a2000120809ba1001404802a100001f90bdd8806c08003290053d0807408015050f5ab88264080044f08004ff0074e10724713a78001e01f9740024057a1400300a2b42b00000c801205feb0002a,
  0x8384fd000084803e09ec00003401e6a8004e032eec004e0801d75002ca0802c3511d80066080254301ff4c812008000a702887c80120800c4131292880640801ec7055410800808000fb09ca0080340720d800540800a85da9a9080c80539e00046161154042c02b46400f608004ff1144b08254d3a008002e50cdb400020800c836fb398803c08004a901c63080100803b1b000ab0803608051110005c4803208cfba1000020803a080004708003cb0bd025005a2d82c800301ebc28010a081d8400121ae3a0009cb054d8003c1c195000880211e000fe080169f006ddc800c0814563001004803a080028108002e70091f90068080062303bc7880480810edd0001e8839c08014e7075880808e3cd9bc003c08110d7001914800e080b0ed004b7080c49657a8022e08107d100018c80320803e77000fb8802a0a17099000014800a0856cd50001e080ea080138100401480240a0e9c0102,
  0x802a01004a98801825c018005a08039ef00e644801609f4080056089cb5100006480c6080032b00a4f08088080020b051000801208103bb00579c807408051df0134bc81f00982140074080051b387d048048468b54000a886a880012080cea7000bf4800257aea00084080862f00e55882264a15f402ae20000054968d0c06677d2d4013608110b1004f0880600800dbd046c388032080014b00b2548016080006b464f8880a40968e11000020805e1784ac002ab3f1f0003206c6ec00d0080103f05534480600800dff078eac801a10d678000c019e4000465fbd340014080012500da5480c4080aca9001ac48194b5c7a4051008048970006c480840801fb500268480280804879001f2c8018080083305466c802408043c70015cc801808001c900bea48068476ac400a2080385302bd18803a046f2c002a06ac200020083b10b0003a0813c0800a612cdbb880720802add0d305c8024,
  0x4ffa0400380801d4b00238c801e7321e8002a0204ec000c9574cc00ea0802c69000ae880160c78e40080086148300003480a04d2e3c003c08007570051e48254087e64f00007c808808004a30369fc805a080686b015e2880e4085d78d00003080e0b4395000160802e19009ffc80423800003d82980809e0c259400f40803cf1008c94803218603800a852f2380226080010702187c80440803e2f0027d4802808007c9257bd48006099fa8002c0800511278c208034766b780068080260f0006f880603f11c8004e30aed404fc1f6d4c00568c56b800340801609014b80801e08066eb01877480b4080016f0106ec8024080069d16562480d823c2bc001a0800ac104b910802a2da9340070b2ce3c0026081127f00011080b208211bd00030c811c65a72400d0094041900000c8048869724002608058f10009c8800c0800265211d008030020d200024,
  0x80089b48fa708006275914004c0a0c5c0060195f3c000e08002a5006c10804608007c326b31480626a562000c603c01404380d2d84018624f7e8000c080030101ab00807e222a9c009a080022d0d5870806208006b900350c80361440a0001e9150f4001009f6b40086aaf6a800120800bb90136f480340805f4700339c803228c88800d03e9148001203fa5c00140f33f4001e063ce000040800f2904cdb88036a2561c007e0bf43000720853bbb0000e4802a080006b08001cd0e62f9000c08006bbbf99a080240800f4d35893880840808233002fd0803c0800283009b28801808062d5000588801a2fce840004070254040e0808d5f002eb080200848bef00013080104b5cd0003e081607f00287c801008001a3816024801830e8bc01228c40e001480804ee903a1108210036630005008016f7000c108022122904000c,
  0x81719d0015148054082351f0002cc802a093c10000414a13800680800f5b17db388082024b4c005c0e3044004608003b9080048b011491000e1ef2ec0030baa394003c080277f004bd48378080292300b93c82460801bf700092080f608003c722f28c80280802e1f05a984803216f4c0002a034d140028080357100c6fc802a0800125012348801e08000ad0363cc802633cac001c20cf904000c74a13400a6080a4cb0001f8805403eeb0005a42909c004e080007108000bf2738a100260808a85007a24803c021b8c000a6e0538005a080089f530c1c802a3999000018059a300024080005303b088802a4d75f4017a01e3c001f20800bcb003b648084080021d0677dc82ee1c63f8002c0805b1f01daa0801802d9d0001e0800269005f448004d7a6840038080927d007624801008035990041c480142d43fc001c0800d01010f4480120870f4b00016880d4,
  0x971aa4002e0839bb7000168801405b450003a4576a400420b482800060800065198cb48044081553f000b5c80ae46b8480106807804003612d050002c080169f0191c88012028d5c00f088471c00ae2214b800d808016b503d6a8800a0807f790005dc803c08008db0c9414802c08016cf139b44802e080220300fac880020822f990000a48046053f28008c0725e001ba08127df00060c801e01c230000608000fb0800151024c85000c0368f4005c0c355c001208000891a4f70801e1b3ff400b2081a75b00069080e4082b4e70008b881a408071fb008640814a046af401743c0bf400500d02dc000481bcac0012ab0c18001463299000960df76c001c086ebc30000b4800e0928f0004602e94400620d588000701d8c2000ba08009d90183e4802c0802a2500061c806c0873c400120801aa7032cf88036,
  0x40992c000c080006702349c803015630c000e0804aef03d6b88024080fa3f00074080ac1e598800960863c8900012c801e08026350b1300805008001b7009a6080161ee34c000212c9d000d89e72800076733cec00cc080042d131afc80060324f001fa0226c4015a0803067001ba8800c0346b0008408010e70653e882340348c0021e031eac01da086edfd0000b0803a08007c910032c800808000f101db3c8004075ad40014216424002e0800097563c408020106880000a0801a510008dc801a0802011005728805a82d6a4001608e69800140831c61000550800a0800dc9002904801e08029470221a0808c0802597003638803a080138b2ada9480b04968c4007e08003a101ec58805408e6d000f608398c001608347530000a88020059a6800a6168834007805eb3c00ea08005bf0176e880cc0825a47000150818602465403f8,
  0x80121d00186c80920802ed3007fa080100806187024180800e43a7dc000a53bc500056080097715e5b4803624e6780004080b50000e080125f004c3c801008008e9003414811a080dfc70003c0801e080111509cc0c82121145e003fc080b52d0089a880280999a8000e0803e870228ac803c08018fd0026ec801ccbd30c00320808f530020c880de92f9cc01260803c85000ce0804634f764003c08005bf019d1c801e06a020011c084593d00047880060e55d4002e08001f3a1ca00807808017331f1cd08006a55ba4002a080c04700021080c00801069010d7080140800d8d23529880100f0078000e092f34100002c805801e3240020261214034e05d5c003f008051710003e0800602677c003a4091a00060080c893000420803608023b1009e1c80120568b0004a0c2bc95000004807805d97c00460800527142980803808017a5065ef08016056e740024,
  0x808c5d000c7c810e0801d9f00500883965e55740412081c0030007c880c0080062b01d8388032086b2cd0001c4803a08ac0af000090802408001cd011358800e0801a690046f4800c084553500038c804c04905c0012080124100bda8800c080007103b4c080b4082969b000078801408002415c87308004080122b0040c880b401e0c00038080b1000180800f470a84608004370638000c0802aeb0ab9008072085519b000084803008000c108000c72eda0d00060803901068a30802c0804603006ad880241df450014e1a883c02e2080509f00b4f080442662d800840802c2f00136082140802cb30070c883500874d3b00002880180c2048002205142c005a08023270245d0801403f148001637521c002c0799ac00180802a130d1abc808408005ad1ca3a4803608008f90033a0800a084d0450000e480900800a6f0033848014083110b00011c80060848425000058802e286fa400500f4dbc00d60805567002f108306,
  0x1d86b000ce080179501e554801208281150000708006080346d00145480be0801a3500280880920807ca300037c8028080006b0800209052735001a136dc0004005ea40000e8e82b40042080018d020ea080240801f4b0088b8804615cbc4000e080abf5007af0800a08051f700ca8c80320256a80022080019956f13c80a494bf64021402dccc00320800bc3001420811e08001d34aeb9c804402f90c070e442840000a083145f00024c8018278c3400060e7030001a08013bb0479b48082080029320a0a880140800a8114fd70803409dd88005c0803fe90057108004c6d96800240804b49000c60802c0800727002db880060953ec00120809dc3000448806c080058100b2c0805208008510024e480300800dfd6cf00c80b608000ada8eef080c60800751003e44800408000e508001f70d004500240804919002bd48008ae479c004008002653c2f7c800c0800ceb1a274c8054080dda100042c80482e3ac40020,
  0x3fb6f8024008001b708004ff00a8e9004eb6f88400165e45200050164a40005e084767d0000cc8072080010108002690937e1000e0321d402560850c93000078809e080cedd000d048072898778005822f8a8001208003130c8f34807a019ff0001c13f3380054092a6f9000030808a0801567043f4480a209871800242851b000321758940006080227f00f0808006080033703640c804008050ed0043748162080c3170049b081ce26dedc00122b5e70018c080092f32d978802c080016f061a0080242aeea8001e080047f0060c480960f3310008203a89c0294029fc400140cda137000004804e91c660000c0801669009398807e0800949003a0c800c080ca8d0001348006080154300aa0881180800425021528805008024dd08cbd880160c4e3c002608000a30800305015fa1001608000df08000fb598c7500f208055070002b080c40800b5106ab78828208007eb0021fc80200803edb038e84806a,
  0x802c2f000edc80060f5a30005a0800c07042ce4809e34d4e000700c0f00003008001e708ca60803c080013901162880140800281008600801008394b1000120800209ffb37000014805201fae800920a4ce4002e08001df8cf7d880441ead3000e408006b92780f880660806b05008224803c166b2c00be082c11100019880f69d1c4c003e1087400084081cd110007d8804614ebcc002a832d88005a0800ed100393c811604776801a20afadc0086034bc802802901d80036058dc4005008394d900013c80181556b400849280ac009a0807b370016b0805a047b8c005006bfcc00040803f5f0008048042080038f019ad0801a1c7edc00ee0d65c000f05fa8a0005008132ad00094080060f95840088b41c4400620800515005060801201a504007c2c15340018084828100009c811001b4540126,
  0x8020a100625480a608005934d43a88036080060708a24c8038081250300127480400f174c002a0801a050078488056123e1401840800de700b66481ee0813cc90004b880248677600018081efcb0000d0801009d4d0000208005db017c14803c1000013600d4c801e200cd8005408134ef000130834e142abc004808056710072bc80060c7a1800220669e4001a0920c3d000040808e080007111745c800c0805d55006b3480260800af16f34c0800a080029300b3c4800201d0080016530a9c0006080008b01e0f08078118c8000120fc54c00600841ac50000fc807428b2fc000a09ff60001402a1e800580800dc7499938801415d960038a0f5044004003be14002408004630bb374804201af4000484bb43000060884cb9000024803201bdc000480800db70c84b082e603bdcc003c25248c0150186d2c005005b6040028,
  0x80051b00bc28801a080003b08000610d735d0004438114004205737801b032f1a8003c080d2890008d0800205cf1400220800a39002ce880d408053990004608022080075724d32c804a08004551872b8811401b5e000dc08260800740f2e4000a0555f000266080269b047d5c8090080364d04ecc4802e080036d4d6da880360421ec005c14254400e81d7e94015e3358b80030080d4dd000fc8800a15a89c0008080050300f19c802a080008308004d506dc9100180800fb3056000802415ba08000a080dd1500083480360804a390344e8800608005c910836c800899ed94002a085f275000028812c0800557003610807804c180012a080122b0086648002084621300020880b208092990027b48110080177b01246c801c08006df2f325c802417427c00380e9f5c003608150f70006e88010080016f080958805405b38000060801733002ae4808a027a20007e08629bd00017480f8,
  0x80006508001c107ecd90020038b88004e08036590618d4802a080260b0ad698805e08027530f5d24805c08001f701a14480040d25ac004eb6fbb00008080152b002e4080041290180038be22d8004e0b879c002a0800eb9098b48800a08007db0215348044080f2ef00037c8046080028d08008ad0057910032090634021c08003cb03b46480ea0308c0060408008050062588038080576d002078802e4b0b6400560874c33000140800407bf78001a0800d0f0353a4801e09f6c8004078bb68006c08005ad09ab9080020388cc0004024ffc0048080010f08004a3018895001808f9dc001478c7b4005ed089c0001e0abbdeb00000c8042080065b00a80080180570f00038035060004c08196e10001688036d3e9e4001408240d9000b5c802e0800185080065500e1790054080919d000f90813a1a362c02022e36980182080021d02ef9480060800e7d513e08802e080130d0010a48072,
  0x8005cf026a788012021714002c4c69dc007e08002c5324e2080340801ec7000888806c08041e700a6e0804a0417ec028e0801d870447708082036924032a0802f810032e8802a087e4c002042622c000c1a69740076080d9f70027c080420daa540074080321701cabc80aea65638000c07c06000b86b5a1000080801b5501c1e0800a08001b716845c80c016971c0056080018500e7e0803a4d27ac0128087ac030000448042080006508000a72712590012080055d0bf0fc81960802be7011268801e08003ad0ce37c803208086c30045588532172644002c20de6c00160806e7b01e780802a08077cf006a8c8042038e08003202520400280cfd74001a080017bb42b4080b801ef90000c08006ad02785880305a70980276b995a40002080146f007468801c08020fb10d8b08002d446bc0022080800f014f888008080335b01ea8880302aab980070,
  0x800a8b07663c80461c68480002089f35500001c80b409f70c00be019d40010408037d50006c880b80801e8902b21880c80ab02800601f3d98000a081653d00059485d808016f903361c8090cdd644026a3a42400006080005305ec6c806a08101890001208042602cdc002a842508000609e762d00000c8014080f4bd0042dc80168b7b08005c7b71f000280806e15002520802a5155bc0008082642f000afc802e57e1600018281850000c09c2b80006458184003c100000b08000659d362d00964e7ed8005008031090466b88142080136d0051e484e21a7680003008009430213e08012080143b06222480220278e80038af6028001e08005fb006c2c800a6d0ff8003259a91400160804fff001518803c08282430000f080da0f1b7c0114a0ec4c00d60848719000108802a385e3c004e04b67801f40802c1703c130807c,
  0x99230100000c80320800d01002e10802a0819e2f0005b480d008021e500419480ce248c6000420f38cc0004080041bc02b74800601e5280020080089f022c58803008008bf1db9d8804608000670345e480201bed9400a065ab4c0098080158300392c802e080003510000df08ff71006808009a350e1c081d4080247902fa88801e0800c89020654813608025730115b0801208005ab03366c8026081b59f000100800402adf80014080092581b39080a0080016704be70802408155f30000d880240802fab00090080180800f5b004b908048080086900a140801e9fbe74007a08eaeff00001080b28cdda4026c08001b7080028d018c05025008001bb033b4c803804cc0400280829341000234821e0801b47007508801e0fb14400820824c37000258801284a5cc004a4528c0002a02f29400040232a400a20804255001c2080020802eb101d474802a0806c59005278801808005db017b488046081c3b5000084802a0df8180002,
  0x80048101405082500a91100002080153d0050bc80129aa6f8004c196c50002a08023830274d4810e880c2000200802acd0013a080240800083080023b11fc7900100802c870006d8802c05b820016e080bfdd000164813c0fcf6c0012080403f001de88050099628009629678c003408a711700003c803e083ec8900017880160800119465c848044080618b01597c80d0065cac00620ceb6000460801697000f84802a02b9800078080017b080058100c991003c081ca69001d88801e0801d21009dbc80da0802363000d28806601a02c0004082d56b0005ac805a080a5cb0006608042a434cc003208000ad0800115022ee9007c0f2dc00086024df4023a052ac0029e08024cb02a6e4800c096564005417376c003008013571de254801e08003f526bdb8806208f930b000014801c08002dd15ec7c80500a1d44002a03b498000a024d74003208071ad0006408034085d6c50000d88042,
  0xa0963b00000880660275ec001608023bf0bc76080620805cd7000ba480400a883bf00000c80383b26e4005231c81800243259800036327e9400b4080084103840c8014cad43402ee0800a85007658800a528dbc001e06c6a8000207207c001c0803d37050a8480440802f7d000bcc81240965ac006608005fb133c8080920270ec00520801d690042d88026651e54013808009490649b480700950e1b000024808c0d4fd402580802c2f00342480240800125129a1c80580803a1f0727ec800c0802bf300b7fc81261d4c18007801e318001808472f10004c880500800f430019888234588430001c083dc55000618806c03ccc0007e0e097c00ba1ea0500018080159101a3a0803808033eb0046f0803008018e5015bf0804808002d70d87c080701c6020007e8dac2c002408013c301c7c4808c28669c01500800313008a5c8214080005308c3648026,
  0x870e650000648052080030108004cd008bc90012080014b04769480263e2f1800180753f8000608005c9010334804846dffc021a080ebb70002e88024158820069808001b100ee30802e088901500006c80b0501bd40018080446f03c724805a08078a1004f90803c080b3810026a8801e06e83c002201cc6800240800209080023b0508b1008c0f70e8000c081f1dd000320800408039fb000588800e089a140024049d24003a50a540004e01c2b4001e080033b064c08804402b8a000ac08001f708004c7007ff9002608311930005d48018082b8d90003f4804ccfd2fc000e0a8a16500000880a20b36cc02680803161000a1485580809fc100d20c802c4675ac00340d11e40006d3abf800440800e2f003ec0805402027800de250dcc0060082250d0003d48048080f1d500046480280800bfb69f714801401b26c000a08000c5013500802a080831b00417c800e029ff0003c,
  0x8005950bd8f480aaa277f804920810d2d000b4483a80809a4f002b4c801c786fb40012054858001e0800685d3e30c803208003fd02834880ae0800e6b03467c80240244b4001c34baa400720807e0500367880120827e9500012c8014926e7c003a549eb8002c07ff1000462feb9c001a080ef710001108072081610500104c801c08016c300f7bc802c1dcf9c003a0804ec1000768805c95f45000280251a000140803d21000a88815a0b3c7c020a08000e308001e71a9131022e0800337037adc84320800fd9001a108062080076119031c80060801ad5001fa08040082160700012080028908e4002413f9fc00120801b3101183080042ef48800bc0b7f70001820a100003a1bdb6c0006080008902e38080023b7784000c080044f0169e4804e0a05c80078080230b00075880640800cb30013b08044c5d1d800160804a81009ccc803001c2cc0020,
  0x5040800300800137010ef8801c08001a5136230808002a4d000361fcdb400240815b690005bc80f41adcfc000602c20800240854a03000060803801b53000481d6ea0004c080031d0529c880240800757005400805a08000c104c3448036087aae300006080de1505040066086c1cd0001088020032248008808000e308000e5080ef902c408000170800097262f814384080ae8f002358819205256c003e08005c9045b98806c080006b0bae00800c08001eb012b788028d313b800080287a80046080047f02fcc4800808005a701d66c803606ef80003014762000d208179290015a4800a080001f0800043a9828900aa0803f65012fd48040b8a7b40080027a04000c059dac003c0805bfd0003648042080087104a380801278b564008e08000f102a6c08048081c201000330803e0263e4002e1029a800304847b80006080201d0080dc8158080184901d05c80180b3d5c0010,
  0x800ae5033438825a2a60d40328036534000e04a5580066080015b035e54808829f8740002080210d01f8f88058a40da80036080078b002dfc801408dde4002e522588003008b9c6b000018800c0807c1b0095108030094580d00003080320800f5b11944480420df4d80006ae40fc002808010af367a048044080020b0359cc8016082ea03000078802a08018a7009ec481ec51b334010404df9c054a0802263002250807e311ed400440806fcd000364803c08041f902ede4802a9fcac0001808002f9005b7080040800c0b007e4880d20800347072c0c8102137d6000483b5e3000020801c2b0a9084801c080363700174c8002036ad000120800115021f4c801228f7a8000a9ee38c00264e20680048046708007608279a100060c803ec1985000b808006cd02da80840a03364c03a808000e907c5dc802e080022d425f4080080242900024,
  0x391fc06ac0825573000354805009bf7400243b705c001208025bd00074880600800c8341c858802a037744000a08002c5016bc0803e0802221002c2c803a08051e3004650803e080052f0119d4802a08483dd000080802252394400682fb81c0030080052902b8a4802808002d71976348026084590004c09b6e8003808077cf0003e880a874a53800420800e3501c384806a0802c8106c84080982855b000300800cfb15509080948f42b803ba828924018c086870b00018c81380802bfd008b74815c4ceb3401a608000fb080020b03a2c90004b17500000808002818961d08006080049d04b8cc80704ade040018084f6450000548014082d2a500098c80120fdcd8005a08b5fb500002c803c044ac4000c23bb1400ae08001673f624880640800e8f0499e0800c0801e250c74e88014058a2000124198b4003605a7700006a4954c00ba2071100004,
  0x801a89064654800c039d0c000a08001e700c58880c8080315d00522880480be4f800120b75cc00700800cf106357c80180456e400360ea3480014080149f0d6370800a0800259269754807e1f2a80000e7afb24001cc0c5c400840818a2b000174801e05d3a8007a134f3c003c080460303ed7c8054080050904376c8082080084139a050803201a4d4002408010b1004e8c804208018a7212aa08052080005950afcc80668a8b5000440800a3d0035a88666201854001c0804b3100309c80ec29aa9400ba0800fb503ccf8800cce71c00042135a04000408140db00027c800c080181d1109c4801e080067f3d686080120807027000204802a2ea988000608024b5002bd4802c08000a708000bf057005007e080015119c8c8801e0826a19000104809a7d6aa8012008001015ed9288012080018d00a26c800e0806ef300fae8800402ea7000f00800b891072b080cc08002a53440588026,
  0x6d5174003c049e54015c08009a900705c80da0800595015388806c08004630893b0801808136210001008066080016101b524805ea34118001e039b7c004824f5f4002008001c1592174801e083565f0002908012082de75000064806408001cf04455c813a019c7004020d2dac005408008ad004a0c80540806d99000d3c8004081b3310002ac8048321534000e08001a303e588800c0800823004e70803a08736c001409235c0016156dc8000e098ffc00a0096583500000c804e0806695000f30806e0917540010080095f02aa7480ae171be80188080833f000328818c080094f30bc90816808008f514a320807c081d3050009a8800608006f144c67c800c0805347004b2480b60892c9900003880364dfc2c0004081f0f3000b9480080805e2b00772480041ba94400e608002f908003fb0160c1024a08004c7003174803e08013f3077870813c080b40b0002e883200b6e5800041d0c700026,
  0x586bb800a0082b9ab00037880d20291cc00240801505006864801a0a19780058088b4e90000a8807e07a0ac000e74264004da22345403ba0808f23003208801e0905ba700001c8012520a98001c195f0000aa080105114dfd480040ed71400245af7bc000c5f6484004208000b50a47c0800e080316d004064806408023f30006e4800c08000e31f45d480903a0374003c080009525341c803c083a2d30006848020080485b03f9bc80180da3b4001208063b3001960803455b0d8001e61e18c0086080468b0101f0804202651c0028084ba3f0000548018080178d0114fc804a08156950025d880280802e3302fc28806e080300100270483c00809743000a0482b06ab06c0086080bc0001e0809f7700056c805820a27c005a080491900af20801208001b71c884c800c0802f8100b574805a5c415000080800059080010d070ee100280801271000e108044105ad8002e,
  0x800abd001aa4805808030a908940c805a08f36f5000018801e08c4b4006007feb4000e0a7a7002161bb2ac02a42bde4400921cf1f800181030780004080637f009e4080a80801115139e308084245d180032080d393001f3c80822bce00000c0802d1f000eb880560801f91034bd480040800191080033500f15d001808000c50aa7b480020faf00001e084df9b0001f4802240c08001640811a55000c588018121f28010e4f19b4002401f7d402f8499ddc00e0090da5f00001c810e6d5c5801e611b0ac010608006df004c80803008002d701d6a0800c070038000686d1a4004209d398002c1a2060001008113ab0006008006081c7d10000b4800218ea50008e16f884000e080b48b0084288010080460101db68802621a094003033638c00400800e3b480e34800e2a1ab00054080254300ad08802e2411940032,
  0x8044650015a481625bc7c00334080262901c6688030031848000208021b30006948022080188f0374d08056135e24002e080448f00052880182fb2a80152080009d09562c81b41b4c2c002011df64002237c668000e14816c009026a40c005808003fd013074800818ef7400360801c451654008078163f10003408003010800409013ab900cc0aaa90005008022730013f08004080052703fca8804e1f3c2c00b602b3a0001e026b5400a208147910023e080b80809b9f001a1080424a04cc00300800f2901e8048038d4a5ec0006027110001808000fb08001d30890210088080051550f8b0837a34fc84010026e1ac015ece4aa00426081ca710000f4801208448eb0001908028057c60000209fe24000a083346f0000d880120800287009b648008108d3c001608006a301e9d8801850bde8001a080153d04737480300257cc000c,
  0x80e7550003dc805a08026b3012d48860a02441400080801d9f0016fc800609b8b57000008801e08abc2b00002c81c808472402168d11b0002404e59800040806a690024c080060e829c000e08008f5007f2880581e64080032080172300dd8c8010080fdf3000234803208000170d3c00805e1d6c64001e2687b8000c08021c11326f0802c080098fd6cb98802802383800240800a5700ba00815008006490556e0805a01c854003042f0e4001a08074b7000ab8801e275a2c0082080035f2ab9888038092fe9500002880ee080007f01d6c480c0112e0c00de1ab4d000f80838afb0000a082b00800e5d006000802c0801c810524a880640800095121da08048080999b000330800e10eb9c00420800a9900deb0801e6835dc001c055b84000c08002330469bc801408004930082f480fa081235b001668801a5e9f84003c095a85f000014806608024cd04e5b0802e419db40098,
  0x57d38c002c039dac006a080079f2c8020817410000a30b0928805008004eb00a6b88084b73490002a080818900802c806408041e70064ec8030080bd410024e48008080002908001330c9cad00cc97a1a401020800c6d00446880d00800581003408802a1a73e4003c080387100c75c801a081d003000458800a0801f0d018384801e080013d080064101ad49002c08051230026e08048080fbf3000d3083de225d34005815f3fc0308a2fe8c0022060f30001a459d84000a14f7d8002a0bf4b4003208001cd00f410805208010f1001884804e488370000c064d28007808023a70070c880bc080161b006e5080ee72a2fc003214ac10006402bd2800900800fb30113588012080009d2cd0e4800e37de8800061898540004073cd400380876489000154804802af1400d03aae4400120802c410081f0802a080078b016a94802008008592c5ad4801c0806a67002634802c,
  0x80127100602080100654c000180800cfb74e110800208ea0c004608010a3001200803c05dca800300800047080010f24d0f900440800eed0017208040159c6000ce0800949002044801c08001cd073464809c0682d400500801da70176cc801e0800e71008d8882440939ed1000030809625b54c010a312130021608000d306a9f4800a08004eb053970802c852dd80070076ae8009612d7ac00e00d25fc00f60800b8d0530208016080031d00636c8074083c6fb00019c8190080155f00c0b480b60857c7d000280804808025070008508006080236b00722c802224b9a0005a79dd3c004e08000b5044d9080121fc56c00c8084c6ff00022c80c40806c8f00bb8c800803227c003c01d924001008012c100185480360804ccd01560082781a569000a8080e7610068c0806008000b5ae730081f00740a0006c0e2a88008401e9c000fe0803f5f0476a480b408021dd0690bc8028,
  0x8007790112f08018174ce00018246d30004e080f421004e5c81bc080195b0023fc80640809d97003ef481d6034718000a8dbcac004213b8700036081ff6f0000fc81ee330958007863c178000c127000003a08036b902f154800e28f03000be084c9b70003e4806c1a744400503edba402fa19e478006c0803541004c90800a54a25400120512b800020801337001414804668f718002694b8cc0004081126100096c80780a423d500000c802a0800f4700117080263f32e400824caa0000782d603005d21ac47c000608008e90075e0801e1991a4000a08019b10360f080485c6e8000180829fe10003908006033054000817239c00100823a5b001014801e08008290316988026081f9fd00169c82da30f468008c0800c0b00284080828df56400083c3764003c053584001e08023830030e8800c,
  0x100002f138a80800808488590001108006080100f00e0448006080194900db888054080201d012310804c0800c0b00412880b408003a900555081866e6ff4005a08204670002d08014100006d51b1e8805808083350001f88014166090002a6b8c9400123556b8006608008dd0120348048080f60d0006dc804290a41800400804451028ea8813808252af000378803208044530004f481f20771e000580813e9b0002d082e80803463013fe0801a084b3490002e4803c0e3bac003c0800281023474800417061c00140800ce500d51480961a04200040082bcb50006608002080095924ea1480220800443ac20a88030080023b04093880f808001b101ac98835e080013904e3248006066780007e90e424000605f6b80030083a97f0002e8807801c518003603b4cc000207c408004e080067f0231c48016080042d01c77080540822c370000a88126080149f14b23c818c0545ac007a0804ecd005e108090,
  0x8000b508004c103628900960e171400d219339800e6278654012c080189b1436b48492080e7df00092080060806217000544801e080059f389f08803c0964dc500002080400640200074080121f02f498802e0801369249fb4801281e6e8013820abe8002a08000830f5a9c80e408018a7002094802a5aee38007808286e10002b88024086ecdb0000608060235ce00008081202b000ad0801048f8d0001808004a3009f008030080972b0001e08012c4590c00360853941000330803e080153702cf54806c08000531606f4801c08030df01368c80c8095aec009a039cc0000608da31b00003c805c0514f40136178050025880b3e00170080024b76cf0080580800095076fb083da93791c001e0f1120009049ce40000c084df5f000118800408008a5ad77e080680811327004df080160801777011c4c80028e3f60008802ac30000c080002b15925880184493b80024,
  0x81bbb70000f880123db2bc003c06a4bc0060086f28d00004c804808004430823fc805233db1801a4038d00001205a7bc003c0800f2900c0e4811001f82c000c13979c00420815b410025588090021518000a0996fd900000c800e0237980018082bcb700005880160805d05004494807e05550000440df3a800289345a80002081141f000d0c802a081c6750003b08070088a5bd00003080600812cbf0000f080908c3cd000440807a150006e884a808299350000a8800608001cd03267c805c66d4440012081cc0d000190800c130d98001608005d598e29c8008080673101669c8094d5591c01f8057f0c004e08003e5196fc8814a831aec000237789000240800049034f58803c09b2d0003a080055703f024800e02a320001c034e1800080b4433b000008802201f71c002008015c5000d648006080832d005a2880ac0d2630009c,
  0x73050000208007bb17f224802e7a85900036058d4c000201cbe0009a080980900618c80601f9fec0026070520002e080010f0800517013495004840c11c00980320e4009c080d01f00287c800a080031d008e688006080165500147c80929df648000c03cdf0003c08001390287488034371850065c080312700623880280804b25024d9880b608276e30000a480224610880006112194003804fd6c0214446d54001e6ba258005a0813fcd00096c8006160e48001e81f2ac00560802a9d006eb0800603a214001880a9a4002e03c8e800321101ac006608207550000f8808a08020270016948066080022d06d238800a21ae5400245fff1c003c08a72b700005480840800097ce9c9480da4241a803e208011e7000d748042080031316f11080020803d7b002abc811a0803c85000818800cc22c40007e34bc640036,
  0x801ee30598088108080bc1d001368812208028810008a4804608000950ab2888006080290301a34c803001e8640032080100f040b88802a040ccc0084080fc4300608c8232080023b080038b00b9b90080529ca8004e40cff400340801b05021fcc806212bdd001920802e0108b82c809c0813fbd0016ac80ca08006c501fc2080486062d000600500d000200b56d000d208002e705cddc803c080021d03c2e4808a05d6a000281f2ab000feaa302c003411f934003640a1c000540af3f8011a0a188c00b408194e900141c801e0801ad51911c0806015e28000026a5074002e08079ab00066080020817e390000dc807808047bf011f44800c080056504a744810020ab9401140805b7900bf348128080aa6b00017c83ba0801ef7102d288072070ab40064088e93d000024801a0a3358004008035810680b8805003a2f8001608006cd051504817006d42c0016,
  0x803cc701a5a480a80818e4500078c80c25aa7200060588aa00022080189b00162c80420812f4900262880544a93d00002236e240018080c77f009adc800604ca3000360803d190124cc8060b02474001e0802ac50008188012087f9fd0000448046080142f19c1b8801ec9fd44000802a01c00300801915025e5c80220800f5b18fa088056da9edc010e023360014e8b70c401e00e7a44004404f1b401b00818d7300074c81e6080015d04cd5080060802ba300955480180803923007e1c80340812db70004748002029308001608006d300354c801822e39c007401db0c00225bdb20005408007db17551880800cdf78003a416844001a08010511b3e30800408085d5000be8808408000590d980080a208074e7000cb4825a063478006008037c901475880dc08013910011d080fe083956f00032c80ee09eda8017c0800a310296c080d0c08460012c,
  0xb1077800720802a550007fc800a0800f4f01c5f0800608004810131c48078080015d015d2c801e733de8000e0dbb0c00220316f8002a12105c0006d4f9b8003068971800026575840028080062f56949c80120801a8900f8a0802a08002b301665c80125fc11800187125d800121cd70c00f0080006128b66c80a245645004d004a09001f80802353005060802e08020ef0029c4801803126c0068080035f004cc4801c085d41900003c806608009f500684080560800dbd00155c812608028d5094a6880060be18c000408012710112a4806c1550f40018b336640024081649b000b7c801801b4440006082400100016880540800683004f8080260805d41022ec48030157fac000a735b40004401f0d8000c0f56e0002208018b3042834810408008510e925480b8080699701dae482ae02a778020e0804cf1000a1481fe0802d4d033f90801e,
  0x3d1640086080cdf700131880220802d6500134480440805eaf00157c803c08003350060f48016080289f012e8880600f8cb8000617c5d40068095e4c009a058b18009e0edb84048a03475803a216878c008a080db310005a08078080fa6d004fb0803c026958000e08014bd20ebc4802443916c000449f284000e0d5bf0002e08062db00320480800800745003844801c01f284000e0800e57010100801c0a3a58005c10000670f4190801008003470374108078080080500e100802c0803b5f040c88801e02179c008a080279502dc888006031e74001608006df7553a0803c080010d3070c880cc08002690792f08014323b28004e198d840024147adc002a0801fe7000910816856a0e0010e08075d900229c8084a8a1d404f20810a0300027881dad8745400300a1d8df000014800c08f9ec001c024e64003015e9940056,
  0x800f170024cc817c3a52b4005a0802cad000d4880ae0804e6700093480e2080ef9500025880c008002b30741d8801a080362300056c80601288dc000408005f300492c80420801f1b000c1880500800fd3006ae8802e1c913400c0245d54003208065ad000b9880700815cf10000a8808a382344003e08009ad0037b88042080018d009e0c80c009e3e4001008788f5000024809208000835ae3e0c05a084efc002218e208000289abfc00a82fbbdc001808006fb37916c801c080944b0001a482de08386390001f0827c2a70d802fa0808d9100598c800a080289703639080120800ae708082c8002022eb8001608016d3000f6c8054b2ed44006602aa0800f808001a5012718801807740800160eafb4004208012470444a88012080040f06882c8036080cca3003e28800c886c50001e0e8c14008608004270fc538803c1c96f0001008028db014fd0801a0800de71095648004,
  0x11bf9800a8080a82900022880242a89d00054080051706973880200800137080020b0ca32901da9051a400040800347005fac8006046da000f0080006d2fbe00800e080067914b90480100805e1300fb1c802c208ebc00160800455704f40806608005b378d44c806e039848001c2a6660003e08004ffbaba4c80a008005bf00d70480da08000b50a109081740800649005f9881ea24d35c02ba4e304000120819f2500211c80102460fc000606f9f0006604b33c0020080993d000374806c0806c290004b480700801ca3022d7c8060080c367006cfc8188080105105b9e4800660f730000a083b2190000548038080e71700016c8004081d7ad0005c4800608134ff00286880060800083031c2c8012037428007e080b93b001aac802608001cf0fdc40832208041bd00addc8194080013d095d7c801005e374003c08005ad01a4e480067291b0000c0800347012d3880260822cfd00044c800a0800c77013218823a,
  0x8002bd30ce748012098d7a70000208054044a080010245da800360805b3d0256ec800c08002a128ff5c8024080004905df0c804808010f3146484810a805ee8003601f1d40082083240d0000a88164080a8c7001790850e081057f00035480f6c1894800d22ea9c4003e31a038002808016db002f58804812382800120801fff02ef2c807a0800fbb02bb70804e080051501d52480304279cc004c1113840014080739f002fd4800a3390c0001a21affc000c08026830f0be4803a03cf00002608002a534c06c832204083000361be754000847479c00340800101080045d03bb75000e0341b00024516ce8009c080249b0009b0815c18c86801da08948c012048754c018431089c0020617d94000c08378f1000094800c0823f83000764802e0800e5d01d79080e408b758003c08c310000e757f1c004cc89304002a,
  0x8006f7081cd083840804adb000878835408025e1000be0801e06043c00300738bc009a081437b0032d0803c04c938000c4413c000ba08076db0054248050080004308000670b5edd001e08009a300acd0802808010390394e0803e0bf3d4001609027e7000018800e08004c100400480d604e63000260800257080055700616d0022020ca0000608004450478ec80540ae7140012080069d00280880060804205007464802a080001f387f4880300802fdb002bc8800e04d87c0006080023b0ea260801008004070282c0807803399003c80f4f4000706869a00026042fac003a021a20001e102ffc002608115430002c8802a0803e7700107c801c0973d4004a0800aab0e916880960800551090604802a210538004e080ee63004ba48058081a1a900012c80e61a7b6000e43fc69802680fdf38008a08013692084f48032266690004c081f3eb000df8805008129e3000d58802a,
  0x21dc0c0016080033b1d0cd08006031a9400140300040064080163301abec801a0802f5707d24080a60812547000b7c801408000ef3b5ed48052bad3c8013e080402501a25c816a080d6c30001a88094129d50006650a7d4003e053ff8001008402a30000788032080011b01e6f4802a78089000be2eaf94003e08163f700077880600802ec101b418801e146144003c0acabc0034092f4c002a080020b03844881080816d350001088006245d8400c82b91cc002e0825dbd0001e0846208032ed00398481fa08002330423688034abb1c00018373f5000300803a630020108044230fc8003c0804ad50050f08018080003b054e80800a080013705430c80243481a4005a07107000b6028ad4002a3c089000820800ddb0eb044801e08013bb001fb0800807262000122239cc0072255548007c04f62000a208010c904806c8026,
  0x4a6e401aa080b087000320803008003f5048980800c061eb80034083856f0006008066820344001e364ed800440d1f3000b22c8e54017408080e70001d4808cbabb4c0258053dac000c4eb8dc009a09f75000480877800044080e14f005038802a0834c9300076c8016027048000808000ad0ac468800a080084108460c80d208048a10020d0800c080058136a368800c080268300fa808092080e6d500010482ee372f8000f008001fd7a04e08048082670001c0801169010338817008008f901a9188084080327504a29080701566900014710348001008008150bf89880243a7580000668649c000c08107f900321c80b0110f14000a05d1680018080067f005418803c07f140003008093e50005a0803c08006ad094908803c0800f5b071f708026080062b2a20548016080371b03f0488078080a493004c6882f00800c7794c5088228080bd41000518825e,
  0x80207d0008e88048080de4d0005b881ce41622c01d408000ad062d9c81d408016a90031ec80260361600034080030502c35880082750c8005a03f344002a0876b670000a080300802f4d0050c0800c097b0800121624640018388084000a080006d6036c0803208018c1002a74800a8e120800bc0811545004f10808a0803d03010de480ae0fe660003065428000524dacb400605b769401864dbf5001820acd7401ae08000f11fff50800e08002f900af54800c0800eef085534800c655d840030080128f001144804858f77400289298ec000ccd5d2c0042030c78016808005c904df58824262df5c0006080119b22a098802e08007cd0a6f2c806e08005db01b710802a03eaf4006030ac3400520e788800960380f4013808002bd18e7cc801eb722e00020d92fa0000a3e5e24001a198fe80252,
  0x3083d000d80807000026ad36fc006a0800de75417a0801a08198d3000a3c80d2080003b08f318807c08001cd00ee508324080139f03ec5880ec0800517041d1080360270bc00100801c1902634c805608003a900ad98802a6acc1c000c0809e5f00adcc80c40800481014d0c802c027e44004e08053150011b0801215ad24032803d1ac002008003d7b356b4801206a6b8001635ffac002a0c11b8003e02159c000a08005d10314288096080363700bc9480680725a4001002796c0032d5a988004c080047f0fc7b0805409138330000188078080009d0800293017da900060804aef00738c808c080028709982c800a0808f2d006900806808000fbc0d070805a0828c2500014c801e0810655001dc080587d4030001e01d37c002a0803d85045c0080420b62ec000208074b10120b8802408016250cdd5080e80baea0001808057ef00d650837e0800f6b0034d4800e08016450030588058,
  0x800a9301e12c809e2c84b0003c3efee8000a08008e920202c80aa080078d00d33081a4084d8b500005880781d24f8016c0800067080008b17b801006c6c5e080002080011b0ec88480700e68bc000e6570f800f4080064d03bac0804801b390001e080037703d17c802c02cf8c01ea459d9802180819c870012b8802e080061103d20c80680d0e04004e024010001208647f500008c8004054e7c001e3c1d28003626d2f402ae04c2a001dead625c00060800425031608801e084289500024c806e08002cf045340807c080acbd005058801419b6e000349b62c80044080010d08003d701bbb1017a080035542a6e48048044eac0190080247f003cfc81408abe2400f60255e00016080015100c51c80260823561000218800a0370bc00a2080187d002490800c082328d00019883b608dd84000a080035f0226688006080954b0006fc802c0803347050b0c8052,
  0x8002231f1f0483b610094000420803c5b000484801e08002d7148580802808218a70001b0801e0800f470068ac804236aa1000140366c8000a0d776c004a22f3a00078c569f000120801393008f2c8042082bfc10004788006046d8c002e5074e00086082edc0010080006703bd6c800c184d940002636e1800ba8151dc009008000c71ebdac812a08078ad00261080c65b019400da0ca13000168f1d44001408002bd0c3f8c8078348974021c0800b0333b2248162152bf0016c0800af304081880200800481035d6880225d0a14005a166620001810001751b2070808408016f700f25880120800923088a1c8128080f2ff0040fc81a22a9cf000bc08081c70002a88004ce2530005008200f5000ad080280280800042830b44005407e7bc001e0cb328001a0924d11000014801808101c90010c4807604d388004e,
  0x162a5c018e0801db3001018802a080084101e11c80123061f0004608005e722e5ac80e4080337f06b33481624a2de8006254ed04000a0800c250018608068080005308000c5039d7100100c981000361328f400240802753001824800216d9c8003a08003fb05d9e480020c8fc0008a58807c02fa08007cd00d418807878a358000608019b51d602480420800f293fb368803c15064000a61000049189f84801e367338000e3cde5c000a0800d8b00ebf88032080030100883480e2080cd150014a080540800dc76bda088012739674007aa432a0009c0a421800fc08036bb008d50801002bef0002c09f42800fa04f11c025a0836301000130800401ce48003e89a1ac0016057ae0007808001af05c730818636cdd4016e66b9e8003e1e107c000c06de44001c93a134001819d4b4007e08001b10654f08012,
  0x69e820020661c46c000a0800cf1007e008038080388f004130808808000df080051501ff81009218d88c00360811173001ab0802281f954003c0800617c51864800ed5c4a8006668a19c004c080384b006b1c804a03896000a81c58f00208bb8840003c0802ec3002ec8807ab5ad8c00101edb9c00200800b9304645480c4650544000606f060005a4322c4015e0800ed100481080ee0800a134168d4805628349800963f4034002e0800137080078d00fba1007e2cc964007a080ae71008ff0805808004a3015cc08086158fcc001e80120800060802b9701ba9480ca31a508009208000bf08000c12661c500a0080139102145c80481c5f84001430d5f40028080025f9151a480540950340018080064700393c805404a8d40020120bb400c60da920002a6381f400280801849042084828e08a7c39000060819408034f100743881ea,
  0x800ddb00763c801e047a10001608012230422948092080425b00cf80801e051e8c009608006550ec2e880040802a97001290809c0801fe1000d98800e36cac400246f160c001c08060cd0288b48054053724007a08002f9006ca0801808537430002f0802408003b90dc9188006080006d29066c809608004e100efb080be04e00c015ececbd8011a13877c03b808022e5003594800608b2b350000788044080067f0ba58080042496d80014d81090003008080a5000b90801e0800989082f3c80b41429cc005408002930800313008aa500cc08739bd000034802e080094d163110801a16ad14002a06fb68001c0800da30ff87080ae02a62400440d8a2400940ef66400480805c7700786c80421454d003f2a9bc14001001ae2c00060804813042540802651f29c00040800ef9030c24803c0800e570119ac80c608000c101ed9880b608001c91833ec801e0803c43018d408250,
  0xbae684000a784db8007e080551b0027cc801208000fb010ae8802602dadc00dc080a7ed0066e480f0089e2c001e080a6df002f58803608090fd001d04808a01e1c8015064c1580002080557900088480a8d28adc02fe08238a90000a8816e2fcb1400200805c7d01de64800c6d37b4004c0817a7d000564800e08011e707b40080540819259000538804c080b5ff007ec0808008001190653c0800a08004696c99b481160800d0122678080124a0aa4001808001f710a2e481780db8dc001e08000c5048c0080144b26c8009c0801565001ee080fa08016930129b4809c080af5d0016bc812e094928029ea5000c029a16ef48011008042c50066f8806408008f51395c08014098468000c080373f00a580801c07b6d800480800815099f18801a03bc84000c0805471003ebc801e2a6d900078045c400028869430005a59a7a400780800cc700a9748020,
  0x8005f32d6ec4808c0624a400061cb2c00342166d740108578b2402a601f3600016081576d000684802604f76800040803167002520801e08000c5033e9480363189a8014c08313c30000a080d2a6ab94014ab4c7d8001c02679000380801b73013cc0800a0b3c94000601da600066080baaf00023480060802615024be8801a0802d6509a174802e0800a7b0372a88012080f7bb0005ac802409bf97f00000c8038080049302bd54801c0800de500fc0c800602377800ae08225400740818215000d0481fe062618021c8228e0037896b470001607cbfc00260ae62110000088094080043f0040b0805c08018d704c0d880b42ca8f000340800ceb02ef3880181463e8000c0800b7b3f0fc08048085f303000090801208116b300021c800809a510500001c8010087e92f000084800e080299b001ac08028080050b1c7310805408007450cfd38807e0801c4b0ff2348050,
  0xd2c4ac00580198840014080474b0036c48066080014b060718817e0659340482081018900017880be0d7f7c0020080036d08003b300f67d00b808a13a700009c8078080025f1c4d54809201c2c8000a08004bd0061bc80540e6f4c0008080076d39068c801c0fa79400300817b6700054c802a0573f0002c1377380036039ba4001608c64000e008001f3030d0080e2093c4c900003c808408056830141fc800808001013bb42480045722bc00ce0847d1700028080369e2904010c04e0cc001208007cd00c468816201a48402f444bf74017627c94000dc0804297015e888044227800004208079cd000b24802e082ddc30008a0806802725000781035e000e801bb7000860813cb5000e2c80a6080049d535cc8805a0805d0b00855c80480801ca3008bbc806007359c002c08031ed0279948010080be7f000774805cb1eb94006608027c10005f8806a,
  0x8004d53de4c880420ae69c004a080037100fc10800a081f9db000b94801a039278001e0886459000044811e0771f002be0ea0e4020a36be80036c08000fb01015880de09b33a100000c8008276e74001889ec5400100801b7309d0448062021d58002808051d3000c78800e077834002a88b9f8005a080268f03cf94804e8156a8002a0800e5700235480040801b41009a2c80322be668000c03d3600040bcaae0001a0802ab9000794808a08016f7001378801804644802220800c6d2d119c8340092b63b00003c802a080060d47631080508304b0001609bf34007e0d9f08006e08005570050b4800a0803703005208818e04600c0082087eb800e605c9740028811bb40036022b900002080893900124480b4080112700220c804e026d58000a0a237a500000c804e585b8800202e577800120802f5700c92c8084,
  0x9e1aa40056080275f000ab8800a080071f073764804a19e7a0007008000a7080010d054fc100740800cc703c758800a08202fd0001a4801e084bcd1000168803c081ac69000ff0803c1980480050080f787000208805a05134c045408003f10160148038080138b00716c802e0812b87000c30803e08506c004802d0d400100c0abc000208002830189e0801008010f10010808006080d259000e348042081b2d5001d10805004fd30006c08000c508001cf04b8390270080083f3b47a8800a0c465c013e0812ae7000708802c3604f00010309990007808009f5328f208014080254b0016a8804e080305900e5fc80be2275200036080671f00234c801e29d22800da2d080c0492100001d9c2de0803c11e4780016042ef40030080202d00ea2480020920480064321b10000c08022e111b9c8802c080ffef005860805208f2c0500003c80540800af100273c800801e1b40016080fed7002bf88018,
  0x80023b0c43808156080039702c6c4801a2d6d60004808008590dd0b080a2056974004608001750969c08042081ac5f0017ac802c0803b53001c64805801c6140008081169f00044c801c08063c10014f482960810d930008c082080690f00002043a9c0016080050b593100806e082c13d00077c83960a84543000008811e080023b40cc8c804a08023ad01a668803a56610c0002080071f004630800a0800185016d34801e02f8e000425d354c00f6d61bb00018080082909504080320ca9305000004800a0a7e98000c0802291003ed08008046ea00010157e0000680800acf04b970809608004cdb23fc48004081836500057c801a022dc8002a6b2aec0028080025700d0d481ac0801ba70296d480b8080d43300045c817c6cb62400580801e250aeaec8152051fb0022208008513da4a481ae0802cdb039f9080c8118220000a6787ec0042080003b048fa8801e08000130800029593a6d000c,
  0x3e74400460843097000048808408005c9006bd0800c081c24f0004c880086751d8012c3713b0000406037800080800dcd0977f8800a080061f00441c801e080018d030258810408008ad61b80080d216585401d8075f3c02a80818df7000094805a080025708005510062c9001c0801d7b03dad08032083214d00005c801608a8923000060804e1d80d4003818da5c00640800557050fc4800e08006fd00a4f08084a5b70800e41984a0010201bf44001601e7b000260800265814bec80160c46c8013408075b9000230801c0d83180036c79b0c00382d0e8400a208001cd012d18811802abe80036054cfc007ea2576000c6080021d080024b019bfd0092ba713000c608003d101658c81b4082227d00006c81286d9ff400f404551c004808005fb0c464480080804aef0043fc800a247470000e29452c0058357a14002608002090202a8807c,
  0x802ea5028588800c08072cd002710806405f5c8000ec4bf4c00820800f4f023bc880080a46821000008804608035dd009444804e3aa610008608000250d420480100f9d440026081cd4d00008880103c6c7800066e0ba4003002183400a208001011ea2a88012080063d08006df0036b500140c09ae900000480243c370400ba0438a002be0800c11204fdc815008002f90b49bc801e080031d05a6c880548d6aa0041a080179b00129480dc080146f0b29a4800c437994002408003290121748018083756100006c80b008001eb00a60480404c5bc4004208005cb8181c0803e080c07f0012a480060f09e8002e09dbbc500000c801e08044fb004b60800671979c001208007e1005010801e0800dc703540c804808001c903726c8008587f6c0010080612d00044480060803991001ba8800c08016f70062d080b41f714801f208000c10f3c3c805008770210000648016081a1010000a8800c0801e07115020800e,
  0x4d7ed00050082a1130000b084540800eef01c2d8825a0807883002eb4804c0aa3ac00200819579000784801c0ad73c002a08035c30689d0800808007cd96a960803a08001b104416c8036992d0000780801f9700ac50805a9a1d24000608c92ad000090800e01c5f4001e0800a67023d68802a52dca400be08294ef0004f8801a333a4c01e40bb1f4003008003f100c36c80b60801499007ba0804208001df3ec074800ad9a9b8001e0fcc9c005a92812800ae0ec46c003c080021d35a06c80600808c27000474805408726d900008480082035fc0078113434007608015d7001950800e08119ed00110c80180f5b3c004808002d706c5fc800c08052ab003094807e03c040019611b53c01521de4b000a8522a6002ec040ab801f428ca200036080bb97002e2480d201a330001008002650ddf70805a0631ec00140800c410766548096,
  0x80ec1b004a98821405e02000c80800bfb0037d0802801f4400026b889ac001e07ed58006c028fa000960800955001f048406080095f62cf28801805e338001208000610e2f5c80ba16d760001a08167350008448010286a04005404272c000e0839011000238800c191f90000a08000710aa0dc804a051d7800d2109e6400182d78a400ac035ebc014c080453100343c80161159080018080006505452880603130c8006c08a065d000030815008000610525f0802a08be8401fe3539a0001e080014b2efa7c80260270f8005a0b3c9c00de69962800d037fd8801dc0802a65002e70801e0a057c00060890d390000288066051814008208004a9066618807e0d1e74000e080b7d3000f2080422377fc0006035b90007608005e70842dc810e0800cc745e718805c08009a301bb50806a0802ce1062ebc8036,
  0x2ea7c00260655e8000408022db0b367080020a870c003a082d731000a388002c837f400220fb9100024bd30780092080061f005dac808a12b5700268473ac000ba0228e40018660aec000e345380006608002c5022024806643428800b4080133724f880853e119a24001208003f500c7e0804e0800f5b2caaec803e01d9c800700e4ca800320322c4002208000f1034140800e064bd4003a6e48d0006208052190138dc80600804307000e0c8046080023b01ba208038180000d88ff9080840aa2880190080051100c4f881320ab1cc500000c8036047d1800020c06a4002455cf94001c082c5870003b480c057608400ae08872800120801ead0ca71c801a08000c50800269028e81003c08025cd00198880840d7500004808bb6330000b0805a0807d0900e684802807e6540002048cf8013c080337f0130b080d4,
  0x8007c324496081080801db301079080108571900018080100f00dbc08018080020b119370803e1fc73c0016484b7800120806b75000e4c8012080082104ad6080240447480018480e5800aa0828fc10003a48004081a37100050480261d1500007c213be80006080013ddb405c810e01c7a0021008cac00024080033d26bcf8824008007f750fa7880144fef70001808000a3138c2080183373300078a10f800078c064f0004005ba700276080529d00219c80b40806a0700165c800608001910412b080420800241048c3c804a023c1800061146f4005e0800977004c50803e3ced1c002a0843a0b000100801c1800011351d08805c09fc43b0000108012084e2290000dc81e031ecdc008a0a6e54d0000088010080ea430030d880d8cb1d08003c0801615000ff0814c080163300140880160800d1f04f554803208000470ee65882568feee403200886b81000044810c,
  0x8071330003c48028034a04005c749b7c0012043fa0004208007b511a50c801003ad7c0078080086904ceb48030ba9dec002408a06c0008080738d00d13c800c437ffc00100a7db40002081d2fd000088809c023f20005aad59ac003cdad8d400c00800b1b00394480d608001370ef148879e023304000e0803dbb00107080180802ce101da4080060368740082080115f001170800e070a84004e0fba68001c082aab50009c0800208172b7000154800a0807dcb000258800c02c8b0000609e7cc00202d800c0022080142101638080f60823d4000e0805a77000ae880220800259008a54801a0fa400001c031818009877d428004009073800eccb6a4001aa0800ceb00328c801c0801ab1012a748014082e0cd00043c801048414c006c080152b0027b480620522b0013e263f6c028e02ca58024c,
  0x80051b7408a480721f5be8000208e692f0000648034080033d01f56c803033de84000e7b06d0004208001331dcc5c80a808000670c788c800404cee40002080ac930029b080360806e770019ac80cc0802a1300095c80f008212110001348258081cf2b00070482140a0824002c28a954001e0803139003e6080ac08483c7000078800c08060f50036908002080109d00310480226cb958000202c77c0058081662b002a9c8014080175d0278fc800a38680800ec0800b5d0048e0801808008f901ce70811a023884023e08001a52cfd008012177d2c006c4eb22c003c08016251beb44803e08024f7003ad0801e342fd4000a0812dc10000c080ce080042515770c807c077db4001e080283d003a50820633c9940346084439b000048816e03d704003201d06800360800e75006df48060031d1400ea0809509003a78807c1a44e000f6aa5ddc000c081a5c300012c8008,
  0x8000951c83fc800ec5ea48002e02ed3400240800373141dec800c2cd1740006080227503dc8080d828509001b88a0920056805bf5000483fde00001202f2d400180f951c002002d8740006034b20003053d700006a04eb1c00600802f8300065480660800751619620803c08027350062b880080800aa904f0d88064080254305c490801e0800de502b0d48050080fc61003b2480586bc3f40032491de000ba0800be102cd64801c16cb0c009e1d1898005e0a695c0030080017f08003c702382d0008080177b0019b4803405970c0030080009708009890189fd000284868001184b303002d8080028d08003fd00da21008a08014e300329c8024080214f001034801808112eb00025c80460801cf900292880360199bc022e0800313013740815c0b068801f4080c0470003a0802e080042d026d24800e0803bad01a828801e60f1dc00660806c590060e08022,
  0x10ad9800280800443044d488032057fac01fe084904f0000e881f818b8180024a2cc500034045ee8014c0cb2d000940806faf00c7388084be1520013e7b99cc00120e2ec000240800dcd001f0880b008041f9012c28803c084cf850000a080520813069001e848012080a45700c91880800809d610029788036088471900003480641164240024080201103e9c480ae083456d000180801408057130029388010080017f08002330161b9003608053ab0078fc8008093e8b10000148004080010101844480680800a7b014c2483720800133088900800401ebe80024080015b0800397052711008a03ea5400140332ec00a20800f43007670846846fc60002403a56800dc031320009ed5b7ac00663985d800063dc91c000412f894003608010c100ca68805a080e2d3000864800c0818eb70003fc800e0801bef17d530801c091fd83000018801e08000f107a4b48006080018d028dd08006,
  0x80045525e45880d81869880004080041b58c1d080125f5374005002bae4005a7b0cf8003a63888c000208003fb05b880803a03b0c40078040344004a0800a6317942880a8024f2800c4091af4f000030812208034010006ec802a092f1cf0000288022080121f3a61048060053cdc002619f5e800360809b8d00847c806c0801319016d148022080141b3255c080300805cd700042080265caae4000a0800a8501f6808012080013308001b100d4f5001808000b50484d48218047714002208005cf00682880265147bc00520804e37002d48854607bc6c00f6781170002c0814bff000aa8800a0800329080045d017d25001220c4c0000e084b0b500004c803c080163902d454806a080153d00520880b60804fd90007c4803c0817ec300073c80060a04b4b00000880160800d796ca05c805c4f3fc40250080240505079c8050058f54007813585c004e080017b02f2e880283ecb080038,
  0x80a2d70010a480aa08150f100140083dc8c4e58003660f9fc000655f8f0004202b26c00ce0263900034026cb800020801297005f4480220aa700002468a4c80036081d9b300026480d8080201b000bac8186cd8c90012609a19400aa0cac30002202bf7400203fead400120800509139f588006080ba2b0001c48042022ef800060821a2b000334801c084b81700006c80cc08007d30134dc8020085a097000044828e080109100c680804c0804e9500583882d008017bf0014e88054080028311c8208018020e5000ce126904008e082bd29000168804a08008db04ff0c803c0805d5500160c8018082148700038c80960803167028d90801e8a184c0048080943f00076c801608d395100004880740d4a70002843c7a0001e080024b02c904800c0801e3d00c2c4800866facc0028080046900be74809608000895eaf40807208198910019d482961def900384,
  0x80159b02599080280805a2f0003c080780822fb10000f0801408000978009a880220d60bc005a1c2d50003208030c7056564807e0801cf9082e1080960800b89105eb4801e080163d006568801e29ff54009a080022d08aee880500811c9b004a98804c0801bd909e34081da08007c90512dc806ccb1a5c00140808bdb00def4809608061550022a0824618f82403ac08090230010ec801209748800085965280004080232901c8c080900314a00018080835d013c508080080f17b0023f080de522ae4001e1fd1e8003a0800a6100b43c806c0800d55002124800207a3c800160805125007f8c800808027d101688c805a08e14800303fa08800340813c79001950800e8dfadc0028080148d00423c802c08b9f6f00004c80460802acd0038a0800c0290b8014a137a5400a402b97c001e081ba3900119080100800b1100249080980906af5000020801c7348f8006e08000e30103c480dc,
  0x80058107950c804808000f1080019123aa1500bc021af40018083dfd30000d4801608008830e91f08018521a0000780803995029970812805f9c0019e9510ac005e035f5800848eb54000380b4af000160fff9c00ce0801f39003e68803c034370007c5a979801be29a5ec00dc08f604003e0815e03000208801e0a265c0004080025fcd6ac480120888000012b4dc8c005a0805e690007f8808402d2a0004e080303708d8c480260800e3b0eb6e8802e0800e9b0d344c812642c27001d008006a303f2b0800c16b518000a949e84004e2993b800a80216d8003c08000d315a4a0804401eef801541163d000c8138160016e56f1f401d408000fb08002770c19fd026432a1b4006408091f90002dc80380800dab004484808e0800a9916aa00801e01989c000608021b50030d880202834080016080028d080061700f415009e,
  0x800b7b0082d88040080f863003e8880fc08000ad1b7bf08248b67e8002920803d1b00861c80a2080115f00a608801a080c83f000244804e039f38006603e1d4001e0800137025940802a0f3efc00280801f8502364c8014d6c30c001e084aac50000b880303932a800b28eaf64003c0810a83000cb4804a0800d2d005a58807008002e7068778802c0a2a837000010806608004c7434fcc803408af2ef00002482a008002cf0f6d4480b4080045d0890dc803c099820900000c80540818625001494803202b6f0009c0802149000f88807c08939bb000060801e08013f305b71c8018161c34005c026c2c0024080008304f13c803a08003350246c08014080017f08002b300d199002887f378006005c0b8006e0803457007de481960800a7f016f8081880800e8f0027d08030034b7000043c922800260844e6d000274800c0800f5b03304c80249f2cfc005a080046302bb3882a602af4c003c100007f204f448028,
  0x5a2298000603b724001408002391f560480400242f4014a758b5000780e3ac0000c0801ad505e0388032080154100107c801608005d58ac5588012036eac0020071b3400425f7890009079d710004e03dc34008e08a0d8012837670801ae08aa740354110274006853efac001030f714003e181d18000c08001df080048b00860100420801df9001e8c803012566c00540800cf748215c803008006ad007c9c803676c868007e080024ba3dc5c801614da80005c0d9d18000608628f70000648070332ae40006080800f002f708032080ea890001fc802202f658014a0800b6500216c804e0807655001ab8802c08004c1003e60804c08028310232f8813839ec58000208134810004f48006080003d0800059c6f599004e08009435f5dcc800ab90f5800500935c80006186d6c0090080636d0003948004052254003e,
  0x80092b01a970808c08a2d8000605ee14003481699c007801bfe40018080006d038d0c8072bb6740005a0354fc000e0801169008170800a039a5c0014b4c37c001602ac7800445fdb00001c48f558000208023d50e7bec80ca0a8b7002120804d51004a6c81480801fe100a4dc84e00801b0500945c81acd573e4000c080002908001cf238305001c0b58540068312134003a57ec70000e5e34e4001e08053ab0023a8801204aeb4001002a65400362e9128007e080014b070b2480021402a8003c02b7f0002a01e3a4001608016db01d4f0801e5f2f14004e030858014c08001bb080080500d1e10234080624b00fc3881422000005080004355a6f503980800125bd78c4806408248e3000b04802046136c000a2974680002080127301f54480280a9a75b00000c802c08000470442948004080011900d824804e0584580030,
  0x8039e5000e4c802a04bf48000205aa94000a0803bb7004590802c0afaa43000008807008028d90c2e98802a01b63c000c0802a7303ad64807e080007128e330801267f61400c2080170f012f28806695f584006c081519700142481c2aa2a200028b6feb005e408002cf06c2c8800408211030006c080540cfbb8007e09e0c40026565970001c2b75c8002a01dc64000807f06c00960648980004080003d08001390f360100180823b7b000090800c083b33b0003488054087350d00015080803b9f500052100000d122544809e0809a570003d080160801d4b0077f4802417daa4000e08001d304e620801c0ab198002003b8b800e208002391f65e4800c35829c001e08005573f4890808a08069830074f4809e1777c005f4342ec8002e2031fc005408000c508004cf0157ed0042a59690001a08000d308000f1017115404c0251ac01160199b80004,
  0x8018d115be0c81180829e790004d4818e157298004e7b2834000c06c1e40030080050b01552c805a0ec3600034080073702914880780801af300f49880060800fad04197c806608001614ce2d080ea080016f00a8cc800808006ad8f743c801243f9b8001c77d6900020080b5e7000230800c3a229800760800611063d44809608000470f6180806e094ae0500001480a00803a67004ca481e208000e32376e081388663b0003a03dadc02180806a4b00025c80280804643000aec807a0802795027718801c5b6dd0003c114348005c2ba3e0015c08009f701a6c880f063f0980070080049d03d15880840800251027ea08002081d61d0010348186028df0002808000b512f000801ad0dc8400580800a7b68afb4800ccb30f4003c0801f9111aef480081eb944003408001a309cd74807803b4fc001e0b01a8003c083af370000f0803c89c628001208250db00069c800c,
  0x619014005c038864007814c974004c03ce4c000e02c0000054080028100d3a88018082db2d000598803008000fb08001fd010b59000c0808759005ab0809603b054001c080ae49000c6c80500800133080032b0412950028cfa29c002c08021dd06a88c805432764c001608000430dbc908008080079f07d2a0801e01cc9c00061c9618003617e18c002a154ca8001801ead8000a04fc440042080011bcbc910805c1d744800a80801723001e288156133fdc03ca0899880098080e7c50024f880121c144c00349966fc00126a4c88000252485400580a991a100000c81141b663c00b008001fd0800209013f7d002e9c94b0001401f658009403c840003e0802777001e8c805802b7f401a00babb99000004800abb464000068f28fc001408003770085348094080bd9b00036c8014080009d1e548c81ba196518022a,
  0x5a70940004080224b0275ac8096080139308b1d080080dc160000a0376ec00308d525c000c08019490c1c44804208011a110c7d08006080051b00483c803c08003a905453480420801c13000d988014080015b33ad60802235af5400360781500018038a00007e0800b230136d4805a341a300072086746b000024803208001910800199026919000c080994900de10802826fb2000240cfa08007208016a9039f24803608002332b28588086043664001017bf2c013808004ff00df5c801e080035b00ad70804a08011470010c4801204ae88000a228c0c007a2555f0006a377e2c00fc298ecc01a408002cf0b0a2480de6a1520046e08001a50800251024685000c59a54c0002055568004e08099f10019648018081db790006dc803608004ff0060b08006080079d0e45cc80a60810b8b000bb8805c0914ddb000020800c08052130026a8803c14d67000280310800012,
  0x8068d700056880160802a1302991c803c04326c006c0598ec001298fb98021008001eb32c7a880660385a4003208c957b000028805808cfd1f000018805c0805e1b0241d0805e08006c50c924c801208006ad3af77082400805df100081081323562d40074197404002a114e90003c0800fbb03143880100800ec30033a8808c08023f30008008090080c91f0002e0809608036cd01df4480947c7d2400841725e4001a0803c7105ee10804c0bcbc800e008006df005c788048238ef800fa01f374007214af90002c08006531890688066997f3c00ae4a8e7003a2080c51b002114807e080028d00613080580800ac1037c208054080016100b7d880380685e8000a080044946a13c802a0800335010fe080180800e210076b0804e080022306e5ec80308d7d7c012e18f1a80264cd71b0002403bb7800402934a8000601f5cc005a080141b0a46288032,
  0x8010510012188032082fa7d00095c805a10c100016e08012cd23a99481180803b4502553c819a09253b100004080041ef0d80086085ec400100800dc00f20267280430027a98005685a24c0016085b11b0000f0803c080011b0de828802a08d71400e411dd5c0032080319103e828808a0b173c002e08004930aa178806808005f30050d8800a080e401000144800c069b7c002606b240001004ffe0007e26b2cc00b608027d10012688012080080512cba480400800ed1004dac80864d283800280800cb902818880c20800dd5001a2480fa2b47c001e20800907371f4483000806217001fb484269fd1b0002e0836f5500012c802c080038b0a9c9c802e080152b001fe0801448da78000a08001670202ec8002081189d0000e0802e0806fe90008948072100023b0077a08014027548000622a47c000a02c958002c2a4480001e0800b3f00f494801e,
  0x80f38b000f9c801208026ef00075080200800ddb03b3b080cc074de8010808136f900012881240800f4d20da80806e040db4014885443c01ce0805e07002c2881328ba66402880801c8d03adc4803e491b780016080259d0049bc8020466904007608033d30011708074080406d0004b88006081f1a70002b4801e0804bad001c0080a6080a7c9000f3c806e0802737000988801e52d4ec00940803b7b021f6c80ce08ca241000068814e080078d00251480061e35d0001a0805c0900292c805455fcc4002208000432085908020030430005208011050a443c820066ef7402ac0340340106cf3168006608018d100c744804e08014cb2ef0e0803209b07bd000014816c080e4530010ec803008001a3010efc80120b022000120801f9d007a3480ae2a2fa0006e079a3c002a080263f01025080880376e00062995b3c0004023874002003d72c003a08007cd5ceaa08024,
  0x80765500237481b40800b1b002a6c807208001510eee00800691cbfc00204d03a4003a6750c0062c0801e710a99488066019edc000a4e2bc800ba0802291067bfc807a08003e500e06080160431c40006080077900d788802008000c7022ee8800c950770003c080abfb0014d88048423968004008009850070c88002080038f4d4964803a19be70003220f30c001e0800c2f48de7082441dd3a800c05acfa800200c7e08006025a588002e13cc7400140808159001a3c803002782c006408101f5000354807408010af002e24802a081da7d000c808102081cb1900007c82ac0801f1b0024dc815a0398d0008c052c78002e0809d3d006024803c08376c0086080ae230064188016192b34003e07dab00030080cea7005f50800a080094909494480480809ce30002ac8024080ba2900057c804a9a27d0000a36c924005c08022030009648028,
  0x3f9b900012080100300b49480300800151011e7c81f208069830002d8811e08000b506914481bc08045310358d484d41642ec000e0815b77002e7080220c426c008008268ff000dac800a1cae08001208032cb00246c80480d247400260800acf039f8880701604b80008080de5b000878801601b60c00360876bcd00009080380800b9b0616c080363795ac0018080ecb900383c801608001f708002390172c9000e080153700d9fc80546b034403040800f59001a04800e37211000784c1ea0069608002ab0fef74808a080078b34be208066147404001c0800f6b001074801a0199e8003c080d70b000890801c79c8a8005008002b3052e888010322f98000608081b30004a4801208009432c4a08801a0810c3d00023c8010845a84005a3dea800018080137b007290801e0cf8c400181d142c001208007f70074408002a3664c0016080049dda4cf080d8080028d628c20804a,
  0x80565f000414800c0bbfec00060812889000438804409587000062395340012080037712c740806008001f308f600802220abc40042080425301780880ba0a283e900000c81ca0801639226210819608003f500bb5c80560800f4f0028488010067458003208002770800409015f2d003c080db170001548018b09da4005a03a65800101c4238006e0809b2f00044c800a0800481013128801e055cbc001e5c751000b4080133700b92880e443434004100801039005c20804801ed7000ac1dfe08002a0800aab00593480120800107079d40805a0434ac0030080096b183c9c805c084bc5900005c801202b6100018039a600012080052f0044ec803a080025108004d50160f900081a6308005408011270059f0802832f880001209b8d4001e080015d04b960801e08001a303762c804808028bb07b21c8006194118003608013eb2246dc805a0858d8d000048805008079f7006cc8800c,
  0x634da0001e1df004009624fa0800140da3f00036160fcc001c1124ac004a0f4e28019e50f9cc05220805bfd001868800608055f30016cc807e0800bb700c6b0801c022488002405691000aa0800c6d0c74e480040801e4f041cac801a455480001e080059f4fc67c80101e4b6c00060802239003a988012024474002a080021d2c24a0803e0800fd9001c648082029ca00084081315700112881be0800223cebabc803a0801f6710891880200802051000f28805208011390180848032057b60002e08004d50800905002f4d001a0805aef004750800a0804fa50233dc807e0f8ac0004e0411e400d4082ae39000064817e04140002600800b8900154080280801a9304b0f0800201cc0c002407ad2c006408004fd02a02480fc02ebe400da0990e2f000010815a080032b0f63e480500801afb0102bc801208028db0e7788802a08089f5008684803a08000a31a1450832a,
  0xa31fc802b80b639801200abed80030080006b16f2388082ce6634000c03561c0026b290d0005e0816c7b002dcc80d2080226306dc50801a0a058c00160802ccf07ecf080080f51400012080038b069a5480ca080046331e8b88090080202900493880261d6b940132435fc800340800101036c9080308e16d000a408001756cdaa880521b7884002608032b30011c88028522fa800420800233a2690c8096329958001849a7a8003808028310132588034080429700d6b0801e01b9cc00180fc8340650080aa590002e480be32b7e8004a746b3c00241db94c003c080ed6b00044c801e08002a108003b30114690016080510b03a65c80d4081a23f000134803601b038004008008db044478802a65453400e0081002b0001c48004cda5bc000608001991ceb10800c08007e1319db880720800191018b9480860803a6d00587880240fc0200040,
  0x1302bc000608029750011c0806408188a5000138806e1e47e400180802f75038a94801e08098290075b08034068dd8001408004b15e702080281821f000566935d4009408001c904c9d4804801fdc4003e080403f001210807608001b1274b9c80660efe680062054de4005e08012790cd45880240800c5f023cd080d4080122b0019a8801c080385701bd5080622fde54001608000d3017ca081e80807c0700e530806a08012d100a3a4831a08011c300ddd882040e8dc0003a080202d0018848038162514002e0801d7b009480801208007c32b059c809e0271a0009607f5bc00f0a3bfec00040803d2d00066c8032101ed8000a0737f40030080026508003cb02b195005c1ee6e400405c310c002c08613401782d28d40176080103d00a088800a08016f715198c8014829afc0084080187f00db04801c0801c7302723480d2080040f0409f8802479c9e0026c,
  0x80959b0011e4809a0807361002da880180810a0f002688800c0811e1b0000f0802c029f98009c05c2600004080d397000318802608000b301475c803004298c002a080079f00744880fa8fa8640516080112d0068b881860804f4900222c8008080290300214c80fc0803fbf00043c801c8b683c00b01e0cdc002408446a500005c80a608001df68f80880202515180088080c613006a388014404e00000408259d90001c88024080271906fcf0806e19298c001e17a428000c08066f5000c80805a08010a5002f6c8046080074b161ac08048020f1000320800161011c44800c0802ac50165ac8004080768b000cb48020309c7400128a3358001e114574000408009ef007f5c806613525800740800b03072bf080183609e00024225218009a08028db001014809208000c702350082380385b003b67f39fc00d6080043f02d2e881500800283038ad88020ae9db80066,
  0x3c418002a080309100440c803608478730003b8803003b7e8000608021c10128ec80160810ba9001860802017fd20004208083cb004b34800402325c00f6d22448009808003770041c8803a0e5adc012673465800e602b8ac016608059ff02b02083360800025075924804871bc44000e08009250288f880360fb794003021fb740018080b465000fac8018080d17d00028c802208003e5008ce8805c0ac820001ea6126400040803167006eac801a0808c39003cb880600800025080004f63de6900285a82c8001408041090142d0801868a34000766297cc006e07058800b408011d700f0d0803aa7538c021008239a500039c8144080425b0017dc83a408051070006ec805a080011900f548803608018d1018e7480ca081495d00061880d2181bcc00cc0800617c5c8a4802c05672c003407f22400020841683000038802a030cd4001e082407f000088807e,
  0x812cdf00120c80120819e89000a0880487909c8000c0805c4b019dd0807801aa6000b611c4bc005413b3740340080017502630480440bc6a4002a0c5710000401fed80014180a400040051fc0003204b5a4016c0845640044131e9c002236f1f800140802b4f089870835a080130d17bda4813613a7f0002a097f8c00180816069001e54801407494400280846b79000324803c08013191fd3f480e6082a99b000350801e1dc3d40006028a08004c08006177aed10808a879e64002408074b901161c80144200bc00100801d75000ce4806e1cb1f000a008002e301ce30812e080281303679485f86c20dc0036080a2bb0005b880c60805b49007cd480440294dc0016139b180006080526d0047c48020081e20900094c8108080060d5fa8e480220857e710000d8805c0800805007940803c092418f000028809408aa29d0000608014,
  0x1eb04005a080166f000f0082e20800d8b0029ac808c081e23900032c8010081069100261c8026cd8e78001208001d308003710099d50012c88090004cd6027800c808008c3082648801c084ea03000090800240b0c400424acc4800360803b1101a8e480100ddff4009e08014e30083c0802a0ac24c001e080152506fc7080f40bcce801820804a23011224814e112e7800b4080150b0f24c0810a2d17d401cc0802149012f84811a0801e3d00402080566024dc002a16e8600046a974b40026a29a28000a080346d0068f4805a5aedc0007808003e505ff7081625011a4000231c91800181411b800360bff840006080010f065ce080044c9248014a08002bd29ce748026083c79f0000c88048082bd7b000308801008159ad0000a880500804c55004058803c080001f14cb1083cc02208800520801d350e3244802407fca4003c0801159001d1c800c,
  0x3889801d608004a900598c808a08015bb000b18804e0654ac009a080009508001b703d1e900300803e090005288012080931f006bf4802a0802c6902139080688b6f6003160255b400e4080501d009084819808000f1217bcc8008937d9c000c082b1e3000334800a12c780005c080050b065b48802801f698008c0ec960009c08787800540809299000380802eac356c00720811c3b00024082b8072b10000202b69c000a08001eb08002e704c7e900021f89ec001c080010108002510edf6d006e080089b016b20806c3bade8029acd008400b402bbbc00820800773001de8823a026dfc019e0800bb900e38880680805cc9003bc880240ca060000408025190824e88012080075700cb3480321b9c70004802dd40008408436330004488036081531d000124807008283370006cc8030084cb2f00006c80aa0801d4b0aa0a8808208001c900c2648098080006745b2e4800c250ba4001c,
  0x119bd8000c08004072134c0803a04fd4c002433843c000c0803bcb0013748116041a40009008000e905e76081904f4880020a026d9c02060303a0000c0855f070000f8803c0d3af00054166da800340803bd70003c0819e07914c01280d447c0028071cdc003c08000c102880c80622dd89800183749a80066080cabb0046c4801c08004c10030e480448a9ddc002a033208000c080529700248080040800de7258eb8809c0800df321c8408036080062b00602480963f13c802f4080098f48b040800e0f584c002e0800f0b20ffe88006090f2d700003c800e080d84d0025608030038d400078080035b009e508102b98f84016008053450036cc829c080015b017a5c80121c6eb00034d805b8001808efd790000188018080db6b000678800e039664003c080c34f000e6c8024b4f92c00d809b23c003606f050016c,
  0x813391001a2880020801093041f8c8004080226700399c804a58cd380016080008b06462c800e0837fe700007080b8023520005c080078d00f398806608032ad00052481f037ad9c01da9ba5e80026182f2c00840801d410007dc80a6080074500376884703dd9180024aeb140000c82a5d8002408009e30e3660800c08000d3080017505e179005208003550251dc806c08001eb007f44802a028ae8000cacc0e0009008013af02a540800e087f7b700001c80280a92e4010a084a3ff000040806608030c700ee0c8012092f14f00001080160800dbd039ef4801e02389800180800287005cb880ec08038050074e080b8087bae100009080c608004d508a5dc808a023370005c0800eed00a86881920802add050134818416ccbc01ac09a32cf000014826e09222070000488048080001f0a1508805004fe3800be19e7740006080084108c2808002080035f074d148052174498004a0b08640036,
  0x4c177000900834ac90001f0802a08e86e500004c80640f590400242100fc00360800617008760804436173800340806109007470803c5bd6e800080800a390028d884dac3934c002e0804a5d007c38809e0809bc50016dc80847ef2fc003601d9f8003a19737c004204aaf00038064c000012745da4017a01bb48003608051a3002a7c8064080012500e514806e08006fd00230880280805713002268801e0800407080067900896500060801c99004740803c08fc28000208121c100066480460800265b4fe58800c0800af325f860805a1bba24000803680c011802ee6c062c0803a6702720c80a20f4310005808008210355e080120802db30004ec801e08008e1014280802a05f904002a650088004a1eea1c000c2f4eb4001c0332c40042080056504a670804208008270c6f0c80780808ec700d14c8026080047f003a30800c080016f12b1c880d0,
  0x47dfc040808004b1051abc80120804e0500fa20800291d3e400360807ca3004b7080dc0800d4f027378801a0286dc002208008cb041b80801e9587f400180800b8903932480260860e510000c880120345ec0064127efc00027f3118000c081082f000a40809608071ad00a17480240b6ee4000408013d500204c804e080156502bcc8833c2330d0004a121534001208032d100192880a8080b5d5000b9880101ca11800440800053080d80833608465cb0004dc82b81636040028080008b03d824800c34bd8c001e080098900de0080382fdd90002810a340001808007c30034b0800c0801dc501c7e8806c2269e0007408000a7024128802408006cd02165080be0808c5d00057c801e27f108001803679800724cbf0c00201a18240144b6dfec0244080064101440c801e0806947002298800c60d380002c0803a2700680880641363e00068,
  0x336bc4063c08023f900182480440800de5017f6c802e0800089606d0880141673c0006058000027d31cec018080bbcf0014b0802e080025100fce480485c511c001a08151330001708004294648004808003050800373007c9900f00812c710006d88050080125f1d3f9880360800c070057ac802a0633f8009074faf8001c82ff8000c83c7bd000066377bc0010080e869002e448036080ed41000558800c082b3030003c0805041e7e0000c0804b07033b38801c13f2900068050080011e0807d63001b6c82a208012b500160082400800139080045d025a81004e0b1d9c023a0862e510000d080a292ff2c0034083e81f00005480620800c112e3600801c0800a67043248802a48d26c002a0800a630017a0801e02103c00120801393005dc0801402aa58003a08001b104aff480ea27315000800803d75000b9080045751a8000e3aaeac001802b2c4003a0623b8011a,
  0x8139bd00027c82d205a820024c01c1f800ac23a4b000960802159002c4c801e1a00b8008a08029870a6bfc80020879b000fc080c24d0014188120080062b008408804e06044c005e08121eb0007e08006080e1290005ac80067e58c8004e0802d7105ca0c802a0800871006558800e46f69c0016080011b0e1ff08048080a3e7000600810e08f8ec003e035738003050c938004ca3c110002a061b0c004e775c80005a30cc5400c8080044f04c9fc8384080024108002d702de0d036625a018002a0800cf7009a24808430370401362e9020002008276000060800283080029304225d0004229a6400261af30000160546cc0032080957500169080280801ae300bb20803228deac003a09c370f0000188042080120d191c64806008079f300098480120800c6d01836080420800fe900db84803608014e30054f08030930b7000727dd05400b4,
  0x80009d060e40807a73ff3400124b78b8002a0816057001894808a0ba14000100804ac3004e608126080134306f03c804e08001fd00d63880020800355080051500509d0012577c90004808001d308003f1015c81005a0800a8100159480480817c1500016c8006080031d0fa370807608037f300534c807e571ba800240800013080007f0f3c01003e080077300281c800c08005cf1b8d2c820e08001cf080024100dc5101160dc1ec002808000fb11c424819a60032004da081d79100008c80b2106128001e0807f6d0079748024080c0d7002a8480060241f8002c08178cd0000e0805a2250bc002e08021f5000e108030080008b08002ab0b415100246bec6800420800d1303852c804a08006d90097f08024629918000a0afa64001e179328000c080010d037f20805008006f10e01808010080d4ab001f2080060800e6b01137c80449a2a2401181539b40024080246b005a9c80920215f000361cc84400360c4c88006a,
  0x21df00024080d715002f78803c0801f970007108040c19b30010205cd3c000e03d3d0004e69c0040076801ee8006c0805989001e30800c08257800080800f53006308802a080cea50004c4805808022f7001aac802a0803235005190806808042430008808036076aa407a4081794d000ed480180801faf00169c80046b36340020c7e8e400220802351003ff080061916c400366720a800140a174b9000010804208009770037c48058292cbc0042080fb75000be8802c08000677b026080880800fa30eb47080d4080008b23fc0880661f9234003a080187f02f8c880480804d830059b880120806859000654803208000e503d270802a0289dc000a129138005008000e908001f3010d190016080134512f864806e8088400058a09ef00402080b80700678c81c20800f25010cf88038121e6802860800b158f33c4800e05a350003a3a17e40002673c78001c,
  0x801df9002c6c807208fd28004e028a8c00166cbb800014080314500056880280e6d180006c67e54005c080bc230063748046080018d00b38880965551a4007a1458f8008e2ef41c00120805eb7000d6881a008013490148a8807e080b91b0064cc80a6080039700915082160f9924003006e4b4049e08003770956888062033f740058215b74003e08158ed000e08802e08086b3008d9c803c03d614000e3dc7d8003008032f3010fb880780803373002648806c0800bf50043008010080091d001aa080140810dd1000b08803a0a2855900000c80145be64c006631549000c4084a13100007881400800101ae58a880d6082520d00033c80e60802303022f30802eb106fc003008058b500084c80a408000ad08000bf083c3d002e0800f6b01abb0806e0424840174b7189404ba192558005008002090095d88022080cad900018c80120820ab30001b0801e2214540032,
  0x80072701575c809e6fcb18002407cf4000467ec54c001a031600000a080060d8b8a4480ae0808c53000c9080140805c0900bf088004984d20009803fc500090080260b001870812607fc04008808006850fcedc806e409af8033a08000bfc8643c81b2080035b31940080040800371cce02880180809c7f00e9b880060800b6f567b3480240802a97090954804a54ed2000340800649191dd88014080556300041080d69727bc031e210d980026080399b0004c4803c092c5c00280804bb300191480320830d1f00005080281e4920007808560350002d08044080160f0036c88072d61ddc001c04ade400260801b05016dc0805e0836dcd0001448092bf8ee0001008000c5080048b05c6410062090a64016808aeca700001c806c095dd3b00001483820800815005a30800208007d3a3305480120816d8d001aa880700cb0e8006e100acc004e0817e330016108082082adb70000548050,
  0x80559700235c81ea058140000208008530076c480060802fb30257b08076021c84008410827c0078026994000808066b501550c804004272c007a080401b018cc8802e034b0c00c0083620b00023480ba01a628002008338990000c8801801a408004608008ef14c214804e0604e0003808011e704f1b0800a080204d01895485fc0800239069e9c80be08aa5bb0000788158080349101365880425e315c006401d9340002127b080028080970f003168806640088400140800d030021ec801e08035510395388030019b88003418b2e000081f55f000b20802f6f06dca480080806caf00055c801e08039a1036520800408399110006788038085d44500012880160628a4020a08021b5016ab883201a24c800280800c9d010668811616ff6c00821a0ce800080830fbf00026880280806f1701ee58801a08bc9d700002c801c2723dc002036e464004c,
  0x80544900095c802e0279d800b417e1a0002a0804307002904801204d62800a40bd620002808007450065d080ec080fabd0004a881c8951f6800f01b473800121fa47c0058081a0cb0001a4800c08007ed004b0c802408003e5065484802a080620900258080323740ec0022080014b025f68828801ed38007e08015bb03ee8c803e080373f04565080ee1800011c58fa4800e08068870089188060080036d07c0b880280800199009fa880d20938a55000024801a0801a7d000b308024080009d047a6880160802beb00a05c801a08cc6800cc0800527009b908028676b6000ec080006104688882c80803bb703cac88054085aa51000090810ab8de7c008208001cd1b8c58800e08c7a400120bd8d8007e32642c002408000c72e79b4800a145860004a080020950a8248046080041b1776008056081900900019c80460800283292cf88140080048105d9c88306080007f02ea24801e084a90f0004008036,
  0x881caf00005081920c4fc40070bb2d8c022e08024bb09369080420240e4005a080155f01a0e8802acc76bc00f008021a10203dc81c20802f4d082500800e55a864000625695800c6081825d00052480220802e0d000648801408030fd02cde0813613f49400380801f9d00904480343e808c004a05c4c8000403f900008c08004c709e25881c80a13cdf0000088072080ecd700644c80181a982401d408004cd01912c814a08039830588b8802a07cb04000a136020001208000e33487448068111f7c00280813c91000ad4806c0587f400d231f0e0001e0b1ce400120800d55542b808048d88cd000428f3cf4000207d2580070080191b08c2c880c80801073001648843608000350506f4806e08003cb9f0a1080a005631000480800577005ca080241e0c48008c08000c108002ef0c0881002a080064900bb1c8012d087b8006a08000fb1d385c8008,
  0x8095e900528080480e139000d2241f5c005c08027730033bc82680800f4d1a93ac804482799c021c0803d9100cc1481b0155504000c043e4c008e080158f1200f0801a01ddbc0034083418700014480060fe5c800c20801ab90e759c8046db45d800742a1cd00040080013302f010806008762e30000308032159d040022080230300ac6880120800f7f02d7bc80540802ec10013bc801808004a3466b24802a08002cf02e6f880020801940006d7e82800d23e6e7c022081d2fc000c0a7c54700000c82ba020a2801920809a61000a6c80420c6070004608118b50028148026080043f0f44a8804008016af008838804239096c0042080008b0e469080d20801b2516d9648012080685700022880d8080a70f00a6f88098055208000a080096b0803f480260f56f800660806ff70024f4800408001eb00ce3480500800dd5012b8c8006165b48016c1928d000b0,
  0x267e6400c084a5fc033007f6d4024c08004d501f08c80140800595002a34801e080eb310004f0801608449750000b4804a08036d102e8d080420724fc000c0b99433000004806c01c214000c0800a39223514811e129d3800024f39540070082b0c1000bc48008085980f00008c80303785bc006a0aa760005009a28000ae08014bd000c74813c08010510163ec800673e420000c0801931085c088026082dac90003ac801c02ae3400ce08083e90005188088111228010445a6f0002214a1bc002c0802a8b005ac4842646ab1802643db4a000160802cad000d2c801a1a0540001c03244801d00b3e593000008800601f78c00100800277022794806224fc28003408018c71e34b0802c17ca0800242220b000220a757ad00000c802a089bd5f0000788008082bbc7000278807c08018ad01ff50802a08002c502b53c8050080071308e354802e,
  0x90fd8003c0800dff01e780811a24e69400bc814da401da080005908001f70babe100e4080276d083198803a0c993c007856601c0110021b0c00160eeb18001e18bb8c004e08005cb1ac2b080202a1db0002408006f1052e688046081a7010002948080066c64007c0801e8900167481286f9d24002208005a7284190805c04773800580801ab108b9f884d0288448015401ae8000c835c2900018080016108003b30365c100040800883004848801a0800f0b06ebe4802e08006490c77e88140324688007c06435001040815d730005a880465126f400060800d13198bd0801a080017f015c5c802208052db0038e8801a08f3943000014809a12bdf0000ed5e7d4000a0800199080030103f001000e08289db000754800c034574001e025b500058080202705eb60808408edd6100001881fe0832abf0003b480e4092b87300000c805005284c001e080398b0623a88046,
  0x80ab1900303c800608005d11ad51081205ad590000615bf64004e082db530001f8803e31721c00580801999000954813e0800101046500800c0593b8000c084c1fb00021080500800b4721841080120ccff4006a080b56f0003788002023fb4000c027c140012080112d0fcff88066a2b704004e047bd0002808302fb0003c082fc080069d0031e880640801cb719d880809e3703cc00640805539024ad483c8b5b90400488460c40012110fa8000405c6d0001408001e708002e7007b09000a080164f0054b4803208050c9009af08028084f1e90000c0804e080010f00fc248008d18544005a05d7a0000c020d98001e06f47c002a6aa4e8006012d2e80004080abfb0001508042078f3c010e07f8f0006c08047bf00139880560800d3d1808d481c8020e7c019e0800529443c80804c30b44800321b21dc002208006410035408024,
  0x2c258070c080095f17aea0810e087c06900018c802a08c5e5b00003080261fe7840052664bc00014099658002e3203ac002a080076d00a00880200805e0d005068800a08009d90022d480140801aa7214354803c082090f00007480183a888c008e08007790e6b68803c0800b5704ba5080080832d4f0006a08054081bab100015880160807d8f00204c800808017e91b84bc800c0802fdd002a5c808208010f33ca860800849b110001208006cd003ee4805408186b300016c8010080014b130c2c809808012b50cd9ac80060800abd004e08802811f5980014080016f080033d0251f1004c3d0098006203cf74008a08002bd9f1280806c0803307021fb880960800ed102d25c80d80d52d400060229c00022376ca4007e1000025314e808002169ccc06de245cc0000a42129c00480801537007794802408000d306f63c80060805f3b011a488050581db800100801e130352c880025039cc0034,
  0x6482c002e080030508003470093790008020d38000c0812bd50003a08036080535d0012f480480800f47001a5480a00800c310016bc8008160b94002204df10009808005fb0116e080f0878f000018054310000c76860800b808004eb002d48800608167ef0013ec81ac17e5ac029408040bd002ce48064080332b000e64806e0d70d800047cdc70006c685038006608000a705e89c827e0450b00252080aae9000cf4803c08002ef1678b4800a080041900cfc08012080111547100c8002081304b00017880220a42c5700000c809c0459cc0006080013316d370806616e81c0026ae3b48000408005170097b08062080016708001cd06794d00944774bc0012080098f0508e08014080f60b000ae8802e0800b650e56748144088cacb000024808408004bd68595c8026418400001e0db47c003c086907100005c802208003590f9ca8802008043a5001d08800a08064c70005048012b764b000ec,
  0x15a4e0005e027ce40012080083f007bc080483b2290001204a93400149207ac003408091f1001f5c822e08002a1575760820003506002eeb5eee400120800fa1009ce08046080010f091adc804e08330fb0001388054080042500ea90803043035000080cb96000be50ff7c008408000ad0f59c4800803f9ac004608042230390c080240801421003798801a0672dc005a08005a7017cf080047bbfb8003820f46800d20800c25003bec805e080046901d5f8802408021730991b0800203b084004808181250006ac807c0814cc900033c80720800a3d00888080fc037158010e08001b1b8b444836c0d05840120025fa4007e0800751036e58806003a908000e2aafac008810d9340084080048b6b8cd4803208025bd000e008030524c200012208d44002e08002d702dc60801e08001bb00dd9480080800de700a6dc806a1f1400006e,
  0x8000ad057978805a9fd07400320905b470000408040200340021e37f624002e02f5f800361d41d40074d8d48401b605841801b00800a130359f880b2088ed1500005480020483a0001c079e48007e08013bb0032ac800e05245000160811401001d4c8012080094301458080140872d91000088804008002bd2a463880066bfb2c003c0800a9305d8c480480800d8509f5c48110c3bf1400d008023c902ae7c80f20804a1d00272082c20801f9716764c805a080008b0547f8801a2400dc010c080918500e19c81b8138854001e05b250022e08001cf09581c805408002d726d86c801ca585a400240800869002f4c80380804d2900149c80409c42240056080a079007930803a1ab41c001208019931018c8804e08106af00024c8074080d12d00022c8088251cdc0152917e0000480802a7302f5d0803a08001af08002bd016e25000cd9c86c000e08137510000b88054,
  0x8002690135e480060804751000ae0800e0831b6b00028c80280800fa7121cbc8002d7aaf000042d1cf80036080188f000f54803860e1bc0028031c7400380802fdb00a3fc804008077c5002d6c809208084130085488052029b14008a08001f30800265064411009e0801b4f001724803cbec18c00460868e73000210803c080015b20512880180800377038e68809208ced6100004480900804783018eec832208005ad0f93c080780812a85000930806008002c597257080f203a3dc00ba0a5f11d00000881b008004270b1b48816c080025908005a700f4810060080026900bf4080200800cb904dd80804e08000c107510c80820823e2b0001e08078080010771fbb0804ac0a234006a1702c8003208002ef40e19c80700804465042114803208018eb008060801008000e3080059f025141000c9933d8002c08001e708002770537b1001e04886c013608f9b80104080c62300016080d8082fdc70009108018080800f0001c0801e0496b4001004aed400c6,
  0x92c331000020828008001014b94e08224b3cd8800340827d61000210800654426c001a02f1b000a808012fd2fa0a0804634b9cc0026081826f00089880461625c400c804cacc01f804850c0078080b2630001ac80220800119080028d0351a9002008001fd085778807c080067f07c410804206f4140014814e1c012013b914007208021b3002740803a080092f00af14803e08033eb00bd5080062c377c0028080002b19c254801838f7b4002a0806e290181b080300fbf10007e08026690fc03c805603701802b8080022d1c685885fa02d2bc000a240450003008000ef08007270135f1006608009f7044a0c80300802c2f0107048032082bec500008080407e8d00000c03d638000e080b327001804807808004250d5d1c80340805d6700056480320801a03018bf0800416e768001a08351190001048004084bd2b00036c800e080a5430014b08018080023b010780800a0800301007a7c8060,
  0x1c80ac02f208004a9010a70819a03ed7401b40b397c00741b7784003a08352f9000798801a080b6e30012bc80420736a00006080033b00f974802a08002e31dcb00801208015251f65bc801c97cfbc00020803167018a60800a0a97f4006208001c1010f78802830b298001e080a31f00078c803cccba9c002c08010c10daaa480460800e2f0ac5608026030854005e0802881000df88068080b93900069880be035db40420965a24003805e63c000a01a7480018080050906d428806208e09c004e1e2fa8001608063710012cc8062649ad800040811b6700024080a40800977009cc880ca080028d59c1e4837e0800dff051af8800e080f78700037c801e01a8f0001e71615c000408047b103bebc802a7c92d80038080bc3b005938806c081cc810003b0800c0801fd3018128804e0806c0500130c803c1d5964000c0800bb7009664800a08049e5000e88805c,
  0x800a13209964801208001fd07b1e080380801337000bf0801c03a008000808002ef0295b8803a3689c4000e70bb9800b41717f0000c043e980010080564b002aa8802a142efc001a0800f0d079870802408051790006e88006097ea1b000014801e080c95f000460803c8b35080072186eb4000a049d70003c01f72800440297100088025920004a0800e5d012cbc80e2081e94d0000d8811c080031d576970822608005e702451c836e080006d04ac688304080187d002520802002722000120718b4002a4e23a800044fe060002a11b8cc00840a52340002080170918e080805408004810e0438800a080033d023a9c80021000047203140800a0800907468624800c98a3cc0038c43c84009a08028db002190800881736000ee08001af1a44d4800601de08002c152ba000e808003ad041af0829c0666c80088083f62f000138804a,
  0xc8dc78004a080187d000a54804e085de230000b882b2080004f076d7482ee08011810035a8806c080195103d7208046080368b000474803634fb18005a0808819002f4c80781a0d0c001a08001bb68d710801e622384003a0801ef7000ae0803e814ebc001c3dc794006003a554004a34bec800a6086cac00626c5e48001008009ef036eb8803803b4b800c40828e3b0006908156baa62c047ac75870031a08002770419e48046080006b089e50803c080060700d998808c4cc1c00052064a9400180803e0f00929480200801837003e44801838f05c00101f728c000e0277c000ee0800c9d7fc71c80143c149c001608052c3034410804a01caa4002a0800dd30151588048350f18000ad1a35400083143cc005a080022312ebc0800a4e4fbc016a080919900b90882bc02a06001740800e3500df38844c04ab60002e,
  0x80064107aa088064cc7590002c0258e800d6080031d08003a902073d0200080738d00341c81feca71500052096bdc006c8da20c0090080bbb100138c800e081aaf10000888286080570b00b4e4819e05ab700014cbeca8000a059304000208010e7006950800c0801c8d046b288076080c7d5001284804a0801d9f002248807e0803f5f000dfc806c020dac004008009351063bc808a0800bcf2a6b1080a208289d50001448236c147a0039a04761c001e080031d00ad708014080d5df008098803403846000a808023bf000690802a0805fcf01a84480f202ec78001808024790025d88060033ef8003001bb08007606354c0084080022303365480f608019a91b4c0880383bc1c800407f1bc8000205bd9c0040022adc0030088f64d00008480f2080062b3a7e70801e0c930f100000480908e3b5c013008002c5037f2c801a0803d4300bc8080700804bd9003de0803c,
  0x818f6100074080a6080955d00537c80140801cb70026ec80467bbf4002ae08005bf02e5a4825608019b50212b8816a9d5e5400ee028d8800060803661001f44800e0802f090005e080180802c8101a2d0800a080091d0065c4801ec2256000560800773080092300235d00042a26940062080111501f9288030408e78014a14d4c4001e080020b0090c8809c0803dc9000700803a06e784003cb7b01c00a20802417072c3080360825d93000abc800608021b3033d088038023bb8002a0513bc000a0a4b80001e4784c40078541b840114064ddc02a8080180700476c810819f6dc04740b03d40030084eeb100017c802208008f5c3ccc0803808000df0ce1d080400d8d50003c08957610000a88006080007f08000a717e1ad00540809b6f00147c801aad1b50001c08006559ec9b880a4be61f00006081e9c700085480060808d8500a498801c080025122536080120276b40032,
  0x66e8e8031602667c00c608009f7063f00801e0842ded000054806e189788007805aab8000a080095f0bafe480a80af794001858b03c006e0800fe90029d880180842935000098800c399a40005e089d54001a0800de70307f0801225e314008e085110003608c0040042114360005a08003fd004ac480e64b2120015647f4040052255c30005a2651dc0030081a4ad0005ac803c0e1e34021208784390000e0826a09bec8d0000148120116a4400460800b5704d400800208002511d117c802a08085d5002ac88028084b775000108806c08001bb0800599011581001208008db0d9f74801e6ffc60008408028df00d818808c5800002b2cdd4c03a0a900ed00000c801808058030018cc800c02ab7c0006080045d0589f8805c0804db3002d8080d0080008b08000ad166021010e22527c0176080ad5d00bcd8803003d2880010a50dc8002408672950001508068,
  0x1245f8007c083b761000660801e08008150051b48012080009708e500800223f6ec0006099d90001208004bd21eeb4839a08002f901dbc880300808fe1002ec8801408f25010000108072ad77ac00760800b1125b840800c027b58007ebd41ac000e080173300e8908016292344006008000b50302dc824e05f7080214080006d08002a11dcb21007e0b5a1c010e080004308001cf1d8e49000205288c000c080fff1001bec810e0990331000010800a02f0c4000208145f30002388010237558003e33be9400060b94d0010822cac001ec083300b000098810857b42800543a6f900016080008b09bf0480960c796800240800029059010803c0233e800260ceabc00644ea8fc00180800a2126b9ec803c0800ef9008cac8002560308007c084362b00006080600813ddb0002a0801a082d1210000dc802ac565b80166af986c0200b6525c020a,
  0x3d1b400ca08002e32b53188018080023300a068804e042bf40024173124002c08086b700046c80460800d810777608008da4c100036ba540400280801da7003fcc809c0da37c002c3d41dc0030197c4400840800c411cfb2c82201602b4024827a78c0046080033d0c6a80802a080546b001b9c8006060ae000440800f25004508809c08014d5000d60802e081b5150000b480b40800035057abc807a080b069008c9883487c7cc80012038c5c0036080fb4d00038880240805a0d01f54080040e17c800122cb0bc00020806b7500535080d008026d500a6b080060800d8b04809c80200801ab101066c812a080036d013710801a0260a4001008003a96415a4801e080006d37f140804e0e2254003c086b95d000054800e0800971073db080660bda9b100000481a401a69c001c08e1f3d000024803208024cb01ac6085faa6e9f4000a5cee480038039c280048,
  0x80243d005970831e3d19c4002a088a86f00006080240807a4b009fd88078080017b15592880480802d9d035da880203698480030082e501000308803c08175eb0001c0801008005a7035ee0807808044fb009a508002398a64005428958c000608005811684d880226d80fc002408026cb001dc4803e222f1000ba1c0364003c08001333235b4800680fa88004c1bfc60004a19768c01cc9cd644016e080088300322880180825a630005b8800e2478c4001e5b3e500016080006512b31c8002080028d0f6b20806c08801a30000288012039c1c001803e8c40046081952b0002e88026023adc003656c830006a08003cb006d74809e0979d1100002081440801127002a888042a3db64018a01cf8000020854ccd0000a4802208008f53b719882960811ce30006048004c277ec00a408011ab1be0d480c015960400940313a401a60803acd04a998804e,
  0x80110b162b5c8010716f4c000c08002d7015b7c809e02028801b00800b4700686880643052e0025a08023d5002adc800a3e00b8004a080b8130004e480460807f3d00b538805a0800137080015b02f94d00247437fc00560d8c70003614528c011208011f500f240803e12979c001e08024c501b1488016080250100063c8168041e2c00d2c008b8001205463c004806b28c004408019330154b4806c091c74100004c8010080a2d10034748108080010f19176c808c080013d2908cc80e208d46800900800b9b007ed8802c0801a21002050807608abd750000b4805a551c70000ccd97e8008a08003fb468534803e0f6128000c02ddd0009634dd94002495612c01cc063bdc00ae0800c830086b8813e1593b40014d3915c002a58bf50001005c49000261c7d9400060801d63095e78809c080003b03e4e08078080441704beb08220,
  0xc34e1000e204f71c002a0800d2d410988800e366374005a5db0a8004c0800b6fb04e1080360803023001f4480240801fbb001284805a0315d8005045710800d6041bec001e082457b0006608092080ae67000334803a05a588001e08051cb00492c8002080135d0211d880460800dbd0239c4802a3dcba8002a085854f0002ac8054080015d8aa34481a408b76c100006c80a408006a301901c80e80800f6b0e832c80b4565e5400bc085173f000034801208016070121d880700a3b18000247d16c00040418a4003e2e9460003a01f26c02640f15540324095a9e500000c80a41f3f04000c764abc0078082f5c900006480a251450800523bf18400420800c31003de0802608037f100320c802a57a6c00048080dab30041b080c00590f002020800281080030100c99d000e080788b01907080be08003f1499884801e0b0c28004e08981400e0,
]

theorem S0 : RSFrame.seg 52065111000000 52065111998732 0x410400000110500114000114100000414410014410104104000000111045010004545450554015454415515551454555451551515541514455554540115455451514511555555555551555555555555554551555455455544511451450555555555555555555551515555515551555555555555555554451555555551555555551555555555555455455555554555555555555555555555555555551555555555555555555455555555555555455555555555555555555451555555551555555455555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555455555555551555555555555555555551555555555555555555555555555551555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065110991808 0x0 D0 7644 = true := by decide +kernel

theorem F : RSFrame.finOK 52065111000000 52065112000000 52065111998732 0x410400000110500114000114100000414410014410104104000000111045010004545450554015454415515551454555451551515541514455554540115455451514511555555555551555555555555554551555455455544511451450555555555555555555551515555515551555555555555555554451555555551555555551555555555555455455555554555555555555555555555555555551555555555555555555455555555555555455555555555555555555451555555551555555455555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555455555555551555555555555555555551555555555555555555555555555551555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065111 * 1000000 ≤ n → n < 52065112 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065111000000 52065110991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065111 <= b) (hhi : b < 52065112) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065111 52065112 RSData.cov b hb hlo hhi
