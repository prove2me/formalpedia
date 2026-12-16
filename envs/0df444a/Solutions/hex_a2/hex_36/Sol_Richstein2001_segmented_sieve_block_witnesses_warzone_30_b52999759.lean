-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999759
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:50:46.063634+00:00
-- url     : https://prove2.me/submissions/3004c2b1-8115-445b-a1f5-0e9bd48069e2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999759. Every even n in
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
  0x812211001108814408006df003bc081181461f00482aa7ba4013c0800f17000f9c801408097cd0038b4801c08001611e1854802417b884003608011a100be8080380801e1300d9f08046080262900171c80240803b39000c0c80500a7dac0088080139f00279c807a081f8c5000088805a8eff84002808024d900294c803208005c9003ef0802e037ecc00360803d85016d588056084a66f0000c481a401def400a00801319004f2c81746036b4036e0800301c1e7908160080007f08002ef091051007808080db0003c0812e08003fd1976a4803a024f90002a0802c9f02cb5c804e0f8700002c08023950d5a88802e399144002a0800f0b058de8804209d54dd00000c800e080013d1e848880060800ef9012364802a080404501eed8805a15da24003a0631b0005a0801ba70031a480360800551012bd08026097ef43000014802a1a48900028af5fc0009e080089b0464ec801e0543f8003c05a370162c,
  0x8006a300b720803a0cf1bc002a0800bfb0aba68802c0804459001280801e0aafbc0018080040f0043b4800c6457e40028daa0fc00f0a15e3c006814720c001065825400a20adc88000681c3cc0020080046901129c803c080d16b008fd4801e0804a870012e880040d6a70001a0bcf8400ea34e8c80004050e800048b0a81000962dea9c002a046470003201cf9c001c08037ab00d1c480c0130be400420819b3500135080660801b250ec9dc80660fcee804940814d550000b081185ae76001d60802737013d148010080775900533480200801e4f00466c8024090faa100001c801e300e5000d60800a7b0133d481040895b6300001c802a0803ee705e3d88006174cec00160800cb967d370803c09674d10000188006a81b9c000605868000900811d770016e0800c0f19c8004408051f50073c0802824585000d4,
  0x8000131a97f08048080b705000360803c0c4e180038486548009a094ca4001803ad1c001a08002bda96b20803605aa540040080552b00a5e4806e0803173007a18800a0807a11003c0c80480800745096054801208120f50001b0801247a234009e036c500114d533f8009c080134300aff081a2080004704cc14813a0de33805520973ab900002c800a080032900e52080fe0812e27000344801001e7740006080217d000f78803c0803299002580800206e89c00340d2e1c001202d810001e0800107030e04800c12936c0056080a5c1000190801c0805107000d38809001a98800388c2d08004c080029504c2908060080005312543080200be790001002f730005c0801ba703333880d00800f470016c880240801dc5000990805408009e3002d188126ba6a5c0026502210001808005d105caa080600851f830000a082465659f404e408002e70095ac8056,
  0x244f006420817240016080059507458080a808023f9024ed080064e29f4001401ad5c0064080db230035c480b40800b6f07980c8024080010d030c248014025d74005a2189d8002e08001a33733a480080813e8b0002848036083ad3f0001f08028020e800038080f8a1001990814a08005cf003ea4801e08004096635c0803c02fa28002208002a55e6d64804808003cb03a1dc80061000035ae89b88014083bb99000140802a080926b004c9480462885a000d2080061f031464803c0684cc013e084912f000078807281008400ea01dc7002c608031c3001eac802408001af0095d48006042770000a0e20a40032080017b00d778801208006a15fcca4805a080683f00baa0800a61077c002a2edcb8004e3f063c00060801ca5002f7080260801a35011f3c8016080033d00592881707e32f8012c08009eb00602083542940f800ae028c64000a08034f100d5d880cc,
  0x80170f005a248006053aa800182f0e98002429e95000360800e3b1971cc8014081cc9700007c80040800283465b1c801e08097d90023e8806c0805413000960801e0800a97020b5c80189f9654003008049df012f6c805608007c310afd880160801b231afb44814a080009d0253c8800c08003710140d080440801387001018801e086fa7b0001f48096080013708001c100f0a101fe587384009a0800f5902b35080448a5c68006a08182e100081c80140806e7b0002ec802808001c120940c80de5128e0020c0800b47040d6880240cda0000527c4e74001a1fcdc801363631bc00a208001eb00dae8808c05df2001b6080078b552efc8040080676f00444c80420806a070003f08020b78d100036033f440018362ad4000408008cb105294800c1dd9b40012083f10003ea9e8d4004c0800cb913e17480b608090b9000d1080102754f0005a0807705003c848072080032b0066188134,
  0x80259f01379480960800337247338804a08557e3000074801008036e9002b1480d20804643000b70804208046cf0031ec8012027f48006812ff580136080038f00771c852e08002b306c8d081e60800617023ea48008553fb400300805deb0087dc801c08138a70006fc80060801529012d508038080a10b0006e080820800e212aa40480c608003290064b080aa0b2b8c0022046cc800200802e9d001828803c08000d308e48080d608070e500753c8014d8130c00360800a7b002840801007db20002408007cf789a08800808068c5000bc8804e0800517081efc80660e5120009c0805b2b000bf883242eab60005a081181b0001ac83a8080e76b0038fc80d208d34cb000038800c0803d210055a0800451c678001a0800d3d13b08c807c080036d388e9c80060800fe911ce20801803fe700030782af0012c06bc58000c0cc2a000420800c112c58e48090063ce4001e4e9c0000120205ec0024,
  0x8028c1000d0c801208004cf0220008004080024b04879880261148ec00040803d3f002afc803008003f5007b9c802a0801ba713233080a45d0c6800160803fcd0378fc80261209b0004080163000620800869001acc80360cf680005a01eb1400400450b4000c08432d700021c805a08000830800287028c81003c2eff68006e09beba5000014800c0801223009bfc8012199b5000306749b0007e76df0c00d808f90e9000014848680eb080204c6e0b002f40cc9e800822652b4001221b040007e114b04002408023f300189c800c53f8bc000654a3c8000208173f30001548028021ad400080803cd101262c80223b65b0002a20408400360231f000361277f4002a6394b00042080003b057684800208001df08001fd043bc900300831080036100008b2328ac801e0807a1b0004a08010084a800008080775d00e770802e,
  0x8003710564c0801a081a96b00056c801e0866bc9000070804609a914005408043e1000444807408c3cc500005c80960801a2d0041d880d008aeb8300001883660807d390014ac807a17ac5800060811a9500017c8012033598002a34835c0034c8dedc00240f312c00a405940400520807b2b0003188018180001312a78880508a56a8026e080015b02e91482c6080161b0075d080300341300036088d3730000bc801e08006d315347881ba0204e40254097a54000c080871d00091c809c0eed6c002e080019901ec008012696b4c00b4ad62d400241a321400b4080bc45000ef4806e01cda80028b1556800180919f80048080014b68857880140803ebd00463080100801a89152f708008371c8000724811bc003a08005bf02c268806808001cd02c198807202f97408a4072dbc002a080370100e8c880a2080230304aa6c8014443c8c0024,
  0x1f1aac045a0800b8d00e730803e0820c4003a080aa810043e0800208000e3145e04801208005f38846a8801e080077904f6c4802e08014b101d52080c8080029300deb08022080022d0800371008b150014037e2c004c08002f900d17c80de08007ed35c910800e0bd661500000480120a56ed1000010806047f47000361dbc7c006601da58004603f27c0134cb2e14019208030790004c08088192f30003608000970eb11c8018023afc0140080025901c54c804208000df07eaf08010081e70004808000bf31d46080060887dc003c08038a70079bc802a08006ad00313880f81c37d800e80801877002f5880f8046a4800280801af3004d88808608056f30060d480bec11a00015e08038330005cc808e05ef98000e0809401003e0c80a2025c8801660804d9b00195c818008000ad079944815208018d1000c588016512394002408019970531e48018cd72a4003c0801a3f0adb8c807e,
  0x2c98400108848dd0007e0801091117b148064080017b0201fc80182fd27c007e080013d01284080324a158c0004bde22c007e0a5438000211da54001e0800aab94064880820800139023fc4802a080548f00e040804e08002a116374c804e73f2a80020088e68002e080025708619c806608502000260803cbf0005cc813034d34c016803eb8c03ea6528f0001e286674000e162d78004603b97c0066080326b0238208162082a665000b4c8012086928002008032cf02741880962fc20c009c7566ec0012080134500b9b0808405fde8000c08007450057b080160820c8f000504800e08005ab0118d880060b7fd6f000004802408017ff0167ec800c08756c00fa04eb5800c80dacd800067c069c0066080a5dd003d40800c07f048001e0806a37002ac4802a2725280030038548002ed017e4008c,
  0xd809400006d704ec00520801b0500c810802a179b2c00268201f000100805713000d50805608b0c2100005c80227d286000a4080092fd50f88805a0853d730001b48060080013308001df01548500ae098b18024c0905d990000508274080021d0401b8800c100ef0000802086000fa08029750081cc807a1c964800dc0384000200100000b080009775e0010042080585502da4c81500800c2f060cdc80460410d0001208008ad013c74802a3538080036080004904c044800201b968001608093a7003dd4802a01b4080060d275a8004844f65801320822a7500006c80aa9180e000609e0ae001300267c00150080abf10004e08116104eac008a08013f906b260801208358d9000704802207cb18008006d2b8001c0800137059940801e0804ded007aac802a0801613001ef08044053d98003408000a701a7c081340571780156dd37f40276,
  0x8000c508001af0275010006080045d00c434807e068df80046088be40048b5b324001a09c17d900000880040806b050002a08096080219500123c80140800d850120948034088a640006028848004e40fbfc003c137b74007404508c0024055e4c002a08020a10b5e4080e20800125054fb4803c0802fa5000954803804657c00120806377001ed08016080010f01b3fc800608013af194bc88446abf0740040085afd10000848018080094f0f231c801202bcc80008595a78000a06680400140bf7040004032124005a08052c900099081ceab03e402f4062cdc00de444b1000aa8df95c008a08705730000288012080035b0045ac80060711c800120b9a94002e0238f800ec091e825000020803cd4db08001e3c29fc000608017bf0555a08004044748002c08000df261b8080240817c950008c8802408766a50000508018,
  0x4a570006a02b71c0068069bbc004608002930087c081d00ee82002ec0800bb903f048806cd6acd000180240c0002008000a30f71008042080994900017c8046b91db000a47523680022080c0d9000abc80242528c4000608060d900e3d0806808001f7012bc080060ba6bc00fa080002f0e7540805438677800140800b57380050805408006fb112bf8800c948e50003408007ed018fa8804218cb7c00b60803dcf019618805429f290048c080610f000998816c429fc000d808026f500d830804208008e102750480260804ed70005c0803a7781340020297de40034080183500447c80440807a9b00022c804e08007c904c4008016080614b000c548038c62c3c000c1cf804000a061c380012082eaa70009e48018080fe4d00041480260802f7d02294881680800b7b0ecf6882440800f5b00c6c0800e08086cf001b2c807c0814545001fec805c5e4e1c053a,
  0x800fb500a23c800c040524002c6e87540042080aec50057808030084220017e08001c101c23c806209b4e00004109a880026082db0500026c804e354830007008221590000f080feda629c00220ba570002c10ab280034596310000808007730035808030080c07d000320800a76e8dc002608000650d654080362e694c0012080079d01f810800a080486b000b7c805a080c98f001428802a098217700000c804e45193807fa55d44c0012080023300802080040897c85000018801817dc78001808015250012a880020800c25001da4806c70ab6c0010080201b00b6048078080a603000264806806b3e400160fab300030067a10002008001eb2d8dd0804e080094300d16c801c0422ac007808002bd00b4b4800e8df710001e080015d0191e480541742e4004202d328008a01c2f400106b0acc006ea5f5d80294,
  0x8031090386708038080154906aae080407bc360003008004b10051c080a808002f500ef10800c08001d300dfc88014020e100012080074f03d34c8016080005908004070649e1004208008ef00b76c80ae0800137015480803c032ce800268bd51c00a2039848055808018eb0018888004080004f1284c0803008012711706a0805a080329900390c8030a11d140096080013301e5a0800c057f78001e0802185008cc4803c08005a762795480140d4f0c004e01af90001608000290a6d34801253a0c000ea10a67c00720802f4b066e88801a08010fd02adf4804c23a5dc00a8097badb00000c80240812eef0001748032080024104b1c0800a0801b7f02efd480500802149001d84807e4d64d000700873f4f000030802a080130700105c813a08005cb011d9880407486f8020408005db14a4e084820800fd9002fb480ac37032c00320aca600010d6650000080804771001250804602cbec0078,
  0x5baf400480803653009d2c8012080015b04a10080180800a9f00a170801a08021f504a434802a0a725b7000008802e0c4c1400ce32231002b00800a49002b50808c08001fd02231880580800517039738800208006f70186c4806c90354400127f8a88001608008c301bfe4805a0206e800187072f8010a1208cc0432080028dc314208046080016703459c801e0805dd701f368800608000ad080011b01f0a500da080146f00aad8803c155b6000525068740020080ea7d001c6c804c08412b500009c80548e6a1c003208022090093c88016a9f9a400120354180026080015d08003350579a501b030332c022802e604000608014330c9f40801c080259f004f9880c808004450413a88022ab386400140eaadc00460806f4d018c00801e080293f0a5f8480060697c800500800fd1002f68801006e268001e080033d025d1c8018080095f004f44803c3b637c002a0801f0d0416408018,
  0x5283ec000a08008ad0800905001c81001e080070924de3c8014024c74001008000b30148d4800e080e869000a60805e081116d0028bc80560805a95015f088514080014b40b8108018b32320000c080109102bf98800e080729b0046e4802e080037302e590801802556000620e2ea4004807546400e204ce7800aa080797300e3e4802a82e76000de01d1d400043fc9fc00842974bc003e01a7c8001c08002830b8ce080500800e5d066f8080900801ebb000fe081120800eb901796480742f6fcc002e080075501c548800804b628002201ffec00561df37800160801b2f021f0c8014081cbcd00067c807c28140c00180820a890010bc805405d89400f2080a4570003b0845c790d38024c080486d000b608036052234006408472b500005480120800b2d163758806208063ef0015448028bd8334002480efa400720802b31002478801e0800aab09f87c800c,
  0x800ffb000e7c800c080e1f7000324806002e734001208000470c9de0801408029a7050bd880640801505038610806808000e30110e081cc2d4f98000c080020908c5b08042084c4e900003c81b842db14001e080026b1a8880805a05ea74003a01a77800060807211003f6c8014052ad4004c08000e508003d1036bdd00a84983cc01742488bc002c04b8e4001e080612d01084080a6080021d00738c80088c524c01ae08014992158388020044458042408001df08778080804038800042080050b0800527003f1d00180cf484001e0807195003670800408023bf016278805c0800c9d004db0801c135dc8003e0809e230008cc80f0266a2c0006061f30007209ed4c0010080564d01395c801208053b9011778801408089f50003a08010080090702c1c08024080ff7f000e88806c0867600024507978004e09c6fc00aa03759800f6082e73f00040c82987f5bc4005c,
  0x851c4005a0800013105090801e0800f6b0044ac807809f27c00c8080085f5b5734801cc828840002369bd8002208072d7000264812c2143a40096715bf0003c08001cd09caf8801a02a364000a08b830004ec4cbcc009868c48c0066080147500989880760800b03009dbc8048079f5c000608007eb161d308054080020911c3e882c40f960003ec793e8800b233ef040042080db110002408002080014b013f4c803608018c1017a1080100804a39000e10807a0805227007b44802e14a72000140823ec10004b88090a94a88004808002f503e8a881c808000c5b7da18805e225d14000808001751dc1dc803c3447940028b25dec001e4fa3e8003008009ad01579880aa08001f3020b34807208000fb065870824c0803865041cd8800c2e99a0004c080003b0800277040039005a0aee3400262d2ac800a60802c8104b11480c208034550053f8832e,
  0x80083f40c2d880020e8454006608017e107acf8817a0fa654015c3fba14000c08006070e359480120c9260000a080175d11b0a48054ce814c00a208019cf003ba0805055b1c002440802b7b001698804e08014e308f13c805a0800dd301e018801408001df00fbc0803408000c102740880e40801591028a7080240fd5d8000608021e5020484805a11c658003208002e3016d848018087be1d0000c480c008002935a3e6c8058080683b0017f481aa095f6d700003080300803979049dd08092080202d022a2c805e0876991000150800c6a3938013408066e3009490811801b60000320a50c4004e0800409bbfd0080180800de700a390802407712800be0374c4000e080440b00cd90822208003ad08004b100628502c40800c3104d0848024080410b0421c4800608000530d0d90805808005cb003ea0803808000c1020a50800608043e100053c800a08000833e823080f008011a7013470801201ae44002c0800b3f0064948058,
  0x128f68005e0811a3d0013d4801e0800119d869f08036096f24002a1c8db0005a08008272d9b64846e0800c0b0ab7e08108372f9000541397e80008854828000408006f102c8b080540800577006d988048080003d04d328800856d7a8003c08008c3034870802a081cfb50003d4801e08004c708b24080640b95c8000c0802a4f002820802a01ad0c002c25ecbc000c0c162400160800269080031d00b43103300800fe9004050801a9c8ad4001208046c9000548803c030140006a15b5740060122f4c01b8088ace5000034801808000c526108c809a080b0470001f8801a08010c1001114802808007e128935c805a04f7a00176080860900fea4802a03e6e0010e31e6f40216023638001e3212bc00040802b970025ec8080080246b009344807c0803ab702c79c803c08004fd426bc48042080819d006720803c0800d13014b68800c0805d650009f0802a0802ccb00168c8072,
  0x80083f06222c80421047d800060801183389cc48008080178d01793c80421a34880018081fd6b0003f8804c019f2000fe08033a100bc7480de08011a709fae88270080fd85000c9881da33f50c014a01ce40004e02ed740102080030503cb208022081643f00125480304f967400120800511003d0880061a0484003c0844cb700027c805408006dfb60bbc801e084d01d00009080240fde18004a083c0fb0004dc800a0800599059a008090080fc590006608024086352100010880865ad6ac00102eb534005608000d30e20c0805e247a7c0084080c23f000294802642169001b001a27002080ea9c000120407dc005c08010f104822480820800ab5044ca081e808026cb00f490827c08f5d80012080480b0003a480a80806ef3000334801c867e340006056e20002c0801b5501ad58807008135c500016880080c3368004612bf04004a0800527008be880a8,
  0x7011740040081ec730000fc807e100001108001b11bea91004a09049c005e1a28600018048f9000200802753003950801019c53000080801d99004480803408037f1069f7880620823c2d000614802870f34400480800427115a948050023f8c00160800d8710ca58802ab6208c003802e9b4000a080072704191080e60804d2f0003348220080071f024d148018d5f33c06b008043eb0090c4800a0800035080006b1cce61002608009e300653c801e1d2058000c089f80003c783ea800707895280024080ae130007e08036187ee40048327fcc000e08002f9080040700a3d9000c2a1390003a0802add000d74801a022a080046083fdf30003cc800e080790100026080220805bb10218ac8006847d10000e08402250000a4808408049ab00137c801c0801df900f8f48038080094f00391480ba053cb0005e04ae7400320968a130000108090021d3000660801807002ffc801c,
  0x2c04bc001e3218f80010080017b90bf8880082ce7f8001008005bf358cc8805c080011b1bd96080c001b9a0001c0800d850038b881b09956b80212025174008a08016cf21be70805e0802b5503f9b4805a08056b10058e08024080003b08001bb16a8c940781e11580032080069d00b20c804e085ff2f000148808403dae00072080129700dbbc81186ccedc028e1f53300006083ce210005f480260812739000218807e0cd9fc000c08142430021d4805e0d9848001a08005cf0e879c8130081bbd50000fc811c08016f900333480be03204002ca080045527e9ac80120805d19000438802602f624000608001510294d0800a0800ac111684480060808d8500339080200800cbb00709080240810bbf000c68802a07826c001c0f240c00360bd75000440816a81001298801808004cf478958802e0803259007e54800e092f20010008000711708e0820c4694d803ba08018d91837fc8174,
  0x800751009fe4804814811c004206f90000e053cd40002e0800b1116e39c837208015cd0dbc00802610000070800059cb726d001c194d8400fe423e8000240251180066080041902e964805e0809acf0008d080a4080bf710041088108080032b69b1e881981b1a48024c083fd85000110802808007371f32c0800605a2f4000e09ffc800460800e4b0015248054492b4c000608f7345000018800e1ced84001c01a964001e15b5f80050500938000a0804d05010e3c803008033eb00051c801a0801eef0149008012080469d0063048006080075100535080409a81b004ce278154036608002f97abc088014080134f0010c0802a08004fd00ae2c80221165c8003c03b07000329a373c002e08005110d85d08078081562500090080360279cc0032082dc29000ad08036039f140016080229f0a3758803847925800cc081171d0001f0800608001a508001b700dcb50030,
  0x805585000cd88026133274005e0f2220001a0800713002ddc8084440ccc000c080475d00040c8096081972f0002e08006064244003a0800d1f0a0ce080020800293075d3c80cc738bb4005858fd4c008a82b180000e085c48f00004c8094ae38c4006c05d4bc002a0809deb00033082d60347940032080a39f00520080d20802b3300061c80220cde480050131a98002a47adf4009c02a65c009aa8a03800cc05aae000c0194a6000260712ac003c2dfebc0060443b040022dcd23800860479a40024186674001e093302d000038805a0800463b1f70c8016819f48001440ed4000549b4db8016251daa4002401bff400281228bc000808133c300106c80240800d550580c4805e0800bcb007ab8848e08037d506ba04801008003d10c483c8006080022300e2e080200990c970000208046,
  0x1f68d0003c0801f990052888006cfbf9c002e080955700be508012080109305b1ac803208085510004b88040080207d0014888020080013903d28880244a5e2000408dd4a0000e08004e1002ec4801608008bf0062e8801208005ad023d6c802c083877900018480a20807079000e18809408019c702529083c608003d731c95c816e025a28000e82b40c000c080004916fbd4804808001f700c934808a08000ad351b50803a074e44011478e3f40038086138b00026c810201ac60014208014b700102c80de01bae0000c0803afd0070388038a14a28000c08043b5038c00806a08074b700a4dc806e17f3300016080772d0152348086994948003c61dc60013c01d8f8005a080017f02342480bc0384ac007e080b71300a700809008a552f00002081860e5b440022080205112f51080780800377017b2080f8080006112a75081c6040584028e098652f000018803c084e4ff0000308054,
  0xc2610002408001510d5a988054032f4000127306ec005a0ca488009e2b1524000a080173301eac8803c1591e00030080337f02a0c0802a0952a4010e080013da35750800c0800503005fe8801a0804483000584802e181e480044080079f06e62081d87bc51002f60828c3d000e8483c608925b5000088804608080e70007ec8020080b74700adfc802810c944002c0801615001f4c8022081039f00024080784de830002005bc700016037e0c003050634c005a08000f11b0d5080a8080009708000bf036a81002a12cce400442a62fc004608024d902476880020a0eec001e08236d500084880b4235eb00012080d549000bfc80160804f09000d20806808090df0065b08040080121d02f7f0800e0807c69007e1c8042148130002a049714008e08005b30171c0817003bba005260fd0a400c03b4ffc000e08107a5000b98804239f8b40012,
  0x80078d0070c8800e5b2184000a0a1d180032292ea4008e0803653000708803c08014b10011d0800e0807b770001fc802e08227c9000078804e080143b054d74806608096c10004b0802a02bcbc012842dd5400461cde80005a0800c3100143480200800fad004d4480dc5413d400e0080092321805c819e730b08037e1258640064713b2c0012b09af0005008c379700005080580801b410d35608104078e7800240809751008290801008030cb08bdd080180802d6102be00805620150c001c0808ef7003a2c8020080051168e8a480480803a2b00168482a601a900000a01acac003008000b3080012502a8c5002a080055119dd18801e09a1dc00300800251080051500912d01222989d8033645d6ac01980800175020dc4802a39bbd80034dc590000080800653aa3890804e0832d8500059c80100800edb00285c80268fc5b80010085befd00004880c2082eb6b0007b480ca,
  0x272540016d5a1b8003008001af0084a8801408000b3080020b039941003a08011ef00983480720800779004848801a647b540142081314d0000f0800e02f6e4003a080091d0026a0807a5c0e1c0046080010708001d3035ee1001e74a24c0042171f600002080103d0333148024080d7110001fc805e0800b4700ea1880da083672100008c85760802e1900c218801e1e2e24002e21b7600032080177700541480280446ac0030039a8c008008019ab00475481ce0806ddb01a15080a005a090001e0c46ec000808004a301c69c8028080074b00585c8014036074000408144c100063c8038081584100166c80041c226400360804be500558080240802d3b0243188050127f18006c0800e9b00a1c0802e05a72c00d8083c8410001d4801207e750008a080424301154480262cd05002a45988d8012206cff404200800b5d00404c8090080021d20a44c80060800409263c988040,
  0x3522c0026080629f0025a8801c08002bd0595e0805008002f52096c0808808009a9006930801e6677ac005008251dd000134803a030f6000026f7394002203b118003e0801e2f0064648016080457f00beb0805c08009f5001ef880c608000a704ecec80fa080611b022a58805c139300030643159405105de474004208017b90133308058080068300a4a0804820193000aa0801c2b0030ac80c00801c4b00506c801006c30c002404dc3400089bbe94003c081189d002524804e04a330001607f104000c0800125080027701fa9500260804121014660800a08001cd011a548042080153d03bfe88018080042d004cf8801e02ec4400440789c4000c08003a915ec5c800c08077e1003cac804c0801e95008fac808a080102b00ba7880360800287008acc802a08008c31a791880140802d8900d31080cc0800a5745456880c40805e45000930865a08000e39ee47c80980865dcb000134801e0800581004bd0804e,
  0x805da9000a50803e080143b0011fc82fe9cb3e8003c0802273005b208018992070002a14b43400126b51b80048080191502a01880ae0803637007ca480600800397082464800e0801db70015b08010085b04900003080bc0808e75012e78804e081b037000794801c034194009208018e5001120801801bb30001808011450e60808076302eec02e8082e60f00015c80ea6dd31000660804a87001194802608006d9013898802a084575b00008c8052080059f00f8a0802a62114400ec0803865025d8c802a979420009c0808909005698804c080187f00123082fc09f796f000008811e081b4d50002ac801e021120000e44af1400420800fa33cad80802e08001a303ff84800e0aa12f7000008803ccae0b00006d6d224008e080010f3f3258808009b8e800580c51a802f00800e3b2a6ef8801808106930001d8806401a2e000c60807ba90186e4801a6721a00018ca71d00046,
  0x80399b005f70800808003cb037820803409685800c8086a4ef000038813e080305b01fc8481ba0a7ef800de25ba74001208036e301fff880124e97740048080f7870024e4800c08176ad0001ec8080080e8510001c4804604db80001e08028c10016a480020217c0006008f480000c0803ebf000d28800c0806b5900eef0802410e758010c2e8f3003c608062fb007e0c8006080019921fb88803e080c7bb000344809c146a4c008402f0e4009a08069bb000588804a0807d3b0063ac801008000b3080016114cb45009c080286108837480680800b891eec0c83d2170378004208017ff018e9c801608000fb054b2880200845d390002388042103e1c005a03efe0002808001b108004cd00a4d100a20801df50e138482fc01b49c00ae0800f535557d880040800c0b0389708008080009708001d3136be100580821d4b000150805a13548c003606f750000c080094d005478808c080040f009da080640800a75001f088024,
  0x8009ef05ca408042080008b080047f01fa2d001202fba80258a5d528002e09ca23d00000c81340824a43000664802828902c0062198a70001e4c767400181d1964006402597400060804fd90037508014cb630800c6ab813403e8027a14006005c3c4002458ec24001408aa0c009608006a3af181080d01a45700036826e9c0128085e17500007c80b44740c4000608000c7080010d08ea61002477a718000a08000d3087b7c804a09a9c3300001080e2080006b08003290ad82d00c84ec3ac01125424d800260be3ccf0000048060067c240070082270b0003fc808a0806f65007c9881822274d400760800f17338b68808c0800aa9004d9080fc08040f7001dc881ea08409c004e294978002008000ad080017b0593c9006408001f369894080601275000054124668008023bac800780802065000868804e080c04700017c8048080366b0017a48046,
  0x1a5c64002208050a1028998800c080049d08006cd005e81003c2a4ae80042022c2c0050080f047000e24803a08002570879f0807208010a3478854801208000651f80d880d208112e5000294821608005c901e55880148c7c70006a080004908005ad09f5c500120803e05056ef8800208023f30456648030087c07500004c81560800d690610a880040806c2b01a6a080143b3078002e0801ec501e1a4802a033168027c0942f9700003082ca214d9400420de8580002213cd400189877fc006a08023ef0015908054082d11f0003a88044080550702654080527f91f400560800d850019f0801855dbc0000602123c006c05917c002e080001d12a08080ea060fb4031201bca800549ef2e0000e081fff3000404802a05d3b0000acd4bd40030080002508001f73326dd0008080228700d8f48084080a829002d1c80161684c8006e0b9d6b5000004800a08029c30086e8807808024a10a13b8808c,
  0x802ecd0018f880fa0800dfd0829bc80ce0802345002cd8800c74e75000160dce0c00381038bc0244088e92100003c810e06aef004a4080026b01009880ba040c5c00087d2c1c000c0cb99c000a0214c8004e0826251000c24803808053f5030e2480100bd75c0026080079d254d80804e080d4a500026c803c1a7d54001c3ba96c0002420e50002a0800ce30012f480243be1cc000602fe5800300810a0f00477880280d08a8000c3a4dc000685b543000240471b8004202a4f400e471bbf400f00800e6b00375483ba16317800880800c6d056aa880020800a9fd52294803a08030910157808054055ab80008080787700435880300802cb70005d880f608189c1000acc827c0991b6100001480180bc75c00a01515b40030cad07c001e01f218002a166554004208001df014be0801e08137990005648044,
  0x80107b5603b8800c08003b301dd308062080486b003e5c80164f90200044080143b05c348800a081b2270000e480064c738800728e2f3c00ba08047dd0016e0801e080118d00663c81040860bc001208030710094b8804c0808c81001920804808002b30258f080480800d55022c80801e082bac900054c801a080144d006430804cd430e8002408006831f9b90800e080018d038524800405e3ec00180800f3158185c805a0800c9101153880260800dc914f6a4809a08009ad001f3880a808030fd0006488026080030597488481ec0f5444001c08a534038625d27002fa0c6934003a08091610019988026ccca040016de0bd000240800b57001a88800c08000f1080052f014371003c7692d800625f85f400fa174780007822c0500014026b2800042e1fa00008081a7e50014f0802208002ef0134f4802646f9400030085daf10000a080400d5120002c08c388700003880d8,
  0x804cf10074f8802e05e8e4006c786174003c08004cd07a4fc800208586800700800373080052900ae19000c1c6c2000ba08423af0004ec805008c649f00001480400a6e0c01801963bc00545f531400da0801f910061d08216298c6c041e3789d801b808022250cdc18801019a958007ec58884000cb99a54006c080cfd100012c802a037608006602613c0026080021d03f9e0808e0800eb9022d7c802648a898009c07d440000c02e83800305e66e8000a0800bb70101c4807409fcd400040805e270017648054080e03500390c8044080004f080007f0798c5000a86f100006eb36bf4011a32419000c008008c3007b10802ea6460400300c7a3400840819cd300030c801408016d9009ca482760800d2d011648851c537020007e080040f11e5ac800408009850036cc801803588c001404873c001c7ecad40012,
  0x800e4b0707f8841eca88940020080463303f9bc80120801003004f78801808042d3001a78847a08014cb15a8bc813c195edc004e115050002609dc7050000148034093c840012080059503b35880140801df90163f0800a08036b9000474803c080033b9d74fc805c09d36c00160800713681480802c124c78000408009fd0016e0807a506c74002e080009d080017f08d27100c603513c001a08003c70f9950800a0fac2c000808065f3008324805808082fd000294802a30d75803b608124070000ec80481714f405460806a070006a0805e080008304f4f4801a793a900010040830000808001f3029740800c04c1a8003a08f3143000054807e0802e1f002bf8801408001bb00ee108004384a08001808002f96e50088024080047f1ae6b0800e08022e1001b04800a080073708c160803c1eb7d800140828157000440802e04e60c008c7549940004082b2b3000c24801e08001a50e46488020,
  0x8054c50171408052599afc01d00808c7b00eec4828e79f960011a080d15900015481c205b65802dc08009350aad508094080031d08f2c8800208001c902d694801e0809a25003848804820b918001c0801231086ac0804826c0700036c53b14000c0800abd0c015c800ca29aec002a3d764000540804879007ea8802a08002e30be6a48090519fe4003008000a702382c803c09f48c002608001371bff80801808013f300bab080ba08364e500033482940802fb30089e4818a08002950710a083d808000250800115097351004808019510367e0805008003e501414080186f89f00010080010d019050805a080214f0014dc805c5ff434004c086334002a08d9f6f00007880080492f80010251568002c0f98f00036026a74000c06aef4001e08071c30036d0807208c8d1700002c80185befa400480800d1f001e9480e20557580084060d2001026bcde4004a,
  0x822951000560801602270401e20818101001cf081360e7a4400380f92fc011e08608f9000108802408001010172508012084120f00009c8020080187103ae9480040c426c00120802b6d02808080489f65d00032080058f02a3c4800608002e30aca80800408022e100bad8801a080283d0017fc8018d7e7740088ae86ac0002081afdd0013008030141fe0001e12cba4000a0801741169ef0803208000d305a76c805801e7ec01280e317c002423c7c400220df6200036080013708fc7c80200dd914018008149c50001ac8042032410029208023f3004104813a02793801fc08006f149b7e082008152a000420843c8b00019c80be0802b3d08fe20800c1990380036097b840056472cf0001208007bb00881c803c0378ec003c080616f0006948040180c0c0002080017b0140a880461bb2d4003c08015cd01c64480300713dc001a,
  0x803661001cdc822c08009eb00fa14814c080042d0046e4803c274b7c001c08038dd00ecf48008080cf5f001ef48028448d34000c10ec6c006608000832fbe00808a05931c00d405b98400760800f53003c78800e7123940078080191516d7f480301538cc0042216ae8003405640000c6628ddc0006080bcd50003a8805a080083300d044808c14cccc027c08006a30028648076098e70d000018801e4f314c001e080004707efc0800c08005ad263658805a080062f12195c800e08061e100ac78801c036120006e0226e4001e1636a801cc080051500783080ce1044a400400808f7100360c829604121800040800e4b015d20802c12dcb8006cb2efd00084036878000601d234008808001250ba564804208003732d02588044080f7550001c0801808010930029f0829a01d2ac013c0819c1300009c801e08001b7019b78803008001d308002330231d90074,
  0x8006d9004a4480b20800337004e4880a4063aa00180059d2002e808006fb0027d0800629b2dc0028080071f00609c807e2b0ba8002c081254700182080600807063001520801c91b37800064c77cc0042104da8001808011270115c8804a171dcc002808017d500914480023c41c00082696f840078080edfb000144801808bed27000054800c080159703deb480c60800dbd17d138802a08011390260ac80f208005510074c0801e080048b01f60c806a118770009204521400040811cbd0000e48092073f6000420fa12c0142afb288001e0813d0b0000fc803e7adee0002e080134900f564802608026d500a048807e08043b5001a6c8028807444002caf05a400160802aeb037fc8808408277eb000060807e06335400060949e1f00001881e8080078b03567881f0048228001809fc8a300001880ec08007e103482080060807bef00feb480121720300066,
  0x8006b9009170800a0654fc0044ac02dc002a01f660001c99880801380800cb9084858803808006df309b98801c92ccd000180801915008a6080140803c89027ae8801c080121f0d32c08002060ebc003a0801ec71535888018080052717efc88026080f14000c01d0fc001e40ce08003c0803daf00bd80804e087229b00002c80240cd773900000480e80800a9f002724812c080004908000c7369ad5035608c2e802e80801fbb0ecbe880dc083b76100024080a4080a699007438804c9ddee000a4080089b00cf288076262e2400360801d710026408024080003b1a2728801408078fb017e30801808007db03e6608004086f39b0001c8801a120e8c005e028bd80060820158005a142b6c004a2372e000a262f084001c44f184003ca2fd2c0072080988100175880de08006cd08c3048060080179f2774dc804410c9ac0036543cf8018c08006a1006ec081da,
  0x80085d03e638800a099bb5f00000c809c080d289001944800e07fff00054080de9d000188803a080136d08f4e4803c08002951eb3c4803008b82400740deba402880bc69590000048118080477d00327c8092080135d0bff508016084617500003c80120800061074e80803c0800517008a788048080962f000e8880801a850800e80224e8000e04df8400f4994794016408068450003bc8330076c6400120801741024908806a080004f080035f08dcb50032b61fe000040804633000a688048020f58009e3d9774004868836401ec080083305294c80284e801c00080ed04400300e67740018080028700a18c801cbe7c4c00120804513000d688002080502900427c809a08000f1080015b0d4fa10006c2220c000e0444c80028100f38001808033cb00aff8802a081bfb90000b4805408168400cc08003c70adae4860808009a90032bc81f0068ba40024d63fec006e,
  0x4727b40076ccae90000c4b39a8009608004fd018a7480b60803c4f037760803a8f01240020080008b041a0480c43ca0ec005c08d3771000014803c08002ab01e85c8084080b9830005d481ae08060cd001e90804e080077902da8c80265d1e0803c058f0280124080017f08001eb0857a1003cc00eb8000e3b67140004080315d0063b4803c0d0e240042061b780036080061102433c80aa0808153000278806608006fd1db12c80120800a93007498805408a30eb000070804808012971bcbe081320805ffb01165c8106269af00014094d9800100595c8001812f3a8007a05450c018a08015cd03d650825a08032f9033a7c8300080768b006ba4801808006c50c1ed480a20dbb18007608000a3080030102ef45008c088da250000748016729d9800140ef2f00028a96020001808004cf256bf08006040cbc000601cdb801029b08bc004272d410002c,
  0x2b5bc00101f338c013a08031610053008028080017f0113108266080098900b084807801ad04010c08004ff09b67c801e0800061099660801808157c70002708068080a3a90001a080160800b5d20e4dc811a679a40036601c47c003c02697c004208017e9009108800208a7a5f0000dc805e07969800569944a400483a231c007816daec009408048f7005604800208000bf04e620800605b5740006050a080046080080f01517480680bf67c3000004813058ffec0260080062f00bcfc807608000710a7520801a08117ad003c94806408017f5007ee48042d64160005a0800ec30012fc80980801ae3026fa4801c0806d310007bc800208d4c00058075990020a1331040048024ad4006e08063e9019bb0827a0801e0b0abd2c800c08001252f3064800803b9b40024080aa470016548006080015d0344e0803008098f90004408010089992500006080260812a510000c4806c,
  0x8002a1080032b005b8100380282d0005a08319af0002e480169e337000f03c9c30001a0801e490830ec804608003a9032fd0802c080078d287ea8804e13fe5c000a08001d300e538806e0800e3b087eec801208028f7004ac8808e08001c9027984804408d869b00004480e208024bb0ef8208042080000b1aeb548246052d1005940404e8000258d584002401d21c000c0800fb3001edc8078b28a54003c6021740018080077334fc7c801c081d80f0000cc80200ef8040012aed970000a08009ef006f9c804408000e32baf0c801801d4bc006a0df2f000260800955005dbc802e08004c1102378806e01d4ec0010080008908001330b72dd00da05b7d800100832d010000a8801208005272726ac81740695ac001a0ef03803f408002238d7fb08026107a5c00220800db71384808018234a500038080050b4874e080f008000e9158c00800408035dd027e58800202588c0030,
  0x8009eb00e118800695becc005406b15400665ecab8001e0800e57021b4c803601f650009208155930004c483ae0803f5f00a21081f208001c1008da48028409df400087df77400340221dc00a25277000002082042900019c80f077e7fc00100f56f400482e66bc004203619800423af1640012068ac0002a15f474004a080002f063db88034080014b080028d066f3100540802303029628801e0845c7f00014480c2086fa97000038802e080101f399bdc800e02e2b0008e080229f0a9d948078080020b018b64805a0803eb9000ff0801808021f112b9a0804e0800bb70216b4804801a94c003809876430000148112080017b455ee0811c39434802320fea2400c8080059305c2c4803a12ccc000f00806869000de0802008931b70000a08022081b1f30002ac817c08004b116256c803008010a305836c806c02c7f4003c02cc54004e0801ef7000cb8804c,
  0x801e2f012c24800e08001250140e0860008026dd004fa08006058b8c004c0800e090e6eec8008080011b02f414800a080028108003b9026d49001e214dc4001e0810c67000720803c0806d39000648803c0810097000bd0800c08257690000788014a6225000220805f5d000e6480680b7dcdb000004802a08009d9001888802808011e7251b38827608001b70498548108080010f00f81c80aa0800a670056d8804c021cf0000806e240000a080e40100759c801e0568500014087f9b5000058804604d67c0078080102b103af4801a0b2e88004224f3ec004e2f1398016c038ee00390156d8000900800295008a6080201216a000160800095061884807a07930000061983f4001c5bfac4007a080046919a07880540808ca7000ce080120800517003a04803408000c1053d2480800800c11309cdc81984c00cc0102080cf370005e08004a46f58002602380c00122227580028,
  0x8007730311b4824c08a47d300005c81240536c400180221940006080020b5f22d8803016f1b800d8080017508001e7010fc901a408000c7080010f1b0b41018614f91c0018080076100d3ec802436ae3c000e0800407009da0803408001b1062a488020aa360800245d43d001260808d5f005ad48016083a9e500004880080803dc1000968801e315034002e16eb100126083abd70002ac8008080b7ef00701c80360800737005b4880120bdacd70000048012080ff0d000280836008017e919414081d208693cb00003c8066057150006202e414009424ccfc01e2080018d0604a0804808004a3a049f0802409eb82d00000880dc0811255000ed0802c111fc8002a8c10ac00460824ffd000df8801e039aec0036083190900075080481f2de000a80cdbf0000c058818013a08a874010008002f90bcfac800208002bd8051c08024080058f052a48804603b85c00020800e750021988076,
  0x94cc7c030c663aac01d20800595003ed0812608000e9047304802408231af000834801e08072a300e2e0800e032e64003630c21800045543100044080033d006ba8801608005cf0046ec8002080d16b0008a8803601c79c005a08a29a3000058801e080be2500019c801e443b4000240e7f88001008634d3000258802608069a30019ac802e0801db30352b080120968d8100000c803c4256ac00f042c3fc00740814167000ff480b808a9be500008481e214721800d808000d30115588112a29dbc013a04d510009a041e2c027e08007eb11f9e0803a774204003e080564d019e10801c080195103f8588014080051b00a51080be0801ddb0052d4802a08001070b0400806808023d5004c1080240800a9702e4c880720802309001e7c81480802da9006ce480080802a89002fe4800c08006172f80548034085b4dd0000548036080071f0ff5e880c2085a26f0000f480340dca7c002616b8c000c6,
  0x2d679802e4080004f085fc0816008044090055808140372e0000660801ebb063e2c80400802cb70482f480145873440036080016108002ab0277a1007e08000d308004d501e7ad00a61ee5c8003811cfd8000a08026dd0dbdbc8012080644f0107d0801409dbc8006a0800067080028d036d1500ba0800d7923154080360277bc015c17b944012c0803bff029ebc800c080050315927c8056080002508000c1079181007c08017bf024258802c0800623002bd08034080074f0741a8804e02d54c00d408060bb010b4480040800ef900129c802c11c3cc04d20800089080013d0d5a81003008029870005a0801e08019b11c1d6c802c0803d7500183480ba02fb48009a080b81900014480260806c770003c8802a080f4090001c4801c0800dbd00e0dc80260802441000640807603d6ec00020809bdd005690808a0802ddf000d5480de08006cd051e0083881152300006ae1f14000c08000b30800481069a2d00840bf574000805dc4c00100819d590004d48074,
  0x800c890017e881700801e0701dd8884b40800a8b0908a0801e01faac00560805671009ab880060803edb008684805a0809a1b001448806c08002dd007360804e08001cd01606c80960805107007558803a080006b098fdc80860802c410005d8801c08016bd015720808095aee001ce38318c002208016451620008026055ccc003a080001318a740803624b2bc000807cb34001c080154116dab480c612bd0000660814b33000744807a08047350010c0809408403ab000528816a0b5d8404de08898db0000d8805a63ff84002408001010d293c8008ccf9740024057fec00281d43e4003e70a878000a03708c003016334400560804555004a98802e0805fd50029f4807a4eedb800600802777000ec8809c02fb000042080015106f4dc804031e8ac001e0803c89025740802408002ab0fee98813a0fb9a401fc08d4e8d00002480121a1be8005008242e10000c880a0,
  0x80006508003b302fdcd0024b9baac000808034550026ec80061efd6000060c8d04003abe94a0001a0804efb00ad9c81aa1665b8012a08e4a2d000054824e081091b001be8801c0400b0003c080af7500016880200c603800a008001399fb14881140800c0b31419080200849c8d0000508124080108505c688801208016af0d71cc802620cc480018083d3cd00008880065de3fc00d60800e4b0023d080420801ae3006ffc8002080059373cfa8800a082e4dd0004ec800e07cac8004208053150047548046148ae80018da0358008608004b106b62c85a084723400480821605000a6480287ac31c005a87f9d8005c04a0e0001208395b30000dc806608002f9080045d00b0f1001c0800281080031d008ef9008a04371c007e2c4558006822cd9800d6080fe2700303c809c02dbc4016808001b100a8b4802c0887e4000a09fc397000018803e05f0fc001001aacc005a,
  0xc7a6900168345f40004e08000f1080031d0592ad00700814dc7000f548030062d6c0012080025100e4c0803602562c001a942820000c04bc68005a0b6b64002a08002e7033380801c0804a890071b8803c100001f0a8ff080660800c410a4184804e0804723003648802a0fa854001eb8e588003603162c001808001eb0093fc810e05bce0000c0801529056c88801208ba3f700006c800608006fd008c8884ee08038050636dc80de034b40009c1ef7b800220800ffb028a34802a08008bf001c50804e08014b701284c800c02c3f400d803636c007a0884480300091b6800840801af30099d080240737d80010021438003674088c000c21bc7c00202622ec00460804d29000498802a01c1dc00aa08046330089b08018080154907958080161218e400a261587000387f1c6000283306900282037c4402c4,
  0xb20dc027c0800f4d01858c82280e55ec00040810f330028a480260800de50107f0800c21a708013e207afc024c080097100260c809a08002650068d08032086c39b00007c802408003550ea1b48016080bbdb003618800605550c0048080007108001150236050054074ab4005a2d9780001a08007cf17fe94808a0717f8004008028df007a8880120800a6f014334801e0807a1500697880c2080006d24b8e48004080319f00f5ac800e08055670109d0800a0804d3300044481ce1722000242046fac000a16b858004202775c00020805a7f00eba0800c02cab800940203a000860a17dc01a4039ab403f0bde0240016323dc0006e0800985001dbc801e080a2f7000328805408017bf02248080280fe130001a4d20dc001c085cbd300006c801a080009d080011502a07100100bd450002408159cb000528803c08000ad0800191075b71005a20b944008a0801d69016fc880ec,
  0xd7f2e80016080010159ac24803c08064f70002ac81d40ff86400de7e31e0003c083311b00013880a4036da0002a067bc4009004db4c001e0a0ffcf000010802408000c108000df3f5f99005a0811bc900358480660832a6d000878803abb0a94003e08004c101b658800629fe04002429632c0028080013d00e1848008aa941c004208000b508002ab02a7410006080ebdf0009948004080bbb1008ff480aa17b8280022356d240050080a09900aa2c803498ad74008608002690a498080fc16c7180322080002f05d93c807e080017f040d888074482960001c026dd800b00879fe700005883ee08005ab01deec80180800c9175a9bc800e4f1ea0001208043a9006eb480180800b1b00b954802e08009d9004470803208008e1006b44804003476400720802f2705c928805a080296f004be4800601e288001208007c900b2ec806c080016783ab94800803725c007c080040f00c354808c,
  0x7efe4001e08005bf0831608002a4203c0028b3ce5c00120800dfd00148880445b85600058233af0024628000035bc41c80aa35075002ac5d866802560b00340156088ffd70000608036080026908002e300786d001408087f7001de480240801fd30107448028100001f834624806e0946a8000608034af00157c800401cd9400680f28fc009c032e84002808007db09c09c803804ba6400640804b85003ffc801e08b05d50000788020a6b338001c08000df026ac080da08008510037ac8034080222103429c81e00801c8d04c644800c08011d1013be480240312e40014087e5110000d4800c08f674004808032e90065ec801c092980b00003c802a143988000242dc3400908d48f400161c69980048080094d55c818869008006831cba9880740805d4f0029c080060800fa10045f4807225207000060805707001e448006080179b01de4880040801f4b0050108044,
  0x800e75006854803408a8dc00120df050006202a8140156487ee000d2cc1ccc0016080008b527bb08006080016f409584800e01d3180058083dec10000d880d219f5540024d651a40092081cf8d00135881a8080135d082ab8808442b67000b404ec7800bc0809c49002e3081300802d9d00d650811a0800d1f034704801ec167a0004e0800dff041634800803cd0c00be08006792978b88012a519bc0098080154300f24480a80787840042080341b001250801008e350003008035710008d0805c0800709a426a880040d54b0004a097b64000408812e7000174820008076df016c048198080026989e7a48186080025908002ef0180f903b4080001d080017531d351000420476800ea080004f08000b50d239d00361a9b980002c8ddac0042254e00000a781a04003c14b2fc0050056be4015408298d5000bf480140802aeb00b2fc800c0807b1700cf7c8028,
  0x82ba5d000224801c02bdf40018040ddc002c08012c1028bbc80487b703c001e0867a2d00002880127b4afc005a1705f00004080035b024708803e28981400120800ae5375a4880240266000064080044f006618800e0805f33007934802808026cb0260c48008cb8d74001c0880a0b0000248048080064721087c804a08012410b7ee0826a08082f100ffac800601cd800040080003b080010105ee0105f011dce00006cb2804002e0804d6500952880900800859001ff8807808021410055f88036093dd8500000c802a080061faaf9b880ae01fd6400241fc3bc007417bde4000c0808a77006adc80b2080055701a9a080080803551002870800c10eb680064080028109e610805a08006530e09ac805c2c96bc00100f360c000c08558a900012c80c209f70db0000088018b08a98003c080007108001371729a1000c080da29004088809a080210d0309fc804a0805d130041c0804c080015b0767b88026,
  0x50be40088c4a8bc001e027b8800e03099f800be08009ad003ef4802403144c004a0803367014c00802e08d56a7000054800e29d9b8002e0fe2d400a2080378d04e6d8803c1800005ba3ab0805c080321704311880ba080bb3d00af1c80d6080069d005f88804e3eee3c00e4080485b013a7c8050c38f5400040800095080011b023f0500481224b40008d62764001e0805fbd003170803041cad0003c08006ad067a9880486c786804060800a930474fc806c1c2b0402ca0800ac1041d9080500803c530249b0806008000d329d0b080c607bfdc00060800617097f8880065420cc001e02ebd0000c08004a3053108802a080da9f0032248082080286103c360809215f734005a0816a230006b880165896ec009208060cd0146a8801ebab17c000c083e6530000dc8076080004908000c1d43359002a0f407400fe0354380024082d5e7000460801c052e48004a,
  0x82b81f0000c48012c06fa000640653b8003e5df0a4006402a834001a081ff0d0006e080520894d050000248020040da400280f357c005a0723d8006804118801f008193030007c8829c5cd430004808001bb0a138080120800065042064800a29464800e40800053080006706798100c60825b9b00081c82820744f0007a0819e9100016c800623bc10005e20c5a4005c080554005a201e6800180800c31335b48803c1a4d600028075390001ea1c9f4003c30cfe4001a8fb1f80054080075758f3c0809a0c555c000c06012c000e10a8280010080eabb001db880f001c998006808002ef00668882265b7574002003050c0018081d8e700070c8178034cec00c210bfc801620821e2f0002ec81c85228cc01c80704a400223d2870001208007eb12b64c800c2cb8240008,
  0x873a7700010880ce0bcbc400e41a308400e808026350a46dc806cab132c00c20802e3305054880100800e6b0148c880600dd5f8002c97b47000ca152f34012e208f4003b80b313000120806593000504801a09ceb27000008800c899720005817d030001e08005c912eb2c8036091c791000018803e080083f27b264801c0809bb70041048042c7677000140312e801000800161080074500be990026080076138a01c8010080051100d2fc8068080675101277c8150080004f080008b1e4d0d00040800a67002a0c807a043610005e0800233010efc82c66fe7c8038809b1a8004e02b5fc009e0671e000540e1748013c0801d4103ac80813801c6b00080378a30006a0800d0f0052ec801a05eda80030022ac8000408002a1080044f01782100140800be90f1e38801e08002ef22550c801c08004cd00c9cc803607327800140cd5b0006c179938002a,
  0x69a888000a080028d006b648090c119f4007e0801693000f48804204716c02d209f0200058080040734887080180b4840003213fd8c000a0e66e8003c08004d5007770801408001c9455048808a1f1f9c000a081981f00150080120801115022e84800c0802b550029dc806e0802e3f0006c88114ab2e40049823fa10000a1454040042080262900115880aa08028610c9af480a8043004007c081e22f000264807a080127127b67880900800edb001258802808005a700646880420edfcc007408000c112e864803c0805e210003348070080011b03063c805a08003cb028f8080480803e0501971080746fa6a8009a08002e730c93c801a08012bf1730e08012026dbc0028a12be400360800067080006b079bc10012158fc40018080019115a85480744baa140028c959dc000c080024b0b68a48044064f3c00401f4f040038d573ac008408003011efaf48052,
  0xb23f9400d035573400fc080336700ea0c80900801eef00108c803608000c50d2930801a09292bd00002c804607ecf0002a0801b83030f0c805a080b38000e027d34008a08039a103e668811a0802afb00470c80a00840e710002348012080052705dd8080300800167901320800c497f88006c08024cb00069080660801bd7004b0c80564bc44800ac04c0e0000e083e60f0000a480d80d0c3c003c0800db704ed7c80821449480356081f6b50000948180080810d00048482940804531008efc8018080007108001fd03a70d005808136f900012c803607ea08001e68384400240800a85021264803e0817d4900126880420800b511de70c800a11c8e00024594618004e337e24002078572c002808173f3001164800e0325700060080a4690020f0802e2d23dc006608001b1068b38803e0c745405220800bb9002548805a0800b8d002b248004347e2c0026132c200054,
  0x8016a90170ac8026038db800480809e950001b8800a080099b0304bc803c085dbe100012c80540801d4b01e42c803208cb6a70000208010080010f1c32c0808a0af3bc001a03aa08004c08000253f58e082420807a5900236c804c092e2c00380825cd9000064802a08041ab00338080e4088aa4b00002880f04f508802160800e2f0e40c481da1a762801a40814c11002c50804603c8c400ae0807d8f0021a8800808c64f90000288022081b08b000b1c801808708ad0000e480660800493248e98802a0803a51016f14801202df00009003fba000260802905000d3c817a2c7c200052060abc0006080d3750008108006080283d02eb848008080023300e804803a0804f75004ce0803008000d3030f00801a058f9c000a0800b150040688030090a9b700001880060801a030acdac80360800b8902af60804e080bc33000f3c80fe0bfbe8027a0af85401a6080213500e8a8805a08020630804bc801e2ec2280072,
  0x37f98004e080563900575481c408025010353ec80a0080187100386483ce01b0e8009c080098507aa708058085f7890000608024a6ee58001a98c2ac001008001cf08002f5007b0d00122faae0002471d6d8000ec7b70c000c082bdd700097480040800f67001ddc801a08017bf13dc38806608009236d922c805808004e101287c819e08001b11557f081e808001671186a08046b1a194000c08009715309348026080021d0484f080060828bfd0007dc80520800d872de4c08032082cd1d00026c80160804229006690809c08092f30001f8801ed65c24000208034630022888070a6ac280044080023b007210801e1a6cec007694912802780800e210011a8805a08377770000dc808a5713700004080042503fca8806e080560f0005bc80947c3bfc02ca3597f0033c4e92b8000256fdd4005e09356b5000018800608003cb162294801493fdf4001208398e70001c0800cc165b8006a,
  0x6c1f9800549430b0000cc36c48008408001af008d30807e30000039b3aa4803808079d5000ca480720812ed7003b0080a0080246b080c40809810000650f97908442096d5c00140802f7d013a2480585700b4001470dccc006a0d3a58002c719b6001c608c124007a08008830549a081c208002ef018034803c0861bcb000044804e080de77000188800c0804e0b0003508010026250004830a800009c08047fb004938802407098000e00646c000c41d2db8021c080026508002770453010060081ed310012c0801e08000a308000fb230425003c08017410091148062536f1800c0080789700705881187d20f800840803d91000c90809e22e46c0046080332f000f78805408011ef0dbd20801e086e440032080038b2261008376080018d08001a500fb7d000e5193380040096d7d30000188020b23798000c0b8fa0002a08003ad3d3264801208012fd4127188066080147121a4b4800a,
  0x84eed00010080a93100063080546dbcd8006c08001e7014730803c8e7178000c0561c0005a080016115764480240f54540060080443f0009fc8054724af4002a879c18002a36086400b6197528002408000b3014500801208002c5a12fcc80520800269069e888066081bfef00011480a8158664003608068b10003f080300800829015b70804e029874007a03eb40004208120a900255480a609d3b0005a0864381000204801208082fd00b5c8810e5bfb24002a080009508000ad01aaa9000e082335f0000ac800a0800b8d019248801e080103901a9f480b42f762400380800d3f5ea82480044d0b8c000608003ad3de6f08090080002b0800071bde311000203785c005e06399000860807b190067e4839a593670011008006c505a1d0801608002a508005d100bfad00ae08006a1c5dd08807a0b61d4008aa5ba80000c44ff9800180801f0d0e3038813642369c005a,
  0x9270800840839289000050802a080142f0b3d4c80583621e400260800649004e8080061c80d4006084740c004e04cad80160080139f1180c88066080214f0011f4811408007bb0c96cc80206694b400727f144000360d3dd40016080018507dc58800e296d2c00100ab0cc005c0cf2d40274080010f02358c80840801727289d6481e244ff0001c8325e10001c3062e8001e08079b1006354801a0804ac300faa8801c08b7aab000030807e0802f57005ebc803608000c101dc8880260800a2100346c801e08006fd20d460815c08000ad0978e8802a080015d01438480c63cada8002e02166c0018080202d0267e48144081fef70000848026080703300b1f88004919f20006c0812dcd002718801a31daec0046d81728005c02a350002808002ef13ec00809008027e302e920812c0800641007b18817001d81800d20cb93c031208002770800653006fa101f8,
  0x801e25000ccc807208027b30030008036080055701b36c803c0802e0d00d56c8024080ad5f00be2c8020044084002a04bc40006001a780004808bd9f500005080464a5074011a01a5b0006c080009710fba8826408010e7002730851601a604002c0800f9564241c801008030fd001fd48012080016108001df01db39004408061c9027c4080120800e1700974c807e08e79bf0000208006080283f08140c801c2bed5c002c3abfd400060800f6b0b4bc8800601c3e400120d490800520802a8b0068ac800e08f8a8008e065964003207794800123a30c4000c0803ad5047fcc804e0804dc9020330800a04f2fc002408033c10008f480081ce484000c08002a5012ca4802854d05c002609fda7300001080a038a4b003f208132f7000d94800a080006b080066502182900380800f4f020a288018066e48005a58bcbc00700628140108141b4c01143d79f4004a,
  0x80011922fd7080360a06ea500000c811c08035e700cf2c80a6080041908826083de08001a503ad6481e20a622001620800ed101a83c80181d566c002e033510002408002dd0750a8800e0858613000034803636eb00001e05d65c009c02098c0120080036d150364802e134c100006080102b08739c801e0f04980024080006d0922208090080045d00dbc080121189140096080a2790012308002080064900fcd4808a08021970045288046081ab6f00015c804e08004810e7630802695e22c0070080809500e754813a0800bfb009c708006080011b00f4c4801c194b4400481ff5cc007208008ef385db88212074bcc04500801741000ca4807e0802159006ef88012086a30300007c800a080078ba1bb6080240803703000948803243226c005a08000ad038300802a09883c0030606064008e08003b3b3295080360292a4004e0802f7502e1b8801ad93ea400280800a4927daf48060,
  0x803373004c74805008012b30017e4805abecb3800280800eb705a4688060c85e4800aa8eb74c00d608030a3067a88812208043570399ec81063e0148004e0877b0900006c80a40830d570002848006c648e8000413e90000028d8ec400600800a8500f7e4800a5ed50800368651f4005a09bc41f000018805008043a9010b38808a09f26c0030080dbf700010483180ef26403783aa87c003a4a80200036080025103657c8030b1d794003c05d78c00140800dd300170c801c24117c004808000ad036dbc807208010af31f0c8801aac2c7c003608078a10169e8816e0803c1f00350c80520807f390136f880140801271060a00809c1b6a7800280800b29007ba8800c3d48200062081802b0004f480180801003002f7480e86bb95c00120804a7d0003d880140800107016a5080880800a97101640803c0fae78002a0800035080031d101bd5004a0467200028,
  0x55aac006e6668b0001c0203e80020080006d08000bf062499001e24a54c002e0bb260000ca5c408000808050350002f8800c562220003008000ad1688c0801208958400660c4e500084a95db800420800985dbd6dc800608001611ad598804c0801a7b000960833602e80c003c04f65c00260807bfd000d7080cc0807aa5000ff88072104ccc000c080051b03733480222a40c8000604ad6c000208112f90008f8804c084c8070002708018080103f007140801a1350f40006080015b08002f902a6810036080014b45913c800a080002508000a36468010020084a297000140800a080cf070001a4800c08117ef004aac809e0ae128003c0ce860003666f59c001e690fe8003616a714008802de040134024f6400e40814f950036c4802a080b92f001e88803add967c01b8093544001202861003a603444c0024080033b013c448078,
  0x67cb00086082ac7d00009480060839ca900009880c40803cf7000a5080e607a9cc01ea08007db053610807202d6b4006008757450000b480e40842a690003b481223b4a6003900809de7008fc0813e0801b9d000b0c803c01ac54000a03604800425603dc00260805cbd000608801c08005810800679005eb1004a3655f4001e080152b000c20801c080908500b028803208002f5051974801c02fc4c002601b2c0009c0800f950768e8806a02c5ec00300801807002f04802401caf40012080bac1000408806c08023b1016350801204434c0072255e58000c080061f04a4f0806e0a8d3c0028080742d00249c803c080016102d2f4846808083ff002de480660e103003e40801d7b0a62488026040e44000c080059301e104801c08a667500002480ea080010d02bc08801208005c968705480140801e2b007544800a02d348000e0fa24c00b4027094005a16db60000a,
  0x36252000189263d00036086063b00027c8002080041b0c17c0804c336dc8004e0800a3d0016a480b608028bb0c5260825c01ca8800e0d7a4780144080475d0219a0815003460003520813fff0008dc80060806c050002708068080274d0dfd80801608001cf0210fc80200853e31000124800a08026590c5a00800c100001365eae8802408011a50014a0801e0805f350004ec801208003b9048fc08002080045d00402480662197300010089a74700003080906322b0009e3d35ec0066080106922022880460800a7b25e5dc80480801d5d010b5480245b631400a20800551011b8082cc080059300e54880ba08010b100387480ba7bca00024608003f505b12c803a856b000030080033d00ada0801a0248bc012008007732a8aa4803408000e503a04480600805347000dd480480802c2f00b5748060081666d0000cc805a080470501530080425212d400140801223001fac80044c0a640020086a27300008c805e,
  0x80321701243880024bcf9400167b65e80002080b82100ad3c80600801931022484807208001af07ecd0801c08008cb954a6880440800773276af0802808001f307bfc08072080db25002a54813a0a39e8002e08013d500153c802608014e30020c0835e5fc1e4006808162a90000f4800602a77800040800199385ce0801a05532400720802a7304ee7880a608026ef07938c802c16c0940036081133b00305882406da578021c0802683000a40800a082f8a30007d4800c082cce30000b4803694d2f8005001a678001c0801025045030800821ee40000a5123040012c9c2b8005a0816e05000dec80cc0800fa3008cac80200818e830000ac80882c5fec006e39b93004a46bfa28006a080ecc30046d480140f0c2c00040418ec0014024dfc002e08045530027c08012021edc00507f47a4000c0800be10066ec8036081bfd9000bd880040552f00048,
  0x80014b08004bd0183d90012080074f0142bc810208011f50046b08050c0581000ca01bd14000803eac4002e08047e1002010815e02afc4004e41f678002a05720c0064080034700af74802608000ef245350800a0e40b4002a0800fa7007f3880080800eb70030388268080b053000df880840800595003a20802c089e015000038859a01b344000408a9e3b0000248062080128f02294880820801f0f0e112c800c08403bd0002c4809208011d7018fc8800a080276b00ef34803c0811bf1001cbc80140812c2f0015348004080889300024c806c2300dc001808003a1009264804208002a12dc6c0804418bb48004208002f501538c801e08072e300bc788006b20214001c06ed9c0038ac6ae4008820000076a89fc81b008026270017dc80381b8b0c0064080003b2ececc800e08075b9000e00805a0809941001574812c08002dd01c274819008009c730138c826c08156f5002c5480060980f4d000010800a035c34005a,
  0x80161500ac5480360ed950006a0801867000cb48018080033d04ebdc804a080005902976880102ac8b8018816b4a803d604ab5c00260800e9500bd10803a1287e40060080bf5d0004a4801e0803b030009c08032024d7c009608005b30200f0815c0807e7900788881980825d93000848813608173b1000a8c80bc082c6030001fc803c08196d50012ec8010215fdc0018080010108005270158f5001a4798b8004680d68400060a0f50000c3979c800120807577000294800e3c0908001c0a6bc0000c2fdf48019a0434fc01ae081f4c9000d3880c8099808002e0911c4300003c80080825cb70010dc801008001f7060d44805a18e8380014081982b0007a080423e0d14000a0835ebb00007880080b439a90000088016080c1cd0003848072081073f001c3880e0080636700f29885c2080bf0b00027c802601b008001e080373f0040c4800a080006b080089b0306d90002080215b000b448046,
  0x11100c0012061c68001ec6d53c00249a1c0400085e4a740094b1213c000e08035b70128308022080207d00f26480de06c1b002a603bfac01e0080e42b00039c80020817357000aa0802808007610020d080268f3fd40078dbe374007208167690010d0800a082729900015c803830935c00f60fde4002620f62c400fe08006d9034700800a791874005c0843abf000514800a08025e1028aa080e008000170bcce0808a0826a8f00005c80340808699002cf480300800355520644804205f40000480810f0d0000f0810810f1a0009c08004cd073c0882d008000bf080020b04f8a90012080243d000ccc80380a10fc004208bb50001208005a701501c80480800bb700268480660a2e500088080007102046083925e64bc00760800985003cf0803c080501b010ba8800c2a78c0002023720000600806b05000640801808015b5004610802208142bb0007148038,
  0x8077d500082c80100d562400260800623791c008006080110b002a64801008008f5001a04806c064b6c002acc8d78003c0800ac1002c10807a35365401600801c810097bc819a223a98009a08082f1000c0c80180802ba50c9eac804e053c280002080201d001ce480fc0478b40024080588d001c3480e8068874016a08030a30013a0810e0802bbd02cf448166080013730d0388006021a1400660800e27006ae08020024be00016021054000805612c00d20805b01001d80815423b7b8001a08016750080148006d5c51800586727c80012084709b0001a480722da9e0029c0800f17001c88816e0801fbb00223c8006081170d000740802e14c6ac001208382e500054080020800509093404800409afd1700000c800629f65800aa08042830076ac814e0802273014e6882ea0308540028080014b044cdc8014080410b00058c800414c37c003c7390140060,
  0xc061c00160800ae717770880123a200c00660803fcd0017e8803604f7ac004408006f100f754800a082c753000180807e2a830400368451d800660808db50008dc80600803cc7010af4803c0801de102bf5c802a02d6c0004e08031450606e4800e166fa8000aacd1b4001a08014710026c0803001cbe00114157fd800a00805999008118801a080038b01d3e482a608011470082a880280800b6500d0088036080dbcb0003b4804866fd2c00c208029e900323880040887ff100006080420867235000144803e0808eb1002da0806408000430800329141f19013a0800a1f0e407c82700814b4b00010c800a27c1b00018080010d0107408012080007102b05c801e02c6a0002a4418dc000808000611b04f480b808009f5003d5c80060800655038400801209310fb000024815e08019810360e080ea06ade40012080074524c68880302432d800b80800407185e088398080003b08001fd0896a900a0080139d0a9098803e,
  0x8031ff0089e880440800f0b005200808a080378d0306ec801807f21c000a08996fd00004880a83b6838006608000fb08001750127750006078780003c05f118006e08039fb05d14c814808011ab00768c810408d32c00520808a850002d0800e01e994008a16714000100800fb306b5208056db9f94004c0804d2f0122dc801e08000df0da52080360cd3740014080042d00e744808abf93f800340806f7d00039080ce080046332305c852c0800a2100e9f4800e0810c69004d008034077ad80008bfd90800640800f4f2f55c0806e080010d22e53c804c080e1bb0003e480300ce034006e08118c90005b0800607cdcc00520804937006ea0802a0804ad50011ac809c0800259161184801401bc4400240808d0b0013f48078066dfc00100804a4100146480a405d5240022080009d08001fd019d2900600fa248001e08a1a401ac089c91300005c854c01f80400420802807002b7881da,
  0x61b1cc007008003550637bc80e008aedf700001c800a08be5ad000048814a0a275f300000c8002080003d4d800080187f4110000a08007790045b4802c0bd08c00880802485057984800e0825dcf00044880160800b3f002094803212e3c800900800581571378832e08014a1006084808608007730657e0800659c54c00521292100012638034014076d6ec03d0080035f0068048068038014007c01dd5400802fcd44001c069b9400140808f3f000f2c805405762c007029b2fc0006076e30005a080894d002e2c801e08013c30cbe80801408001a539a918805404d3900046171aa4002c72d21c003608001510a5b2080ca08021410040bc80ba3c47b8006e7a6444021683fc9000580523e0005c080529d002228800408008dd0134a0807a0800d2103fd5480640801981033fcc807207ee4004b608001af01b15c8116083841f0006088010,
  0x8004ff0219f0800e0a7fec01ec0800eef0d562c81020800da3001508806c081bb2d0002808040080024115fc00803008139db001020801208000b503663c80260802e3300eb30801808000170f83008034132a9800cc0801e2f000900807a0801d991453fc84080f23d4004e08318eb00082082764df8dc006c08dc140028080016100d4f48018080028d7814c4803c05fd540012089580001808002a1036b70806c0e78b8007e080028701457480ae08018df001f20804e05e0ec00fe085fb970002988010080158300106880260c0adc000a08004d54e481880180360a800240800137080015d084631001eb726dc002a08000f13ac500802c030fc8003a08003a93c3c54800808002e3017ad4804009cac9300000c8018a6a094004a14c2a0033a0398c40092a9b908004608069a300561c801208007c9006ee880020800db703d39480720814add000590805e08ee30d00005481980800ceb006a2c823c,
  0x3d39c004602e2c0002c08039eb000518804e0800a1f0aeadc8300080d8fb0020bc80220822a53000408855a86e1b4001c06dcbc00084c589c006c10a2c4001605f5c8006c080207701cdd0807a35a05c001c0800a6fbdc4a480b008000433e35c4804c0801b4104c0a48008079744001808000a7150124801c0800a8b09df44807a1000011b89760801c0800b93685a888020029a58001c08365590000f080180801ce1006240802401a0b800720800527144c3c80420800115011850800c0801b73002e38802601f32401120893f4d0000a881aa08c841700003c804a08010af297260800608583fd0001f4805808053ef01d01c803677c4d80258080246b00e5c884861c81440084080295d01509c801408002518a14ec801c21a9440014080d643001bbc8012080008b07a5d8801808021f1001118800c4d5cc000300a0b20002808011811b67b080266317e40012080d4a50002e08028,
  0x80c2890009248008080055ddd4ed48060a2caf4003a40ee280038047ed80048100002f29682880121fc9ac002a13a380008acc7e7400a008011e707c49481b815b3bc028e080d565001520801617535c00080801da7001474801c082642f000ec4802608005290510a0800608020b901d02c803608006cd00360880dc084b3b900003080380800853195ec0805810bab0001e0801bc51917cc800c09570c003c08e86c00680801979029fd4804c1aa8dc040e0800071801e4082d00801dc5036ea0800618330c000c35c67c00020808351000c3880600805a4d000b9880d808006bb00d9e880545696200060246b6000c408000a303cd98810808000fb011a18807408039950046a080460745a400781000047498a2c800208050830076608028080032b011250801a04bafc001004a184006208012b3029858804203e3e4009a0800277239b808008080368b000d7080d2,
  0x80210d004f708016080349100cf9c80123581400026080007f08000e514ae9d00162c2998006e050a44002a08810f700009886cc05858000e4080195b15d058800a08044ad002ed480060801039003348800609424dd00000c80560ab860000c37a6d8000a08005fb00aaf48066080189b01120880140897d71000040801c08035ef000e588006080021d0702fc80600800b8d00efdc806808024fb0228dc80520807be90039a8803001f818002a080bef300065480205de1f4007e6e576802aa04acf40012035fa00066080750701a2d4808a080008308000df457801000c08008c300dbd8800eb4b1dc00600800c252e8fec80520a8798029a167244019239ce70010e080022305148c804e080013d16e468802c193d00002a08003e500f404803a080161b00229880620800821001c348012263830000a6b2d34000e2f3f60003a0be974008c6511fc03340805a01000ce48078,
  0x8d5865000030805a7f9bb4001408002e7080040700d365002e0800d69004848801a0800e4b5d796c8028080097103509480388bba64001c01de7400500801e0701b3bc81da7779580078b50da801928a5e8400640850945000234805008096e50036a48046082530001422d338004608018b303a98c800e01d8a00022080005308001bb07446d00e40800241132e6483ec0801b3100677c80240780dc0022a88cd0003cd632480054080006508002770aa8b100560800b9b07f1a4801c080051701f58480020803121002a2880220c96540032309f4000100800a7f028b608018080610f0008d08038080eeab000680806048f9400250315960016a04b16c0036080013d11b1e0804604b144002a0ec400003608004433adea4803608080ad000288807e08024b500a4ac805002e54c006a0800059164a188002080016718922c801e0801d75000ba8806a01f79400480800137013fec8002,
  0xd2123c02b80803445004ac480083457b4006608009c7020710803c03e468003c0319c0003a08192b30003b48054311004006e08005cf4b97d8804c0802be7000b7080660808ebd00ea9c80260803299000bd8803405faf0008608007790800869001ebd02808650d400140dd1d40072d88108005a59da3c00a2180001f0cbde082be02573c002a5a21b0002208015832cb5e4801a080030102ecb880e276e6fc016a7ab7c0013c179a48000629b26c004e080052f06dfe080021fabcc000a125ad8008a08004eb008c1c801a022dc0005408021d7005a98805206d28400121685d0003c2d0d680006dd8ddc00482c282401ce0701a000320800e6b02c0d48030080352d0020e48228080cbb30048c481aa0c8e4800b8080085d006ac8803c08001370d66b080200813a2d0002b08076081b2d5000114803008001750d4094802a,
  0x64afc003a08016192abe8080c808001990800283069051000a0801ca508d39c80cc05a204004e080161500220880140578800034080152b1308188026080c3b5000a2480160801fa511dea080e4b6a7c804700877d8b00005884d4080933b000df080464effcc000e08009235e5368802808012233011b8802412e790000608031f7065e8c806eb454880004080387d0004e0800805cb90001e07e7b4000c3815fc0018027bbc00780953ec0016080031d265c5080023bd4c4000a0802851033fa880240805e57000510805c0808bd90005c8807c08000b33215a080180f7950005c100001108000a75b50b900543689f0002808019150856808012080aefd00042c814a08069c500091880300800e6b0640c881a61497bc0474087233d000034802e9dbbb8004a0805e2b00d42c800c087b44002e08002e3852ff080260805ffb00eb3480160800ddb1e0078804a080012500d6b4801c999ec40048,
  0x8004e1080050300adc5006008083d50162b4800e08000fb58e3e88076080004708000e303f69d011008446050004f483ea08005bf00bb4880400803b5303b0588018476898001202c6640002082a119000220804e0800ef903a03480040876c9f00005480ba0800e8f00250881ca1722c4005208002cf080033502c3d1019e0ec21400500a14a40060023dac0048081b4d9000344802e4a9268001408027c100cce080106a0140006c08000ad063dc880620f5adc0072080136d001240807e0817423000b2c8070372f0c017a0801c8d0040b0803e081ebe7000fac804603b47800aa080425b00aa54864608000e9400ff8801a0c4c2400181c7b8400907c264c000601d19800520801d7101406480da1f4920000c08008052f898880220800c0b0055d4800e0248c80004080e9150064e0800c080722f0130088078549588003024f9a800140800409008a1080240801dc5041d6880100809da50041b880da,
  0x83b2670001cc80780831ec10005b4803a027300025a08006fb1f9fb4808a080060d011c08807c080039700f84080a80800905009c9080020f982400420801af3016b588034080085d012c00800e5e34fc0058080003b10e06c80260815dfd0002f88022081cfb5000da4800ec8bf5800780801c5500740882d40859fa700003081380eb680007208009890382ec803c459aec000e0599c8002a02d19c00cc080051b00d97c80d2226d18000ab966dc001a247a30007e02e2ac000c0cb0fe30000048048081da67001954808801ac34005a080155f05476880bc08257b90001308156050104024c0902bc000a080629f0013088006080079f00adf4803c0a7267d00000c801e085d28001e08658c006e3798e000586c08d0004e0848c2500021c819a027a6000122bf6fc01123985f800c8080d727001fd881320800161367544800c080710500b75c80ac,
  0x5c414000c084d38900008c801c0800a99210abc803601ff08004408001af7b7b408040236340005a0f1794009e080166903281081480800089080071f021fc100c808001b704d71080d608016d9004c74801208a72370000608042046b0c000631e0f0001a05c65c002a025118010c0814b490002d080980800cf75e508081500c54a004300dea80008a1df94c002001fc0c0012080c8a10033c8800606bd740004080159b05a4bc8038080028705050c802e092ec8001e080296900486c80a4081f9a9000afc81de08004d5b17008800808000d308002a501e0c9003c0801343037be080120800b6f11224c80820800eb1035028803c08009a3500ac0815e0803bc300067480602497cc00a60804285056ec8804808000b308001fd01d95900080801231181b68806c2e7780000c16d1b8000408015371451a0801ab9819c007c08008271d0a548300212a9c016e0802063010488800c080026b1c23c0806e,
  0x8008cb003e7c80180801b5902786480b608de51b000020818c080009d080051701dd0900460806751008d54817c34f42c004e101a6800d817b7f800120801ab1000e0c801008001a500f45c80060e81280054081abe10000c0801e33365400360818841000ee8806c080028108003a100d5c10068d83b30008a83a19c006a1234f800e6d42c0c00160805e1b016cb0804808099ad0001808140080009508001b102150100fa08009f700398483ae0802813001bf0800608026ef00b16c800e082e769000098800408001151e7c80801a09bb3ab00001c80360f69200024085691500032880240401f0001e0a0be2300001480120a9eb0020eb4fd8c028891e1ec006208053950014008028080065b01f5908032038aa40082080092f0d162880a40807781002500809409b71800028edaec0022082c3e3000510800e0b84485000004806608002f90071c882ca520cdc00d601c128003e08007f700bef48234,
  0x3cc0c8000613450c016608003fd00c60081440f7338045c080a0b5001d40801408293b70001a8801008024d90208988018080036d0085388072081512700042c8008080007107c18c80b208000b51ceb108336087a64500012c802008052c30016cc800a08008bd01a79080020a906c0030112d0c00a2080378d005f48801c6ec13000420800067092db4800e0258b000280800955013c20803e081bacf000254802266b7600056080a4ef000fc4805a799f400024073078000c0ded6000061db3f401da1b66e001c2030fdc01a20b5e78003001ab98000609e39400066d01a00018082bae900015080606cc87000da0801091016ba4820a080017f1ab238803c1955f0003408052c70024d88030080127d085728804e08007cf0ef55c809008001e777b68c823c08029a100093480220800c5f0060f080147fc8c8000a0800d8713bb348024dc212c0018,
  0x8010a502b9288150080730d0003b8824433591000bc08030df00393880e208004a300303c81ce1eac080026051ed4000608004b1010c40803a08033eb012f24800808005db002cec802a3cc518024c08026650216b0804816a240008808008690086d0802a0800a670beb54801e08002ef014460800c057978000243bb3c004608020470008b8803c0800107080013717130100a4032fa800a603e9dc0056080d5310017c08012073bbc000a10fc680014080004308e7e080340800685c473b880500800c0768003880d2083b07700067c84860aa8a80190080032b08cb9880920892fb1000124810208026d5006e2081602276a000062d567c000c01efe40002080085902c9d88042181384001608004cf53dd68802486c280006831f8b0001c5b6f08008405fd9000b60800b51231c94803a0bf07000145756f8000608001d300c3d480360800b112676d0800c,
  0x8016cf0029c880640803a27007920802c774e68005405842000f016e8c000160800fa304dde48072064e30009008000df41f97082b408005d100db0880a89103b8002a0801343048c04803c080786d012244801c30d4c40012080089b2472f0800c0ae798004808009a30fe2f880540801021001560802a08008bd00cbac802a0907c8001a08255070004048010741ce40014104f54005a01b9580030212af8021a0806ceb00b7fc8284153dac003a08032b301b5288006796a7c00188b277400f60536d0000c0704b8003e1ecd54001e0800047080005304438100340817df10001088044033530001c080001f08000250c6b890096092e91b00003c800ea57cf0018a080353b000d1480720805f3300088881be085161d0000a4802e08002bd0132c08018539cd0003e0800a8500161c800a0800a7b31d580801e080648d00029480320801c8b002da080780801b59007670806c,
  0x80069d09faa0803c0449d8005ecdc1f4000cb9ac5400060800101013308804846b43800300800ceb008c28802c080009508000a7057e8140a604b03c01700f3e9c02e60808c1d005f28802009a9a800a60805a5b0041c4804801e3840018080011519d9f480b4080009d080030508b47d00da0633e001780a3dd0005c7f5a58005a0805b6700c88c803608016db193aa8801208076db001ea480461c4298006008000a310ea388176027a0c00060802c93033490801608244f30001a4806e11721800360802cef0005d480040802fb30012b4804a01dda0008e16dc6401ee06de580190030f18010a148e7c0028037ac400183af5b400660800f5907d5c880780804261001608802a0805d310199bc81b60630d8028a08f9f6b000014807808066c5005e9c800c0e03a4005a0a1cd910000088028080045d26c8388032c76ef4003cd81fac002a,
  0x8ca578001608001fd007a7c8030080251902907c8018080023b00c78c80120800e270049f880f20813adb0002d480dc0a653af00000c8230081623500013c84e0bdbc0c002408156c700064480100805b3d0041f4801e080f0ad0023888036080495500510c8018080b1310093848012080337f0009d8805004e728003a1f503c0024080031d00aaac800e082532b0001008052080417b00092480509aa4d4003c081a08300053c80346e67b40116164590008279b68400082e04240024080033b033844806a04128000da080562f002524800c0291940388081d5b7000084816208006ad018de0811c0839d4300047880460800a97001974805c6499c4023e080022d948288801abc3a3400460885b4d000138801a08005d1320e248046080d96d0008e880020b18d4003a0cff300014485e18000c189370001c100006504e5e88032085d18b00006480fa080033d032fa0800e08471470003048072,
  0x800329786ad4800c08befd9000054801202ce80009694818c016a5a6c800010080017f02ec2084f8080d7db000210805649b7e4000c08004ff0a607c804608132410010e080020803a7900047c803a080008b4d8a28803c0676b0004e0800fb30102e48068d8c7c4002801d5440006425d18007a0a7d8c00520800119215a9080060801607002cdc80060800cb5001548803c22d64001760282a4003c10a264030c08083cb0005bc801601d088003208021a1028dd4801c0819bbf0002c4801a3e08a8002804a86802c018e3a803de080008308000ad05c27d000a080125f0010988018080044502e848800c08239ef00012080425037b4006c08121430000e4804801a43c008c0a2e54004887d8c4000a0232c8001212b4fc004408003a10847648016080062b20a12080140eb208003c0803ea100d340806608c898f00007480ee0801dc50011588050,
  0x8006833adf18816805e858008e08027b90b11bc8294082af91000174804e74164800c6080048100ec648162035b68004e080107b02a24c812c158cf401da52de20001a021c64002a2f10580024093d353000010801608088d300065480260800779005eb880465da284001e031b30000e035e6400120800a750086b080305eb310009c080011507176880120829de3000c6480780802b1300497c8012317680060c0805a9500032880241e92200040066960002008008bf00316080360800ce307537480dc03039c00241ea62c004e11bfc8003e033d24004601e2d0000e0800d21042cdc8072661ab000180800827055de0803c42549800160879f3300005480420800a85057be880304fe708012e08025d900490c80540805579003ac4804e05a0b8004c08002336098a080660800373016a9480b608151750002d880c00805d4f0192288076,
  0x2c2864001808029830250c4804e01ddf800340800a61002520803c080062b114d0882249e8ea000e4080002f0800209755279013808004e149c8988004411f6000121cf1ac000601cfb000146d514800c4080028d179a00803cb292480006080830b000a8c8014080274d02b99480a07ba1c400d463382c003043a74c010620000030800059bad0010048b8b330033e041c74006a080041926e9e0805a0804c1500d674800818f3d400ac0800d855294dc800e735008002207c92c00147b4acc002e19e1e00014150e6802160800e6b0af9848336080166d07472080460802d610008ac802a06588000080816d290004108048cc77e0005a9b1a3c003a0803631003e58800e08debc0010081e313000dd4805008005290fd80480404c1a3c00060908d0000e08039290004e48064082a17b0008dc805401b75c00183164040026,
  0x55bfc8001e080a2b3004f0480187be9fc00a60800059071640807281b4b400140b7974004c0254ac002008163f10002bc80720800059223b38804008051c10002e880380716c80006080017f85c7bc8052080051b0da148801208118c9000564802c11e00c004e08019ed000c40825e08029050d24ac81b0075e54018a080141b18d5f0810a081626b0000dc801e02684000180800abd0173b0805806816000625182cc00e808010b10b2d9480b40808fb9000894818c62c4cc00fc3b1d5c00120802fd10058508014080224f0ab3c880403f9f480014080026b24dbe080100800a811842c080741e1c780024080af57000190803c08007c95288988012034c94004050c6c400020959f000fa08007570026648092080118d00ba6881f208fd6d900001c83220804771024db0804e0801511001aac804a08127df0004008028080060d00333080200800b2300941080a6080374f0099fc8008,
  0x804561027d9c8016362568005a42dac400b60800a81003028808204c25400665c5758000e04eeec001e08001250800137068c2101080801d21003910848a0802e7900597c8042080188f02dbb8801e0e7e640018081ffa50002348012978078007a0afa84024a0803c01001fe081ca82f13c000608472b5000040803a0814e6100039c80020804751001828809413e9600008025850000a08000c102e734800e0802c8100586080580801aad001470809222adf4003c06e144004c1d78dc004e0800259218520800c080dcbd000858800604c46400680237d400300801faf010804804e0800269007d5081a85cfe2003a208002ef0056dc834e105cc00012080ecf500054c801a42906800100800971081a38804a0800565021a24802408079cf001cfc8072d706c8001c7bd5f00038082deef000a608018080c56b0020b0800c5ad3e8006c08c81c50000408024,
  0x2c5c8009e4ccbec005e05001000140806a93008348804608022910042e4801808001152d2acc801e0800fb5002bb080020975da700001480d094c7dc00540807b5f0002dc808a02553000120812dcf00015c803808082c70101148022080e41900097880020800043043d14809408012bf2216ac807477adb4004c082197d0003fc80181545840014081101d0030f4809c0800101071d048030080052f0bd98c87f20800fad00846880100814bff0017588018080393d021eb8803e0681d4005408ca9ab00007480160de828004a08001eb40e13c800a0800251010290801a08070790016e48004080461304f3748026080fc410009f880ca08000bf4f040480780800745019eb48024592c5c002a0801ab104aec8800c08019db00d77080b47dc6580036993a5c0054080349d04c83c80380801a17005fec802a08027d10be730801c080038f054f1880060801c1901848c80061cb9c0001202a8ac00fe1fb0e00006,
  0x80281b062284806608002a1a65488814408020ab003680800a02f7e4003c08239390002ac803e080085f0070588046080df2b001eb4800e08003470778f0804c17fef801b8d9d48804306a0e1800c60801c730d1b8c8026320c900018080061f9842e0800c081002d0009c880540800f6b00662080885bc3500008081196b00038080060bd2d4005ec42ca8008a080006b0277a480180801ddb00117c805a08023d5001ec080360af5cc001e8313d8001e394524000c08c324700003c805408060bf005f94800e5dc4000018020ff0003c022f780052083142700005480d8080010d08001af03f2dd00bc03472c01600800337414c54805008010c110624c81202d91ac022008005e700563483bc080127914522c808408263a1000d848016080017b009f0080060aeffc002a0802c0902dd2080447137680066080044544749c8004dbc4d4001e0810811000198801a93c59c0016,
  0x27ee00018080050b006dd0803c0800fbb0b17a8815a0d9a64036609e66b50000188002080015d03500c800c0813a59000d548016080041b094710802c069e78006004914800180473c8000c08b3c69000050807082ec30002a08009854034ac8056080187d00a0f08016891fcc0038080076126b96c801e06a418000a89895c001e08003d1bfda68803c04575000b6143a34005e080007107ac2882840526a000ae0e09240148080062b811f8c8072080016f011250802c08000c54190f8801e082cb4000602b8d0008818eca0003e1256a400d8032ac4006a0b82600038080010f0343f0843c081638b00196880500800971008378802e11817c001e0800425080056500654100120804db300141c802408010f330e9ac80180d1c64012208001a5015a608064d6bc48019e0803be1000414806c081dd6b0000b4800204f900001e02456c0078,
  0x8305030006a0800c0808b5d0004d8804603627c001e0800fa34e04808044080bd0d0003f88028080bd6b0026b8800e19437400760804dcf001860800c08305cb0005b88014080397900b620801008069e500b4c080068e257c004208003470aa370811a7a8fd40366066cf0012808008f900caa0801801db100058080001d0aa280801408035c3005d9882a0180748021c08106430011e080160801eef053b1480140800427030e2c8004079d7c00844e267c00960865af10000f0802c08053fb0005088022054bc4000c080026530dfa4800e29dc8000243dbd2800be08006a38248bc80260c8f9001440800f07013d18805208145bd000abc801803b82c0146082ee85000058802e08003fd0043bc815c081631b0001d480a22be3f0036608090850001a480505fc404004008013eb121ddc8132180003b0a302080080801d410ce570801608002cf10692c803208000431048c0802a14d6640006,
  0x845f9b0000dc848c04041400420800119106648808a0590d4004c08005ab4aeadc8032023738004c113190001408035e70200088028080092b013d58803c0682e0001e08004bd00d8cc80020923e00028082b87d0003308060259350000c08004cf011b988048538fc800140800409163a80801c080472f0006188068102a78001c0d0ec0002477f028003c26d48000e0077cc000f0080043f059e6080843eadb803280804219058b78810e1d0f34002a025068003202286400040801f0d05f97c800c08002bdda59bc8012080002b08003130f1c51000c48be0800120802a4f0005ac803208006230d69f0811e081eabb0001bc8012086655900003080d4080349d0047a882ac03a3d000cc1a1218007608019ab04ee1c806c08b21e3000024800e5214680012080051b021124803a080ce7b0003608060081816d00072082486a807000bec630fc019a,
  0x3a0b9c009608009f700bec880540813f07000270807202f67c005a0800d870012a8803808440a100006880dc0800b9b0135f08038080711501004080ca080115f00216c808acb89c80026061edc002e096aa29000030800808095b10002e0808808003050ff5d0869603434400e40f546c002008001370ba14c80100ce5a40002083fdc9000068800c080056500376081140888a33000028809a1064c4005408d48930000248032082ad1f0008688088b41308002c080011908005b3011e3100160800ae5010be4800808071630012bc8096080074b0512c88036052e64002a0800b4700c278802e08054b3006504806c05fa0c0050080025708002ab00a90d000a0800581062580800e080f403000af4802809e180700000c8008080016707ed9c8012b45ba00028020130000e08002ef0a7bf4801e08005ab3557a880340802ee7090f9080687c73000006080229d052384806c371a4c01380ee18401e61a37e00186,
  0x75e580032081c5e90003048006082a38003aa2602400120b16c0000e0800a93001fac8046080085107ba088018080079f00c10880380802897002618801e308804001008000f10399cc804e09408000203cf140002208190cf000534807402204c007808008bf0a8c14808a080431f009230801608006411b5d3c80302f3a5400860808f8300d9e8800a080024101167c801a080158f005210803408000250a7f58814c18875001ba7ab0bc0116080003b7f1ab0841808007db0196e0800e100016f0b51748096059578001e0276bc002808006df00333c803c0807721013a04802cd5a21c001e080016704f4808022080017501e864807a0a832dd000008801c061a70006c08f1d8001249350c00140800b9906b81c8330af343c01080429a4000c49d0cc003a0238500068093d600024693ec8001008050ed0044588042080099b001a7c8078,
  0x896d3100009480c008006d9005f3c812402202c001a08005d50e776081d208b0bc009e08350dd00034081900800f7f583b60800808037c9000d708046080082901296c8032081a82b000be0802208150010001ec800e080050b08c8408004727f380050bc7f580006222b2400dc0800b2d001b3c8036071238002008000973bb408815c01edf0003c121a0800701e5f88002602d464015008080a500fa248004059514000c115efc000e080010701acb080c40907167000018827e0805eb70008bc801e7359d000d808002dd080042501e80100280800175040710802c08242bd0000b8800608000a302b9fc80be0806887018690804818f240002a04e4a4004e39e8b000d208004a30ba5048068080157f00fa9c800a22aec800187abf08001a08067130005e4804c08008e1001a04821e08003370057b0800c08037f305bac8808208000c103f4ec84f27c56f0003e34170400a6,
  0x17b650026c4fe368034008f13a300001881ca096a9d5000014801215bba0003c04b278002a0800d2d034544804608021a101dbc8800e41677400820806f9d01d0b880060800cf103bb148068287fa400360800611121ca080360800641002ce4802e08dc11b000048801801f488001e08779470000fc802a08004c12f9b38806813c8f8004c08028df027ed0803c08034810018a8806c084793b000420802a08005292bae148068ab12ac005a08574801420883f8d00003c800e08009a9005858838a08cfc4100001482bc080cc8b000294803604e510001e0806fbf0003e48032080538f0019d0801235d76c0028020a3c00600b75c4000608002dd00f93080681115000084d8dc18009408024d904923080f63e9e44013208001f300ca808086031cfc004c08027730083048026080089f007070803c0803995000c288018080038f049d78802e3b5824000e08003474720f081aa,
  0x976318000408001bb03dda0801adbc9d4001e6b1550001e0803b530462dc801808075770006bc800608047dd01bcf880be081e4b700152480360806b8700033080300803079000e10802007e9100292080064904f1dc8026080125f1e700085a4b01078002408000e9067830801a0801c13001c64806c0800e9b24f83c80300802f2900053c800c3379cc001c08086f5000d5c806c0801835002ff480140801da70498dc802a08004e10060e080360801433011bdc803a6145800038080259709b8308022080036d0976ec8030080197907b1ec80c01504bc0008080015108006c500b1bd000a09efe8001403b1a0004605eb3c001e081e39b00061880300c99d800ce6726d400a8c26ddc000c0800f532f5a1480060d78e80018086a77b0001e880d611e65c002c08000b30c224c802808070a500041480140232fc00b408012530a6454803c2518e4000a0800101057bb8805008b39f500009881fc,
  0x465f9c001a0800985066008800a538824006c08f2de9000024803c080101f0b5d34800c0840f130000b4802608003c7022c10809a0800137080018d020575002a08d61800061150bc00260279d0006a4bf0e4000608012230103b080980828ead00070081360805b010007ec82120362b000dc0975d800a2080305b00a614817603f2d8009018ef6801fe01decc010002dcb4001808152a10001ec800808001f701a41480d01c1afc000c08029ed0332ac8030080e37d0001d480200800fd33cedbc801e080048b0059d88016080831b0067bc802408a0427000054805608b7b6900005880240801bd9004e7080300808ce90008308042d4ec94002e02175000aa0800aa900ca1c81e40a77b3100000c847065377c0184049a7c00780b943c015808009c7284dd480243bad4c00220817065002ac0800c08a0d80024051720005008002590800a3d006041000a0800e0918d4048062,
  0x47c24001c0805d4700ab54800e0a0df0000a0803b7b02c30480a82f661c00f821de1402d0066bd40252132118032408001852da6d080cc76f14800160800fbb021cfc804e87e55000242aeb380078080003b08000430501a9000613a3f4000608005d5061440801e08000495ba00480301108a40024080156501578c8050083f28f00028c802e0db060007a0800a6f003a0480780813e7700203c800a0800853002568804808126710043c8805408000c707bab08018481f80002a080e6ab006bac801e0803c4300c8d080b408049370082388068080f5f9001c7880a6083030700096c809e0800eef002c90810208003e5080042700409d00280a2abc00a41d020c013203061000d01a10f001a06b9ab0001c08008239e2d2880060c243c00841e648c004e080028d0efc288038d581c800d008004694eefb882060802e7f00292c801e0fc0d000fc4bf2180016,
  0x502380005608024dd00161c80fcc7be6c00460826a55000270802a0800841c9cf3c803608019930092d0805c081cc310000c880a811f30802fa073564001608008cb113c8881200800f170e986880620801fd3045f64803408000c70553d48008268c04014208001f3d9fe188030080308507696880c2080065b0063dc8148085b6e500003c80b40802fab04bbf480180808cf300078c809052aa24000e3be360001e082a2b10003048088056334004218f5d000780fbca00024080006724cc78800e1f060c001e0837f210002c0802808009236d5cf08018080a81d003cc0839808211af000e908040080019105247082900802fb302395080fa48c66c003209bf0800484b32780012080661d01625c80880842349000504801405b0940010080332b04950c801e6f63f0004a08008cb02576c8030080511701243480d20805c6f000f9880160d58640050080a60300513480c4080137b00ff3c8020,
  0x1332f8000c8a6f800064080079f6da508804e021c8400da9fe8b80202080161313887c80420802cad006360803e0806a3d0064e480940800821002d3c8078054dbc0020685b44002e08000670331b080146e1a88001804bd8800461b546c00320a9838014209c0b8f00000c835c98652400100800c4101c58480180802ac5000c248036080329f00c75080aeaa5e6c0080029054003c080586d00062c801208000b501a588804608045310498fc80fe464d50004e0aa4740102080229d138970813004485000de080160905be6c801e0751f800061fb68400a80261cc000e0af480004206af64005408011f501405c803c022ffc000608034ff020630801016af10001e087db570000fc807e08023ef00313880b610002b30057648082080f661001b7880260800b1500a154821003de7c019e4c8be0004c08001f7080059f0091f90024,
  0x808f8d00042c803808048010134448010080002908000659daf950030109e54001a0800241017fe0803adc248c006c4ecce400020240b0002a175fdc000a080042d5c128884040800a31049a60806009249b1000020800c162c6800180668080010026c280002d5f20c0058708d5c008c0800f671c8c348052b3d5280236085c1fb000044826e08000f102238080fe08008e9152fb4801c084d1310001448002080141b014a68806a0802047000ec48012080176307af1080b40915c4f0000488122080726700608c8028081f49300015c803e081948f000a2880040802a650b9850800e02a89c01060b2098002c47fe70000a080059f2465c480b408017c9000e6480300800bc30741cc8002080074f0979d0805e030654004a0800259235d60808a048e2c0078083817900017c801c0ab8f4016a29fdb004140801a7b085618804c0804dc90004b080546b6568000602637c0002,
  0x23a9000260806ccb01228c801e08004c7081a88801e089e957000064807008002935bcbe4834e24a7d003fc2d898800d81e28980012040224003c15072c005001a4f4000c09bc0c002208025cd06d1d08014a25948008208159ad0002dc800e08014a12a94488066085325d0002b480784b7a5400547fb2d4002203a320002008001d3d79da08060094160001e0dbac40064080922f00029480260800727002a1080720d10cc001008007eb002424802003302c003c08001cf08002230196cd406408038570010a481168c996005860829611000aec82f408006d3004764802c08013490f4054801292c2f0005808000c70800167013d41001408002e308006a1006b19002408009890190d0806c08001610800239014be9001634e12c00300802db3001344801e3d3ef0002a1c731c00140cd5e8f00000480121a06b0002e0804cc0002080260f0005f0804e080107b15f2b48028,
  0x1e2dc001815ab3c00324d88f8001e080214f085e148028080ef9f00420c8020bf531c001e0703300004080038f05cfe88006103b24001e0800bb701092080300800089035940806609b7c5d00000c80800801db706535c80825c5a70016823d42002e408353330005d8806a6b96f400060d3f3800ce0800d0146bb6c804e0800551087f40800a0804997003a8c802c0800f950030c480160802e3f001278801208004d5082ecc803e0801733003f68801e09820c004008019a3120384803e087af001ce08283c90000ec819008016070354848074086874900005c802e9bf0d00042084ad2f0000b4804e080243d05e35082ae85a6b4026802e64400e0071a0401680669940028080008b080009515a6a5000608005c9009768802c07e7400024086f5b700002880340a76100048080007104c8008086110edc00040807e010029dc804408155030002bc801e539b4800ac,
  0x1dc280020032018004e43366400960426b000282b8f600080080207d0015e080d00828def0003008072080005908001cd2b45d5000c0800d03001c148014081f47700029c800a01ea380062038c24000c0d9204001008001390ce694802c080c04700091c801e0ab3b800107d863804a40807c9300add081b00800239017bb080780805d0b01c980802608000c1018a0480780800923001f6480d2080059f03b02080b8326d9000383bfd4000425f93cc001ed1cf0000d20850bcf00016c8036439c10004808000a702c0608036088761f000074808a03aa60001c395c88002c08415930000d0801e08006fb1bac54801e40ea2800248d6df000580b93a0001e08002ef004c1480980861a5100008c80700805e070005948050080041900cb9c80160802aeb006ac88018080b9390059e8806e080007103a6dc81a40444f4032a7d57e0000408003ad0200888006,
  0x8051f700070080e20802b4f05d3e48174080017f0205bc807a660be000a62bdd3c000608051d3000318801806a7b800501a45d80024023ef000a0080070902f43080440bf8e800100810c8100277880560826340064080335b0004d4814a0807bb3003f0080ce08079ab0006f481bc0801619002dc4826851228c0026100b1002800803707004d1080a208522cb0000b4800e0801a89124150804c080fc9500043880301f7568001e080144d01ca1c801801f83c0026080008b080022d067841001c08006530edb2880021992a4004802023c002e080849500a5a880b0080027700aec88028091bd8005a08006d3209d54801408008e1004784807e02ca1000482ff6800058044610017c08003d1042e78801602222400ec1ed8ec0414086b23100007c81f227e4f8001608328b50001ec800608005932370f0807413eff80028080b43d001458801e0ff3540012,
  0x6ebe000002086d5c00c6080bf93005c308246ae0ab400280808ab30005f4814a509d00001a03665c001e50aad000640aea680104080038f0262c0849608265850005ac80480800b9b01ce548092080d62d000820800420d8b8005608016b501cbc4801204c2080054080ca7f004ee0801c0549480062034f9c0090080015b08001b10c88250088d322f4002a08000ef75396080120801867182d54800e0ac0a0003c0800a8500f418803c0801d7b0012d080c405c3e80018052038005a0801723044de48026080062b0ab0b8809a080a55300066c81445f5ecc0038081610b000134800a7c96980006080b735004c2c802a08005155160d8800c5034c000420806443024f54802008000891b3fd4801e25d8400034082663f000138810a023c44012a0821745000210804806fae0015808001a503c9d0809c14598800c608059ed000a24800a080167517d408802c,
  0x801c33033348808408e7db700003080180813c9100072080060806e7b0171fc80140485a4001e080f0a9000a90801008000c50647d0800c080052f0102d8800204ec1c001008ba58700003c808a0803ff10217808066080003b6f7c14804e02d798000c3f840000300801ec1002d608018051d50000c08005930c6fa880aa2ecf6c004e08069e501b118806c084bcbb0001908058080280701aa6080060724bc001e022158009e0800f47026c54801c08586b100003c805a080006d097770803e10908401842ecc14001e080049d15c390800e1dd5540046080031300d7e8801209a02e100000c8060567834010813364400e408eb19300003c80a40807aed0091cc829e01d6e801083ac308003c0803d91034d408002080b99300a834807013389c00086a61fc008e719c7000082fe36000300800823adfbc0803c444ae800460525b4001e04878000c0,
  0x1d6b80024c08000ef048a0880480805701000498817008076db008408801808000c106eeb880c408003f5022740817a0808641000ccc825e08004458ceb9080140802c0f007d388054080112d00f940803408364b50005288026080092b01aecc800c0800ffd036614800a0cd6e000140800029080006506ebb9003c080ee670006408012080792500f56c80100815b890001d480baa7c3580104329b00002aa6b2cc001e5b4570004e08009fd03a0fc804008001df034ee480b408002bd06b5ec801404fff4004c08001af1b876c8048080d12f000414810e08007db00318080440804b2501565880460800083030b4c802a08004fd08007eb003d09001a0802027000dcc802404a42c00a8813a64000607e440000c080786d0004d880a218007c00420802a4f01dea0810e57161c02d00807fb500031c83ae080160f07122880220324fc001a0769300022330c6c007e084c2950002d080680800043055cc08082541ee40012,
  0xb724600032225e0c002808001f714597480080f650c002208006232e297880f8080183500813881240800ae772252082ccbd45b80016080ca090001a480020800977008f08801008014cb0019f8804226afcc0068080b131002384804008004a300e6048192080056501de80801408b59fd0000688082080076d09a2248168080011902931c80ec0aec2c000a089aa80002668d8c008a0803afd008480802a6ee4cc010c08001913429fc81520641b0007e0a12f4021608023ad0155a8803c0804021029ab0825e273a5400122b817000100a77300018080038f0369608006d75e54002483c3ac00543db0b4017c01c834001e07c25000340800c5b076638801408001cf0092e0803a2f579400329b05d8004ccc58b0008c08063f500024880a60800d550030fc805c08001a5047bc480c48e536c0066080014bd18800807208595cd0001bc804e,
  0x8000b3025f9480ac080098f71d33c802a1fcde800240814c630010e080020c070400c6080015d080036d018a11024601bc140006080439300132880280800bf5029f5880180800e3b00ad5880c60807f6d0121ec806e0800167049bb080826601d4008a081443b000768802a0820a250003fc802a340e30002a080077301c644807e113280005a080006506c354808c080103d13dfe4802208007b50860d0802cd59e480174913ed001a80800b8d4288e080120805d050034d4806c133404002cab2684002e08001af7797f08018080008b1e600080a808001b7080023308997100380443c0003668422c008e0804a8f005f88803808036cd0013d8801208017770b924c8078c148f4018c13876c01b64dccb0001003f330000c080037700e538807205da440026080768b004a488016092cf4f00000c8038099bc95000014806401cfd400e0081b70d00070480ee080042d004e7881520801acf00d91c8082,
  0x9f06000320800b1baee3a4800419c5cc0024080132d2235e480180833dc70006e4801801c5e400383402d4001008e7c400ae0804b0700c960806c15478800bc08f750007c08c55c7000018803216e9c40072083d49900007084200d927000060800d3d1aa1948016080065301ca8880500801feb0b6e4880ac08005c900f1208018088a0f10000908048080015100b9a0805a080020b38bddc805002231c002208002650fe7d880368b032c001e0803ee705472080480800029a0f5f08140080103f09fdd08016085b86700014480300800355010f2c831e080635f016de8805a07823400420804c0d00261080140dc048004c08009770c99f08008409f40000c38b198001c300270006e01e69400be02ffb80200080052f12351880480804bad0041188264080078d0325c08234152e1800040870b7d000030803e0458ec00100807e6b00990c803e08007450072f88012,
  0x814da3002620801805aef000100a1c700026080458f02737c8060080087109b774803008001af009184800a08001013805b08038084feef0000e080180825aa70001d080a0080131900b07080ce0803d6f00265480400803c43001e548204093602500000c80540800d8d329064854c0c9bdc0032083f8290000e880f008e5e9b000058802a0a0c6c0012081909f00065080c4080f5630031f880080800833001c88801c080023302094080504746e000786d73b0003c080058119700880280b0a1800b423e380005011d46000300800151092480803c06fe38005208039830019148036080220f00427880080816b3b0001788042080ca5b00144480426483a0001c08007cf815058807808031db01ec188042d8adf4003608001a508002a102281900800814b19001a188004080028708003b30066c1003208066b5001fe48096a4e7b000a808000bf080013308abe102b808250f70000d083f608004c10099c4806a0a78b00038081a35d0007c08010,
  0x80014b00c0c080180801565009f30802a076e6c0048379bfc001a08428db000088802e0803e0905f8ec803232bcb800060805e1b0068ec8096080045d005f00801637334400200801e0100182c8006080c1150001b880660c841c00ba080009708007d3021a59008208003a10090e481f886687402226993f000860384ac00780800a2100dd5c80d808004cd0cb48c8004023e2c006204fdf8001e05fadc001e3e4d600046081c5490013ec81fe0225d8015c0800e1702cd60801808049ab02d27080501bf05000700800257013f5080384fa740001802efd0000408705d700004880365734a4003001b86403423e39280242081016b0006d48024080094f008f6c808208225070002e8804ab49a34001c080042d30ba24804a0bc67800100821107000168802c01eb50000a08014d50077f480500801885004c9c800a080fd51004b1880542d7e600020,
  0x8fa0b7000014802808005151f9974807808052b10003fc80266a91000018d60210002a0d0fe400040a4d47d00000c80d2ca2cf00024d0e3d8000608010c1001dc480320800b11431098808e01c1ac03ea021108007e0803f5f03cdd48050024bbc001613ad60000c1d2c3800aa0800b57001a5c807c0801c330b5d04800e2c4da0003008068bd01018081ae080102b057abc81680281f4000808034af000bfc800a0802b9700c8d08060207f90002c03b9f8000a0804fbb02ea6480a208000c1080046304ac41000857b7b00082512274001a0808065005588800422b630006808cd117000020801e080044501c52c801e06f0e8006c08000bf0992f0801ca967b8003c080004f0800067080221006e50dc1c00b40813045003ddc830608004a900341080520843d8f000504810a08002c502a058821c179620004601fc5c0054037e0c008a0804c73000d6881ec,
  0x800005708000802c77d9f8009a0800481080062f0044c5002007c9fc00121579900130564150011606f52c000c11b04c00100907bf30000548146080236b0bad4083b215479400028f4ec8001002dfd800321ca60c001817a7cc0012081479d001b8080b20800283006894809008518a50003b48042087bffd0000d8806e0800c07166b5c801808342e900016c806c04dd8c00121efa9000d60804b49012b0480ec080111503838481d2080cc0d0003d8810a08005b302dcbc8046b5e258005001ce5800966372d40016085dd6f000090802408004cd0039188020080006d2a50f88052050d6c015c1cc17c00c0080011901b29480c6080002b129e408276080443f0016bc80020f32b00096256c0400480cdb94001e2317d8007c080a53500042081282391b000c6080991f0001c4829408020b9017b3c804812d2ec0058080089f0114248008,
  0x801877000d8080500804d4102626084c035dae000305667000018080f80b001050803c080015b080020b017d79006008066cd005748801e7e3c8400ce029240006408778390000a8801e08007e122d6dc8008ba5e840024029da40048080a93700463c80340820f57000edc801a08061790005088034080018dae1d708068176000015408023c9003af880e6080276d000b8c804c7d85fc002a3e83e0000208008a513cbf480dc092208d000024804a04cb100024d6be48002808029d500e8c880fe01af4401bc01bc4404540800815023dfc80140219bc009406380400020800fd3009c68803a05bfd400b4081612300063c801e06903000180282000012024fcc001e6707a000300444c0005c0801aad01259880540800dd30131e0801c466ea800bc331d50003c080ff2b001298805e080025963462c804a0800d3f3c5e78800c0e26300028,
  0x4a3fc016c080e1b500068481760800a61001e8080280309900050080015b010ab0804e16b6ec00581664dc005c0802b97022b8c804e0800e2f00895080400804ed700a17080120800b1526d41480a2080b8a5000318802a9816cc004423f5cc00160800269133500808a0d91940206037960000c080d6850006c8806c0abd1000700800ddb0c2310803e0803b2d0004ac80c60d7b48001033aa5800060800f290082d483a20d1d4802cc08006fd0b63008040a52b80001408102ad000c988022094504500000c800c1f39d40008085064100013c800a099ee8004808000f108c2f880207e4b2800b40803feb01bfa08030080015d049ac0801220d0c400529ee0f8008a12f7bc003c08027350145d4802a0800b29005208802c0800071061b40806a081039900012c81520a7df80024080070901468080e408005bf0ccd48810e0814a17002eb4803c08680590000748052,
  0x801091001ddc80ec080061f56d52480760804d2f01156880cc08008bd126de081285eedd000a00374d0016801b0000020775c400120080002b099c8080107a5ce0016e0800bb909aa4c80020800f2903cb80803c08340070001288048080074f00e318802e27897c0032ac51480148085bd6b00004880247ae920002c9a43c8001008004450d903880800564b8000a0753cc005a2a1620003208009350672a4814a080a805000368806608000fb5d4ec48564080101f1567348096470258003a0804d27006c2480a28c3b50002c2ace780004080085300231080420800f4f274d64803211b2b800421d0dec0024080371b00076c8022081adc10014e88042080006b038c3480540636e4001e081d1bb000150803c08044ad03b418809608024d7006bf4806208038c9000ab880880800c8900f1388090080335b000b28813208125650000cc819a0c7540002e601f2c0050,
  0x8008a500a98081800800829411480813802a030000c080319f02395880d40666d000300810a6f000290800c08005d55d6a588012080017506c544803a04164002a20ec4ac007e080003d0800049381d01010809b170001808002958c7dc080160c0c240032080460300b590807c5439a800380dc6180028080202d0064c88030080023b025848800e086942b00002c80241c9e14001003d44c003808013c305620c84aa083650017a3aa6bc00100802921024594801ec9408000200864d51000140800408008dd070d588012080f91d00069c801a08083330162e08088081810d0009908024081be1100016880082c39d80004ab0930002402a7f8001e1804bc007a695578003a08009a901a6c480023b2180005e082d2e7000084800608007bb51a7e880540801f39061830811c080240b041fa8806a08005772f3fac805417b0bc00b4caa85c00320f7c90006a,
  0x80673f0002cc807e04b110007ea05d5400cc0800083409004805a0800ffb2e1df880101e8a7801820c010c02b608008050054a8804a081e45500088c816c08003730094bc800809a890100001480824a0808001202489402fc08000d308001a501348d015c6b824400224af1600024302c58003c0800043080004944b56100800d0a6000229d27d400141b8fec0016080148d0293b88006b732340020347edc002a0811be1000748802e01f89c00780838c8f00065481084e6f54024864bf4c01ec080654d02006c8048080002bcb209c808a059b0001b6027cd4002802420400180607a40012080259700465082f6566ce4009c22b2a400043709a4001e0800161021528801e080507701f85480540800f07007efc806c0800b473b1a8c800211f098001208001cda2704c8016080010108001a5014d190006080a2d100017480980800773055c1c805e,
  0xc6fcf000140800ac1003fe8803408004550253e0803e080003b08000430cd7cd0012080017f0232408096080009d1eef5c8046080026b007ae8802408005ad9fc6c0800c09e3b80002b0c24c00b40a8d6c0066126c100010089d63d0000f080500236900054615ad8000608017090019dc800a08bfac500007880320801cb50008d480122a00e0009008011f5025640801e0fae14002a08003d10698b0801c22c2a800fc081263b0006008708329bb000f0080044f00c3308038508160003408000ad207a988008080055727e1388084db49a0000c031dd8003c0990b000040803b21036318808caa9530001601c2b400142a68a400400819e1d0006fc80740809631001e8c802addc420003408026d5000858800e0803bf5002b3c802215157800025bab0c002208013f3004e30803203a9c400160802159084e40802c0dbc98003c3880d00012,
  0x46f2300002083936500005c80280428ac01b008221db0001d484e2a970f8004c9a57e0001e48d26c000e0818ded0009688018080e1d1000328804208002abac7d7c80040a4269500000c802c080063d10fcb480061318a800400926e800843107a0004e0812f3500048c808008082fd0033f48012081098b0003e0800c051ce80004564d8000e437f2180050180000bb08cd8823808000a708002ab016c390044204760002201eb1c00085670d4008e8d16b001a6751b140196130e4800de080003d1000095096775001a0214d80028080006b5e8438802a0db18c0072080068300edc080ae0804a39005724818002ca0c000608017f3046278802008057c500066880360805d55001e7c803608498790000408018080b5ed006bb080242d6a48000c0809e3300901080368e6b44007c080013703041481501800013499f2c81220801f85003c3884725900ac008a,
  0x80079d003714806208006410607d880ba43f3e4002408002c5080033701421d00640800cc713f074805402ada400ce08071c900091081e0102110007c08006fb035da8820c0584c000cc08000b33277288010182ad80024356f4000060800053036b64800c0811a3b002d9c80120800f07028ed8809605670c002c08002dd18875c816c120504048e36118000362db9d40022080135741e770800208001bb00b63c801208220670014a8800a08113570041ac8024080169f0da2bc806e299d50018004ccd00030080017f163910803a0800c11008b44800c5063c400f03972540008080018d02020c808e0ec0b8003c08000130ca80080180800bcb086c70810e923ae400320369500060080051102c1508018b43460005a01af740064818fdc00120800d3d041940800c08001153434b8800e04eb5c0018031c840046080006706e5b0800c209b680024,
  0x8009ad003444805408063c1027ad48114311c1c01100802a650006ec80300b2bec00f00827deb0002bc826a08012bf0201b8802408000c108000c7014481004008005033144008006a058dc00a803ac2c00560a8a8c300000880a20356ec0016876678008408001af08001f301d281001a08004930044d4810617f94000d808000bf08005fb017551000e1e2b04007807652c0070028f4400fe4c158800460812193000cb480602bcfa4011423baf4013808001c1a5e78480063d735800140d8370007c4535b8021c080f13700486080ce325d74000c08b782d00001480720800ae50096b8804c0843ba30004b0801408004ff11159881a408006a1004c40817208038b70058d4813a08039910007e880cc569ab0016e6c81c401180804a5d0024b480620800551011b008012212dd40016969f30000601ca0400060896ac9000018806e085368f0000c480040819f9700009c800c,
  0x12dae8008408000e9080013712b5b100cc42fa38003015a6980056208034002208003cb018708804e172f1400080820f270004b480b808009fd18e184803ca0200c00b650d6c8002e0e4f0c00180800b6f0450e480142181d40030096aac00647093a4001212e8c800540800b152994c080380800dff003a70800a080036d1d63ac803c08387400302a4794016a10775000701d649000c0080456104ff508024087e445000078817a0852d7b0000e4813203ed900410116b30004e49648c001006bf7c001a080227509d100803a3402b40008080ce0b000ba4804610257000680802eeb005c2080120800e3500e06c802e0829200002081410d0000dc801608001512eb4508096080125300c84c80b04623d40048082a5db000064802808006170dc10480081f6de40078082277d0000d4803c080185500479c80280802e9300d83c8138,
  0x965a7500001481f80800c3101f55c80d0080146b175e9c80240800509005124803e0804d65022d308034338a7800022bec14000a080002b1b3b10804a08003fd2f1b5c80100802543000bac80262b32100010080386f0091b0805a080599902bd4c805c067cdc016c485ba4010a0800ef92bd068810c08000f112f9c080b60804417003a34800a08cdc0004e0801bef047a8480b608000e9238958803608266f900029c8210143a9401680800815081b548138080008302814481440816e07000dc4803408002a5085aac80440880240004795d2c00120806a75001608804808325670001988024cc8790004a6137fc0174623a34010209703110000108016080c9e30001d4807e0801d6301d718801e080002b080009509ea0d000c0806857006e34803c08013870036e480240801741000bc48042092e21b000030808c0e7448012c0b044003f60802113000a94805e080139f0067088014417430001c7dd2280030,
  0x816da70000d0800608012cd068b648030087e66b00014c8114089aa750000d4807608005c90e5e908006199a1c000608147070001988050080008b0c809880220c8b8c00382ec2ec005410000ef1d2954c078cf6014000a0827109000468800e080180700397c80c0080091d6989cc806408000ad08002bd035cad017a08012bf00c240826020260002c406203800060c607400420985a8003c0802e5700055080280800f0d6a5ae08054080cf9d000d388024041910005a08000ad0757748068b8154c0010c9aa04000c08c1f5100008481dc080844700faac808ed012e000020819f3300016c80123b76f80028080046901231880200802803003088803446878000120800f4d00213c80144f924400600801ab100540480be0d2858009608008337379c48056a1e8e0025608000b315300c8260080055d0060048246197a38000c0801145000e90804601e8dc00181f8b1c0098,
  0x7749000140801367001088801e022e94038a0800359053d38804c0802f5106e82080500800e6b003200803a0ca59c00026b1cc8001808000e5080027705ca69002e080065b0041648036080002f12693080260e7ea400107f55040054117a14003c56c54400b41d678400960800d8d00153080260800301032b54800a06243000320800841002b84830c60719c001c080050b01412480060b27d0009271a91c002808073bd0016bc80320800e3501ee3880a00804445007a5880488064d8001e028cd4006e0800239022cd081660803a2b0255e4803208000c51d01a080183e3dd0003a081293b0013d4803206b0c8001601a91c004e0800b6f0f5850800c081702d0000d8801408017cb009230807807342000c44882f801a41e9e70055e0802fa50030e4808ca27fcc000602dd70004001f4100056c91904009408033eb000fe48056,
  0x94ffc800560809f7700206c81de0800239012f308014080157f2709b880ba08108af0025248166a863d800480802f4b08791880b0080715f0019288036080133700113c8058028f2c00120801807170b388044097d50002806bdc000180800b571136708012031254009608000a308006a301af41000e084b61900043c80820e86e0000e0801bc50403fc81cc0247bc0488080560f02360c808e938dc0002c9ffd4800e40802773005ea08034067f38001e080412101001480060808a0b00d4d0801e083152f0000b48012080e6bd0001b0800e7253cc002808005a70df2548012080002f0800053197d01003208c818900006480282adf14001e08017e90298b0801e08002f9011f1c802c03cf1c00e20803e810061f8808c022a60002a05d26c004e08e735300005080700547b0002a09e985700000c802421294c0030084fbb50001d4803c07a9c400a40d189c0364080066500b3c4804e,
  0x80e9d7000e1880b40816a0b0018708066080384b0078dc802a5165b000760b960400a808003a10056c4802002867c010c0826ff900027c81ee08000df0d6a00809c0812b570014d880402b2c18005a08001f30c180c8014047654033c08009231606fc804e61eb48004620507400060234c0004e0800a4900bd3c802a08004a3009db0806c08187af000588805c684640000a51224400420bd3a80050080279b0169b880040800ae70c9c008018080013dd3a25082540abc41b00000881c8080b88016cd557c0002c261988001608023530033cc8018080653900027c80060801d7502d000803c0800c7303d60880120801619000c9c80060824cfb001038802c08000d3015700802e08000c50178ec80080c2061900000480e2081eaf3000150800e079afc002e08029a70023b880061e54fc00780807e7d0022bc807e12642000d4080078b00498881861e11d4003a0421f80090,
  0x862e37000078809eab7874008208009591eea4881e2080148d000adc80ca0800aa912ea60822208073030005c4802002015c000c030904000c08079d9004ef480101111ec000e78c6d0004c08004c11a9a7880020800b99007ba4800c485dc40040080160903fb3480480800151080077300fd5d02f005e3ac00fa08016bd00cac8815008023c5000c78800c08005cb00a6e0811a08000c74a786480260842d210000a0805403c628010e08001911e880c807e080274d0136a08030080fe93000100817e084b9ad0003fc80fc08037a9050394805c3a9a84004207459000361cc1bc004e072c98002a080bea9000a54802408000890279d4801e3df090003637240c000479161c000c0803bd70034448012da1fc0008c0805035000778802808072e3001b18805a08001b10800293016fa50390094a34003ebf53780060080e53f0001d880281fdf280006044c0400b027950c008a,
  0xdcb174007e0804ee901e4c8802c0800ec3034d9081f625a9ac0008080427d0013ac841a080222b03c04080300ea6a0000a17be8400307e4bfc00840811f0b00297c808c08032c9000d848148109fbc01dc0800aa900383c80360807781001f78801694488c00180815cb50033e480128ecc08007a09a62400c4081b77500030c80360803383001890806c080033500d15880300802eeb002d78805008028c1019258808a05aecc000c08059ff0111d4808a3523880090080143b00551882f4034db0002e083cccd0000cc806c34eb4c008a45436800087e756802fa5fcd64002a080ebd5000d10815420d1c8016e0da79c008c08b7fcb0000448022221a9000061000025080006d234e7d0042080157d00678080620806f170011cc801c08003cb09b2bc8036081b91900079880380800955063268801c08051f700039080662712e400620276e00006403b2c002e,
  0x84bf8f00011080d008009230d10108176080049d00496c82e8023ad400520808441008070805c5fb4180012081fae300035c803a025b00000c0800fa103e328801e080011903492c80149383d400ca048690005614c79401360512b802de1bc10c000a0813e97000c18804408000a306e780801c0802cb302dd08802003bc180034080002905d060800c08135d70026288006080621700119480260800f5b320fb0805a08000f100f8ec805e080130d03894080e40810c87000708820a140004024c08035b707b3cc800e0ff1f0001e0803277005e0c802208016e1000ab08050021ef0002206aee4003e1b7210001e08003e5033584803a8e032000f83a7a50005a11c5c4021013e7ac00b817a9b40038082756300023c804608001a5080030102f37100327f936c00640343d4002c080016116976c8028112d7c0006080033d0b6790801e082cc350002ac8108,
  0x82db23000084806009574dd00000c806c08003a9020a8480bab0fe8000200800d5501acc0806c023c38019049846801140239a0001808003a1811710805c0800e59001e28812408004cf0038d0838c676e9800461b588c008404a01c00de0802ce300c4988150080055178c918800e04ce340030080009d0cd24c8034080f3050001d48038080151f10e4c4800408009850017dc801402eeec004601ee58001867942800200800b292b8658804e08488ad000044801e7cd89000ba080021d08005bf00bfed0012c428d800600f0968037e656c0c01de080813b00bb80819e0802a2f004b9c801a080040714f050805e0805345018c24808608009fd09dc28800408028df002dc080240800b2d003d38800e08189cb0013dc802808006fd00206480145dd45c00580803c890074f481ee6adb8800b20804adb0005c480140bcc6c003008030c700b9b4805e080817f001b9081460800fa3098d64802a,
  0x823a2f000298806408011ab011fa08006301e9c001e232c68002c080189b025b40801208224830011e4806c2f7974006608001510173188018080050b0068a8802408000a708001c1035c01002208cff0b00006c8018,
]

theorem S0 : RSFrame.seg 52999759000000 52999759997912 0x410400000110500114000114141041414451455411555555451410151555555455555515555414411554515555514515155514414550555554555555515555555515555555555555515555555555555555555555555555555555555555555555555555555555554515455555555555555555555554555555555555555515555555555555555555555555555555555555555554555555555515555555555455555555555555515555554555555555555455555555551555555555555555555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999758991808 0x0 D0 7558 = true := by decide +kernel

theorem F : RSFrame.finOK 52999759000000 52999760000000 52999759997912 0x410400000110500114000114141041414451455411555555451410151555555455555515555414411554515555514515155514414550555554555555515555555515555555555555515555555555555555555555555555555555555555555555555555555555554515455555555555555555555554555555555555555515555555555555555555555555555555555555555554555555555515555555555455555555555555515555554555555555555455555555551555555555555555555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999759 * 1000000 ≤ n → n < 52999760 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999759000000 52999758991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999759 <= b) (hhi : b < 52999760) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999759 52999760 RSData.cov b hb hlo hhi
