-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065043
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:17:14.262404+00:00
-- url     : https://prove2.me/submissions/3534fc5a-a514-456b-b240-daf0edf8b24b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065043. Every even n in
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
  0x152fa8005a1567e400100803533000b0480320801fd30018108052080c289000894804e080a1ab000ff080260800851009be4804201dbc00012037c54000a520e780012143e44003c0802dc70061bc80ae08510bf00039080240824d2b00025880e602e4b40082041118000808361b50000f880460802e33010c74801e01ef60000c080568f00223880860bd1fc0042080014bc69d2880de085ef8b00022c812408003ad03a35c810a08188050000a0848006e4e001b4080434f000e58800c0800175012de08030080016f058f80800630ab6c002cab1b7c000427c08400080a38a40072dab66000123aff3c00763a8270000808000e570d800808e039f6c0030a1cf0400141e4edc002a0277b8007c0809ca30005108024033c4800180804dc9012a0880ce080518f002fbc80180802b6f001f4c801e0805d950012d0808813a8801604,
  0xac884001e08030cb0048188060080279500cd68801819b34800080815799000208800c080860f000ac080160800ab55d8ab4801e35f628002483e9b0009808daed3000020809c0804d2f0003288046038f1c003c1c482c00e013a74401fc0800fb500a26c824c08030bf06a35c850023f23c00700800059080045506ad4d00140805d05000ba4801c026de40020080010f08003e50111ad00160801bc50139f88002065e7c001c08001fd00de3c801a0b571b7000008802e08000471396bc8042187ba8002c080580f021f8080760800c6d575ed4800603c5e800060800185021ccc800e14c5a0001e0801bef01027c800a044d300060080178d0dc0b0806e080acf700212c800a08032a7000660803c0800ad9072e8880bc0800e75002b1080d0080201100fff080208a9dd001d80b1ae0001a080ce0b00015480222337d8002c21b7b00024053d28007e9d47ac04b4080125f03ec64806e,
  0x814add00349880260800e8f35eabc803a3acc680068b3dfc80042027e9c002e0d8918002625b81400c4080179f00798c80d408006bb1ae94c8022080018d013878803cb5eb70003008018b90ae9f0800621c6fc0014080a0ab0018dc80844592b40022080253d0056d0804408018ad01f988816008000df4dac188540082c83d000198800e080323504846480640caee4002a05c610006e807c8c0010059934001e01c09800328e5d64003608015c5006598805808046f90012a88008a50f2800820804f19007e54801208000d301926080500b2640000c08005d506d7688040083951d0004c8804a5669b4006620ff0800540800f6700f5e0800608000d367e9f4837e080079f0bbfe88504081d5d50004d080880800c773ea000803008000a30800241026be10024080007103844880560801d99003d6c801e147d3000546ac34800221550ac0008122a140070,
  0x895b390000c8821a08002b30f618c817c08004fd0171a48028080110b0c6e34800616a73000123c942c0012080004708a228800e0dff1c007c080ae6100c54c80200730dc00120803191007bb0801808008530242808016080586f0073d4801e08038e3002f8882420823a8300019482b81c2ecc007c084cbf500005481be18acf0004802c92000fc2e9ad800fc1d9c900010a8a890003608020c300decc80180804fd9011cf4805a0802e970015c080c208002930800337018465000c02ec6c00040802fc302958c80aa02e19800460a2d2c0048080046900fb7c803007467c0014023a440034080026baf7d3c800c4a90940084080815f0080dc809c63d5e400da0ac13000d80809af7000b0086a208005c9008b1c805a21f1b8000a4bae540006080044300f6788006057e94002417235c0008080142f1ff4a480663b8af800340803457001410803c,
  0x807fcd000294802c23375c002406494c001e1000005080010fcfba2140a0020ee0014c388b38043e5df3940138080496302092c805a2b0408013e2d1454000a0f8dd800200800f4703ac78807c080a937001ce0803008006410c27c080240801b25061938802a30e10c008c0803f3700071c8108080034700640c80a0153e9400180e7c240014080383300a864802ea71ac800060800a7b00e484802a0802e2d0040c88120080068335e8788078a686780122080022d6af69481ec07c9f4001607ec3000140815af10017f8809608002b308002cf00a8150054080118d0014ec81da080003d0800125a45301002eb0ac6c0006673f98000e039c94008208881dd0000d8802c01cd6001de50139c00481d1fcc0048080295d08b1f4815208010f3003ee080dc7d767800020801597002a4c800a324a500014080c9af00045880282b0de8006808283b50001a88048,
  0x8f6640002080078d0527a88030080f0350016e885560800b1b0b7f3c800e0a1ba0001665cc1c006002f1840020080059f77e6ac801c08006f7003624806608004b1859ef0812e3b30cc006408006fb01fee481b810f634000406e184005c0800fad17bf4c808405adf400161a7468002608002a574eef480761cd1300090202ef00054035ec80002044584004e027d18002a0a2b64700001480660800287006868801208098cf00094c801c0810a3300449480de0800d810a72b082dc315dc8008a85659c02f60394d8001e486344004809aa583000014805a08008db5afcf880480829dcb0003b8807e2ff344032e984510000c080159b04d658801e023e5c001a022ee8003608004a90949548022381a98003608127b7001974800c08002f9220764801e086e5bb0001c88036080358f000444800c0201fc000e12f238002e,
  0x80fa9d0006d881980800e1700dcc881fe0382d4001208029f300ca9882be1ba314006c08043ed010c1480b402c58c0036080015b1e1e9080260e752c0018081091b000c4c800a2af48000900804285005a608086a20c7c000a080016108002a500edc1001499d6b8002a08001bb2dcd84807e08004d50033b880122a8b24004217b36000360801849075a4c80420800b291f079080240274e8012a08003f50cecf4812e0800925802258840608004c107ca4c8014d53f040004095628f0000248044080009d0b4fec80c608063b30016588126081e865000aac81c8094b50500001480703564cc002a08003710368b88012c0576c00480827683000144805408000c70b81c4802c080377504d76480280814ec00208b1534004e065b48001c080001708004091bfe41000c09e959f00001880069ea9b40038080019906d084801e08005bf037b50801808001e701514080184b64300052080010f1e5b5c8030,
  0x31e9d400167dc14800304862580048080035f240f188002080344500587c808a0809f61000820805ab8d9cc00400c66540006369de00032cba5840022080144518a6f8804e19b8dc002a080033d0158e8809c15a95000200802e5700cf70812c085c059000098807808014e309a29880b2080009d080024101a8ed02e8080095f002fc4815001fa04004a0d3de000220800a750b2adc805406e8a40092840bf00024c71248010c044a900362091394001e0804609002ed0801808003fd0078808010080164f0034e0800e080267b08a9ec801201d0600034080351704840880060285e4008c5d6bec000a080027703a68080060805f35000954801203429000560805aa10219a480067d00d800540922f0000a080004f080025904203d400e08004c70277c0811a1325ec00120c6118004291211c00a206766000c039772001cc,
  0x80009d0f31e0808a02f81400bc086584005e02dfd802360804e0500106481360802ce9048840802c08188ab000098802e08021dd05b1ac8054096ebfb0000248044b769d4001c2ea46c001a732a90003a08006d909624c80447c36ac003a08008f50028808150100000b8d9ea0c0b0080384b001b808102261dc4026808039250496a480260801b73000ee080100a1dc000720ecab400440800aed039e2c800a080006708000f11683c100200801349054c8080c4216318002008000ef0800503015519001c080015d0800175013981002a08002e700ce048012217c38005c080118d0fe330802a08009eb5117e4801e859b40016608001330cd2e480d2176790000215a4cc03ae081a10700239082ac25d9480144080163310aed0803c08159670001d880a808001c1030a48801627d44c000c080014b0442ec801a0800cb90043d0809a054c2400420803d2d0404e8801814974800420800c5f5583548008,
  0x3ce0b4004221601000360c8c60b00000480240801d6311b304801e03a66000540801d7b001c78800a08247af000a74801208014b100c9c080124ea2b400a8a8486c0020080137b0030ac804825fbdc002a08c96d7000058806008045ef00f3e88054080121d0016c080120800b5d0a447c801e08001e744cde0804e4347d4001e55e038008208044ad01a78481ac80176403d608017e1001680805c08009ef003008800a1224e4001a0800e57001d80802a08033d306d844801604200000020967ea300001c8058080041b08984480560874ecf00016080341033f8006e0801a4d0085fc801e080042500e9208018061c900082d026fc009e0a0926d0000108348462320001218a75400220802911000a688078082f99300019880540801949032520804a0803481002cbc80463cf30001aa01e39c0074080094d00241c804608007c312d1b8805a79f26c000e0c48c80004,
  0x813c7f0010288048434608001838633800c408020e7013bf0800203e834010208049e5012098806608241a90000c4804208005810043e880420803acd0048c4823a020b60006008001df3714a0800a080060d059484805024868c001207c23800103c9618001e080259d009b348036080055108a90080e046204000587e6b7001e8080085100c5c0812c0851071000098820a0805bd500eaec803a0800a491a53e0803808144e90008b08010200000508000672c4ff100180db1e0005402fc280078ac6fc8007e08000bf08001c10f1345005a31d868002c2d3c8000820807dfb0004d480de09f2400018c042300038033860006c1926f8002231892400f20cb06000100813b6d000f00802a080011b00e1548026019fa000de01fa44004805abbc007c22a94c037208008054c1b98835a0800527002ebc801a5c5bd0001c080060700c5888002,
  0x32034003208077ef007d808004080092388c398805064ea4800103242e8005a0ac77c0006080026b7fe3d8804a069214006c02c1d40016080eac70004e0805002cbc00030080217d0256a080ca0810763000f9c80060800097189fc080020369a4005a4d8fa8004608008c3befd6480aa0800c610067788552082fc5d00020c809c082e9c10000dc8004080bb4b00042c80144c85fc001220c63800846c16d00198082aa430001c0807e09a790500001c800408059d100105c80440804a5d001b1c801e080023900d86880161d745c008a0803b03013f38801208700e50000fc801e02ad38001e0805c4d00036c8024c3bdb400860804aef01115880700800fb305d13880a235135400de4a8038003608002e7063b7c802c080028106164c820e080032b080035f00541902d6d1b8e400546ef27400a208008410294f0803c08001013928f8800e08000b308002871359bd000460864c006e,
  0x285c0000c0ad598004a081e2400ba08022ed01b620804e08007bb48037c8010084e4c016202b1a000140abc7e3000008809c08045f5030740802e0800dc712b5ec801476d39c006674ec70004c0800529039f78801a047d7c007202a340001826c950006408000e90f1a58829001fa48048c05dc100048067a80002e08002a101854c806c0800b65005394800624b6400012080be21004284801e0344a0000c08001c1008cb880120801f39000954800806daec000c08003f100838480e408004d508005290051a500460800209007d288050080013d6debd880280800ddb00a9388008080413b0003c8801608238fd000294805403098401160815c230005488030ac3ca8001e06809c000a080074b0951788014826e5000ae066de400a602299802c407d8e0032c0808e7f0050788232856224003804147c004008008050e6fac8048,
  0x8005b310d978803454f54000c2081ee402f20271980332080adf500049c805408a66d9000034803603d5a00016080529303069c803e13d39800700801993017748800e0816fa500063480100801169389874800e080422f01b980801601dc040044036b2c016808006fd02ea24802e0b19600042a9c20c000e0800277015a008040780d8000142b85a80034081a6b30000f0804805a8a0006e0806809017c9c80a60676680020052fa8000a080059301dd6c805a2a819000120800abd04bc5480020805fc500066880120832e0300070481120800259098340810208022bd0010a483f00800dcd003b94828ec79bc0002a080576d000354801e080058f3a8e108012080187f002ff480141066dc006c951a64004608011c502e6808044581078000c080a4f3000be0801201a434003433741c0018080040f03a65c806008001d3070b84800e0801db70104688004,
  0x7626b0002e05db0400240802add010d3480bc08002bd008c7482404aa51400ae08000b30255c880be0803707000f848024233d6c00360ff5e80002080a43b00098c8006145e8800b868962800360800bb703c2dc8002080150b0d7618806cae12a0000a080064d01e5ac80f0080083f157dac8090082b177000c84823c129e5c01da08001b10149e0803645af1c005808005cb0033548264080017505976c80080800493151c9c8028078c6c000c080184906c54c8024094dac000e02bee0004202d1dc012c23c71402200801471027174807e14e5780164080024b019c00800a08011c302433c803608001371d0e808156080103d00fdd4801808024bb0164648014080038fa2805480603b01dc000a080015108001cd01fab900c8080276d03ced880186675c800240800a67023aa0800408021f10084788014374b9000180807e7d000340805a99f78400520800df3002e688020,
  0x8010a515c700801c079a580006080137b0b92d48006080042504f830800e68f59400040804d27001d3480360800c6d0fd6208030080035f2100c0809608001df014d0c801401ff0400de27517001b4080378d0079c88156080678500065480020805d47001538806001f778008e08003a11410cc80124a851800ea0800dab00510c826a0801b831fae508018080348b00144082180809e27001db080521faba400606eaa5c002c080063d0038fc8052080009d15e3d080320800d0f068ad480220800737278a1880380810001001088806a080977f00fbf4801406566c000c0800083080033501b1c5002408003598b037c804234b75800e42203f000de08050450061648042078050006402e248008c0826f4b00023080e40800fb555830880a2049ad4008e277c3800060800f9500294c802483c6340038522844022008036bb004284802402c2a4001208589c90000488066082ffe30001a4830e,
  0x803ec9000a8080620801d7b0092e48006080abfd0025708070080010d039f30802602adcc003608003fd0128d881028f159c000a08002a500c30080446806d8000408db1d9000030802419fc98012e0806b9300067c8252c280280004086962f0000608018431eb0002a0800779008ff4803c01f0ec0024080067f5d21cc802a022c0800385fde48005a08009ef1354dc8028aa3c94007a1d93e000180814275003830804209455dd000014800a08017f5008a4880483832f800120818c9d000564801e080a6e7001158800c08006790849308014423e78006a20a7bc000e2d95c8003a0d760400145db89400043aa6940036025db8000c06789000622d55fc00401cf5e403180e628c02420b436800f608001eb06eb2481f00dc0bc00aa0f473800ba08001fd03da5480964acd3800c004c988006c,
  0x805f5d0007a880760804ffd017e2c800e08003590e3cc0805a0801bf70065bc806477d36c005609cb07d000008800cbb2b00003008043a5000c20804208006850e4e9c8078082e94300013c8004080012508004270261fd00e60801349012c8880240809215000d90801008000e324a3b0803608001bb036f0c8026080041900963880240800a8b007cf0808e0803581008bec806e05976801ae88b77400f28ac32801f68e8c24005608006d300e5608094080184d0073f8807415c49000184c71e00006d66dcc00100804729040f74804e0803637015348800e0800713057b9c803a0713b8006c080025f0340508024066df80008734368011e080199700219c80f245648800700807a230049c8814a586a9401140820a4011a080fd9f00016880e40800ffd038fa080320801ff300e67483f649b4900034032cb8000e8448f4000c08006fd016634801e01de4800160801795011a3c8066,
  0x80c7bd0015b8801c04d4c000960d8f9c001a081b7bd001520800a3588540074238bc400760800c31185c288024040ef000500801d7d0298d0811808003f50145208042080040f01ed5c809e092960009a08045e300033c803c0ab6840026292958005204a07c001a0201d000907eaff000a008cedeb0000308038429080035e0800abd0017ac803608001250c3b5880420ca1ac009005bb24036c04fbb40008126c14006030bfa4005a0a0f615000008803a0806bff000eac820a03f7b0001a0800067250ea4801208074fb0005f8800c0663a0000c6a4318003c0b37d0005249a5ec0050080122936f94c8024080003d039db48036084ba5b0002188040034a88003221337c0088080cc8b000cfc8132080003d04b78080e403d2d80042080cd63002664816e01a838015c080019143122082be080ef9b00012c806e,
  0x1fdab4002a0824d69000528805a05ae4c00267468880034399810001846836000120a22b6500000c805c6946f4000a0800377025fb0801a0821ca100107c80120801003037fd880462ea7cc008608000430c86808024149728002401a2d00190087290500003081800290d002e808001750f4200801e0800b9900168c800c0781d4000ec41b90009c66d228005e1a0d6c0060142e0c0068080044500d58c8040086f9f10000cc800208202d5000458838808037d503e868800e3610ac000c0903ff900002c80540800f310b668c802a063038000a03b5ec00540801fa5060534803c36bcdc008a080078d1f1100801a81b7ac002a080058f048878801e02f6fc006615d910015c08003130115588028080019900b7488440080001f0b651880521a80ec008601b7a8003a5fe47c001223e1a00012080082762946c8002,
  0x9dcf68007e080032b00954c800c021474000c464acc001808009a32e43f4800e08079ab000ac0802a738734003c04d924001e087ddeb000148874e08069a300917480181a183400023cf5c8000a23f24400120800df30044d08032080a5d9003eb480100472ec00300801d990ceb74809674dae00020080154104bce0807c080080fb0c5388104070be001240809343000ac8802a08164fb00093c80080800a1341f104801e080a44d0001b880360800de5148c5480360800cb3007d6080180804a810008f080100800c11647bb08006080109d00750c801808020e314f1b4803827c0dc00a83a925c00100360b400180e74ec006c08001670704f48030080052f017ea4805608007cd00566080b80806475002d90804208002650076ec81dc5964c4069c0800b1b502c1c8096043630002a08017270f581c801068022c001408015290d73fc805a080096b136b4080166a677c0024,
  0x800107028bf080060800fe908e9448048080085929e53c803ec02c4800f01028a800ba7d89f400a00a638c005666a3e8001001aa18003c080010d00f000802008023b1001dc0809602bd9c002e20dc780014033d3000700804d1b0004b080187b6300003c083f5800e41ab740000809d3f000e80247e0039e08032ad039d3480341a9ab400021559d800640801b65049170803e1e2ee40022639d50005a08018d700cb648048090c5400441c829c002a080026b030bb0803a08102710010ec80240802d3b002eec8068485f3c008204b90000a40800c8300152881ae01aafc0182080bf33003ba8800408001d3080049300ae910002338f6c00a699660000c00835f8f0001808164080015106ea688064487e30006eae9194000a080132d000c008056080228702398480420f7c1002e208343d500077c806a,
  0x808e2500049c804e27b300007e705ab4001808006412cd704802e0805945006b8880065eaed400260863b45000220808208383a5000084805001b19c00ac0800f0d035b74800e98e8f80024080013901d740804608075b900021c804403c0f4001801bb2c004e1ddee0011808000172e21b080e608009f76e385481660801a05001218810a080271900221c82e0277554011a080009508002bd0c153100fc08020ab00c25880720800b93001e9c8014dabafc000601d0000012745754006037726c001008484250002ac80782c32bc00a4086c8e1000034802e080064906988880184f3d88002a0616d4005c125294004c02732400840ea63c004e0800b992d39f0800e0800dfd3b7c4c803c080e969001ebc804ccf156c000e080121f001f58804208079cf0043ac80960902c800480803c4f00057886c4080296f0112e08042043674001a08003f5003f28801c,
  0x3960840030080105100ac8c80cc059ae4023008001075535a484da2c8b5800040800833006510800211777c0058564b64001802313c004e0800053080017b02e77100300800851b13ab0800208001e700b5548030082f63500007c80180800e594c783c80280801f7b0022a4801a080396b00569880ac08000fb015ae0800851925000a0041f1000d209bf48700000c80ce0805a9d006b9080280ba0c000300804111005760814025342000d28a1474000608011d107c7b08096965c84000aa042b000246871c8005a080009d0800295051a15005002f50400580806d730010ec802608018d70312b88016ab53ac000608011590134a0807808012b901ed5080140f9748007c08d93000807caab0021a0952a73000024813273aad8027603881400128caee800e6c215d40178025d4c015608001e7236400801e11e464000208002390198408012,
  0x80100f117e84817e08169e10007b0815608013812661cc804e1ad2e8000c08001c1080021d0256b1002c496f48000429ebf00012a0dd5400200801a2100333480760f7f8000b608012b9015adc806608034bb032ae8801808024d708d5c880060801f8500680c80d00807c19004f14805077cef4010008000d318fd74807e08007eb01569081222a6cf40202021be8006808003a10d54e880248d0f10000c08017cb009da880841c6450006c2c2748012408006c50070b082ba96885400c60560b0008e0d4814000e0800e7d001fe8802208001f30a856480560800565004b088064034a4000ba080055d007a94805a0802ccb0276788002080285b011ee480120885175000050802208068030104ac80960803d79010080803c080050b031bd8808608015370a36cc802208009a9004c98808c76df20001655782c00860811b6300032880104aba58016808001cf025518809e6c5d1c001c,
  0x801aff000ecc801c08034970257f480060800185080025700b59900840822ca50010e08080082a41f0001a0802e1b8f7c0038081036d000adc80340c465c000828f76c009607ba70000408547b70000a88014080062b199c00801808b57000a20a812401725aff7801162d5114001008000a70800139024a8d008c68773c02bc086b4401580cc00c100000481ea08161210003a881101daa88003c08018c7000910801608024fb002ba4808a08000b3080018d1d6191005a080121d104c94800e8392a000a01311600032088375900003480363a033000640330d8005a01ead40024085927b00015c80320810b79002d888012081040b0000f48016c6c97800260805a1f0066ac800c65086c005e08007d333778880660800e5d32319c800c1025dc009e08018fd0478d8805e587fc402760807861000210801a0802d9d005e9c80b2080006d692478835c08003015b2560800c08006839936f8801e,
  0x8000fb268cd4803008011f501848c80c00800119034cec8044045e440052100000b841c5080a22ce20c0044051a04003a0800e2f07ecf080180800dc9002220800609a442700000c810815975c001a0800dc700121080cc8bc438026a080040900913c848c080529300b3b480b208006a3003ac88012080bc99000ec4802a08008f9004050802008008ad0032b080a80800eb72cb22080465de6f400260219080022080018d080037101eead000808002a10095bc80ca08001e77c3aa08092080130d002ef4801e02b340000a08010a304932c801822b6b4001208084f70073f880840606f00012082a9010004a4808c0840417000314801c0800137017ebc804a0800617058898801c0b4090002404d388001e8961cc00960800c950392a0810a08005a701ed24868ec38190003808001af08001b70d9c41005e733fec002408004491c239c80140b3d34001897e5a400461d59c800a808000c5037488800e,
  0x51ac800a408172e7000a308078083561b0001c0800c08042910129f88084098e537000020806008000e91d28e08514559638012208016750271ac825208005f3004090810009f690000c020f58003e080904f0126a4802e0808ddf00d4a0802a08000e516d8d4800e3e5870004603927c001203b340004e5f399400140802777001c84800a2c4228000c1c1cd0001e01dc1c0056165bf800240801c1301bb608064262878006e168494003a0800aab001638803008000ef0800577023b69002c0a68e2b00001080280807673000300802408008331314d8804889a7f8005a08010730023ac80320f0a70030409ee380152520b14009c0800ec311b9fc83fc7b7f0c00ea08038cf0544608030080dd9b000500801c080b647000a38802a1b4914003c080010f0f693c80120801a2306c2888072080394d000a7480260815d730014788012b0b834002e08001010800277010d290006,
  0x299b8021c073110005c038b2802a408008050f1770805008000472a41308070080122b01f6b0824e08109f7000e8480e4080010f01aeb480282117f400fc4ce75c0042056ca00042080047f0081548080092957d0000448010a618bc002008015bb071764802208001df00bb98800629cafc000e562a900010080689f000e10801e0916c0900003c800ec61798004e08002951417cc804804ff040012080314b00a108800a08009ad00fc9c8032080cde5000130802aae5284002e080031d00762080a80802911001650801a080050344939c809404173c0386154138010047b2d800e012ed0801e608149530016e480041c56fc003c1875b400120984607000018803c0802da9000540803e0744ac001c5af6e4001a0802d4d007f7880281913b8002008145cf002968801608007db50b26c808408cb14003c08d196300006c80c808101590009bc800a,
  0x184974001e196a880026090917100001c8012080138b001e288046191ff40302086cfc10000c88430092688003c08c0205000030801208001af01abbc800807c064004806287c0234080b38100674c803647af0800068272e4002e080005308000ef33e91100121c1184003608001d30ac3208060080fb930002a080382063f000a80800d1f08b8208058080c3ad0011d0804e092e2df00002480147acb1c006a0800209008748804e08c3b4700009c825a084a02f0000e8828029f59800e0dbd43801620830ebf0005e480ac08000d32bab44809e0ce4100198080ab710067c0802a2250f4001003084c006009968df00002480240e1924001208000ad01a160802008001af00ad20801e082ede10000dc80040b06f400540812d9100183c802a080db910001e0803c08055e700ceb8804a080684b00a52c806a08005b31ad9c0800201fbd400120804c1b006bf880346624f000b4,
  0x1adf30003203ab2c0034080002b52c4ac8050080102b0021ac80ca14da5003980800b3f56ae20808e080d9c061408024cb0d046c80120670a8000637bdf40012086443f000058800a671544000c080028300816c80426619080008080018508005ab01a829002808598f90000d8800684279c0032081df810008c88004117f0000180800fef02793080020f3374009ac423a8000c317b80000208001cf0498c4802e080ba610049e0804203d6140006379290007a0a709c0028080015d00efdc800608025ab003cc0803652aebc00380800a4900313482521945400352084987f0002c4801208018e50029b8810202c2d4001e080074f004ed8800c280e6000440801c8b07a75880541c6190000c09bf1800b808a78bb0000a8808402ce2000440ce698003408209b700069080de6907740030080002f315aec80bcbb70cc004c,
  0x8000c502310080200801345381ac0801c08012b917e548803808019810f08c885b8082b1530000e8803408001990a02c08014699f98000665e744001e0e38f0004e08000b5080018d20a96500460800acf0159d88036080393d00062480080bd0ec003005320c00100802ac5019b24801208005b300c70880300800167829998802a081e3b90008f480428de010008602363c00b40805bf300b95480280803ee703bebc801208004190416b88018c3d128006c08079cf00a0e080260809b170045ec8052080c93d000150804848432006a208011a73f1734817008005b300274c803c0802333001cfc80645489f400440808ad700e5cc803609bccaf000008803a01c67400b408d238300003c802a30c5e8000c0812be30000c080680802ee70031f080360800e2145415c801c38d36c0012086b8f7000108808606ee3c00243b29c4000cb18e24000c0789f40028080926b0040a4801e029d480024,
  0x802275016e4481660800265158010805c080289f0072e884a45e05b0000c0800859002db8802e08018df00a254801a0800da3005948800404c26000069356c4006e065348009c0800167416540801e08005c9021aac800a08000e92321708008080279503742080427c7d94002e08012472b3e0080cc08029e90192d8803608089d1000cfc8096978e10005a0801ab9004eb48038080078d03e93c804c05ef74000815d7d4007c2e587c02c6021580003c0819f250002188010080dd890003a8817408001150dc50080440af1919000008802206cb3402be1ebe08008c0c7d600058080008313e8d08044080010d6ec37880c0080044902e228802a080017502215c806c08014e3013a8c8012080148d125458802202d5ac00182eeedc000608000590a8e2880960800b6f00c72c8056080041b0e27c080d604a7e4004204a010008008005ad040c30833a023c7c0032080064909ac88801c,
  0x8008f50ba15080382628a000040803d3300cd68805685d03c0028354fb4000278e76800520815091000ccc801a08000fb080074b012b01007c0800fad002bc880384182880018533398006c08000490a4c908004cda0b80012081fa870011048006080022d080023b06d0c9001e01e2340084349fa4007208093970005d080140804a570036588094080003b04b7208014972968003a01ec6c01bc0800a31004d7c872c0862a400de0800eef01e948802a0806b930012e4805408005cb0c723c80200803995000e748090d25084003a1a08680006019bb4006e0800c2f020f00803c4db6780024080023300f3408006080b5ff000e9c801c0804997028f74806e08273d3000260800c08003e508006d3003a49000c08097b7002d10801e08d4fc002e080a39f00ca68801a08000950ca2dc800a0802ce304b390806c0800287007f38801402ea50004e50db9c00180800bfb0205c480facb3c1002ba,
  0x595a0000a0809b9f00360c8042080098905023880c60800cf100197480020800d4f02f07880040905a9d000030803c02bd88003c1000035a326c0801a08080e70027f480040819d050008c4803c08038990005c480020800c611d841880480801a35021f28803c08018d70c3e8080344190e80012080063d00cfcc823c04c634040c080279b0041dc801e0800071059808805408007cf01f380807208013671be58c800e81b08000ee080011b0374c480cc39906c00266a6b40002e08002bd025ac4803c1a508c017c08003b908005bf0072a5000a785d6000200801f9107a8a0803097cb400010345de0005a080534501752c801a0594e8000c01d3e0000a0ac73a300000c806e9e9fb0001c080178d001248802018a028006c01c520044a0800fe900127483ea3c4b2800dc65874000208b2c80004c0800115017cb88018085cb81000048802ab8b06c00140389440076,
  0x801b41008ae080be09652f300002480b406acbc001a080d5490067788088080069d002b9880300800fd12d69d8800c080011904d1c0802006bb00001c051978001e0801fe70afcbc80120ce9b800020895daf000064803c080aa3b007a6c80e808026ef00129c82fa08011e7027d9885fa08f2807000024801801d91c003c08110870050ac8006080009d080018d06df810080030c800012091fd83000014801e080634100032080400801a7d00ba60803808002f500c2b080120846ce7000274801608006a102efe0802c0804ee9019da880360b98d3b000004802a0cd078002a5f243c008401cdd4001e08014e7013750801c080076d0dd9e88024081790500015080024f5254007808062d500669480180806c31001ce4824402d32401c82cdd8c02b4080041b005f5c800c0813a69002e94803a04ea800006020ba40068235d7400c003f514008a08001b1013db08030026c5000300816100078,
  0x802fc3012108818c080071f003090811a02414403b677dc1000340447a8007a1b6664002408032f9007f6c800470176c002c080759701bd9c80280803a4b006f9c800c080006d080055d04860d008a0803d2d0018f0800e093105100001c80588435dc0014080089b005bf4801803890c00041792a4003e080024b083ab88192085cf51000094805817514c00440946d4f00001c813808058970017d480b4c218fc001604e2b8000624b3ac000e38cc2000660800e353f28b4804c0800527ab6d8c8030081c32b0000848078089c64001a2882d8001c08082cf000c00803e230cfc007c02a0fc025a019e88004601ac3400180800425005d5480140804121000a84800a01dbe000540801f670bce68844c08008ef044ba080ae0818b590001ac80461add98003e08001e708003e50186ed403a0800abd004de880067ef45c001a03afd8003c08002bd284bd08018,
  0x801fbb0021bc8076080015d041eb0801e08027530025bc806e08000c701e3e8803c154a00000c0800851006f58803c1a4530003008022e50192d0805401e9b800240805d550029e08046080029504697480260800c31007f18802e083ba1d00006c804e03939000440808a41002468801e09a36c00840802329016a0c800a0801bbf00c63081140dd53800140806f65000220807e08118a300031c80f0080c1cd00288481ae056d48028402a9a001b008074ab00028080900225a0019e080017b01898c801e0800eb10039688004135de00032080214100922480f0080661d01ce74802a0807b9b0135e8804c19a370002c08000710c8c18804c080007f67584080020800455007754800a08277f70000d880260811ddd0001f4805e4406a0003c0807991001b18804e08010f301655480120807303002328808408041e7001b608048205a70001e0818e1d00246c803602431800e603084400cc080e6f3003d64829e,
  0x8025930006c0803e02dcac00103e65d4006cbe6ddc007a3338a80118056b08000236706c00242028ec0006080099b391370804c2dccd800300802531002298803c080667d00eee080e6321e5c00220809c670001b080120365c4008608001fd030a60811e04338c002c15a27c001818f9f4000a02233803ce315fd4033a0807aa10188b8809675d23c0050080047f02197cc006040120001259cd14000608e63a1000010802a09175ed000014805a08000e501f2e880340800191023c40804808002cf67605080120819d8f0020dc80b486427c0008081224d0029a4801208013bb0032b0803c083ea83000478803c6b72000004080008301b5b8805a17492400080800b2d033b6c806408013ed0289ec801808000c7231ce4810e0801e9508a960809e03628407060802dc507f69880cc080016f059040804e59e8fc001208017091579808002,
  0x800841cfe5a4807a08b0b5b000070806c648e08001c03e6a00014081188d00123880520803307003ffc803c08002ef1f395c801e0804ad5043260806208118ed00253c80543a1c5c001601fb480012035f7c003e5ca5d8005e080062313dfac8006180001126496080380800ef900221081240cf6d800bc09a01002dc0d7d88006a080667300078c820a0801069007710817a07f1c4003627d830001a0801369036e9c80220539e8003808003550f18f88024080023922d0c0c04208018b900233c807008009eb1ee7b480c608000f121ce108030080127d017c10803e01c0ac0012080c59f0082d080540801edd000ce8803402484000b00800119052c6080184628b0001822bf8000100800b032d7ce083140ef6d8042a08024d70d0974805a02ba10000e0808d79003a9c800604bbd800400800133080025702ec0900fc0791700062088117b00010c80241ecefc0022,
  0x4979d400360803e41004e4080ac4fdb98000c0825f5100009080420800c950127a4802a08007db14089881e20800137902174800c35b544005a080015b0353c880580466c80038adcb5800280809787002358805408a783d00003080bc08003050c51e880dc01b120004a03cc1402582b7e5401f20250b800880810a8f000228806008058c1001ea8808a4cb12c006c2cc8ec002a206f58002a0800dd3033f9c801e068f58000e1d372c00ae535d20004e08018c1025c4c8214c8211c0030080a7fb0038f4800c08026f500ba6c800205c660006ad24d1c00300800233007854800c883bb4001e0847a17000078805c9bd0a0006c0d07c80004080049d24ab00811404021800180a5df80006080148d00e484801208013c30392e88032080de4f00018480cc08008bf08a074860605b5100036080728f0005a48064080b989000684800c,
  0x80016108c36081a20800755002cac803c08069830016a4802602ae18002a080a9eb0010c4804c02fcf4002c080061101b764801008008db18396c803c0d2b4c00780811aa100258c81b0080010f01b4a4817c38aa0401060803d9d00892882a608000ef080018d01b24d004a2e71280004100001f08000e3160141004808071fb000c308002053efc0060080211300328480181ee474000c71563400ba065db0001208006470083d4801e0800071080008302165100a0085c8990001b080848468b801340800d3f0042208010080ef6b000300801401a528004008150730000d88038dbcb78004003a9c8002008249b30003e881d4082d80000608009a907273c802803282c001208016070aef00802467a3280072dab2fc02f00d6ec403283aa154001a800b30000c096374b000028800c2be14000d00800043080045d089b21003c08001f373aa788048080079d0058388042256f8c0074,
  0x80c92f00194480620d2118001c083fd0000c081d891001158801e0800cb913d274801805ac24019a0801c4b034448801c080184910bea0804230e16c0074082201b0002148042085b10000a0f2f9400200800bcb0039148012082e0d9000118808e51d83c000208252e5000308802488e410002808036370021c0803c0e64d8006213a75c001808008590050fc80120852525000230803008046d3025330811291bccc004802a29400120800a1f00ec88805c08005094043c0801821707000ea01a40401840800065707b1481d60800827db779882800613c800780800a85003e58808c829100005408000c7018b488046080d15d0009848036082b3750000608006080c99d00141c8014080511700cd1c8004ab2e14000c08082f9000a8c802004a854006c0861a450000dc807808023f3020bac80340e65bc0032080d2a7001058801208000e308001eb0286f500f4080742d0008c480e6,
  0x8a85400281a1ef400ae280c50000608021e502682c805408008410b4abc81b6498f3000bc08001a319fc58806602057c007ebf5490006008079670004d0808a14753c00100815bb900039c800e0805f7b00038080060cf6940018860b0400280800b57004c7480fc080b6e100251480360801c2b0127b0800e029f44008a080005902bca0826a080b8390004ac81440800dd549b15480527f82a0005a08006d300360c810208000f10b2788809e08020b90d208c803a08000ad08001b701aaa9006608592c100003c8020080121f0010e480100807e01001e54804a0801a230368c8808e0aa7cc001408033670060dc828808003df00d60c802e0800bcf8d54488002080067918cc34801c08006df01ac6480925d611800e28df8c400840801fd312e5748014080962f0008ec802808cafc01b808003a958031c80e408053f301048c83a60801b250040208036080079d140f7c803e5b79f800040cf8d00012,
  0x2ab994004808085fd0035c48014519a1c003a0a4010000e080f2b9000df48004348aec009655362000720ab6cc000c58ae2c001e6b0718003c5897d000560803b81003fd4801c0800515003a2c80380800a8b001a0c800603f2f0001208005fb080069d00473d000c08000b30c96bc8036080344500e668800408292000fe080d02100037c82ec0800ce33729cc841c08009ef370b7482c4165274006cb3fe1c002e09dd5800062d2a6c001408020a1101774803a08a040500003080145059e800160c06fc001208098c300031880203c98a8000a0802d07000dd48018318294003208125030012d08028080015108001e70171c1002c08007ed006238833a08006f10b7c5480306e9b5c00060802f6f009ca880900802e57042d98801a07c294005e08acd800f625de5c00986ae44c00a80f7acc001608023b100d3e080c80817497000230805a,
  0x280000350af00805a06fc0c000217d278003c0800f4d00c41080840393b80024039080009607aa1c004e08006df0041d8802a0800199080087100c8b500760350b802e4080007116eeb0811202676c02ea0814a170003c880b808006ad035e38817c0803e1105801080060229940054029344000c060eec00420805d67001400802231a9f400065dd590002c0222280028080a40f00ba4880c60802c17081cfc804e08003a10826e0805408002650069a8805008014b10035d88064038d300024019de8004e080684b007524807a08b4cef00002880cc080a3790012e08198080524b0087708006081eeb100010c8022080069d00cde080304f9980002619077400160744780018082f7a70006a8805a01b444006008082b5000834800208024170026e08052020dfc01683a17e406260800b93019b20802a080241903e7c4802806e3ac00d20cf558001e,
  0x80d2650002c08018080634300c1d08046080183b07794c801e03ab480096080024123aef4805613183003660310cc0054082ee6700014c800a04a058005a810a1400422351d000024ec2e4002808000e9080031300fb050036089010001a080041b02d8d4800a0741a8000c080029300e2508038080312701f820802808015c50039f0809c080504500544880a8087bd39000048805c08001010697f08420080015d07eef0802808003b300708080120851bb900006c801a033208006a39141c002a08000df21360080060800a8b003984802c08016a9000aac80b4706eec00640804d0f0009fc800606a9e0003e08052c702fa9480a00802d61008dcc80e60970567000028800c08006830fb7408052050e5c00300803b11002e74822e080830b0001e0807211d96c0180739bcc002a21f7c8013e89fed4009608000a7031f80803c0800e3b0d6518803608015830303b480140802da90203e4803a,
  0x80092f042834800e955d900016b4747c00022e1e00003008007ed095ce080404e8b2003d8051150002c0805b250004788024080c3170010f0800c08017ff009e48800a080004708001330a599d0002118ba000948aa818002c478660000683bef400b208004459d4f70c02c0dcb9800ac080ed55000c0080126f42b400240801c33005ff4800e08001b700dd4884bc08001cd026e0080360803701000994800a05ad8000200800293025940805e2c5fd400301268ac008a01a130003c064b18003c0803d370005a08026080065b0ae64480f00b0ffc03542a8014007c0801ebb00e49c80240813b2f00218480180ba2dc00380800d011b6dcc801e02675000184e65000076080016722c80c803e080214f0027e8802808060df00d6c88024080018d03cf00814a0800cf138aedc821206b008016623718c0038082661700064c810c081d8a9000e34801a,
  0x815c79000b18803c6abe90001608000d30772bc806cbd3b340086080006111e0a08042082c71f0003d4800a080ecc90008e880182827680042090bbf300003c81e80800bc30e7bec807064260c00b468fa240054080232912bcc48072065a30007a5175d400120801ec7033fe8800c09bf0000460801d7d08db1c806808000e500ff7c80a02d5e14020c1e8aec0034046014004a08001617eb23080121b3c7c00ac0815b150000e4808c0c43fc005e080679100ba00805c0953a80072085decf00018483660828c7900008880460805eb700cc3c802464f5b4008ab83410002a080092303026480663ff0300014089d50b00008880a801fc4801560801a7b034034807e452710000402a6d80062099f1f30000148028080abaf005064800c080599f0173648032082c513000a8880280849ab70000d8802408001610185408048560e50028209f5e1b00000c81b0,
  0x42f7400060802f4d020f08807c04a910001a0be30c00a208079570054f880160800f5b02a6e4804208000b308002ab065fb900aa080760f019c6c812acfa860001a0800fad03b234822c080214f00cfe4801808000b34de8fc800e080b6590001e880c40800107023d00807e080e37d00030c803202aee00048032510008206dbe400bc046744010e0430580094056fd001ec082fc9b0000788036040dc400260801dd700f4c080300800755088d6080b4080b1a9000d48801e0a56a4000c0898fb1000074803408044c90032f48036026310001e0800b29043cbc81321445d000180c630000063bfa6c001a08079730010408084080819d000338801e082382b000b5c8160cd3134009e44d28001020826dd900042480160800a579c9ab0801408008e10060c8801c0805eaf0002d08020396f100058080164f001e0082ac08221e9000408835008125db0033988024058e40000c,
  0x49ce9400180802b3100065c80040801837031b6c803208008ad52e800804c0c6d08005c080002b9bde30810c094248004a0829ad30003a48016080364d0133c8804209405c001208008f501d7308014732b78002e0800bb900612c8008125efc000a0800fd10011b8815cb15670023c089498000601e5fc0052080080f0044e8801403548000040800125080042d0103c90090080048b006d9880d4b82130009674b0e400fc0801a9300b6148060080425b0020d4813808025bd0613dc80dc0cea5400483764ac000c0803b3900393c805a1000035ca3ba880b40800119a148a08054080136d0033d8804a08051f700722c800a08021410018f08042ab4c140002243538002abb2a64001e03452800520816efd0005ac806808006c51dc944810608001f3011d78806808158690000f8800a641c04006c08052ff00924c81b8ccfbbc03280803a79000834806c17a75c0038,
  0x813b8b0011c080300f616001180804c330029108002088b45d00001c8058083dd9f000144801a661078000408048590015c080c80800257021cd0801c0801a51000e888026085326f00018480060487a0004c08008150ddbf8804e0b0dfc022a5d2978002a080082900352c80460807fcf000cd880680800c410cd0e8802408002a1080035f013721013e10d7bc029e07be88003c08012af0018908006080c8390054e4800208091bb001720803a080266506c57c80602e5f9c00120801bef01eb28806c0800c5f1a8bf0809802560000c00801393008a8080966ac6cc001e0800955017cf8814820620800323ed64c003a08002dd628b30800808007571490e08010080ff07003a80803c080083f0626e8800808058f900081881780800a7b0015788072080019162e71c81b808007eb6832348012023b900070682e300084806d48024c191d9002f008322070000d0806a0986ac0032100000b08001fd2cb61900ae,
  0x1a6f0000ee08010bb007cbc80200c3ca401da081f9090006708006081c54f0002fc81200e81a4002805a7a4004e080337302d4388012080023903576c80480801529022ac4803c0803af301287c80300802ff90079ec80680521cc01320440f800a20873b4300017c805808407bf000054800c0801c550035ac8078452d9c009e0ad500038e1ba7ac003c40e0b4005408003cb1d77ec801a3dc33000460812e270002048086081482b0000e8807609e46c0098080081500275c817e080621700a020800e13b4b400520800d03001860803208018d7001fcc800a0d4148002c054a700006099bdff000014805e82d80800362c0d240140a9034c02164540f000880932a00072205e6c022e080001d0e196081700800da3431ec080180275900048c3ce80019008013af0082e0801208017e91443fc800c08096d3002934801208004692475008020,
  0x800fef00b824800c1139cc008a08024d9000e38803a0c1314046e089eedb0000d881ac08002830241d08070119eb000561c1a340048234d1c00280801e3d0d90bc80360e596800140800d3f005770801e59368c001e45669800c439b9d0012202ba84014a080017512dfb880ccb1458000640b98f80042080103f28fa64806608000e30bc1a8804e0800a7b025a1c80bc080bd61002b94820e0801f970eaa68808c0806fd70009a081261e9334009a17dc600012080097102d12c8050080e1010019b480ee080b71d00150080480800e2f50d750800808001151266e080220801b6501400480500800cf73b8cfc81c00802a8b00443480c629151000020801a3500f3ac803403d6d4000808002d700c3dc80a80802287028b348070021cb40012080006508000ef0269a10174080187f000bb883980844ff900011880360b26640006080043f004790801c072318007e3ee1dc006e,
  0x8001df080024100b0f500c208002bd00a7d8813c08003fb06c2a0839003054002b4080020944fe48808a080052700690480581b7bb4000e3848c8000a0a32c4f00000c801208010851362c0806208032f300062c803c05f12c00040f348c00500803b590038248012676e28001ebb332401ae01dd60004e080051701e30c80184db2e4000810439c00663f9e98002e270f240050080562f00422c80b803d7dc00ec08004c148c77c803a08000710e5a4081a01e2d800268080067f00c030801eb979540018055254000e31abe8008e080155f00102c802a08c65ef000018803e01b32c001e03c20001fe08128e100244c81c60825feb0000d88018115cc80012080026b042dec801808012cd107f4c805a68c340003809e6b0000a080f4bd000a14806c08005510072cc804a0769f0000cd50e78004c7597200032057544003c,
  0x612c4000408026c90607a4805a0801fa503b0b880540800d81001ad08128069ac001000806a690003c0819a08001191f831c805e165750007e0767dc0026055c18000c080a4ff0003708058b766c0001808add170000308066083d7b70002f4811408002c535dc0c80e00800a4004208003c70f49e8803408c23230000308002bb118c004c0e496c015e0d08b80202085ce4300015c8026a2bfa8001645c4ec002c0805ffb0017448006080d5b500240880cc0802867042da081560800c6d00b464831808031990026bc804cc5f8bc004208001a3129a68801a080045533523480520839dc1000090801473c708001c0800f4d18b19080540810d9b000138808c0819b730010d0803a45bfac000806bef40036a4c5c0011e16d6f4001ed48de8002c84a45000b2bb953c005c08027c50083ec804608003fd2852e8804e05d1a4001a080317f0051f8808e,
  0x97058002417fb40004c0802383003a988020095488005208021b306c2f4801e581d48002c08020c5063ad080a20826d890000648072080058120c2e882ee08001010918648076525b40010a081a64d0000ac80ca0835b7500025880445acef0004605c874005c566f6c02a0099d1c015408de5cf00005481320800115051780801e7b8274000224d4c000d67b6e64003004e09c000208000c5080015b02ec91000a080762d000a748018080f91d0004a480240800e2f0051b480742a2f7400840885b7d00004482880800a2100373c80280677dc00bc0800e5d103a8480160800925031290809e2e7d1c00600929fc0030080fa0700079c80d033f0cc0014080085300d87c81ce080154300a1b08154080004f037548803008001eb080043f01d6290036d3e72c01ca04b7480048080279b001b2880461f803c0036080003b201060801e020e74007e81a278001a,
  0x3aca8010811c8e8000c174ee0005208000890503f48132080d6610045488066085568700021c803c08105e30033cc803018bb14002a080010f5b2de0804e0801a51023c4c802058316c001c0800b1bbd00b48018585abc00960807f130043b0804e08006830893dc805408011813c9a44801e0801697001a10801e0ca59c00360b5a2800060800407062d2480560800ab50136f080526b232c002402328c002c080130706415c80100801c190035dc80200856d3b000244809a0802e7f002b6882ca0df71c014053506c00060801e01000c2880120803707005a74800a08042e30293a0807446a7c8003606cc74006468b6d4026c193f64020808035bf00fa2c803e0800bdd012560801c08018f50017588030080540d023898804e08003ad06d2fc801a0805215000dd88042084294f000064804008190fd00135c802c03bfe4008e0800025080006b32fa01007a79d384002e08024cd000b108014,
  0x80417701fde885dc0304b000200801999008630805e0935e2700000c8096103f0800780843c630002b8813808016550215e880485a77e8008a0800e5d03a32c802a08037a9002d30803008000a70626108026080083300a2c4801e0805c05000f8880540803577017ae080487703500082080075703af2c8006080d44b0003c080080806305000fd0803c080580d01aa888018080021d2efc78806a3b1f6c001a0805579026c8080b408023ad0549588006ad438c003a08030bf007248803e08005bf1d117c8018062bcc002819119c00780830cf100045c801e8d9f3001084ac520050c081f8cd00066880c001e698003c0a469cb000010803c061bf8001c08093b50005a0801208014e30118448024082b085000774801408009ef01fb34809405bc7402061b1d1800a20800c5f003acc80e83afefc003264bce00004081ffa50004c8801e080013708003130112d5000653f9100060080351d00771080a4,
  0x6c03d8001e0800aa90065ac80960809cd90005408014abe4c8000a3945fc003c03decc00600813ecb0000e4802c1ffa5c00240800049080060d03d3e500180809f2300034c800a080b8f7005ad880201accf800121909b4006c06e9ec004e08002690112f0806a08001e70cb904802c08011691616cc805e08011830111d88002ab20cc0012080afd50045808012080a1fb0020e4806c080a3ff002284800c08006c50079f48022080b75500013880500256d8010c71181002c467a688002a213714034e08006830026588024082cac50003308032ba8a0400300defac001e02155000d2080139d010124808a08004b17b31a880040829dd9000090801e082e8f50000cc808c023c2c004208016390ac328800ad6ee1c0048080438d00066c8048d1fa6c002cbf63e4002809ffb40042080016700cd98800e41d2ec010011d48c00cecb890000ac,
  0x802e37003ec880047b3060003e11615c011808001010103a481ac0d957c00602514ac00be080096b05dba0803c08037f1000738801406b5c0000a072054011417ac54001e289518006c080015d077490804e0e0e5c003218aab0019e9846f4006c0e1614000c4e8624002e0262c8004808022e100cdf8810423b3d0006c56c04804620d42940150080b6ef000a0480481b772c00640800e1d1b9e648008276f5c00227ad22800440804339000460804608003470af71c805a080038f1fb8a080360a0449700000c80140800eb90c3674801c13f50c0012080064db143b080540800161080022d050c29001e080d6af004dac80420801b4f049098809813e7b80012ae0ca40052041250002a097c18900000c813a21aad800700801e071797d882c408039a10013e082be0801acf0263f4828e080788300085880080676580028,
  0x22ffbc0006447b40003c0430f8000e099254005a080040f01e748801c10e9c0006008020a109a0808006844adc0012080909d0003f080740f3b78002897036800de0800a3900227482fa0583c800b603d094002e08001372fb3e080028698ac002a0802861000778801219aa2c001006669c0002611c00001608009d9004494802041656400ea08000bf08000c5120dc100045381b800440802d07026a70804e0802fd1003b0c8070080006b08000b50e4a5d000e08028bd0017a880b808006d9236bc882840800607002720835e080657d00e9c48012080565f02214080928abcec01180cdcec00180800edb3c0534802002417c008201bf48006c08000590e7c60806c12d24800aa08039b300ab2c815c080029303844c801636e9d0004a080a1290011cc801e0800287005d408006080794b000884806c5d649c01a8051954001a0a7d7630000088258,
  0x8001c9233678801c080009d01d880804a5ff114001cb8704c005a0800c5f1a49008084080004f080013d03c1090120311328003e080b3a5000a2480040a5a86700000c801a03970000182081b0004c0802755016ab88008080082100995880880802a6b020e0880420a814400500421cc014e080044322c9f8816a1ec29c0148080017b2599bc8156061e18007a4d48cc001cb20aac009e080050b0030a081d8080002f0ab63080260802a1d052e4c80fa08039a70003f0800e37c03c008a080118305b7c080b408002ddac05f880a805324800403d3ba800500800065080011b14b029008848f498003c0800301007b6080aa929dec00164c9aa0000e228d94004e05a2d800ca088ddc004a0b4400029e28fd0400720800b5104d9a080300811a55001680800e0827a570000a480c4080002b07029c80360b187000180800a2132634080142d0f9800a6,
  0x80003d08000710429314008080002bcddc0082520b60740006080003bd151f0805e0801ddb0f2f348056080066506eac8802a968c5c003a080d2c70010e0804405ff680216033d1c013610000b5121e00828a08666c7000194802408001990800223010715005e08003b9051558802a080080f008f64801e08002810fde1880324543ac00221ea110000c02b45800849c549000060ba204001a40e1f000060970e87000014803472303c0132099f18005a08047fb022824837e0df2a800de0331140056080052f00e7e0801808058bd0002f080062d0c1c0016080121d042b8880202d3b180054080281b00f9d080465952b4001808005cf7953b48080083c8f9000064804804988c00fa08009051f101080480285c00074029c980144094017f000010803c0726880004080003d21baf080840259680230b3b7a802a62e53ac001610ec30005c,
  0x8209dd0006908062bbd89405ce08569cb000030803c03e1180060431b380014080058101351080d2c54914001c080115f02361c824e0801a4d001d7880fc0800a3d4683e0801c08007f7003768801e0800175016c8c80023ef0f8001e080051b002f6c8016080cff7005d00800cb2ef180012be17e4002a080baf1000150801425f0d8004608030950026dc803608009a9019bf0801a0808119013f1c80121989380114080406d003d1081548c686800f208025d900959c80fc0800d8d3656ec8010080de5900537c8006083a7b3000360801e080439300345c8006081d41f000168803c12d860004a080161b08cf24801c089dd0b00002481fe08ecf6b000018803e02514403fa08000c774f02880600800a67cb038880200e3be800360808c1d00e4ec801e08007db01808080640b3fe800800805d5b00d0a880160e4114003c91fa940030075c3c005c176f1400429eaef80034,
  0x80050b08d11c802208027b3014ec880ec10739000dc080008308000bf2a889900860b43140036177ca002e6267dd402060806d4f016528805215b364006e08005952feec8801847e228000408000130bc970801e0800161555b64801801cbe40032b22bc0003408005810029288054057ff0000208004c177e64c804631db20004e697f8c006e0495680046080236310992c809608249a1000db0801a53be9401300800829003a1481e21608c800d01e2b38020c080295d0031a0804e08001df00f62c81da084904f0000b0813e081348d000994800cb41e74002e0800013169c2080480a4910008c9dcaa8001609462c002411c5ec0018080010701038c800608000e30800257037ed9006eb593fc0016080024104d34080320205840012080089f2e4578800a03357c0066080130705a67880203b03180064080065500c2d0803806f5e00028,
  0x8540590000b0800ac1dd54003608005bf01e990802a090c7c5000054800e086f6890000e080b43201c801b4080014b00ce1081d40803daf03bef8812008005994c25e880120806811001c14805008000c1028bc4800c53f23c000408000df12729c8042080199900294080026e4fdc00880822e190002dc8068087a6ab00002c802e02e500004a11c9a4001e08065570056f08060095c79f00001080220c4f14010a04c0a801f808070ed000748838a080079d12f52c80d68a55f8018c59823000380503e0006a32d3cc006e0820027001130801241f5c4006a08dcb0d000018800606ec94005c081b8750005ec808208001af08002570370b100260dc21c003a122a900054d57ea8003e08057230003f4805e08000ef011790800c04468800020802cad035c74801c0800a7501746c80f0612f9c00021dbc880328534cd800182138b8000ed9379c0048,
  0x66fe40054080020b253fec810a02a1e800720aae84000a080008b08000c14edd710038080da9f00014080be08015430455c4801801da8400240800295020184802a08001b1060588801a0c733b100000480542c336c002a080031300e7e8801c0810f7500075080302933d0003eda743c000aba02a000064f1e5c006624952800de080143b0082ec804408025b107943c80400802a25001d04823656222800e8133de8023012a738006a233d24002035a8a4000a0800199080048102c4c100440a65ca900000880403cb6e80030080003d0c6318805c38e2e0021a3b991c01100800d7902c7bc8030084b8ff000064801c0921fc0006305cb8006002ce9800263c61cc0054810c34002e9e6118000c01ab80004403b5b800d8081ca0300015881c20835af100004480ee0800095080017f1db6f9021e54e47c009a5eeaf80014,
  0x3861c015e08015c101fcc0803480b48800060c5874000c080cce50022ec87020a84b000060800a3d00792c803c4fbe4c001e080016f059f108032081267f0001f480580a2f9c00200804f91037834800c080f2570059b480600699f4000608028db000e1880120800dc70304fc80c408000b504ac9480680e10c400960802fdd00b690804e2db89c000a08017770a7b20800e092da40004080002906824480060be47000920ad6ec005ab5538800126ba8a40054041ac4005a06ac5800de080066577d07c804e080169f00f08080240819a3f000b08802a080a135000b2c80126a91c0002e0807dd5000e1c80144b3c4c008808001d300981c8026bdeba0006003e720009c02e1f8053a080040900a84480180950e4014a06e450005808000470f2d0080300811c230020a08024030d98003008036050015d8806e08168f100289c801c,
  0x80066512d7c880780489f800ca08f10c04be047c6801620807057005c2c806a02c7c000d8080138b214410803c2fe758001a17bed4005a080003d08001250659f1001608088ed001e6c80060801003001e18805438e1d0001a9aaa04002408053e90002b480105fe9d400320a69f0002808006cd12fc00807808009eb0031b0802c985928002808004b1239508800608c48cb00003c8026080629f0021b0802806a74000200804879003980848007bf80032a080008b01d5e4806c080ceb7003ee48070061c2c001208005090c83708084097607d00001880500801c4b052c4880060ead6400220800d2b21ab78804208019b50250ec8050080111507067c80060849213000098801c0806065014a30802a4c1574000808062270030c4801c08009ef0043bc80260b72f8000a0822555000144803652c1b8001e02487c000c0c153c0014083ef650000d480760223e00012,
  0x8309bf0004688008082f7d90000c880960801fff0119a480340382a40030083304300038480320800a810023f0805808002c5061c80801e08024cb00066c80240bc97c0012081f2fb00049880ec02f90001240806ff1002c888020080148d009418825633e8d4000e04ff70000a0800c6100c08480120807be9003be8806608c412f0000548126080481d0007e08056080238f007c1c829e100001363c0a881d00803833000c8880de1c02140034362b74000608033350019388020080532300f7a8801c03b0d00032731a6401080868c3f0001ac80be080043facc2c080a2055fd40036c3423000321e5eac002449cb5c0060052a6c00120b4d0000100800fe904bc60800808013ff2196b080100800a633fa170804208109f70003548012044f280038080163d1312b880063cc9ec00a608003551287c0802a098510700000c80840800301006ef480180878ee900008481b80800ceb0462dc8036,
  0x805e9f0065ac804802dd5c00140703b4005e04ed800012080b393001fbc801a0800bb901eec88042084439300016c80040802ac5009e948036060c30004e08002ab06d8e4826a3afec0013aa9de1c01ea083f9bb000048802608000c7080024b028295000cb70c7400524d6b50004e080031d08003b30049bd008a044ac000120803d91031a0480140800af156a4fc80c40800b2d004914808060bad4003a08002dd15b7d8800e09931c00245747d400545231b40022080737f0022088074080160f08edc0838e0c45fc00c202dc2003a2020b7c0006047b70006a085261300003c80bc080f233000a0c804230aa8000060801a4d21c17c806408036b9021354800c09d9afb00000c801e16edf8007e0803ae100af5c803e0800b5d087be0805ab0f32400360800f0b009040804e01eff4000608000a7080014b026019001608001cd40b47480120318180002023bcc0016,
  0x80289702989880c0050cb800443a70c0001208001070abb6c8028080063d01278c80020801b73000b3881cc7439d0000209230ad0000448036101d40001612627c003c080051b0249b480020801c99000a88815a08115450002c481323d728002300abb600310180001308000590bac0100020800035080003bd87fad00469a69b00014a0a5780034080020b0085e0802acfdefc006c0228fc003e1000059080006507ba59007211019401680802d0700091480280821c47000c0c803c080625f01ea74800c081a4ad000b7c804a51c130002408000672471d8807c0b43300090080029502c610800c026958005c08003550c3620813e05242c016802c164039604e1e801c808003b90bf488806c080138705e000801c2a9d38003e0e3d04001c081430b002634806c08070e5000e64805408018d1001f4480aa08093730001c080060825c9100054480700803fbf00bc34802a08004b10033008006,
  0x80028101e98880120bd34c005e080059f002ec880740800acfcab1a080ae024cbc00580803b1102b41c80500840d4b000064801c0802a9d0006b480203ac834007c088d04d00009c81a409dbc7500000c81a008057d1000c94800c0809007000a1c80a8cfc31c00de0a25f2b00000882d004694800280222a8004808008331c9188801a08191150003d4810e3ce5d800169488940030081c4b300099c801e0800463004b00801807fc50003c080032b9205c8802408001f78fbbf080e408002a10193388036113c04001a871ac8001e08004eb7185d4801e045c5000f008007730051108354080049300c23880283b2f68008601c7e403a208314030009b8828808001df026848801c08d540003e49394c0010029724000e08059db005d68801c08055b700f2d08012144c0c00060444600008086ab790001f0800c08012b90e6338802e036114000c50c0f4001e,
  0x75b38011805290800660801c9900585c8032a664680022028efc000e080565f022828802402ce10003001a75001aa98c0440016080c881003930801802fbe0003808000ad028550800ad3730401260e40f0017684b64400c40800acf00653480180895309000024806e08003a90137f082200396f0020608098c9003d04801e0b8e9800fc080015b4293b0800a45e1fc00ba08000df3385f8803ca3b87000360800223080046300c505002a080503f00039080080819ab1000740803001a720006657f73c001c0f35ac004e02e440000c08009f50026e880d4080091d002680804c176b08007420fe00016215ac7c0060081177d000db4824a2ca0d800a80802291000ee880ce0808c7b001ccc8042082efaf000668817e3e783401c808000f10224f481320802d7100181880440801f5107a900801c183288004e080015d02cdfc8002,
  0x213e800047b7ce0001401ee18002e1ef9fc0048299ba4002008001330dd2f48034082d2870001148030086144700027c803e08038dd00090880100800071066fa8802024cd88002e06585c009208024af03a1a8804e0805c7500badc808208022030922f886de56016c0018078bac004ad21208000603a4840022080315d026178800e066a840016080169f001cb0800808002690274608034086bd890000a8802c58fc60006a03531c0014026dc401b608028df005a688016080fe4100039c801a08047510151a880280d3ba8003207ba3400b808e929d0000248092082652700019080a2082d349000b3c8016973c20001a65570c009a0861d8005408ac55b000090809c08008c3040ae88030080cd3100022880260801c3d0055648018169c5403b208006490092b88036081f4ef0007a480f808001df00951480d0080024b02e28480c8080026b086c2c808a,
  0x800f25060ffc8080080933d001aa4807208003e51ef4e8801c116490002a60c30c00bc01e8bc00480801c8b0018d4800a08001eb0941a0805408187d9000138803c08010a3549d8084580df6100052138324003e0801a7d01cc30807607cbe40188048524003608001eb007348801816c91800120801d2300bedc8046174378001e08003b300c0e4801e080d0bd00537080cc08727d9000108801e0800fd100a50c800e0800c251e610080ac08005ab54e4a880eaa607040056080251300296881260800d0f00247480180800d21013d2c80280806d3900129c80420801d4b0c0d988062080102b001564802a0bffc0004201b56c01c20809241000a78862a0242440022060d2000082106b00048255980003a08012310e11a4800209c774f0000088012080001d080017b6137e5002208019c70136e080240da778001e28611c000c081f7c90004a480422ba28000960800281080044901152d01d6,
  0x1d314001e0836ca70004e880240800511c32a808034059d480038025c28006608085d500143c801c080124105520c805608006d315a49880d60803e63027cfc8014083408b00054480e808001010dcb54845e71309801420801bd7113a3c80360800683c7474880440801d3f01b820800a080046908af3c80080a21ef90000148052042dc80062080011b080035f04630d000c08001c9016324801e08081df000ec08046208854016e0801bef063738802c080121d005d8080700802ba9000720808c080017f08001cf0b976900600800d130066f8803608002570ad68c802803e67c0018b284bc00d20e617801f40800ae71110d082d024f8900144024688005235304c003008004d502a804802a0de6f00072753b64003609d680003e080ba7900118c80040804e37019e6c802a03ef580026080005902e444801608003ad0101d0801801b900005005c02000a81f3b70010008001bb55c7708072,
  0x8000df080017b028355004c0b7bf400721662480092023c540060080119b170804800c08060cd019f84800a0729a800c0080007f02f17880060800557003534804408063c5002e84804001b83400780a7aa9500000c801e0bc628001a080275f0006648028080016108002590539f5003e04e36800520800a210c06cc80260804207052b98801c84273000681ad1c0003a08003d11f917c8048058e5400a8080041b080059300ab5540440800bb746dbcc80ae0817dfd00140882c2024f8403ec02ad9c02e00808d9b00504c803e130e70003c082ead50001b88028080010d08002870544990036b9a5c4004e0807f6d00e520801a080057702c8c4804c0800097080033705775d000e0821c2b0003f8802437dfb0001c22db68005a08023ad00147c802a175b3000180803d1f000480800e028a84000a08112270009f08002057fac003a081e515001788801a5e9e340096082a343000ab8805408ae7df0000708066,
  0x805c8900f554809608000d324ec00807e41f90c03580941bcf00002481aa081c891000f0080500804ded0004608046080111502bfd48020080ee0f0016c4801e047cc800b20800049375dd4811a0725400030084ac4d0001e0804808010c100135080da0e0e840016080074502f010803e0855ddb00022c8036080894d000718802a0e1064005408001cf0095fc806a08039cd0215e880028a512c0006080025915fa4880783690b8013608004cf01142480f2080024b006248831604d79c016a02160800100b26f80020084878000a0803f3d0133bc80020803367010c30804254b9cc000408025e1000d748030080006b0499bc8062307e4000ae10e364001c081590700012c802010ba4c000a0806cfd014dd8806e084e73d00003480700801349020a8480da080227f009668803a08b56b100003c800cd5347400247d91fc0038081b6eb0000f483340801445001584828a0802ff90085b88252,
  0x8334850000cc80060800abd04434080a85074b000f21f9c94016c074ba400f00800fb3002f0480320801297001c3080ccbeaa6803944a2b90015c0cbaa8007408000d30800419015f51004c4696f8000e082b541000074804012495c00260800c915294508040080300101e39080080800a93009f80802808001755210d080d808002dd005580800e08761400580d7f640012080010f0461d080540801d6900c16880aa08001c14207b4800c048d0c0114080023b04621c80220a149001b25324d4010008003d714b5b4802c175f6402fa0801619036e2082ce02a984000c08003b908b7f4802031ebbc005806e85c0086080069d0034f0806c0413d800820e5b540002076690004004ebd00020080151f0ee070800a8ed9c4005a14be78006e0bc4bc0034465b9400fc2f9b5c013e693f900026060914000c,
  0x8016d3010274807e08025cf002648816c08000c12305b08060080707501077081b0082e039000210803ea0a13400127e99d0002452fef80090083a3800d208042430034348006080c8f900015880a28ba36c00a008007d302dce4812e0806341000e1880dc0800313089280802a0801369015f6c80aa0800259128128801e02089c002408017f500274c805a088aa030000a0818641cbfc00408eec2400128f7f90000c0802ac5068c88801a08008e903fc6480160918d8000cad7a20006c080ca37000a9880b62fa58402a60814b390000d080a22bd65c017208107e7002268811604e5cc00c408d7141000024800e08025cd011668801c698520002c0800f4f00b9a8822e1a27a400100835e6300048c8018ade85400200819033000e84803a08038ff000798801408185f9000440802807a8b0002a4fa34c00080c3bd9d00000480dc08139db00063c803808f22a500001c804c,
  0x80017b034aa080060d09d400f208006110163f080a008189550000f0800c0801525000c78804208032b301abec800e03c0e80102080065b9b5564804e54534802be08009710731cc824403a05c00300803b2300e49c800e0847a83000278801236b4ec00660f2f98008a0801105043684800a080008b0f4b008036039fb4003001f32c00320815f29001c10800a080030100aa04800603ea9000542557f800980800bb9016bf8801c0e03a001b80cb83000601559b0000a080de3b00027c802a2a8988004a08170710000c480ba08000e3096500803a0974f8900000c80782d52d403ec13eac400be09976800f622d4e400742376a4001c0802629001adc80080450c4002a080139d024128801c080098f005820802c09c339d000008802e080076d002634806e16ed1000540801871000d5880a6392ed4001401cafc000a08000ad064e60800e,
  0x8032a700828c80de081e67d000b70806208013ff00e344806408002ab00774c80c808d095b000014802208042b500273080c80800b9b004580804e0808e73000524815c0842b0500010481ea036498013408005db022f30800608517db00002c806a0800043066d50805a01ea1400322d7dc8005808000f103ffa880de23db4c00680805f11000344801c080e3750001ec807a0801237008e9080040801915009bb880180800eb7002898809c1631a00054080004f080007158dc59015275694401620808981000a908234080582d0236c8806602623c00a0080703900029480080814b01002d9480be08001750291f0800608005a702b53c801e08003f50ade38801a2ad474004608000c501abf88276080006708000b31139c500780800af100c4a4808a080b43d00055880060268d40024442a64002c080744101898c80ba08018c714ccd8811208000610964bc806c0805b2500054c816408033fd000a6c80f008001a3988b94802a0cfd0000180808d0b000e508058,
  0x4d62f4004e1ff0100088080e095000ae081080800fe9003330820a11da2c0006080083370f710806808b16000100802c2300168080480cf1b00014ce01280006080089b00205c800c080398b007b5c806c080f8dd0004cc801605ad200018080e77f000db081d605015c007e08008a5d5bfd88034808560002026e5e000246fc278002817f3b8007a081c00300020c802a0f1fc0004008010210a0ec0805c080017b080039703d2e9002a03b31404b00389ec0046035298012847b298004806074800280801091002e688036080063d0cccb4800e065f300004084f84d0001f880621925440066b73628000acc8e74009608013910056e8806611442c004202a2880014080094301cac080180d2c5001de08002e3a05234802a08011830bc580810a22a90c005e01f470001edc10dc00081aac14001c,
  0x800257080026900b4c100020806c9b00286480280800bdd089364802a97ff38000236c9f40234081f381000afc801e080670301d1d0806a33e544001a080f6eb0004d8801c3a7d300098020a8000181d869005c20858e5f0000cc802c080121f001664803a080708700ff0080180498f0006c11a4c800480800025080003b6805f9004208188ef00029480aa08001392f2c90813846b2e00028080141b1ec1b08006a5c57c0018080283101121480122c5470002008010bb0111b080160801f990044c480bc081782100019c80ba0800eed000ff8805e64fc5c002010a3d40006208730001c080d603000198803e080686901223c803c063844003a2100f000060807b9b001adc80185ee33c001a0806b590008008024c7da08002a080018d07aa7c827c08003d7008054811e0801bf70050d08276291dbc00c6a3be28000834eab800180800bdd0089488078b88038001e,
  0xda66c0012b875a000c4065238000608040db00776481623fb868002c057230000c091c60b00003880a008000b5038fe88008512bb8000c73787000ba0810993001f7c803623deb0001804f5200024080045d0148b880060800e5703d0f4801c092cc4003c08000610c2e2c80140816bd3002dec80042d941400324bddc8001e080103f0019cc809605f66000164e53940054023304000e080be21008b30802e4d0604012c24ca8c049e08017230ad34080800800805021940800408000ad029088802a0800e7d00edcc803808021850a24f480a20b4ad00006080385f00284c802402a43c00be0802e1900f660811cd7e648007e0bc5a4d00000480641b8904009e0dbec800160844f5d0000e480561d803000040800f5902f92880c22cc15c00102279c4000e033e48001670f56c00147c8ecc003a,
  0x80a553000640800cba69f8004c09ed30003c08004cd006ee8803627896400d46b87d400d20c78e0001008001c9007bc0809608007610122dc814008008f50edf9480ac08a3f0d00005482be03924001a404345800440826167000850800c02dd1800400809257009048801a0801c4f000aac80360802c35001a9880240800d550d003080182b45c00040080076d027b40819a0a777c01c20695a800880823f1b000198801e275f64005c08002f500e434801262ff60008e061224000e080c29f000518813c0801ee300cf308044080074f0234b8803c83da7000960802b13000df4800aa80c30003c16a3b800060801c3300aa1c808a080010f317508801a08386c300012480280343a4003c945c24000e080745d0032c0805ad162fc00340827b750001ec8036084b0010000a88162a6e024057604bd98001841d0180056080073703005c8054,
  0x801ab91aa828800e01a0e400240800fd1000e3c805808007cd0fba6c824e95d7280046673164002406407400180801af3000954801208000831db05080500830b1d000050821c0b32b801da0936ec02340803857000b74803c0805083001e0480220800a3100c5a0803e080410b002264802812c5f400442790040010080014b03150c804212bfe80006080003d0800043060055009809083a100004c80d008000c701674c806c21c96c005a079ec00024080f44b001e18801803661800b49040e0000eb0fdd4000a08000a308006bb01eed10098080263b005e0081f008002cf00ee2080d40815aed0008d88060080ac8047e0a4f3400069adc7000740a3d18006c0314500004080d187008268801a081411100016c800407ba14000835da540004621fb400b0080011b07d17c800a0803865006360813801b9f000aa2b4144004c080f5510017dc8002,
  0x1f446c001a094dc2f000028806636e8ac000c0a3de400220803d750027f080c00973b00012080296f00be5c802a080073706cb88803e44b8ec000a080082300c408800c08acfd900003080300a7010001208001bb08002f50266c5000c0800757008f4c8014085d3f70001948010a8554400248170bc000608da20900007880300800f0d009af8802c02c4a001d4080a03f00039880ca08007e10109d4806e0800a5709dfb88028547ea8005a0875a0900002480240808fc90002f4800c08009d9004efc800c08010690954e4811a1c8cd8015208001bb2d7bbc80645af4a406ba080002f04b9a880420800551009d44800847fbc4004001bd44008449ae2c004e0800e5d0150008014339cc80030060158001e083c4a300008c800a265278003008016e111b57880780817c5d000be8800202e8ec003608004ff0035a8805408000fb08001af1c1541003c46a678000408001df01d1c0800c,
  0x805fe3025560801a08007e100763c801c08000fb03f4ec8080138f1c0004d96fec00120824151000978809e4298d4000c0c88155000004803c260114003caf25a4000c1c475c000608003a11b742080fc54a89800062d7de4004808010b14b611c801c023bd4000e21f0380232055d9404e80805b1f00260c81a20abf0000140807f4b0004b8802802db28000601a724004a08c37a500003880420236440042080327b031a6080040203b80008062e28000a2714dc000c0803ec901b084815c07d124000608590cf0000d880541eb910000c08001b107c5188050263a58001208000a3060b54802a45c800003003ece001200816f9f0004608306082ffc04ce08006cd18b698803a080036d44c91c801a080302902b85080360801147002e0c80060807163000278802e080029500aaac801408041ab0034048040080220f0094448024,
  0x80e767002b68801e2ffebc008a080069d00727880080801a03006658801201e584002a2d19a00004080de1900136880680836aff0005d88004080035f0381c0801208000a785ee7c802c080ae9b0004fc80240800e9502a6ac804608029e90096f0804a080b91b00a204804608145490017d08270080075100c4508218080079f0130408012081d54000a08024bb0251888012043f44005001c3cc000a0762f00012080134311eca4816e02037000360324fc00ea080098f07c770801201d484002006e42c0012019f780030481f58001825a21800060fe48c001e075fb0002a08005cb00463c8030081c4db00050c804cc35094007e0c1db80120080031d07981884560983efb00000c806e08002330d820080360c7b859000004801e035b78013e9ad56c00820800047051d3882640383700096080ed1f000114800c0a59cc0014135dac0022,
  0x80c3ef0007c0805a01c81c003428f0ec00421bdaa000de061254000608030df00f288803c682020001808007c32ccbb080660b9964003c05d744001a0535e8003a08a33c00200800e7555acbc80400800a13002d6c822aa23b30000a385c14005090bd64002ac9353800c6081ba3d001474814214a61802dc0805dd3007920814a08010870267cc809c080061f72f33c800e2541b800840812667000970805a0803533001fc48004bf727c006eaaf12800480485f80016080849100225c8080417f44000408001b108e80c80561deb38001e052d8c001c121644002a31f1a000500803841002080802a1acb6400c40803b4500068480c808010690037c482ca51a480028c855eb8024808023530021c8800439eb50003c1cb52801020800137080059301944d004862dabc00441708cc0022,
  0xdd53c0106d9d8e002d00800b291c2cc081760cc8841000004809c0814485000284807208005fb0027f8800408000bf041c10805c1118f80010080359b01024880980829eed00042880ee1d7fcc000c08001eb02b9a4800212eff000040807a4b001278803638f184001e931380001e06b22c00600800c9114c0648014511b8c00f601f1f000060802e370007e48228441544062a94f0c000121e667c00281bbcf4001803086400060801613005490800e0225dc000a08004694d2fe0801439d448001c08012290c73808026092b4c008e08011ef029fb8800c056a0000121245e400de0a4ee0001a0803d9700119c805a5ef228004c0800e2701a3a0800e125abc00700801e8f001194803c080366b000474802c080751f00030481aa01978000581bae30002a0833e5d0001a4833808045f7000acc821c0801e010151fc808a,
  0x8201bf0001288028080062f037ff88080ab006800220d1d540006080587b0034f880080236a8000a08018c1000984800e3e1238000c080078d004f0080104336e0005423209800420911f40020933cec000a080079d017ee0803c06c288002ab37084002c92a5740004080068360ad94804e081ff190016f8801e13e354007a123098002e080033b005a0c800c40e35400300801cf3001aac800c097f2c003608259610009f0803c080233300310881ca08dadc0354080121f00182c800a0846297000048802408003cb016800806e2acd9400160803af3032dd8803002992800120620f40018093870900000c800c021e64009067520401744c665c00860800e590019188126816904000a0aa2380066080048106acd480207904840030080136900a9248046d3dc4000503b3da0008e0373a4008c,
  0x815aa50004c8804e08020e701c7f480140814f530004cc802803fd740050080205f08e04c800608b00e9000068800a1117d4000601be28000e18e05400420803bd10241b8806c0807e9b002c9083d6080351d003e3480140826e810001848006035ed0001e104e9c001e1032680004046170000803e3600012cc40fc003a080036d00c528805c080227f0014f083be58efb402e808000a30800107018d75001a0807b9b0001f0800a03ff6c001e08004bd017880804213cc440014080103d001e74805410ca6c000a5990b800740800067080017f602091001e0aa7f400060800db7127c58805a080b7f50077248046266bc8003608001f70287ac8008032e7c006a080141b00e388802a098094012e3bc728002803cdc800260807efb0053d480125c00d800540a5040024c080006b0387e8827683aacc040e064d600010080245f000a808044,
  0x801237002bfc803608005b3013ca0807e0800cfb018254801202dd40005a107c6c00de22ef7001f60805f350231248012080051707d640802a0334bc002a0804c8d0008b8800808025f9005278803c0922f8d000010806a1dcab400c20467d8034008008e10c0798800e08008bd00ac848028080748d0023c480ce0467f0004c680448000c08015c1005e8080b6218ce400d00801ae300087c80140810c190003dc808808013d503932480e0080d265001b7480300806b9f01e0dc802a04f74800be3d68cc00c601eb40001e8d8e5c0014080860f00ee348084024494001c081ab9f00021c80260802a6b008d1080060802a8303b1f4807ec679d8000a08005c906abe48072d8b1f0009c53c118001e080047f0f0d5c80080999bef00001c80100800c0701767c80440805149000b4480a0674ebc006eb2b868000c170c3000bea08e4c02ca08049e1000ae0827c,
  0x8000890393c480280800a3d0064a480501b1c9c000602121800240800599102200810805f510004001a1900086080016703c734819216e4400238042510004208006230054fc800c0801c1901020c80202a9b84001e229c58015002b2e800101122a80006080064d8bf16480680800f6b0021c4803a2161980012aac18400020801f75001a80802e080170905c034800e0942b8009408132650005a0821049f2c002a0045d80004e0800233008acc8014080337301cdb480220801d7d01cd888032080e98f00091c807e14b19800900b4418015a08002cf01a33483261027e8001e08007130097c4801e080975d004e80800a0f2cac001e0808d7100033080180800ac1165f008002080669500215c8034080c03700054c807809d449100000c801a7ce97000de05e9340048101e6c00100800b5d005fc480240a9a34002c1752ac000c,
  0x80017b0f8728802210a79c01160ae75801cc5c8fe002e20806697006cfc804e080004308000c14cbfc10006080730d0001ec800e0a3fb8001e61bab40048023b7c0004081d34b000204813e08252df0001f8801211a6fc000e081e36d0000888030cbd72800420872dab0000d48040058734001a310750000c0657e80018021268002e08017b3006b1c809e08000df053a50817e24005400300803347003b1c824e080ba17005098809c0814d37000620846008008db020fa08006028f14001402cd440090080159b06fcc4802e0800a3900a5f080200808baf0008b0807808f0f6d000040808a08025190017d480540802da1003d4c800a4c61d0003c5b65d8000e080bf0b000e0c8082036918005c080040722be60801c037a88002c082202d0000d0800a081f8cd00027c809208003b318a23880221c5954010208000e555857083c808001c12a4d80800abcd99c0014,
  0x802ae3004c20808403334800120802f290097bc801e019f38003c080279b085bc0806c08000495496d8809e7faf2c02e8063ba4007e08000c7080059f032fe1009608007c318fc94808247edd00036081c93300009c80268ab0d8002209c619f00000c80a4068414002e080b179002bb080420800ac18806448012082801f0000d8801e0b38a4003601f8c0003e0801843000a0c804e08001dfb44eb8801c083d0bb0002d080360804f3f00138c80420801a11000f0080a808001a308004cd00bb510038080cf0b002a40815c081d203000b38815a593c94010801bc6c02100800287036dbc811a08136c9000270822e080571f001f2c800e028588008a0802d710023ec807008004ff81042c80080800611007f0c8082080062300315080120f1e3c00683e1efc0036040070001e08007cd0fe414802e0800ae500556880620869a570001248012080008996a37080180828b250001a0800a0800bfb05e9448044080052f01717c804e,
  0x8005d50877888072093f06d00003480341e936c002c037f3400e208004eb014fa0808a08286b70000848050083ea8b00025480e2087e1610000a88006059d6c0200080430f04169c81a29275e8005c080f2bd001520811e56939400ec02eb1401fc7efa5c000c0804a7d0008c4800edb22600022080001d08006ad082c1500020add9800820802629003024801408002090b6564811417d16c004e02876800820808d5f0006fc807208002811941c080382f9330004808000b508003c7019b410076371f34016a08001150c4180803657400c013c080129701253481f4081051900141481a20c2cd0000e0940c401ba08003a108004c7003d21009e08178610008cc800a5a67b000142e17c800300a14c80144221f80004c613fc8001408014450044c08030095f9cb000020807c08002a503e0e88014080d811006140802e080007102b52480a208000172932e08054080f9b9000108806c,
  0x61bd800140490a000c4080048b00c708803c08002e712a86080265cf90c003406f4a4001e08011a713e2d0802403a278001e1a2aac00aa28494800160ab8b9b00000c84e24dde080058800fe800440e4a100060080002f0af3f0816c053b68007ea6229400a8080018d07e44480c627bdc0011a0a490fb00000c801a0804fdb0009c8801ea0132c000a08000490728e8809c08002ab3b07f0808caa5af8002408001010207108058068ac00006745a94003c03387c002c0800f07045f148010086fc65000054801a081002b00307080761b13ec03b0aad58c00ca08001cd00df50800e0800edb0015d4801e02283800065d9304006496e55c007208021fb0c1c2080600803a630039608030022800009808006ad2b41d080240f7558002a085838500005c803c01a80c000c1dfce400fa3abdb00014,
  0xc2e68002a0804c7f00d014800e080010100f088800c0a7260001203220c004c0464f400244c1a6c00540d19c400181c7ae4005442456c0024077bbc005c080165501e88481481ffb3c02300820dbb000094811a0efd08001c2253c000329ae6ac001002544c001e0800f0708c580800e089ca2d0000d4800c097e8cb000014800c080003d0800259082c3d00460800407095028800c334770008c0800283013708800408a7875000030803608003c70a1d3c800208a10000540821d790001e8804608004d501571480480eaa74015e36ad8000ea0800cbb006334800603b920000a08000ad08000e901c7650078c5dfb4024e08002ab00d700812608640b10001e48522081f5010000d080180807a6900434080240b20580022080006d08001b10c02ad001a082e86d000080802808006490b4570801e0800761009384802c0806d61016754802a080317f003e78800a080121d15681c8036,
  0x8028d9001bc4813e08002b307223081740806e29001a78804618614400560800cb30019f0804661edec005c51fa3c001e0fcd7000a6080267b01e39c814a605bb0006e01b7fc0066080277f004678841408008e1004520806408035ef0770b88072403dac0024082f0590001d48024ade224002a080765500027080241b19380050082c093000868808e08000b50c240c800201fd08007007f99800ce27f5ec00ca02824801ce0810a8f000d2c808c08018eb0038d4801226cba000160801c2b12d9bc800e02628800180800089020d68802e01ae2c01945c537c019601c3f80092053984000a080062b00f180806c726c4800620811e5d000104802a0800c0b004db08024088f149000068800a080013312957c8096080136700562880682c38d801840800233015db0802c08fb31d000038804c080051b03c3c080daa19ac401386212cc01ba,
  0x800287025124800a080040938fee0801e52fa64004808012730fc8dc801239de9000060802e9d000f248038080b20100481c806608032ad01d45880420801edd00096480782c0cfc001e080052742f6e88024267c10001e22759c0114080fdc9000ab4803604b520005a08024170077bc802408175e1001c848102080e68300496080040a3038000608234d1000f5481820a70180018ab16d8000a080095f003cfc800c0ab2ac001e08006f100447080ae0cd50c00ec080b6ed00088480fa261498000cd5c99005c40800209068e38804808001bb4bd54880080b810800481e2878001621969c001e1580d0001408001b703c3f88060080410b01f048803607b88400100c2334007208001f7092e68808403ad70005a0842589000324803c081558900147c8068152f1400840800a31db4dcc806c0807f3300bc3c800688631800f4080110b0011a0801a,
  0x801d9f01c0d480300800053080011b630a45007a0801a2d002378801e04d13400040c15cc0032a061f0003c084947700035880d60800281080061100cda500200800ed500a1a4803a0813153000108808c03db2000160800c9100b25c813a22f94001362232b4017a0800fef1b82e0809e159c4400460801537084fa8802c08003f50121c080180812ec90001108010080553900189081140800191056bf8800e080064d04ab948036083b593000040804c0836f2500004881cad00d24009c0559dc01da08028d5013d68808e08641830000cc806e79b11000a608099fb0010a4804a0ac6f00012590f3c004c08001b19cb3f4805c0800b8d006a048004030abc003008a2fa9000024803806c56c027a0801ca5001410809608014d50def9c831e085604d000168800e080229f04ee748094080038f01cadc8032046e8001180800bf519fb308026080006108b9fc801c080055d003e04802008032b700aec4802a0800b930077f88042,
  0x80003d0573a0809616687c003001c6f4011a08024f700d1608016084cf2b000204800608007bb1f8618800e1b65ec000a0822d090001f880020831a770000a48028083e02f000054804a08017e10053f080160809bdd008c64802012a75c011808062e900033c8062027290005408023dd004cd8800a1f125c023611a5a8002a04ea4c018408000a301f11c8026072c200096396ecc000a14bf2000660800e21004d94805008093e500085c81a215c8d0025a08001af080052f00e63d00120813621000698805292d204000828aa44004609f9d8001446399000101d59b0005408007b5001db8801808006df116dd880f0180618007a080078b1482048036080c6910015888046080109d005934801e0800be1075ed0806e0b88f3700000482b209997000880801afb00e1608032080068300b044810c02fff4002a0804e53000ed08012080198100144c808c08028750222d48364,
  0x8044510004d480ce080056507718080241d1058002e08018d90e7234806e08000e501400080901a4d6004fe044e240058297f0c01228b8a3001980800259023240806408021f504363880060998be10000248024080240b000ec48030209b8c00241516a4009204b118014a01ce1c000c0831c4001608001fd080026505970100240801cb7049368803e393be400160b9250006006c1b0000e080bf6b00772c803a080089f01c8c0807e08189ef0000fc801e3c6e88004810000178fcd4880688e5e78001208001c9027b5c800a08000b51362f0802007ff10004c08003df0d009880080807ded000268805e080040769d6d4804257c198001847c6b800241810b00096104b1401d608000e962fca880100802bf90a62a883147096900124465ee8029a0800a1f0100a4800e08002bd056948804e0801727001ed4800a138a380042285fe40002,
  0x8165950027408004b163a8001808016a90059288006544e0c002a0806859000ac8800e01b35c001e01beb00010046d700072346cbc0018100003d3a7034804a298688004c080206300879080020801079001f54801e0800d136611b08076b501ac01f40800fb309b2dc8064487e9c00d8042c24000e0814ebb0002188106c32b5c04c208004d52849888096081bc5f0018e4804a756068005a08024b5008fa4803cbfda7c001e08001e7017150809608004a901926480308635e4003402ec8c0044080cbff0002bc802a08006d900b0c08034080161b00b7a88008080189b078038800a0805d6500eb44801a424700000c0fa708000a0802db3002634805008017f300d714800a0800d3f0122a080020806371000e8c802a1ca75800280800fd30017b880681390880072059f54002a6e383000220fe64c0092269bd800060801bc500409c8070,
  0x350854000c084fefb0001848024250b2c00060d14b800b408024790416f0802e2bd16c008c080356500067c801ed850e0000c8768f8002808035a102fec880aa18e0a4044a080002b1812d084080801a890239c080600800133013f0080de09b884000c0800337004ab4803c3044fc000c13ec2c005e397c20005408012730c8418802008094010030288004255870008427d4b8000c080082300cc908066081634300251480426b7d80000e0f4a2c001c080609d008a54802008044d700e594800408011c50431dc802a02cf100018021f600054086dc1b0000a88036083799f00011480480801625011dcc8006080127d007e90808608005c9007fdc80220800209008fa0802408022e5012fd880420800397080051b004e0d00cc0815c41000114815e02474004b6049e940030080eb810052c48004080cee700156c800c5cc36400600801aad00099c8180083b7fd0002ac80aa,
  0x8045550006ac81aa03da50000408029c30b1b588020297668001e0763fc00100808c47002184806e126fb0001c5441b800180bc718002a10815c0030066534000801b5bc0004080188f001314801205dbb8000c080a39f000240801e13ce0c00782851d4006c21d404003e039c400004087cb1f000048801808007eb004008809c03da1000560800f5b00148480360800b03128f9880340807b190048308050082f89d000050803a08038d7001794804a0801807000bd8806a13592403480802ae300f05484d4915da4003010000351c40ac8026291fd00066081690f00038c80a816669c000408007c901362c801208000c10c0a6880021c6a2c004208000b308000c5093761003c080876b0084f8800a08522f700030c802a54dec000300800b8d37dca0805a0800709090a748020080009501b91c80120806e95003908803408005e70503a0806c0800dd500c9188032,
  0xa6cc740024142fec008408003a9006b9480083ce11c0006099450f000010801004dfd00014080a9b1001bf8804008001c1060558801e4c973400060805c290003c0801e0800e71005d84800e08001510454d8803008001a501f8988046085164002a080080f0072a88032084953b0001348042ab6440002a039e74000608024d7000760809a08004810c528c800c0290940044663afc002a0a2d40d00000880c608b174031e080179b025990812c0258c8003406fc3000d45b13a8032e019ac400c80918f400062801b0001c0803209009a68804e6d09d40032088438300002880e808001f3ca56188012061f44002a308730000208002ef012224806a0801733125ef8800e08069e500037480040f6f0c003c09429f100000c80062059b0000809788000161817c4008a0803623000cc0801a0803055001dfc836034f1bc0564,
  0x5b7b680020089e1410000c880640211b0004a08016f900cbec8064b6ad440014124dec001208003733e07b8803a0800b293b9034803201b670003c08102df001fb880dc0800b47096960897808008e900e8b080300af5300008cb6240001c2be318004808041f30009d8800c137ee00038435bf0000c0800d2d004678803c1ee1a0006605d83c001e0810b7d000158801c081897d0014a080200800f070401e08012155e640054aea43c00640861c190000e480380800241016594800c0800b2d00587c80069a278800180499e80058080004905854880080fb3f80006054a1c0004066b7c00480f4bb4000e9d8a18003608193e100257c80220803bcb003e888056afccfc003408000a7976134803ec9f058003008039fb00084880544a374000784d609003424a1d9c071ea28190000c080008b3cea78801e,
  0x8043370030cc806e2e8fd000425fe8640010080098908cd54803c11f2a4004414b5440246080022d012a0082d00800407581ea08198080079f00e7b08030c995f0001610e054000604aa78002c080006d080007f0334c10010089715f00006080025eabb400de08011694da6a0801655a7cc001e080040f037ae880300803217000a98801e10b054005a08034f1001cf8801e080060d00708c8074080cf4d002444801044e4c4004201c0200048a9c710006c0372a800f8032d38016208002a1005684800a0ad8b0002a0351cc019a084265f00003885e6bb637400540800c5f002fdc80240201e40036023400000e0800d03016d0c8006131428002e2dc50400301613c400320917b71000038800c60cbe000220804dd7005e14803243f7080052080011b2da4c480088efaa400ca080006706e910801e5cbc14004e,
  0x331be400600806dc100834c80689892e40034080305b00060c801ab2615000fc0a872f900000884061f5534015201a068004002caa800442d65600064060c1800a808002e726e698800c0845649000450803e0f151c002870791c001e0e5b48000808001750800281024d49004c080120d23c4c08036080011901df7c805017269c004c3ae3fc00d28c7f78014008000d308004eb03b09900640379500018080003b0c2400800c080010d0e17988036a2960c007e0804963027a80802c080095908bc788022080109d069d14805608016c3034118802a05461403e811c31c00bc0803aa902c084825808030b9048ee48186080cd250009a0801808006ad0645b081202c96b0001622839c0048095124005608011154372b8801609dbcc00ba25ae38000c04c1d00014080038f142e68800c080021d0a9f308058030a20000c0800e8f098a48801e,
  0x58000027843d8c016020364001408054b301c91c803a080032b03ffd8804a080017b02d0bc804e9bde08000a08001a501b2c4802a03d3200038080085900c1d0802808023ef000ea08084d019e8004833685801680691c8001a070e8c003c0800175080033703075500060856a3d00004081e40634f80420089d46900004882a8080038b004b988042080245f10bddc8066ccb968006066e948000c1651c000043f99a80042080006d03186c8002082477b0008f080a8595f60001e0e5664006c496f0c00520800b892b46e8800c090fa4b00003080420801d89001584801453062c0010080f0c50000fc80800800593cc574c8046083ff5f0000488012080033723b284803e062b18000c08010511fdc80802e27306c0002080006707fa2080b47f9c58001e080d9f10003c480f605959000d8080088312bfe08010b7bc40005c080011b22bfb8801c081f2670000f0802a,
  0x802737009ef880340804e4f000330803c080026b054f48802cd50b80000610bc0400120816a0b000d908012080babf00448480be4f3ad000f2086eca500004480700800e17003984807408009f74e56248018080793f00095c8024080f42b00035c809408b7dc000608077e100aa88841004c628007e0845b5d0002bc82d0080d9d300062c8012080013d0416088010316818000e080736100c43c802410f03c0076022ba8008a3c4e84005402ce8c0072087de1b000048802c096a30002808017a50015c080d84ca610007a08217ab000a64816c08016c300231c804208035bd02d3c0803c080024b024b58800c116eb000060882c75000114802a080067f00249080360540cc002c0801f010623e4805a08002a508005b300a7790006546a0c03664d2580029887831000e60806d250071b4806603ff98000a0800053080015b1dde7d00480eac3c0026080087174489880c009c67cf0000088024,
  0x83fa9900032480ea0802513043a10805c081f7b70001288006168e9c003a51f6d80078187f98001a0800a9f01284480ba0820af50011808046322c7400bc0805c4b0003dc802e4bba60005a0800ce300249c80f655a280034a1530bc00100870d1d0000fc8056103b2000b808057d300fc9080380800c6d1aa14082bc7a3b080042080080f010b6c80360800e1d030168802cc4f88000100806d0f002520810808019a902a690808c08001cfaf9e288036080174102987c801e140630000618e684000a08095b9000cf080204684d0000c9f46480052080022308002f901407d01d00b809c900000480fa08009f5005520803c0800649002448802a0dfb240026080067f0aa3d88010080100f00d24881082b9e78014608000a708002a108347d04180805e9f0011c4802608009711ce850800a4e8cac0078082191300012c801e9a6b90002004ba10005a0b77e4006408017b900a134806e,
  0x80016101bcb480a8020c4c001408003b92c1bcc803a08011a7036000803680b0a4000208016550058308058080049d24a56081e0081eb390002a080f2080094d001b4c80721561b80022080030106d404803e021d5801900b914801400497480012080022308002f500c17d000a078540009c08003df011b388104044f800112067614019ad769f800100802c1703b7d880680800fef0280a8801e0800c4100aeac8006081ebc900017080064974d400280821dc007e080003508001d30542b9003c0805d47002760811a0b3514004223aa980074071c8000dc2e01e8003c0818be300243082244abdf801d8039f48000e08068e100055c8022280d580026080038f02fa4480c008001017964ec80300802dd3001b94806c085594030c08023ad05bcf48034084014500012c800c0761dc0044080b8d50008d4801208001eb031c10802468903800040800b9303bb20801e,
  0xb679800d84ec15800fa0800c1150dd14811002812c0082155e5000140804ea1016aa88016848ed4002443fd1c0006080094f00529880680818d9d000218805202ac2400f20802ee7003e508264832eb8029208a5dc00b61873180012080065b00928c801c08000fb1cc71c802a080079f016a8880140802923000ca0801008fdc00006089c0eb00009c803608020e70007c8808608004d500b2c4804c0801e4d0750b4805c189a0c009601a2c0000a080062b002ae480200fb974009408005810821f4805a08001f30c34b080b408083ed007a58808a10eb34002008039a100187480dc868134004e08165b500048081881bde10017a051bd402a01456f400a877738c0160080d34b00021c80c8080715f011b848018050374000608006a102012080ae092110b00002c803c0e2ba400041002cc00421ba500003003a320005a,
  0x8e2ad70000208016080759100065480121278f000a40800b033b33188012ad25dc001c08006d3009d2c82300822f090000c4842608008e102c9c0802201b39c0006080097703fcf0800262a1940070ac589400066a6080002c0806e4500aeb8804006ec88002c0ef1d0002e39c864002008002591986ec80e408006a1003544811a0800f5900e8a88028080132d0e57b8800caa1ff0000601bf9c00360800ab548cbe8802a096b88f00000c80f8082470900034c80f0b1d0e4004c0806ef30004d481e2079dd804961422b400240800d6901179c80440862a83000034800c080060d286fcc803404a2bc002406120c001e196398000c08006494c7340804829787000140801dd70311488010080020b00cc18801e086c01f000144800e080024b010550804808009a301d480807808e92d3000010801e08001193354348010080025100f564802008004930089a48084062a4c008a,
  0x800e71165e88801e01aafc001e08000a72aabf0801a15bbfc00e84e7a7c0156080006108000c16528c1018c08000f176888880980801de10473088010080033b4e41b8800e080122b00128c8034080009d053b8c808c086e52700002c806a057af800200821b390000e880340bae4000f80800161023210844808449270000c08038164a10001801fba00028080062f010290803e08039e50043e4800a080003d0800059086c41005411ffb8002408002e74f1cd08002080a423000a7c802ab01f68002e080075700e04c80181b93fc007e08024fb0a9dd0804a0812713000c748018080402b0027dc81d202b518016e1a331c0086080059f02906080300800d133a99c080168a723c0006181fc800186c49f8000608006fd0170ac80c8025bac00340804807000aec808408009ef122214808008055d9001394800cc3499c01960801aa7000ca88044026e000286080019120c4e4804408003a900505c8006,
  0x80097700213c81561e6588000808004cf070d38801661e024009e023c60006c23f398000c3aff30003008f2d97000050801808004e101b3e080784e67f000760801ac90041c4801a08023b1008fb0804c1392a80074acee50004e4ccb2c000c080061f014bcc81fe12aa200054080179b001cb882560800df31de77c801e08ab6dd00003080420800101c7e144800c7078440002080006b378770801c08042830191b880441811300034556248008a0800c7702a714808c081b9370004348352075c18008c08057070023e080f0080002f1e5e00820a062fd400ae06b9f000647ae5480026c7a39c001ca73dfc0048080013d058eb4800c07c6ec00121361e8005051456800c4080044901da3080ba080008903be74808c02792c00880800ce5001af4803c0814a3500227480020802d9d0028188024348430005408050530006088070,
  0x414ad0006c02b498001e0df7cc00100800c910ae9b480aa9ea6b8006a0802ccf00818480c808003df00d2ac80ee0a6ed8003808007d35498a8803c080c4f100110080169bc01c00c6140bf8002c099a26d000010808e04c7f400e4081133900467481c808033d300d68c800608127000ce1a3f2400ee210dc8001408e250002aca0ef4004e2f97a0001602a8dc006e298a3800b4073a5002563c7764027208e96cb000020802e080076103618c805c5709c400521c8b88002c61d9f000040800fe90b8ae8803e0c85fed000004800408001cd00ae3c804208027350104408026080094d43dda48082ab41d00014087e1f70000b8806c081cf01001630800c639a880012100001d19fdd4800c06706c003c0824d070001b4818408000953d61ac811a080014b0305b8806c7bf570000e0800251012c5c803c01b44c01fc,
  0x802f11000b84804666e6e800d82eef18002a0800bf504d1fc803608223c30000d880562d89e400b40802629028604808208025bd03e67082c0025190012c0b09f801c20810187001a3c83640a2024000c3249b4001a0800aed39ddc080300e9320000c5ade58003408011f5014d60804849ce900062081fff30003948046080071f00720080242145d800020801615048d3c80e808001af11685c801408003e51bfafc804608003a16a4a90806209aebb9000014803a082d683000498803e1390ac002215301800b01203b800a20800955002fcc807008006650097ec801e080d09f000df882e80547c8000ea9eecc002407297c0006d92d8800a8082e4e70005688262080082186ec2c81dc08b75710000ac800617d260009693ae740072080d745001e10803609221c0076080136d00151880300802a8b005958802a0800cc70f67d4801219b1e00038,
  0x80068339831c801e0939d8005a08043af001e548012c210f0006c11b15800320b65cc005a06460000b40802b7b0a7c68800c080164504a380804003240000780801d7b0022508102092b18b00000c810aa61458006438e890002409d7cb300001880180801e2b0d0758805c080246b00cd00801e05d76400720800c9d064060804c08515330000788014080016f0461e0809a17202c003c080007f842eec802608162ef000148810c080e963000690802008069b500b2d0803a08096d100029480265fabf0000c2037f800d6080004303b124808c06bd0402b0080008999126c83303bfa54020a080009508005d1021a2100260805d4100629c80ba080085f03a220801808133730001d0800a0998d0700000c802a0803ec5012318800c08016250b9490807e08007cf074c64803808050e30007dc804e08074a7000e68800c0800053a341d08006625034001e48159800227a8a4c003c08016a90016a48044,
  0xbf67c008c0b362c019803f83c029e080faab006030802008002cf0123b0822624399c0030409eb4000808016130028b4805a08003f16d1f0080580802531007830804208000e9048144802608011fb003c8080122ae504021008468b300037c811e0800b51015300806008002ef0300c0800c080dd6f000b28800c50319000361895640032080024b333ac0801e089e78500005c804008001d30b54f48026058318003410cd7000320800d210024348184080015d0800199096ce5027e03960800b4080045d066400802a0a2724024c09592c001008115390018fc804e081a6930003a880024dd724000a0a23c00042080008b18a614806805c2e400ba08008a56daa888186080025902722c802a24d688004c080064dcd2d808006080071f0244ec80380812c530000dc803a3ef1900084087e07f0000788030080f01d0003788032080103912e8c480f6527c9803a00800dbd003108814a,
  0x800bcf00dc4c802408043e704c9f480460802197029028800207786c003c5a413c001686c520009e08071e1010dec80280829729000b7c800c083a84007e0817b91001ec0801e73e60c001e0999829000018801a08984fb00001c807c080006b048f9c800208001018c6158800a94569c00a403a4fc001c08009fd03afec81dc4ec52c03ca080021d12115882960804897001e14800a080159b0028c8804808018fd1e09a8805a0800de5019ac4805a10000110f300080022a2bfc00780809e270017cc801c73d2d4005a0ad220004803b250001a0800e7501b134803a0800e2f058788802a080008908000f10a6a05001e125d18000e13ac2400126ffd58006a0d17240056080036d00a048805e0800137080013900f11500aa080283103834882200845bad0002e880140800445068c2080480d565000c4172c08005c080065300b4b08028104d00001208002f90447b480483525fc000c,
  0x8001f703caec801808004a304dd8480663d88a0006c0802141000fa88048059298001a190dfc001c0969b400865800002ad0f74c01007ad60003c080061f0058688086287be401740800ffd0060ac82da0808c17000fc08038d7aeb000280800e7105eb00801e0800b8900675c802c080a213002a4c80460896a00074499418005208002b308006bb00b605004210bff0005a080049d854c7c811008034a5019c1c820a0a466801cc0800dab01593080f808001d3009ce0803408007b5b3b818801a08d62f500004c80222164800026080468b000794802808005d50e694c8068080274d000d6c805a08054df004be080c6107b64001c90036c004e08000b5080011b2c400100660802285019adc800e0b3458001e08000df42125c804e0801ecb03b0c08030ab2660007c08001c102d6a880b4080002f080009d73b48102760853dc1000054804a08001a3080020b01e20100b4110df803760b507401582bc78c0090,
  0x8012cd0026d0801a2299c4000408000a301fb9c800c069924000e1caf600022080444b000534802408000c50911dc806e6bbb68000408001eb0d5870802ccd1bd8004e080636d00116c802a0800095071eb8837605073c004a79b358015c02e6d0024c0800fbb00df88800408000c1045390802008043ed001c10800408042230154988084080002f080003504ce01000808020c30021b080462d02c400020801a7b0028a080340800f47368658804408000ef04e4d080d60800059741dd4800e082856d000428807c1548f0003808005b300b3c080160800355013b3c801435544400640dfa3400c8035944016c1973ac0018023b440042080582b009b5881020803afd000abc801a0800d0f667ff0861208000df08000fb01379d000604bfe0007c080017b080024b00fa39006208d1c89000014804e0800a39004208806009f688001e080172700bfec802408003fb0157ac800a0801ac90024908032080092f28427c8058,
  0x8057130051a8805a2a200400240803acd004ecc8054025254005c2d953c05c202116800183e6928001e0802c930038c4800c0bbeb4001e1906f8001e0acb41700000c801e08003f508005a700630100560801d41002224800a08005c90030c0800808018ad0f4b1080787eb3c001420800aa900e7cc805a080909d0070f8803eb7b734010c09944401520802239010c90802401a3c8000a08aaae9000024801207b4b00048c95940000e081d5ff00050c802a26c4100040086368b00003080c808000ef109e40808a757f6404a408d5cc00400801f39002fac802c146864006a080025f099d98800641ad5c002a080163306c3a8801202a0e4002a7450200012080020b008b7480500800e7d01eb5480120819e890008f880820808909001b24802408500ad00006c80240816a23000384805408050c900867c818201f83800d65e29cc015e08007730033108040,
  0x9e368000408000df06a0808086577e1c01563e3fc800941ea3e0003c08010913c394883080840e71000178805e080565d02d93c80c008020630bf8ec81e00801f4b06057c81a6080187709b750800a02076c001a080dd9b000b48800c13e610002a2594ec00a018000250d215c80120800da302f058806e3deba40034a4cd5400440800425021124809a0801d210154f8800e0800a5701b524801e086960000408009f70030a8827e080078b089684810e7045400214042ac800d20819dd70007d4800c08002590197dc801eb419e0000e08014cb007cf4802a04961000360800db70f73c4808208914630000c0806812299000a2080460102d44c805a37fbb8017442d03000523c0d2c00805732540094080134f2aef04800208001a501c1c0801e07be0c00420806295000400802a3095bc002808001bbcb85cc803008077d5003834805c04ce640016,
  0x8011c500311880103de198003204a7ac013008004b123253c8074080147111ce1c8100080153d002e8c8326094a2000b411dde8003a080089b00528c8054080048108cb7480080274fc008e0a1af0001208083e9001a0480e008619ed000274802258843800b008011c3001ee8814801cba8002452fdd00050080085d0313f0800a08740a10001bc805a028b78016a080166d00bb948052081d6b7000090803214ebbc00060803491000bc08060269e000096080d4b1000b6c802281da7000840826fb7000168805401d8e00024c0cd08003008006df005328803e0801f7b00d12480ee01ce6001d05f2fc003840a1181d00000880b20805c4b002bd4806608000890800427092539001e08097490029c480a2080609d000288801404cd20005408d75800640800b2301821080b60e62e400cc080eb610001dc810206d828000a08005a7015f3c800c080028105520c801a,
  0x802e190009d4801001a604003601e0a80024100001f23f3a080541b98e800ae5dba3c004225dc28003c0452a0003808044ad0010f0813e035d8c002808075b900186c800208003b907f42080040800c3100dff88038444758009416824000020800089a855dc801c23406c015691b7c80012193bfc006c11f09400a207597801862eb75c004e03e8500008982a200034212988010e0e2b6c002c1ebf5c0046713fe8001a15e834003a06d710005c0800773002008804608002590119f480969f29a000860660dc04368dd848009208015cd0b2e4c805a5d913000281a6dc0007a080b893005e4c80280800bfb126bdc802c094b1400d2080018d053800801c33e5980006030c0c000e0805219002360803008572db000140802208076b70153fc803812e7c4002a,
  0x824f2b00007c80e85f193c0068d927fc000a5cd3a80018075888003e0300ac004008001a37851e48036194850009063e0d0001e0800e35005cac8278080fd510033c481a208002873a590080261cc21c002a238ee000240801fe10f146880160800f255858048036037f80018e37c32401aa081aaf70001f0816c054eb80138080bc45007ab8801a080997d00035c8046235de8001208009a3005cc480720b880000080818181000910800431b4680026601e4c00067d6b90002a0a03fc005e07d580014601bb5c02e8ada02c004009c3fc001808022210e088c80060800043155058805605d58c00720b0b33b00000880820808335001f7480480801b59000fb4801206bd6000420809bcb008a6c80b40803e2300402c808c32d9ac00e408007130aa04482b2339d90004212fba40028080f0170007748014,
  0x802b7b0014bc803a08008ef005898800e0801979002894816201e278001e1c58d4002e1d36d0011405a43800bc1cbeb004ec080032b03bf188052080446f0031ec800208023f30b7830806408024d90007388066082d57b00036c800608011a10028508008085c849000220801026dd8000080402d000122084ec0054307c4c00460811a91000ee8800e026954000a080094d004788800c083431f00087080480df74000120800af107d76c802a08001bb015f78805002024801d45e80800034080e7170001c8802418573000ba08003d700c1ec8014080035f25b70c805a0843993000080835808005d5105450805ad078d4016a08463800a201fd4400580c3a5c0048080984100090c808c0802c9f01e8bc80280525b4006015f9b40140089d14001c35a38400021b0da0000408001f30117188018080065b3fb32880680820cd70000e8807e,
  0x802cdb06bf588066080089b2cd57c801e02961000080805e45002f80801208000b51f625c807201b45800de086f78b0000c480220800bc30169f880200c9ab8012cc0d0a0035ea527cc003c0800167819cfc80120810f0d000258805408019fd00dc2081640d8dd8005403cc50002e080002b0a323c800c9dac04001e08002cf015fc080200f3f800046080a5a900a7dc80fe080007114f24881d8029dd800120800107080010d020695007a080062bad1b5080480802a890005e0807871e870001c080038b2984e8804a0227e401300801f910784a485529be1a00018659f70003805f3c000ac0800dd50027488020c94378006a0804e8b0004ec8020026ccc0048113d7c00060bb37800043e61900012059fac00080800101033b6c803014ac34003c39a5c4005a0893b00088080d04b000420802c518098002a1a7ee4000c,
  0x800e8f162084801a0e0800006a08a7b7900003c802a080619301e6a8803e08038b700b96c8166aaeb3000260801c0900abf48004109ddc001808504d90001ec803e39f0d0001608000e5c898a4800668cf280066080019900bf7c804a9236a802e20800c910358e4829a7cd20002d008409d30003e0802a82d96c001c23c1e4005c080071300661c80160804d0f0024f0800c0811be70021d880720801343001b9c803608e53d3000018800c64cd100042080035508005cb00a105001e080c3070004b080660a7717700000c800c9f41dc00bc4dfb1c008a08013910049c0800a6d3c74001e08000f1031470802c4124f800180821745000188809c084113500025080280800f2900a56080300827563000180801208005ab0c824480ea19bdc8003208009e3006b14802808000df0303b480304fe75c0044038f54008a081636d0006c881ae61976400aa0829b870000e880787581580250,
  0x80032b00e7e482060825e23000668807608001394ab7048114080c17b003924804e08005a701a508802404e030002c08007bb013688802e04f44c001a4eb3480010080022d0226c880661552a40012139278000c080048b0b6d60801a0249940084080139f022dbc803a571d1000fe08012970019ac80840800d0f03533c801226f068001e08536f500018480be0800d030d599080d4226fd801440270a0012408000e53562688048435d08001a0832ff90000c4800607f16800a6089a45100003c801e080040fc51840808609be2eb00001c807e059c18005e047994008601f97000fc877e68036601fc84000a10330800360800943012a4480186fc5c4002a08012b90740b8800e08000c1012ae4c0a0c805d4007808002330076448024080f48b00102c8078080055d4f1dfc80e008010f10076c480f00800eb10099048154c8103c0026cd3310002e,
  0x2238e40054080438b0004a4810e0801073007f6880d40810d2d003160810c0b6118011a04bd5c01d6095d5800c602505401743d45b4014e10000bf0248588080af5a4800060807bc0006803600006429c178004a0ff77c00227529a0002a0331d4010a080184d00b158800454f4b0007e08003dfb98c8c805092c9440016021618003c121530000c0804be50003188006083d463000564826417490c00980b858c00120ce5f000b239b64c023c139d7402aa08675f50000c0807e08017b901110c8008059b54002a080002908000df07c6a1003c08d8bbf000028803408005cf073800803008003f1120a20802647bb640052c935100084053f8800260f7d3c01121eb208001e04b864003c12d85400080803d370070ac809c080bfcf00905c80063cf31000300bb730038e,
  0x80252704b960803c08000971ad3a8806207d3a4005a0803bb700d1f0800c164a68005e02ceec015e0aed60009a085c57f000054806e080010d080055d0165b1016c0885a800480801085008bc881b860a1d800cc3441e002260e0a54003609004bf00001881d608377930001e4806608bfd73000070800636c1e4002288c4a0002408005e700c2888014020030001c08009f50929e8805c0800c9115d600807c104508000e080353b00761c802a0801003043af8809a08006f702624480060800c410039a882de0803c2900229480280b337c001a086a71d0000288028ae7158002c080c5fb0001d0818c08cf42500002881866dfbdc016801e35c013608004cf02ab70806855bbc00036097214006a081623700030080861046bc001008003710181bc803c08000670800239273c0d00085274bc000a08008bf0e07a8801208015cd002d3c805c8e8cf400240800de739f51480c4,
  0x39756000440806ebd010c28816c1779c00078677850002a0808687000774816e0800301017ca082f008013d50477408030080351d0021208028100020904ffb080362ea844005608013af0174f8803408f562d000030808475e14802ea080015100bf548018031c1c00120800bcf0014e0804e080011905837c80185e2f1400a00800bb74d9ae48008081f2dd00106c801c052ddc00200801cb501937c802a3823a8002e14e77c006c08026d503263481dc42dae4002e0807edf0002d0808408000350766f880020800455018e9c80400d46c40054019d7c03a40825c810001348042100000bb9d4d0805a080f72d002fe480d608011f500c570837e08002e7018744800e0801ee30019e8803408010250067b0807408004453608f88030869ed800040ae90000260800d6900193c801872927400b20806d5d000c608020c4f1e0000a08001d30083ac804a0812a4f000158802a2bbc040082,
  0x2d2340330081b8330000b4826a319650006e01fdd40040080083f001b24807e17d7f800021fda7400a80823e670000c4802208934000080800e2f009290801e419ac400cc080040900677c807208011e708feb8801608003f50e1a14805c081da7d0001dc803c0583dc00700801b05031944800e082a8db0001a0807287674c002a08009a3398558805a08016a90c4b4c80460813649000588800e73c47400400800e87012984800608037ab03e700800208036d100529480220804b1f00a008804208002dd0093e483ce08003b90800f880ba0809d97001324801e08014211cba8880521bfdec002608047830003e880460472d4009e0233f0012432caa801b808183b30002a88174215a10001644dcb400240804717001f2c8036080015b0b00d0800e096584000608001eb026d2880ea081364300016c800a08000d309bca0803c54da88000606ea9c002408005575dcdd4805a,
  0x800a639559f8802a0a1004004ed81c0802fa03aaac004808006a304b9cc802a08024bb04ba208080a2d5200028080064d184bf0806690ede400380800b2d07e20c801e041398001c02c0a0003809cab39000010805839780000aa10334c001008006f700285c803e08005658abc9080180807163002aa0803a1ab98c001a403b58009c08020ff02fc00819808001cf83fed0821c08002ef01668884023aa554000a02bf800084080bcf3000e88805adbd92c0002080267b0158c080280587d000240647e8004a0802fb30027f4802a08001bb01f1c080044b7218007292d14400780a3f47d00000c803e0800de71a3848804e0801eef010fdc8012d8e438001c181a100056233e4c00240228bc0034080681700050480061a9b98002a080457f002454800c081e4db00165c80200800649be4ecc807c33a62c014abf7f9000f6,
  0x16b7bc0024080092b7b9b348030080042722c5248038b856ac00180801511019ccc804c0800e950012e4801e08007db037698803c0fa560007e8c7bac001e2f3d48000e102634000a08003e51c43e880c80b567801120800955096abc807404e7e400ee071d0000c66cf08400080800cbb1827f4801803482c002a045da000dc080035f004c3880780b1e28003c080067900264080240aefd804880800fbb3e1b388180080046908005770052190018139c58001e0819dc900032c806608038c506c070806c080191b017488804808000c708001af050169001208070c701ba6480421972a000580a8b70002408000e50fb6288006082acad00009c803c04212c0012080014b608280802a0800a9904965c80a42651cc027c041fd4005808004ff0072fc807808004b115135c801201eac800780912a8002c0803edb0299e08058087426f0001b0800602b26c001e,
  0x39c44004cc068f400a8080b1070003cc800208001c904a2b880820d2bf4005c0bf1717000004811a08001a31642a884901677d8013408005b30234b081480cd02000020800f2962e9f4800a435a0800720800ffb001b54800808132cd0000f48034081fe4f0004bc800e09cc7e30000108090082169100013080dc09fa5790000188002080151f0011b4806a0801b250d0f20803008000492c1e4080840f91c80012080a2af000e1c80501a6164006a0800f250bca608030080d9a5000e40809e080166f00592480042e053c001e08029030093c080140a37d2100000880300806065000bd88030082f5370004d8829401d83003480533e0017208059bd02844c801e0800283006180801808069a3016a10802c0822d110000e8806008020c30e84a8801e2fbed4000a080091d04696880420803a2700074480140872c430000dc803c0216ec00400803c8500063c80aa05beb00058080bb3d0035408020080065301f0008046,
  0x800a4900ac24826802e6bc02dc080033b007524800208091990018c880ea4d176c004013da2400ba0800d55002130805010d2f0018608b964b00007c813c080952d000dbc803641cac000020800de757ef54801c0b8854002c01def4000a1be17800840888c5d00003080380801feb02c7e0802a080326f0140bc801c129b34001e0800dcd001338808008006f702fc08805408006a32ec4508244081d70b00127880e40be320008008002810cfe20836c0bece8001e083a5a900040c807e082a9c5000af0809a08000139de954809c098ea400f00802ecd0220ec80327d9920000c08005c9137458806408001f7045540800808007db0c053080589d4280001e1e31bc002a023eb000cc0805639004d8880ae3e8f2c00146d943c00541385ec002802cfac007e080090719dfa0806e0802983003d94801043e9cc005605d90800460ac224002c,
  0x8001b1024fcc800874974c005208ca5010000788014080b45b0005f0800a057c9c001214bcf8001a0800e75057074801801c03c002426b304003008c7c2b00002c803a081827b000438802c08459670000e0801808dd65700001080660800fd95cdf64803a084122d0002108066087895f00003c808c0808fb900b02c801c08004c13448bc80360bd1080032c3a2d401660810fd9000618802a080c9790003e4802608bc39b000028804e081087d00083c882e08005090057a08034080017b02e788801201d91c000c0800dc90b83a4803c0b3c6400320c7c6000220800fef020514800c0c04a400320803a51001720801e084606f00008c802a081124f0004d08030080010708002f5017571002808003d7845ee0803008002cf04800080848f31a8000208002593b0af4803a4873800036146c7c000608004bd333ee8808008000e3080033b00fe49000408011c5006f00801a3aa7c4004c7ea77c00780a7b140050,
  0x41f76803f46b1cf0001808032b7008d00808a08003350736ec80aa0800241012d2881ba59690401f40801237000cc4805a137b78005e1518e4003cd8810c002c08030e5037ffc80a201a008001208095810016b4800aa3e4800060080001d08002ef2979c100240803571000b88802c0891cb1000020803c0862adf0000b8803429d240003003fba0007807b27000a4080096b14c5888028080078b6140288458080de830015c8834608016c3000abc8092206588003c083b7af0003808004080016f08002ab01ca89001e08000d333d7c4805c080013300ead4801e080690b0074088058080394101eb288026080025900f064801e0803c110057d0802808003c701a7c0800c0800167042fa8802a3e6ea4001201ffb000022b1b940040035cac000c4a9afc00125c0070000202b87c00de11239000121e4a7400be080013724aef087c80800a1300be80816e080092f0098dc800c,
  0x2b0068012e0800679197d6481c0464244052a18f62800ae0c16cc00c408048a100056480360802897000eb88008426088001c080033d4435e0804e02847c006e080036d01fa98800c080ecf3002990801e02d06401d80810b2f0007a48012080085908008bd002581000c1a40a8001a0831e9700082c8024082b8370000a4807647c4000084069ee800360801b7f00168c801e118e3000ceca4354003612a748001e080325d00055c802e058b30000e08082cf00f13480520b62b002fc0828973000448807e0800e1d001d74810208000c705c70882ee0802e39000a0480ba566c98003a08293ef000084801206f09001260ac0b3f00000c809001ea2c002ab602b00008021dc0005e08118fd00231c80669d6d8800441282f0001e08004e100496c80061fcf8800161c6efc00080b141c00720819b3d00018880280801b0500c70880b0,
  0x46ebc00100800a8b01da9c8032083ce4b0000c880c6083e98700021480480842073000104803a08076c300136880020801aad009e84809608046c7000a788052080013302205c80020fa1f00028080003b1009808062768c2c002807cb9c00021c60e8000a03b46c007e08038a7000ac88012080273503ba84800c081bc730003fc803c093420100003c801e023028000e0ad824001e043370006a0f0744002632ffb000700802aeb03219080c00800329017eb0805068d01001980802cb30382c084bc080875b004b3881c03c84a80044167cc000a2080f7630001cc80282e73f4001208030a30874c8806e035c5c001632f280005c531838001608017b909213c8018b378dc0096059340001408147e3000878800c08020c5012700802a08408a100005c804e080038b0068b080520d206c001a0866f8000408000fb08001e70ce1f10006081f585001704801e,
  0x83066b00033080f81000061027a60801c0800101080023300ee390084080146f015ea080444800c8006a06c0b400d8080493d00038480da2a01a0001e08006bb10057480060838dad00059880405840b8005408000c50504f0801a0800a4988de7c800c048fbc006408009eb150aa480027a8dc8001e1b479c00b47b1fcc00520804c1500363087980830deb000420801e0804f1903d2e480360800e6b00c5b880200800ed51080b88018205a68005a0bd1ac001605caa8000e1dce9c002208007373ad0288032061fcc002a8491d0004617f55c0086080056534ad98805416c7f000161b2c7c001e0800593011d7880140870f3d000140802208ab89500002480aa080f485004168807e1c127c002a058328008208047870193bc8026080184303054881440800dd500178080580802bf300867086203a61500066d806340010d5b46c005608002873f6158801e,
  0x1bd1ac00363f83e800260805a29000974804803ec8c0102080079f020fa883f6080bd6b00037c806ab4dbd8004408020290048e0804007872000068441c40096059658000208098090002bc80580802d4d01d7b480503c505c02140805e3101818c801e6ab3f0004408005ad01cf8880c00804541039f08807629c76c004a9fd748001208000fb0fae7480c05b7fb4001c0800b470070448036c6d3e000186f771000060270b4004208085d30032a0800c876138002accb91c005a0239400092080c1db001c34801c36e2ec02900e0a4400be0849cd90001c88158231898001e01d0bc002885d55c00201380440034960c8400200800bb9012dac804e6a5cc803b4080028718a6a0806c080137b00b3c8807c080023906a8f0803008070e5007ad08018080010f05d3c0813208000131bc81c805408001eb00b76c8012,
  0x80150b03812883a220c0b400a02120f400380e0e34001ccab054000c1052340012083a5310000c0803e08004cf034b5c8052043f20003826bcf000040800943113e988048095dbe30000188024081c6870004b0802a0605ac0062080398b0004d8801c071100005008000ef0264a0806a084b0b50000548006084a80026c0942c8017408795f500004080760801ec5110e2c8030,
]

theorem S0 : RSFrame.seg 52065043000000 52065043997720 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114410400014414104510404504000114510404515445104110441414454105555555155555555555450555554511555555555555555555411511554555551555515555555555555551455555555555555555555555555555555555555555555555555555455555551555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555551555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065042991808 0x0 D0 7520 = true := by decide +kernel

theorem F : RSFrame.finOK 52065043000000 52065044000000 52065043997720 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114410400014414104510404504000114510404515445104110441414454105555555155555555555450555554511555555555555555555411511554555551555515555555555555551455555555555555555555555555555555555555555555555555555455555551555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555551555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065043 * 1000000 ≤ n → n < 52065044 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065043000000 52065042991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065043 <= b) (hhi : b < 52065044) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065043 52065044 RSData.cov b hb hlo hhi
