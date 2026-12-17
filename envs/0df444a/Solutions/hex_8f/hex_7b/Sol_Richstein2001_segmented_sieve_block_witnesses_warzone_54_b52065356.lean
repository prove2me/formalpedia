-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065356
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:59:44.121341+00:00
-- url     : https://prove2.me/submissions/f54da8e0-9599-47cc-b1f0-ac33ced66b8a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065356. Every even n in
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
  0x10eab400ee06c870001e0c458400500babd6f000004800402cb44006608009f5d72b6080325c9f8400580808d5b005214806c08002f900747c801e0800a3d0a05788002087cb5300007480b40803b11001214800a0a0038002a08123710011ac8044050bc4001e502a60000601a1d400fa08000c50800199016fe1000e080e53f005044807008006bb8c82e481e60800943003c7880809ffcc80084080006d0c193084ae0800fef01a844804a080006b080036d0225e1002a080541100088c80b80800e6b43b24c81be0ab7a000640ecef800120b5074004229c550006001b2d0000635163c000e080577d0005d8803c080353b04129080060a846c009608003010c708880180819ec5001cb8809c080285b02e9f0802832b860006208c702500003480703cd6ec002c080013326545c801c08002a50239f4803808016a9000f34802e0821ecf0004e080441551c8003a081b7db0002949636,
  0xab7bc000c0800b0303ad04808c02c7a40136083f6bb000258803608023290e3c1c8030ad6724002406c3b400320844bd50000b081ec08000c50860d88076147474002406df1400380801609000c94801e0815e9f000b1881cc7768200020081eb29000ce0804cb797c8013808003ad0072d881340d2850008802e92001b21cfe8c017204eb2800a40279d0000608023b1003be4801e080064700e24880340448e0000cadf478001e080230b00117c80b60801e25000a6080be0802eb700053481340806fa301551481d2080259f0005e8811c028de0002441a6f8001608237ef0007bc804a61a12800d8080006740e188801c081561f002bb081ec0816741001248803026aaf800140803f650088308040080047f048270804e088be400081992bc0136d634e801461c8ae4002855b0b4000e0c3800045c1953c8016e,
  0x800445004ba481a20800aa914fb6881f407396003a60a6c1401ca505a8000240812a51000808800a026d6c00240805deb000ad4806c253a040014d4aeec001208002dd00a8e880cc3dcb2000a60804c4b020e2c8008080006105dc7c805e020208004e0807dcb0052bc80121ceb28000e03338c007e080089f0169d080460817e3700039c8042080050b0a4be0805405f62800a40324d002ce08ffac001ed14408001207bdbc005608003b94d57a88010081297d0028c8812602d9e401b80800e21237e0c83acb4543c009c2fe4dc00202ebf2c000a03a698000c0815295001650801e10929c003233feb0002414fcf8001e05f03c00040801ad518d26c8038080d48d00116c80464a59980014041960001e0833b59000064811a080120d1d6fb0803c0229b8001608003c7007b5480c61b3cc0007e,
  0xcf5b3000d2080011509cc4c80663ae700001e08003d100e2fc8004080016f28056c80ba08001b100b9b8809008bd1c1000018800e11eae400a2082fa550000b880060800af100c13480480235fc00ee080029501fd108228080142f057600802008001519376c0805e02ee9c000c84518400960806aa300294080a2083ebf900005480442dadfc05c210f23000240800c11039dc8801e032d84002003dbd400340a30bed00000c804a69e35000180818cfb00068080060806e7b01addc80060865acb000098803c0f3550003603185c002208008a50ecac0801a03fe0c00360812f4f0010a08042075ff400040806d2500024c806e037648003a04d01c002058c354007608017410074b8804a6ae12401140807c1900085c80d608000f11ae1708044083020300005880520fdc5c0006080007f08003d70b0ec900020c0c2c00062da58800340800119053e80807a,
  0x34a58004408282e500043080180dbfa000881983f000180800737010aa0800208ddef700001c807c08016d9003d74803618d7e8005a0b05140020bfed9c001c2d375c00961399e0008008000b51153a08064080f5fb00061880c8097298016608003735d5db480fc080696b0003fc83b00a334c01de0800a85003708800608009c7378114802a081def300016880625b8ee400222571c000ba0815faf00024c8018bffc4c003e08002f5006a608040080036d281e20802a01f374000e0746f00004080010f268ea88002193da400120800427d9cc008054959a68004e03b18c002a0800ceb0032f880acb1339000ec08c060d000028816c0cb76000a808001b713c290804204d844002c08005110e9194800c08b38f100007c807e442d20028209ad8403ca081aa73000498803c94bdb0002a2ec02c000e01f5a00018,
  0x803121001ea0801e080079d003fd4806403429c000202df98006008ff08001608002b3007a1c8032080094900255881cc1563f0006c0800175012d38808cb44fc00060021880007248dfc400061fd170002e080015d082014801201bf90003e08007db28bf0480040800251080065b009925003017ad8c001a0800e6b107d388060080101f185cd8825c0801a2d001f808006080bed9000aa4801a080033b08e1c08064316758031a08022870998d4804e080022d013fa880588f5cc800181d01d8007408003590064a080f4080010f1638d8804e080774b00078c82100807a9b00047480b607f4b0004865974000362125f4001e08340e1000338800c0971800094688de80024457d70000e08d7cb100007480468831b8003208004a315c3648022903240007e080003d12e84480fe6e78a8030c080023304247080c60800d2100f4248012080204d0556008034,
  0x42750002c0d9e280054080b1b3000170808419643800c4d0b240004e93ce4c00863ede08032201da3c001452994c004001bb1c005402c73c001238dba0007208025f900e1fc8182080017500ea8882bc0800eb7006180815808010b1001fd0802484f2d80022080215900678c800e0816b95001e88807805673800a00a72c800429055d400c8783d640042080089b0038e08058080e54b003d5080028ae7ec000a0833b23000078800208108f50000f4801c08025f7004c2c81ec0800373171594803e2f86d8000408007db02100080b60803ad50092cc8012019990001608001eb00954c80020e5840003c06e3f80190080bafd000b2882c6028b4c033a0800d21031ae8804208087170152948006081037f000258803e6c8cec005ab724c800109496c800324a0f14006a0664b0001208001378481848026,
  0x80c383000564805003307c007c080026b0c720c8008080377f006d84800c11afa40006080032902f64880900804229000d58802ea1c73c005c0800815115f9c8006080422301cca88010080276b03c8588068079d080052080e62900012c800e01ee6800303d5f28002e8dcfb400d803ffb4002c05e00400480806be10018748046020b9800120815d9d00017480929a2b600006080729501499c801e08711bb000028800a0800e09012a5c806e0816bdf000118801c080004f080029306819100420d440c001e03fff000560800d3f00a49c809a0800ffb0549308102084dd401740808c81008784810a080015101fdb08096080040913f0c4826a080433900a990806a08003a100e5148242631f580034080107300213080120806d3f0003cc803c039cfc003c061c44003e70820000541930a800340800815559fb0803e08003ad004bc480060801837033f58801008004eb2a2dd8803c,
  0xbf63bf0000048022a3d3580020080058fb09788804203d75c004e01e21800846c19c000040841ddf0000a8800e08d14b900001c80841c07b401c608084f70031c88038080a7ab006ab8801666a374007a0807835002408801208d29c000a080fe2f0009c080ce04ba3400cc080b4e500227c852e3abd7000c0c87c1000285bffe000120a23cc00180802c93000abc803208002d7080030100c089406a080040f060abc801e024228009c30c06000261ad20c00820804a030164d08024998a78004a0eff2c0012886210001c699138003e081016b00026c80480dfd1400ca081c8bf0000d88120085ed800245a6150002a3d712400140806ee30038a480280845a4300003c8002314ea000120a96b400b2b18f8802400802987046ea8831e08004fd00381c8344d83184001672c6a800a42bf1e0002e,
  0x8002f902bc6480f40802bf30545dc804e031ef0003e080c6f100263c80580801c55000edc808c0d4e6c002a089444d0000f880040800be12976f0801a0819f510000ec806c0800a5777d67c80760824019000438803208004070148ac808438a32c00285b70f400240801a2f000abc833e453db8019637937401b2080057708c5b880660b6684001608001b105dc3080420872c40074080011901666c805e1d6ad8005008384470000e8805a0809cf10073f4800c0b1bd400340259d400143556040010080319100231c8038081e3b5000134801c0800313019c7480201543dc004281fc40000c3b17d80028ba9a380026080050b66326c81cc5df80400302dbfdc021c051ffc0252080066524e0588006ca6be400780802fed0045b48050180dcc00460399f0000e5cafa400dc08293a500006c808c033dfc00580801c8d004ac48044,
  0x8007e100a500805c080c731000728803c08e2c730000708028080006d080036d095281000208a17e50000c4802e1717e00014066c88003a080258d0ac4c480562c8ac8001c0801ca5009ae08026161d7c00220337500008163300003476e88800900800bc35a8fb8803c1d9d00000208010fd00233c806607991005c808b869d000060800c0801ce100256880420821c4f0006cc80201f12f400820800067029dc0819808c370005a0800dc70016bc819808015cd000ad4803c06e634001a099d00000a080c8b7000d4480320801d350140a8802403b9c0011a0823d1f00034c800c1ab9840004420654001808001b7008acc80260805a1301abd0801e08000df080020b050f15002a670b200006975fec0070080a9b1001284806e021368026290a59c059aae8a60004402e40800100800083080025902fc29002001de480028080003508001e706f88900440802983035d208066,
  0x81ef130000b8802e02634c012608107fb0002a08188081a6e70004d08006080010f024f0480be777888001808003f50055988024080170f01c6b080441bb7b8003c08023a7000ad0802a01dd1c001608000b5025a70803e024184004e8fb1a803a807ec28019e08001678c506c806c0800329cbacdc801608005036fb3888006080035984c834802008004ff00319c80400800ceb0b193c80540808c7b010f5c801e02a22800020800655004b148022080021d08049080261ad47c0028080204700669c805c0810e53001bc480462d84f000f008001610131d081520819b2300010c82040e890c003408000b50ed15c803e0423e0000a08957110000248002080e5570003b8801c77e230005a081a6ab000174803e9d036000300819c87001240805a0930d400940800101050ba4806e08020fb006fb8805e13785c044c043fb4009a081e743000480805007a1a00048080008910ecd08028,
  0x8021850008fc80403a5ec4002608009c7008b9080060800649192ba4805a0815d1b00089080061a5c24001e21e3380012080eb850027a4806a080070905e4d0802c40d518026208029050016a4811a0a6f8000440801fe1002098860008ca68002e080001dc3f414801a0800d870b9cf8802a080353b004aa4804c50e0bc007a08007271ad808802813c4280066080057703ab8480200bc1d4002443cd44000a0800e75031290803c080139f00fca8800e08006b9473e648088080118d001464804868d6b400240998815000024805008000673611fc8028080e0f3000444801a19ff3000d808008bd247e808186081748900170c81de060d9803980802875001378800453c580001a080011514f0e4800c05ff14000a8912a0001e08023ad08c7e4805a0856c230002d0800c0800a9324d488801a0800581002c8480360811ca5001498801c08463030003c081260c324c0108080566b003654800e,
  0x8045530115e0803c5d8f28003008093950052f8801801a2680090080011902f1d881c8638c2800360811ca70000cc80380b3cd4002e08008bf4a05b08036c0c84c000e080180715c6688028089d99100001883e0080358107adc8814a0800125024a54813008018550069fc80360200e80032186a0c0024c2325400f0caa30c004208000b347b058802a0307f400240748e4005402bf4c002a080a729001370805863ea60009e0427ac00360800dd5039a1880460386dc003008082b50009b4804208939c50000a88054205f2000c008412f70001208030080017501c50080ce028d3c01780800125d06794827c028dac0078d855a40216080005936bca080121342d4007a0c264800be351864001407f76c005a4539b00028627de0004208001b107fbfc800208002bd021f2880e2a1b6ec00200800b3f00a064803c,
  0x810aa5000108801e0370a40042080663b008bc88036080d44b00033c8048080032b00969c80ea086efcb0000488024339b70000e08010510244c4801021d71c00241b761400448efcac0004080002b080010f4689fd00380800a57001c4c8010080049300a0a48006cab2a000844517b8001a08053db0189dc80340b331c003208018350103888016082e68d000084802a08052eb0076f8804e08013f900546c81f4089c7cd0000a48462226b10024c080269b00e16881aa01fd840004080040722908c80300805da900963c803c7bc65400800800359007874802236a680000c08044510005b8801e230a8400060800c910aa46080020800e59012f04801c5794140002a25d20002a0801a1112ec54802edc1a900032081a95300150480220e449800240800713003840802c080823101503880040800139738c6080140800f594cde5880f4047cd0000201ab04001008119ed003ad48066,
  0x5b1c4000601a1d800540822031000180802a080375d0240cc80540819edf00075c802c08342df00014c8064145c5c00680801567001ae481c243f61000480801085034280800a28191c00081b8af4021c0ac6c4003011b28c039c5ea3d400960802aeb0993a0801c080085f001cf8802408202a5000120801808021d7002f70807808041bd03e040800608004250576b4800c08005090d544480084c807c00be085a3ad0001b0804208000e51071fc807809831c004a1219580046080018501062c8050cfd17400042d9bac001a08fa76900002080160d5534003c100001312474c8054088772d00009c805a08008690082e08086080191b00bc8c834e0dbc080306cb1f3400160800065080051b08b741002008255070006808016086424008008054e90039dc800a0800089080018513e3c10014244ef8002494d2300046027e04002a0f069000785c7600000c,
  0x8011fb11c628800c5d36c001102d4a200306069e8400ea08011d103b3c081de01a3c400da0e5310014e01f8e40152080c917000190810c08005f3331f988014029470000408020ef002868808c088147b000170801c0801ac9000ca880660d128c00440802e6f007184800417b284001e01f3200068387e5000c01a4b9000ae0800293080052f005a450022080067f00381080480760200138500a9000200db53000461e0b94019a0ce7d000060beec400180811a950019f480586ec8ec001e0803f370023888044081358900014083e808005c901293082d823f440007204604c00285b3e540032430e080016080892d00e19c80080800b03052f548006080e3d1001820804008004a300b0a080120802c2f00756c81200825c910009b4801e0839a4b0000c0806e0575cc00100310a4002c0805d0b000de4808e0801cf9022a10804e,
  0x846f390002e080340800fa70055f8806c10bba00042af72a4002410000590dd4cc802c16249c009608069d3002ab080720800a6722500480307b3a540406080000b08000e9d75501003608003b3004a6480547cfe9c002408008cb02204480ba02a5d0004809642000120801517000a8c805408003e5017e74806c2c7d44017008dcb53000014801808a8a8100002c80120806713002ab880429ee11400467e5f5800b608252530005b48046080004f076d40802a0802b310128ac8020080986f00046480180806f0d01673c804c0807a05001cec82d8052bdc013e0801b41006e7880040813d0b0001b0800e0864283000074801003e8bc00ae65368800060a8f89500000c803608062dd000660801e08002c5044274803e0803637000c588004080006b6eb6208056050564001c080016108001c900f115000e01a7e00010067a40002c080194517cc488016080001108002230e1cfd00ba04666800300640380048,
  0x1a6f8023a16858c002a0806cc700493080522b8a140012080243d002688803e0bc45d9000004800a08004fd01c008804ea5f00c000c080017b04dcac801208010af000d80800c1c3218006e4529e4012a498af800d408010c90ff01080b80802795003f60821825541000760535a400502732b400120ad840000a090ce1d00003c80781061ac00ae0800047978720816e17df5400200802b690226c480a8baf874003a12180000de071124012008c7dab000024809225862000300c248000a80b789000ae080d83700018481a208001c1031f50803c08009fd02998880920800277006a0c801e081ad07000548805208007096257dc807a3915e001c808003a1068a508106be38cc00260bc5a80016020b5c00b608004a901792080840c8b5800780804b65009d488006080122b001054803c0801df90193348016384138008c,
  0x8001b108002dd01b979006c60ae300132099405700000c83ce08060ad0006d0811808000a3168ea081d60321440024080169f0f75dc8004080352d00bb1480e608004a318d118802e078444003e022880001c050da8003608001b1013c7480120819021000348808404df10000c0807dbd0096d880081fabe80058080002b080004f135499000e0274c400365f5270000646c22c000a0c5bb0001808011a704a400809808018d10009b080540800293008a6883280830fa100004880f814dae80018080af8004008157e5000378805c08000671b0080812a0828eef000324800e08198710002b080280800265027e40801208020c3052a1c8050020d64008e0b32200030038b800260120f400018080179b00c7d0808e1237a4002c1b1c1c000a08150650004f8802408001753144c0805a7f8d2c00446fb5dc00766b56980116080004903df0c80ae0ded70024c,
  0xbbd04002a0802cdb061c688008085784700021880a0080015d0342a882e408002231d743082f4080220900ab38821c0802b31018b30808408062ff0013888004156660006c0803d0d001a88805c080112d0a0d30801c080121d02c508802a080007102cdfc808608032a704a48880b803ab18000c08043b50032708032065e0c00403c42240006081f62500138080185c3bb000563b3324001e027bd80046080050b00957c801208005cb1fe7c8800808002f9030cc8804e6fa0fc00064a8f0000a00450c003c854f710033490b2c8032a082b53b0000848002147190003c035fa800187105a8001801aa98000a0802da100350480300800083063204800e0804adb0093688042080020b01249480960aeda8001c9be32000aa08009c700e58480040be044002a1d1ed0003c080162501237880360800b2301f6d4801408079390153dc808e21ec880090,
  0x80029500c1cc801c66b1240032d224b8007c74cd30021608002691f5024809c06d14c004a08001511c3418808e123c0c00080800653770f6c806010123400240a972c00120788e000543cb318003007ef680028080062f2870588012080052705bbcc803208020ef06bb4080647c9518001e081e0e90000e4805408002593a211480c8080c385004f94806a080003b05f3d0807a0802b3d000d8481720b43480002080359900079c829e0814009000138806e080010f05fd1c8046082fc7d0001508030082d6730000f080440804aef00e04880420800c3100b884807e166f4800541a5960005a08016a900f55c83dc508e540006036fa80006518bec0014080069d05b36c806c0b5b4c0010080138703bab48078119f94008c0552ac010e080cdfd004408804c053dc0003808072110028f0800c0498c8008a1f4a64000c5143040028,
  0x813e770000f8803c08001cf0096e0802e06c684000e6c97a8003408009a900e4c08002051e5c000c0808d5b00862c801e975848006a03ddc400720800f7f0956108068080c9eb007a6080660612ec01de0803e770037f8823c080019900b4a0844a080035500d3ac80100800e8700e46c804208007790adb38803608000fb01fa948032082b64b0000f88042080c17b00058c800a08000530936c0803c08011c502bcc88012080668b0010d4808c08113db00043c8006048e80002e461e8c004a080388f001510802808011a1165240800e08002dd08004c1004cfd003408201a10015548072080ca07002778809650c94c000808019c7002704805808021fb000ce480cc0800df312dbfc80fe4324a8005a08d5d400469f61980054080c773000b70805c88eea8002839bd4800420802441000834814c0800f6b002e3c80060800c910031c084b407bf1800083366980034071ee000661392e40008,
  0x19a7480020080078b002cd880040802add06480080060800035a0da8481340801f010015148106080445303318080121e2b2c007e066660000e0802b6f05a0c480403bfc1c00300297840026080017f352ce8800a08038c90057fc801ad26c100004080020940dd488072080150b06fc24803208022a3001880808e547bfc028e0ca75801820801c330e4194806a08195d100069081bc15850800300fc798010485735000e8080819d0009c080267330b400304f02a4003c0807dc00300804645020fd4802e03fba000140e42f800d60802ce1001bcc814a72e0580018080a6510001988038080fa99001da880520805539006e64800e21b468022008005db019e48836608006d3022d6480d4081a197000ab480045afad40092092e28000a08021490023dc80682914b4003a5d5a60002408004a907e5e880c808016eb2987d880700801b2f0067988008,
  0x8058150014d0805604e8fc00f4479c7c000e080011b08003f1016a61006002b1e000de087374d00008c800c080cdc100011c802e0800bcf00cc30800e0801ab10008bc801c08012292539ec806c080c3bf0006fc802a08005bf013650800c08028750042d880240800617005c70800c083f28300016880d40801df902447080dc20ffe800ec0810e8f00484080cc707f9800826459fc0042080db91007fe0800e5cc404031e13e18802b60800d8d06fc9c8150a9284c000e22f660000a6bbcec000608000df01ba80800e0806d3f00809c807208308a1000080801608036bb0721148014080010f16dbf4804e09d3e1b00001080400801b5500e250802a449c7c0006080089f001d1080e46f9018006e08770c014e0804aed00273081040218d8005a0801387006fc480100d0bfc000c05ac6c0014030aac027014bdcc028808022f709217c81ec0800bdd033ab4801005067c0012,
  0x800925036a94804e080310300a988803a08006c500d70480560824ecb0005a8800a0801ff3008f6480126629d0002a0a2855900000c8050080024108002ef031ad50058080c27d0002ac818e08004635dde50800a0805fc50006cc80360648900014271ee8001e1a9e54004c41238c033ca680840006433e30000e44ede400041709ac00385e8b7400640864d3b0000e4801a0815d69001160804208005950ae04c818a200928024c080089b036b70815c22c7e8005c2f77c0001258f714001c02954400740803d0d00d4148064080919d00372c80081e149c000a0451b00044201688002a2789ec001e0cd478002a0802195002e9c802815704400080813481002e6c804e4271d8004008000ad0728e883ec08087590031d081aec72dd400ec080012527b75c80186a2f1400de162bf0001c4d58d800aa1b19c4000a,
  0x8001510ae64480b20349200014050908004808000670800259038cf9007e08017a50009c48040080518900a14c802c6078c4000c3742f4019013e00c0180080048b005bbc805489ad5c00380823c59000acc80060dc438006c0232a00064470b680140080d6ed005d688240080e963006958819e03ff04004c08086ef000eac801e0c45d8001808019992020c880900814d550001c880060c522c016e02ac90004a085051500007c807e080b213000ec0804e081609700184480c4080082700243c80200800425012b24801812ac6c000608013c3053020803c08000a709ada88040081cbd90000a8801a41003c006408000351362e4800e081381d0005b0807e1b7ed40052080535d000750862c0269c8003008732770000c880121cb874002e6f75a80006080028102475c806c8666ac00060801cf3008208806808001c1387058805a0821be10000ac80660952669000028802a,
  0x808c89011bc8818e0809d97002fe4807c080003d437f94803804ccfc00040803bd7024294800e08004c10151a08022080006b0800125093e4d005601ae100018080106900254080700801d53001f20806c2669b8042c02ed10000e01c244000a080049d02c7008008baf290002e08014e3008e74803e075238004008005f308a5b880187c69c800020908b1100001480180861c4005401f9540082b209c801760805e0d00025c834614cc1000bc080008b255898800a081504000639a548006c31e7e000260c4bbc00300b51140018413c74001ec0a2c8005a7b2e8400240a801c0052289a8801040800373078be08142021834008c4d750c0034092959b00000c8056083d45300005080160804aef037494809c0806cc7000c2482fa0800067080030507267900e405cf7000aa14f5fc0048080003b0eca04802ab06848002a,
  0x8a2ee300004c800a06b028003e156b7400768706f0005a128c94002a080009502e45880320802e0700099480d60800c07008dd881f409a090006608034f101e6a4800c03de2c0276054e0002ce07092c000805924c004c080114700b6f4801e08022e502bc80807815501000b4080059518d5d88068082a3fd0000b88064177450004261872c006e4bbe70001e080357700163c803c080281f00155c800401b204002036fd1c00a0080038f009eac800c75801c00b6080139d006790804c08000c7015d388002d5f66403ea049a0002200809b7700084080b05acf200010080002908001330675c100185d4770000608052c900ad3480123f13e0000c0800dab23ef38807201b93c00c2198820001601f02c000e0830d970000988012085011f00037480100286ec00d40808ee700080c81384f9a4400340823ecf0002c482a6,
  0x800fa7001e70804001cd1000c2046f84011a212c48004c122dc000c6097514d00000c80600800cb508b464805a081e27d0000c0800e8b9e5c002801c71c001a0a70e00022080063d5218d4803604b7b0001e0800ceb0f6264803e5a54680040081e58f00157880420802c590030e4809c08003550d43648002080016708002810a92e90096bbb08c0010080e447003fcc801e0800eed005070802a0478ec00780800cfb01b1d482060808c270036e084c608003df00a884813821bf04008405793c00740805707000334804e08000ad05e258800a09a195300000c800603c588000e080358f002b64802a080c9d90002a880ae08099470003948036081ca0b000940802e080443b00696c801808017b300345c800c098ae4009e371a200048080036d11aa30802a080e4f50001ac80c4298d64001a0803e65004540802208016690101dc8048154dac007218d51800540800c0b009ae0804a,
  0x803eef0008bc80181a2d1400220801951007110807401b0280040c9c858013e06ed8400b60800655071500800c08030290004a8800408003fb003f60802ccbe16800283cf2880080050d98001e080303b074234809a080049302bab8807408000e3080017508fde1012a02d234007a0800ce3005fc88054038b70004c03739803180804cfd001578802a0805beb000ffc8018080c4b7009414801408001f30106cc80040801d2112f03c80f80372bc0094080b52d0061a4805c0801b6b01165c804808094e10002748048080121d001354800a0e90d000aa125ac402b019676400d4080048b00703c8030080ed6500028c80100801fe1002e44806008bddc012091e3fc001203d9500032088c34000c0800fd10073ac801e19bbd800a20800e170014d4809a2622c000063863f400c211ecd0027a57521400bc02821c015681e3780084,
  0x8002d700d2c08006080194911061c809e2a7258004624f33c0002024c08000608071f500337c807208007c301395880120810d270002d4806acfff00008608015910ad81c826e0785880026083dfd500004c81aa080015b5616c8819c0800067080006d0d674100e613d9cc000a08001b709d62080a40800a5700fb08804008004cf00cd0880027534c4008e080051b080059f0048d9026c068b60003a08107770004748050080296500715c800c329b24000a09ca200026080295d033374800a3db300000ccd915800600800be903076880e606364400ea1184980156080023b05f63c80220668b80006265fec001e080c9890065708018043fe0002a080037700a1f480320802443000668807208003ad291b44804008007e102ad44826c0804a570203bc80221087c8002602b00c00782646ac00ca02a8b800840800d55005430806006ccf0027008997001d6,
  0x801039085970802e080a0b70007ec800637cc6800b0031628002208250d90001ec8042083681b00078080360800bdd001ac48006080279b077538801e0824157000294818e05e430011e080220f0006848008090b0c003a38000038299708002080096b04dd74800601baa001000dfc20001e0804c7f033f9c849a08007f700c550800a08001150f11ac820003cd7c010cdc031400267ba6d80034335850001a080187d004f7c802e0a020000182a6d50001e0800fb503ab548032080071f02491080ae0288f4002e1a02c8001a08815400c4080008904185c802c10da1c006c08516b900002c80483afae400040239340098aa08ac003a08013c30542d082b8a6c26001dc051b08032e08441df000504821008021af03a47c801e08003df080078b005d310020050cf00018080048121be00800c0800f5b1783d8804e789f34000c256994003a,
  0x8001a508005bf009295001e08013270017a080420950640074ab136400d608006d3132e588206080042502a94480e208016190010f8803c0800125080034704f20100682f5a90003a0b2aac00fe080215b001ac0801808013f3002bf0807c0abe580002088ab630000bc80400801d3904184481d60803e1d0025b8801e080006106f074804c1a7684027c080366b01377c81d40800053080019102d1d5006608042cb002418800e0805e450035ec80060818d730005008040080024b762a8080502262a0001c050b98003208086c500023c808e0824dcf001008802608003df3f06dc807008273ef000354830608079930002708038563780000608f42f700001480729d6630000605af640018080299b00379480ba2f6de0000a28530c00660800059080008b1821010050080aa3b00016080121f2cdc001208236230000e880d80800dd30fd65880f62670dc00908248b400a80dba1c00a0346a7c011008009590114ec804e,
  0xb80f0004c085702f0002b8800208b7fd1000014824c0802dc7002e348042080274d00c66881ae0800d4f00f9cc81223ab508000a81c54c00a80dfaf4003c080033d0c5bec800601fd7000ae080015b04f494800c07f8fc000e08003a1ce6380803c080277f0043d883241a83c001247eddb800120393cc008a021fc00014126998000c080085d03e600801c0801a93127578800e5b648c006008434ff00008c806c0802a5f004dec80400800907207a8c800c08167810007748038a710d4004e0801105001330801e082c3470000ac80a203679000220804679000b6480120804165031b18804891cc68013e4a097c001e08003ad02a84080080875f0024c0808293003f0880f414de10001208001df7ce804805a080035900778880142df19000180852eaf00038080dc08002e3006ca8801808001997cba08800c108d8000320806a750147bc8190276b040030,
  0x4a6a4800180810979001b488048080122b0cacc8803c08000a708001250bfa6102948886a8000608032cf0303cc800204e9b80060080061f002c98804c1026f000861c90dc011808002bd6ee02c84e6080065522e6188026330cac0004080033b0a2b64802c04bcec00360806f4d0030b08028080a7150053a08050080181d16d540801e020edc000c08005090347cc800601a4a000ae080010f0d19cc804c080646700047480261bd760001625040400ae081756d001f98801208014590015b480745c8cf400d8024d04008a080043f018c08802408000890cd60080640803c6b0007c881ce0800049080010d101bd5058e03d0800014080963b001e98801608044ab002eec801a02fdc800360802b4f086464807e0542900034080004308000bf122bc90026080bf5f00274c8078052544000a0801af30071e8809602c93400260529a0001e55fd2400460800287010db8804873d2c8005c,
  0x804423000df880723c4a0401640561dc004c086103d0000b4820a3319800350a54ba00046080017f0457a4802a080010108009a300ed0100742a4be800480804b850016a880c012b4f80066087609900002c800a07bdc80008081164100015880700803c11000858805407bdb0006e07866400f608013193acd3881c808000ef0485a8804e081aebd00021480467cedb0001808009eb07f3e0802a0947a7f00002480180f423c001a02f9a800300800bc3002c08803a25146c0030081152d000edc81be6a8e18043251814c002a06784000220800dc700776480060708f00026080076d093d24802208059210007208024089abc50000188066080000db78a548096080032b085020805a1a2a340012119c880042080075754d7648092080071300c9e080480f06b0001c080015d08004c7018ee90030080738100c0788098195f28000a743ed4002008003d1a066dc802e,
  0x2ecdd0006608326530000cc801408018b30d383480120804d95012b78800c0c7120007261e0d400340800097097fa48086157298001808000a7080017b0e91e90004080041b006f30800208017090639a48006192f8000360808fab0080b4806c0d7864004c0ae84c00a20f8160001802727001262e3a0400c807195c00e8080351d000ec4824208168d9000b0084066f069c001a08002cf0787c0801c637cf80002081d6bf000194804e0800cc7029d68803408002332647808050366160001e08137c50000c48018080016115e5ac806a022aa000a408001f30cdaa8804c0828ebb0000c08024080580300034880360800f4d04d064803801da4c001679a2b0000c080258d00a7b880147b55d00054797ed80046080017b00fe1c809c926c7c00620745000016084d1b500015c803c27cd2c004208016d3035c2880300800065080031d09457900241b42f0012c,
  0x801e71023870801e0800e3b099d7c8028100002fb18eec807208002a11db9e0801868bb30001e0d206c000604f1b80044080412101dfe08052080916100ef34803ccc62640062d20a40005a20662c0076049f20031e057bf4021204a440002a08014b10f934480349de35400020de880001e08db13100001c810044f91c014407a214016201abc8002a0836b4500012c80480800649021bac801a15d9a0003c080041b0062a8805408003b301b740808417b4f800b408011e7028430802408053ff00174880360834b2b000184801801ee2c004008001f32a68ac809e0803c85005a508168080006d353c20801c15e658000603423c0162053c58020c0800445003940806433b118005c0801f910029c0802864d6700024080ba5500250881980db2e80302080b6b100052c80066f8d88001c0800e714edfb080e4415398000c,
  0x2984c001c2110bc00240d4c34006e3bc37801e411fa00000c0808465002b98803e0800a3d0053cc801e0c35b000340800017bc0dd88056102cdc001608000df01e7b0809c08006df930bb880680800aab4ef3f880060800d010011b480428e5478006a0800b9b00155480488e46c4007e08004a30036188086080cbb300022480120e9098002208d59400864067d80048080174100291881bc080115900eb9080ba17e97c0072080043f012308807e080188f000a3c80c6080010d053330806aa26f9c001e08000ad269e808036080201d0012b480ea0800bcb05a240821e080106900208c823408036b9006ae4800408002dd008784802a03234000540ffa68000c39558000120406bc000e08059b10025c0806a130134007234147801b8080018da7ee38819014ff880024024750000c4e7398002645e294005a0818829000d788084,
  0x20250004e02f6ac024e080305b004da88058686e680354082c80006c0800d853466c88098080074508fa988076080036d02031c805c0730b400040800fbb01524c80420aa11800080805f3b000838801879ac7800ba6c0a1c002a08070c7001540801c021858009208015d7000fbc80125566c0007e080629f00040c802e0274c80006a777a4002a08002cf00a5d88020440678008a0268e40010080813b001164809c616794001e08001850ad0a08150080b66f000780812cc94cf80246ace36c0192080011b022d28800669f384004a01f498001e05606c012ab2c9f800de081ea430002f480ec4d614c00121fc5b0000a08005d1022b6c80140800287005cfc8096080009db7be78809608055a900793c809c08004fddc1ac48036080e3830001e88018080a00d000248805a0565e4000c0816d71001b8c802e0800097120c00806e,
  0x2a6600048a39b3000140800611038ee8806a080107302c9ac8030021984007a09e5c0000406ae18012c03a32001e8080358f002d70810c08049e70262c880c60238a400920879c6300009880401000347053cb8800cbd9b10003218e44400360800e09002ea0803608003c707e3dc816808075a700049482520802bcd00068080a61f9914007208002a16eb8f080080800a7f00c1c0803a0800641005304803eaa37500040396ff0003804d62000b80802f4d0020108074c8e17800040800683009c008012392424008a08008f511f8c882c00336880114080075146442080fa08054fd000b04804e0f8730000e2dfe140024080568d0005a4801e08009f581d63080d6082c971000084801e02fa7800240e364000423e5b3c018e0801d4b0aefe0800c447448008a19c424006a6a0da000384209b000a627d8b4002a,
  0x8008ef1dbec080140818d45001958801e19bf74006ad979b8009c13a97000f0061e90000e0800c9101aabc80040835261000144803608001c108002dd02e9e10038080d4f9002ab08006044fcc000a0821491000090803c048fd8002c31a2000022d2c474004208197750000a88068280778000a0802d4d071fdc8056209eb8001006205800265d8884011458561c026e0801e4f0007f882f00800557160d4882a6ce41cc00040805e0d00180c81640584e40012516ba800040800593c85ef0800208a49c00041ebed40018080022d080074b00adc5003008005b3114edc803008007b502580c80660800095080013d53e3c9000e09dc0c003c08025930054f4803a20f7c0000611df9c008c1d389c000608077ad014fb0805e080011b080014b2f3fad003802cc8400b812f564001e080058f009e88805c080543500fc808016080029502d41480420afdd00018,
  0x5f9d480014080060700adf08030080035b5c0570808818870000143f8a28004635e6bc0024aef8ac0042515b80008412709800080804ad500296880300801af3005fa880240800821b902408030080b17f000860802808009d90924308060080a63d0001b0800e079fac001008002f513a3dc80360801e07108c4880088435c800540312b00024080819d001298806c083fb87000170816204a8f404de08020650a4f7080d2149c94007a02a00800040800e95002610805650cc24003a080033d017d30806809634001ae07b75c005a0815a0d0001b080d2080285d0008f4804e6d2bd0007a08182b7000874803a0801bd10e03588008080f89f001438800623fbfc001e08050e3001f7080060801d390348dc80ee05f148003e095874700001483f69b5ba0025e080457d0010f4801208001c9044380802401da68001c155700004e2944ec0012,
  0xa53728002a08072c70078d480240800a85075a2480240788ec00460801f391554d880680a2742900000882e0080260b01ed0882301fc7d80042080823100035c80340954a5300000c801e08006cd050a30803803766000484dc330001808010f100112080360800b5d04c9ac800a089d4a100006081bc0d132800560a8f4c000c26a2b4000a0267f0000808243a3000080805e0803023009b7c80320e2ba0026e0edaec004208001f31077008170086fd8700002080be9f68c402a21ab360001e0800151080045d022f0500280c7224001421d96c000a080285b0c6e28800608006078a179480200f33f4000a0887ceb000078809e1956ac010e080015daadaa0801e0800859001abc800a0e89b0003808001a501846080240802a6502e0b8801608012fd0038c48074080017518a08480521ccaa0018635b95c022e44503800e60824ca90003bc819c080031d0eaccc828e,
  0x2e6180010080d5b5000f18805008000d3024698803a2e952400143784cc0006092ad5d000020806407f48800e0080008b080065503f7e9001608003ad02b86c801816e09c002c19153400427e54e000220bddec004e080000b3e0940c04a0801feb001a6c8006080026900eba080180ad530009a0804a0f000c0c805c08111eb0002bc80f008000d30328848138a225b4032208004072483108024080221b003c78801808836c50000a8801a1db7bc0108080022300914c82921aab10004e04b5640050080422f00094c800aaf80c0005c08258290000888088080080f3f2568800c057120000820eb10000a15ea6c005008090070123dc805a8a9c2800be081ed8500008483180ed06c00080800a1308ed2c807c080130d00141c8014081c835000ebc80060a42000022a93e3c002a08003975ee0a8807426a980001608002ab15d1ac806c0810b8900099c8032,
  0x8feae9000030800c0c31680018080a58b0093d88012b79144001a0800065059c50809a18caec0026080ac7f000370803408003771a0a4882040e19c0023a0df25400f001aa240020042ff4002808053e900030c808c0800119080043f0109dd01ec26d86c00ee09c810002005693001de01cc8c002c0814009000364801006516c006608026530e86b0800826624000280649b0000e08025b1005f84801e108668006c0804a89000340804e081cf15000104803429f91c003e08003e50ec140804208011ef049f0c8036080048b0082d0803a09b3eff00000c804408008dd235d84815c4f91d4000c028b7c000a19f0500014d48e38001e72ffec0058455d84001808000c718e7cc80306541a4002a06c4c8007a080028300ef3c80b20807aa1000720820408016450f4de88162a54764048e08002dd018f288034d4be300044,
  0x1c55ac00bc0ac0840010056fc402ba0802bf3001fd080a804a920014808033f107ffb080c8083c6df00010080ae0d8d0400d0285a14000802ad3400960264b801004fc9080128080a5e900741880d015d968000203cfdc000a09c5400086080019109cc6480220808285000210802a31ad6c00200800b93053c24806a08046b1014388800c080042539cab0801e3ded5c0014080735b00777482623a41480212054e0c00661036b8029a0803e7700b42c80820cee20001e08100490004a480d407ef04000c224b7c000c04e74c000a0905cad000018809203e47c000a08000b50201c080c60853f8f000054808410a1e400180800d7901c8e4801e08011453cf2408026259a6c0066d2c268005e2fdfcc00363f7b00004823c550001a0829767000d84800481de3c000e09fd8630000088064,
  0x807dbd0004ec83480ff38400c007230c017a5804d002c4bdd48800380812671000d78806430eeb00060bfa9f000080cda6000109b97c000143939c80012c5078c001208003cb023230818608389c009a0848c4f00021080560801163010c84801e483cf8000c080050b007930801e0d19e40078080064912b57c803c496924000a1617d800147935d0033a021c54000e082a497000560801e081a2a30003a4801608008330087a880081ed498008a0813fff0001cc80ae0807d5900de2880ae0805cbd001ed480a20808bdb000a288106080008908001a502559d00fc080963100f39c82220816fff0011d0800808005770032c08006080739301468c806a080109d005be0802608003fb003b3c804203fb30003c0815ed100017880f408002e77a6730800e080138b0690d480100802e790007148006033468004a080276b0212cc802a0806ddb001180803cd254880046,
  0x81b5e7000738805004c688005e08006850044dc8006738030002408036f700e08880a808006c51e49c880b4065eb000360805cdd0011dc802408000e508001a5022495001e26a6c0001e08c838d000054800c0800095153d44803665d000003c08001010bbcf88054080001f080008307c861006630e63401fe08388bd000168807208006f102d78c809c080074f0ea18c800e01af60005a93647c00125bf8f8001608078d3000c84802c039cd40046080023902647880740800c89005e7086187e6e200010080006108001eb205bc1000c080015b344bc88026080038b04d65c801e0801051001ea0803a077fac00420800e4b0dfd88810ac52d4400045706240054640944010807b7a4008c080b4c100055c800c08037a900178c80bac1a3900106080cedd000b4c800c67757400bc080fb9300020c803c083ffdf00004c800a02b3c8000cd4bb90000e13313c002e08032590009a88042,
  0x82b0f10001e08018080035f2667f0800608019c7000e4c80140800043080018d036a4d000c54ff4400160801f0103af68804203a23c006212bef0005a0801615001ea48028080341302f2a481b20a1cce50000088184183300006c31e0d80014283000006014b84002e80800f59015e9083c008010c9000f7080220807dad0142d4801e4d6a9000061330a4000e870db8000a080044901830c8008080024b0cc04c800c144a6c005a630118002a0804e2b000f7c804643fc080036080102105f364800c080915100468c803c34e14400440821d3f00014c802e0819bbf0023e880060801ec100477c803608000e90800295026a6100d24f85f400420801949022e48801208000f1080026b07224d0054080563f01892480420467b8005a0806f1f000c9c800e08d0a59000058802808023c5017c588048080545500370880082f2fa80046943ddc007ab3a4180012043d0c001208000c71785e08004,
  0x269e8007a080042500848c838e08025f9026ce8804e080112d03060c800608031ed004410805a08007cd1336a4801a1aa1d800720801e3d006f4c80060800d8100f838809c0830e5100082080b204bda4011c0800c950016fc824a08018fd00cf9080980256c0001608395e100009c8048080163d0097d4801aa0b6d000660c8d1c0012c80e60007008006f100678080f008017ff079320809e08005b30ae5ec8012571c40002e4b23c400f808030c700349c80fa08003731af100803c073bd80002426004003a05ef50012e08010e700dbbc8022080abaf000390804a0390a40024081268b0000d4801603acc800307a278800ce08003e501f03c822e0a4ad0006008834250000b080e2080111508880c8434080606b00878c801208002c5ca6d00803c8d26c8002408041bf00074080a6080006102f094802a080128f06d8608012659f64001e080211300294080da0801d7500550c8016,
  0x2786fc00180b8e0f900000480583b0b2c002408003a9062db4805605fa0800d008008cb1ffe488030080009705ae88808017fde8002848f108002008000c5056338803a37976400b0080876b0088b480ba08071d100ee7082a0080283f0005b0802a01a5dc00d0080186700956480c80811db50040e4802e080337900561080603c65d0002c083b9ad000368801608000e50a3584803053de9400360802c41024300805a083522b000084805011c59402620811ccf0001f88002a4869c0094027444003e080003d0800281078d41004002f4c000320adfcc00c41243a400260800fa7014318864857d618001c08000bf080010f1338c1002476927800085b3fa800300805701002d28804e1471b40010057ad4001809a8bf700000c8086080374900ad508046c8cf4c001219c62000140801fd3002008804808002bd2750a8804203c61c0010080006d080033d04aafd004e,
  0xcc9080004080232f0051008048080002b080091d062431000c181e7800ba0c65c400860800e4b097c58811a08096c100028c800a0808d9100381080060800049080008303b75500260801f850931888042083bc6500014c86fc03d4e400347ed8fc00a494c0f4004c0804bbf00171c80ea25f320002a0804e8b01505480200806b5900248c8034081e4b7000f6c806e09c9ba90000088022444a8c000c08026d503bb8c8066be5f6000080802e3301d650803001feb00016080035532bcd480122c4d20007a03175400660804b65005920801608000e908004cf03c4150032080a247001c1080b208052450011f480120cd2a800da08001b1028144802e0800e35002ef88056080202d09973c801657a3e000b4511518042c080166d0274208198080036d79c41080140802273006188800608003a102b6cc801e11f9c0010c0c3df8001208006071efec4804a0800d1302f8d0803602fcb4034c85ad840008,
  0x8033ad035030801e0801ec1002b648262080020b04a130809016191000084c4aa0000408143c9000108807404f510007810fcc0017e08005e7080084100366d018608059750003d880fc0800fa702ab4082a20806fe9003284800608013450aa03080420800119022f9c8078080048101249480361525f0000608048130068ec800a0368d0005008000c5080052901ccf1001203e10400106b93040012351be80012079284002c0f24440060085a5710000dc803c027574001c01b4bc005608001bb04d75081b68ac31c00b2080003d080016f05dc01014008000c108ae808180078380002e08000bf08002bd0dd8ed001e0a8d68008a080d5590013a4802c45a49c001c053124006e083bae90000c8805e042a5c024c02127c00b00805e7300119c80a008091450045cc809809485b50000148040091c2c0008b5592c000a080101f002fa080ce0314e40006b3e4480078,
  0x800a8b01020c800e080031d0636b884000800d8100e958804a0800c310229f4808a08000ad2371c0828861183002d4736e48001e68dbf4006208018b3033dd88028592ba8003c0800287021840802c7601c8005e0802ec3000e34800c080103d00747c80360970cf3000018801e08004c700aee4801e08008230a1430800808006cdc722e0803a1e71ac0020083311b0006bc801617b2c00074134ea80004679e3000ce63379c000a08011630dc3208008080075501e6b08010072cf000601f7f70017c7578580052080109100144c80aa080179f036340800c0bf0a801080800d0100171880dc040fe002cc080006108780881680800bf503f41880240803215004f108028080043fda2320802c0a4c53f000008804c0896b290000f080120823e5500024c8108075384001264b1f800909340c80014470690003aab34a4002a080ac93003a688114062ca00008,
  0x2cbed8003c080050912cd20801808002c501e450803808001f30071c080720419a400b808017cb1765d4802a1124e8002a080611b0010d482cc0806ee900d5f4819605c100001a08000ad080022303cc45000a08007550065b88050080431f00c1e8801e093266500001480580810c67004404802008064c700718480340801a7b00275480240813ad70000cc803c035ea4000e0b7c38001c08002a1674850808c08000430800199044d6900541e80f0002e080cf070057e4822808320f300009c839608004fd0246a880021b73b4007e0804b31001528804608006d9009504834e08026830330f080080800161175f6080580800115028f50800206d774000c0672c40022080001f23b710800208049190004c480ae1a959000120805df100104c80300207ec0018093eb4001263308800060800e9500f91480060f70c000060800d0f56bf94808e0807dd501465880240804bb30003908024058248001a0801367003d548028,
  0x80acd90001ec80321afaf80018c890c8011a08000f16f3b148052c4a25000380815119001420804c59cfe800540800373756360800e08007db010294809419800c00967769100030080358d00b7308098a62160003c0803607001108800a1ad2040026080055700b58880040801c990c5340806e23ab840046979d28016e080103900140484747e43a400380818e71001684800a0805a01000570805608023bf0049ac8048349064005226cf70000e08028210050448016080127d000f78800e080025f08002ab0470e500c608009fd0021408076080cdc1000ce4816a080012501f600800a0802e010541a48014155ccc006c080170f003a3480162253c000b60803c0d000a2480ea087a23f0000808004080b303001a88807a0805fe300898c802408578c000a0800d4f069bb880144800002adf6b0c108081052f00413081cc09547801b2044d34003c080bb3d000274802e08693eb0000608024,
  0x2d93800f00800cb55a782880300803c89009d88800468eb90012e24c5a4006c08036110109e4811e09d86000ba0d83fc0006080397d0005a08044085ad450002d8820808013af0114a8843408046cf042020806408011d704d0b8803802f558001c0800f0b020010800c08000c1017958803608885e300009c801e080006b087990800628f104003c54c84c008083ea54004608002830184e0807421e938001008011e70074b880089cf7d80006043994009c08fd2c003608aabf30000688108d271a80004484b000026080189d001cac80a8bd66bc003408010f30290f480320662d80102a1aac40132080050b030ad0858008005ab0f56d0801a9daa5c009c08652010000348010080395b01944c800c07343400062764800078080017f08001df00cab1008408119a500124880260819bdd00031c802e318d20006c87193800600801df90033788006,
  0x4da3e0000c080a49b004cb880160ab4ad100000c80d2087371b00019880200975980042080023b02579c803a08004450a85408054117d9800bc08b7c950000a082fa13393c05805c432400180800fe90183fc80aa6150b8001e05bdb4000a09588eb0000188024080cb3b004a1080020412dc001c08000951d70548072092970001807014000246529380018140358007204dd6c001a1c98b000421b38cc001e08002e31e293080d23ca13c002208000e513af28803e086d585000154801602e62000140800c070026d880581f70e8001e083408b00012c816a026678054408002e7016e90808620018c00281c04dc00180b0c4c000e04a91800160c654c0068080213505528c807c13bc84001e080266f0009a880381e2848002a08084af015d9c80dc0803b9f00272480962ea4f0000e09ada4007e,
  0x800a8b00216c808c0802b3f004e748120080179f00b23480be080015b02f328807a080048101d0d480c608052c9001478800c100044f01c82080480731f00022c7b27c00380800dff0a7d04804015b874007e080b6870022e0806c5b0c08028ab04be4006a0b98e00132bd1a4c015007040400120804a57000cd880020979dc002acd56a0003008007e1c4cac081f850f21001ea0804e0500768c803008000c108002590212c5407a075f38001e093c5c002e08412b50000f080c60800b9309e40c80202119fc001e0f3d180120080ade700015881b044cfc801987a105801d80e9e08001205b53c00060801b3b005b08801e08003fb02634c806c0809e81000804800208766b100004080400800c2500fcc080145b6bc800040800d85026fd08008080032902c60080160800493003b1c807e0803b81000408800c0804429003fc0809608005f31ee7cc802008040a900f5d480ba,
  0xd0e0fc003805602c00940d76dc002a087e4570000788008051638008408007bb168eb08190080f925002df0808c08002f5020558802a129a8400e2081ed73000240800c08000830510188014080f4af002080805426b46800a04794180014047cb000600bc6b0001608023c90158f480020ee88000100801093002760804a08004251d9b6c80186b21e4000c19c7ec000c01c154007e0803a130029b080540e6df8002e027edc002c077504006c1f9fb400160229b000060806ae10214d4801408ea2c0052119ec800da080a39700019486d626ab28000e92d20c000a325ae800060805ffb000a748036081c439001470803812f2c00006c7ebcc002808037d50066b480606742740012080040fcdbd8080c2037e9400e40dc8d400640568ec008c10c80400a029e0140084,
  0x80445102a024801a05a0f80066080094d8a893c80160a5de00002080ba2b002b24802e08002333b84408030080091d020160801402f618007e2d9a3c000a15d548004a266e04003629ad48003a080078b0bc304800880c2dc000c669a7c0034028c2c0060031b54000e080223900d108802408006650fb780803c0807f790042e8802401ab40004e18992c001e08011c301f2c8801c080031d0d98f08090080332b001410800808003c740f180803a080006108002e307641d026c3592c40034101bec0038080701900397c8006c716b0003a6993fc001e11982000020800d0f007aa480f03f60bc003608016cf03e690807e08004a3029ac480be08024af029d488056080035b004aec8028c1cc44006889405c0040080833f00dca480560800683008ea080180806ca9004eb08024080f96d0005d880180341380004080037106d53082b84a184002d6,
  0x8003cb006a6880080850280024080ca37006470803c0801d7b0dcb38805ad86b8c009002488c0052027ba00026038efc0006061bc80040128e98011a08013570021fc802c0800e17006bd4803a0800aed0cd458803804c32800360497ec00169d4dc0007e080013905a30c800c082570900066c80c8d9eb0c012a08002ab0541c8806e0801a1101c17484300ce67c02c60800011080046310120100160800be10550bc80120ddaf00002080a83700a82c806a01b4680020028108008a03a264002a0809df10019308016081234d0003b48008110d340016080038fa866d8802408011150016808032080e4170024a4809a08007bb010728801a080d873007bac80760385c8001a08002591d6d8c800a0810a7b001c80801e0805cbd0002f4803005de340020317df4003a285630001a0804ed1001a8c803c5bca7405ce0800d557ebf8880180a1b6803f6,
  0x5600000fc080cdbb0002f880220800a1f00255c800e086da930000f8800605c78c0012038fd80058080467f01e16880301d04a8002404abe000060847a83000294802a0801231006fc0807e092904003608003b90b6e38802632f65400160804db1026be0808a0800a93007fbc822a01c71802f408014bd1a2b1080a00233700090087363f000030802408000490572888090bcb7e8001e39c5ac0006106080001e4a6c9400c2080376101e1c0802206528c00cc08007b5063fe4803008007570044ac803007c044018c4af5bc003608027170560a0801ea9413c0020356dbc00180665740006080313903275880c00800f2502b088802408c9d9f000020808808016e113fef080320883b8d00001c8046080035b0412208068020b300270616c90046008013912763f0806c08062dd0034088018081794b0005b8801a8bb8840034080dc9d00492c8012,
  0x44c50003ac47f04000205d368003604126400a6080026b02c4c0800e08011d712a4cc801844c584002209b7f00020d140b0007e08004cf03ab74806608e5b80048568468004e081684d001b7c80a26e943800dc027a8000780437d0001a080018d11bcdc804e0800551080065b005e41001808288af000110808408060ad000c988004150480001e04ca1c0032b666e00010309540003c0803edb001008800e0c71a400540803c5b00250c801e08022f700dc5882a61eb91400b46eae74051c33712c0016150810001e0801df900c0e4804e08010a5007248803c080946d000a208056cfc0d4003008003fd022e74813e0842c190001188052030d8c0084080086900555c802408005574ddb7c80122955c0002008000b3040600800a080d4e300279c800205cee8004c0804bdf013590807e845d54008c4c5a3c019e,
  0x50e5c0012525150005604a4f400a01414a4000603f3780008080015b0800713010c79006c080374f051b30804040905000360800ceb07b72c80020af4600076080ad0500966c800e0800623858da8806008aea9900006880520800449007f448258083f0470001a48176035678012a7e69fc02ae080187716e1e8800c08001f308002bd0093d100367fa2e4001c09299bb00002480140800b89003f74801e080933b000478801628000036dded48006081ad3b0004b08036095e71900000c8036080015b08002c504b979002c08003fb0485e080122a23bc001208008bd01106880ea0828a030007dc800c1f4fbc018a1fc3f800d801c7880024080022301392080120800f53006264800e0802afb000da0801e2f3ddc001208001bb00e9c0810c026508059a080bbb100150c8066295de8002c16ee90003428b3d800800801d350aa108800c080205f0cf85080660b798c00240803f3b00c0ac8066,
  0x80883d004528804c6c0f0000085a6470008a08000b30266748066080025100cc50800c0800101435c98805a048304001846e5cc00dc0350c4001e8c6ca0007201aae40044420a7c003608011c501fcd8804608002a1091e0c800804a00c001e0800ffd25d710802a080243d001e74804c08027af04601480320800dc901a36080180800283005890801e0800257080082900833d00a80a3964003408133c70008dc80560b77f0003c3b29780012041c2c004608000e31cc7e8803c0de0f000b608082f901421c80180cc29af000004802e0db3a8003c08005cb002940803e084df05000094804e0802ccf002738814408170ef001e20836c080016f00d31883a0130188001a6ea8bc007c08079a30002f4800c0800d010f12fc80a20800ec302af008030080d27f0014a080080804e0501a170807008409810002d0805406f1980012081affb00009c800208f1b3100002080100803f5f0083408036,
  0x42450c000e080052703d898803646ff7c000c0975940022080128f033b70803808014d512470080100800137050820806c4bae78005a3de414000603835800ba0800a999461dc8002065cb000300801f91000eb0800408012531bfd98801e0562a40024da4c2400120802333009840809c080397901a988816e0801b83008124834225d0b803e6145274004610f4d00002024e5c000a291c48005a0800b7b0046a4804a0800ad9025690803c08045f7013d688034a3a9d0001208005d1003e04806e026d1000d80801afb0184a08024020ff8004e66e974001608317e9000690802001e9700048080002f08000b50f8301001809437a9000010802449c0b80006085d64d0000dc80520801db3001c38809c08056b1000720813875aad005824970dc0072080083f140b9880180800d134bdf08807a080203301d11480968e43d8000c081cec70012e08024,
  0x8016a902b138800a08014a1100284800c0803bcb00162c806ca5e484004409a814004008000b508003d10377c5004808000bf072fcc801208001b100e1d8805a07935c0006123cd8000c0802aeb00276080e608008a50e87ec8070080019103495c802a0802bcd00072085720802d610136f48144064484003a08000e910914080305efda0003c03214800c8045d48011e77b0ec00e42b635c00260c91a8001808001cd05d1b8802401c07000840808923000278803c05b5d000300cb570000c092698002a35ec1c00040744fc002a0803fd300dcc8800c60f870004276a1b400ba270078009c1d4de0001e081b87500021c81f20800aedc83d0082308a03a003fc080166f0592288070080380504b078805a0800223019a64800c7e39b40008080078bd404a480780921def000014819e08002871bb2c080d008007790044a0801208000717c7d248054,
  0x89c6000040800c6d04f098801e080080f0025a4807401a4dc009a080cb99000180803623781c002408022a30f0fe4805a08001a305cc588032021934001c080904f002de4801e9c2040000208170d50003dc801e08002a5dc1b00806a080ca0700308480120b2428000c0803c5b0048308012080aee3004df480388eb374004c0800049080006b8e8ce50030081f09d0006b48054035f64004808022e5000a5c8038b8630c00a829267c01c208006bb006278803408000670f1680800cbc22d800124a49e4006e1e7fa8008e08036e900dc44806c03258c008a08004cd0473a0800c1bba4801d60800cbb00611c846211d60800126120740016267a98002a036cb4007210ce90000c0800ad92f0aa8800e08003e5080049d011bdd007602f130000608001b705ae64801a357c70001008278570000f0800e080068501d4bc803a080006108000712b5cc100083731b0003c,
  0x80010d086c2c802a09faa0000c081bf2f001148802215a56c001a080b377000970809447c8380150080028703ba48827c08d4153000030800e08003b301fd3c802a08010fd02b8e0801e1b4b940036080d559000b488010020148000e0bb1740012b5c6280058080004308001b117b309000234a1440060728f0c01f808000b3036f7c82b808025e1000784813803235c0048a041bc005808627e90000b4800c0804f090003e480420800161080017b027559001a080295d00704c809c418cdc0004082d763000864804e0800827001f38801208001bb041b2c80080803dc100163c803408069470010a4803053b83c0054080e4b5006ad4800608008db03c46880b60800cfb005ce4801601f1a0002005a3e000580800577018ff08020214c30005e0800cb91cad9c808409fc5400300800e75237d5c80720905b4100001881ac80d4f00198092d8bb000020821c0808e7900785881c205e91c0282,
  0x802285008d388004080072702e9e0802401ee2800140803127000610801208001df009e8c800a0801499010848806e0800e270296fc804e0800175064f0080ee08546250000cc82d00802527000bdc801a09c9b000129e291c007008841c003808001d31228ac800c061a0c0046098c0f7000018804e080008303b484831806213c02f40756e400420800277049e00801a08004a9207d6c807204f378002e08004a3010be480260808867001c40805e5db184004e081180d000bb880080801d23002b8880067e4a2400060800293109640804e04145c0018080199300135480ac08061b500435c808601d3b00232080768b00030c811a2315e8000871edc800400802a5f00bfe8808a08007eb82edd4807a08199610000e08030080040f018200817814967001500801bef001050803834d000001609e495b00000c8008208c6c001202e8e0004c0801e4f050bc8810408103cd0001008006,
  0x7014400821708b000500800c890076d080061e8fa40082080013d080016f00ff61006e092328d00001c80360800ab502db0880fc0800a75166a608010080161504ec0080aa08005991a00cc801607a280013e08000830380f4813a117670048c420698016e0800bc3035fa481c808070750135ec8084342dac003c5b51cc0046546c00003c31627800120800b515b4dfc800c05985c00388c7b5400160805441003570800c08011c50023e8800c080051b0358808018094bde100003080601e1890003c2b74180080088c9f3000088803a085aac001e0823f5d000078800e080027704087c807e02111000d6082a49900072c81341cd85400580800137303324802c0a2fec012a083dcaf00012081b03cfa80012c08023350d420882f43d5cc0004e08e71c00420800065080006b1c4a61000e1a3c9c0042194f8000221f7a3c0104080b7910007ac8006,
  0x800fa7138080801e0f5bcc00760812cf1000588804a0800b1b00e6d480100809f610006fc854c02604c01040801085009fa4802208050ed0026408002080062b929f8c8028db612c001e080004f080006d69429100020800dff018e9c802a0834a0b0003c8805a4eb74c004e0a0d593000008812409d5c000c22af94c000408000e524a07480440800d8119841c801e235c30003c1e129801d4080270001e0c1a919000004800a100001f07c080800c076cc800300c0b28000206c3a400580832cc9000084802a19e600001408000a308001070b54c900541e9af0004609a57ef00000c80901cbe64008608037f701a668808e26397c0104b473cc000a044f4003a2080357d0011ac825e08009a3757740800807037000160802203006b1c807a08001af0381508028bc10c00060087900007e01f1f4002c08523400244ef53c007826e0240030,
  0x80a7150009b480060801a7b07017080143f1ad8005474c50000720999740084cf8ce403240d558c01fe7bf5b00028211980001e080107b00438c8024b3aeac001e08002d702bd4081708e796001425a2454001e08001b132da208030181740005cb1dc5800640811db50003c0806608031ff00168c8024349d1c001808005cf003d5c80600801f0f006834802c0919dcd00001c80480802eb7004ef4802e080526d00697880440b71d0001808006fb06c640806408b1c7f000018804808000c12b9ae8845c080016f00cb70802c028a6800400c103800683cce38003a0e23ec00a408001b703457c80720800d8d0019888028080926b00cc1880144827d000182e564000100a99e000b6080090700242c80180427e400ba0801e01000b90802a0809e5300ba3480ca0806fb5000d3880ba08024fb02880c8062080bf93000cb0811e083138b0001bc801a,
  0x829cab00011480bc05404c002808000490dbf248012b581980032080044300473c8016080597b017778808c01d510005201a3dc000c08005d1004a6480081550fc006608029d708940880040803cdf032790801808001c16f8d60803e08010930208e4800401a754001e0800d4f001320801e080474d03759c80840800ffd25704c8062080b15b000328812c080730d001a0080cc080043f02661880a8085bbeb000028871404b9d000580803991012840802c2c9b78003a080079d24c54c802403e13c002a1636680002036f5c000a0800449315e408060b32200002408018ad204af880620800ad92a24748010080005903e19c8042b40270003608021e500decc8006180001316ba0880240800313066f308020080010d3e5af0803a093221700003c801209afe990000188002084274002807c0ec00540814065001314801e0819b8f00018080900803f91039a20801a028e2c000408006cd0d36748024,
  0x800d850016308070080612d001350800609ca44002008000e50afc9480d0081990700126c80eccd97ec0006080118300dca080160a02c7b00000c806667bdc8004a080013703375480780508240016080176301f15880321d428c00300829ad70000948066080a10b00020880e41164e0002a8eb19c05b20802173000c38801627359400cc042f2400145a59fc0004027d8c0042080a2c50014d080380803d33051e00806408005930243d880360800cb9435114805463456c0042080f911003ba0803c0207a800560802f4b024194802a080250701ad28804c760ad000c2080303b0165ac80821b9198002a0877dc700006c8032080184316c310801250a494001c0802a2506066c805008297e500008c801e2a38980096080013701061c801c08034c902bbfc8098708e9c03480908b3b000014803a0800a6f00b58080060a133400180800f0b00aee480d2036a20028e,
  0x8001c901cf38800c08001cf0c5fd0803c0802abb0009d88030080c173002358808c080004f045fe0800a080ced7000804802c047a74007608000251ea2a8802a08aeac00e60b0d4b100000880ee1852a40036a3f32000120800e21001704803e08009d90160c0800a080b683000714803c43cd4c001e08000e304579881ee2026e40286812af000f608010fd44a2dc80e603fef8003401d490003808009c7001c0080420f854c009a15c1f801582d68f8002aceec3c003a896130014c080042d104338802408010032262d080160804fd90007a480420800281bc7cc0809808070bb000370802828bcc0004a080335b01333c807e1800007b4ee70801831280000040805197001ed8802c081089d0012a081060994a3700000c825429bd3c01840a4391f00000c8162080035924a7a080d8080a723001dd08056080029308007370089ed0046811818001a080039715db64803619b7780024,
  0x80a24700e508818c08013451a2350814c1d4778000a0ad124007266bb20000827337000a2080025104138c80e4080f56b00082481501000083367eec80420802cb30009a0800a2f0f34001e08006b91ea29080600800aab03ca50803c44d79800020fc584001ed00c18001e0806c9700151480160800137080014b019591004208db27100003c802a08043a900592880a808007c3423c1880e608018a71345fc8468081947d00023c80660803e63001ea080040800fe9313668804e229314001208001fd018b28800c082ca3700054080201e470000f4083bee50000d8807221e28c00200da62c000433c99c001a09c44290000088028244f98003c0859e6300003080b41c02480044080014b080025100dd010046080a3f1006684802a080468b02eda0801808002bd00bc10806e07633c00346bdb7c001818db6c000e08011d704082080409f8be0002a08001cd042b0480300836fe90002c48042,
  0x835e4001e006638002340a3ceb50000088102080265300399480464dc26800120dec8401087c458c010a08023ef00e5c082162c990c014808000d319646480127b8b200002053fd4000a3796c8003607eef4003008028ed00108c800cb5f944007409a4fe5000014800c12d58c00340806ef900771c801808007bb0a5b64803c0800da3002afc80566f58b8002441eba000580800709028710800e0cd354003c0513bc0052080094d006cd884980843f7300025882fc52621000060804bcb000cbc80280800107066d8c808c0802969000dac8018545abc0012080778100a1388010081d70b0003d880360b409c005a319a58001a08016330031dc80b4081a22d0000d4800c10000654aa22c80041062cc002401ae8c001408098e3000d848064086048100003c803209155001843857280014080069d00cec080789186d00004,
  0x56a3801fe080025108005b301266500940802051057abc800c0801b250083ac80060800cb502019080061176840012080075507ea8080300a8660036806e270006c33db28014a08011f5000dac82b2080094305c08080180802d4902cc30805808000890332a0801e03417c00300801039243bdc801208006d90103208038d644b00024086ff6100002880163552e4000c0800b1109aaf4804e58d6b8009c127530000208001c908002dd00eefd002a080045d0218988084080581500155080b21606bc02cc0b78157000004802403701c0010080010d01e74480a858c3a402dc4438ec022a01fdf0003a080095f002664807e080112d0685808014082ef970000f8801618000079a1c1c806203fd58000408000292875e0804408000b51649c8803a080a60300cd2c80324000002c85d2cc004100001169d998804408002690480d0805a4bb8c4002a038098005808003710117d8802c29e7200090,
  0x80040f05d86c800c01b9a400700803acd014ea4802a080ca9d002910804e080020901041c80480800265368b74801a080045502233080160800c730055ec803e0800761022c58805e08096fd0006b4802a080144d02afa880f2a5a9e400ee0800f5958162881d60800fad001e64801e0800265066850801c03a21800781ba068014c080083f001db081ae5ebfb4004a08003b9005e00800445a45800f201b454011a080c2110004a080be785bec001a0800c91405eb080060805281008ecc80940800bcb02031c802a08000b3298848801ec42dd40014080813b00fc34804006423c0002080348100d84080040816183000798810a3cb0cc0154034d6400b6022df00138080930b002ae08118c404d002840800443031e38804c17fb500024030318003c0800b99002fd080540800c6100262880140800a81057ac08040359c4000500800f0d010060800608001bb0516d4801808023c502ee1c8036,
  0x80f595000c6c8026065e400040080e2d3003cc080741443380052080349d000d5c8044bdbe54005403dc4c035a0964100082080227301dc7c803003903c001408023e30012c4804017f274002a080b3c50001b0801808001cd4d22c080243d08a800ba08025bd014eec808c2d8fd4019e080529d0038f080040803ee701120880180800869d36668808c0b11a0003a08007eb02225480180d99d4007408018d90013248292080003b10dcd08048085e54f0001e080363212dc006808044590036448024ce61ec014e0800779007c80801eb53404001a0391900078080160f009f20825208012230086e481fe080073701fa80802201baec00a27a6568000608001190a05b480545cd24c000e080106900300880d60801d9f004c74801208003470f5898806801ca6800060806727013bdc8064049c8c005c080076d0192dc827c01d17400c002b3cc00e4,
  0x80440b0003b4807e080015d01a3b881a4065dc002e4080017506a2688016080204d004434802c044f140040104acc00f208004fd25cf10811808096310010e08008080b0cb000890802e120f540134080c7bb0040f480700a2515d00000c801a08431c9000118803c609a0000300800a932d6f2080b8059430004e0801aab0a47548030089700d00006c800e0a773a50000088066b5b9bc002e60bc1000f801a0000036080f42b000bb480ee08008210144d88504087f9c100003080120807c8100024c80123202f80008080079d0500988066080006daff94c8036a029a0001e0811695004724800405235c003e08024c5014d20807805339000ac08000e936a248818801bea800c6080544900dfc4804c1bb42400141a2d4400420803a2700cb7880365affbc0010075aa4005004507c00460800161063480804a0803d0d002834802208005090099d8803e080f773000c348010,
  0xc38b500054065da8002c080109d06f0b0800a08015c11622dc800803712c006c0800e7101627c80707c1ab400b608074390010d880820711e4004e01bbe8002c08066f500ecb080720677ec0048047af400180801d3900ac0c80103d2354001e5039d000260813dc900277c805e559698000816d0c800160263340020d2037c005e08052ff02a450818042a6b000380bc4e001f00809151002c408056bf9744022601ee8801b0080015104141882ba0800175080021d009b8d003c0743740034151c2c0006084437d000048807e0800f5b00258c800e0804511000670800606e18c00060801a6b096898800c080139d0e1340800c0803f79000b088060513ad8006c0f7d90000408041ef01102880020801bd9003454804609e44800380800be9003ae880220269f400780823d5900006c80360800355b28ac8806808000e3029eb8800a,
  0x83ea050004a48078080299b01aed4802a080074f0d794080f0a8a9200120354ea0015e0290d4009408006f102727c81260800f0d00bd30827e6a605400123584f00036081f0b500021480040897f57000024801a08040b7027ae8801e49a3d400a808008c303bcd4802808007d300746480e4081b2a500137480e6d423a8004802b618000c0a73300040083a3ed00039080381183a0000487049800560db374017280f17801b8089cf8002401e9b00028080003b03cf0080088ad910000a08061f100dd4c80860800a31a48d90802e080a76b00042c8060950a840036080f7bd0001f8804a05393c0088b4413400960800abd4d3328831808025b1000708822447290000420f53440028080395b060924803008000a308006cd02163d0008080455300dc64802a05ae7802fa01fcdc013c03a5840018080399500057c80181e624c0006,
  0x8006555ef8c0806608152ef0000b48026482548000c080050b002e9080280800eb10021c080c008509390000c080080800ed1005e108018080094d065780801c031458003c08003ad4110f0820646954c044401ca2c0028080319f0020c4803e080ed65002570800a08005170347ac805408053e901077c803609cd407000018801a0801345250d748006080a111002b788010b4ade8000c0805395002eb0806c0801357002b988014094070004004ee7002d8d62ee000e40821559000a7880660801981009be4802e18c1b0001ea83b040006080c3e9003378805a08011c31d055c8012080035b161a30803008001511d05b0800e04aaac0082662370001808228c500036080320805fc5001c5480906a872400de08003138786e080100800119080022301518100180800a6f0c9e1080140800425013688802e08044bd02aabc802608000d3063c80804c49ab68006008001f30ef358812237774c005e6897d80012,
  0x833fc800480d9b88000408007b5006c30807e046cec003008160f70004a480563babf80028080044301bb88814a04f1ac01380803a2704a13c810208015cd073b30826408025f90055c8824c085dd570000308156080147100990c801408016b50918d4807205eca800906ac298000c080003d08000a3195c8100220802b99001c14803808001cf03109c806608008cb0020008006019e9400480800eed4c912c802208f2207000060804a3ee72c0006080009502a280801c0800251080046301273900260800dff00292c8048080129720007480061cd6e000540800283051028804608263e10006fc8020021e2c022e883d5001ba0800377961d9480365060d00024081c3c90013f88012080789700069c805c07036c00cc08013c304434482bc17d45c0036092f100008080031d01f900805a5cf6d4000408014e30563f480242f9f7c0048080004708000652c6e2d0056080fb1b000ac0823a08002650f1c7c8046,
  0x8d7fed00001480840b7b38900000481603dbf9c00e608ec1010000208090080448f009080801e080219705bd8c80d8080023901d23c85c407d3fc00049aa9f40014797ddc001c081cde90002c4800608006850cb418800ec097e40024080047f01f484801608003ad306c1880120f3654001e09d5003000018802c01beb000640801247061578802429cc40004202e70400420e1438011608072d900021480100800b2d0034a4800e0800bdd337ab08010080914500ecd080260b1d9c004c5850e40096426ba001d0093b000780080125f05ba00801208003a914b9dc800408042b50062c4801ab98de0004008004cd02d2a08006d5861c004a0802831000f80800a080470f00dddc80362a3c00002487c678000e31b3bc000a603c480048080094303e148802c080cf890075a0801808015bb004130800408006a1014d18800201acec00180800aab0346dc8036,
  0x808131015ad48014643bbc00540802501003724821c0801ca50a514c8100576054008c0d43ec00240a1c9c005408090df0027348078082075900038c802e22a8c8001208025cd011b2c8258080335f00e454815286cbd0001c08003770340c8802a03744c004408ceeab00007480a2081f547000ed880a0080026909c5b8801e080013901953c801808001c901d814808008004b10c2824802a0818a8700012880ae08bc62d00004481e40801d7100153c800c066d4400147249840004083a6c005c02371c0004080427d0026c481be08001fd01513080e40800d874e567882440800fbb0072c0823025f5e0011e08076630007748030d612a4003013f524007a080006b0367d0800c7598a800302cfb5800460328a400020806c550002c8801c08083290009908030080010f0f78f0800216117c001e047b90003480d5880012bfc2740066080575f000c188182,
  0x80051b197a24820c080073768aaf48342974860001c08008690265988014080307902a580801c2300e8002aabd8e400660d7bc800240458a00036811dc400021a70d0004e0801f910017ec8046092e3c900001880de080091d00221480183c30240020056414003408029a1017ff4807e080371b07cbd8806e05d914007008000e508004c102ad8d000c08018d90167648042080085f0035a080200807c1b0024e0803a01c9d4009207e2f8001c080152b019e908080279890002208243a30005c48032080b5ff000358802817a438010409f1b3300001082080800119238ec081022eb8ac016e261d20016808005ab0319b0812608002512ea244803208008e11a8ee0801e080051b27fc64804e0819c370021e8803008000c715441880cc0226d0001e0f0b8c002e0805213032748805a2d8e5c005c220984001c01dfac005418fdd4000806c1c4001c,
  0x8009a342aaa080620a68bc009431e9e4001845945c042888a7140042080521b0021108006c5425c00a20808f59002ea080be17c7cc00629b2760000a082dbc90000b48026080024107b68080100800607017220806e08002f90ab9f4802e08669d9000078800883603800180a40a801cc08198d300009082e4278398008808002ab08002cf019d8900020804115037f3c800c0811d3100172c800c08ac3d500005c802208000670800071071101000c08000170800223651dc9003e8337bc001608008e92a6e408038080130721e5d0801e081ab3300044c80340c18b400620807207002198808405d260000c0dffa8022208105a1001f04806406039c00260800a810044b0808e0866adb00003c800c056afc001e08003b90091808044080c4f10014c880588af588000c1671f0007a080254300ed5c80704408d40012086d68d000048803c08668cf0000c080085c9590000408021c1004e788096,
  0x7097100006675c840090248f340024544d1c00360802813000c908078163920001a0803f7d046fac800a08000ad08000e50a5019003ca4cbe0000608002690eccac8008182c24000a03123000500805c770023308084027a8800160801085001794804e10f680004e081d773000dbc801e08319030001f88272081cc0d0000bc80cc08012fd0012bc802a04f948001c0c3f60001822b450000208008e101706c800a08913f1000048812c080eae5000300805622ff4c00960a4c68023808517c9000108802a038874001808004bd0051fc806e080059f3af2f8807e229cb40034080aa390006e48026080065300a9d88154080040f32730080c80804b31002b7080a0081544f0002d0802c01abb8001e0800175020dc4804208002a1060c988046088ee9700003c800e94c8d0001c0800c0b13e2588066080035b246da480720802a1d006b28801a205d0c00ee42fc78000c,
  0xcb2ec0007a08001fd013ef480220454f80014461da0004c08a8979000018804208043bd002ae480322cd7600036032534006a0801f7502a4e0807203df4400c60582300008c82b2000180802417006d3080ba0800ef90505dc844a080b46700014880480801d350178b880286277f8002a080013308004b1017455004e0336a800a4a281d0014a0fc4b4015c089f4cd00002c8066bedb78001202e3fc00581f3254004e080280d0a97288056080673f00255480040679740054c63f9c001e080011501f650815c0800d2101579880540f83d0000808020e3008b4080160800c4101b00c800808008bd00473c800a0800313066db0800208014d50221fc800a0822f910000a881502156880014080018d2053f082bc080300108149881100809c9d00170880e4082f0ff00041083c008001a50e83f080ae124a14000403401400180808e6300020480b0141f640046,
  0x839851000078800808077ef003bf88018080137b017f78800c0800209441430805a0804bdd000434805a384f08008202022c001e08006b915cbb8802c0807e0500b47080360b89e93000004806a078ed0000e170b1c003a0800ec3001860816abfd0a401560f14200166080050b00c054802408002ab00597c80960800095028860852e785484003808003970053fc800408005bf003eac8012080982f0025c8800203b8ac0082080008b08002ef0574210024022e48001e32a74400620e7b1800c40b0cd0001a0828d4000c088a1430000a4800c23303c0006091d2000045fa978001e08018d70059dc807e080010f03fa2080806882e000ea082cb330002d48076733b6000080801949006f50800a063cb40050023aa403d0080283f004d6483c04c715400140806c7d0002d480100800eb7021f0c805a0801a51007440804e100000b08000d3c6d50d006e08061570054e88004,
  0x1f35000420fcd740048475734006e3b8ee0001c08140d10005e8802008bbf7f000028800c0b7e90001cc7de68000c033d8002300800a5701936080c640f984000c080f4210005cc80823c46f800240f5790002a08002b36f903c805a080157d009948805402868001580a56b0700001080a0080106900231080980353e00052238554000208739bb0000b8808808005db002d78803e08006b9061424804808123d3003db480125f3918000a080b1310007d4803808011051b314c800a080148d0fbee0807e080c9cb001d6480720800139af7400807e078a7400b4080062305d774804a08001af008f1880366ab8a4006402d06c006616eaf8047408015bb06d3208182cd99840066087a1d1000070801206ed5c00220800f43003258800e1526a400040800269051654805608010213f6d88800420e89000140800251016b68803cc8e5d00094,
  0x217430005e019c2c008c082bf3700049485b08e755c000c4d49b400140ef52400ae06e380009a06d83c000c08000e3010b6c806e12da18005a08128cb0021ac800c08024b51146d48052081b6550000a8806c080114500d4708030083c6890000f0800e3116bc0058031d7c00d8089cdfd000024800c08000ad02e20c802a08031db005148803e0c8cfe5000004803608118a30000e0802a080cae5003a84802807128c000ccb2dc4000204aa20008a08036ad0060c480ca049f6800324c874c004c080016704e80480c20947d80204084d49700005080d608166a500041480e008031990013b482ac0800e8f70d05c805a32f278002a0801307139d24829e5a59b800aa0805cbf00b984804226e5d0003a0801d09000ffc8018084b0fb00005480142036bc00124ad9e000640802da1001c98801284845400020800eb9001630803452c848003c,
  0x259468003608000950cec9c8048800f14001003ca8c005408009d9011acc8060080253d0c2ed4809608011a104cc98802c080006d065fc080062aa09400360ae490900000880e20801cb700ba54807208791a7000060842e01d47c002e08aef25000078802c08015b50147508022086fb270001ec80380803379000d6c80a005730c001a0803fbf0005788048194f0800b408001bb5085b08006080308500292480240803d03058ff4806406a83c007208013f3056af0824608da29700003c80145cef5403ba0298e8001808060d90040b88070603b28000808362170000f880180a2a18003008019970049e8807c0800e590043e0809c03e05800900800fbb0299888042092d24003e080958f00ddc8801008007e1272aa8807802f9e8007a097e5950000148084561ac4002808135d7000a2c8026080007f08002090687e1005a0e8ae4003a080416500772880026093d4000c0e966c0006,
  0x2a58a400264ee810007008ca4e3000030804a069734002a0800b650ba6f880640802527011d0081eedb929c00360802135019b08800a08033d300081c80c0080b729000bf48096046848003c080384b00078084940814bb1001168800a1d0bbc0060083aa8f0005ac81920800e1700a320800c08013c30063a88044721dc0000c0620a8003c080170900e1b0800608106750039048042106360004e08003470046fc803030a2dc0022080050b012f60801ed70934010e08076db00079880561109a400ca051b88003e0805fa1001cf480180800647a18864802a06ab5801300307f8021652266c02f45873f40062400750000c02e25800ae0ff95c001002379c000e5d7ea000340800013497b68804a034f34007e028bb800280719580002b2676c0024080368b000b8481802660840006080d6e1001940803c,
  0x5c02dc024408001e700e54480a254fdb0002412b8f8000c080346d055fb0801abba2540018081b9bb000194807e080003d1dbf7080e2024c240290080137b00175c805e6d6a7002700802f5102a93080900b5a70002a87cf54001a0800d4f0347d8801803be88001208002d70079e4800a080023904e360805c9635c8001c080132d13cf50805c044ac800540801dd7001d508046030aa4004a09564e7000010802408131cb0000f8809a080019104692c81a4096d8c015e02e7b000121c83c40004080025103da4c805a06e8b00024039468015e08010af0051a480840802ccf0125bc824608194db0002988370080478002cc9aa80003408021410047b8802aa0d16c0032081773b000160802a47d7b40022080010d08001a500f3a9002a08000c501a70c800ebb9fd8002808006df0033d8800e3f1e14001e4f6c7000460801a2d02e1dc8024,
  0x80065b041dd880200802db3042c98801238e4a4004609a54800020d91d4004e0800bf51508f8805a023774007c0800fbb1193dc84e808007eb002ac4805e073080002408007790755e88014514df0001e0801d351803c48070080032b1368fc80321f72f0038e0800f5900407480262be358007c0800067175fb0801403246800424e167c0054080065b00351480120800da3216b78800a088c54f00003c80200802bf30025ac802a08044a1004090802237d01c00240800745043254805a05a9f0002c08455f5000268800678bce4007e0e3f30009a0802ec3027fe48014080062300c3d4825c080015b0b6b4481c20804dfb00c6188108081cc750005e880020804e85000d5480420800bdd02abc080520ade5c00260544700070d03a1000620811117000244800c08052eb001e74800c0801051013cc480580804fff001b5480122b2528003201eadc00220558000062,
  0x11738000460830ffb00047480720803f4100993080080800053049f0080346b1a38000613985400c60805db900b700813a37296401ba18ddb8020c080135d002f00801e081ea630001e480100800a57004dc481020806085000ae08050080337303be00802a080011b12c0a4802e08117ef0022b08086080008308003ad09634d0010384ec4017c6006bc00401b5ba400120848025000228807e1a901c000e8ee6100070080017b02313080245575f800080ebe9800423cc91c001c0800dc9026694801a0c86f800ac2188b0017a081120d000114811a04b258000c097a7003900800a1f003510811408002a52600e8801208022630015248036094cf8001a2682140028093233100000c801408425f50003748024080b07d0004fc805a08261000300468b0001e0802fe70059848006a0776800180679e8002a49c8140012080f035002720804c,
  0xe1fcc0090076f2c003203b050005208f91c00500801fa5061e0483fc080023b01d61480a211563002fa080644f00115c801c080129702b524803c080327b002eec802a2478780012080144500987c800808007515bd1dc8070c061bc0030085471f0000b4802614ba38000408e950009218b0a400220463c8003c08cd1830000308030080110b0e4ed0803c0a0b1800084f04d80046539004005a09b7180018081551500058880980800b6f028178815410b96000361b44f4007e080026501da18803833d768020a08000711d440c801e01b0c80184080002b252510801e0818a4f000294803c05d624000e0228a0005808017331131f0808c08027af013028803401a490000608267bb00012c802a08001b70092d0805a0802063001bfc80781ce3fc029a0744a800861bfb14002a0800e9b0204e88060581588012c,
  0x800a391aeed480a62e70400042096da4001e08000430ccc008096d28754005008032ad00082c8036080629b01d1088024080095f03b980801e0801eef033044800a080010f09aa70807ea59dbc001e080acab000258801428cfd00034020c58001a08115010002d480640800283097f1480b40800a1f0be1ac8020022844005408044bf001f4c809c63bd34004e885208007008000951263a882ca08006c508706c83ba032b2001380801f490a5a50802c0803ee7008a88805a157dfc001e081a1010001888060080094300a8e8800c080893900e890802a127d7400187c053400180b539400fc2bb55400423e3e60000c0801faf0075c880120801ebb04b6f4800a08009eb129d5080320802bf905a49c8030080010f080031d05ac05001808503ad00014c802e08002dd00ed00804a08145ed0009bc800a08006fb25d74880200801645000d58807c1f73a0005c08001cf012f988034080032b1368008066,
  0x1e4388005a0800151044a7c8042080b9830005e080420957957000014800cc145dc000c0556b4007608003ad022e00804e08004556ce10c80e002a7f4008a080cbb9005ed080a08dcd5000ce080097701e7c481c603eb3800300789d8000e0801d871107ac844a08969130000e880480815b89001cd880b80807a05000a088042080118d000c9c800802491c007e0279c800101513980012408804003804ac6c00100fa3440072080031d0238b0802a080006702dce4802a0a82e800a804f038006c08000b308001f301dd010122080241900267480cc080c7f900120480b21110c000b4080111500241880200803821001268800a08009850d017c806208012b3017840801232e21c004c126b1c001808185cb00015c8050080082103dad4800a394560000e191c440078a0d02c05da080019965982080662079e4005c14ab0c00180800581002fcc8090,
  0x64d124002a0801b9d0a7538800603c60c003848266c001cc2972400080801fe700367480164f0c08003e0843ecb000274804008271cf000084806005d594001e0807ebb000ed080440800fb300189882e2080017508003d101b5e501480801ec500522c800c08005c9002a6c800e08021e510e1c0800408031b1015b28801e083ed490004a480480801f1b0047048176766280036a0800329016764817408004a301faf4802c0d4aa4005428d644001808000ef080013705d79d001c1b849c0012080415900ffa8809008080bd0004c8800893dd98000c0806b41009fd0801c01a298001e1b240c0014080052f78dc6480707b8bec001a0800251010e40804208021c7003e3c80640b784c00360800a6101d7d880de0320640266080009d190900803011b5e0001e3170ec00780b8bec004633070800080806c670002f8807008c2d8900001880fc19f8000126106434006e,
  0x892074008a11fb68001e0800fa30b1bdc803c08004e100561c802c1ffc4c006a080059f30d0f8803608011fb008e5c802008311e90005fc8046080013d01bde080540801849052638800213c48c005e08207e90000a880c2976c1c00ac87bf7c020a0800e9b0295f8808c0800fe900125082bca78f980378080361103a54881020863b150000248038ac5c34001e080280d00177880040f60f0005c151d780036c82ad40024091bf400640b98d4002c08113dd00307480182262f400060800c77015e48802808013eb0b4c1880440822945000290800607b82400060814db30016e88064081077d000630803c08019c7007458801e08024af01bccc80260805341000770800c0800d79001408803c07190000100481200030080020901188082640812acd0007f881108fc69801d40808ddf00e29084680819b25000ce0801e080991f00f82c8042cd6ba0002e08005031ad54c803c,
  0xd61600094080013903a99880140803ee1000e30809647cce400340800185086ff4801208009eb63caf8804e0800191017124800e08001c903cc2082bc3514f8006008006850552a8800e0989ec02d60800851043c60808401d4f8000c08014a11d8480802208012410584dc808c165fec00ba1138d0001c0816da1000108801208000a708001b70528b50002080003525ee30803c178ef800581967e800660834691000054801204cd88002a7915d40042049fe00014081b227001508801808059210003c88016080031308006410071f500140802e790039748082080027704e7b0803608000970451448002080004f082dc0800c09c4cc5000008805a095174000a080026b7379a0813e04967401ec06ad0403960800047080008b0686a103b0080005908000610a3b810006081a569000a3c8012080f9a90004d0801817cb60004e0800955010004805a08003b9009470800408031c703cbe8801a080013d0124e4804804c484001c,
  0x800f0b004d28803c0b0f700018080004f9138c080c008006df1719c080323408640030d970840046080580d0076b081080800e750052e0800808008f9048850804608001f7080051701890d001e080085931ee58802001fe6800582de628003c080006502ac6081ca080037301b25483c60800329012d0080c45c5ff800720800409012a8c80120800049069c90803e01998400360802e970033288016087f3c017a08028f705fce8802a085385b0000b4813a024aa00064080ed41000948805408001f70a6050800e08012cd0107a48006080016100a74880340800133040ce0806e1f6e04003cb67c040078080047f00440c809408005c9024d5c80ea08000b306ace081ca1b9374005e080373f047610804e0808f7100381c8132080d2a7004d10815e386ee4004808010933af1ec8012333aa000d208049970023a480180804b070013cc805804b384028a080017f08c488801c0396900002085a6f700017c8036,
  0x80017f438c4080100802b6f003c608048b06c10017008005b3026e108036aaa5540030080118d19b7ac80ea08035510007f081a8871440012e19b0a4000a08396cb000690803e080590300250c805a0850849000160804c08005bf00b8c881641b8a400030034ba0004602640c0134177b54009a01ccf8018c080229f060ae0803c04aad8023408004ff00c240800612690c00440800fb31fe164800c0819c87000bcc803409012c003c078b4c016ea29438001a080102b0012dc8036080125300dc48800603e65400780534f400188fe9640046082327f00060080500803b9b000ca0805ab035940204080160f1500ac825c083f0a30000cc816454099400721aad40005a0804a410049dc80720802f29091c188058084828000c08106430008a080124d135400180885f8d0000cc802c0c1c179000004800c08076b5006e8c805e0800e870061e0803c,
  0x8066950069d08010989d900008080006d08001990337410084080135d001438802e08001253e7f24802c089b3c002801e624001e027dc8000608015bb03b1b480a20808df70008b8801e08047a5001ca4806e0800e5d015f10800604a8cc005e033288009208007f70171a4831208005bf009a0084380800b0005e33e88c0014080141b009f2c80be4de0b0002a028974003e08005271920e080100807a5f0036c0800c05197800020802975000b848042261e6000723db1cc0010082e6910004bc802a055488001801e1c80044080569b01b5f0802a0800acf024014802e1f8060002cc7cb98008a12e81c00460800f5b03b47880c017c4180012be668c00300809941009b64802a0995d00048080ff07000600802454db4801160804cfd00449c819e08029a700859080a808003d10e83008244080062f062fe8800c0803491019860803c0808285004ff88014,
  0xc8e84001208038b703b7b880580801e3d0073988096080103f0011ac802a08011a735eb48802acfc78c00020800265447ca0800a0801021000f6c802c0800edb076edc803405bb6c000e0800a7f04ba7080c413df5800a80813ab7000318808c0800d5500530081f0c16da0006e08028f70ac874802e0804ded002e68814a08003d1442b5482dea12f28002e08012b30e4e1c800e08015f700a220816c37f9c80002075ddc001c08011d102241c8020080a1b700a58c803606ef60004c080002b0c97988008080663101c7a88034080019900a9b080080805789006dc080840483280082080064d02466c800c029bec009c080008b049c448006827da800140800959003f1080126b17f400160805579000420800807f69000480800293344fc086d0080cff10007e08284080359b001ca8803c0800503023ba0804208050a10235948010080136d3b607c803c08068090075b4802410b51c001e8b83000008,
  0x801c4f0baa0480362c7520005e080009729a8ac800208014b1042d6080760800bb70018e4800c080085f002bd4801808032b70017c480245f9844000c05619c001e080050b04b1b080e401df88000808003a100a6888126024f940316080191b1ead4082fa0807d1b01071c83060408c0003e11fe7c001683f9880008080007f08000ad06cc2940300800aed2ceaf8805a8cfb340070080e37700648c805a0800427810060801e080f0790008ac80081ccb1c002ecebd88001a08f16ed000014801e034738001c08171f50017d0801409fb0800049d4e200020035d20003a080236303ad1c8030080017b01a9dc8012071208003208233290000bc80180800d8782ae94802853093400441609f40052080048bd6d8f880b60802485007e8c803a02b75800b004b9680342080005902851c82a0080ce65001d148126080402b0004a88136080658d001d7c800c0800b7b0cfbac805c,
  0x332a3c0018086588700015c80c00801e2b15a9d4802c2011940072080118d008800806408018c70957a88048080043f00c108822e0810ed90034a4832008000a301fb14802e0800fa125b7b0803c080336b004f688002b2c6cc002a0800ec30a6fa080820802f0b00071482ae0800355080038f010881002a083c40300044c80a20801d69019408803a08000e308002f9050ba5002c1752c400540813e6d00010c80600801a8700162480120801645002890803404baf8001e0802e2d00069c8042d5ce8800ea080e6e90004bc800818031400a208000e50415c080e208003fb01fe3c804a082dd150000988042225a4c00340804aed003ec4806605079000141cdcd80060060248023e020c7c000e0800a61029b108022286d94003e0d0810068e0800653093ad4802608003293a63a8800403d080000e07a854003c080167500271c8070080121f07029c802608000650595c080548fc018001006142800b6,
  0x9e6754001e080968f0004b0800c6e0838001e01d54400124f61b8004401ec7000280c78c000de0804633004344803c0800d85003e1c808c080d1d700017c817202c790008c0800ceb03095881260bfeab500000481963b088002284695f00168052f2000e40800d7900aa2880320f23140004080c02900342c807408086630002e48030055144000aa81a70002411f6580014243520006c080006108002ef07dab9001208004630a2b8480ea03b5f000c408002ab0156a8802a08026dd000f0c80ec152974004c0800dbd74687480ec450c7c0016080009708000ad0606c10024036a98014008053db00189882fe0800e59319d6480ec08113330014b480300800cfb55f3e480360803079003b98813c06d620007a0800e5d74818c802208005933d246880140808ebd00ce008030080022d155660807808002ab08002f50381110052080832d00180c800e36ad50007c0804f2d0004988006,
  0x801999004e68805a0806ffd00617c801862f7ec002e0804fcf00b7d8801a08055b10003d48066082536300045880280800aed026268802405d1500024082b1d5000108806e08010930072a4805e080008308dc9080982d96a0002a08027950012f4802401c22c00be080867d0015d8800c0586b007500803eff001290804215836400de0801a110262508054080976f007188803808016d9025648800c7a85200010080121d014040801808000bf0405908008080e1d100050080647e00180014340210004e09305c0036d4ce78008e0e817c00260804e670018e080160802a9d00c1bc80900e2a1c000c080207d00102c8002026f38002a080269b0008a480060c25d8000c1838c00060080b0000343b18e800200804ad5010618803c2e472000420800097080014b47c2e5013808011a5005ce480540be776f000004804e01e9c80012080025f05eccc80ca382e900012,
  0x800b1b0025c4803a1546b0006008d99ff0000308230080109d3f86b0819e0800a93002bf483a807a264001008110f50007a480321d3c20001c081306d0003d880120801499095394805a0811cf9001590810401f0b801c289383400c60807cdb0002d8800601d62c0024080007f01cbec80348f2a7c002613781000220801b3700f6fc804a080c0b3003e9880340860b8d0000f0802a1b42b4001e080004f0800139130fe1003008013f300b400808a01ee1c00140f5fbc006a08021dd016b3080307bf4b0001e0800e5d0101c480240d3fbc0006080047f245d00805a0800115244e84802cd60c3400fa08339e300060081fa080064708007270028fd051a02e4280030080069d2bada8803c080c0b5000300800c89aa080026080024134fbec805208003c7a9c338811c7c7140000a08039e50144b4804445e834000608017b90097a8802e08001cf00c0fc80c2080013d01cda880b41a28100024,
  0x2a1ac0070080058f93f39c80300801a87000fb4800e080ab8900101080100801cc9041370800c0800dc9005e08807408076f1000290800c0801085001b58800a4729bc0018080a9070003b48060080138101020c8054080116f0298d4806c080229f006e9480420800edb0032d0801e080103d00ad1c807e1166280078080161b00be38802413bd200050080792b000280801e08001670f48bc803c023ce4000a080079d008958802a024924002408690b3000024805c5dc5140018028354013608085a3009fa8803c03bbb0001a0806b23006644801e080a301000fa08442080c8ef0001a4802a01e64800c80802b3300072880d805f3080154034aa0007a0cb494003c0800ad9001cfc8220080c0d9000b948012126090002008023590006508058080004308004090877e100380b5cd000160800aa9089724803e851938005a0803ec9006b5c8016080244107ba0880060800665008e4480120800463008718801a,
  0x81aa71001a48804208005d10552648066080010f0a38688048702cc8002408000950800151019301003408006d303bcb880d40808fd500053080288c24a000420a7167300000c81d602eb500036080563f00358c8034186d1400a40809faf00e5e4817e080006b9db7c881a608206ff0000a4801c0801f4b002b5c80448711ec00180812f35000484801e02572000fa0800f0d0973d4806208006fb021ea880d203b90c00040f2dfc0062080d93300654881140926b770000108064080141b001a28803608028970127bc80027541380082c19ca4010e1daf780026080aa7100059c811893e64c003c28ee94003e0802acd0053088036daeb040004083c2590000fc8050080a289001fe480105ee14400742e30b405825dca480252114ae4004805f17c00220803373004e30800e04eca400ac0413340032196388003c39f3a0001cb9d2e8003e,
  0x804d6b030dd4833207231000240801a870015e8801e085b19f00003480240ccb240022085fcbf0000c0803629931c007403b57c001e0801c45003b3080643b2908000c1e4bf000540a0ba800122dd734003849007c00061619d800ae906034000a0801159022158804a505b8c005a02203000769ea78c00e424ae24006e0713c003e2025ee4001a49cc88009c322250011e080330700aa6480e62c23d8000c0800083080009503dd31001e04165c001003e394003e0800a93018f88803c3df360000c07f108006408082330039c080480801b310fa4d081a43b0c58007e04644c0018080c94100015c804e76e36001a40800f4f05ffe883a40801ad5022430801275f7fc00ca03bf5802300802ec3008af8803a0d287c002a03f210000608023290e51648030064e54000e,
  0x68cc20003c080475100def8821c08008a50165d0812a0800af39dc49483c69fdfb000ae057834000602b7e80014027dc000180800d691de9908042068974004c080ed37000fb4804a081cfa30001a0806c289568001e403f2400f608000e901142080d60800907d823dc800c0ccda4007418ff4c001808000a307a7ac800aa83ab000ae0811299000114803803c4840042cbc960006408002dd156af8815e0806439001cfc8048926be4013608003fd00c1e081f469bcc802f445b6f0002e082e253000144801802562c003c081d81300008480a208063410046c8812008011150095288050143fc800420804a1d00092c808a0215900070081a131002070807e080055d02001c8012080015d00bbb0801808011a7009360800202576c006a4bd548000e62fabc001c08012230020648254083ceb100013480ea15a078004e912f9400f4,
  0x803379030e4480ea061720012c0802ea3010fd8804058b648003e100009d0a7e548030022b7c001e08000c708000df0256d10010024ab000260820ed90000a4800a080023b01ebd08096a94ba4001a296d70000c18c5180046080002f05508c8084080854b001e9c800c5275140054080cff70050f48060080009703147c803804a34400b8cf83f4008609f1480234084337b0004d0848a080025f12d134801e0830e230000c08038080b8c100055080040800ffb021798803c0c3c90002c08008330e7c3880e80800ad97760288192046224002a0569700008080095f0018a08034a2aed8001a3083740070111c0c0002080410b01042080600800049080010f0402e10022066294000608003711e0a5080320802bf3002ddc80cc2ca85400780819c25000b3c805484e36c006408001eb069594806808027e301a1f4802e081816d0006788072afb384005c080006b02b8748006,
  0x80d4dd000bfc8070082604700014480a40803f7d00210480280904639000054803c094032300000c80140812ce500046c81184ba68c00020812337000140807048b820000808004c10974f0800c0800241010918806008732800b8080017f277578806e080b6290033dc825e4b7ab0025e0c1753900000482d0b78354006408004c100afd4802608174d300070080344bf9a8001252f344006c1accdc002c0800f4d144f44802208138c700030080020804d1b00042480460800bfb012ed080660868b9d0000cc80240804b6d00195c80f60891efd0000908060080015b00eb50809e229d3c001e2d19880046028ecc000c080015d1f30ec808c0240f40048086396d000194803a16f0f800081cf9e8004c08002cf0ee0b081260f699c03a2080f60500024082649ba6180014123c70000c0b52747000008804202450c00362d95c8000c080772d0009708058080059308005d10055810026,
  0x3ca884000e080394105d56880ae0ce25400060800be901d5908024080601100b3d880040218a000800ad9e000242c55f80040080514900b1d8802008013ff00cb0880540a3c700052080080f45ff9c80f2080037700e108813801fc18075c076c400028019d1000420805903000d14805a080085d007938801a05a9ec0082019c80000808008291504d080480800185018920801e0801763003ebc800a081a8d900069080120801c2d01437c805a08d91800320801093115afc808e47cfe8004a0804645005a44800408008db0bf5bc80020800bf501d3f881240b72d000620800f5b02e2d480220be128008a10139401404ff544012408033d3001ddc8690080005305ecec806c08072e30007748026080015100ae388004080075500bee08042d34c1c000e5565800042080033501afa480161610d0000203980c008a4ee848006a31974c002c,
  0x805e750033a88042080045501566c80080abe84002e080162506601881dc08006fd004c9081a20321e4026c0246c400180800f95005e04801e08018b906f3f8801e0807e0500db44801608000a3041400800e0ff0f40040302e2c00aa08000d306bb90802a245294004e0c5960004242407c0040080075586589c8048080008b08000b5d78b8500260801a2101384082880ba3b0002a201de4002aa97b780028080022d01c66880540800a8100543080240801337037c38800608003b300c60c802c3aa29c00a00800ef90071c48006046de800a208099cb0015e480143e9344000a0800aab98fc58801a01a014000c0217dc02640806857002e94826e0812ca10006a883d208001c1274134801e1b166800380800779001f888060080002908000710c4589000424a470005002b0f0002e08151c300044480060376680012528dec00320cd18000dc01e798002a,
  0x2ca14025620ce980140163e38000a08000e3080026b079825000e048488000609c0429000014805e0800d8709f00080180800265033510837e06ccfc003c556e84008c4f54dc000608004d50148d8801848daf8007008001f7025c0880e415876000265a45740046080033b03acc8806208001c902318c802e2bb228004408441530004a0800602adfc00ea080597500200080161ff1dc004208018df002a308276321dec006208005d145bfe0806a0812079000234804236067800728b1634001a0806d5d001810801c08001071aef38808c080029510b7a08042053a4402ee5ef280006008013670148c0808a0800e4b00c0d4815a026028003c35c580013208026350012fc802c0ae67c000608fd68001c080e4b5000180806e38081c0018cfa1bc002e082eb43000138803208060c0048081c0c9001e1480700d9d040156,
  0x24fb8000a001b6c0001208007610078cc805ab3c148001e0af644003240d7e8002a0811083001dec816c0800a81221d3c8206083dd3b0001d081c2071014000a02911800380c96b800640802e3f0114c0801a080e6d5005054802e0807b3b0013b08090080023900aa70801808008c31ac5e0809c3b3838000e024cbc0040bef4dc007415716c003c32683400340c2b8c010e08008f51bffa880e60805ebb0011bc80d6182730003810d9c000fc0801ac90336b8859e080994700236480b60800c95002ce0800a37e264006044fde4006e08081b30001d0806008019c710f2b080ee0d78ec00140679b400a808000a308007bb01d9850004da967c0024080b66300092480020804db1017ac8801606c234003c08025310015e4801e0802b3f004b48801a5a89e4005e08054c500b328801408048b902461080240800bc366681880281ae2a8016a,
  0x11451c0068037994002808054a901e594801808002dd4eadc480087fa8b400220800137041d18803c11f280002608002810097ac800c0c3f591000004803608057a1003310803408022a3003b888084080013908002bd0192c1003e01ac140018081770d0008b4802a0800649265ac0804e080062f0037e4804c128a9c003803b20400160812ca30003f0802a59cd6c006e01a8c0020e08f0f6700003c8050027a9c002a0800779c3d8b0811401b658002a02af1c0022080bf8d003690802608020a10363ac807008005090093fc80a404d8e405520400d8003a080b1f100540c80c008001a5071afc804e0447a80018081702d0001c880480236880008365738002e0406d4006008015d7091614800e0c2cc00046083cbf5000054801e0805fb30003d8805c081f9f70001408058b9f31000740801181002d58805e0827cb50000fc802a08004c700e8f8804a0d0c4c0042,
  0x802f4b0a929c82900759f400f45292e4008c1e0484001008c80a700003c805a08000a308001391db051000204b74c0030380edc01680806d7b013844803a5ca318003624f38400065ae7300372066c9c002a24a5480026080a64b00c2ec80660f268000600974c0002a08032a700323c805e0801511089910810a08004456ff87480b4027394041434249c00be66ad70001a080045504478c803cbe0fdc001608002a502d4988024bd22b0005409029f1000048804e0847a5b00003c802c0806253002cbc806c080b107002bc4801c5b2e94002c0800dd5319ed480587c98e4000c01cefc001e080015d01f4e8802c084a5750001f080780801b59004460800c080067f00dd18807008009a9016ba8808c068930014808023bf03c78083ea0821d850000e4836c08076c3001e6c801e080374f00079880060813bd1003bac80380802e1f0025e4803c0f36740004,
  0xba0c280030087598053405e1b00036023f74006a0800815012e1080b00800ad900361082e201b104004c0801aa7001b24801208000c506b5508026082f231000ab480705a2964000c503f7c0030080156b01266c807e0805315003a50801ed5e514005a08004d500f480800205fa14003c0b485c001660b748001a02ab1400169bc41800ae0cad1c0042aa04d8000c0ae780003c0800b3f00742880420801d2301f44c80380f38fc00060801835005de880665e5c14006c080052f0388c4809a0320d000da4bfa340088080ba7f00057c81ee020a700024080a4ad0005a880700803079000528800209a07c007608007bb006e288048080046300c58880380800b8929a7d8800c541460012002afe00034080d2f1000438802a08034e1014dcc800c080f0f10055a4803808024df00071c80040245640038080001d153b8c8040,
  0x1c8f5403fe080017b15825880c439b3100024067ff8007808000d310ed38807202ca0c0038085a7810002d4803a13d73001320804723023db4801a080374900065880420800151033bbc8048081d8a500031c801e080226302c108802801f2d8000c05ca6000540802aeb001ea8802ccb1220009c0800745285ae880a60803eb90003e4804408137cf0007f480060530f80004082d9170000c080440bfd88004047a408003808024a104d37880124da614000c0800cb358bfec818008184fd000cec82f482733c00ee0802141015168819408012cd015e608064ce869800e4080015d060810805a08a3540020a8b4f4002475a804002a080327b004600801e027ca400160808bbb00a908811a08219fb0001bc80a80559d4003c243a4400500803cb500cc7c802a08021350010e8806a081c091000384806608042430003d8808408012b910ce008056080ce470018c480ae,
  0x800c41058b2c830c0800223158ee480040702cc0066020b98002a0800d2b6f74ac802608003b347f1f8801e08026f5000d3480220800bdd27ac988014d839800046305514001808000c103513c80020f244000220f7a640012080061700e9b8800608008e12a3aec802ccd723c00940ae984002a0f337800ba0852f310001748132101be0009e080953900078481c0080044300ae24801808000bf07ad24821808037ab01192c804e080fe6300164880160805b49006fcc802a0826f80074659a80020a32fd5c02826ed4480016d62fb4003841e54c000408000df16532480260ec7f8001608053810017f4806208077f90003b880880800d6903fd988042080132d00126c8024100002b1003ec800203ed58000c2900f0000a0806b0f015eac80d80854f8b0002948008080cee7001a3c80420803d6f000f58801cd7b8000024458b68003c080051b195cc08246,
  0x2fb5000a40bb07800128bbe24003624f448001e0801d63001e2c81120cb92801e6047d5400c873540400dc080325d0005f480420800883009240803c01a838000e2ce31c0004080045d5910fc80020800d2b0021208066089c4a3000034802a086081700020080368f056400480810133000e9c802a4f63d000120803a4b00b66c80340df0bc009c08422e7000234800e080e5450006d0808e03a31400920801445044ed08442085f8a300012c849a088b477000058803c08023f3000da080480802573007f30801c08002f9008a18800e0806dcd00d03c806a0800d87054558802a0804d510252248066080052f00c2b8801a0804a3901d864802208007d301e8d080141000061a0ad38801008020ab00de78800c080121d002c10802c080015b073d788022090ad400500310dc0070082ce0100099c8104080c9df00116c82760c54e000e4bc2b9800040801247000cf0808c08008713d0da88282,
  0x8168f1001f2c801204cae80006080035580a684807208003b3044d788140080122b03e4c880660c574c0096744cd0045a03444c0032047de800220802c0f012c0c800607dfb8000835b8b8000c0800ffb560f80805e0bbf74000e083a6fd0000b8802a0802221002d9481c00800ce301f8cc823c0a6d0c001e038de0001002df00001e0813f55001914801e08003c700df98805c0800df37472b0801005acf001a00800cb30081d08006745fcc0012080189b05e3c08040080006b045e40803c0e98c800b001b3980150080c69700090880e211fd3c00902960c400d202ff40002c08b3869000058805a080065b005cb4801e080281f0908d8808e0808587001464805c0d934c005a0801849048050803a021a5c03cc08006072948c4803c08aef8f0000548026025b200034080062f02ec38803e08047a50004dc8030080030106077c80700805fe300447c8036,
  0x81f2df000538801c080094f05aff0805c08003b34abf1880880800347065e68809601a5ec010e080af8b0008a0832a080144d00237c834a075e18000a080040901fcd4803c08000df144f9c8026019ba0000494b7980030080b249002b98800e171d0c002208061e101dce88050b42128000a0800199021e34804a0803d3300e770801c16d3e8003c0801d1b005820805001acc0002a08012c10c9a3c803c08005cf7fc4e4807009d86c001e08000f109d15880740425900160b6b65000320801b5919329480285f4cfc005012ca6c009c1b811c021c05d65c044801d82c0260085966500005c800a08005110553c8806e080007f3424e4802e080023b068f70800c08234d1000528800e08003f1076eac805e0801ebb00ace0803e080def50005148052392040001a71077c0004080044f1679f4804208000fb06318080f23d97e4001e1ec620015c3ce4b80106,
  0x834ad70001ec805a080195b0337b0804e114e6400e04df1dc002208195ef000270805414a1080006876fe400a4baebac010043e03c002c92ca8c012c13ced4025801bf340120262d5c00783d56bc02ee080033b16fb98800c080286700fb50800cd76ee80010080060d0697f880b42726d00048080206500216080020808b91000a0c800a080035b19e648801e08032770089f4801ec595500006088427d0000b4807208237ef0002a080687071d0002203d49400de07371000540810e170000d88054096d800110080011908001eb023c2104d4140ca8000a08006f102da8c801e08018071231f8802c0800c7700355080580801ee301c560810a0868dd900004480d20adee80016080a86d000c6c800c0810d1b004c44800805fb7c009002c7ec000ac59b2000381f67b00018a80b80001c080007f0358c8803885ac180018,
  0x6b9d4001e080130d015da88016291a44000c08033a100399c800646ea68003208004a30130fc802208005cf0064e080782999700084080187103c1f8801e0a9b23100000c8054082cff500006c801806ac8c007406bad400400800aab00597c816e080094d0a8bd0811a01c1c400da080969d00033883cc080430f0075d080040800c410032b8804a0807a9f0008bc8010080013900d01480780936a2f00000c8036080bcb9000be880420245c40006081929d000bb880120243e400420800209013f80803210324c00d20800251080025700a13901fe08297290000ec8018080016708002e7009e250040064a7c00500800b5d21bb1c801208012df007558819810c0b8008e08316670001a4801208b28350000188050080017b57b91880220801c7304026c8060080016f134c3480840b6e2c0012100001fd6a478805a4a9394000621a30800a808022bd004c9880300800ffb000f7880860b290c002e08012c10035708066,
  0x7f3a0008a03a8d400900800b150820ac802e087db0007e080139f001c74803c9b8af40050080114700164c800a0800373006d68804e09ce7c00487aa09c0072061cf8001e08003b9005a0c804208310c70000d8800835d808056e07890c015625380000180800e2f02e5f0804210d94c00da08008ad02de08806064e6f8001608d623500003c803e9ed3500016952b240014084158100013c804c16560c00023e9240000c0800b112c4358801008062950069788062dbfb2c002a098530003cb52f98004602cb140078c3c86400180800e710589a480427079e801d60f611c01bc1ee794025802139400ae0828ad5000bf880780803ee1012338801e08385cd0002ec801617afc000e60800e170214e480ea1ffe20004604385400967f57f8002c080011b08001330ec8d10018061ae00006,
  0x80038f0177308024085fd5f000168802c086ddd100007080287bada000380801ae3009650803a08000970182dc819a0f4b08014a9ab52c016235b690000c5dfa58000a19abd400420800b2d004b008032197404001c04965c001e1f9ff800fe085196d00007c82ee0802ab900125081ec08022a30431d88058080f373001278800809fe98008208a1a7f00003c80480810ec500042c800c08002dd26be6c803c7b6b4c003c0876603000114801e26c8e000ec086589d0000c880181e0458005808003fb04c4b880f80277b803240808e8d004090815c0800139013e5880c04e85580040063228001e0800ac100513c800c080023301e74480360804adb001008801e080d88f000444806c23d744004e08021b3006108807807b3180158080008308000c50c0e49013c1b1890000e0802b4f003f1c800a083280004a0813d15002894800a080327b009618803208019b10042ec802a,
  0x8199d5000144801a08022750008c0808208010f101c0d4805008001c9074edc80466e5b90002008001c1113e90801e234d04006008011a513f5dc801e08020e3001418801808013870029d8804e0851197000104803c6da9d400280800a93008a0c8048084315f000054802002385400100801ca50010a480a208419bd000150804408024d9095d5880a02320f800140801b3700fe6081c60664ec002408052c3000fb4804e08000ef080021d143eb1002a048a44006c08001a300969c8054080e183000d74813e0eaba000020803b03001afc800603fd30004201a9cc03f64032a0000c028d4800407ce79800060891ba300003c803e080e83d003500803408023450011e881e808196b7000328802a080550d017be48022080041b0140108014080009714736880040800779183c008044039a5801cc080013d0376e080a809e4f0003c08400f30002e8815e1452640070080403f01aacc8032b7a4a80004,
  0x23dd00004501c78004408007ed00a960808a0c8eb400060efe0000ba0801b2f00454c8030080037300c44c80600801307000c4c800428700400200800b9300175c805208000b3148f80801a4afd2c0006080247d016c408042080982900358480588cbc8c000e9dca90004e08012310117748052a099500326080029301799c8066d2d59800481a87c80094269ee00030027a80016408000e5080058f01b4e900060800acf00170c8208d2684c019e080004314f9a08068063eb00006081556f00046c803605b318004019fb780030080115f01a928800208ffe400de0803841005918805e080329f05ca0c80360800107080013d027c3102460804c2d015e348168082824300039c8014080057700baac8004080316d0111e480d443bf3400c61a97100004080146b227808805c0cde5001c0080206305adb08332080221b0007e4801e0800f67001130803c08003a1005bb88022,
  0x83608002a176c7400d20809665000800804208045ad001654805208001d332692881ee0839bc00546b50dc03ba08022210015a0817408000bf8cfa088046021b1c00560804d050051408016168f24002a080078d00e7c0801403cb48015c0801a031861608138034390000a19b5dc0054080748d0016a4801415d69c000a0821e800240808a350104108018080013915d980802a04bdd40036080018575f24080240800fbb08d79880084e8c78000a83e2fc000c04671c000c080092500bd0c8012080076d001e00801e080004307d514806edb8ff8000c0ce6b002560800745d8507c80a808771401100803f0d03de1480540285ac00106aad9c036003b49c00360818bcb0009c0800209e8f40030080222500263c8034080085d00a974831809013fb0000248030080035f00b43c80322c5100002a116bf4002408001af132574805a,
  0x851c2900008c80700810e4002a33a62000bc0a2578002e022404003806d8c4002204a7a80074264b50002408049190014c8802a026eac00420828093000490802e0802965025f5c82b808001a501235480325510e00018044710000a0800b65abfe9480780800a31408fcc81ac089e13500004c8148022ac4029c0804c2101111c8048080013318437c806616915000ba1ccfcc004c345e4c001208000e311208080080800295085d9080180800a6101ccc08010179ee0001e070b0c013808005d10661ec81740e3514002c080606b0012ec80462127480056a9468400b209e21790000188092ac577c0010080b2a90007ec801a05ef60003a021e0400321cece8004808033350029188070b83368000c0805671002f40801a086a2b90000dc80a20238a8004c816f90001e08057af000444802c03d5c40012,
  0x80ca3700078c80120800b89006828802408018d90905708002230ec4000a080405d006a68803c0800463070620800208003a900884c803c080655300331c804608016ed000af8808a3487bc0014452a7c00460800a8b0a90b08030991770000c1230180012092800b000024801e082357b0001c88018088da4300004880260803821000974805208013eb01516880561423e4004c18146400140803d970003f4800a08001f3013d28805408007ed1e3270800e09fe2400ca0801e0702a9c080061d7e6400c008000e30872ac802a080003d080042705fa61001e176b44006c0800083032cf4805a65fcb8009602e5e4004808019971d3f34807e080095901716080cc5bc42802341590600060080017500b46080bcbe0eb8012018a94802ac0802719001250803a10cb0c001e100002b1e86a080bc31aa880034123a80004208016a9019e84805668ea90004c2aded80032,
  0x793524000208018371aa2c8800c9cd5d0001218c524001ec000500042080513500b4d480700803a5b042cfc801e49953000504387d00004080091d0a3a2880380257380022393444007e59995800f208216ef0007fc803a5fd48000080800029080040f1cc211007e0811327004abc8054080174100539c807e08b18f90000b0803c0800dd542134880722edf1406e2b1ee5000b40804859003d6880125b689c00180800fd3003bac807e4ce8b8001a080470f0023ec80120206e00012019e74005208077cf007cf8802408001bb009270802408001f742ea488038080413301c8b8803002844800062384d4007c028f4401140802d430140c4800e01a2f0009a081804024e087f89700002080d20ae96402d6080006b0e9b7083ea08006dfc86c0c802a08001c908001cf07289900644115a0000608005fb003c9c8038049dec004c08dc0c0018,
  0x802ee7000acc8022081cd290001c8801e60ac74001208515e300016880540802c930034208008a12af0001008003f1022c508038080139f00a600809045a1600070456000004e080175d004dac801e239c580020080290500ea88815408001b70800239038f410032080035501b724801e0811f2d00032080161cb7d4040408001cd010f7c81ec068cb40028080f01d00027c8012080317f000960804a0811bc900014c806a0804f75003048800c08015052525a080446563c800460802fed001554801266acf80084080315d0010e0802c08007b51ef088801e01da5c009608176a70013a08030027d40006a02edac01380804e9b003cb4801e057e4000b408001e7013128813e080bc6f0001ec80500caac830000048004080046904878c85520800bfb002b5080440803edb008398808253268c00080800551bdccac80224d4cf00008020ba00012081b59300008c803c1c087c00b27af460002a,
  0x80008304099880680806f1f003178806a080a74d0001a480ae0801ba71b57a880ea0800af30039fc802ac258300036d4deac00500404ec006c0809af3003a6c801256afb80012080501b00b7a4801ec057b801781eba78005a20066400243f4c74000e08051a7000380805e080059500291c80c8bf91ac007e0969f802d403f510002a05e95c002008005cb0091cc8042081152d0000e8801608002410076d48026065f000010080028d008ee0801e0824019000204807e08001a331a62880320804cfd000514803004b48400b40b8953f000004846208000f1058228801c0800011080016122f6810048080295d01b3f0803c080875b0081d88030087b5bd000048802c0b3fc0004e08a37c003c080a29100067c80360800119080013709afc10058080017b0c3b70806213200400164ed1a000240804e1d0112988290080380b00f0b88036170d14009a08005e700b2f880480899641000018800e,
  0x7db040005e082ad490004a48026c07e3800a60d1724001e0800e7100225080720eeadc0444032364000807b25c0076080025f011238802c08031090010708006026b2400403d20cc019e080044f298bd8807a070094000a08007bb3773a0802a080243d08973c80068e86c000208da18000e4080a9d90004a88016080312d00227480e60d78c000360800eef0013b4803a11ece0000c0800b1b0a6ed88038081bc8001c36d86000aa4b202400600800cf100c88481023e6ac800420801cf307f65481062a8d48009e080af7f00b76480880801337126abc809e0800647036d9080ba08ab44002a0801f7b003278803c080028d080034700d431008e04305c004e0804973000438809608000c1080017f023dfd01207c8c3c02d0044e74004a4e94480016704c4c001a0e29780078a92068003c0800ef9592a9080f0080044f007df081cc,
  0x805683001cb080380e4b8000a0081c92d0014408018080f58d000150802c08075b5017b788010170dd8000e7e446c00c00804223014b8485400800b29074aec825208004eb035d58806c08003c780fc00800c0d800800101fc5d8002c4e2e300010085050000608002597b048c80060800e210512e8801e0751d4001428f49c001c081589f0011f48024272ae4002404e084001408046270080d48076082f65d000108805c404840009a0800e27011964803608003350211e0802408c804700004880080800ec325ec6881ea02f43c003208022f7000cb082a0153250024a08000d308001c10b8efd005a08008dd001f6880a482cac0008808012730e4b10804e01bf84000e080098f3f05f88016082c4bf0007a480720809cbf00049880b6c21bcc00720803a6700438880720805293004c6c80f00800dd5529f1c811ec54138008002ad58001c08000b507206080300800ed12536808020,
  0x80afbb0012b88028654888003c080146b000bd0805a0814f2100053484b089138401823037b8001802cc38000c080090700aa50804808014e7196de080060805b010006c4800c0359bc000a0800611039dc880146a6e4000281634100072086ff8f00009c800658a70000540fd398000e0806e3b000c6480600811d4f00217c80361f877000060505fc00180800bb70fccbc80280822945000c24804808003710f61bc80260807c1b007138800681157c00ea044a58016c080add1000bd0802048d9f0004208000f11a980c822608033a10010e0830208003f10039bc81ae080249b02aa80818008000fb0e0b80801a54ad44004e08051790232908028081e637000a2080a40803367000a88800a3e5f7400f008054e9003aec801a9b9e100004065e0800060801a3f0f750c802025d30c003a02599800a408029c3000620800a7967340056075e600118,
  0x80038b014cc0803cabeb88016808001af03065882ee02bf640144080115902a37480ee2f09b8026c091fa0000a137b4400122eb798001a080017508fccc801c081eebd00126c8002102968004e0801d5312efd4803a0800b3f04468880c60599dc0014080179f0138048004af938c002608002c53faa20800a0f8d54013808205550001448008080166d000adc80164fbc600030262c800264041fe802cc080018d0a83a0811a530cb4006c08015c118a3fc809c0800985061b1c81da7a03180054962180000a08014451a676c802a080386500373880381000053048058812c29059000a808001190100008010082abd5000060801e0d8ec4001808001e700f06c800c04b5dc005a081a8b7000168804e08002e30068ac8068080521b02d134803c0800df30032bc803a0801da706d0b080a22c63640026567d40005808001f301071083240810f0d0006a88038,
  0x5e3538002a080003b160bac803a080015d2a2400805c0801c730adea8804608034ff00ae24803e15b5c0020405946801ce080392900139c83a6080067f44685080080800481634e408058080001f349b30802608001bb3e00d4800406b4b4006c080024b00bcac80022c78e0008208003a1a55cc4802608010fd22cc70800a0800a9f015324801e080003508004bd050641000c08001a505b008800c080314500657080500817387000250802841ac600044039dd8002e05b8fc00ba787518011c08001b108001b7013fd1006602dbcc04440890c1700002c800a3cbc88000608001c1a8a644809008081310020c4805a081643f00190881ca01e67c00a00f70bc0048081bce300027c800c023454005a08049ab0342788032c37fac002238cf1000560821d0100031c804626df4800aa0801e1306b4dc805e0893c9100004881aa0801625004adc802608032cb091498801c080064702eb308002ad4d040006,
  0x7e991000a0080332f004470801208007bb76316480600800e7500fa748044155dd400481428ac00fa08013ed0368a08018d0305000500800ae7620950800c3eb958007c08000258520c0802c03e1c800480811b370004d8807808157b70000c8801c080177b095eb0802008000e3092b3080968bfc04005a082ccd50007d0801808037c90198e0801e080b807000a9c8450080430f0050448126081c055001af8822e7a137c001e0824be70000a0808a08012b30016fc802e0800f6b1f10708026606a0c000a08009250026d0814a0802ddf027d8c805a08008f9006dc88044444d0000160800ceb1d00648006080605f005c28802a080020b00837c804801b6e400120800b7bade440804862265000e4080047f02e338801edaa69c000e1ea610002408192b3001838801e026854008e080038b009db0807e4482cc0072157dd000420804dd7010d64801e1c5090005c083ed770000c880a8,
  0xccd36c000c0d343c003c17861c016808008411be6bc803408017a5000aa4804e4f9020002c6d8278002408000590800139067e8100542f00c8005e68bca4003e083c3f10000a0803c617d08003408000bf08002a101c441046a080082101907c84488b88f400600807af9003234800e080003508004a3045c8100100800cb3001da0803c0807ea70012d88008123da800060814b790010fc802a033748000a08a3f2d00003c80668e24c8001405f1700058080001f21ad40801e0802f2700ecf480080856f0500004c801e1b1388002e081fea90000e48006080102113cef0810e080009508000df030e95002017e5ec004c0f29ac004a08008e100aad880300802947005258815c0e3590003408000e9067f988012080026b009fe480140bb7ead00000481c602d030049836054000ea1fff5c005c04a4dc000a08013eb003ae080b409a188003c08015d70546c080261da64c0012,
  0x94eaf80012065e74001a08ffa3900001080060800f95000f8c80b20800bb70379e080540326880062081c2dd0002bc80761c0e1800962f205c002c08007790060ac803a0802327001d108026,
]

theorem S0 : RSFrame.seg 52065356000000 52065356998264 0x410410410114504514005555145545415555554414555504145105151455410105554545514055555505551555510555554114504541515554555555514545155545555514115555555555545554154545554515455555555515555155554554554555555555555554515155555155555555555555555545155555555555555515055155555555555555555555555455555554555555555555555555555555555554555555555555555555555555555155555555555555555545555555555555555555555155555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065355991808 0x0 D0 7607 = true := by decide +kernel

theorem F : RSFrame.finOK 52065356000000 52065357000000 52065356998264 0x410410410114504514005555145545415555554414555504145105151455410105554545514055555505551555510555554114504541515554555555514545155545555514115555555555545554154545554515455555555515555155554554554555555555555554515155555155555555555555555545155555555555555515055155555555555555555555555455555554555555555555555555555555555554555555555555555555555555555155555555555555555545555555555555555555555155555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065356 * 1000000 ≤ n → n < 52065357 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065356000000 52065355991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065356 <= b) (hhi : b < 52065357) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065356 52065357 RSData.cov b hb hlo hhi
