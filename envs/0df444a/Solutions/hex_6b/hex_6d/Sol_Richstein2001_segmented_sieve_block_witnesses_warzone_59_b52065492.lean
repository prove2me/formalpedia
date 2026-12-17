-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065492
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:15:00.07294+00:00
-- url     : https://prove2.me/submissions/4a9a8eb8-9291-4b30-90c3-208b4cd99c45

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065492. Every even n in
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
  0x382b00072089c11900002480360577800146080715f00bb24834e1c4888003c1fe860004c3340c8000e080b44900034482c40803401029d2c80060803fad0056388016b0e884000808036ad001e5c803408017f31f7c64803091923c00240799740012085245d00019880020302a4008851b3dc006e080d50d004948802808004cd0054d8801e0800b99005d8480a80801b6b05b134801e08025f903d3e0801808001c129c3d0807e47a9e4001ea8a4b8004a0812e0b003dfc81ae6d3248019a05584c04d812702c0060165a74005601c3a8006aa07bd4000e0696880006a48ea4000c0800e2111bff4801c080382102333480300877dc700009c802008064930014b4805a668d9800e8080017b0249188008080129705f3988022082c06b00011480140bbe7400580800eef00176480443d4a64006c0804ed100a9f48064029eec15de,
  0x8005bf0b637080360c614400080808b090051a4803490f96c00c0b93d6c002c066944008408c9845000014806608000830a3ae0800a08009e303c48c80420ba318002a08015b5074c34800c9c366c000c01bc0c000e3bd53800280800529012018801e080312d01ce8480ea20dd080002083210700036480a008044ad00330c81080b7774001465bc8401d80800ffb02592c82ee65004000543d18680044096c5000480eab80000a078b64002c080c895008adc80d608001eb5277788056048fdc01e4080007104f1ac806e78d658004c080015d01a280801a0812c950005248012080652f001628815a08008c30bfeec8002200000b1993d0805e487eb400ecaded1403fa05f17800183600480008080025705a118800a081921300021c801492ab440064080122913d5bc80180c5c3400506fb374004e0cee580034,
  0x81dad10013d4801208051b900c9f0800238e28c001e2772d0002e0d0d7c002a08000c70be80080500800f5b095ae0803a080c953001374806c2e922400660b8d58006c08001cd01b1b0801e1a391c01140582e401b808061ff000374814e08dc0000ea08001c12917bc801e0352b0003842e1800010a4b5600006080005909d1ac807808001010125ac802a08036cd001b90801437bff8019c0809fe5008e5082940800083023a488006080166f00254480200a3154003a08024cb000708804808004fd0aca288002080b26d00b09c801e0800923002708801c18a440004408a3b8001e46b1e4001e05f8c0007c0806a37000978802c89f0b0001608001611fd1b4807a09ee815000010803c08eb6ed000038801205459c004e0a2988001e0839d510005cc882208002e7005bb8801208dba5700001c800c06aff4001e0222e00018080032b01c1f08040,
  0x80038b0065588284a0a12000a002aae00110088f400366080028102254c8016246a38000c0612f00032038cec003006e7ec001e06ea10003c4375580006087a99b00007c80160802209028500803c0b7228002a08004ff26438480121bbd9000de0807b19000234801231dfd00096156864005401e4d4007e0800409009f60804e18e184000e080524b001318801e0804855037ad480300808867001144800c03aec4003c08031c300639481f6095550006c080103d32b698806e055354003a049368002006d508008e1b209400bc0824e110002b48684080368b02722c801e1143b0003401bac8000808001190ec338805e120b640024080723b00021c801e0c75d800300801d7b002a18800c080024108002dd00d021000e37a70400540819cb10002b480ba7079f8002804240801b80800107080018500f6c9000a,
  0x809de7003a2c802401f494003e08000d3011f8080b808002b3005a9082d808744bf0000e080c00800c5b0915e0805a253a5c0360ad296400d20cb858002808012b30097088006c8e0a4001e08040f9000750801426e588008202ca54001e0800815078648804208b07d300003c80120800e17035760804a080082951fd1c800607fb8000240800dab00afd880580801159266058807a08032cb00e044813c08032cf00083480f208004eb0040e880160800fd306b84480360ab5a00086081486300184480ee08018eb13f5d884080809cbb0001f882240813a8f000e6080160804cf302d354802a0844585000120802611417c0042033070009008053fb0240d0802a04459c000470aa3c005a08b93ff000060800e087d7250000f4800a0807af5008cd080440800d8d009f38803a0811509000bdc81be08053150008a8807e14916400460803a1500f6908054318f7800961dc4cc004a0800fd10c99588010,
  0x805293003da8809a04a9c40074099700500001c81380801ab9001a2c82820e9398001008f36ef000018800c0800a21709ef08002052e74004e0800c5f73f2d0807c0806f9b001b188072230c34000c02a42c00c0bc4e1c002608001190216b0801608049d3001fbc80120800089108240803601ea440008026a640028080915100165c81280839a1f0000a483160805ae5009ac8805402aa500038680de000469f0e1c00d432f3840028080268100378c803e0801079013ca083e80804327004770801208054fd00189c801e08022870199b0803c0802d4d01b828800e08b36d5000044801c20d18c002a0800095019bf0800608001cf007c748044086395b00002c80060802bbd00df108036080051b3966a4803c082604b000164800a9e5e78000c02bb60001e0800053080010f08bc2d001401f0cc000c08028d90cf07c807602a64800c808000950ad6d880227f84a400240f0a8c000c,
  0x801e4901c95c80d40811fb30000c4801808025cf00b69c800608f108000a1b269400686f15c400060802303002518800a082a3850002ac8018080039700bd3c8050c5b61c00f608029ab006968800a0800b3f00de54803c02ec2c000e2d2a500042080134300142480580802f2900a95c8096080043f10b930800c08000c10800251032fb9016452f49004a4080032b013fa8819c080017b01ce30803004a370000c044b38000c0802da9001740800206d6fc000408003f1033f9c802c116a64000c0802ba90319e480402960f4013816f4f40002082a5e70000d0808e0800cb5001494807ed2124800fc080ddfb0009c0801a08000b501828c808808af3f30000548018080017f02d1d48042080006d080026b0701b900081373680114136cf0002a0802b3f00bfcc812c0800d1300283c800a0801271282d50802008002e70aa210803c15881800fc2c59a000d00800043080018d065581004e08008cb00cb348116,
  0x1d67ac003c08092bf002c54802a080065305e408803a1dbf2c006023eb24002a046500003c080162517c028806208004cd2c6234800408001cf080033701b0b500148c764c004e083ed490004d880b80838d25000138826679c2bc004608057070005d0803608000bf3abdd4827e0477e8001809e3780058080013d02692880da080d1ff0014b4801c08027b3005cac80b00805f6500121c804022a10c007a0806037005ca8801e0d2d84000a54d698000c0800c077d0ac0801a0807a0f00574c80c00811e1500134c80b20800e71014298803208000c10200b48084080022361a134805208000d30190f8802a0801aab14136c807e06f5b8012c080004f080019105c2b101ac08013ed009568802a027c04006c04b21400040806b890002f4808a08017d51b70b080080816add0003408088080107b012d50810a2b8824002a0800f0d005c9880e408146b9000500815444590801260800851085614801243ada80186,
  0x1e56c001c0808759002ea48126081f2b5000318802c0815ba10004d0802eb7236400180801a7b099d4480840802cef001dc480547c13040014083eaf5000494803c08003f113fd24803a08001c1080021d0370e103aa0800b4700150480524d8608013408005fb66b980832a0801e95005294806417cc1c00025a15a0000c067858001e08005510078d4801808079390001dc801e0269e00064484ff800420e6c6400180807bd300054c815e0800c4103584880781bb678004808002a500b2e88022143f7c0014080017b03818c807c080021d006a14802a0814ac10000f080b4542568006c0800fd3297510804201c9ec000e080142101a0b082761aa134004608008590114788036080457f00b30480a2080de0b000ee88060080552b0234d88104080077304132081ba22ac340008081567f00107c80cc08020470057d480e40cab6e700000481a25477e800261f145c00160800ed1047f4080b6,
  0x1f882c01240ef93400120803761000a80801a5c6c0c007e08000899d9a90801608043eb000354807e08012b9001b78823a04a6f40066080040f00f9d880680801073019b888046180001145354c800881253c002408026d5002584800c09fe439000014801c184734000c08000c5080010101c1c5000e164c30009c080038f008368843c080003b21d800801a7cc52c00541cc754001c0813db300393c804208002690271f8800e08003a1003e5c801c0800b5d0068c48020081a66b000304802ab4ae80002808000f1292a10806c080215b09934884e808005650029a880240744400022080819b00d164801a72cea80040a2df98002a0801849002634802c07127c00464c8f9000120280a4003e2090f0003c08005273d3078809a080032908003a9019c75000c08001eb05f33482240d319c00dc020d0c00c80402ec00542148a400520801139000ed0803819c4e0002a,
  0x23600007008014990040e080d20bbbe40092080a91300c058801e02ed74000a08001010800305025f0900206dbe18006401e900014a0800a63050694801a0b0a95b00000880d627573c006e01dd50003a02475c002a080026b01fb18813808e36bd000018823a1358f40240222b94002c080038f112e7480240867f4003cda490400545e92940096081012d000268803003dcd8003001bb48001e09a754000c08217f900066480b4080090727788c80e20803cdf068928801ea72b0c00060347d000680804e35001c40800c080487900101880840802e1f0050e0804e1038bc0154080d199000ec4807a080016106eee8801019f15800549a34a0001a08026cb09777480f4213834008008000c7080029503f23d003611dc280222080024b00ac9482e60872491000048801a0214fc005e04ddd80014093d7000120801db70070948030,
  0x8003356a074c803c0e02bc001e0803feb04fa58807e131064006e08000710c0800803408054550035b88038080392500eb58802e08048cd00039c805636ede000520864bbb0000fc808a05872801560812409001fbc822e94d9a000201121e0015a01df04036c080138b0841ec8014080413500082c807e08001c900f9b080160800b9353eefc802008042230006748006057f0800300ea6580060d86a78006408021d7037470808c08227cf000d88807208033f1007fdc8066080080f0387e8807c080244100171080380800fd1083fe080040370f8001ad26c340084089c79700002c801691b0300092040e5c00580f035401c208000b308000c701b6d9012203661c006008024f70084148010080011902001c80d408000c102bb04840c080010735c484817c0800419080050300641d00780803d6f0058c480060800bb9065840801008057610005a08048080fb7d0001b0803c0821491000198801e34d964006e,
  0x80035f13fb40802acdda14003c082ffe30000d48042088090002a021f44004201e9680156080100f00646480d0081b6a30002f4813a0239180012031e340064070314002c143a940082081c4410017d08014085253100015880760800f7f04bdec804e08075b50014a080800803e050004a080060488a4002206fd50005c02258801d4082ec1500029080400805c470291f0809c08005f306cc48801a08013f9001a44804c08002bd21f354807227fc4805a8084f07f0001d8808a0801639000b2c805407c08400400807a2700095480140205fc005e02f838001e0800d810d0e9c807e0b64600006bce494000803304400d808090e90021c4800c0800427003d0480340800e9b010ac4801206bc1000780800f310693c08032080217d0015f48022088278004e0806f7900152480080800869021aac80e40800bc30c3bfc8022080010db3dea0802408007570026588006,
  0x14b63400780805921010954801e171e08002e080507700cb34802a125448006c080541300456081200994e00140089213d000020814a79619c002e08001fd00fc90801e3ca47c00260803e57000428807e0800bb9007214808e3ac05000ea08002879bd0e4808a0b1f4804d60213a4000a0804451000ac8800e0e314c001e080013908003f104225100060807603001054803c0802f0500058c80ae08034ff015c5080240982a9d000028804e080013d00d6cc800a08a272b0000a8800c043da00002080521500d8748012080152500db8880641923f0002a0800eb9002d6c80260e5b500018080010d08001a510eca1002808001a30386108006041b2c0356294f5800041951500074080033b02bf8880640800371005e20801e08003ad0f6b048056094c359000028801609757b100000c80201473ac00648f49840012081b21100042082f408092ab0006a881e0080c48700784880fc0800065027d808020,
  0x807c49006574803c7b580c001c080b91500831c80141ce02c0010080356f00135c802c11274400824e1d7000420e1444000c08069290032dc80128a951000608ffeb00080190850000c0805b4b002948801c2b1220004808045550241b080140802cdb01a85880d66a6c8c023c092b1c017208006170eaf608122590b64014e17a900005a0809037000bac807802a0b4001a01ede8000405fa60001408006790255288030080067f464cd88066080c9050005e480a603138001520e0d4c005e01c56000023ea6dc00460f06f0006e084417d0000348012080006b0462b080be0801c450cf87c807a0812c47000b20804c0800b990b2f98823c37337002c208080ab0007d4804a06ae0800280b3e0800320800f5912cb74802808001610e8b548026080010108003a9048f59001808000d31bfea8801c080029501614080980803445039730801e,
  0x801619001460804808001e7009dd0803a01a10c0072ac58b800440266b002ac08035b701f46882b6080015d85004482d20802fb3054038800a08157c30013ec8020080073734c61c805a08046c7004a008066080283d024fac8010085781100021c803c080150b00164480960801d89062250801407a2d800840800c9500a6c0800a0800c6d00309c8038109b64001806146c00100869209000024803e18263000ac7f48c800960281c4017a0887c5b000078800204294c008e080044301d3e8801ec377dc001e08cca000560808fb90046dc8052d38f300002216a34006c08008a500244482267985b8013404f10000660800f07079b7c813c0dc86c019401add4002a080011b080036d01ea4100828c7174006e0669a0007c080193306f408800288318c0028080c5a70033cc806e080249b11c94880fa0f0ec401400cf9a400e4cb9894009c,
  0x1702b4077886d3240038442c34000a35e890000608182b7000bac8018081d1bb00009c80060c93180026089c4c100001c801c080011b134f34800e477e980114cb4800003c08024430014c8801c081de5100015080601d6e50001208011630095648012080b23f000e88801208004b1089b1480c0086661700003c800e0800b470021b8808a0491bc00104832dc0014087c740186c7e9a000e8080022308002dd05091101580800277008f60801c076f380020045ae8001802f4c8000408004c10800577004e91001a0881b3f0000c480180830bd500031480ac08000b321192c82f4080024100f474820c080a2bb00356c8202525db0000c08004070a1ce880365c7bc4004e08016e504785080380803d430024a0809a100704002408008214143cc804208003975cfd6080140803707004dc8801e0806d310193cc803608001bb080030100e051001e4057840018027fbc0012080175d000dc08030,
  0x800943002808806e0bce3c000c100003b088f3c800a0800209199e308050020e70001cb613d80614d664f0001008017f5002f108086cf93bc001e04bcb80028080063d5d1908810e080283f002bec800204535800340815fd9000810802a060bdc000887f29c002403dc540010080bbcf0038dc804208003a13dbe40805c080118100ba3880340800a7b002520801a08002a502a2ec805a081f9510002a8801e06a5a4001e02a1c000ea0802263002eac80a006107400e41b16d4007e0800c9501dd78867808128dd000d0880a40f7eb0005228896c002a1808b8002408000614b7770800208008ad013a74802208005271e382880260807f5b0030ec8012b4eee800780e62a800640da70000020802e39003094804608007ed00ee5080b00808b9300049081860803d1f002cd4800a0803b5300a590800608317ed0001d48014095bac001c6888240080,
  0x21c0400040806c5f000aec80860890c0003c01c8c8001608023f300c65480fe096020044204da540158080445100704c801608004fd0800529004441005a2399940068086514f000074800608031ed001d30801c080b9830009a8800c36f1e000240800a1f0063d88008080665b007ec88084080063d04510080220800da317da7480380801999017b9c821008071ef006b2c80e241bc380074044480001c6eb128002405c1000024029ce800a2080b93b001ddc80301f9e9c026608041ef000418810808002ef007bb880360803f0b00119c802834b864002008553c100011c805805b38c003c583a4c005609e8b210000088004052aa000de43dbec008a080f3fb0005d08038080019951e7e080040800083080008b10ae69002402b290014608a517300001c805e1752180074080d8a10009a080d808000bf080042502b93100a0080183b05127080a8177c6001320242c40012,
  0xd872780020080217d0f6e48801c0f4380001808010a318567080140266a800220800f7f03ce948086083693b000178800c0775c000600803b59069500801201ea6c000c08006df027434800a09687000120a1a75700000c803e08013ff002ad08004082df710005e8807e08011fb00362480b6636ce00156080016f08001df087485005479ad4400900851e7100004c804c080004f08005a705c035409c0801039002e5c813a080038f00eac8807ec496dc013c0810edd0004748018080028701cfa480181d061c00680800115080015b0dc39d002a0964900040080024b09d1d0805408001bb030df8852e081cb73000aa4808608035090009a08028082e75900075080060801d95003564804207c0800056188c9c000a080084100e4c080620800e6b00176c807208000e508005950247d90048080159100456880120801fe7000b8c802e6e1648000221ff5c00a20a994000ba082f26d000254810608000f11ca34080c038cf4000b6,
  0x8133010032a0804e080d8bf00360c8192055aa0002a08006791c8e1c8026080b4f700014080360801ac9101734800ac23dc000500b84e0001e0ce1ec00be6dba980266081b3950001ac80e208006ad02c1a88024062f70043a274a2400e412d7fc001e1e2648000c2de900004c0979821000018800c0805395001950805a64314c0080019c0c002e0800dd504cbc0806208dbfc008a080067f339938800a0800133adbe0c80620802add003cb08004080227f0015a8801e4c341c00aa1bb248001c84e0400032080016f00f2bc8064022c2c0080081006f000a24810875c2b400280808fb300455482180801cf3000b748052080091d14f820808008035330017e0803408004270083b8803008003290062b8807a821fcc0022080038f00972080081c66d0001070485003600fd950027e08022e506e564804008051df0006e480260800397006c888058,
  0x8005ad00496c805e01f098004e08010c100d9bc800c0802597036ef480d80800301080051700971500420800269091cb080b008004491344d0803c0499a8003a080f8ef004b6c82ee080001dacf728c03801fbb800100831909000168802c08003050094a0800a0472ec001a039008001e0832ecf0002bc808412f524001c080090702252480c2081e4d90006288148035bc800302dbbf8009808842c500003881480817aa3000d9881b20fc8cc00060800c951e22d880040804e19001cb0803808518cf000140803a081399f0033fc801e2a633000680390400064c04de800264b2954001e08022a30032f080460800c6d04cdc4808a080e753004350805657d9b4005408e6d1700002c801e08036f7009140803c3eaa28011e0803ba5019f4481b20800d0f0042c88192080bf930001548016080040f923e68801a080098f021c2c8022d390e0008a0814d53000b04804a0680f8003014d7a8001c,
  0x823ecf0000b4800c080eb0900150c808a11fdf000b4080034701b468819408141af0005e0822608029ab0007ec809608038e1003cd880304713a8019208000a308000e913a1e500b40800281071fdc804e035ee0010a58e1f40024080396b00f0f480300801e95001d44803001be2c001e080082319bdd88034083d3bd000420801e4216ec00600800f31001cbc80fc08002ef01de5c80a408fe84003002999c001e080042d06aa7880280800ad900f0488024080295d04a55083d44bccf803f68390e4020408f942d000044800408006a10208bc8002600f8800124aa9440034b5c89c00120800257036558802008002dd00f8c8800a2e93a4001808004fd00627c801e0804cf30004f880020273bc00820813b290000f0800808343bd000080808e43f56c002604a1380060d557f800300800a9704c4f88030077f38001c08b1185000060809c080006b04d268804a204f5c05a0,
  0x8b6c4500001880200800dff1c9f88801808030fd0323188048080035f00e498801e097c38d000014803a080341901db68814c0800dab70fd508028080002f080037710fe0100203580c0001e18a79c00c6be03e800940803139070770802c6d5988001673884c001e086c64f0000308080a66ed000ee0800c1166678c80620806493005390800c086d53100002880280800293bdce28801208037450014ac803e08000ef0320c8817451ef8004260800175080021d00a09500103963cc0012960ed000d8d34c400072056d5400680800eef03df8480dc0809da9000e1c80260800101167fd8801e081292f0003ac8004063c6c007808004e101dfac8006096ca8001e080036d016a1c802a08012971260488042080919d0010bc806e7a56d8015608108950004c4804008078d90016d4801a0aba18004e1c8bec0054285b840064080d25900384c8020414364004ec880f000280800283c363c08012,
  0x80063d00315c803e080085d008368800a08172d50004ec801e08f6880002345a6400e28be870002a048c240084080ad5300060c800c09deca900000c805a198e8801be0837cbb0002bc800408002e7349fec802c080a4ad0071b4800c08008e9003d7c802224a53000e0081930f000670805e02b4c4002608011c301ab5880ea0b57e4055604d328006608003a90571bc803208107ab003c6880280801e3d196008803c18f4b000bc08002770828e8800c0878aed00002080480802e2501a6b0807c4ff0f800140e09b00052080011509b58c80d23f4e180066080017f00b40c806208024bb001108803aa7aad4000e084bc8008aa22dbc000c080e6ab00041c800c0840a230001dc804608001b700b868808c0802a25033e60803008025f90056c0800a083323300087c80ba0800c0700e898807e09ab2400ce08013c300122083ac061878020c08291d90000b0805e5690f400ae,
  0x80a05b0007b880240833c95000140812a0868d3100002480aa080b54b0004b8839008170650004d881620801bc5036bec829a080029305050080c00805705000380805808005993ced30802607974400063c1498001c088bd770000c08042080089fc85fa480320801ec10027b8804cbbe2400072d9fcbc0018083761b000054800602dea0003808000e31b0230800a2d3ef4000e0807b5f004f00805ecec3940006035fb8004803acc8005a08093dd00837c8048031a64001e08027550872b8806608000490800133038ba5002608938b30000b0801008032ed00921080480800407053ca084be3bd2bc00106d25f400020825a830002c080821a0ae4007e080d1710002408020080005908001372d9881003a04286401860a6b00030e08059b3002f4480540c212c0030566d4c003008008510343b4803c0e22ac000408048b90003e48030080f4a300302480200b1124001e6b2360005e,
  0x8729f000a2080045502ff6c8016080005908000dface961002008000e90178a0807c0802b7b019ba8804a120274005808007619ecba480260806bbf0002c8804c0213000032492aac0054084deb70000f4800c3ae56c00366d1350004242f8240064080023b2ab6c480440896bc00160a70d0000c0822d770000d8800808004ff074ab881380800089086648806608011f5003dac8394080206500693c800e0536080364080002b1b18008006082166b000e94803208004a3033af0800c0805a7f02307880040800f31081db0804440e69800280819c1b000d688014085210001219657c006c32cdd4000c0840e9100008c80128f640800361613d400485c305c001c080101f08982c801a09aff00040080ab190009f080060885355000024800c080003d08000590b250d01700803445002ce480d225ec3800240800fd9010a60802803f870009608010f1001c14804e08090b90007388020,
  0x802a970594cc823c30601c0006404cc8001802e05800287fb558001808000c508001610595c900680e1fe8003a080062b00954c8036025608001e080136d13f5e4803008009250473ac80de047f700026a7df4c0058082466d00021c800e080024b00722880f663d60c007c02c3ac006803522402e60c262802e408023c500a870800a1867440084080065b007164800c08007f701fcec801a02a5a800a00800df3006a688140080091d002af8811a0ec3cc00a6080004f080005903fa69000c069690006208004bd081af4801e02eff000600800301005470801c099078005a2a6ec4004e03ce88002c080003d2d26f08028039ea000427da38400d20801afb0bf838800e3bb13c004c08005811bcdbc800c081c06d00039c80c80800bb7008204801e0800e5d004d2082bc08005db061ba882fa79bc8401080debf4002cd8d864007e,
  0x8019a9000ee0800a087e3d700011480620831e8b0000c8801c0a2c30003c5a9dc800f0080240b008d4881c20804bdf006a5c801a6aed0000ba0801a2d1bb0d480121ad2d8006a0a3bfc001e257d7800440808be10003508016c90d44002c084d38d00032c8022022a5800260750440054080bae30038b48010080004707335c80c60848f31000108807408005b300d280808808043e104f65080904e2c70009289284400ea09347800f40f7c5001880804a810037a0806405d8b800bc080245f0684e0825c17caa800840289200168084d78b0001b0804408438800060803e5702ad2480040a7c9c500000c8002080049d008d70801e081a0cf0000c4805e080003dca0a88802a4016f4000808079f30003a48112080046918acb0801408001f30236d8823a0e311c03fa08011f500ee2080180809b510001b0800ec85d3c000c0f026c007601bab00072,
  0x801f0f04c52c802a080009508001eb0d59510030bbdb90005e08024d9007dc480120800f291697d080240807169002e98802029619800a81535f80040051c18000c067aa000120804c33000f6c8006080006706f0f08032080078d00923c801802665402ce3d860000f80cfd9000ca08009e3063894800829ea9c002a02460800222ba13c004e0800035100007f1a2de9002408005d11bc0f08068080067f0eac208064080015b0ca8188092998984000a081309f0007e0809c08003a1080041b00544901980801b05005aa882901d6b2800600825fbd000658803c08eb99f00002080400802e1900c060800c164568001408698470000a080522b5f6c00069c051000920ce7ec0030080022345222481184cff44000c01e57c001e0207a80182080332b00c88c815c4a42ec01f8080015b080017f0e74e500120849429000118803c081f891000320800a12ab24004a2cf638006c,
  0x22f0040042bd76a8003a0800509005ea4802c08011fb0594ec80c042ffac00b237b8280006080065327347480500800c3188e484806026de7400cc08000f1080046302bf4d00de03662800f01c397800ae1931cc022e080102500247081b642a07c01620801c4b00bb008028080135712d8908060446b50003c54904800840387f00014080403100869880160807e6b007bcc80120800eb9089088800c080175d00dfe0804ec708540006025f68003c10000112229c0807e01b84c00c20800dff00e8c080704e49e00084080d17d000768807a8c7b6c004608004fd006348801a08062a500d5d4801e2f3ca801444ec220000a65fbec00720bce9800480806f83000438800e117dc40018081381100013480040804f6300132c8014084c06f000044806c08002d7728abc80a008003013c8a8484fe4792c800cc032d30037a18d12c006c,
  0x8002ef080041b00be190048080fef3000938816c08012970069608086074aac0016081013b0007f8801e0800d4f001cd4802608000ef08001e7044aa100100c450000420813e31001554805a0800377004128805c86a7f0006c0f0a28030a089a76b00002483c20813e8f003020813e0805a170030648072054040001008114070002a0800c07f2d800206ce138001c080b07b002c10801e33453c000208023dd0006708030080100f122a50802208002570137ac800e0805723000a90806a0805fb30284dc80389dfbd400040635ac00260cffe8001001cff8006e13155400be02358000b6084761d000104809a032d60065408002dd2cfe08813ecd33ec001e080088300c7808042031bcc0018080279d00d0bc8008d7e81c00280800a93041c94809807d2dc0012140438000c08004cf038b00800c0a7b5800720802c1706274c801008000df43f4dc80060800bb9008778800e,
  0x8156d70009a08004080004905dac880240d77900002906a6400220c7a28000e62f60c0024080c8e700119c802e28a3e800720816fa50005ac801a08035a10048d080940804067020178803c7d4570003c0800aed109338800e23144c00160807d39012f3080300bcfd000380809b9f0011c0800a080013d080016101374d000208011ab15f2488084080051b645ce0801004b480005c080044301dee88012080973700c7e4808404b76c008a023ab800100800f6b2200c880445b41a0006c0b1ff8004008000a31a929880420816c490001a480c00803a310011ac801208003f5005be080c0080179b011160802a098bf7500000c84ca0954b9d00002881ea6249cc0008436e2c000404b96c0008139d5400126846b8001e0816ac300025c81180800071031c14802a08002773c3d6881040805a110294508072162bbc001c0225cc00143e04440028081484f0002ac801a,
  0x8107b7000bd4803c02af4c00beae61980054143b80009808005110226f081bc082a13f000058847a01c7b40306080013911571880103da74800200e7958000a0a68fc007e080cce90057788036100001f62a23480120802bcd000708800208000a33080148016080298302e78880060f576c0066080206305b350803808fc58100002080460800abd31eaec800e096128002ea5d3d40014d08a24003c0f7d5400340804549000a8c8078080019908003370407f5005a0800071070e9080120497f40042131448002408002951c67408014080063d0f9448802a080b32700061c802e080fe41001c0880ba081c7d10014048060029e14003019389c00783d4ea401560801b4f02e9c880720800b6500f7d4800e0c8c180006085e32d00029c801c080c0b3006a1480060804ce700b238802c0b2810003c9c51c80096082a041000a5486a228000057c49188096023924004e,
  0x327c70003c080247905dd5880280800373587fb8801e08007450155dc8048080cdf7000d1480ae08006c5051660805c06c098005e081b0370006e4807e851f100428493760002e0806809003264800e04cd68004c080021d080026500a7d10078042ea0001407ccb800160a9a30700000c803808cc2e7000034801e0a736000220800b23a196948014716f6c0024080230b00c14c802a1d7ab8002a080055739e9448082082d5dd0008408008080009d08001b1031511003a121f1400063becb0006e0b7e9c00280804d4101230c809e0ad33800fa39e1fc00aa0801aab003e0085aa26eac4025e0789f00024081e61f000e58802c04a9b0007808001150b91a080420800dd3137ccc802e08003a91cae808020080083300a1c0801e0802cad002eac801608d6171000048801a080011b097d74805402ea9c00220862eeb0000488024080045d02f910800608ca59700003c808c08006070053d48018,
  0x800b574e8fa080ec080051703aa78805e0807663000e0480e69163c001242c4af8002c08046df0018a080be026d0c007a499c100052a96ddc003010a61c01bc0800283010014800e023db8004808016db2694688018081d369001bc8807e53924c000c1cff5400649f1b240132080ce8020c08079c9009280809408002f90eedb8819e0b0f1c003602af90003807a14000d801d0b0012c0800a9900ff288034025bf0000208c9a0100001c801e080155f000ad0801008000430800053225ab1000ea73d1c001015219c000e04b7880024080197900acd080a8080008b080013d1a4381000a2e3b540006124f2000b41759c800266ba934006c080008308007ed021215002a0f35800066020f8c016e08001330a016880d60801619000b64829ac59568003208000c1025c9c801e131ca8002207b6b4004490065c001e,
  0x1ee6400860254b000400801237002610819808008cb12c9608158045f50001c08035e7003b28805008c9a80084080098f0085d0804e02e3e40016321e58007e080001d11216480e60802e9704f88081f2341c5c00a00800a3111f2d48006081397b000270803c0800e9501b8b880800814b4b001af88010088a8e70000488014080780700de70805404bf58003a080221b020ea4801425bdcc010808005bf00ccf48196056c70034a085174f000034806c9e9a44001608031b103ae18804805a3d8000e16642400ba0ed6580090394a0800be08195a30000fc811a08005650b69b8815808020110019b880720802c81000d94801608022910019c8800e02808400d8074324000c16e7dc000a121410004e30b664001208fa9000360c94a4001e6695e8001ace644c007208477e90000b0824008063f50008308226080625f013a7c8072,
  0x4aa8f40018551db4002608155f300183880520274440026080019163cce8801e080003d080012512749d001e080188f001ae0803a082bd0f00009c807e085eb89000030802608041bd004ba4816e0804f850016288070083db6b000168817c0279700004c0cf7800120e6db4009e080c827005ed8805a070ae40004120ef4007e0813fdb00069081ec05ba88027808010690017a880ae16e40c00400803ffd004824801e6f123000241a7d08003e08002236b047c80b20800eb70070c8800c080c5750006908030a48ef0001a05c434017a0235b800c00800e7d056c6880820c5f340030080004909a5b4805008078850005e4815a0800a67037950800e0802be7000d4c800cb18b1c005a03fe7800220a4a6c006808094010001e4803a08000fb075300803c736608000e0ec8840088080021d080047f0161ad00363181b00008080015b0106a0806a08235bd00113480d8,
  0x80081500e580804480b17800580802d1f00e9888078050ad80054080025703ad1080e4080078b4dde888192063bac00b6987c98003c0800fb34d3b6080780817e33001fd080060c8924001c1270ec00320800295394c2881c608003b9007b9c82b804425c0038080328d075fec801e1eeda0001c1a608800320800f4f0055e4800608002b3831ab880280398b8000206ad74001eb1f69800ea0800cf74a3bcc801c041cf4002008002ef01bdcc8006080a53b001a9080180801df902ae20808a24ba2c00161a5620005a0828efd00006c826a08018b905a408803e08038650075d4803c08023450044ec8028044ae4001a081b7db0006e0808a0800b9b69b6cc8066233d4000120c7784100000480700815ad50005dc8002049b08023a08442403ae080007f1717288004080d1690059a0804208006b90026048038975284000c11896c002a081c79f000080805e,
  0x1c0c800420800eed00368480143530d4004008804b5000024800c0808be10052a481ac360a04023a0805045000f888304080020b008b80803c080378d009bb88006080e4cd001eb48014c196fc00d2b455f0004e01a3a400161a7b88001401c3400058080018d2489d08024080fa3f0023b88014086f46700002080181cbd900036b32c3c002408009fd0283dc80343425c4003c0801247000ce484084af07c006c0805a3b0031ec8012050f70004a08088a5001d0c804826531c002204e198000611ee540014088fa4900002c807669286800a80b94d8000210400c00e8064284009c0800b2d3346a483540801a6b001f448008d34fb40030080009d312a3c80600800ce500157480d2045410004e06583c006c08012cd12f8cc801ea8b240003a0a038f300000c803608013af00a3e0801208016a90293c4804a01d2780094,
  0x5daff800143fd340003008023bf025c6080761c4a5401a45e797c0018040ddc001209c3d80050313fa8002a080478901fd5c804208016a9019e20801611abac014cac306c017839756c001a080150500393880180807e6b005bd88016080002b2261f4823a079f68018e0e335c01000b2fec004a080d315000908820806fc1800600d5978002626980c002a054ae8001204caec002a403f9000ae0800529180a54800a0c1920001a0804ad50041e4803c0800abd00499c803a08000d3935700800208018b903a18480224bd398003208016930009dc80064e6638007e080033502635481ba8dd54800a208002956230c480900296dc03560827d79000328804e080cc4d00512c801203ad48005a9c83140024081141f0006ac80040af89c00060800fb54900388014080173300403080120802159000764800a,
  0xc2350001e080010dc8fc14801008004e1008304802002651c00582638ec00da082996f0000d0819c08010c10038b8803050bb18002a080161b053dcc80080cf6f4000a08000831034a0800c190b18007a080015d06415c802e3fd0c80002081bc7300051481a20801d4b01d0708006080109301a76c8026117478005206d76400320800a8b0206b08006bbdd5c01da0800ad9433610823e080115900cc0c804a081c8001b0d47ee00168083871d00031080460810ae9003c0c80d8080035f08006830057e5003e84b588001e100006d0fdcc48064080072700d464804e080146b002b98803c080298f04b780802a082654f000444802608305fb0000a080220800f0700539480240d81bc002a080248506d200801208016d9278c4c802a0800b3f052ba8808a080051708549481a603501800520812a7300096c802408012792024ac801408c1c8b0000148022080102500fed0815808e5b670000208232080026b08003b300f7bd002a,
  0x8018710fd6b4801e8f4958002218291c001a085aa310000408048080119b00497080340800407474af8804408022db02bac0802a090514000c34ec1400240d8004002a1971f8000692f81c005e06bf70000c23a8b80060080033b1540c880b408000d330fcf080680801b2304a720802e0801ddb009aec80262a7f580084080013700cad080840800cb31700c880a808065c5000a78824603fa3c04f815b204002e08000b5362400812208009ebb9a49c80220800989040758803608001a51c14e4803c01aa9c001e0800199080030500e149000c08000e3629940808a01f38c005c1b452c000a0802b6f00a32080080800ce53d9390801809057db0000208066097173900001c801c08005d1d22eec801e0d45e000600c46200006080020b00c8048008311c8c00100344c400560a9b3a300000880bec2fa6c039e080565d00578080c645a8ac004001b69c0002,
  0x1b92e8009808010f1002e288012080067f00319c8046942bb8002691ddd4001008013f300a74c801e0800641018180806e081228f00038c800449d90400988e6304001e0c689000180b7e0002c4080043f9e85e8804657e94c0042034938000e0854d13000044804c080d217000894806e0803daf000788804803b30800540801381009fe0802e08033d300c954803c080efc5000474800802bd6c000a0800a8b271bd88014080bce1000980800a08090430001bc80242820240030080f04f001074808c08006a1a3175c8028661cec001e081cded000720802a080944b00570c80060c51c00428081bf79000250804e0821bd5000f94803c080c55f0002ec80160801307001ad0803c042288003009689d900001880781386a80384080c99700012080aa03182c006a080096b378d9880960a31f7d00000c80200206fc00123a670800340290400020080169700da008006,
  0x8010bb0c9e34801e265320003008000b386c4008008099c3430000108006080103f00b3e4804c0b31b4006cdaadbc000e08c8fe7000038800a20ea1c00020806e7b002ec081c64c0044001a08002a57e8080806a084741d00003c820a08035bd00cd68807e080154901b1748092080a5a70005a881084aab4801e41b2160015609cf30d00000c807e0800751050e3880d41f813001d802466000080958900010b64e700014b20aa80088081631b0000a880380800161029c488034080127d009720803e19744c002845924c000e08b3b61000038800c023aa0001e08001a50119a480280812725003da480aa0800e2f001180802a603adc001c08004550800511009f2500500807aed00049c802205c250003808000d3013ba0812a64d94c019e09bf100302080346300aabc8198098e7790000148016ca5510003813174000d6080006d076e2480aa0802abb019c40801c,
  0x42565c002a080001f08001f7254fe1002812a6b0005408009ef0e56988018029358002a0d526400620800577002ce0803c01aca80036080b07b001b74801c0800e09002c4c800e08005cb012248809c080406d00b95080480801a87004be0839601cffc03f00816f5100025480d6080947b00ac3880200da49800940800b1b005940807e080149f05b08c80020800b931983408118222db0000805d500002e01fee40006265728000808056330003b8800405fe80004208000f107c4c48002040ad800040813429003f908026274f1c0052081fff3001500807e06af2c003c08299cf0000b480680801b65000c048094115ac4007a07c16001c6084f5550002ac8006080009503e29880ae08005e70d9d1c82c608004c14184e0814425e188036c0800ed5028ac0801e87e0fc00060898671000068802296ec4c004a100002f3730a0807008001f312ce40800608001a308002c506f48d000c,
  0x80feb30004cc8028080463900171c800633468001a0046b40004608017ff0585fc80200805ced00551c803a08047990087008032080051504fccc805a087988015c082c9630000d085fa092ebdb00001c800a03af680014080a1ab008f00803c0802e25003898800408da8000140817fa50002388078080de590009c880a80b99d80094080005908001b7068f7100180806aa3002f4080303ffa20008cab38a800120801433001f94801608001156dd6e8801408003a101f270803408001e708003a901bd090006080641500a7348032080c697000718808808009ad036f48808c080769f00089080280806c5b000a80801e0800e8f0bbd04801e0800ddb004b488030080092b16471880d2080010108001cf07b48d05100800bdd00600c8236842cc800baaf2f94000a080009505ea10804a08006550053e4800a08484070000d8803c080e98300015080181a6460009008001d3080042702fe81006e01eecc0012629a800082080013d02f97c803208002c50246f88012,
  0x80011b02d72080020939d5d000014804e08034af016c40801e080007f08002a106496d006608163990002a8802a080154900173c802802bbe4006608029d702c7788006080004924b10c807a11bac8002834d7d803c80801a2f04d5a88054080179b04ec408078773090010c080413500aab882f6080260b025ef4803a01c8d80006216f0c001a08d2aed0000288030080031dd87c588018081f8ad000538800c081cafb000350803a08002330266ac800c0c2604000e081aaf10000b8809008eb6cf000038808e111f9c00960807303002a6080600800d8100ae60800e080bee70073248022096fc0004a04daac004603a86000ba0815ccd00060c8182080039708006a30043b900b8c47808035404245001ce285edc005c01ab0c001e08056ad0003808030047c600030080113944444080ee098a4e7000024801e0826fc30000a880180801aa70643688002080b2a90029248054555b8400660802c810122008012,
  0x80524b000414801406934c00180800cfb0016b4800c0b04140046062ca00012102954002c0c8a23b000004817e23d9d8014010ea18002401aae00066080016700d3e480280840f1300005481fa080b311004450803408492fb000078845e0804fd9005b648024082ef8700014c8010071bec00320800059188620801847ca50001e0839925000074804e08029c3003f6880167768740050080676f005ad480766e5fe000240814c63000228801ead91540024083ec4b0003548104bd89b400060800779034300803408003970874c8807a0800aab012d84802e08049ab00f7f8802a08169ff0019d4832647d7a8001608036b9002bd480087aa794000c1074bc001608139970008288042147924002a080564d0089d08014080187719a8e880a063c2e801a60800593312cbc82c2080b1a90002e8803c0804897000c60819201c494002a962958001201fbe40012,
  0xdda18000c08053b901a37080440800c0b00de08804608002ab032c1c83480800b8d001f2c847c08008dbbbc12c8010806214000e080008b0754d8804001e318009e066814000a0800c3100cbe8804e9e1b7c00060801e950a4dc0803c84250800601218a800901ecc78002c7ee3500018080116f09ad20805808002cf2a32d0801402a5f8005e0800529066e6480260e9000001e0cacb400520802a4f00216080620800d130011ec800c2394a4003048db5c00660808c8900035880720800c9100b2f48006cce438001014f028005408036530040e080320800071bf83ac800604b5f0043c085b1801c2080026b013aac8062080004971aef0800a020f04005c0649f40040074a24002c07cf7c001e082358b000a70802408204290000e88034080017f08005d500d7a1000e080abaf000184803065e8c400f6080085d0031788024080092519e110800a,
  0x8029e9003f10801008014bd0220b0802c1fc25800103865f80200081c175000148802e33c5c4002a84eec8011c08056830013d081b6900eb4014a0726d000c001ce7000420bf84c001c638bbc00020cb1b0004008003d1051150800e080614b00432480220808065001170806208127850001cc809a019e48001e08001e71d826c8036080dbb90047d0803c08000e90623588024372cf00012082e6b10000fc808002bad402821b53d8019c342f900054da8878002070c088000a080b06900272480a2080035f080059500ddd10026085d52d000154837201bce0009408029d5000f78803008aeabd0000188002080074503910c801608026cb0118f8805c06fc100042308914000a036a38000c08003fb026f4080920800ae50082f4803c487ff4004608000c50800223022bd9005a0801fe101776c803808021b30030f480180808f83006164808202dfc0000c,
  0x908fe0001825aa100010080082901071080380801f3900176080420808c3900346c80480800c2f00bd8c800a08135e50005588026638a44002202806800320800e352a9c04808208001510ce940800608001c104824c80500196f40040080017b22be0480060800d3f001e7880540837777000060800e0835c530004f4800c13243c003a07945800320bae5405aa080904f004980800c8e1778004a5f2e8c001008001f707317c80fc0422c4000608000a308000ad148e9100d40805803009a8880280814b7b00322880bc63724000281c21b00018080047f90b7c082540802443005df880c0581a38003c08027b90858e0803603dcc4000a0800bcb00912080124c65fc0012032b68003603dddc002c090584000405136c002a080238f005fe8803208003b31ec34c80240801c4b0136b4800473325401080805f33007bb480f005f9dc00c01f5dec01b2,
  0x806f61017e10800a0800dbd069d14803802f9d400340222cc00320d17e000460454d4004a080020b08003df01e4c1006008003551b2d808058080001d277c5080720803afd0261b4803002e554006c39e0c4021804b7fc003016c774008a086670d0002308004ca26a8002408000a7099840800c08017ff00f1f8821c082d6fb000210834e0800f9516f23c80326d171000220b0364009c0338dc000e08002a108005c9006b9900060827a73000a0480a204f768001e0800d8d0d46d4801c0801bd714ca848072080166d2d5d30815e0808fad0012f4800a080085102fca080744c4ee8001002a528001408001bb6b0e70800a5bdafc00140801f990026ec80460800581166fc8807e080f595000294803c080003b08000bf0a20e500e40355a40054080302300057c8006080aa1500355880320800f43001814802a01c84000a808016cf1cf550836c08007cd2e03e884fc3abf60007a0802b3100061c8006,
  0x10a4980046087b3400540806d990006e4805a080006b08004270424e100140803bff000b48801e08004450800551005a7500460801163028710800e20a42400340804a0f001ee4803825c1b400780800503021dcc80be319c500012ca232404d0081262b001d74800c041a1c02fa057b0000540829717000c98800408002bd1f125080080bc0c0002808004b17c7e50805008007b5025210804e0800de773dedc80d6080078b003438804e029d2400720fc3a80026080114700d72c80280800d0f437c1c80602b97ac004a02d2c8001604953c002c08084ef007f6480b8180c9c001a095f719000010802e083565f0005ac801e09874c9000018801e0433a4008655cbd00018080052f032120800ac90ccc015eb02a90005245e2a400cc79eb34001a04c8a0002258bef400203db4cc0252d09d18035a0bcdd570000048124493c140026,
  0x8284b90000e4802c0806e7700ddb480063148580070080160902a918808408007ed0083a08006080063d18957c802c068b5401ae080017f0287a0839807ac50008a080275f00067c82340804d290045048006086724f0001b8800a020544002a080476f0006c08032080199700725c802e0801e71001500801808001a50685508012080079d0463d4805a07f0f8006208041590070dc807c1c97640062080050b020198801e6ba094000c471b8c0042080f83500062080460683dc002a081a371001a40802008022a3001d80801e09a15400880800611889df48042084a9bd000330809c080048102e24880020800cc7002ca4805203eeb0026008008710c527083405814900036c3e28c00ae080050901e7c8821808064210005a8804c080052712ae0080440802881002c08802e0800d3d0027b4802003fa84001e0800277011da08016278cf400380802abb0080148034084775500003c8032080d9250012e88018,
  0x80010108002e301f26d002608004a90071488018d982c8007808011c50087688042198d7c0096718928009a090cc630000248006080078d48d398800c3888900050099876d00001083c0080160700c7f082f8081dda700036080ce08005cb0c96f480820806f170015c08006c6b73c003c0806629019d1c80301f0074000c093b03b00000c806c60bf340026088208d0000a0804026ce200006c9b184001e0800e2f0038b8802c0804955002680801c3cf798001a08006cd0e0a948054966b3c001608008e9001bc080a80800d1f002d90804408000b308000c70287f9003408001a30800265011101000c036738009028567801a0095458004e05108c003008004c102af448064081d0b7000ec4817c021f340294d37b9c0126080254b001cd8800a08024b5008f6480903669fc00f6c6b2c80012081816d0015b4801a0800c77014120804c0805f990003a88026080ba7d0003c48058db75cc0030,
  0x803ae1007a78800c0800829004450804006411000180800e1d2d2340802a01f704003808021b500652c801c2365d4002a023af0000c24c288004410d6f0000a1580c4006c48c1a4002c081726300018480a202937800a61ca99401bc0bcbd4044007e97c006c08001d339e66c802808003a11b8064805a081f34b000ca880a40800bdd8f9d20809c080059500336880040800d0f32fb20804e080098503aa4c800608019db00c348806008008f501eeb8801a08046450010f480f00be0b4009a08730f1000030809e0840cc900007480128a9a30002a08048a10080ec80060585d0000a08002810285cc804a2130c80010080d1bd005058807a0894ffd00008c84da7e5e4002b002e860006203d2640028082918b0001d4809208008c30074c8801c399150001208001e708e22480cc34f5cc0012086160f00009080306a86f0003e1ec1040028,
  0x80067907bbdc80c808862400e2065fb8035407acd0032a26dd5c004865220c001808019791c14cc80681eb99c000a0806b7501732880080800c5b008728802847cef8005c0802b4b004ae080240840f6d000298802a0c06d4000a0801645023eb0806e08001f70800239050f8d007608070bb018f188020080bafd00093880760800c5f0ca68c8056080077341485080060802e25074b6c805a099a7000120ff79c00543fc6c4000a20f91000200822081000130802e080095f0bd18c8062153430016c08039bf0485b88156080d31500071482a208012530023188034080006d06ebe0802a080061101c914800c7b615c006009a2cc004a0a0ba000540805029000d58803408005570040b0801e02871c001401edfc002210294800260801763012ba48066059b10004602daa40080826ba4000c08055fd004f6482a608019b106226081b602c27c0156,
  0x72f6a8004206642c000203d730007e03179c00060c0b380012a47b14004861098400c6080127d0ac98880480808a5f001588804c080c4370003c0801216ac64006e08029a1001340807008002b319afa080d40573080052080078b00318c80140800dc7007f0c80066e1d6000280800167014910810e6b91e4002004fb1c034e55db1801bc08d9cf900002084b00878193000040800aaf5da4000640f4a0001a080e9d700064c803c08089cf0038e4804c080f1fd000a8c800e08246bf0011c0803a0800c31012654803c1d12ac002a08008bd1c848080540803b5f00475880060818f73000a74801204ac5800381203e8004611289c001a04b0e8009a02ae9400d20847e43000060802c0514e8000c08018d7077390801e1243e4001e08016c303de5880c40865b1f0000f0806e08003296d40d480f00803dab00085c801880545401cc,
  0x425280020224408001e0c0ea4004e1183f0001808099e50001a0804608002950089f48008042554001e0805c7d0010188018235af8001c0382e0007a0802fdb024124818008933df0000a480f608017d503c38084ea0a818cd00000c803c080d6c70002f4803008032f9000ce4802026396c00100816c4f00015c8054080c487002ff48008080009501e884805208008e927db78817c1209a0006c3d9d9800be083951d00012c801415a84c0016083f4c70004c88008028168001c024cf000b4167e080032080349100e3ec802e3b3e9800560811a23000334801e5786e000b80800c951791f080c833fa6000100805ebb002d00801e08034c9077754801e080005308003290e8b49007a0809a4b008ccc801e0800755008ed8803a0800e571d723482be28f81801e61f12bc00f0ad672402ca02fb0800da080051508008bd002f450016080025f08004eb006a3900020803e090004cc8046,
  0x8315410006fc8080080838f01062480ca080043f011c5881b2080d3870026b483b8037dac00fe1195a80046080388f0186cc8038361424007c08a6c7900006c81460800aed029a68800408c501d00003080081571c0005a1045f4000a08018c10725b880420801b2f0629ac80861b1dd8004e7095f4001c58a61c001a97d86000040804d290034988048080fcfb0001688036080e53f00084c801a212cf8005e081cc1300066c80cc30bab4001a0800679003da082400c12a0000c0803e6300045885080da1d8001e0807ced00030c80020804c3300324880421bab4c002e0820a010010f8803c043fe00006031a4c005c221a2c00783a92040016080004f06750080725faedc0072080a62500055880260872bc007c945f3c002401cdf4006865134c004010134c00c008000b50800233105c8500f008020ab012a5c807851a89c0012,
  0x802fab000d008022080050b0032c486205cd17c001e02f4400046080015d07c9d4800e5cf9c8001e0800f4d001fb480182a7ff40010c62bd4000624f900002ccc650800901c302800040307800026163c1c0072079ab0004e08d8a5b000044810c04536c004808001151a44d480260802275004c4080220800859002a0c8054080ea35003834806009177c02541f69f40126196fa003660802f7500935c812008625ff0000d4804c01d2bc003c080275306609c805c6e6234004e0801a7b004f70800a0896dbd000054800c0802221000a8c80683d42b4001c1b318c002a08006d9047ad8801462e1000004083d6010001f880487fd4d80002081f349000074801c064b54002a0801e170cb5c8800808000e9038018801208039ef058664802e0817f8001801bf18006608001a50c626480187f985400ce08013f30692808022,
  0x802b9702d1a0801008002cf7b96c0803e020eac006a0801c550026d0803e3a870c005208000c177f1308062d2295400a035352c0054080007f08001332198c5009ed05c9800062157c4003c080acbd00a444800a4889d000020800277048a1c802a08093950084c88006624e0c00700381e4007a0806b0f007028810c025800027808017a5002230802a0886f81000044822e2439a0030008000df28e1a0803608b0a6700001c800608000a301d5d88034076680000c08047a500073880061345d4004e080c37f0024c0802a01b2c40084037a4c002408004d50102e4801402cf84000c08001f7080026902b17500300a5554002e08000ad135960801808011594acd9081e0080028d0185d0801e08116450002048054080a0790023f4800206bc0800280802303005e68804e1ae5fc004804f884004e0803ebf0083d081684bb16000500804f630371c0803008003fd112e208030,
  0x80026b064b5080820809c2300768c801a08061870005d8802808007790033d8801468d2000082081173b0003cc818c0f97a400121326c00014080bc3b005ff88048024dd800900421880054110140003c0a7a52f000008804c043b9000140802f0b002498805a120bfc010c080025948e0ac801e0800593072300804208f04c0014189344008e08001b7034008801448af3000960bea3c02260830b4b000078815206793c0072087290012c0803b1b003e38806c0a6220005408005c9045b08801c08000bf2de400805c0d7768004c22ba5001ac0842a67000178804638b11c005c0802b69016f9480168364a8007eab9f54000208036cd000578805208019a3000bdc8048080413500044480120a3ad0000c08045110012788050080ecad003268802e08060f500030c806c05cfdc0252080033564b300840e4ff77c00a4080023302ded4801e,
  0x8001d308001df02e8f10008086a2000a00802e570006608002260ce40312b670380034086245f00003080200800955001f1080300e581000ca0474540054081b2ed001494809c84351c00a808005f303f1a480422211a8000e1fede4000a08001610264788014618e3000160802fb300a41c80080800c6d0167bc800a04794000f00801d35000ae080e4080062b0f81d8823c43ece0012a08d596b00003c8086080016771344080362635ac005e080e2d3000a68804e0822f370001a4802001bb2c012401f494004e043c6800f616631402ae0803a6701e6b0801e231a1c0006080227f000de8800c0667700042080b7cb008f548016080004708005c905898100540817d89000c78801e03c27c00603add2401340756140088695e5c003c0f22d400c20800a4941afb8835408023290d4e4081a80893d00060087e7670000f0804e08015c102c7fc8032,
  0x89c98300003c80861f0330004e14d5cc000a08001753082e080300801a5103e1c0800ea9fe7c001208714d1000080808404d458001202ff840096082e123000b48800c08000e901c5b0804c0290b8003601ee9400721708080146080148d001ab480640801307000fe480d20850c9b00003086440801c13001e08806a285da4001808d4e61000024802c4eb15c001e1bca3000280802d9d01cec08020080b47700068080400800049080013705880140680800425013c708060083cb6b000070802a905f74001c01cefc000c06ce94002c08003e501459c8022080266503ec708074080097117cdc880c60822fbb000af4804c01e48c00320800be1014cc0804c080188f009d68804208008ad03e724819405c354032a038638019e45c9c40042080018d6122d88010080069d0090d8800c050250000c0804ffd0260b8803098164800140803f4100931080240a9468004c,
  0x801723000f7080402d0db000320224540030ac745c0064295374006608005110031f88078149fe800bc0800ae70014f081e06b4c70040e01ff2400460860b8002c095050007808019cf018a00815c08001c94832a880b20800ad90333b4800607630800243446d0000808041f9000380800cc2d8c8005203c714003209dbe0003008000131db000c02a4ca1dc007e6c2ed000100f19b00006080089b71d0cc805408010f1001884805008067e5005224809a088b5130000a880180acab8009204e6ac000a93c360000c080134f00d0988002092074007008001eb0b78c480600801b23000bf48054080285d0c12248162238c38041c0813099000640801203e324003c46384c00100801faf0105b48078d343040284532a44002e0830ae700063080140808a4900a318801001f0680104080028103dea08082,
  0x80044f162dc880120803ffd0434f4806808077cf00424c805a0805e8b000f208006080024100dcb480220823a670005d0808a080046303ed0c803e080121f02780080180390500034080033700f52880204c8c0800e415c020039c0800653013fe88360080009d090b3881b00800257080047f0070a9002a05d04400340800ed1002f7c807808030290018cc801401f91c003008011150057ac802e080065501fc68800e080160f25dac4800a080006d335ef8802a82317c005408021b5001074800c0800fb30025bc8020a89bb4007008001196534cc80080c34b1b0000048010080020b93bea48036080bbed002f888014bb82500076d130940192080074b06dd4082c608022b700198480c00801369027a6480c408025310009248054099ac2d00000c800608000bf046938805c080006d18aac0802408012730f1a08806a1e86f4001842963c002a08000c5a226a0820019976000840616a800040800fe92e1b508048080008b2a7b008008,
  0x19da0c010808003013034748014082f92d00029c8022235fe0005608011a70086a48076227808000c080c69100513080081474a0000cb692280022052cbc001e06c9d8007e35a8ac00da029918009c0276e000040801e7108032880980804b4900128880f6161df403340fbff4006e08001370487888126071eac01983932140042080a98b00b398815a01df0400060403f8001e08687f700003c80022945f800060801a6b010934801e021010005e08037f7003984805c0f1fdc0040081d14003208016190014f88016c5e194001801a49c006c1c3974006ed2d748015a9451a400180b3eec06d8033d8c006241c510004c7d0fb80002073dd400581b1914000609065d1000048801808113db0002b8801a42cf1c003a02ac00001a0c043230000048022,
  0x1a28c0001a19864c00460bec80004408006a1004be8803c6b21800040080297501230081ec02851800ea2e376400020bd790002a6768ec00482aec24000a0800b5113f428815e0b47cc001e082b20005808008db4172d0802a080c857000534801a080ddcb0007a880640b6760014008000e508000f10be9610054027328025608010c1002b1481a604534000061ebc5c008a12b020001062790000320823135000a1c8030306764003008000ad07f90480947d23bc01a602726800e808002f9296b08800c2f808000060804ecd00279c801e080d69d00025880300800617009d3880560800167015754812640dea000fa0932835000024803e08022bd0007308054031f78006a555b04001e754ab80002080316d000cd4803a080002f080006d13d1c101800800773984b40806202854c017e080026b17bf8080a43900b8026e,
  0x800c41001b84800c083e77300003c80081f372400700805f2700210c804808021b30014ac807a080005308000ef06b2a100b208028df001e54800692c67000485f83e0003e03c644003408019b1001ca481d608003df041e9080f41c606803bc08c990005a12862400060837a090000508094076c38008c01a75001c22d8834002e023e5000560a0d959000014800a08000c5ad6d30c08c0a7cd8008a1d6b3c00040802b130382748006d1c5b000d408002e749b03880be03a4940050080366d0463ac809603c3200054081e3ef0011988010467b98002a03ec64002a1338900060687db0004808001b126f9a084100806b3900994080060803d9d001cdc804c12edfc00180800449626afc803209eab8008212ee8c008608021d70e7208815a080061f006fe4834808002dd02e14c8096849fd800140800493006320800c23d7780004,
  0x383034002c0cdcdc0048061e64002433f6bc018a08565790000d8804e083b6dd00015c803e0800943249e30804e080268102e4a4803a083d0070003c0839c08d6eef00001880c20805617000d4c8064080010d01e39c825208e405b00004880fc0802eeb0889e080420e00c400440801d871747dc8064237ad4001a080a64b000fe88102d43cfc000a08001190165008026082c6ed000c1c802a1a40200094080023b04acb88008083ee030001e8804c0813d0b000d50801a02f24c008e0e79c00014080a22f0077988006207c14007e080acf90001d0802808000bf20a0c081fa080874700337c834c0800161016fa48062080e257000530804c080dd35002478803208007510b587c802423fef400dc01f56c00067022b8039205587c000610493800643516f0000c080c8d5004728805a0256ec00507cf0dc000c0806a690007048012233c180010205578001e,
  0x20fe00028037dd00090080062f0b39d08036080085902d2ac807a16d6f000a8174f40011e0c9b7c01d60c461802f2080412100f05480d808057610020c4801a080288100395080300800823002c90805801ab80000e080538301108c8072085a781000080801ebc30140084080492b02c3e480821c1cb8001e0801da7002544802c106c0c000608003371538f8801608000bf077c94800208051230037a880b2093fea30000248020d5821c003a08001bb230250800202bedc007c7ce45c01fa02402001661373f400660809e5100037885d80801aab002558803678fbd4006c081ee77000f4480300827cf700049c803426df240024080cf0700048c800c08006fd0ee50c8018090f13b000054801202f628000208009f70104bc80540802f1105caac800c080172300ebdc81180834ecb0005dc80260800e1d005eb880180288380064140520008a127f8c0030,
  0x810aa50005f48032c54550001e0381dc005a100006d96c5e0804201e334027a084eb710000d880382230a800ae01ba4c021608001d300b83081ae0803c7100cda48002080b91d00037080520800313004e9c80d214f6580002084973300046c80b8045f3c001808001d300f024801208099490083408048b10e1000780e094000500801915005120804c01f5a8000e029c8c00602c415400220801d53023e688020080089b008cf8804e0800161680bfc811e080009d0a941084c80b1240004e03f3cc0032080007f08000b5206fc1000c47e828003a01cd04001208002f509aad0800e01e09400605cd2d400480819583000adc800a080042d086f1080200fcf1000a8080022d372800810c02fe0801c4080010104cea080041254d8001a08037f10090c4802808000c5062994803240e6b0000c08005db1b3b98806a0801cb50009e480504ba1fc0042,
  0x801639018afc804e080069d0748d880300804459001288800619aa2c005429b304004c080021d02fafc836e080045502f8d0803c02a088001e0801ad5078cdc80b402383c009c080315d01072481d84bed6c02240806b890004f4800608016970cb668802e080b9a700882c800e50000027d58e0c08a07fe640064b1b97c004801d55c0024a6485c00a8544c2c0038034504000a1b4008000807c20800304b9998000a08003d100846c80627d91100016080486b01836c801208000350800043071b2101d0080d4ab0003408286107d84000c488514004a966c38006c080d4dd0024b0800c0c2ac8006c09dfc000be0bd3b400440979353000014806408009c7001734829c0801223000d04817e2bb240003008007130064208006b22e94004208001cd2552108002080013d04f1cc80340c6f54002c92ef84002e02a6f0001e,
  0x801039002b84800a080e080014080909b0048d080940800115080044f025999000c080024b08ead0806c289668004a0805029001e5c801608001c1183c188062c3275c003c08020690021ec802e086ef5300006080a42f379800241011500010044490004a0d82e40034a9ade400801d14640018994e34002a08006850af3d080dc037c98000e082226b00016480180800f6700a634801c0800e21446a24803c054eac003c08008c3062124800208001a3023d808138334510001801cbe0006608004c705800c817e0800b1100c3188074080118101a530802e07938c00720801471002550863c0801f0d0169c8804e082fec3000a7480020800151019f4880240318d00016040a94007a081662b0000b0801c4a0ef8001e0f9834001e02eec00012080118d01764c8078080351d0091148014db5024000a08000712fe950801815da4000141148180012,
  0xf06380016080044f0137f480305cbb0c001829e7ac003c03a8e4007801afc4001e04a95800660801f99082224801e3b2aa0008c05d7d800be10bdec00060800649002d00804e081851b00104480b608073df00110880d607428c00180c7c740038027cc4001e08005c90037908046080421f04ee4c811c0803941009d0483e440dd0403060802195006908800408002b31c82d0800201a0bc0028960954002608007550a0930802e0805c4d0011648066080010f404b38800c081c1350001b08012081560500102c804a208888007e18388c000a39ab48003046fe48000201bdb4002a27845000c6080371b00790480b82826240134510d1c000a080daf5002028806008003fd02c4788006047a0c0024080074f0ab93c801e0800067080007fb7c349000c0800e7d016950800822c18001a20b68bc003608c4b610000308422,
  0x80690b00189880300808bf7000c68801c3b06a00072081d7550000fc802c0534dc000408003d70998648050293ad4000a0800745027108801208001b101737c8098083343900016c802a059080003c0807207000298804e01d804006408c4aa100005480d44d19140126080169f20cef086e2021534009801e1fc009c0801979026cec80040800061171654800c08002e3026d3c80180800101960cfc80027679b0005e08297b5000234802c027ba4006408006f70023c4800c080119b0cec34803e08015171d50c08048080c9b5000bf08012044a7c005a080161301bd88800a061d040006080594d00f28880a208023630006cc8002abc830002e088042f000024806822b164003a08108af0040b080800802c69000850811a08005030359e483ae08007f70045408168862370021001c6100028080831b00618080260800593004b2c801608118210009d880120800ec31e6654806022380c000e,
  0x89edd0000e080c98900198480520817c950004b0800c856fc800b42ce8f0002408e3473000048800647f484000eb1cf8000361b2014002e080f69b002bf880f20901efd00001480cc0804307033f6483e4080259d081d9480221742700054080017508007cd00c94900a20813f250001a482240804b1f00494c817405891c001803a3ac003c0800dcd00298480d20b081a7000008801c09bf70001e77a294001a080010f080038f01e5e10088047790000608023f9015324803003d71c001a0801c13001c3080400808b09003450802c08016e1001348801208029e302f134801608000fb0ebe78803008003cb00d81880867345640082080019916183880620801bc50015c480ee0801021021048808a083d33100011484b610bca80194080065b7e8cf080a008023d5013530808407d118017a07f734000608001dfb3af18803808007090f85488004249b100032080229f0007548054080195b1c4f148006,
  0x80236300b380800608178c90001e480529e65b000f008004fd006db081b08242b0000c25d928015802a2f800dc08000950a4c70800c119fb8000ebd1f9c00760820c4b00063080f208005cb00d18484f008028d5006804802a0801607069348802020d538001e0beaec003028927c00120a997b9000008803618709400520975a80024095880005a01cb9c0066082159b000c008032080178d0b30fc80421b38d8000408172750014d0804e084943900003c80500800ae7026cb48022034ef0003808bf8190000a0806608007cf002714801e0808d9b0006e8804c080266f00fa80803e01b47c021c6e60a400185dd96c005808003b3879ad4816a0827bb30000b88024084c68b000050805438f7b8004208002bd01be54823408041f300207481d405a3c400b2080098f053070806203be9400a2080003bcc93b880343e7fc0000c06bd48003c,
  0x807c3100516c815e0800373730c0081b6080008b0fdebc8162019b1000f00a6f10006a035034001e0800ac1627960800876b8f000460803d1b003dec800604ee88001a0828b5500008c8084080d01500020c80a004d934005c3bc3bc0154080143b001254809c0800c11024edc8036052cc8009e08001df0852bc802808680050000cc8008083d01900006480de0f2e60013624747c012e121e2800fa08019cf1c0d4c817c0fd97c000608005292bdae08016081654300039c805008009c70030dc800689b988004608009a307014c800c080c0ef002c4c80e609ee580168080317f0096c881cc421cb0008a08002930970ec80b6070210009408006a10050e88110081e413000898802a0800c2f004e14805a0800b1b0e3d208010cfff0000fc11bbd8003208001b764fd84810c100003ba7e014801a82eed8003664522c0016080014b03e9408012022b0c000e,
  0x22bf000180800b6f18a3e0800e08047c3000bec80f402274c00f608004c70091b0800616728c0044dbded4023a080577d006fc8802804264800b0047c0800be09c7ec0038080080f00778c801c65496c00d20818b27000150803c1974d800380807d8f0003c8800a0258cc0084020094000c3f8d84002a08029e3045300808a0815623000624807e335d3000560803a15037e348028099808f00000c804e088369b000048805c08083b10003a08036080e507002264800a08002bd00a86080d20872abb0000e4800208011052e1f0881240859a1300003081400800083782870804c66d24800500801c2b150808803608010e7001f84837c09c159d00000c800608006cd022e48802a052eb4001a08018d71e5980800a1709dc00362bda00002608c543d00008c801297229000be3ea0cc00840872cf700003c802693e8c000522ae34c00680bd33190000048148,
  0x80051103469480100800745223104803c080ac570053f4802408436490004ec80300800acf12b4e4802408002a501d0f48054080039700a7ac801e0800119173010804a080240b006d0480280805e270042fc81820800f17004b8880280801241020928816808078250078a883a2084c7290002dc800c08000e905f1cc809e299a1000423c14ec0006061760001e08005150157ac8048080317300920c80520809941001a1080fe08023090026e4804c24f8ac00440805999000cec815681a5580054080120d115480806a350814001208aac8004802dd380060080007108001196f7279001401a950001808015970e8160820408032350990e8800a080486d00092481340883a650000ac82280802c87028dd4827627c5e0002a0800b9b5df0f4800a080107317e518804e1564a4001808a8c85000084801870c6a4000208001391a5298800a0e345400a8080094d00206480560800ae7002938801c086ad0f000090802412e778000c,
  0x800175ab5bf880140801c4b001220804008004eb03c120803c9b99b803d84f0ae8015e01e34403880800a39001c7480620383d8008a449fa4002208400f700033080200803c2900557080300801733010f70801008059f30018f08042088f8ab000114800802393c004e080006d1c1060807c08018c1004068801e080ebb700659480320806d2700cc5880820850bb700009c80323bf7200022112ecc005c03418402f20cdd400012082d6250000cc800c080004f08002231ccb250060022434003c080046900371481220820cff000b68828e0ce32c03660800755012fa0802e7688c4000e546ce80018080157f0011488004093305b0000308056b7c74c0036150e98002a034874004c0800137c4f6bc802a7a248800124f9d7c000c39021c000c080a529000c9c8080a832b400840800b47001f3c812c08682f3000074820805d5c40006080555b0006188026,
  0x8011ef02886080c61a717403a44ea9c400e808040a300ba84807201fff802000800c6d31ea4880821263e400981acf24002a02a83000040807a7d000a388006080560b02c19c80aa080011904730880280e725800569900d4005a0806811000b68800408192110005d08090468ab000421b67ec0032d53698005a08c4c8700002c801008005770285b4800818885400840804c67000a3c801e08001a500c940803a080179f044db485360dd1200300267fa001b00834447000100801025c0e000060803383003a7480680800233080044f0101fd0034042aa4003e081427f002860800a0812ee70008dc800c080034700939c803819c51c00760817abf0009188042b9f55c001a083f2750000a0802808008058c3bb0800813ce80005e16c134001a08065ff002bf080064295bc00361d69f800420db67c001c080392f005d9c803033a374005a,
  0x1b0cf8000608002833a3c348040284c9400060586b0003c0495480030080b28b000318800e14fc0c000a59d0180048080175d002bf88042100001d08000ef1241ad006c01c344008c02d124002868fd84001a061880001208263cf00007c800a01e498002068acc80058346308000801ad380034080029302ad20802a0803fad00039c80060800eed049980803602ca6c0108099ee8100000c806e080062b005ba8819c080026952daf0817002f0b0000408003cb685de8803880a038005a08000c1080041b04d085004c0800883011424810408008290048d4800a0345f0008a4c431c014c03517c002408007c90069648030049eec00340823d9b0000b480120803a5b0026d080904113900038027440000c084788021608004a9040e4c8018080062f1406ec80340802bcd03df2c8032080046901fb80800a5553fc002a0986ff1000018803c,
  0x817299000270801408026ef0a36e881900801343102498801a080026b08002ef017af500181272ec001004b894004e0803d37000a088056642ab40024080022301539480782b42fc000a080753b00b07080a4080038f01e51882460800e2133e1f480300801b6b00160c8040080429d02c12480067d16f0001408003fb034798801008004e1036eb880120800c3100822c808a080dbaf003cf0801808087b3013e0083aa08020270e56ac838e0801ee303c7b08038080156700182080463ecdb4003c09d6f1d00000c805007b194000608002f59290b080420800ceb043184801e0800fa700e650803a080792b0016ec80181a4ccc006c04df94002649f4c80070087c29700007880362e2594006c0984fc002a08287a70003f0800626cd84000806397c002a080004f03d4008030080c7630004a0805205ace4002a50167800380842f5f0005488108d8e1f802b8111a8805160800b8d03604c8072,
  0xd5468000208009add5e4bc801008343bd0000b4806e0800dd500e038810808062270181b88028080bef9000d3880ce2bd84c002a1261580042247f3c00400886c0f0000248012080000d1339e08002080824300f824801605b0b0003c0c7c98004208004e100cabc80d208009ef001ef0815803a4e0023808005270050d0818203a67c003449481400363102d800bc1dba2001ae9e5134004e7960f800cc080a2d700051081080819fab0000c0800220a83c001e08016f7002800803c0806dc1001748801e08007d305f0b480224c819800440cb780000c41f278006008002d705d54880284fb708002c0800c5f0c110080e2084616f0001a482f6084a38d0002b080ac11b7280014904d90000412556800247e3d80005a08006f7181e9c811a0801c731178b8800c0800b5d10a88080320800dbd23064483345f0d9c00621669f00010,
  0x804a890008ac800e0982f7d0000108030019b50003002d190005808019b1043c2080549a91e8001e09467d300000c801a080ed3d0028e880540b6d20000c0817df1002a6880c60aa0ec01f608d3a6f000030801a08039bf0574cc8054cfd64c000a08002a1155a608008bb37b00124080844700a30880380f01180030080c65900585882ee080bb1f0001fc81f6080009da1883080a4080124101cb6880940843c0006008002390f5e80800e08d485b00005c800c0818d6900028c80b803e19c003c09ea3c003619ca88002a08005650800685003c0d001a08ea631000050805a159f1400ae080335b068a20803a02dc9c000c23d4d4004208005cb6abf308008080010f037e40809008000fb106be0802a020104004ec6e5f0003016927000dc08000950416b88278080364f000b0881902738e8021c080e6c5002c708026483fdc0018081e7150004048024046f6401ba,
  0x8011390333c08062080033b03a21c82ee65c8a00064080079f0950b8804408005ab34eb3080820801d4b05c6ac803008053fb03240c80840800043080006b06a4dd000eacd3f80004080082902c0408006b14704004e0962e80030081916b000618800c0847b55000120803214f06c00340801471003eac801a2af62002b608011ab00ab0c81dc1a88940190033c84000e08000830a57c0802e02637c0080023a9400040802fc3000c848012080a0d90009d88030080055704f5a8802438ca9000500800a670274f0801849dd400046080049313b7ec8114270b1c00360803a1300ba60802a08001b7080022d02a24d000e0811bf10019d08042080121d0111ac803c53438c000c066a6400242a90dc0108042d0400fa080007f04e6f083a45f937800463be7c4043e7e0900007208001f70369e480300800139080028100f5f50024080007f01c38c8020098307f000014805a08008db050780800a,
  0x8000e9012b5c8148080012508001f30106bd0026080af8b000688800a0e9c94002a0801e010025808032080177700206c801839a6c4000a09d9069000018800e019d2c008e0826e00030082e3270000c080b608023dd03657480400828e19000594824041e0ec03e6027ed8012c0fc3b000f627f20c000a08055fd0004508038610e400048080440b022630800c01cb580028080030511524880a8080389901ab388066080035f0416c4806205e198000c065c500054a3bcc8005219d214002c0805ced0002fc8004059bd4006877ad9c0006080035b04b248800a082f44700063c8002080159100c490802808003b913bd20802a08050930047dc80060800e5d011a00800c037758004e26f1cc0078727164033e4ec26001fe07d264011a01d0b000222d56340006020ee00012080139d0014c4802a180000d23df48c0080801511003218804c,
  0x8026d50008308036080387d05e544802a080035b03d630802208003550096e480422151d8002c0802287005770804608005db00965480f6acea680002359ee400340803a2b00611480562ceca00016080aa15000eac803e081171d002bd880c408045c7000870838408005991a29f8823ad097c40126767d18000810a0f80028094da450000188206080e87900044c805e514080000e08005cf010f94801e082808004003fc480020395428001e02e394003a080088300aae8805a080181d01d3c480060694080002080065b022f9c801811f86c009608023bf0009f88292d26d5c000208001e762ff50800608014bd0035fc800ca7abbc004e080be7f00019080700809517007e30807a0518b4007e70efe000f4080047f058e4880ae05c694023c0dc564004e04d5b8004008000c51577b88048080074b006f78802408001cd00a410800e3433c400a8,
  0x750d3400a2070c88001c021ea00036080222100171c804813290c004408662210000ac8024088893d00004c8192080118317ed50853a6fa7bc000a52afe8003c080b11f0003f080060800a1f00780c80304f710c0044080014b00d87c801608020ed14d87080b6022a5c00460800e5907d748802c2011c0003405c508000e02fe1c00120800c890056a8802408b989100007080b43106a8009a0802f6f04b71480840659c40092080159700f4d88064080aceb0003c08020276b000034081a3f3000b58809e080083f010774803a0802a8b0008e8802a08000e908001c900fbc5001402242c0010221c34000c0806efb003c3c805c03a49c003a080187f089c8880fc0424b0018808069f7002c00838a038f2c02460800d3d001d20800aa780d4008c06487400880805957007b9c801a2eba90000a17732400541739040024080919d000354806e,
  0x8001a30184c080820812e9f0006548008c2d6a4000608033470212e080541d6b4800160807d3f00a35c808a0800fbb00103880180907e8d000018822e0e07cc0020080cb090002148028080d88f000114808a02d2580198080564b00496884620800427b3766c8002080028707b470801e20a6040010679cd400420d7970001a08011a100bb94805804737c00020800d2d00f668806608c1c7900002c802e082e1ab0002a080c808002e703163080363f3cc4000a0801b4100ebb0805602bb04006608009a9027bc88054081c6a30001308036080377f02971c80340800ac1b90ba4803608005ab005df0800824b06001a208002b3006d7480a20806439002358849e08047c300be74801a0800a21335338807629ef5c007e0805f5d001bc080e4086294b00004881280d9448001e0800f0700119c800c01e10400280800b150ad8a4809607bf48000808002a5012f68804219ce64002404d9540030,
  0x2c1b5400d608015290185b880f801cb980058080004f380dd8815e086116900017c81202502f4023408007ed002d4c8262a02810003808038710075a0801008063c100a200801e3f75cc00ce080a309001ce8801e03f46c001608002c5016ec0803001f0e0001e080004308000b33c07bd00260871d8001008000e9036cd8801a063524001208008150023e08010a94640001e09ba08d00000c80063d0d880086d83374021a080ba2b00a638806202a10c053a080211302bd808016020904002082a51c000a080d5f5000300800208063e900cd848010c4f4dc001e080424301356080080800dd505513080160805f110022ec80840addfc002a16792802240804ded008a4080e20802615023e1481dc0c75bc013208001b710bb2080ea5b4414000408001e7054d7480660800e3b00c2888084080044502dab080080866a7f0000a080d0aa62800002080085d007724801e,
  0xbc898018c08001fd080027701aa91020608001f7682c94809c05c464002408066b90049fc803c1d540c000c91c96c00be080067f00c0d880c0080144510c6988032080158f002b7c8006086e7b3000028803a08001d302303482160802231017508809283a5b400fa08b841d0000308020080094d0cf670801c0800c730076c8800c0801f010db7e0804e080215b014d9c803608010910086e88008054da8004608000bf04806c80aa080188f0825c88018080013708001e703b0a9004247f19402100801b4100194c8066312fb8000a083bf090000b4815e080056506ba08803608002e73a50ec80180828f7900061480240892bcf00002c822c372f6c020a7dc2980120132108000808017630e084880a008045d9001cf880ba0804859001fbc801808003a90253a4802c0800e1d00127c8052023838006e2dcd7c000a0ffa0800d80828fb700007880781e5f28000808002f908009550052790006080680300236c801208003770063c88012,
  0x8098a70003e480387375cc001608006cd06bb20802008001f3013220808204296c00300800b4700585c800c08649c003e5cd5f800040802947017760810803a23000b40567d803cc080416501cad0803c0800d2b00505880261dfb24004808e725f00003480108f4b34000e08002572225c080060802d8900742c801608382db000048808c0801f97000bf0806c086a2850001b8803c0800335005aa080ea01c5f4006c080c9110037f48154100a1c001a2ad31800280800a31004c9880200203c8009408033c1000ae08188080293f009010826a0f304c00043af4dc006e08013d5001f48808801b138005c082f933000050803a080038f0a4a54802a080385f000e8880120802eb7005db480e6080026900e978801008005cf0079c8802c0814f57000da080400803cf100f4208048080bfd5000cf08080080035900cd7081660800761050604808444c2a4016a084ddc5000088804e083b28500005c8142,
  0x10e62c000c03565c000a04699800600801f9d003be8806806674800120802fed0227cc802a292a8000a6080021d080024b02ed7d00020515900046080452b018b648026080089b093758806608002230fe434803608322ed0008608036080041900e57c800401e7ec00ba0bc418000208180ef00268480280808d37001194800208003c72b2fe0800618e924001e080fa25005a588054082277b000d908010429ed000a408011a101dbb8804e080010d08001c904ee6d005a0548080016080914f00042c80300809da900146480e43818f40020080127d01744481e0075b0c02b604dc28000e0816da7000194802206c108003260f77c004e087b5e70000c8805401e7f000100800017080002f3f7231001401f88800de08026c900280c82c8048b6400783dc59c003202250800100d67b8005c083f7f10004d0802a08010e70fe00c804608004494d66d080064a874c0084,
  0x800133aa196c804e080030100dd1080300801763000c30802a068d3c0008080a2f700033481e008023090774ac834860ece403721494580084080d12d003b30802e1aeadc003c109e9c00124d9aa800605ffa18002c7ddec0005208000c727252cc03c044b7400180a73f400e0094a49f00002c80243f83bc001c0805f3b009dec800859700400121499800034120f4800aa282c4c005808042b5001efc806e048e780028312c780074080038f08003a900710100120809ef9000a84801008007270144e480060817cf3001fb0801a0803db500051480040368c4008a080a0c90020a08078021c30003e01d564004c080028d005c94803206f60800dc08002e3077c408066080249b01b72c80020809dc30011508190080ffa9000150817a08000a707a93485d0046014004e0800455004e60803c0f59280036080064125b90c803e1bdac00006,
  0xe9a4804d608023bf0a6dd48004142944001e0801a230027a8802a0800191080020b019e8500440800af3051c8c8048400fdc001002295c001808059f5006ec4803890d684001c0800c410129fc800c0824d910001a4801419425400de0802a5501cb0880600804b310003f88004083bf1d000060803e19309c002e0800cf1013d58800c024d50003002e950002008008f5006f7080480807a59001d00807e08015830021ac82ec3e057400020dfc28059a08010fd03d5d4805a0538c0004c020238002a1464e4004204aaf000860801e250071a480340874c3f0000e48026080050b036670801c080153d0045d8803c08005cf03eb20802a110e8c0038305bcc006a6f26e8000e08003ad175ed480b8088bb4003c0252cc00b602f618002e10bef4003008008e99a25648006144e100044ccf00800060801d4b01a6a4800ad91dd8007e,
  0x1c04000462f4294009003a17c000e11916800fa089be6700005482ae059ba801ce23f12c0216080410b008f6080dc0800199021df8803808002f901ea78801e080122905475480b80aba8c002c080269b02035480460d76e8000e019a24000a08003c70253388006084f9ff00018c800e0804fcf012a9080880257400192105c0c001e080026b014820806ec82d3c00160800377025ba8811408005fb16be70805c08169e10003e8806cc5c32001cc08007e100559883365a828c014426184c0026031d98000c033070003c08000890eb8688090182f980064080e125000750801a271a9c003a08008711bcca8801408004fd14be80801e1f9b74003070925c00528507400026082bf2100008c80540802c570085c481186337d40260080025900bf8c80060803e1d0062b0807863dfa0000a080139300e30480542a936c01b6,
  0x800251098c348294084d64b0002c480561288d8003408005c9108630801a07d0e40048080004303e83c8012084aea50001a8809a0803ae500bf34808c08ecb1900004c800c0824c7900038c801c080080f03e31c80e4082705900021c80da08005a70463f0800c11a7d8000c08006b90229a080582ff67000fc29f628003808007c9004328803401b8a0002a23c0ac000208aa0cb000068803c0841c15000110804e59c00c01420916c4d00003080680457a000b808002b30364b0821208032ed000afc821407581c0204da2884002c08072ef001f3c804038607c00244b3ef400322754580024080085f00b090801c080057700385880f208032290004c48058084e6df00024c804a079a500042229a9c007e12c0b0001004af10006c0800d7916bcd88032081ab010013b4800ac09300002a100000b080003bba8fc50020028d54002408014a110991c8052080020b36a38080e0,
  0x80061f002970807e076884000e0800e3b1958f8807e046934002e04e9c0006e080020b27854c80180804919006fdc8004080481300135c801203f9a80030080016f045e588018028f38001a4e1294008e0322f800300800959002a4880565d515c076008000670b3a6c819847d90c00bc0bdfb89000004800a0800955043fe0800c40b078001e088bc9700012c8054080002905ce8c80320801039000f4080180825b00018324ee0004e08000491e305c80660800eb1001a08800c0828f4f00056080245096c8000a080079f018c5480200b85075000004801608a123d0000a8804a27b90c0010722a0c004e3e39280006b55ef400360809e27000330800843e040001e0fda5c005a08001fd414bf0807808000a30dc1e080ee08005d5004b2480380218b400a62affa801349e2d60002e08289cd0003e48080b399d401b41e2c9401c8,
  0x819f9700127880380a4008003c08006a19c8c008006080016701d4d4801614a1f800140241600078027b30002e084273d00024c800c08013bb000fb4802c0679cc00100fb7840032038fe00058d5b4f0003e0401b4006c05a82400a657fe70047c080265301e178810055b25800388efce8004c0a4f10007808000bf014be0811a2ef4ac002603ec6000be1a5284016808738df00003c8026080fc61000338800a080059900cce4801e0bd0a80006080128f006f84801a080001fc26fc8802a1ce57400240818a3f0025fc809c1c388c0030080947b00050c80161b2a4800600792480062051cc4002a0611c003fc080014b3f67b884320801393000c4c807c0801f01005184802c3eacbc0016083145f0000a8800ed442ec00641027d4002a08001994582b080482363a00048085605d0000908030,
  0xb014801940800e4b001a20826e080059fbb0dc4801808000ef03ad64803617c4a800060803ca7012aa4800e080a387000340800c492d78001803d3b80048080042700b6a8803c1cc2d0007008000c10800257150c31001a08042230005a4800a0805a01000828804a08267e300085481b43685ec04be080009795ee50803a02ff1c001e080b31100096080720805e8b002b2c8006080030100c5d0806805f020004e043b740024081cfdf000434809a08330250000488038109928000cd2f1400022343314001e08001c108c04080380804417000410808a08025bd0049248024715b5c001008000610f9eac80440800f67066bb480a208085eb003778804e01c6f40082080b047000228803808005a714943880245bf3100040080143b0453908492084c38500006c84166cf02000c0080074f4289e0807e03b19400100800d851df1fc801a0869a510000508052080620901007480300808e730002948012,
  0x8077590002b08036080025100efcc80649e3c94007a1cb578001c7eaf50000204d01400180809a610095bc804c0817b4f00057c804e080094d00c4388080080083f033ce8808a080f5630008a4801008009eb904b3c801e0551580024080328d0437108066065484004202d90000200802aeb0035c080280800be100d89084042b0dd803061a74fc00ca1ed5a8002408001070a66808066080005308001f3070c5d0050080159100674c800a080010f07fb008012061f4400180806caf001e9c806eb41cd000d201c18c00b2080035f10aa4880740220a000240807967006b48801e081c42700119c803a82285800443a76e0003004540000a608021c101326c8042080422f000690803c0818125000168800c26fa60024232c1ac0052080094353d76880062872d40014c0124400a62d1ea80042080178d002724802c080017f009c7480a66d5ab000e4,
  0x8016eb05350c80280853b7300012c8050080102b0047cc8082341bb0002c0800dc7001498804008016e1002448800e01f5bc004e0813bdf000460800c0858285000298801c080048101fef0800808006d913a5c0807e99061c0186135f98015008024f5014b1885e0083e6950002e8800eb92114001602a7b0003608088ed0020dc800e0828b010002388090d13b28001c0804603022a10800c08002770234a8801a0800e210c9dcc80161f06f800087597d800180b40b8000608003551bc07c8040080929900771c801a0817311001af8800c08005031a1260801c08012df0a8ee8807808003df004ea8803e080166d0010cc805809043ad000054803c2b38cc003ea79b5800160800aa93df59c80ce038a100004545d48001e080233502ed64805a0cdc9806fe0b9aac001208014d5036e48801c08009fd43dc4080920800373926d7480360803079039a9080b8108fc0001ab918fc001e,
  0x7ac90001c08027370e6c88800208311b30007548006361118007cb0f670001808075d901abe0815e080206501b9c4824a080159b002430803808550030000a0803607a63c003c080d2a70033bc81e6081b9fb0005f081180ac080009602be6c0020081b4190000d4802e080112707f458801a083e41f000544803a08001190185d0800210849c007cc39a2c001e158b38002a07955400a2080019906bdc0801408007d341de98801260737c002a01b3e0006c15b2880058080116912d0c8843e0c134403069bf0d00084080b8bd000708802602bc4c0042080009708002650aab2900100801ac90957188054435090000608000651f7dcc801e0811f6f0007f8802c0804459002ed08018062ae0009008006c5323b00801e1f51ac0066d67a280042080013309a6b480c0080820700d5bc800c028e9400460801dc50258908006080012500cc2480360803e2f001848801a,
  0x800445077da081f008000130800029c04bc100b0081aa730006e080040800a970026888014080078b0923f0801079a6d000140d5f9800a0080017f0c0648806e08000bf014adc802a080008b45b4f8800a0803637018324803c082589d000f6c801a3eb588004c371ca000060409d4000e04be98005a051154007e8ed1b8001208229c1000a948046048948003246907c0064080013900e33482ea03b6a80364158250024c080e609003048802633d76c00be1444b000020803c1701903c80120800f4d0879e880b806c3780026081956b00008c80044d25cc0042080024b43440080266e17b4006a5200e000081c861000480801ec70016c08004080e66f006be88086080575f00e35c802408008410f4d8c802a08000c7014f508028080158300a140801434bef800048c6430002c083d073000098807845e878007e08053ab002e948012857738000c,
  0x802485000d20823008001d31a2e808012083c8b700038c8078080644300027480241ae1d4005803b79c00262ae4c800040800ed500bca0809208099cb0020e4815c0800e1720a9648060080015d1e289480d0080187f001a3480f2080326f000700808a44b4bc001003ec64003e080157d0019f0800408002830157c88018081e697000108802a080100301307480360801e13015f488134260e7000e80800989005d60814408f1a804523f8da4001008001f308003df01cee50002ac1470002a2016dc001e122fc0007c08003ad00f1f8800208030cb014c6c803411e8fc00481256ac00323b7b9800369f4a5400640800355a3119c8002a0ab90003a080077300aa9480b60800b29002f3080280800241151f8080aa04a36c001230e9c800281349e8005001d6f8000608017cb023f0c8082080040f04711881e607658400ea0802ce102e5a883840704a000e0,
  0x800dff0016bc8014081186d0001f4801e041258000a04b474001e3450a8000e03d034002e020df00002080116f001db4800c3a009c00240827d4f00017c8018080155f00100c816c080b9f90007ec809812415c001e03c4d8002a0803607000dc4801201c8e0021c34f9b80064a4c2200020692f20001008000df20e140802a08005d503ddc4809e08030370011508072082594005216f39802fc080071f01399080d8031b80001e074c1400400800101019e0c8098080285d068e0c80400808189000dbc8024080009707029c803c082c2df00021c800e23f0f8006c08028c1004c6080f008000c7022580802e080076103423c8006080763d002208801e0829e79000864805448a3bc0068083329b00010c80f60a1bd8023217dc0c003608016971e1218807e20d5dc0078233214006c058cd4002c27ec9c00be08036110051308198,
  0x418bf8005459f300009c74564801606a9a28000c083561b0003308014353bb80084054a4000120800061080008920846d003a0800301040128804e080009d0800683027cb5000649c08000900802da102e260806e0f617c007c08011270152948002080146b0053788024080006d080023b0b914100b89cb730036e08000ad0820cc81602de7840198100001308001252a8e1500026661000108080eccf000850802a1377ac009a080317f0176b8803608003cb01df94800228afc8000409b7f000720800751017814800c08001010131dc8002080c4cf000670802e080955f00dd1c8056cedc9801500405880070d8b59800d408121d50001c08036502f3c00040c45e400440808bdb0003d4803c202b1400520ea1f803120800a130036e4821c08043ed0059ac80ba08833230000488044bdc55000100804d0f02efb08048080115f055e60800e0800dcd00640480a808199f30003f4810c,
  0x8000a301b46c80fa081f4770004988026080290307286c805a0801525000de8830c6b48b001601f98f0001408355e7000088806a0804d810019ec808c4ec1dc00040836a4f000084809c55b15c0252078c78010e0802275000e3480200800455003f048024085082100008c80460803c5b030318800e02c35400100c46bc00cc09384bb00000c806804bea400d608011d7143f58803008002950f4c68803008001bbb20ff8800c0b25c00002081ed6300063480300800959109c948064080080500a1f4818808000d3d8fed4805208008a500252081ac06662800060894c40024c07ce4004c06e76c000e0200000006080170f04ed5481080802479001c5483ba082768300029081b00c84b0003406c94800126aea8c002a08006ad608910803e080658f0075c4807c0800fa10fbb74800c21717c0066080074537cea8804218b6c4005492b46400600800551003eac8122,
  0x1181880018029ad800420800e5d002cac80363a30c8002a0802881004f74807a26b5d000a699918c03f80b266401860804067001a3881fed11afc001c080d483001bb4804e0a77d8001e08001b71022dc803e08016ed14ab0080b4080115f004778800acd2eac000c0801cb504bbdc800e08014592bd530800c080045500813880662a3ac4001c0800ae70022ec8050080161300f80c80b20800823002310800608070ed00764480181039bc003e143ea800360801ecb00289c80b8080007f0afaac80e008005e7242fec812a080f1370004388228080210d0110e88398080085f039f68801c0ef0100002027c7400520800b1b010a5880e65f9b6c0040080061f080083f0039b5003c08015830011ac802a080052fb60df0800c080090701e7988050080a4ed00cea8801c3463e000f80a1cc37000010801601b2c4004a0837f5d0001308006080327700067c80180991fc000a0805aa3002be08062,
  0x89d2c006478309c000608006a31e26408008080d9430026f0802e0b26a40078340944002a43fcb000e40837009000048800c08000530af230800e080993d00124480102c955c00080f543400c4080017f009f3c804e06cb40000606e2d400387e272c0022081da95000180805c054e48000a0800119165ef4819a0800ac104c18083961011c4001008001fd1197e48078303a5c00060800869069168804a0800f53002b2480040e060400020fc328004005afd80054080795700d050801e3174e4003e02c12801fe0801b911431ec800a0bb698004e143e14001e032c10000c026c2800aa080033705b93c817a1c0810003633b55400120800e9b0f51e08084022a980048b576a80094080038f5656e0802a087c91900011480420552a800969fa34400120800185088728801801e4680048,
  0xc246800280802653014088807e0800a1300326480680801cf318a57c800432ba64002061b91c00580802a6501f704801a080566b00fa7080041d96b8000e0801139001c64804e080062f0081b08004ca18c8001808edd85000018803c1f242001aa08037d5007a04860e7513f0003a029454008031a43400d20805cd7001478804e080357d00d87480660808c89000eb0801c0694f800560800d2d014c3c802e0806989003cf08012b8029c0038080026b029b8480e408228290000f480160801039012b28801a080059500b02c80046672b4001208000fb26335880020800af39ce51c8022056e80000608691150000cc8036304758003603759c00440800f591fb36480a2024dd00024056b180010854e98009e08006c58a24ac8078080cbdd00190c80280815a4b000174800628dd600036080567100177c829c080016f1a3f24854008009fd00313c80304e11840024,
  0x80240b00551c80120ece48003402fb80009c03829800320802441000dfc80460802fed007c38803c08000f118a1a080081408900042081ab43001b748148b3d534057607a85000140800e3b001018805a0806179010694801629d4f800206ef408014402390001da0801e2f008ddc801c0803c010204cc80261849b80018080a53b000b38800a0803e870071c48002080fef5003f80802408fda9f000028803c2623c0005e03d38c003c080357b03621c80240dcbcc00540ac914008c20e7b4057c022f3c0036a55da000460806bdb00a1348044080c211007094803409891c0006080003d080013d05cda900060801a110fe82c806012366c008c862acc005208004cd01c770801e082a6d100006c802406e7cc0014080024b78e3b480ac02342400120330d8001e080058f14118c801a0ab33f3000008805808001fd009cd8800c08000f1b67990808c,
  0x119a58015c080244d011ce0827c0800827580be8802a97f41400d62ccaa8007e28e81c0012220d2800a40800281c9e800803a05fc1c002a912f4800482017380014c10780003a80f52c00020804bb500c278801c4ab1d000980883bf1000020810008009070dd220804408003c702dc9881503210c80022a8eba4005c066ea4003408018350e2ca480202db03c000608015d7000fc880f408003fb021420801e1fb38406f8084025500005c80340800dc90034448018080055100ae84805408005bf02877c803c086dca300006c803c0800b6f00422480180274ec001a08047350115608052b6097c001408ae44002aa17a000010080015d019f2080ae2a66cc001e081452b00073880564a549c00700800aab01e21c800e0885a0001808046b1007970809a08038e106770480480800bb93820ec800e08000ad03bb1080342c5f38000e,
  0x229f00010080010f080029505ded10014a9dfa800b408017770a46008030080210d081e608048080014b01397080820802eb7000564800c080296f0bb61480420811b15003c3080020232940030083d7ef00025c800ccb64ac00120808b07002230801803ee60002a376c94006421ef040018023bec01380812d0d00012c8002303f20004e08031ff057cec8012080122b004120806008adf2900002080ba0817d71000244821a8e87c8008c0801aad161920809c080007108000b302d05900ea06798401f80674a400a007d5ec00f6092e8e5000018802405427000dabdc3bc00d0081027d004434801e0805f33000960802a40809c003013d184002a0811a79000d38800208078770010348018ab460c00a6080648d0036788060b2180801b20806ae10024448010037104000208070c7001f70809c080c12b000128805a080017b00f01c801e1c710800be03f84c010a,
  0x80058152424c805a768e480024080006525bb208010d2e4c0003617f1b4003c0824e090008f4804e080022d940ec0803e0eec9c003a081251d000b7080420821c0b000fe480de864cf0003c307848006201be6c000a08002930101408090608760006cb66e08000e35bbc4004208003351cbc6880340819e2f000240826c0802ba9004468842a74c0f400ae09c6685000018818808008a50187488036080085100cd548018d38b4400a8bdf4fc002a278608000c0805a010002f0806a080931f002724806811c2dc004c080c51d0022ec807a0807f630003a080661157b4004609b5f800420c8ba4002ab9d210000c01a058007808001cd031db880260800f4d00269c808e08000e302dc00803c1304880102a7988c00e66aad2800dc03720004ce41a23401f2080c9df00168080140802f6f043378800c08006850048408048,
  0x804bf10009b4833e080050300fa908036086e0c90000d480600808e7500ad44804e4e5d0800100394f8000c06a1d0002c0297f8001005e8a80026022dcc0088059fac001a08002ef086c6880fc10000c51a88b080100803b2d06a4d0804a080064d06fba48058080026b0c1e6c82120800dab01e5788022087e71f00002480722105a0007a0801faf0375dc804808003b9025f5480765e6410005a113fdc004a080008b0571d882ee080276b002fcc817203b38800c88859f80040ccf228000c2da500002032044000162d9324008a083499300048080480800259119490801e08022670041348008080d643006634800a42765000bc0ae8a800fc23cfe000122f7bb400168e269000420800d8d00840c804227cbe800aa0551b400102860a40078036a74004a01e770013e11278403780817a530028b482c4,
  0x80160900135c8312080006d037b0080200802ec1001cc08030081230b0003e080106588c0003809385000223e220c007404e05c002a0804ccd0276d080120800337006cd4801e0815511000190801807cfc001200800125080020b026d81006c047f6800a208104290018348010631d640024086498700006c8042080013701c458802c31616000280800301016ef08062083985100005c803402a21c001401e1ac0184672684006ec8cb7800d0069bb8065c0813c870001c080b808000df013b3080246b12b800180800af3895ab88044080010d00f55080fc11cb58003408002512fd6f0801a0d14ac007887c7c4000415c954004e080061114fad880420800ddb14ea0480060821a630001c8805446fef0004a23f9e4004e400c40004e0594940066080085f0647f8801c08005cf36e6a0810a0807e55001024803a4d4d98017c06da2002aa,
  0x8008f54b6d1c8028736a34004a66bb00018c08027c1000b788060308b5801740803217050fc080104009e0000c0aa1180018619488000e4a69b4006a08025270140e88042c774b40018080125f0b271c8008080122b0c4754803001fdec000a08021b50a16d0803608009fd00584480420fec4005c0080010701f940800608b5a4000a08181510007e080500bf78000160800a57021ad48048080bfad00150c800c9f27cc001e0a4fd000380800dc900b900808208025cd0051cc80300800e8700bc4c802c0803fe90017b4800aac47f000c8080b8190003e080240241d8001e0800397b3ab5c802e08197830000c0801e06b7fc0062167540006c080260f009d58803cb5b3500046080535d00bd9c8126080060d2948888054080863f0007b080ae0800f7f021f548002080019904d690800a08432d900033c80863f5bf0000c0557f8033408002b30118508066,
  0x804639005174801608072c7005c28808607c874002401e23c00640800af325719c801a0221c8009008006fb2f6758801e08063b30023ec801c0800301122a248014080127d0233b4805a0800bb715a708806c08021fb0008c080360ccd74d000004803a08003a9019c2080c80800abd0025f08070086a049000090802c02f5b8009008033cb0007e882ee080092f0fc7b48052080179f0095b8800801b6080006073a9c0048080beb500265c800a08000970af578826c1b95e003dc0283f800de10a69400140802ab90ab824800414870400262e86b000280af0e0000218a67c003a2bb28800140b2580009c36a6d8001608004a93627fc800808029d700393480060800cc70013008028c32130002c0801a7b00104880160806fd3004d1c800c0808fc900222c80b43d49ac003e0800e3b00397080b208b97400e608043a500d30083ac0808f53004b48807e0801d4100831c8164,
  0x80102b054b94806008b5a5300009c800608089090002d0805008026c9000730800a08001510a4ed4808613c210005409c2f6d000008802208055390009fc803208590930000408064080049d013c98806e082a01100091c8024080a7d700028c82ee080239500e3c8826208f694d000024802a08082d50001e0800c08921a70000488026080bc83002d648090082b37b00068c80181b2834007c0fb394001a0802287053a8081aa02e9fc00245e77d400480598040078080a7ab00098c80be08000590b46d8801208005d509cb94800c09588c0008a1084c000a0ad2c80050053818003a01c80c004208009231a75d0801808042d3011040809611168400ae1b9e58051c1f0e00021008012230532e0800c080023b08003d100a399000808032c90005f8800c080017f0b6120803408017b30ce2f8809203c4040004080005908003fd046f45003e068450002408006cd0800821002c3900461b7434001408a87cf0000648048,
  0x2fa20c001033a0a4002a0800af10107b8803c08036af0162308218033520045008d928900004082aa0824adf0004448018265104000e5524a0006408001bb0adbc88044605ef00016080002b080002f17c5ed00a2034b6000140216e8006c0800035080011b52916100700811ff9002a0080381209d0002808003b9080062f006541004e84dc5c0006081a3bd000228800e5240e400a2080057704ff8880be0800dfd06f0cc81d00802f4100ea0481bc0a4da400a208037f7000fa0849208002572f6d2c801c08005db86885480480817b310000b48036035c58005609135150000148034080110b077334800602c86800060807cf7000954804a199ec8002228a01c000c156c84001a035c78000a0f4bb4001e082ba6f000348802605780c002a08439030002a88076080015d080016f08b17d00320806689012a58802a101a44001208000657a0200805e0af55400624dbe8000b2,
  0x35c18023e068cdc002c03bf6c03580801ba7004a04803c0881fdf000144803208001eb0bbe08800643969c005a03012800460810993000f9c803c0801d1b002484803c0800eef33b34c80c60802a01001f20800c0b9178006c080dd39001530801a0505cc004202ff980004080080f01701080860801c8d000cc48094080005308001eb05ca6d0086080ae9b00b0508096080074f01867c8094673dac001a05b3780072a56f8c0042080009d08004cd0315410034758a78000e7a87b40120080d03300322c81140800d3d097c048118080eb6f00059483bc1f9fe4012c01c85c0022080015b2b0bf0802c170a68004c0541e00006080417b001c4480083f1a0c003a1fbf300008080107b026e00803c08001bb045bf8807068b3980018155aa8018608002bd0069cc802427020400200bc164001e04d8480030c0258800580802849007ea880ce,
  0xc1b948008408000e9080035b03765100300e2590006c080035f005b3880482c7978002c94cb700088303180000c0d7e98002a083dc150000e48078080770500053480964446a8001a080694701769c802808001f3030d2c803c080074f14463c8020b1653c002e04e7e0000e9a29a4000a0800a8b293910800617f154000608038c90127388026080abbb00326c80340807079000ffc80ce06b3c80166080275501770c8020086ab4f000064803a080c3ef00055880de080130d003804800c08ad7ad00006c802008006a10602b481120801c4501bcf083ec0805aa30169a8803c08005ab28b8c0816008000d308001150eb80100420807e67000c6c80624afe78000c089138b0000a0821008006cd06a480814e080708d009834801ac411b000160414240002080014b010a80801c0283980054081ca7d000ae080142cce580064080c0f10025b080b0080041b069af0805e03885c0086085134f0000588060,
  0x8005a7002e5c80a8071d3c002608000ad08002dd01c5210004146b68006e0eb5f40028204b4c000e080040f01b3d08028080101f1cc5c08068080060d00a5b08058a053c00002081326700013c8052b8b0180090699cd8002c08153d1001460803c5285f8019c08002c5106a10815c089f9e5000048828a080139f002aac81789626dc03060800a9300268880302e7ef80008080333501508880363a4a8c009408003c747681480020805e6900dbe08030077ec0008a55d1040010080431f012744802418e3f40002040340000c04a90800583772c8000c0800d010017a0806e08002ef00af0c801e08024bb001d1880309f239800d8080074f00e4b88312758114007608000c10278e880202dea080058080014b080029305c929000c08011c30034e080724dddec00140801ecb00162480ac0804831006cfc80fe01d4400054082d191000058842689e07c000a,
  0x823b2d00011081980a3a00009c1d8958001608003b9b475e4802a91bb880006080181319875c80367f737000ba0931bc00025331f8005204b2f400aa02236001d40802345000898838e08017b300657c804e08000710e8b008036852f54008015aedc00940800e95074f4c8054080079d0079bc802a0800a39010fb0800e08d2b2900001c800c02d97400580827f4008608037f300f580801e0801cf305dd24804e0814111002008804e038efc003608089950006a08030080007f08001af056cc100163c1ddc002a0762c000120848889000354802a285be8002c0819df30009d08034b7fe5800448f3f000070080003d080050b0cf121024213ad34042404d244027834a04400220800b7b01476080080801d1b0afd90801e9c00ec00100708fc00240e949c000e0800869004450801604b30c0044080a1b7000184800609abb0000a,
  0x800fad0016808026046544002a0696e00036080127904f514800608d21e1000028805239e93400320800b030027a080c608004d5004f4c819808069c1002d1c8010080187d04983c809c0802333004ac4801405e04c0094022af402ca01fe480006021c0c00920800d85001238827c2fe040001e138f4400305dd2c40106080000d887778c06208213f10000c4801e02a838004208278c002e08004b10054d88036080061f3a9d7c809e03daf0001608004fd00402c801e0d10e80026080010d01300c8042080161500e8b8802809a5a80002080051500f4c4805208000830344a0815632fae400420800779065e5080b619bd3402ce080334106da88807267a2d402cc080019900bdc4802815642c000e0800a9300a84080ba0801c3d04d38c803a0491b800140807d330017b0800a0678e400600a3d1c00bc3fd2940084080017508001850e3d7d0096,
  0x800af10709ac804608043cf008c88800c5904c0008c1633e8001e0344a4005a0801c450f2eb881d4080026b05ff908040080570b002d308006052c2c00780fdcbc002a08002f5586740805424c558008c080010100e20080ee080009d08000ad06bd250164c69fec033608000ef013ab080180803d430013c08028080049352a19080ea01ebac002c04bf1c00be6b620800080845a9f00011880222eab74001a080090500adc0801808110c500467080100803d8500f0f08020792770005a084216d00005c80104433dc007e08010210142e080301a4480015c081662b00043884f809c8bed00001880240800c9d0029d081288d83c00036080022305fa0480542ebd34007e082248700067080162c066400181ae11c003608055fd01b7f88020081a957000938800408005110f94e0801a08001190272cc801c080d343004d4c803e08007eb010838801e41aba4000c080226300395c80b2,
  0x4c34e002b8082d2ed00031080645ff148001e080687100ad04801802244c001ea776c0004408075f5002f08805a08006fd006b6c801c08010c10029348060080add100912c801e0800053080007131f591001222658400660810e49003c6080c209c74c00280803fe90054e480024f0178001cb19b10000c06f2e800800805b19001e8880363a058c000a0800259021ca8802608203db0001cc801c080011b67ff7480480803821002bd4801e08106430004388008080d531000508804801e2f800f0019f78004608001f30071ac80140809991002d8c80b8167d54035c333c64004e08043c700a9d0804627b754002a0802f4d002af08038089e1a90000a0801e080007112de8c801c46eb7c002a0801b410009d8800c045b40002a0808f71002e8c803008003d70140f4804e08014a104bc30802a080075100a0d4807808008591ba974806e0801fe70b6ab080106e42d000ba08018fd08739c802c,
  0x80092304c9dc80640e39f4006e080078b003958801c08007db0075f080a208032ed000b04800201e8d8005a1e5e6c00602392fc000c065f54001c750384002a08029c30020d0802a08011d7001944806608019ab00147080aa080130d239a34800a100001f080007119b70900381016480078080028d00c0f880168b73dc002a0976657000018802408001cd00d7a08008326cb00088080025f67b900804a32270c066c080983b00412481fe021bf80006080094d02b894809a0801505001968801466f650008a02c894001e0804a390006e0803408006fd00a3c8802a08020fb000f548024080b43d001194801808006b900cec480540800e1d0018548072067e6000240800fa70020b8800208b7aab00008c80f0255c7400180812e4100113c80100803ee70004ec800e1502680028451a5800d8080059f099e58800c080e9b9003b7080620f114400642cc25c02f04a0cfc02b2,
  0xfab840068094aef3000034800c180000708000959c3b15012c080420500d444800a0800a57012e58805c08003f5016a008058080002908001f31eaf5100500802c87008930805408003df63a468801c8e47f0000609dd7c000e02aa280034080238f0999c0800e08004b1005b34807e0800b110bcde8809a0818235002394804a043ca00100081bbef0004208368081ad49000410803c08006bb702c68800a64cfbc00780486840174086d92100006c8186080266900f720802a0c684c001e0271b000240800b1b0027d8813a1cbfa40010080087105a21c80961eaa2800124612ec002ccd2c34001e0802c9300f95080064f9fcc003c085a9eb000214800c0f0b2c0028080009d3c8994800e081738300030880540801357017620803409cf18009e0322ac00100800b2d093aec8006080040f00cf308140080141b033310802a08028bd0025c480de08289730001c084960800eef009bf481b208013eb0559f08012,
  0x80047f428d0080601b6cc00002080011b35069c804608027a700b8b08008080016f08004a30282a100220803c290003b480120814bf300052880b4080833f00cb7080540713e801080800043080077304ad49048c08010b10222008026080023b02bbec8382384810000c08002cf066cd8800e0800bb900b42c80580800241047cc480200b81540042080172703afe8801246f1bc001e08012af0188d880ae7ee624001c08000a301aa54800e080da71002a9880240838bbd000050801884bf80004e02f4d400340800be91257fc80444814b40006082a52d000ae88016163d34000c0aa4fc0012056b8000200806c670137c0802a0888d35000094801808022e50d8674800419302c015e08004ff0259e8801c080020900744080d2080038b009b6481ce0806b95006a808468080927d009330801408000e5020c388012d8a12c0028080139f0749c4806e0dfe6800d8671548000a08013d9009edc807208006f7aceff08042,
  0x803c17003184801217eff00058b66ac00026081f1dd00034c80960807079008bb88036080046321188c80840801b59000d5480541db63401ea079c0801dc080143b20b7e0805a080060705e25c802e16035000200c7bd0003a08001e7047f7c801e08008f507a3a080183a3c50002cd02bf8000c081037f000a00803005b960002a1415a4004007cee401021b95880042080fc290001bc804a3293b0013808001e70084408022080b041000684806e0da920000408001330b5fc8808008098b900039880b20800815024024803e24b64805620a36a400f208079a3000f50803c027358003a062d9c004a08034f1000790801608007370112d480063e55a8002c2432800030080c401003be0800c681d5800e408061e1000340802408024290010d880100f61c800180323b80002080bbcf0078dc801c080283d00a854800601ab200030,
  0x8b433d0000b48086122b30004c082c497000078864808060cd00d7b8807402bea000060ca9f40018021434000a0800abda3527080240800923b1b0e88008297c88000a042924002c05888c00100801b55000ad4800e033df0004c08004e1312378801a0815e9900041c804c10a34c00aa01a108000401e39000a807b00001460809f9500bf448162136f300006083763700038c80160800043054768804ea737b400420800061138a98801208027170509f4800c4cb564001e0800977217f20846e60f87c01aa0800af306159080120aee94005608021dd00a76080ea08062e900023c802e24069000020800b6f00754480180800a9f185b24809c08046d30044d4806c0613cc0052093eb8001850a9480168080151f005328800e68d2cc002e08a09910000308006054dbc003c08006650bf7fc804408017e90092e4801e08356e90001e880ba,
  0x569a800120800b5702923c80580800049644d6c8044087b0af000074804c74c94c0024da3964001459365c001c082e37f00087c803e0800577011300805a17e2c4007203b108060c2f9a10002e03368403c2085fb85000050800c08003730118d88016080069d1dbb24800611fb20003010000712c2440801e08026590005c4800203a480000401eaf800140826ecd0000b0808808007b501a040800c08377510002e88030080049d0297488008080035b08008cb004e69005a3ad17c00640a086c002a080047f00e088800e0805e2b00029c80601c01ec001c0a4301900000c8018097056700000c802a08016bd0253b080b449cf38001e09b72eb00000c805408064f1005b14801a0801933000e50804e04e874000608060e90003388022080353b000ffc8042090a2000060b885400421b9bd0023a03843c00720832549000048800630b40c003e0f04f0003a,
  0x75d74003c7c11fc002a0bb848005608237c5000104802a04766800e2a7f67c0408080013300cc24804e080387105a91880560c152d9000004801225d498004ebe549c0046080a9b1006630802ca4aa78000603f3a4002a0805b49000298802e0806f7d0107dc81a00849df300003481eacbb818007820fa18001a64715c00180800ed500835c8028ad0e8c00602c7c0c00269757b800242285f00046080599f018384802c0807b190042ac80285194d4004201e9a80008022c8800300cd2f8000a09ea8400080311a400d8816e140042080042d52a030823808003370066c0823602b2ac009408003290800427005a6d005008000ad080020b0251550330201ca40154080038f080055d005c3500180c819c00080800335083234808e02b75800b09bd5a800180800a3194ddc88058080006506790880360800cb90187bc8032,
  0x80c1e7001010802ad3e4b400100828c4b00030c80440f6cec001e08002b3006b788114080008308000a307a331005a25663c00300bf41c001022a0f4000226ecd8000a08002a5009dbc801202aa20003c0801517004ab8800c0ac8f0002c113cc8014e08013ed00480c82820801127002058802a0804c8d00dc74804214c2800180158580038a4ef3840054080166f0e7ec4800c04134c00080b50ac00580800abd51a644801408008f50abb6c80ea0800e7d0077908012c15ba4003c08164750000a4801c08002d70717b480203320ec005a19f7180042083235d0002ec803c9c79ac00820801f010025c880180809ab7000588805608003c701a0848006080163d024ec08018081f6250000b0802a080032900a99c80d208010512ff37881060a501a100000c816a08c62830000388018452588002208063b3000f0c80080800f4f00231480340d73f4011607bca0008e,
  0xbd11700014074008004208015f70ff554800c0fa0dc00a801fa44007e080024b100b208126080017f02ea248340080152b01b42c818802c02c009468183400a40807ef7004a0c80301512ac002a028420003c2b62e8001e028afc01360800cb5169980802c080059900353880480800a2101812880a229001400f008007bb45fe24800a18f960002a08006237bc78c80127deba8003051ad8800501867a800040800049336f608054084ac0f0001088018c497e8001e03ea5400500801c810018d48066081b5d70005e0801c1000011cb2f3880f008004a301ec48838a083063500027c8126348a38006e080026518bb9c800608032e9006700804cad1708004408001cf0354208024080025102210880a202353c003c1a525c003c08003d100995c804e08053f30002d8802e08046f9001584809c0c9324006e2f6cc8035208002ef012c3c8002,
  0x800a31079674801202b278006e5db25400ae03d99004602894d0001415555800d208006d3005a3480a60800035080008bc9c229015e2024d4007028734c018e08086b7000c80808201d7cc002c08b5dff00002c80100800db702c31c806608004194099c8804e0802b3f02cb8c80120800af3004758802a87bcac00020e94a0000c080120d007948800a2d13440006241d2800aa08034c905981c800a08009ad0bce80805008047fb0019a08036080201d01004c802e0801eef07db68800e0b30a4006c08002a101e61c80dc0e9b4403de0df9b003a408078e5000548801e0bfe24001008002bd237f6c802c0801ff307fd2c8010080018d06a644800e040cd8008a05ce34002e08009770029e8802a08001bb09ad94808a0800eb7003960801a0801f4b0a90b4804604a8e000605f4f60001208049df000354808642bbd0004c08009053e67a880380800cbb02dda8801c,
  0x8016cf000dfc803a522570001ec06c84000c0800119013f74805a0800a7f0018d8802c5af290012a08119ed000c0c80081d018c000408000e90173c4803c4a46cc001a17a4a8003c082171b000500800c094ec8001c0803ffd037d70808c080305b021fe880d0080006d7bbc58809005572800c80801faf00edb880340b9d6000781692f00038c258800004534ee800240800a493ff9308002080075709260c803c01ae7c006c21e9a40424080048b080bec81fe2b8c48004804ec1800780818daf000eb8802003a0d8001803ab580048080021d3208e8803008024df00554880420225dc0012081d081000d30804608148a9001bcc802025f87400aebf3528007886f9d8004832d818005a080ba7d008354803a08017bf009b4080240820a25000dc8802c5eec20004212261400065a5f5000342057e8001e,
  0x80074b60f114806c240f54001e222ea000f006c480001209553b10000248018a8ae3c001a13a168003c080089f004b8080540800191080037701a49901780800295c723788354028140005c5951a8001c0823783000ff0802a084714005cb71154009a08003132b07d0802c31c4680012084544007008009351f170c803008002ab2d0ec483ae1f0d58005c2249c00024080038f0053488030288568007808003350174388018077f18000c080402b001fa08186108d7c000a080115f0069c0810e080023301358480384e082c00340806d27000c8480262ea900004e58ac6c002e0800b8983449880620800185024244803c083c6e90005a4804e083df37000190802a0b7abe700000480ac7710e400185611bc00662e3c68000208000d378ecec82040376e400d605c8b000260fc29c02463f071804440800c310624508006,
  0xc87e401bc44bc44029a0800b7b0a57f881ec08000f132946080420800067094ca480f6089c8d7000030801a07583c0018080390100262c803c0f6f14002408010e705e72c80120ee3580018080097127cbc8800608003b98839f4800a0800089099708803e0805ddd000e74800a0801231341d18808c0805d310007d0849637efb4001208005d12848e0800202369c001230b9f8003a0800b23006234809e0c86d80028cf54d80072080050b022314803c0210540074080246b006a0c800a0649e000320dea0400a039396c0018093e12b0000248056052960016ec8cf2c022002919c00f0104fac008c0812037002a5c800c08c9ec0064083b94b00003c805013af2400340800e4b19904481fa0bbd30001e9e4af4002a080a2470022608082080a937000564802a0800a57029aa88044080080f00c580809608002a10133e480461000025404e08802a,
  0x807877001838801e0802e3700c4cc80b4080006b0a2724804e0800dab00489880fa14ad2c009827e084008408011c3009adc815a0804d1b00046880560800ae7006e548172035ec8002c080003d080017511096100fc798b7800480742b8005208584a500009c809c08001b700ea9c801e09c18000320800a3d004024803a082b0cd000288800c02d4b0003e52372c001c080029519d3048012bda668008c080599f00fb608336080013d019c1c83fa68274000480804a81004830800e2fb16c00960ceaf800040826ddf0007e0800c2a4ba8000c08000650df53080a80a24e00018080016708001f3066c3100c201cff40036019e40018c21b758001608001b100b61c8014081994b0001048052c42f30001e08004eb0775bc80440803ebf001234800a7bc0780014285230003056c270004c0311e8006c03dda000502666c000e207d31c000c,
  0x1ed68000612adac00082b3c1c000a5a8988001208005fb07290c807804464c000c1c88dc000201e958007205a524000a0edff0002a0800337014514810409a2f5100001480c008004810624c4802e080988300e058800c080363701842080320800c11040c0480b810c0ec00380826f51000604809a08006f10290e88026029974000a02b8d800ba0800241080029300d37500966f68b80090772b780468063fd8001e0809e95000a14802002ad5400300800a7501714c80340808e910001bc80021ed0900072043984000c041a8c02bc08012b92a36cc8186080015d00c3f080300867765000090803e0bd39400300804e5300eee4802e086b980036080164500237c800e02aeb0002408020770cc988802857397800380346a80012080654b008f9c802e1f6f38000cbe0d7000c808055ed0290e0801c46baf80020,
  0x8031ed06668c800a035c700074080080f0b86b8809017c128001603044400a80442ec003608047bf00072081e60284f40090698814003e3659a800d00803ca7006ee88014083ac01000350803c061298002e08077d5014a6c83f2060ae800280803ba506c67880020801da500af6480360804339000508800611d014002808026350086c48036b64ff000bad69674000c080036d00b3648168080f02f0038c4801a0918d1500002080788c1d90002e03d1f400140806cc70028ac800a08193f1001878800e0808077000584800c0800101059e0c801803010c00361b179802402371b805460855a0b0000748064080128f04aab4802605d298006c080224f054b5080283c21c00036080ab190010d4800851f254002e080164f00f4c8807e08a68a700005480300a1d26700000c80f608155d50007e08020030ca000d0021b40000e0feaa4002e,
  0x295698003205438c013e2bb998002804021800185137f80018047d480054081ebc90006308002025e4c00120391a802820816cc1000efc828e08008692223c8805437c2e00198026930002213665c0006080049d1f806080c8080002929e0f081440b1f88000a0ffccc001a080015d00c8008040041b8000420db54c005405f034001808002ef02904c801e08075d100022880543dee40000c08009e300a3f8804a143e84004c0a2eca900000c8012031a5800c00800a99001758803608003a10077f480180c0d5c0012080007f055938805a01f374002a0fa5300030080006b29bad08026080254f05bc1c80be031cc80014b2cf40003c5928b800042ed94000248fe3f800140805e1301039080b43216c800e8409188015e0429140304519b64002608039950453588012,
  0x8046b1021028802408006bb068ec08070080051100cba080aa10cbf40012080125f00570880120804db10181348016080004908001610d4aa90002118a6c008e2d9c7802f4080009508000970199b10044080a0790018e880de492d340124080ef63002dfc836666259800060a87740020200000537fe44806608001a52fc960802e04221c00920802417019420804c01eac80048080039700aea88042089cd39000054808c08b6ff500001c809c08099cd0001fc80544068940036080469d008d50805a0ac0b4004c1a79b4006e081dd6b000c9880101947d8009e080f93b0000f48060078d6c009c08047ed00031480420802f8101de70801c08019b10020e88014044dd00040080412100045080e60801d9503bb94803a08000bf161610826c1367a802bc0373200210bde8800054d24ff800981ac3f800065809e400040bc52c000e080067fd6a8d8801802b38800a0,
  0x8063c50023508352080055705c27480120802ee703b9b88018080403f0006d880200c0688009c0802737009ce080460806b2d000c6c804e64c75800c2080297500542c800a0803f5900d9e0845c0801069078798803c019830000c0802983004c68806e0804285020f6c803a04543800560801349001714807e08012710030208018080019100c650803c080014b0102c8803a2c7174001a16f870000a0800d1f00881480140800a3d00296c800a5c7cc0005417db28001e3e64cc013e18f060015e080085f131e2480160800251040e7880260816bdf000a648030082085d0002a4811808000df080015d0340a5000e0800061080042d027c8100781ea15000306b6cf000460b47bc00324b4c4000a802801005be08005575e46cc805e038e68006c08000132954a0802a0443dc00203cb8f400220731e8006008001af00f7688018028db8027c30bd60006e04d914001e,
  0x981d80032346b34009001c9840046b59ab80056050ddc00a6084d72b0002a0805408000e31e95b88002080503500080c8018058aa4004c9a671c0002081dc6f001678800a03999c007810b9e4012867e644002e08022e1076488804408ce2b50000708030080244d00f05080280802d43000780800c080069d002ce880484a5f68002608013430294bc80e4a2e98c0046040c68026a105cb4011c03c6740066080064908936080b20833c590000cc83a40804a8100068c80c6080010d00e3c88058082b85300007880a2024eac001a08096cb0008008004939fd800120800dc7006b94802608016090012888124080024b080068500c6c1004465c51800040916231000030801a08040b1005fd480480800dd300b5cc803c19c79c001c08092210003b4803c0806c0501d58c80020800a7f002440802a02cc3c000c08fbba900001c802e24fd3800020ccd58b0000048012,
  0xa5696100000c80320869fbb00005880a81eea380076271cec000608008cb02b68081860801c4b00207c803608006ad0fedd8803e06e8ac00360574a0004e0806ee900027481960800d13061ea8812e08087f7001b94802a0f0ad8002a103f040064cd0eb40290279f5c03040802fcf0007a48020080544901bac48012021b0000100800a490179a08020c57a6000280804b59000a5080140733e8001e08032e90053d480b813f29c000e0304a000360898cc00100800cf7013bfc800e0803611015118804224bf540066080e4f50007a8801808080ad0150588006055ce400521069f800660800a3d00852c801e08078dd01548080120800a6710e24c8038080317300397480180801d89003e548076c7731000444d7478000a0868e0d000024807a0427c00064080008b08002390ea1c9002c080026b1ff060806c04f658006a01d094001408042e30091848532,
  0xbeb5804da0802da902ccec803a0800a93002e508008caa8000028212370000c08000a3080013d1ced990012080005308006cd0308f500360f0738006ca3d25000bc080202d12743883340800c6d02ffd080140b61e8001608055d901c13480120ecce800180745c8003008033d30067f8801a080e8190018a48006080015d01d4b8800408007730db300802a334014003054da04003c6d4ba40038080b03f00022c801c,
]

theorem S0 : RSFrame.seg 52065492000000 52065492998432 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010410000404514545554414515155551555451555555555555551455451555555555555555555555555515451555414551455555555451455451555554555415455555551555555555551555555415555455555555551555555555455455555555555555551454550555551555455555555555555554551555555555515551555555455551455555551455555550555515555555555541555555555551555551555415555555555555555555545555555555555555555455555555555555555555555555555555555551555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065491991808 0x0 D0 7570 = true := by decide +kernel

theorem F : RSFrame.finOK 52065492000000 52065493000000 52065492998432 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010410000404514545554414515155551555451555555555555551455451555555555555555555555555515451555414551455555555451455451555554555415455555551555555555551555555415555455555555551555555555455455555555555555551454550555551555455555555555555554551555555555515551555555455551455555551455555550555515555555555541555555555551555551555415555555555555555555545555555555555555555455555555555555555555555555555555555551555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065492 * 1000000 ≤ n → n < 52065493 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065492000000 52065491991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065492 <= b) (hhi : b < 52065493) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065492 52065493 RSData.cov b hb hlo hhi
