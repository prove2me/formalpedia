-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999819
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:03:33.860593+00:00
-- url     : https://prove2.me/submissions/22fc10e4-6b75-4e2f-b184-da5ecf8a50a3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999819. Every even n in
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
  0x80158f0013b881c20987c8100001c821659e23800600800713007a4880340800241109d708054080753d0032b8808c86d5500286a7ca9c0194080073703d88c801c080327706e1e4802a0327f0003c100000d0800061a815a900300d1d78000c03768000181a8d70001a08005cb0c5eb4803a0638b80012081663f000384800c21bf7c002608003a101d7e080700801f9700414080120800a8101cdf4802c080036d1fe9ac807e08000670635d88016b5eccc0032100003508e048807003a66800360804b85000684801e023130002008001cf07c510809408c83a5000018801ed6b9e40006046200007201fa4c003608016bd12b850806604f98c00380b2534001608001af01627880504e1d4800065ce6cc000422755c002a7ce6c00038080052f0091f0801871ad6000640800049080007f2bbc49001408003d108003e5003eb100cc081a7010003b880460e7984148a,
  0x8016c3002dd881a04a4e180012a5563c0066204f980004080c07d0019e080060829cff00095480620800115080018502c6b100240862a35000058800a023d3c00060802380008080385700f6f88052a19e2c03060800b9300262883fe42af04001603f1800012818d3c001e0801d0902b020801203e8bc00246d82ac004a08017a5059f2080fa08002930989dc8066080041b03cd20800e07317401020253c00012020c9c0016089b6ed000030803808006111e268080100802303002160801408026830007188030080008b0d9928801c08003350295e0802c08002e3025528806008004d5986048805808b32f10000a88036080a1ad00132c800812f6ec00120a4b96b000008803c08164fb00134080340ad688000e423bfc000408004cf436b0c807e080e77f0011b880c62170d4000c0800685002514805006894400d23d94f0002e080013d075684810e0f3f480008,
  0xc1dc4009c087f3c00320804d2f0035488012080c46f001cc4800c0809b95001c84805208238670001388012c81c8400900e2efc0036080e58b00019880a4085af83000040801257e6e4014a08012710487d88234080010f0d99a0c072130c9c00100802c090017048008080004f06e14c802e080b993000450800c080db11005f28806c080de9700504081fa080297501fb74819e0800527004e1080820804b43001c1480180215f4002a080079f220398805a084f8af0001748012087152d000030801211fa6c00120800dc70c9348803c082155d000150801a7425f4000477c6ac00420800097080023b120e11001e2981ac005408006bb0152f4800c080032b031434800808014a1002e1c801608002ab051018806c0800049038fa0800638b1c40036080009507d238802a1231bc00180800fa7061f5c800608000b30163c880200804c0700da78802808001df0d2138800c02e530005008031ed099d3080240cbbd80058,
  0x83e1000462f555400b409ac0c900000c80fe080035901a32080d006d740001265e134010a024f8803a80806f7d002f08802202d8040024c3b3c40048020514002008006b97c091c80dc32b80c005401d1fc000c080006b08004eb081b6500b413a31c00300abe34003e2f44a00004bff4a8001226c70c00380808bfd00198481c82395b4003c25ab54001201b908002493937000101622d0008608009f7006fec80100800b1b08559c8012ce2320005c080580300053880040800053a12920800c08000bf04cd88800c080078b0120f0805c07886800880802173001d8880620800f29015e548126651a48011e0800a6f1b7a94828a16b308004c0815c73002010802408018c104b7f88020addf880070083761b000048809c08001a52085f08156080011b080028101509d005c081a8630002548028080385300072c80740802b3309b3fc8040,
  0x8003cb100c20803008000653f1200803c08064c90002e88032080e64001003ae54000608000fb08001071dc569003c0801db700258080de30bafc00b6080021d08002390411e901bc080a4cb0001a0822206037c001c080b21f0005f4804e080010f4d26c880980800abd13b3c8801c03246000020821d430001c480060845f23000430816204fa8c005808013ff017dcc800801a4340016080153d0023a0800e04588400d8147f1c00e8081c289000cfc80b0080013d08001fd10bc1d00a651334800d801f6f8003e0803215074174804609dce000d410e8f800b8043b7803bc080130d0cc550803009d6033000010801c080006b0800095190b19002a17757c005a20937000560800f6b01a59c800608011d7075778809a08ebfe7000024801473497400d25d4ec8001e4534640006083bc4d0001d08010080276b036330802a01ed740014080166d1ca9d4801e348958001208004930452cc8012,
  0x10dd5400060800fbb1cd4c080020800d4f00184c8070080073705220c80ecc1c6ac007e082405b000158804c080c2530002d0806e13504c002a05aac0016e72eaf401e610d6f803060802ff90102648070080035f00443480720298f800089deb78000c088f52b00002080100806ceb000780802c08010a3076078801c0803ae501a7f0807e081646b00078c80380821e8d0000c4800408004fd0dfdac800c38be54006c0800a9900224480243081fc001208004c75debe0803c0de43800300800a3101a83880a4080042d060500804e0800c5f013d2c83280800fe9050c9480447a4394001005375400067162e0001208b5e9d00009c8002088797f00002880640801ea103147080140802e570920688390080144502cf0880529bcd2400b40a6bc7900000c80a8248d9c00740800ef9001b748018080035f0e6944800608020b900bf3880240887e000a00c99600024080001d0f6888803c,
  0x800949005f14808a0803413004a98814408022db00146080dc08000b50188b88030082492b00007880965e5aec00905206a4002c237f5c00360cbc38001c08000135d2280805a81d47c00b601a2a00114c5c918003601c9cc023201c0c800180800871416868801a0838eb500016c80ba0800509005690805207d6940024085119f00018c808c0800f25005f74801e26909001600800af369e5b08018021060000e0485b4000a0803517019cb0807e0aad26500000c801808037f1000e3480d21bd0e00146200000d18fafc8082080075700f15080e6083b04b0000a480f6080705700066881ba0800a3d6c791481220806265000620804c0832bcd00040880200800cc709bcf88040080bea9000198806e0805f770004e4807e08000670c7e70807838b940006403d6f8003c0800445082500800e080064900c07c80040387e400b008030c700086c802e0801a0507c560802608024f70380fc8004,
  0x80f5b100048c800c08005930369fc80120801b410018788018080110504c668800808021b3001108803c0800a6757e27080d69be4640030024b34012e15f50800b80da0b80018081041b0016c882962dab4c01782a1854007a080144d00c358802e0800cf7130b5480424fb8b800060806ff1000384800e14833000040897a8007408017f301b2e0817208000a3389a248018080250100248480020803325000b68800c0800dab5788108042454ce4009008461a5000274807e08004430035f0818c080a5cb0019e880ee080121f00a734804e08015b500348080360803a13001efc8378cd06ec00de0acc68005637e22c001e080f763000280800a0813e6d0023dc808008001eb00be848048080018504bd348004081b65f0000cc8014129f64012001ad5c0012080051b04c5b88012081012d000a248034080028309b8d4800c08013931fc284812812a76c0048082c93300026c8052080025f9578a08152,
  0x800623012c00804808001c1014c10803008055ed0002d08036080b2c300b8a48024057ef4004e6513c0002a08001fd00b3c482de08440510004f0801c1faf880002080046304823c8036080169f0029788028080080f0034688018021768000608008cb001b24800294f1380054080862100ebd080120802bbd06eb24801e08006bb86bd30804608033fd000b9480325a7e8000281d0d90008a080003530456c8020451c64002a080a83b00081880d80800c5f0a82c880fc14e120015c08004fd003ef8800a09531c00120804783009e10803e080decd0008d4800a0800047046aa080a20800e1d37971c801e4cd9a0001a08522cb0001dc8168080065378c1f48234519cec016e0474080010046728007e087c65100003c800c380e44001208000e3388740803c20f508001e08009e3002a6c800ea0a4500040080033b00cab0800e5c8e5c004c0801ca3017ae480601435bc00cc,
  0x84d89f00003c802a0c67080026081d39500148c804e08003c71ad3e0805e4e6d14004808028c100162c802448bc64001207c48802180805aa90006c880040801835007dd080020d9f1c006608414230004a0804e68b7bc001e0800ab500da98803605635c00100802239065c34805a0806929003318839208238fd000ee480d20800233080069d00814100b209e2bc00120615a8002a080229101a5bc806c0801369000bf4801e0800d3d0134708050080ee4f005f50801e08012d1008b4c803c08087bb00463c80340800b6f0313a480f0a27b6c000c086d8070000248006080001f09a650801494f1d8001879f628000a0802e570004d4802c042b5c001e024830002a0800313155be480a80eaf7c0016080003b0506408030369c6000206c016002d408002936367388218080092f004268800a08027af00b52c801808129310012548024cade7400120da928000208016af00224c800a,
  0x578550003208002f91cd48c808e080188f1e2bb0804e90890400f002ef2c011601be08039a080010d4239848032cfc1f000161e27cc000601d4a8000604abbc00560822800076080050b52f6ec818208018ad015070804c082188f0015188018080100f167e6880080808d5b000c38801c0430800002099e54001008001250555fc807a14e088006639790401aa09f6f8b000008803605ad6c001608059db01fa70803005fc7000060d200c00020801051001cc08016080065b0abf9c802008008cb02ca5c807208024670bf15082b20345d4044e080035f802f50802c0803eff000428801e103e9400400815a9900051c803808056ff0141c4802e080348b0013b0801408006a300b6f880521a8d7c001e08009a9002b68800c08024d900c9f0805a01cb6c003208052a502ddd8804c0800071047040808c01f1080016080038f005afc800814bdec0028,
  0x23fb4c0028080062f00414c80620806601008570802237a34c001a08001af52c9e880ee4290240540057f3c0056385490002208012b30014c4806e0802d890268d0807e091155900004c80c401c11c009202b9a800480801fd30013588028080114501ac5880020805a670077a480403250a4000e0806c970021b880600802c9f0007d8803c08000c708001370bd7710006080a64b00bd34800408000f105f13c800606c99000a80814ebb000720801208515d500012c807a1cac38008ea54e6c04b608005c900438080e4080af330009a8801e0800959004f8c806605433000080c6860005a0814ad90003bc803608001b1058280803c124ca8001008006d3011208802408003a1006ba08014080016f00f788807806d4080018080041b005d88801e08119e70001fc8022080016108e6c8803201d56c00601182d4004c05fa9c00260802501001d90808a080860f001dec801808004c70f33d4802e,
  0x807895008d10840c0801cb5009c18802a4ef06c002a023b500026196274004c0f76bc005608043b50007008018b84bf00006cc250c00d09d2a5c001208003771491008018087135f00015081f808058bd0002a0800c08028ed00502880200e8258000c080145903d01080120804d8d000c4c805208793c3000048801a08034a502d7e480040800985001ee4802c0807e7100020c80700800c3100a2e4827015858c01e6080116f058278801e5e662c00123c68b8005644e6e400b408001df08736480180fc97400660800049042d8880160809b2f00020482e20841f35000078808622d53c005a280ce800040804d6500b8e0802c4f11e80006084d01d00003480060b8a500046082d59900093c801804fecc000c080addb000ce480020801085009de880a87140580040080a1350069a880600801a5109b028808432da800014081d7ad000448803c9b67a0001e,
  0x3a016c00346d7acc005a0829813000078802608042e30003a480fa08001cf007ea881640295a0004e080146f00fe14802a08040df01d81080361d6354000404fbcc023c080019930c694801e080163d000dd880be080aa3500314482e208001910800239012a09002071b8b800046ac8c0000c67a958000e0810b55000d1c801208018a7001208803486418000740a07a80034080021d0135f080621322fc002a60c248001eac94d4002a081ab0100018880460a0cd4001e3fb340005002c860001002df00009608174f70007bc803e034fb8004e0805a9502f1d48082080009d080064902ce99008c01f720005430d32801ae0caac40074080062b002d648030a9c64c00c408001cd080057701a58d004207366800440800239065d4080c0080210d005140800a0801e131aa66c8032886c8800460800b23988bcc802c0801de1000b8c811808004c15f2e9c8032,
  0x807121000d8c80b67c83080024044cf000220816ae300042c800830c524002e034fe0001a087484b00002c806a08088cf012e58808616a3e400e2080022d011aa8829408029690a6c2081760998e4023e08002330553088002080074b008bc480280800083051edc808a054630001e030aa40006080560b0039d88014080156b10606080fa0800af100546c80060801c09008520801e080010f13b564802cd277e4000608069bb000500800c0801337002218808e7ed53c0056080aaef000460808a0804945000314801008002953440ac80a4138974006a08032090230d08036086492500002480205fe6b4000a08145b700177080da0805a17001d8c817e08008510041a0853405152800080800107017bd8801c08000a301d610800e30af54001e4081180010080016108007eb00c2e90002133774000c08000710394ac80a0080786d009b7c801a193028002a04f024009408f0940014,
  0x800c41741964800608002e704a3a880180800f4f0b292880245abcc00036ca9e44045a08000fb1e4020807808005fb00f270803c0800d2d2e5ca8803e44f5fc006c0839ac70004848016ca2768003c08135cd0003c0806c055d28007a08007091a9834800a082063b0001e081440801aab000b28806e0810c4f0053a480e45a0364002408001d3815804806608006cd004a6080840801afb0288c8800608070cf000a7c80400207840012082d865000078803c0803ba701b7b0803c0611e800fe09ccc4007e02c60000280d4490006e19729c00160800c830cf52880780814f4d0004f880420eb3440114c8b10405780800119080023b04bafd00220800a756e6f888048bfa978006e1403fc001c08009f5340614802c868144000a0801a110652f880145eaea0002421e758009a081641700039c803c0803e6500051c801e08000ef17649080322268bc0006080121d00a900805e,
  0x802cb70009b4801a04e1480054080003b642970800abb497c001ed60080002c080177b00dcb88048442d3800401e5ad8002c080050300c4c0803c0239180024d5bc00001808001370800373016b110006083d47b00031c80362242880030082bbd90000c8806408012b3047310802c0800d4f04d76880301400d80118080377500763882ee044574000c21bb5c00560801c8d0025a8800cae1150008808000170ee380800e2f359c001e3736a80060080118d010d48802a0800277c1f00c80360800283006a58803c02be10003608c990b00001c800c648ee4002a080501d000a8880060801a03000e1480062ff740000408000c708000e5067a5900380800359a041088046033f240014c4bc34007808022db079b34810e159778022c081fc330013b080a40803c0d002348804008f1b070000188018a64658000cd7d120004408035b700b1c8801c0803b59035ca0800e,
  0x64f410007808000e3248e2080d2171a7400800800241080027700686d029408031730024ec80f008013f3000c8c80c406d7640032039538004644f2d40062080065508e3a880de08006cd01cc048010023c94003e0871a0005240f5840072ba27d800d8757158001a08021e900481c80960800fef0075588078080d69d002648801808001750109e8805e080a45700018c800e0800e8f003a90800c094d480022080094f03e43c801821da64003061892400120804813047d00800ccac218002a0808ba90097ec809208008510115708118b3f04002a0080002570bc008302080050b00330480ae22802000121584f4006a0802903013608802430f4e00042080049d011544803608169df000570804a0eb13c00460800fa1002a90800c0806b89003138800205d884001e09d62e7000008800a08003f50a7d0c8042080dd7d006d2080020823e8b000dfc801e0800e35001ea0803a,
  0x949c70001c57b478001a0840d630003bc800c19f154000a080332b08d018801e0802cb30025bc802a08001bb03a48880ec08000a376de90804608001fd0800209008ab5000208071ad000460805406eba80178043ff800e6080247d00170c80ee08007450183608024080014b0281e88044100027700a4508088080abb9001140802008000c5080029511468100120f1eac005408013271e298c801e080b07d001cd8802402f810001608001a501c584800c03d704006c11493c00860800b290106d8808a0800d3f00208484600d1b2c0060082780f00015c802c07b9ec000c08026ef000b248028167eec0030083517100081c80260800c318eb9f880de040b740064080da0f00027c80261000011241648803c0431c0000a4a865c00f20a242d50000088024080010702a280801e026dbc000c01a84c003004984400dc080139f0353c4800c08066c5003444800811fca4000605f5600088,
  0x807e41000720803c08002693d3158800c08000c50a1a9080980982f6f00002080760819cff0016448168046f1400120805a67000600803213dfa40046280e30010a2fb9340030b898c4037c08005291ae2b481fa08003f50b63f080a80826005000620804608005992a1d3480c808107db00025c802a0801f390b0d10803a0801b4f01c5e480242eb09c001228617000142233a8006a080d535000e64800608001070188288018080ade7002f88803222255c00723382700028080011b034d40808a08005bf0050dc800e080b71d000bf08024107b88005803cc78009c0bfb20001405dd280028080006502ce6880121215e4014a0807c73015e708152080033b19bcd48208269ae4012052170c00d225a9e8000c08000a70c2100800e081cd150004cc807e08062e90002f8805e08000d3055434802408002230b5cd4803c080007f0800443076495001e08036ad01fd10803e08001e71a04ac80a2,
  0x800e710114e48042080071fc46bc08098080189d112c70800c0803cb50004b8801e080016708001b10621a50004074f340002054b50002a080085fb2fa44803008069710129bc800c08004fd047e9c800a01cb9000b60cdaecb000004806008034ff00bcd4805a0800cf70045b081a4775a3802880800eed05ae0880b80800115702ac88008080110500fcf88030080022d037808801e080010101361c800a0801ebb001308800c031bf0001e0528b4001205b0b00054080582702ac188042080036d005b8c801e0300d80018080062f0ebc68801406cb300132081002d003ba4807e080e63900013080f00a35385000010803a0e5134005a0800e170faf08808a088153b00012c80ea080016f02b32080a4076298000a0801a21001dac81042bf94c01b0080020b3ac8d482384a967c004808109b7002274804421167c00248ef504000a0802d89007ba880967598f4001a0800d8b12153880040800445066c908018,
  0x241e6c00620cce600048080068507ea10805e08012b31b67bc838008006b90519bc80181c006c0018080107b008d5c801003f30c0002080025f43e7708066ddb0dc001c0800c0b1750d48020070d7400280b793c00020802fed07c89880b208017b3090ad4807a0297a0007e10000655b7df482260207d80198080047f007e48801a0559e40010080115f0041dc802a0800ce5004200801a0e770400ba5fa478001008003fb016a5880360808a0b00897c802c08002b3018eb4803608009ad058d3880280491b8003008000c1063b2880d4033f5000761000233089ae4800803a8d400a607ecd8001a0fb284003ac66b40000e0259fc001e030d5803460835b1b00012c82100806493000f6c80025d0fe8001c5ddf80000c080215f006c48805a0802a130265d4819e0a540800140802b6d01b5908018163ea0001e08b7c9d0000348010,
  0x2b00f8001a0974a400100800853003fcc814607f5f801721613040050080b9a70002448004327e94003c02b83c00b00852a4100008c81da0800841004ff080a808033470048e08010080028102220080840800f67032d4880360804955001a64805408018430153cc804808002a504059c80c2080468d0010108022c33dec006608003b32e0a408098104b70000602b45c00d20800eef00e8608018080fe4b000770801c0800a858177e8801408005031404108016034c4400840a9615b00000c80240211ec01020800049040710800c08006bb141b58801808000d3193398803013d658006c08aed0000c08012b9022698803008016a9019668800e08058d300045480460801e170010b0804237cb0c00208470f400421df9380052080057700468c80f008000e90617c4809e4a808800be080003b08001190b0c1d001808009c70022a4809609e5b0000808006df0071c080665b3bf400e8,
  0x814d790005cc801c08001df1a6274818e0800c251e258880d808004190052888196080024b01b06c8068080ee090036d4800a08360190000a88030019ff800b4080a4ff00dfe081b8517b50006695c38c00225bcc20005c08031d500f848806c04b6d00142087ffa90000b4802c3ad7f4003a080008308001158e680100120804d9b0213cc800c08003591bb0648056675e180024080006b080018d1e7c31002208000950d556480500793fc0010080052f002f7c8062dbeb1800a60800b0306f6b4801a08064db0041f88108080028dc25fe88100080b6e100892880aa269b6c00a608020ff001d8882f094a108001008000f106b1d880fc080043f0628e0800e8ab7ac0004080012503e514804a08d9580028090828001a49854400460fe86801dc0897ab9000020800a084c32b00017480380800c41002bac8022530d78009c08007270b18a0800e0800301061cb4801c09b91c00501c687c0082,
  0xae4ffc00300804193048ed4804203f05000302a64f0000a09b634001408002e700fc7c82140ec5bc012c08004637f9ac4803008018a7001f74801a0802ce100254080d22c017c002e1332c0006201e9dc007015a79400680815e030000bc800602f540009c080074b01ac98801208007db007afc801e0870a450000e8800408003ad4e04e08008080057720a7108048083ae77000200801036a9e0003c08001250ba8b880ae1d2c2c00066258000032083a9d900045480ea1175c8026208638450000fc828a080191b000a3080309f281001a8080040f005040800e08000e508001752e4c2500181887bc000c0b3624009a08000611ba158801e0813705000684800c8af3cc003ca1d0240036211e30005638efdc000a08098f9000c3080780800e5902e2c080260801da50025f480b80801a3500561c80fc080ac570001bc81dc0800779002fe48004080e2d300276c8008,
  0x8101f900087c800e0ef2000006080007f0b266c802e081f90d000b2880420857f2500021c805a0b72a000620802353000944817e08010030122a081388014b001ec08009a34e655880320801181021fc4800a5fb1a000440bda48002a0e2354001008020b90c2934802c955f6c006a2c3418001e97f82400200800757792fdc805a9e403800dc0bfd300092081d15b00199c8142080254f0262c8801e0800fd302e3ec8062080201103a108800a0887c3d0000cc807e080df5b00208880620820e2b00040480c6080712100caa8801e08057d3005c6c803052357c00660802e5b022a60803a056094000208004451489a8813809ef50900000880109ee758003602f7fc00420215880048081b14b000708804a02f2b4006c0bc6aeb00000480c693116000d008017f301434080c008123bf0003c0802acdb33c00120813fbd00142881a6735c1401c00800c2502457c8014,
  0x801c8d00310880a20800e210022ec82b20801eef0211b0813808107770007e0806608278b10005ac806208333bb00061080300e64b0003c080044f9281c8800c08071fb0030a080120801b8300c094806c0eeba400060a10a2b00000880421384cc001201e9500010051d500042431214006e0250d00048c246e0001608046d300032480320800853011510801e080188f0013ac807c26d5c4006e0f0f800048ad1290004e0807b2b00b50c804c4576a4003808025cd00544c803a18a54804fa05d65c006c45298c00a80ba2731000004802a0330b80012080156701c3ac80ac0800923042edc8026080138b003da080400800089056ca0803c08004eb986088805608375670001948022080ebd500211880300803f0b00f168808c0801ebb001cc080640650b800082dd8280004080dda100792081321965b4006608037f301ae50802a08011630842ac800c080e8af000f9c8054,
  0x8001fd03d680803256eab400340803821000f54800201b7d00004080088319d148802a080293f00576c808a08003778d4740807a0800347091ba4802a15296800662e234c0004080099b2ada7c809808004a308004bd00dcb500a8080e43b0003f4803408092b900021c80360800eef3d37d080b001dfb000a00800f6b00e1f0813a08005510e524c800a0827881000f48804a8b24c400400289bc012e043838036c080010d0186a081da1b2f540046093960000808066c50128b0801608012b900654c80440800d794b6e5c806608011a5000cb0804222ed7c003408001cf0115148006029ad8002c08001f7024dc080281f0d7000325f7a7c000c0800557068b548024032b54002a100001db47718804c7ad9c0002a0804ded0063248096080003d08000652952c1000c08000b303e118803c080e500042081e413000414802c085ae2d00016c804c04260c00ae08a287100006081560801feb0022d4819e,
  0xa6464016a080092fc249b881980248d8000a244104002a0871b00050083e0290001f080120801ad702ba5c8022080323502c148805a08005810099cc800615c5e8001423032000b2047c4c001808053150040d4807a080028d018278801c08052c3001620804e080559700b87481700256dc002e0801115042e58805a1c6f4400380826b2b0000648018146a8c00b2080dded003f90852a035ef4003a09220b1000018804208045ad002cac8002050140012608115eb0002fc804272e75000040d3e4800080a3bc8001208003d127bf3c8028a33c5c001474fcd4001c524424005c0808a350061e4806408086d7000474803c080d0a3001b6c808608202810003808028080013707425080c21f264400402cd5f400020598b8005e09ddd0100000c802a08006df0a2be881680570a8052a25e4c40010080975b0009b4801a0818e710006a08010,
  0xa1f54800220871cfb00018c8048095d3c00b417f16c003c080002f08000d32139554042082f5bb0002d0800e10699c000440ac34006608210c70003c080080801b5500e39080103eccd0001e2622240056080021d080026b01416900460800b5702ff94803008e0a8500002480420801319009a0880181d4f78003808044bd000cb8806c28e440005a87e144001661a9a0003c080820900ed788060080018d080038b02a73900c8080230b0d199880ae0808a4100fea48448080011508002a500d05d00f20801949000b38820e08214b50000e480363c1ec0001e3ae63c0024080ef93004af480140800a1f007dcc800c080a58500017c801c08000f1080017506b8a500180a3b2eb00000c8032038e70002808a67cb0000608006080014b01338c802cbf09e4002408000ad0597d4806644bfd8014e0a24bf900000c801a0805441000578800c0800125520400804c08000fb08004a9028f0900140800c0b101fc0818008000df0377c083120803b1b000fac8070,
  0x80008904c4f4801e08027d1001c688008112f88006c1e7f4000460803f3d021aec801404c9e4002a080009d1c1c68808208006cd01ee4c8002405250007608039dd04176c80c0158b44005c1f2b3c00600548e4003a080022304ca888050034e08021c02438000361cdc3c00100805f9900027c80b006c4b40022046470009612ef6400600800355040f8c818208000e31a35608096080004f11470c80182dbe940022080080fd8c240801e068dfc000608117d1002a48808a22dafc007e08191e1000b58802008004ff3b0a88808208001853bdabc80c20801f91138860803a0803cdf047eec801a86ab0800b8053448005a17cff4004e0afa2800803c7e280124080064900267080b60811f6f00037c8024080015d080029506bf8504ec06bfa400460801d410a3c3880360827b3300009c802608000496465e0813e02521c0004058fec001a,
  0x4f3c8001408017b300e35080880800083063900801e08001250b3034803808085a9000284805e0801fe104d898805c0c1160001c0e3fb8001e119604003657960000140399c800240f7e50007008015c5020490804e080221b008de4806853c5ac029255c9e0037404d43801860ca12401489c338400b6080b311006fd0800a03cabc00260a328fb00001080580aa820000808003b3003cd080040814fe7000f48800c0800bb7051e708038b79580001c274308003608371d70000fc8048080012501844480180800de71a24dc8002208028000c820700006008008f50064c080ac106b48009e080074f00babc820808042850100bc82f008bf4c02c8080010f0af28480029e3cf8001caf1af0000206907c00240802be700d73c80d60d78c8002401a130000e081b9fd00079c801e08032ed065a28803008044fb008de8800a,
  0xcebc8004e080036d2c301c800c0802467000d14801e08012df00280880382097c8000c337610002a08457ab0002b480de080c17b004660807808007b50080b0809a0847f110003b4806008027e3047514807408681b5000154800a143e800026547b0401960481c8009e2a58f401860805395000c4081e001a300011e080230b008ea48168080008908000e901cf8d002a01e1e0007808019fd01aa90801e080080f7b23348032a0e0b0003c218018001c0818ae1001ce08014856d48000608016eb00677c8028081da230006b4801408050ed00031c80d2b03ad0001004407000fe080570b0272448082076a100090080013903399080840eedb8004e080efb30012b4805608000e33d7f80827005bde002706b5dc0001c0800cf7001ba8803208030c7061364804008d47f700006c800608000b31c5a98800208052a500075481389b3be4001c08052db000b948030bdad1c002a,
  0x98901000ba08005152ddd048014080630d02623c80120800fbb01b6d08010030b700032298da40022080036d034038801a0811e3d00326c80060802363010d3880120801ebb00271c807008263a10003848084080179500305480020216980630080dac3000b08803c063140005e2c14bc007ade26b0015008184a9001090800408001f702f5c8808c1ec2f0002208002234af76c802c689ccc000c0aab0c004c7f0cec00360800aed005448801a0217640012084202300034080360d8b9c000a0332400014080099b015688800a0800137023364802a3071d000060805d310015cc80140551540028ce859c000848683c000a027a980018032b08024e080892700d454805208070c7001008804a080bdd100985c800a559e90004a18457c00ee031380010208002dd0369e4811c0805e73000d6c80d80d192c000c0e0ccc00ca,
  0x5251c0058b31e7c0056080232f0023c0815408010a30152288012c516840038940c9c009a081bfd100009080f2080b249001a248274080387d00348c808008066cd001acc800a080217d00843080508b06f000360815605000124800a0800355013ef080260800fa10243ac80780801b6b019afc82ec13d724007808018ad000a8c818e9e9c90002e080022300f1d4803c08496bd0001d480181bb31c003e3e3230001873af800036032c8c002201e7b000060deb7c0024493014007e08004c100e8808170080247f02e760805a08038cf000d1c800a0807a5f00af68806608039eb0076d4800211034800f01f73c8002e08125150001448326080451300058080ee119034002a22e150017c0806dc10003c880580895f7b000108807808003d70319f8804234343400a40801127013804801080289c000208000954997d880480800a93014a5880dc080002b080025118f1810048,
  0x24569c006c3ab494002834a94c000801bb5c028c08066d1000cfc8006080008b0dfbc08096080035f02447480200372bc0018080dd350068e4805e080ebed00253880141693400036080076d005aac8118080723b00ebec83e4084f2c50003248048b2e24c00980855f0700003480122b6f8800180801f390057c8802459a1000018080721700b2308018311360004081b1600002080021d063fa48006080035b11a8f0805206f68400601c422c004808005ad409a34800e2b1e0001a20800d1f29b194805608005cf026d10800c0801e4f0007a8801c080004906174080ce08036e900046480dc0803b890005f480440809a7500043c81500803ea1000acc8232080110500c12080120f066c00fe90eec0001e0814be7000134803c394ad4001c0800025086de4803027d8fc005640f3480136080a6e70054fc811608028c10012b0801c080019137f0c8801201f104005c,
  0x8009a30056008040082379b00018080260800ddb0332fc80120829b790001708034102408001802eae8003c04a4000042212eec01ec2b413c00d808003d704b27c83ae0801cc902848880a20797c400620800b7b0014f0800c91a558004e0802513011d8c806c08017d500164c801808004630355c4800a080cb090093c0800208005db05ab8480060bb030001c08000670520c8801a0800ef901e10c80243e9b6c001c01f41c00560800125020a2880060807dfb011bac80182389cc002e5bf68000ae08005cb00f06c8054235c2c003e080055771de008070080016104a5e080321bcfd4002472c634004c0802e0104e92480c616179004804995f0022408027e3050c48816608000df4527fc802608012df011e108004714c480048080094d035c88800e08420c0046154b30003c10f848006608005118b0a4c800208240cd000248801008012230e8ed88056,
  0x8010c100125882d04cb928004c0800871014520801e0801f4b007e84806e080139d0adee8802808104210005e880180800e2f029bc880c80b58c8004c41a3600042080139102fb5c801e080042d02652080180809ba7000930806e1102dc001c0566340020080a4ff003c348072029cd800460802a2f01314c80a20f3318017c07b2f0010c08015910032e8808601fbc4011a1043d801cc0800191012cc080c6088e0c00080432ec00129ed50000045d5178001e0800f59002b2c805c25541c001e080015d0116f88094305a6000320970dc00660816abd0000d0813e0822589000d04802e08119e1000138801e080a72900123c8006081d923000210802c08111b30002688066080085900c40480f40800d870032f480f86616cc00244b01fc00f408000c10127ec8014083aeaf0000448010080051700ad948014819fc4002e1e77b800080a1e8610000088024,
  0x366c300020080f5cf0023908006080006d0800095b81555002208000351e4800800c0555a8004408169e70007a0801e080025120f8cc80300217b4004608112210008e8806e0800e21084bfc800a157ea800306d969800904dda08011408bda000ba080527301ac0481fe082a0f7000210815008008bf04227081861cf9440002080d43b0015808052080010f07d3dc803808026ef0068748012197798000cc318b00064080096b033c488030080250703fb58805c080009508002f90fa871001e08010c90685c480120f101000241956c800240805bf3000320805403de88004e08016db0051c4803c8741fc0024080206308ff3c808407db7c00040801ce1003d5c808c078e84003a08007c91c0140804812d710001a08011e7008ffc80723efc7800f4c7cc50005c08032ad0005c8801808001d300f7d88010047748004a0803c650016fc814808071cb001f748134080264b000e9c8102,
  0x8001a3043554800e08dbfc7000020811808000a715b310808a0801b37000bf480324c0b080034080004f06303080c6097554004a020bd00024081bb510001188018536b5800580800e870fa278821e08192110000a481f2c4cda8020e23d6cc00900800c2f02391c802601fea0000c3b322800840800515017a4080280803d33000e708056080011500d034800428e5dc0054097074300002480320801fbb00bc9080227f5e640050080236b00487c81d803dcec00f00803571050f1c800608949000440c90c800160825277000d5c800ca8c0840032083f119000400804c080c0d30002b8803e0800a7b4f6fb480180808411009db4802e080017f03ab6080d208010a316ad3c804408001b12009b4807e08695270000388036176c14037e04b1f001f2c2743c0034080c9df006bf48002029780003c0804e3701f3a880a0080008908002ab02065900780e8f9800080803577001228801c,
  0x17fac0000802fc90004c08002bd0f56888080845ab800a8021cc801f603cccc003e0803d0d0153a080120801c33027494803a080017502d1688072047c04001e6c0d38002408001df1d60a08062078554000c08007db005974803008252cb000b5c808808015d7006fe4800e0800ddb00161880101577e800361b110400720802e0d0354d8808a60615c001807df34004a080074f39e7d0800617de54007e08000c702703880580800a21006dc882f406a890005008035090015b08256347fdc007a0a0cc4d00001080401582b0005a0807d45009bc481281085a4001205691800f6084f27100010c80a2091ad1b0000288082082e4b10003848032080d06f000190801e1fcafc001c0800c11023c3480840809aeb0003fc8032080006708001bb2adcd1004026c130001e78aa7c00541d24040036080098f0046e0801e0801fe100d224808c69c53c0088,
  0x801e13038a1080520edb1c004e0800071027c308020080828100095081b671a17c011a08001516b0270801c080105100d2d8809c8756a00024080160719cf6880fe02b6dc005a0a393ff000008805e01d9dc02f608016a90049c080281b1e300002080035b51d3ac801008170bd000504806008006d3098964804260a7e8002a08595bd0002f4802a1f7d60004a0810f79000d4c80dc08000d301ec84818804fcf401680fb2ac0084029ef400fc08259df0002cc801209f565900001080340844c93000228802401b8a0001204e27c001a0fbde800640800419254dc08068080f583000610827a08053f501769480f2080c719002488803608040f90250f48024391fe400403e5ee4002a07c470001e178af4007812c924004e0800cb90011e8800c08005cb012b1080360800db700140480300806b0f008ba4803e08129e30003288076366c2403020801357001898801c,
  0x800a31a8e01080c20468f400fa08006cd00211881a0080038b0178d8805a0801aad09223c800698b68800220536f4008a273360002008001914b43a0801c080033d00d578800601d604003c0800167080048b00d4f502b2183b4000d4787af800180cfd880018083fdff0001a88054081b7130000b08016080346d001b548054080085112e8bc800608001df263d90801a080c905002ecc8004050a8400301e938402e20800b6f391a70827e71245400041791e4002087edf4003008f24ad00002c8016add4800032360364004613cf50000e02025400720803e6505ab308030064e1000763849fc002008001bb0503fc801e02a0580052080026b01241481f42910dc00581b4e3c009e83023000043de4f8006608014a1063a5c8038082bba30003d480520801d710110888020080bbb10006288078d6835800102aebf800d4,
  0x800151722814809205556800d00802141002f8880ce9f764c00460818ead001350809208000e508001193bfd1500462e8fc0008008007d385c240807008451010002a0811c0eed08009a080c5d700057c8198085254100003c81da02a390014430b388003e1b9b6c001e0800329020f308012080102b302dbc80060582e000060801a4d000f8c80ac84b244004e080006708002f903f2a100260800c61087134802a08494c900028080300810edd00026080049580c80012081003f0023dc813e03dc38001416d63000ba4fa22400940800c5b0f18e4805a08002f500ba00801a0801159214b44803c52985c000608019cf06593880240800851426d0080ae0cb46f30000048012080026b062a8080ee080001f08001b11dec1501d406e36401e20a6d3800365afafc0024086a4c000c085cc4000c16a41c005a080007108008ef0290610058080004f08000e5042931002a0804b590005f48056280ff00040,
  0x8001b752bb9c805a08058d300ece08078081c2170019f080340679380012082a45500012c809008004a303894c810e080074544524886b49c8880004a184e64001c0515640056080ac930012c8803608005810f4c1c802e080685d0033c0800e0272e400280807e05001bfc803008017b9058ee4803e623048002808005091583e8801a085108500005c800c081574005a08040bd0029688028289e4800a4080083f027310801808075e50008608004080518f00058880501b9448000a0b2adc000c08000d308001c10a8835005001c9dc000a080009508001250280f9006e64237c00c608002c501957081840800b5d014028844c4a8f3000d60581f4001e02fda800120805387002e74804e0852d2f000348801208007553ae354801a01c4900136080665b00282c80260f1fa8002a0838dad00016c801202e1e0004c080014b760ff8800213dabc007208015cd012c2080120875fa100007c8010,
  0x80f445000f9c80120809e2700fc908032cc4ef40042079028002808121210021d8804a17bcb40028080031d0082ec804806ef1c0302044c800382080030501256480480800a6700432c801a0804133000fc880be081bcb300012c809008034d30061a4806e0800067442940807c15d338001e06f174000e031930001008003773b87d0802008013df0172f0801c01d77800c8094058002e080011b19911c8030080cae50001bc803c08172810001d480140826ba900019c80c005fddc000408034690252b4800c0800071080008b0af71d000208216230003f8808e0817e430004bc808634316000a608072d90130a4804a0800059080042702eb410010442fe0007e080025100d32c802609dedc500000880220808c1d002334806c08010b102394c8044080074b06e93c800c08009712f8474803408001e7029d54801408020ab0027f4806a0800313006048806608f8a40014080017500bd74803c08035810404d480221bb9b8001a,
  0x803edb05292c82f0c28fac030c0808d0100433c802e0800f5b06c420804208004190d47cc80440802231008bac800a08096ef003000801e08d30c001e0800a3d006078800c0c5190002c08000430e7c0880280911d9d0000188024663480004e080422f0068ac804408e454001c080402b011334800e0806b930014488012080055100cc4c8046028ed800183fc64800ae17cf34005c08011470286cc8022080019910f8908006080005908000716c026500301d39c4000208000e508001151045a100a81e54d000b8c06ba00020080022309242081d2080463900dd7c849a080031d0800511008219005208010514c451480180b2a940030080261500cedc806c080067f8b00748032024838003408000a3080062b02541100020800301080051500802d00c6ca64e000ee057c24000811e024009c08005cfbe757c80240226dc003448c5dc0012080006133f0188050080279d0017488034469320002408055d90004088042,
  0x8065ff002e7c80640805e2b0003848090080201d00683481ee08000e308001a30466f100840801445016558802a501d6c00c60941b33000028800c04301000286e3040001408003b908006cd007539002e080394d00087c801402635c004013e51c0078080310900531c80080825140052b497500012080ab19000ec480620803f0b000f888060081b8db00008881f00811bdf0014288068080fb7d0015f880b2113c6400960800425133f68809c080028d04a7f080cc09db70500001882fa68070c00361c64b800b0080010d021568802e080007f01faf4801206c0d8000c08001a3080033702efe10020036c20003c0237e8002a0800b89001a14804c0801345000f3c806239b4e800180800f29003f08806ab8acdc00380800371015bd48006083e51b0002a8801c08005cb0114c0809808029650302f081626b482c00a6080128f0ac08080aa08142610010f4801c080007108004c702a78d000208dbe51000050800c8d159800b2,
  0x8006df00431c801605292000020234a400469d3c500024721578001408001d30308e0803a08f60f1000054807e0800b110122108062080118d001714800608026ef025e20801603da040018080241700219c80da080cdfd002f5080c411cd18000601f32c0008080011b00ff44804835ad9c000608022a30019f0800c0800527724028802e08000c1018c0c813206e77802ca07035c000e08024c50031e8810e0802c93003b0c802a08005fb004e08802808000ad08008330198d90050080243d004ce8801e08007570d426c801e081fd0300007080060827cb50001f48012080017b08001af0398c1004c08002f90084d8801a043184000c0807e290002d48006082b06d000250800612e46400180801e89050ddc807e0804bf100077880040801bd1027d5080503e11700070080109302f85080201eebd00024021d2801240800fa304524080de080295d00b424822408025bd000884803a0809505004818805a05109c0020,
  0x801b47015b38806a08008bf0f030c828a29b6c000340ebd5800140801b730106708070080127337db50808c030e3800d8080059302e568804008019ab01ed68803c08cf07d00003080ce08004ff3a23d48052080d2a70004508056080d1d50011a4807829b57c005408013d503d754800608003c7010480802e08000a3080013d043255006cac518c00120867b91000078803c0800fa113c9508020533390009c890888018c080836f0013a083f008040f70007c080c40248e8003c0800de70176408006080468b0028ec802c0800985063e148004082bc0d000174805a17556000260801a69209fa480780800b51040a2480763097f8005a0806b59002e8c800c08150350005648084025344005c0801003012ba4809621f1400076b03db4011602681801360802d65000dd4805c0534c4003c0800fad001c2480100800e5d4b0d2c803c099fcc01f80800841028a34803227e3200226228bf40224,
  0x8000ef026c8c80960a37c8000a18d74c000e08ef88003c080001f16310080362c235400a2080538f000550801e0802573000dac80348311440056080095502740080463e66f400b4081195f002004800e587ad00006064b1c003608000bf0bd818802808083ff00376880d808010f336e41883cc080158f014be080ea080399b00273c803208036110032f88012080142f0e5004800a08003712776508020080a3a500a51080422c773400ae08086750084b0807c03bce8003e0806997002abc802a0c3db800760806ee900137480260eb6f00028067800006608005ad25757480fe1719b8003a0800eed3b64cc800808f67400ac09e5a402b208006bba1197880b6080219500074c80421e0988004e02cfd4002a148a98005808121c10033d88002352ec40012205b40000a093414d00000c8042080085d35a49880e0080024b080025f0206190004080031d0053a0805c,
  0x2c18f40014067ef40088923c040030081a1b9001a34800c35c3ac0026567970000a08370e50002c4800c284de4000c0808365003b348020080080501ccc480420800d2b066b4881d40adc6002bc3d444800fc3cfa5000720800137a7e3d48050bf470c000a080ea5f0004088030081c8710003d880324ad574033a0801cb7000ea0802c9e26e8002a0806073000284801c0808ac700270c8002080008302798880040a6a70009208005770cda0c802e9de9f00026a36d9c0054080efdb0003bc801e080095f2f0f00800a080085120c01c807a0ac628006a01bfe40044080926b0016b4819c0800b89051cfc802c0a6d5c003c080993b00095c800408252b900101480680bac0a300000480880802e85000534819e080199906f69080a208329ed0001d483dece0eb00012080456100b274806c080fd31000ec480022d6a10001208012df00ddcc802208001d3022f68801a,
  0x8017c9024e3c803a080016f1fe0c0800c06fa68004e080a423002d6c805408009a302d5ac803e0807faf009a5882b208049450145ac816212e8c00024195fe8002808942010000188090af70b8008c080048b00fc1082c2029dfc001a089e84b000028801650130c001e020d9000260d6a9c001c080b8d50049a480f0080014b05f7b4807a08016bd0021e880820889e3900003c801879f56c006016899c00c208000f108001d3016a0100cc0802fc300e638805a0800ad9002984801604de68001408004c7008b60800a048e04004418b0bc00102f44a400080ef324001c080229d0053ac8014c463b400407c85ac0018026db400aa0809715000c70811a080006b05837c8444080103d013fb482880801d53011fbc8016080b0cb0003a8803e0a53bc001c08f6d270000248030830e8c000e0825eeb0000e8800a0665dc00120800e9500129080120802ee701f11c8090,
  0x3f91b400220802c390187b080ba6fdb0c001e08005ab1f2d8080aa08cc15b000044803c01a17400400800a21212c7c803611e398007e03954c00500814f4500072480160474000012099f21300000c8042080d3a500085880060859fa700003c80683168bc0024354a1c003a0800b1507a64080a4074378003c0800065077000803008035a1037960801608031d500cfb48026080121f2734b88066080055d0453a4805275bad801c20800043064eb4801a01d600001e080031d00bdc4803a5dc09001280802c35001d00809c08032cf016cd88028192a08006c080017b0571e0805088b4000168028f1003944aee780006080472f009d44800808011fb00295c800c0932e7100001480120802287000770806408024a10080b8803c080419300dcb080200898a1d000050809015f9d0005853d660005c7514180024080035b0681a080040486180018029268007a,
  0x87f0800181b8be8004685ec6c00aa23eaa8009c06d210005e080033700eb2c80424a4810003c0801d950021d8809008016af016ed880f20348dc00a007b174005c02cb9c00160f567000440878b47000148804e0b35c4002206acc80018478f98005008085090127b880a224c7dc012a08009ef146fa0817cdbbd2801da3db1dc0138080590300109480103ea0e400540800f07102bdc8006080184914f730806203ccdc00480800bc3005b54803072007c0022ab12a8001a0800fbb001174808442ebcc00661fb370001c080004f0e5c68801208008bd00507c804225131000420983640072d73ec8007e080249b00f834800cadd03c00120b3f10003008984df000030801a080d7110009d48046103d10050008fbc8d00001080c408018eb01ab08803c080b41300087080080808851006c808006,
  0x8a1b250000248036080055d0034e0802608018ad090344803a7b82e0000208000e90419ec801e08009e3572ba0801802ffb0009c0b790800cc0803457000920807c081f7c90002b8800296dc3c007001d69402901a2b4403d808001df012dfc802e1c0f08000c0800bcf004380801808006fd01d190805a0292a40008d24f0c0012080a0b70001b8801e0803f5900107c80640805e7500ea2480180800af3016764809c729e1c000203ddc8005a01efac003a0800427aec090802c080cbb9003f0880a6080063d2adadc80bc08d777700002c804004c1ac0006080084103502880140803c970536008082080ba7900183c80a404668400a00801e6d13d8bc80da3a264001120871587000024811608001c91a56f082a014b490002408017b903e3788028080098f0d38d8803208002b308005d500611d00460800d550894188018172bd800300801a03001b18817a03206400206d92ec0066,
  0x2a4500008080033b04ee808036029ddc003c30e374005803f06c007e084537f00051080d808008db1905c0801807a370001a01e0f4002856b80c000e269590009a0806b750082bc81b63b21d001e20565fc0016a11d200008041d10006002af70006a0805a29006e0480ba0820c80048c91f3800980242180004081a1a900150080542ad3f8000217b1a40072080066504edf080100800565007b90802608014b1059bf48048080034705d45480280800e5d006a1480440816f9d000a9c810c1f59b400b4080033502259c853c08072e300053c8012044080005208007798639f4804e080015108001b1180b41000e080a56d00495480120b8600007608035bf0111cc80b0080135704fbd48010764094004e1ba7e800d80801af300460880b008014cb0dc9d88012085b27100011c800a0534f0000c0e27e800c21723040004,
  0x857511000050802a0845f0500007480b208003d7ddd768800c3c0a80002a4b4d4c001a08001c9467918805207904400de0800191027f7880fe02f3e4018a0329e8003210231c003c08001b161940c803a0830a1900025880a88a2928002a080cd57000474848c0805341001dac80080800a9908ab4480300ce824004e0aa710001049cad0001a08012b30098bc80160801e0b004890803803938000400800305018f008002081dbbb0019e4801e47b340001c36a36800320f3364001002076c0050080082912dcdc80cc0800af301431480e8080055d017dfc811c080895100920c80341687bc044c490a5c007c08017b900366c800802d3740082080f87b00019880020e99240024080015b0b642c8076080159726ce80802a606abc000808032150853dc8048080028d0f157c8022b1d908004e614664006208000ef1268f880700800101068b68803c,
  0xb0c0f4005c08d954100003480244d6cb4003a081bfd3000090805c0800eb902ab9880340800b1b001a708026084ab4f0000dc801608003a9cb0e38801208000670615e4802c685c940004109314002a0d2780000208167ef0003f480e40800bf553b9fc8012080206900d2b080b40816b95002d6880180beb5800c0080597b01ac68802e0803bf5001f2c821e08540610001a08462080a7d700025c80049768cc0050082a901000c2c8016080455300d728801811b938001e01a8d400260472d0003c0800f250a7ed8800615ff5c002e08005a745fcf08014080098f05e928801c386d90001408008bf007678804e0814d370005b480220830deb000138800608000b301b15c80ea07d778005008154f1001b98804c2dd110001208043cf00152481760801e95002aa0806008003fd0105a08142019f14021e424a20004808009ef1011b080222e311c00240800b6501bfcc801408004b101b0f48006,
  0x64fca4003020d0b4003008033cb00522c806027161402722fed600040080015d07c86080061abf4400de06bd18002a0800511005cac80080dc574002808097eb0006848030956dfc006e08000b303f188803ca930d0001c0256f8005017ccd8005403559002dc18bf98020e080132d0d9ddc806808009351b122c81861f9d800060080156b0d5d40802a08000df021e9c800604a1e0002e080021d0182ac80241da894002a08020ab16e82880020802b7b000b848042080013d197c60804608928f700003c800208013ed000c50809c0805d6d00071880280853c9f0002b88024080f06700198080d209aa94003608013df006c90802a7358340066025a7000500803059071230800a085adcd0002ac802a0965a450000188158742ad801c60a93140318080062389b22482e2083745d00013880020a4c24001e0964b8001208089570005d48028,
  0x8092710011ac806208000710ce5d8806c080015d1cb880800a1459ec00440814b1900012480060800e3b0198b88088444be800a80803d1b0038288006c8e98c001a035f98003c0803659000dc080180803995000830802808003cb07524080380c1bb0003a08124970001ec81e608006bb08008c3002d31027e08011f5002624800a0be980000c03c6a8001a08000650800097080ad5007c098034017001da5c00c008f4c4001247f21800307c90e800ac080075700ae0080200800257153d408022043be4003e08023c5019f0080589a40d0005c08001fd080028d009cb900b8080adf5001c68801a09d3171000014802a078620001001db800020088aa8d000140804e08020ff0026ec81800831ff900068c801c98aa4400786403d400c002a9e4005a080120d05a04880f6773394001a150278004208006bb002e7c804608001a32e62d88018080408700e2f8800882a5e8000a,
  0x800dff023bc0802a140bcc006c08b159300001c80840803437000d84800c080011900fe5c80880800035080009dce90f500c8080040f01a3a482200804505037b24808a080003d0800199396c0100300801241000de080c008000891582e0800e7a85ac000408030fd0018e48074080708d0002748010080007f08000c151912d0054080595d006e1c80080802947035be4804c25ab2c000e7edef8001c0392100012080e61b000f5480660dbf60004408001af0800293009e6901e4247bf000f61b6a74006608005a7016d28808c4676c0007008017cb00246080021b355c00640801e1701dc1c80380ecd4c0012080846101240080460a2ac5f00000c80324242700036080094d001b5c8048644c14003c080017508002bd01bb75008808108a7001a04806e165e9000be0abd7401220801727054a10808408007f713ee6880de0d252c00060b8e20008208002d7c8bd4c805a0800151010158801408081df0049c080a00801bd9005a008072,
  0x800b7b8674f880120802669018aec800c051f9c001243c4e8005418e2800006080327b0038f4800c19922400263696b0000c725738006a11cc94003e8f27a8000c41795000e272558c02e80800a1f23787c83ae08007e10251a0807815bf700014080068364c3b8801208019990eeec4803a2b8270004408009a300176880280800cbb00d788800e0800257009a34804e081503d00122080120800649aa4ae480060a27d19000010801851b900002a31e28c003008363230006dc801eb92d90008407b0e80040684eb800cc0e27d000020806f1700035c800c27eb3c00100e3c04007a0805e9f00d3408058081708d000450804a0801d7b01599480b225d6b8002a0611c400da080993100131080180807f610045e080e49773a801e604502c00401a984400800926bc005e08da50001e0800e5700d8e4804a,
  0x1cf4d801ba0800503263784800c087aa9d000024802608648eb0000a0805a083fe09000064800c45e9b4003c087cf4300005c800608009fd007370800617e58c00428b1c80000430f348005a08759a10000cc800890de74009603cda80006080c17300074c801608000a3ce06d0814c0824f5f0000b8809c030680002ede27e402b208001c9c0114080c208016330132c480160a0230000203d994002e08005b31cb69080020800907001e648046080035f01266080a2a04afc00420813171000108809613ae44026c080456100367c802a41ff0000820801655064cbc806208065e3015c088018284fc800780801517220418804609498c001a045c880070080254b0215e8800c080013d97c4a0800206e3b4001856d1ac000401c344003871a7040282080062300fb90816c080394d00cac88014091670001208376370005d4805a70aca80028,
  0x56004001080926700128253820016c02419800d80800d85385338802c080640100038080067b9ecc000a08001513a2d20804801e930000808002a112f5c080521746e403ea02dd68001a0833f8300067c800a08000e306cc00802c080179f000968801c0800067044550805a08001150253bc803e438ac0000604748c004e08ee5130000688060914978001004daa800080803ebd040aa8802208a3b07000024801e0805297001ed88014097000002e03d31400200858c5b00008c80d0099be4700000c8036205b7800080801a03005e8880180802a8901b3f8802809cf139000018819e107694056a080092f0169c880261da6a4000c08308b100013480362b0e8800040280e0007e08001b70422f4804826c514007226d870000804e5e000301a3b00001802c030006a0a7ae4001208001e724d1b880380633e80018,
  0xa00e9c00441fb674000c06f20c0046080121d00258080480800b8d784b90807e02eb3c000c080005908000b303da7d02100682bc00a208023530179588176dd88ac012c080177705753c801c11f1b40066080175d003c3081460244b4008418587c01147cfcc400520800301029130802a025c5c00080800e9b009b8c80180803c01000efc8028080c34001e0d01d0005608008bf126fec808a080238305fad080fc091898021631616c008208017e1206bc880300ba6480066265614006e081967b0001c080ae082a47f000224816c06bc34000604db80002408005e700373880262f156c0016063840006c080050300e1a8823c150e900102080c55f00014c801e08085510008f0801608029d700152480e43bec7400080800d03009704800a080148d008688800c0800ed10aa700805a0801b3b01895480920620d800160c34ec001e,
  0x800e1709bb90808a0804e1700c8bc821c10101401560818cdf000d48800408c2b0002c081882700281880180803a79006f588076191f04003601ec9000181714e00006baf03c0218085ec5b0000dc8016080ea1100031881dc030440003408002650265988002080161b11fcfc804222dbf0002e08018f5040b5480628979b00028c064e0002a08d1d55000054808c08002b3028c348058080c0b3000aa48038080015b032054805406dec400c4080017f05a33c801e08c38e700001880cc0800db7001b90807e6231fc00f203af7002b0080970005c08016c3001b5880300800af34e0d28803408002ef49cf5080360803ebf005c348054080074500f51c806008cd231000084802c0800065080008b03469500180800f43030314813c080029501d88c80ce085d5dd0000e0808a0804bb303a6f480846b97740024026da400ca08f568006e176714009408000df08001af05ab05002c080a53b0006348010,
  0x800f2501f7948008080edf5000734801e048178000a9e90dc0012080002908001eb4f5061000c0805551002c588008083f1800be100004f738ad4c054101f7c004408023a7010dcc800c68be94008802d924003616c2a800560801a2f000b2c806c3f87ec0070092784005c9133ac002e080033748d2c08018080164f0f6e7080120802ce106b5bc80120800e27012c1880060800cfb001e0c80800804903001b14801c08000a708002dd11745d00d4081d7bf00013481ce080002b08000b50e0fc10268bc151000980806a8d0043c08052051084001e1493a0007808a69000ce080b21f000d8481660801b83007128801827778800240800ac18aecd080380413e0002808000710684f0801245b64c00cec18cb0000608003b301ab4c80360b26f65000008800408018eb001050817408004eb05f868810a080016700ce2c80340d0ac40032838bf80048b432d80004080013d3a81508020,
  0x56ef8c00022092180064081e13700090080c60800fa30023dc800e0807673000248800608001cd07808c80780c349c00221b937801040950e1b000010804c080094f2651888020080162503c1d8802e08065c5000324809601dc70000208002c5404714801e381fd0007602a0cc00020390800016080782b00068480440ffd3400280816ed90003fc82f6080169f0010f080caccf54c0030415e6c000e081df4d00008080240fc15800221ff07400f22c3510037030a7d000260d9444004c87969c00b4089dbb90000248050246b3c00220800029347700802408095350014588018080314501435880200809343002098801008001af0318a880320825dc00580801d41007914800c08a5af100003c802097837c000a0b4d380002080028713e11c80047cc1ac0018080125f12e0f480147485dc00b4081a93f0009a482b87c72dc02a4,
  0x51e5f8006c0237f0003c6b9e68003cb80a4000780801ea1000bd0802a26ffdc007e080009d0800611016f8100140801dc500444880120802f110046248048080c0130006f480360845af900006880a008002bd09a69882c408024190a39b080121febf404a608008db173e0080300817eaf000a608036a4402c008438ebdc00100800301828cb4802a08004252b78388014178df0000a08001f3161bd48014080157d0126bc804c0816a590005c480140802263002e6c80360800d85826df8801208002b31a93fc805e0314b80018080019900c6a88066046f14007a080310900216880163138cc00061def200068c169d0011408007b500845880f42d08400008080817f00b050801e02ca94006a1666e0028a0800cb901dbcc80b4080080f4ac2c4807001fe3c00a8080092303947480020800f070075d0807c0808fef0005e880440802a5f008bd081209456100148a91220002a,
  0x80321700fd88804c081c26500039080540746b800080800e5704d73880300335c8001673fa64002624f08000101dac600068080033d19e4f0800a08012b3010a1c80ae14aba0009e01d2f4005a08045ad03a3908174081698d000728818c08002830951b0807e88d87c005801a904007808057b50007a480021acb900046087e7c300005480140801da504c8bc808208014e300d1b880720cba6c01dc039e3c01e02f81e4004012ae0c002a080099b01150880320809cf1000a3c800a2c03d00018afc50000063aacdc003608003d7004cc88054080116900ca20805008010b1003a40800a08004550dbb1c805008035330047d4814a08004c70201c882ee080166916219480400802ccf00b40c8006080002908000531b5611003e89ff6c004e0800841022eb880480200a8000c08048070140908070c964b0001a4bf794002808021a102081480120834d330004088060,
  0x29b48800181bf048007e270b1c009208009850020f8800c08072710009a0802e0813b1f0020048024051c6c0008080016f02fcfc831e33581002800804a41002fd0802608013670015dc802808011a51b471c800605d0d8006c745ad0001490b96800be086fbc50000e480200bf75b30000048054081f1ff000e448004080022d02c37c800c081234700483c802404d454003e571600000c080cdf70002c880a608002952ae4b480e009d27ef00001c831608001fd016fb081620802afb000bac80ea0800509015258821006f97800a808196bb000588800e0801b2504b65c801608062a5003ae0800804aa70004ec5e7fc002808010af0ee1c4801408023f300b39c809401dfac002a4284c000260801aad00ab4c800a04f620000e261904004e03a8b80030084177900006880040c66c000b0080005908004c107d4a100340827235000078802c0800ac1ab232080e2080005314cbd4825a,
  0x802d650115ec807e08001f30ecf28803c03c240004208ea1c021e05ae00010c08001c1bc0a4883f609aa05f00000c80aa08127250001a880180800bfb0c50c8803c05ce00003c9b727800460800d0f006b0480020800dab61df788046059c7c001e08001af04be1080305c2b90003254ae04000a08013f9197bf88078c06528002405ec2000740adf48002a0c509c001e0883b800300287a8009a5d48cc0012038d90004208007db69893481fa0800a570b24c8831e08001a50f5ca4804c08010a50b127c801a0ad8f00040080062b0032d08042a28574000e020570000ac8a2c4000c0800e8f07a1fc802608007e11380b8806608005d1017c1480280806179000d5c800824fab40070080f1a5000e4c8050034d1400d008000a710ff44813a08002f508cfa880162a51b400260d3a60004e3ac4ec001c7211640042,
  0x80017b6c3270801208158e100039c802c756d1c00700482940026ba7058001e971974001c080cb590077c480620800f5b04ba908036129ab4002e04e25800200803f6500183880300307880082080316d0006b4806003ee5c014008025e1110aec81080581a4034ebdbf48013244401c00f0080009d08000a708a73d001c08094e101017c80600b193c0012296b38001e08001c9014664806cbfb1340086080023307f778802408022750014508046080eb63003c3c801408122b300026c801805fc0c00300800b03004b74805809036c001e0800ffb0c2c408032080a12900062c80220801d71057ac880c608b53c004e08018f50b7570800c08086410023e8803c0801ad7090a2080200b94a0005eb2797c00482acf9c002a08001d300c00080140dfbe80082084952b000054802003521c00a06b202c001e08006110a0788805a0801f0f0df7f48018,
  0x8070ff01543c80b40801051001f04805a08000e501568081360800a4902e19484a015748c00100800c954424c4800c08021c705d2f4801a0a2d58009021fa28002e153414002432c7e4002408071210021848030149a6c00060823321001350806c704328005008db5b3000058805a02b1e400a208000611a54808030080035901d6608262080392902667c801205d4f800140800a21008c5080160850891000054801e432af8000c1a901000125ded9c001408b4b8300005c802a08008ad0236f08012080015d01f03c80d808009e300386c803607cd90002408002a1068638801602ad14002a08a9a5f000048804408753130000a0800a08135590001a48014080004708000490e801d00bead4dc800d2080655f00083482ba01a870000c0e8fa8003c08000e9080022d071c01008e08574d300011480440802eb1042af4826e0802ae301c08081ce72a194006c0664d400420802a6d058a58800c,
  0x2d5dd8004408bb9a30000b080120dabc4002a023b780042080227300854c806608010a3010888801c08003d1004230802408005d100cc1880c201f24c0090080386f000aac808e0858a6f0001c8801801e4f8004206f77400320801931005110802808009ef149dc080080800cfb06cd30804e23ce0400d0bb7ea4001808012970012248074080349d000554816e0b278000cc0801591025bc88072071b3c00667377c8038a072e0c01020207e0001608009592e8204801e0250f800362996ac00420800be90073c88072081e29b0000e48036175c08005437f95000060804e6700267c8096080134900fa98806008eea8002610514c00de0801ff30166f0800a4e28bc0018087d9ef0000e4809c08077cf0002dc807208005bf4a7ff0803c0800989bbde08800208070cf0106e4801218bb70004601fb8400020355c0009a08000e9018d148038,
  0x80016700fc0080900800a9300ac2080fe45e75c00de0807a2d010918800a080048b0112a4804a68f780006a03d2e4000e081070002a40bc4400541aa074001010b1d400300ab3b400682e6f54001208b98790000a0803cb00e7800221753bc0024081824d0013ec804408028db03086c8046080321d00ec88805a05307c00901436dc003820536c003606fd18001067c06800144db7300040117f900012080199303d2848032d0e23800120ad88400780e3e6c00241fb7840040076d940056080015b0137808028080d8fb002790803008003a10050d08030100003b1b4770802a0803ec900042c80061f1430004254a0a40036116fa00546080470f0027fc80203e416c0004087e1c00080800c8328e5fc80163ca8f0003c080005908004430568f900323cbb3400960800047080008304e1e90028,
  0x806521000438818e0804d9b016c6c803c0340c400d80235fc0012082123f000a30807008016d9004a70801808000e3624660807801ab5000420800bcf001434801a080011b00d9a8800a074e8c0048062b8c00740810c8d00010c80f60802ac50133408072080080500443c80600838c8f00005c802e080003b080016f2ccf4101401174c003d6aadeac006e08014d5002768809463afb000140805003001798801e66583c0022090c7bf00004880a808000e3013f08803008001af12cac88012082704300006c80386eb64c000a0800713631770806e0805f11000c14800401bbf400180801aff001efc8026080443f04f010801808007d3053000801208017e91ef3dc80b208032b301c548805c08009e300344080760d79c400120527d000a408005ab03bab8800a0818e1d00222c80480801ebb0143dc80a402591c00a03c372c00480396fc02520808edb012f78803c0800ed5001e30831408006c50067a88034,
  0xe061c009e08003df0bfb30801c08601a5000228802a080074b0028148066aee0b8001e081a65f000f84802008010873f428c802408d36c900008c808a08004070058008006cc63a4002208685fd0001b0802c35d898000c048a400010080010d03b6a0809824a0d000ac0801fbb007818814636e5340054080c4f10004dc8060080033b02f6fc801c0800a81006d14805610aec0024ad41ad4021c08031f701917c8084096890d00000c801a043da80042080475d0057c480400800599096e6480680858fa300002c8154059cdc003e08010e70046c0804e79b43c002e0812e87000ee88068357548000a060d2c000c0d0a4c000e080adc30005308064081c4dd001938806e0b79a4004c096a9dd00000c814605fe88000c08025bd003b30802e08004ff08005a7005afd00020e1d700034080002f08001e7055c39045808006d903e108807660a074003808098410003c4801008006d3087d2c8042,
  0x18e634002a0800ffd03ed7880980b47e730000088096042a4c00422430980034080025f08002ab006091000c08031390035b8802408000474d35b08060adf8500086039dac0006020978000a62031c004208005992a2e20805489107800120802803022be480240800b9b093b7c805a0800f31003a3884aa8c043c009e084529900011881560c499400d00800445006504801e0800d3d015900805c16db580028080144d02ab58803222777c00120801115006310804e080403f00157480520509100036080041900621c80a40814e9d002f74807e08020e70009808042080f8d100418c800a0ae3a8004e08048cd002b2c800208002ef464c18801e08002810996ec80040800089035f048042080002b08001cd0d54810002035c5c00ba04196800f401f1a00278080333505db50807e0205e4002808008696ff9b48014080076d0029cc8030c33a1c0022080157d153018800c094500044a,
  0x94be8004601e39c000c084b5470000548060080102b00c15c80120800fd9256380800207ac9c0016080141b00141080121e59c4000c08006a30723fc802008021c700d7a4803a07fc20000c15622800080801b3701ca78805808003470236b880b4080008b08000a706ebe1006e0262b400041619ac0072328a8800ae05406c0198043a1c00b408005ad1c875c803c080f0790029048210ac90440024080d603006e4c804e080089b009d3880020760cc0058080097700575480480803c4301257c803208050c9001340800631c39c0034081e03b00089480020825c2b0008c8804e081f3cf000664804e0bc1b0003035c5d0009c08116c30049b88300086f5e700005882dc08012fd303ac080041d8488000608225ad00006c805616a08000a008008290c1d4080200dab00000a026db4003e1f30300064080658d003d088036391ca400200802a9d00afb48058,
  0x8149530002208018080b6ef0026b0804620af5400066d8408003e0800a31cd132480ee0800647072780802408086cf00028880d282f224003008012fd00291c81b601b468032008f4cd9000028803404032000800800fb30aa5a08004b11f080042080116f2278ec80841e276c00441b6d0400940d854c0002080cf5f001928806c0801df500100080063b15d4001e01f6b800360801ac9002d5c801808005e7005a94801608000b56ffab0804223661c00020a1d5a3000008805a080159100de7c8006080de9d0027b8802802c418005a0802a010029dc8024082140100039c811c020d440018080074f025d2c802e0800e3b0042a8804208006113e5e3c802603449800160801cf918ad4c81760800959001ff0865a05641c001c08006cd30b034805c082f85d00005c8004295704001e023688003c0599d000243bea8800140801ea108a4608024080002908000d32844990048,
  0x8000f10800185052ebd00be080044300fcf081ee23200c0082ab68100060081ab1300033080360b6de4001408006d3286abc80e80800097080019914493d0006080163902e8608026080cfb5005ac4806408330410002c481bc0800371011a84823a8288a000fc181098002c0d9cd0000c0800a7fc0de888012141a6c000c0cbc8c001e0800cb5001180803c08009e3001bf8801633683400300812a51003da480080801ef702b1bc8016080076d055140803208003f10d0cdc800a373728000e0948940024080023b3a6d6c802801b24c00d40dd6d400d208009430026d883f008af13500002880be03582c000834d82400360ce110003008019b500127080ae059f6c00b28b4730002002fe3000100800043a8f750800c083f30b000198802456d2d0002a08ad7e300003c8068080842300037c803c05f7d400461f6fc8003209451c00460f4548002c,
  0x9a60e1000018800202c3e400480e92ac001ca1af54001e5ed5800044091c7850000388006080012505d26c809640ab40005e0802c2f0140ac80660800a21003b88801e0bedac0050a20f94001c6f8bbc006808046b1005524807608009071404d8800c05739000200800679008810802208015c5212e14800c08002f5766e84801e0801f750787f88044521350001601e03c000e0800dcd06a808801c0e1390004805aba0001a08041f3009c7c8028080040900524480780816d270022ec8174080769f0004bc80a80800cf7028adc823c0804e9b0023a480880800c89001f5c8084080f9110019148396088043d0001388014035290002408000ef2c8f8880362df2d4001808002ab0eb45c80300800d8d003bec80184df5b4003a08001a301b168806c080035b00627080020800ae7001bec802a08000970394e8801c160b00005c081fae90001d880120803d79003af4804624b0e80056,
  0x801db30010a0803c0802b6f026378801608006cd32e59c80440c869c0042035330004e080836f002c84804808016c301b1c4802e08003ad037ed8800c18000290e13f0802601d4ac004808003f100721c808e0ecef8029a03bcf4001e08041b7002418802c03a910000405abe800967977cc0086085eb0001208027b300f9ec80b20801613096a08804208a9c5d0000848026080c8dd0003288042112804005a1da0400036083dfd300022c803a08072950018608030472080003c16699800200806253010b08802a34544c00a6080013311a9a8808c036f7000100800757007b9080a40847c7d000038800a4ab5cc00502833e400422545f00024065ba8003c08025cf002990807008246410003f085f60802947004edc800667e74800062bee5401080803a4b00286c803c05e8c40022bd3c00000608002a500fc0c8030049d340006,
  0x8002cf63504080060800b1b2dd50c80662b2af80008081f65b0001b8803c07c6a00018080051b018af0800a54ebbc0060084522f00030c8054080040929eefc804208000e9034e90815e65147c02e2080366100359080cc467a98017a19ba5402a604619800166f60e400260361600010080483100b94080120800abd05727c800c0805c33000bdc80601021ec002a0800617047f7080420532440024080c1810003e480120855d6f00018080024e3c74001c02775c0014080037302bb5c806a080268f009918801a0e899c001208009fd6cd0f0801e0854da900013c80120800427004f1080ae75dacc0028080014b00c714801808082bd0005f4802a1a2020015e131924020208004192e7460806008006b9057c60800c08000fb042fd8805a5f3c4c0032203bd00076080dbeb00300c81fe1baa58028804a8680038a0226800060808b5700256c804e,
  0x2623800241ac6d0001e08011f519632c8002080565d00361080340229f800560803e77006d7c802e065a60001a03389c00280800443006414808c061c9c001c08005b31fd10c80020b2ef800b20800905326424801e0806a9300c588801e08733550001d4807201a26800300b4ca8000e080351702b48c801c024564002608063050025a88034dc8ae000246c5d78001e08012410c741c800608004cd887a30801a08046f900d124806408001cf00bc348054080055d7c5b1c8152035668037008000b3080011906b7a901be08e18d5000074801001b03c007208004a3003f7880743c824000043bb4b8001a0800d0345e03c80060b56a80040080078d0028f880062a6ffc00140800bc37535b48058044f7c0066116c28004408000b5080011504a2c1002a08000a70800581015a550004080017f00a02c800608010a500c558804e0802a6508d924802a0800097605568804e14ada40006,
  0x80187f003b50801808071f500ca40808e080013702172c80260ad71fb000008800a09bae401040804d6500040c804601d730006c080472903892882d8081514500021881aa245b3c002e080fb3f000168807a08085db0001fc8042416c8000480800a851bbed0800401bf18005a09cc99300000c80540806a67000b3480206ab1ac0046080017f03ffc08036023574001e072e2800300800287005a1880241f3a70002a08007ed0111fc80120841fa1000378802a0809d2d00443480147e54dc00340804bbb003edc804e239e980002082b8c0010080d65d0042b4802ad6bf000078087d5e70000f0802c0805c87000a4880dc080004f598200810408006fd0ce0a885460801d7101038481b608000c7149e00800a72aa9400061e35a0000c081643900034880361feb64001405b3040006080056509413880460f72240018080016f114bdc80364044000036028314001e,
  0x800f6b5dec4c801e0bed7000bc1682d8023a0803fe90327dc8040049c44018803098c00188fb444007007fc74006222d3e00112080169307c2e4819837c8b400c29defe80022d2801c0020274bc40036080015d14cd3880d613f1ac002c08007bb006a3c801e192898003008005170bf51880040da6d0001801d04000240820315000df880083809d800ee2000005c32de48140d94d74009004052c00103d127400683e4dac003c0c5084005409967c002e08096fb005100806808409bd0000b0806a080035f0070d480f0080bb690001d481d602f63000d8080032b0123e08340080004f057060803c029c28000808002510c8348800a25bb4c001808001d32ac06c80800896e4004ccad6dc001e069300003e469c04002808007c30437c4802c26f0440028037524000e,
  0xbb352400ce024b3000460801645003534824691630801a4023f70005a08002810ebdf480f0020424008007ef040012080783d0001e88042080847700750480040c55d4005c08000ad2ab264802a080240506f2e080100a7400000e20b4b4001e16e4a800423f07fc00180f7fc4003a0802a8b01f680808c087da4f000028804e125e0400221e8ce802880800409065bf881bc08b80000d208013f9026e5c8074080580d00067c802816e2ac00120800d010045008002080006708004a30425550052081e9a90000d88044080024145a8d08012081439f0000d481120800551114bb8801a0248cc001e01a82800ac08073bd0003c0802c0801115005c6880060804643000f64807c4247dc00140857ee700013c806c08107a500092c805a081c4fb00029080b23f87840002080016702a5d8808e081a0f30009e480140804c790008bc80060807d39018268802a993664001c,
  0x23a08c000ac136f8000c370b00002008044db009d408040751bc001da0801cc900e63480b6083e3b30002e08006080b2f9000ba480040206f400a40846f97000394801e080d56700017880a60803d190005ac800e1558a000040de138001a082b340040086bfff00015c800c08026050056948006080982900a140806e08008530692bc803607cb6800ae3dda44002890eb5c002c080327700590c80d016ddfc01f205e7d00006080321d01170c803c9194dc002630272000c413e1c801460809f5300220c82f40801183000d3480582e184400200803ee1023dac8004080541901f0d4800e4ef290004219e94400100bb7c4008a080492b025488804a04cf9c000c2e102c007c08e434001808001a30274bc8006080006d03b7d880181595e8003c0275700020083008f00025080780800283006f20822c08019451cbdf880ae,
  0x8003fd08005fb00493d0016080025f5f58788126097f9c300000c8188040934001c1e06b4001aab2db00046080170f0014348014043894002e08003f1a80c0081100800397004a208048440db0001c080013908005810257290002de29740118080143302e794801a080021d02e9f0802808025f7006ae0802c08021a10147e880040800ab5035a00801e1264740050092076d00002c818c08429a90001e481840800935207d748044080496300071c800490660c004408162a3000d9480ba08006dfcffce88004080098f00ec1080484c0aa000e6080109100130c8006041848004e09dc340016080059500c6c080b40f214800d2082068300021c80b642ee28007e7ceecc00107663140012029028000c10f9b0005407a598002c76c6d000b21fece401b805d214025608076f10067b0807a0807ca30163dc803c0867f3f00008c801c0800dfd0c822c80c801a0240048,
  0x15759c0038080296f04b7b480ea080f0350001708022080197900264c8032041e7800480802027006e088036080065b1445d48016080003d167880804e0801a17000ccc8020172d84000c06a924003a08024a100601880da08006531ef88c8060091c51b00003480640800b9b2d3a4481ac10063c0192080fc970002e08216279d9c00f408005e71a5764807408005510201bc80061293b800283185e800180800cc703cfd8800608059890020ac80300a33140024080013d0800191017ae5009643d058000e04ac2400c00819e6700100c81320f192800a00802ba306c5e88008080004f79ac3880040803173002ca0802a08000a7178b5480d808079af00021c81b20e4cb8001c08009a3009f008188080009508001bb10a871000608289cf00044c8078085c551000104801c2d20c400ba08000ad0179e8807209f789300000c82c00801cb5000a04801e65df68002a02b6fc0022c9de3000200801bbf001c708066,
  0x80001f77664080260867e1100004c8016405b28003c080b495006bd08030106c500048080178d036420800c08010c93b96288012080002908007b5082bcd007a97d9900030080008bb247b080280800935003480802a165e1c00140801229208acc8016100008315c828803820730800f00812e6b000758805e1d82840146080094905834082da033234014c475c2400d84a16bc00220800685014d00804465c8b80034080032919f2f0806201af54007061755c00060800049049ce0800208554c300008c805a08007db0dcf2880460801f97007a1c804e08002a51c6c808002080b48b0014b4803a0801619007de88068296068007e0800abd028c3c80044c00d4004801d55c00e408000a314522480b4080013918ec9480020802a6b001cf08046080380502004c804a080be07000a3081500c383002683b9ca002520801025013ecc80185119d4000e0628d0002859d7200006,
  0xfccb800180818199000658802e03f2ac000e080a7ed00d72080a008b05bb0000608038131e300022113a8400540806b93000e0480fc08010fd09150c84f4084fbc50000748064031e6c002a75838800300800dfd07288880b40d6a400012080135709eb7480b6b23c9000240801039024538800a1250040048080121f0050dc808404692c002608003c7005e10803c08001330a0258806c771260005a082a72b0000ac800c2b7104001e080144d0016588004081d5270017d0800e080028d01933c80060805da3020c6880280801ddb0166f88038080ec0b000118800a0ccb6400a4081933100010c80180800b5d56eabc80344d22540062080222101373083fc070718028602307c00560802069038540800c08108c10054f880100805d0b01ea38800e09e45c006401cf4400240800923023bd48032081ed3100023880540806557000350801c080285b02f7d880ea080074500b0dc8042,
  0x861cd500009080e4831c48002408029bf002c40802a081147f00065480205a1d44001c03465c0062d162f0005a080048b01ff9c8016080008303ec1080e6080904300cd3c82260804045051108805408000530361b0805a0806d3900045c8096032790000e0444140004082a03d0000cc801a08000710422f8803608003f105528c8052195228000e081362500362c805e4c5f30001a521bfc000a080008b080028703e0e9005444a900009230bcb400282637e400020800c5b979a78800c08181670002f080460800ad912045c802a1e9630002605c0140060085211700005c80ba080f74f0010d082d608008bd006bbc81180802eb70004ec819804e03c00020800097039d00800a585b4c000202f70800820a90a4100000c8140912fd4000c049e7c0042539558002208021b300b454809c032fdc0014071b24001682bfa8006c1cb420002c,
  0x2a8e940004a106040068081773b00097c8016304a700012086304000c080050b00a41c801e08026d50101288044080163d0020b080a2081460300027480540802d8904a6a480b8043d040014086211900004c84840a66a400324f306000820b2434002a082684b000f7880a801fe48003c03b64000200f5780001c080b53f000af8800c080375d004dd0801250b41c00065c2500004e105f6c004402e874002a0816f6f0001d8804e0703dc0030045bfc01aa0801c270083d8804c08199ff0001e080440810661000818800c08005d1049c00801e08006790031c4800a080050908ddb0805a08496270000b480664133d000204341b0001c0a3b4800a20803ec301743c80180bb41c003808011ab00febc801008005c904cbe480501c8d9c001e0800a310088b880280800943002508802a089c82100006c80482edc9401ca08186a30018d08160,
  0x8010b12f3708807c08970b7000090805a4a3d9c000e08008bd001ac0802802b470002c023c18000c0801feb167c80804e086a8eb0001c4804c02f76c001a052208001209a924008804874400500234f4002a08bc233000050800408001a3a053d880260801a1700663480660800f95002a7080606cb6f000660805b1f00712480d0113eec00a40805d470026ec80a8080654b00504482c208074fb000a0880480800a8b009d08804e08026ad00072c801e0800dd35f6ee080aa0ab32c023a080952d0115b88004080e8690038d0805c065558003a4b2d0c0012080031d40ec00800801bb900004031578004208083dd001254807208000df05a4808080080048b0494808034080cb87000a68804e08003f10ec16c80c2086b993000058824006c81800720728140076bb5f7800240804c07000360800c0801675071958802a1dd89400a80801a69014ab480500982240018,
  0x2ee9000241df358002a032994001a0805347004660805401d008007610674c002c04c994000a080095f0a782080b46c9498004e22f38c002604a29002c418cb480142080045d003b4c82700808ce900a22480142d5f5c005407c184006a08062ad001ec08018080004708005d1053eb10066b2cadc0026080a0df0008f880d2c589340060068ffc002e08030950170e8800c0800125036a208030051540001408005cb002af8801c28bf60003e080a09900229c801e08004250c10e8805206c144001a08030e505cef0804266032c007e08009854ceeb0801e08000715756fc803a08008294ffe60802c106bc8001608007b502058c80ae08059e300084082fa0810b7d002724836619aa00004808000534a2e90802605341c00220800ddb3590a0803608082250008dc80502250dc0006080080fde29f8801e0e1224001e1654300024,
  0x94019b00002480300800097021264811c022094013e3ca2e8005a0801ebb008fa48028080993d0054fc800c080044f0052d48056080051500c710800c08010f3001b988058080025f2878c8801e080c51d0009248030080a9870011c4801e08085db000270800c080017f043c3880184f89480024080007108001a50490210018080a1410002108074067b38001e0dc5dc02b20d76180066080c3d300287c81980808dd900634c80042b35e4001204bc0000783fa410000629211c00d284126000380803ffd006bf080300805125000610803a08005514df97c801e080103f0a21208026083d3990001648226083db5f00037881d608067190015ac81bc193e64006a08015cd0bd690801408014bd0027c880280df33800183d705800140809007000580805a0800d791d26b4808a0457b800820800089080068501ac35002c0252bc003c08032ed000f4c807c080279b0028d4800c069924002a08dd800048,
  0x8051df0122d0802a02c99401f8057a8c00140803cf100a06c8004027ad4001a080c3bf000418801e0800985b47fcc80340805047002454808a21a0b00098109fa000540848121000308804c68fe20002c14e558040608b689f000054810a029158018608006110056a4804e5f4280006ade2a3c003c08022b710608c801808286b700063c800e08001990e5dd8804c038cd0001a960c4c003a0801a6b00748880120445d400ae99f738002610452400fc0e0b4c002e080069d15a6f880080b5d25d0000088066080013904ad1c800a080007f05c418802008010af002488800a0801d41010c8c80960800bdd0030a8800617c69400e6086e0f3000040809c08046c7000688831e08010730028ac80e40803119002b0c80043279e4003003146400ba21d008007e08003710df7ac801406977c004003996c0074080bc8f0009bc8010080149900e04c8048,
  0x4075cc00400276fc0026080ae6100038882b87de688015a0800d690077f4807208283450000c0801e08008bd02759480922bc520002e0802203000e4c808c080019903e864800408bb240030080002b210f9c8024083d3810003e4801408006f1002d348016118b18008c087e9bb000050808a080079d001ea48258080028d024eec802a08082df001388800c081fcff0000e080104fef00001897389000066ba624000c0534e400183b2dac0014468434004208002e7080035501c931009a2f22240054080006508002950acd1d006e179ae80084295450058208001fd08005e701237d00369a4fe0002e0725c4001e080006708000891510f9003602043c00720800359039798801e080215f00ec64806e05576000160821d430014dc800808005d100b704807008004cd00c86480e608a1c09000028801c080003b2218808054154ff80008080033b0059d8803002b108006408001c10340208018,
  0x8000a71c22f4803204253800220802c7701d1248014080206900131c801e080019901cc3080480800dc700d2a080d6a2b6dc013e0802d43016728811415dad001040801b55008e28830c91d77000060d06e40030088163b00004480060800d7948b1e880be081c2a30002ac800208611b7000028800a080708d00209480202bf144004601df280008080f689000e38803c0216b0002808022e10201c0801808004c7035fd0801e080222b000d7480120805ebb000b7080b01c80b000e20807fb500786c80380802e01005e9c807201ab78016e0800bfb0088cc816c07b2f4007202412000ae076f8c0006080003506c16880564ebcec000a080655f008c8880080809f6100054880820800061030c9c8030080095500a88482b4750a3c000c0836a0300079c804e7558d8008a075f1c000c0806bef00311c80c408658c009808448f10000dc803008237f7000cf48040977ff40008,
  0x8271a9000dc08066080771b00202c800ab8f0e004acb48e480048080e329000b18803c080030122f600801ebd6fdc0072478c60003606fc1400220806a7b016d1080500801ac9000850801c0803c010009d8803c2000005980a60804e0800a853f711c80020801c990008c080280c0d500014158ee800b42a2ba000360831a5900016c80580807087000f9c802401c464003c0800b470762cc803c0801e2f0057fc800e0eca70007008016d30027908134080b105002b5880c47b80a0007e0a5071b00000c80686587bc02f2254850014a0827e4b00048c81f20806e030018d88032080055d006d248012372a9000064ce434001808b0fc0010063e4c00800804f090007dc801e8457f8008a8d02fc00180837ed90004ac8010092f0400440841c4b00007c80168a5ac0006e0ae9ac0046080076d048be880262784dc005408002930769548034,
  0x80146f11c4e4800638dbd0002a08000610c330c80c60800301005c70800608024af00132c809e080df5b0064d8803008042f102d3e881900423d800260807033000afc802e080004712bbe080067182fc00da080177b025ae080d8064f7001501579d0004e08009fd67237483ba0800b9b01e0808060080485b0013408052042a2c00300bed64006008068c5000354801208036530047e880060e490c002a0949f800660311c40002aa5b38005408057a1007600802a096443d000014807c0755ac00180802851005f34803e2e1468003a6307d40018c3dadc000208001eb080072700f561002208036e900f0e480180810e1d0014c4804201d568002a08004fd0044ac801877b38c0062080299b005ae08010080015b08003c700bd010018080009d05be90800803a340006408004430438788020025e88002e080148d00473482760804229001110804a0804165006c14801e0800fa701e5e08030,
  0x8118270001a48084081661900042c804e0804c1b001d88822408018a700838080345a8d1800f008004250bd498808a396d74003c0800de715ca14804ada6c980016081c0c00b4024024004e08209801d408036610012c080b608004c7006e2c801c08857170000b4800e08017631f228080040815edb0003a8802c082fd590007a0802a092c57700002c800a088c0e90000a880688cbad8000a05bb84004276d2b000082c084000b41bf028008e66531c001a080099b008e58805a3967b401b608020ff001df88172080580300222c80b60802acd0122c8800a080e76100012c8002332800001c0802e1f001c98804e08002650095dc80780800c9d0d689c807a081359b0003e882aa15cabc003e5b6fd800ee082fd8300075c8140085d2bd000044801c0801fbb00210c8026352af8002408364d3000110802804aa00005a08053f30009cc803208001df0a3c48804e21c0c40028,
  0x1d4e4400660800d8b001648800c086f15b0000e08058d99830000c080011908005cb00ca69009c08003130135608008080ff71003dd08010080ca9f008490803c09de73300001880180811c230001f880680819d170003588024080059901c150802208022ed00081c802408008ef002afc802068f0740072b83480009a0a0e8d100000c802a080003d05d228803608000a7080017f0ac645013a08025130c06288618080236b02cc38800408098f50020a080061ec6b400482ad44c004a0800287106150801c031b18002a8a09b4001e08033fd01cd8880243786600012180abc001e08009e304a0408090c193e0000811111000340a015800021c1c84000408004eb1b618c806e088e6eb00004080720e6134000a08c42dd0000188050068338001c08006f1015090805c08008bf002f68806a080e89300063c802008001330800199035e95001e025eb800581477c8002487135000060d4634003c,
  0x84d3b70000ac8024080120d015c4480042f463c0036b10e5800120807d4500030c80360801d7b00bda88014140300000a052b24009c9a421400260800f31127bc8802808000fb081408800608005ab02640c8008db838400be1be880035a08002d70cd71c828ecaacd0004202cb14002c0804bb302ed5c8030024ea4004608004270dc0f880f608030a3000a74801a0800d0f242858804e08018c700b9cc8034d4ad4400080f9bcc001e08007d32439b88024036950004c065e08001a07171400d60800ae5098a1880060802429002e2c8032a6b4b8003a080136704c344801a1321a00022080151700d91480aa080f8c9000598805a08023950011cc804c1295dc00147c709c001c033b4c03c202a908040c0800c5b04e0c080120800269008724803218b458002a08089270029a4801608002d70c412880500801f750009688088915c480002,
  0x5137c00180b114c000a08014cb003708801208001f70ead44803e2883e8001018f288003208023270063448036037568011e0800d79033654833e185b700046081e36d000c9c807eaf96980024080001f69762080623d24c40042528b98010c080116909b940805c08013eb0b92e88204085c357000280801805009000100817eff0000f080325777a4003c0c3d0c000404f7dc00140866775000034802208005cf0110a0800c0802b27082398802a3a72d4001208003c7012b1080360cb10c0056044818000a080006d0349a4801e041e3800b60802b6900aa6c8576080036d00a870803a0803bd103c4a480200811d3b00116c805a0392d8002808009a321d1588020080006708000b3053e790042027d340034080103d05d1ec803202262800180812b990000e8808802929800360219fc001e1db92000360a4e85100000c807808003b900b8a480c8,
  0x159e00006a0803e7700a53c802a09b658002404dc70002403b0e8009609c5ac001808007eb004b84807208415c70000a8803c0531f0002415e5380020027f88002808008a530ec888098080555b011ee880c608009f507763c800a96ddb800146845c0000a043134004e08005ab010710800e02ca340046224148000c0800161146fd08018080241904c9e080720a47c7f00000c806008377290002f48036357750003cb47a280012080098900cabc805408003130527348008080a1ed000914801c080004f08000e3043fbd00688ec684004ca63ca4000208000710968a88046080645d0012b481220827883000178803a08085ff0088a4803e0825183000cc88028080031d00f4f8800c0800095028710804208000e508001c101d84500780800abd004434800c3300fc0012080013d142440811c080353b0650d8816c14ed1000d408012b9001568805208009e33194ac801e87cd380056,
  0x802afb0011ec805217fe800012080034702de3481405927bc003408000895277cc804e0627d800c803c8c80034067b6000860800b23005dbc803a084fcaf000060802a0c758400426f22c801100841a1300014881cc06a830005c08045770286e880121b7ae4000c0800fa1024c14800481aadc00201eb2ac003408064f1002424802608016b50cf620801608016eb2e17cc8074080041906f2e4800407eec400628dc700028008003053cd200825214811c00620474b8007002179800120816d2f002a3c802a3c714000082124700012080070904624480460800f6b0bec8080440801471006968802e0811cbd00042c806202f6c8002438fb90004605925c006608001671b1db880320800d3d04ea8480544c7074002e0803d4300285080c8081e6a1000140801204348400cc080107b00447481140814c8100086c831208095750004a8821c,
  0x80005912e6a0801e0801d8700e6f4800208014750550a0802808054fd008430808c06777800301c8238003489c97000b4086058900007880a208001370223d48014080906d0001b480d00527c4017cbdae34007c29751c007e0948900072c0917400120c05e8007a080c42d000a4c807208008e10064308042420fc4000608000b3080010f07b0210072020b54003602987001a8081d50f00030082c40272b80020162e780016080198100d71c801a080392900228880160800fa7009e1c8236b465c000060800281080031d00b855001e080004708004550d2d190024099e30000c080521f025888801c08004fd03c1e080300bc100000e0801fb50c9e6c802a0802db50130908046080452b006c54802c080019100eecc8040080485b000fcc82060823bf70000a080d2080044500907480ae709b2000407b2760000671b7dc005a0800287083760804a084b6fd0000c4825e0a0d900036,
  0x679700024be1518003c0816fc90009b0802a08000b3080013701481d0346080024b425130802a08001850333548060080103f1d502c800208007ed08bcb880360800a13002b5480108a726c00802f85c4000cc46094001801b3ac00f61aa42803de080074b00204480120e5b68002808005570357d8803201deb4000a08012b90140d08024082856d0000a880300207780038c84d88002813a3b80006a314b4000608032d1003570801e391df4001808010691e440480140800af100e50c802465ded4005e8858e800a42b433004080cb3e0000a081d7a3000fb480126b55180078080021d0800257078d0900200801ec50349188012148a2c000a0800b291a79c080360818b15000954805685aa680046641e2c001831d574001e081a0e70001b0812c033408014c16cfc0000408116ab0001c880ec06e120003a06df8c0006,
  0x8002d7011410802e08412e1000084806e0801d4b006f08803c080cb35000560804008124870002a0800287305c001e092720004e12c034001e0806e75001f48802e080013d03930c80f6080125f3cf780800e08001bb02da9c809a4c54b000140bf4580042c01d3c00062bc168002a086dbb300002c8030b89084002a02be700024cb7718000c4dfad00018080bc3b000ee0803a7eb04c000801ebcc00128435a800ae0801319001e44803c0802773006ea48142178f2000960801ab920990480383003f400762ab628013278959403b408322f1000114801208371d500052880020806c2b00bd34800c0287fc0030037864006081c22c007e1c5ef000120802d71004c0c801c080026b067ee4803208003730068b0808e086b78f00005480603107340006c4fcc8002c0c61d000060800557380e94804e0802a97040ec8800c,
  0xc5e189000004803a08002e7849978800803c9c800180806c6700060880640800d13013a40801e1748f4000c08042550045848030908034013445707c002a141a70001008000712f20508038080015d080030500f4c100780355f000360809397000404807810000612af17c80480800bcf00373c80e408080c900842c804008001a507f86c82000b94bc005e0800083058aa084140bf0e800020800e570105c4802e391ae8001e080006d08004cd036bdd0096478bf000260800097017ec48046080092b00c7c8802c059440007e040604002e7f8c78008a08003fb003b6480200658ac0060080007f04af9c800c08e555500001c80760c8730000e03902c004e36ca780088026538014601c6ac00360802ccb00da90800c0a8fe8000408007c90131d0804429b838005808008690047b8818608018d702466c84da0f952800300219a8000e082c8450002748036,
  0x34284004208c6a000269e81b400b4301744003a08000890459488152080041b0048f483a608014d533c8288024cfd800011ab8bc6c00a424a6ac002424091400160815c950001b0802a13584c014a3a38780014080031d033100804ca10b08001e08036e300c51c80120802089022338801a6b08f400041e041400680879f870000ac8066d3b190000a8f589c0042080c829001248802006e888001c02742000260820cc300082c805a6238a000540804a89000a8880660800595013ef4806a05b608003c08001913110a0806e032f8c00ae0803e6300690880dc08001fd080061f007a11001e080008b01d454856ccc629c00d0080064700288c802a3a1bf8004408003b30087a080840867837000068800c0486400060080009d056e00801e04031c001c20511c000e50c330002808007270052208024494718000e,
  0x808d0d009ee4800a080092303a5608012052134000806176c002a09cf68002208001bb00b2bc809608012c1056c28802408000b305ad20800c0811d0d000ee8802408016af001b00809208037f10054f4800a08766870000a8801408002ef0dcb20800608007cd005a1480402c7d4400141cbaac0010080006d07cfec801e080107305edd0805cb89148001e13abcc003a080045d00e8f8803c3624f00102080698900d4348096080346903ca80817408001d301cea886f8080668b00036880180823101000548800a080654b000534803e080c7c100075880340800fa32cd480800c08069650003188074080b041000280803c080001108007bb180089000a080007102dce480260802cad0b658880288e6ff8002c0802da1067d0080106dd9a00066080085d00f03c8014080136d004fc4802a2ea34800060800d130c91348024089581900004c802249a100001a080e95f001f6480640803637000cfc8012080332f05f160804201b144003c,
  0x2fd68001e08017f501040c804601ea20008a55debc001408078fb001f04800a080020b0b64908008080594b00a30081d20a617c002658be90009c16ce280010953f88009e0b111c006a0393d8000208001a307c72c80340e5eb40056080637d0058308142080933b000f3c8296080052f0061a081fc616188002a03ce04000608121eb0000d88002069fdc000cb9bf6c007e082414b00035080b8080000b2f4000801208092ab000924808c08366dd0001f4804015f99c00300b8dc40026080002b8a6808801c08436910002a0801a08010a300191c80120800905077e5880be01b084007a01a0a800060805a9d000bcc801e0232300018040c60000aaa2374000608012b3001e008008080569b001a50805a0509e400fa029a4800aa924fc403c027d1cc01aa72c0a0003008290cf000bc0812c1989e8005a,
  0x78d940001c08025cf0006188036094b8eb00000c803802f774004806e96c0046023a90006e1005dc001c080006d080009502ad8d00e408009d900de248036d87068001408012290174e0801008517eb000180816863a59001580801bd1003d0082dcbff908005e06f00c00ce088101d0000d0805810764000560822b8900109c81b4080033b15621c801e590c10004a0800859003f748006134350004c080023b0febc8803e056abc000a08001d30800565009a99000c1eff3000a808004eb003b40807a0800c5f03d684802e0464100026400f940046086688000605d23400142c4724004604c72800563e554400ae0a0c7001c61835040006080005916da488122080a585000b44811e0b4f78015808d46470000388150025418014285958400500a1f3c00160802ddf01987880262b0a5400c406549c000e,
  0x80092f2cabb4801e05dc5000160801b8300522c808007b0ac00360800851019a688208080ac27000cd8801a08003b3006c5c8090080005907acb4807e12cb6804a8483fa8005c09c8f00004080b70d000c78800c100004309033080143725f8000a08004c701f11c80720801c33012c30803820f800001c08004bd014ef8800250a7e40034095afc002054b134005e43e420002c08006550048b880ba51441400160d7f28002a3d026c00482589b400360808333000f18802a4aa114001e080121f03cac8804a08015d7000fc48060207d9400540802077000854804e0800a9301b790806408001eb13b88880f208244bd00007485683718a4001a810ac00060121880004edb3c44005208001cd00e4c08002079e74000a0821d0f000288801e08532b500008480aa02f578000a01b87c001a05e5d000524825ec00b6,
  0x80addb00193080d8b1122001ce23909c01d82969ac002408a206b0000548060088227700006c807e080314b005190801408004b100c6e8818a37bb6400ae078af80006083f7cf0001d4801408035ef003ac4806a080044500de3080080800223095a208060080078d113da0802e6e35d4000c062184003208001754f1648801c56f8b000300c26100072082baf500063c800c0804f6300045c80aa0802a8b0183a0800a080366103abcc800e6736f0001e446ecc008406b59401ea08005930047b8823a21d8240026080027708002f9007749003c0800fb50216a0804c080085f05fc28803206725c00229a59600060089c69d0000608342080042d3397748024083bca10001ec801208639310002708032020c0c0006080c221004000804008017a5079f80802493c4c800b07304a8000a03089400864c6ce8000a2301fc00060802bf3002c28800e4bcdac0048,
  0x8000a326d05480304d751c001e08003f10171308006080b8130001d4808c5f0f74007e080701f0023f08180080dc990022f08114080009508000e5534f0900580806dcf004a58805602ae24000459eb6c008c0800805045e3c800a080c18d001968800c08001df009f60801808003fb6639f0801a080854f00251c805208022e101453880060800ce5056f34803cab564c000c0732e4005a08020e700232880140858e000c60800551004054816e0800f171378b8831601c20c00320800281006d4881020c0e42500000481d433223c006408000a7658e0c800cba452400243ee4ac00140800ac1001ad480220803eef004488800830bdf800640800d87001d108036794724004e080b0e1001e18801202b764002a085a8b90002108066083726100077480420801357001e00800c120a0800027ed07c000408004630105e4800c0801475000ce4802602b378008e080cfb3003804805c080ea4d0050cc814a,
  0x8009770036d08034c41148003e0822f030002a4800a080018506e44880b415db30007a2f0564001c0805bb102e524803808011ef0023bc8064080014b08004a900daf5012c43530c01f4081aed3001c1c804c08006fb3d4ae4805008001c900d3ac801008003fb4cf374801e6296e800260801df500099480b808044ad01edbc807808085a50024e48182080139d013ef88034080013d05bc20830610c17c011c96703c00346d6c44000e083c2830001e8801c0800805c970e0805c0677480060080023b08002950079b900041fd52000440c48f8001e47dd84011a08027e3002f9880b2080013d01de1480bc0801c4f186d348066b6ee80006a0801e950287c480240800ae525041c80ae08a81930000188036084b7c0050048d0402eed52f20003002b84000943c4458002003a138002a080020b035dbc809408005290030fc801808534310002f4800601a220000c08104990004c8804e,
  0x810f69000d78804808006a3003b78801e4224a4003c040e040004ab450c002008007793c88f480a2950f0800580235c80086dbcefc001c08017e100147c804e080014b1060088134186e300150081875700143080b801d52000361968e400240b112c00f6080cec9004500803208001a302dd9480d86ffd9c04300bea9400060682800042080080f002ff480120800c731391e88014080782b00035080102430f00038080005308003011a34a10030080024b00bfc0800c38eee8004c080010723cc10800204589c003a95d9180002327ee40094343dac000e08020ff0319d0804e0685e401c09c1ecc01105871ac00ac843bac003c080e639000fcc802c0bdb7df0000048042080394100135881f2080015d03b6d480840818e290010b4800a1e9f48003002d588008007a96800dec64ffc003a0800359b812f88044,
  0x776ec0040080e23d00096c804e08129730020d080e40801a51006348803e0824c050000dc803ccc6244000a08005fb1278c08080080003505a940807e52b874000608178d5001658802a9aa4140034035184003c080007f8cf1e48104080033d60b75c80360805f09000a90822808001610f53c080b23a446c01ce031ec000083aeb90002e0811fa500096c801808004c705ec74807402e2040082323dd8009e036314008e08000bf038b2080140810a0f000748801c080159b00420080600800329004d4080a4081d857000628802a08011d12a19fc801c08021b50009cc801a080017b051b188096a810f400660fd0c000b41ec328024608075a10003a4814808000530800071309e7d00c008018e500a55480740801387001d2c8028031674002c09700c000a15e23800740800f0b00ed10806401a238000e08000b302d9ac828008000fb080010d035ea50042080034701b438806608006ad0060cc8002,
  0x8039bf00dae88036080357b026004805406366c00aa0800ad9012e00801605a924005a3b4de00098d70bf0000603034c00240c1dfc0022b3884800fc14c760007a081076300029c81cc925c440030c421ec0036080045d4c51c8805a080224b000a7480066995880066080049d0a7a848014080017f08007c900d72d0076088a98900007880a45e9ea0000604a3bc0078d82d0400f462a9cc00381fb40400a24edd1800a608cd5400d2080a8c700a248802a08c816b00003c80140803f7d00076c81ce080014bd81780803002792000fc0f91b801d8082ba090006788036080085308b6bc80680802813014504802e0800dc910ede080480800373217050801209ab5e300000c803e08044a1008cf080a802e3a0002208a9e77000024807e019f2000cc081c5ad0007c8805a04ce84002601a51800a006ae78017608005cb0241248018,
  0x8097b700031c800c7db964003603d4180018020c1801da4b761c01b6080024b05d958801c0805ed90002a080ecd889f800d00801ddb00793880500800b6f030f38808808003fd0375a880020801a35001054800a08004490196e0808008004190068e081d28d8db4008c0800853005a1c8030031cfc009444163c008a08000e508000ef116a19000e0c07e9700000480160833fe9000240800e081e3b500190480043b1f54001e2fcd600038080006d0e1950847a898234000a080375d039138810408026350378a0800608001bb080025f09cff500040800935826f8c803c0800dd50019a4803694a9b800c20800a7500eb9c820a76487000cc0816fa5001688800a089014900006c803c080aef5000d7480020800089080009d13ab79003a08019ab20c9f480240802ba9005d9c800808001a501267c80280856140014081a6d70000a4801c0800b6500bd2480664c37a000209750a001120801b230d1bd481820a4c3890000088088,
  0x6abc54005a0801393000f6080120800e8f04ce2480560809b950076f0805204e08400185fa414003008003ad3bfacc800250f01800062a9874004002a47400240803d790033cc802a080032900beb080c8ad13a0001616aa84010a0800d3d3cc620805810000291b3d5080200800101080015d019a51000c0800bc30083a880340920700006080334703d3ec8018167ba400300a27a2f00000c804418f574001654cde00008af93d0002828aa00007806eeb0003c0721c80044af83b0000c07a5a80076080346d0103d4801401d41c01c208001a31038a080480800071058bb0c0700aecf0001211c6dc001408079b70003ac8046080d9ff000528801e022fec00d2dd9118011cd2a90000be18ffcc0222080014b00c6c08018080033702073081140801a2f04b6188012080abfd00027c801823c9ac000c8d6cfc0068,
  0x860b3b000208805830a008003cc5e620000e0813ac001c08010a300acbc80c008050d5001bb483d208097b1000348802c087f7f30000d08046036234000808097f7003f94800608006cd141db88036208bdc0028080cc0d00291c830008019310a8f0c800e080aca900053080180803ad5040de0800c188e18001e0800481007bd480223d7ce8003c4fbdb0003c0802ec30089e880144b63d00036096d1c00160d5b88003211b6c4002208001eb10ed508008080363500fa60807608037070038048018080189d06ee2c80a408006d9008eac806a08b9e25000018807e03906c003208001390911688004080115f01c140816e081bb5d0003848032021980002a080210d0030f480240800f31697a3c8036080018504f6888016080c20500048c8012080002f08000b533cac9001a0800151080022d00c5a500b40801855000ddc803c0819d290016b4806608044db0052a880cc08004b154cd3080100830e9f0002d085484229000016,
  0x863a69000264800804bde400640d892400a8080187f0336e480021028200046084562900005480aa080067f421ac080660805cd100065c806a3751e00002080d5ef00429480a6082bae900093080ba080073722af7c826a080452b00ac388192080a4ed0001bc807e7a70d800180800557430098802c7ca4a0004808000a708005bf0228d1001c0808639000c1880ce0801777004a6c807608001330431d0804208199550017f4800201cb38001e043bd4004608000a3030fc08002aaa1b40066080156b0f8f3080420a0d5c000a0273a8009823df5801140fbc0001c80801d41023b3080ae86bc04001808ddfb900004481060800e6b17c298802608004eb01ac24824c08124bd00049c80a006ffcc003608174d30025c8803608007610c0cb48006080050902b47080c8069d40002e13e2dc00202044e4000a0800959290550800c6ab0180024081d72b0004b0800e08205b500121c8006,
  0x918b6b000010801008002e3a66d1080060811a3b0002c480ea08000b50a55d080484be2e000a8389850000c080364d030d68804e73df4c00180801d5d000ef4804408006a10063ec810208031450021a082a0d08fe000160806c6500996c8002075b50004208015650098e4800c0839bbd000134802804a1fc006007d8440084213c0c011c080020b08002cf0225bd0096269278004008033cb008118800e1867dc0042080933b0014a8802241b22400602488740020080011b14fadc8048080028d01a56480a6081ba250000a880480800f471c9008801e37ed44000c0801ff30a28048066080cdc10020b88242080166f00737c80101000ec002cda2114004c985c14018c0818cfb00147c813a07b238016e0800287051d6c81bc080006b282d84803402f72400c008003cb0350c480080800b6f2c845480300587840042131768001cae37e0002615ea8c0004,
  0xd0c40400b40802a250bd08480142b93840028080116914e7c48012231e28002608067370053ec8048612d94001c0a39d4004208026cb001ce0803608023dd00159c801e07e5e800020800d3f001ff480d0080157d11e8e4807a080025107a12081ba1a475c009208015411118d88430080022d3199f8802c0815749000c70800a0580bc00080b38640016545340004208075f5000ec4800e08000ef0ed820803a065a0c001e0a51b0004851cc60001a08001a501f93c802208917a5000048812c11a510009e363004000a08000615991c080080300700078044fc0000c080f48b0007d880420685ac0064085524015e293260015a08122110004d482ae08455f9000190801c0ca6c80014080006508001cd0740f10060023770009a08002cf14a9b4800208011a501b968801e21648400fc080683b0194fc8034080002b0b2d948050080060d02406480c6,
  0x8e5b0d0000208088477bd0000e08198d30000f4800a01dee0001e08384a70001d480a22c6820001e1bd88400186f267c0018080019900e4e480180a0fa400120800f5903b5b0805408032b30006a8803008000e5080021d10fa29001a3115ac001e0803af30007d880520afadc001e080007f02e33880f208013c30f405481c2360c1000300801feb00ded0803a08003b31825d48006080042d0092d0816e03735c00180880e73000084801208001a301f62080660800167028464800e19a9f8007008011470011588050049a98000427e790002c04d948001e075ca4000a0801525005a188006ba987c00320800347023558801008003d10e42288012036d8c000c08022bd009bdc804808006bb0026c4800c08003050cc12c80900803a1300180c804201f1700006b2df04005008009230a9204801608015491b1c38804208003df5d894c801831dba400380800a31b971cc807c,
  0x48b64c0048080280d024354801403103c00120ff2f800460802a13000834806802372c00820805bc9001a8880c808005091577a8801e0f61c4002e08000c7018f60804408002590372988150084950b00009884c8542038005a0800c6d14998c800c080032900b84c801e080085102eea08040633ea0001e03d5b4007e7735080090080099b065b98808a2d47ac000234e23000040866df1000048808cc50c50000a023ae400360800161080025902d5d100a808000610800071041a01000e8d91840006080014b01e578805809dae8007a080133700184c80160803b9b0026b8807a026a8c001c6083f4006c0808f8d001734803c0800e75003da4801802885400064d11b0000c75f88800303a72f8010408932410000508078085e5e90000a082a008e1e2100002082e2081806b0002bc80720800dd5101098801803f208008208125c9000e94802a080098506e9108008,
  0x8017a52b5b7480c6118c00000c315da8003694f244003a9a366800420b7e4c0036080002508004bd1665d9002a0d66bc0030080033d1508f4806c08000df015d74801808002870db12c813e5c33a0007808299e900015080140e7008004e02998c00640804789018984831a33caf00004cc4758002c3fd570003a0861d3f00003c812c08bb61500003c80c2080055100a88080ba080065b14198c80ae08070c700047080600809031005410809a25bdec003608002a120f4f08096086e9f30001148014417e8c0006080bd610001f0801007fe9000206c10f000462d4b2400780449dc00080805921009bb4805a027f100040080f0170025b08626080094f2f540c802208004810032408024081b4d9000228805628b544004e081ddd7000a708078080ed2f0001c0804608001af46047c80200c4f8390000048024080413300346c8066464660000a02ab9400e4,
  0x800281080050900759d001a0809113001a6880488ae72800300800e5d1781a88022b9a6240008163c5400781d5c4c005259d360002408018c10620e8802a529ecc00500668fc00065c7928006008058970031288012080487901b2fc800a08003a1014ee0802a080c3c7004224803c0805789002664817c080062b002aec8292080113900b77883201aa5f800eec82a9400a80804b4902fde480027d5e38004008217f9000498806208001c101feac800a080018d024690803e02720c007c080010100decc801403b87c000a0b13c0000e38fc440024080766f00130c80067fd770000a08008e9002dfc804a0801d9f02e8e8802e080af9f0042fc806e080260b0257f08028080157f001e60824c081374d000228823c024110002808022ed007a40807e01feb4002a08004b1006b7080d40202b8000aabce7c00fe08211c7000c28800c081567700032080fc08036cd000868804e,
  0x6b060008208b00d500002480240800b9b0220ec800c1524fc00966fb4f0001408060bf01b4a8801602cd84004e08262430002a0802034f06000760801543000fe48092080bfe30003d08004080187700097880e408004c106e640802c08058ff002528803a10fca4002608002090f1298802a47eb940010120f54001e0800175051a9880a40800805098d10808ed32abc040a081dc6b00010080d80800b99001790805e080240b0008c4808c080019102771c807c081ab09000dec810408044090098ec800a168a680044367220003608007372e4abc802e0814e4900034880fe0a7efc00e20800b57007a58805c2baae000522514840006080023300b6d08020908110008282b30c00960808c9f001380804408007db009e4883d603b76c00080802531000a64800a0801a89002f588002035b3c003a054e70004409b6a8004c0800aa9002910804213f68c0090,
  0x3b027000066ff4b4011208000ad87bb20803c89e128001e0800257160f7480380a972c00520811be1000378804208000470c5acc802a080132d120c0080500802665025b208022080006b32f0c4805008086e900398c803008008c323cc8c81ba31ee28000e086609b0001248228056144030c0c4b4400664733d8007eb99444004c7afc1c001e08008a5006558801e0804f81000e1c8030080074500f5f480780809539008244800601b09000a402fc080028080048b53f23880300da95800180800755003798804a080599f003ecc8028a2534c001483548400481d59fc008e0800e2f05c730807e08004690d7ae4800679e738004e04cc2c00020802b6d033da88024081e521000be0801c08008bd1a4df8806608006790032dc82600803eb9019acc80ac07b71400f00a880400f25063c0004204b6d400a009f06c00184b0cb400b6,
  0x2e1a6801ceb1c13c004e080109d0013d082be079c8400c0080f36700121c80161603f8008608009a91c6c348004434fdc00486e2464002c03ebe400340800af315e49c800c08aa81900005480307b753c008a081dad7000678804291f34400a808002a500a8548096388c08011408005650044d080200800d8d00721080300802051002930800c080f5470007a8801c1717800036080220300086480240435b4003e087a0b900005080d0028a10009630d4ac003e073d48004e5c4efc00366faa00001c0801837000f78802a05e80c00f0085e3c030e91c35803d208069b50158b48034634d4c001208008ef003cd8801a0a9324003c07ca14000608000a708002d70d7171004c0806817006e2880080621e8004208001eb00884c80b2080089f00f600800c08030df07ccf8801a0800de5003e44804602e15800120800823001e24801a,
  0x1123f8063630c12c0012080263b0a35a8804a367594000a0800595010ec0803832b3300010d9dd300056080004908001750e59fd000c0802f270098848060c5fdc400365615c0000c3084b800040913e0005cb2dc48001c0800067027690801e0800185026514805a08002ef0066c08024080a6b5004008801a08007573ebc3c803c0804f8500071c800c082d4b70000bc805a0d5c80013c0800071048d08802408007370042c080780811b3100015080140801edd002a28822608007734c130481440800c9d00984c809801b2ec0076080049300a2d8801aab2f2c01d467abcc002a080060d0050188004080b33f000d808072129f2400660800029080003d98ec51003619f1940006080265300aae880740800653004f10800408510e90001f880568ae92c0064080009509702c803003c63c005a08016ed00306080aa081b81100103c8028080015b00ae0c801a10000650d3f4880880806d0f0018d88008,
  0x801feb00070480d60916c95000018801a01f77400c40802a1d09bf648036080078b03b7c0801408002e31bcd888150230b1800780803fe904ea48804608086210002948044a601cc000401f1c4001e82da90009e080832100f80c80361ede68005408c010d000020800c2b93780048080c9af000148800c06e56000287c4310003c088c0810001088006080049d09af7483aa01fe38000a9e697c000c08009052ae34c803e0800a7500211080641c35a800a803a368039c02e3800044072518001e04b86c00ac0faf5c00120afd4000080813b61000af0800c03e768006408002b3ab17708020b4c37000181913e000340800dfd00a848801e080bb6d0042cc801e08004e1006900806e0a0529b00001480120807d3b000400802a0cf40400340646ec009208003fb2622e08022318bf400b67ef050004e0829e0900034c80ee,
  0x80463d0383e8812210000138f5bf480286fd2e4008c5816bc000c2b910c000a080007f06f9f0804e04dd54001470a72c001008009a323bf148080081fd41000094830c0450f4010c0847a410001a48096083455b000870804a080013705f45c805e082cc0b000180803c0807735005dd880564efc040010051fcc0032081102d002be88004080089b25e2d080120d233c00380870f790000a4800c169d9c00282ba37c000c0c1dc400480801b7304f134801e080015d013770810a027a4c00f0080030500709481240800935001854801a01b680000a13f8b4002a20eab800661147a4001e08009430d96508030080028d06ba3080d40804cfd042178804cc473d000381b5c00023e08152630003e4821e0823cab000e38805e11d96c004a080156b0010d8801e080146b0fb1a4802a0800a9900be28802a0f455c00283cec1c0012049f200086,
  0x246f4002e083a0730000f0809e2a26d4017e08001750688f88174080080f16d850801a080092b4c9034801e0980e23000020800c142c8800a808000650a8808802ab42ddc00642b104c003008011c50037a481d6067150000636e594002465109400820817a13001f688032080360700aec480540807859001814805403dce4002e080028d00da88801e08005fb009f6c8072080006b080007f08698900d8080015100cd9880140800373056b90803c08075bb0006f8806a0800ad901d6dc803041cde400f60801543022bd88260926d88004e08009fd64c5bc80480caf9c00a60800a1f0056a0805a0203ac002a08368f900052881b806d7680028080023b1e2418817c08003df0145a0803a080435700078c800e0b8df0002a658b7c00b40800fa7001724801e0800359028358801808335470004e8804c0803ea100057080ba080016710bd8c804eb58900001828437002c602bf54002e,
  0x800f470d84a080d2100cac01ec083d69700013c80240816ba100034481d2080006b06fd9880ae2ced64004a02c15800640809f4300084081283f21b00066080032b014d5c802a08000b362d61080d008009350161708050084191d00019080225a971400082f0e3400240806037015334807e761438005a02edcc001208af1d700002080120801c2d002ecc801c081c27f0000e480780885b4001eaabf08002a032e7400720801091004f2081c20801f750127d484020800e3b0091c8808c084e91f00014080469d5fe400120801aff15b130801418a2880006083f9c00a0516c0c00a40887cd30000c4800a6c47400024020f8800180803707003678803874d578000a6b34e4013a0800ce30b7a108066080064d57c86c803cd12b94006608099c700674080a00e5680003e080534b005e6c8196325a28000c87b1c00014080307d0103588066,
  0x63654003208000ef08001254a44790054080052f0035f080de04237c00903fa77400d208008bd1aa35081060257c4018e080160701ff288036192af4003c2f6c74001c081be53000384806209eba5300000880400894b4d00004880064091dc002412b0040032578a700078086d3630001c0803a06ce7c010a08002690f7a78803c062ec0001608012cd0d0764800c080b43500516c803c02bfa4005c0802c93000b8c803c01aaac002e08000b308002650faa29006c080010104026085420801dd7004d14807c9b774401a60258c80018080433900105880040380a0000e9e9144000a096310f000030807e0802335000e04803208009ef948050800a080016f23a804802a04cba8004a080877f00b21c800a10848000420801ba7000c6c801e080002508000fb2538c1008408005cb20b4b880840800a13015c908012080298300f2f48008080035f05602c8012031c78005e0802359004d4c809e,
  0x80069d0ab4e481f60e268000f205cc2c00340800805003b64800e08007c30779d8801e081120d000b74802a2445c8006415c84000080800e3b01d1708040080bfb90004508008080358d00046080360804c3300043c8022080dd9b0025b082a202d2ec001608019b1001500801e080a9bb0044dc806e188d5800180801e17001438804c104ee0007808007eb4827308068a6c4600040083b53700012081fa08016a900220c81e00844340004080078d005124801208010fd0087008030080151f03276080540811f59000138803208002c51956bc806a08001910a2b40803e1ead0c0012082d7730000e080d802afb000120ee7d4004610704000081bdc30002801bc60005c01c3a800160815e990018fc802c19390400040b163c007419df6c005208002830159f08012080296f010d0480205029cc0076080271900aa4080f6080377f06b96481bc0809b1d00573c80f0,
  0x8005951963d480380d454c004808008c3006a54808218cb58002608016f90278748042030e48001c080a52b00042081fa0d6d54016018d314026c0800d2100e90c80e80800fa1048d2c8062080029300578080303b8420006a051ce40012080071f679cc880140eb9000048080288102399080540b241800a056a7f80092080015172a5bc805a0832ae90000b0807209bb1c00100801de113c76480061480200054039f18003697c0440014677c3c006408392ff00015c823c080a0750067ac81fc039c84006802529403460800f6700d4d0805c0817deb001708801c01cf20002c0802cff000638807c092e58b000030801e8436fc003645abd8001a0230740036756e98003a08004bd382a34802a0819de1000180801201b86400088aa60c002a081d8a9000c088012080c38300092c805a080106903cb60803c08002f501cce8801e,
  0x8ae5b900002c824a486cf0000e8185fc0012047b9000a00803b2d001bf08012061bfc003e4f2ad000162ee54c0012080340f0007e08060087338d000060809c08000a70387a8807e7eae3c018808023c503baf480580264e40014021c64005e6a93c80024080003b049d40800c08ef7ad0000188014080026b3cfe0080467f293c001a0804577000440802a0800593002fbc8054080036d03d19c800a17fe50000606e9c4004e09a9c8002030e648032a0802beb05972c802a08000b30fffe0806408678e9000048803c0803b8900e52080441538f801303570d801160363f402a408001cf0197ac80180804d330007148012080015d00e0108090081e6b9000450804a08007e10d585c800a080026508006ad00931900500800683008698801e03197c00160808fef001fe0801e0800b0300189c80bc0813a570004f480160800049348000800e080037306ada48006047ab80016,
  0x370d70004a01c7cc0004080036d00b184803c40c2e400a40800d872a31fc80c0457a5c0030080085100380c80280802063000c24803e5c0428003c82421000240800c318d2bd8803408009e37153808002087f18d0000f4801c0609fc00966067f8002a080094d01fc8c80240800175009c54803e042d000010080001f28b7e0802a0b5cd40018080538f00e784800e03c940011e02d45c007218f360001e10b1bc03c00800c2500f08481620801da500402080840800fef008268803220833c0054083dda500034480b41045cc0004082356100060c808408000c508003cb065f3500447c8b3c0076080074f005820805c082cc15000478801c080074b004fb080200a9730001e081a4fd0006d48024405cd40042083d82b0001588042222554004603b53800264fdf5c00160800d810a51e080184160d0001e837114001a080914f00d340828e,
  0xb5f9800e01738580276083e69500012484382476cc000a08001cf1694e880660801105002814800c080127d3b223c8042d02ae0002c080016700afa8801c080002b08000711d6731007a02773c001c0b8524001e085eb85000078803c3727b0006e087251d00008c80046abbdc001e177090003208085b700254c80120800e5919c0d88096740da4003a080325902fb98809008007ed002c288054d8f5a0000e0807a4b00142c81c80801e950cdcf4800ad9b720012e381a1c002a08025f901dc30803008c2d7f00005080660800b57001cc4808a0cdcd00046080326b0045248012da94c0000c082192f0009d88036021564004e080016f08007cd010b610024025b18001827697800140800923001e80806615221c0004062b8c0038080d3a5004afc80c6aac87004c20800d2d8730d48028348c6c004e08066b5001440800608022250067bc80380809cbf00bbe4800a,
  0x80162500143481e808001f70b493480940800a63212fdc807a031700002e0801b4700fbc48014080003505509c802e0800259012360801a080215b004e5c806408008ad1b0d1480c608f7c31000048812e0b028400a0080136d00558c803c31e714003208238450004608022c8ab34000808019a3000bec805a3cff5800120810c3d000154800a3539a0001808001c901155080240260e8002c081d64d0000d080240a7f0804a43d348000ae0802eb100da74800a080650b0017d080121f890c003c080004774877c803608033a1001c688014081ce730001a080100a53c0000808009f70137f0806407d1a80024080b6b100036080e46fa3080014046810001c080010d22de6880269adda400ba0fe278003c7210400022080796700057c800c0808d41000834800c080e6bd000354807e08040610007b08066081f4210000b4806c080011501bf0c805a080d29d0013f8803e1840340022,
  0x80036d2a2ec88006082140f0000848006083777700009080a8080015d82350080c676df7c001201a3d0004a0800f4f004814809608002a502f8908012100021d0182a4804608021b5000d20801e080c2b300693c804e82c24800a2918084006206ee00046208001f300a9248066080094f089bf0800a0804d8d000d8c8030040d94003ec5fc8000a608144ad0002ac800c180000708001153039b500120e269800182f9c880030080061f54e778802a0800acf003aa48024080ecc30000fc800601d04000320801025093754805e037920004a649dec000a0dee8800264d85dc001c0a7630500000c804a08042230056208034822c48000605c10c003e080330700c4d0800a02d96c0002d961480132080351d0154b480340806dcf00bb7480140800b7b081adc801c0800755017214801808006790681fc808a023f58019a024a94008a080049da298608058051ab00042,
  0x801993003d9880480800065829f388068080a1ed0001788120a1654801f0080050b4080d88020148688003a0800581003bdc8006080cbd50007c8801a68266c002a094c621000010804e023794003c08095cf0048bc83542d12c400700e8a64004408010f100f7c4801208006a30646b8808208000f108003cb00f0b500da3bab9000704058d0003209379ed000014800a0800949004f38806e08001c908acdc800408231cd000084808a348ea000562d10e4004caf8d44000808004090316cc802819506c000c2ee9b4005a080a9df001a10803808062dd0044c080706a902000b408039290064f880b408005cf010e9080200be7900180080099b03adb082620801db30c4c2c80920aeb0fb000008809c262730002895b32002840800c0b020c48803c0ab6a000a6080629b00c33c805049300400165df678000802d4d8000c080997d00bb6080700800e2136cb40806c,
  0x10000078cbcc8c06c08047890009f0806c03b35800080491a800220801391000b9480300800fa306ce9480320edb20002a37a414003408565f10000cc801a05e790000c1b0298004c080376101cbc0800e0c5cafd0000048042080037302e8a0800c0832d970003e880e426d8c003602d3100021c0801bf70043b8805808000b5080077301abf9008c08000e908003fd027b01001c08025bd014ec880180800329027ac8800ccfa380004e0884bbf000144802a0801d71002cd0804a080503f00043c801e08002774e5b40801608013d521ff0c808a97e480004a514f0c00840760dc00f47ca1fc003e01d380003a55d1cc00380800f5b00106c802e0802513019140803cd7935800fc080017500e31082a649fe6c003e08005c9077828801208000c10e87ec802808064430004ec800e75b9d8008202a17400080803a1301709c808a0801609013e70809a046b6c00080800053104bfc806a,
  0x800c89051ee8801808006a3004488802a08004d5011db48008080a97f000c0480900814c230000c48048dae96c000a080206500f090803c08006170024d8802603ba64005208008f506a0f880c60a72c8f00000c80560800199080045d00e23100428a13fc00b208007bb006198823a0804f250006b4802a02946003063bb92c00660805f330008e8802c42be10002eb470bc001801a8d400062f9298005413437000080ac960003c0806ffd000388800c257590002e07641c00140822dc5000154801602dae0003e080582700d16c801209fe800042051c2c004c18b754009e0816121001358813207a3e40016089ad9b0000788080be4d28004c08002934ba8008050080142f000ce0827648d094028033d80c013a01bb0000b8080006d080033b0233d1006c08001f757ffa8803c16cec0000c080099b0097c8801e610f5c005c080949700667c8046,
  0x5f478002a08000e501b4bc800e01f91800e205cd240036080112d002568800c0805189002580801e08006d300819c801208016a903a1a080381fb5f00024a3df6800400823b8d00067880ae173d0c002a0800b1500aa28801e02259c004a0efcd8002210f794003c0800f6b1a4444806602076000020574b4003408014e31d8524806005e704003c22ee1c006201b27801d808004ff546708813a0819993000844802e08031db00610880ea08008230addfc8164090b3c0066090d89100001081060800b51028b84801a08003775f90b0801608008db00228c801a080018500ad308048037be0001608077ad004e3c8038080202908e5dc80ca6a0b3001560370ec005a4bf570001ea3b0e400320800293013a50804e0800e5d0285648186080480b001568824619ae5400e2080003d041958808c080013300bde08006027bd400040ab0840042,
  0x80adc300563480660817fcb000d20802a08000c102f30480029b973800600674a8006c3ece1000040801777002fe88020080ae490001e88028080048b03d758808a080076187ac5c80200835275000044802808005f3045b34806008000111df5ec83e046f5f4017a08014d501c480816c06085800440802eeb03ba2080060839db70004cc80520800107018330802a0e801400200800dfd00166480ae080020b008a8080040800191080064100910900601a15b800360802a4f02dc848032261988006a0800463011e14809242d070001008010512715f0804e0800049336ffc80028020f001260f5edc002e0800ef90028c8804a08083c0040037134003e08018ad05fca8808ecd299c000208d5a8004c08042850012c081101d9560020808008e10a0890810a080068303457c80d80809df1008a1c8108049664009c08022e103143c8028080011b04cf8c801a080e87500208080466e4e3400de,
  0x4c26c009c6d3d4c004e080071393caf8802028a368008a080063d027ab4801e024f58003a0800e9b040a4c8084080222b000c9c805605e0c0007808695590001d081960800a13006b6480e634a948029a0778e400fc1e001c005a08000e3055cd8804c8cc5e000ae0804d6501044c800608005030032b8800c080cfef002760800c07a9e8002a08022e5033cb4809c321c0c002a08001d37a4d08805a080013701f8b4800c2222c400680805a4d007e14807230d41800100801a6b00b5c88002080158f163b04802adc99f001c80800f5b001ee080100cd440001a0800d55003ebc801e1add3000cc0800ffb03a918804e080089f05c4ac80423840980048080018d6a484880d6d1517c0012080186700517880e40800821006bd0833cce55a80086043b040060080729500a15c802208053870003188002181b1c005a08122530002908006075ddc001c,
  0x24141800540801231026900809408018430228d8804201ed2c00140bfe31b0000048078b3870c002a0802965020788804608001eb012c3c801808007273b93dc80b00803235003764800c0807e6b0002ec80580803d21001c5c80140804609022a9c84e00800f59009f9481c20804c8d0004e880540800053080062f074571001c0800115080098f00e359005411b77000126e64fc00920a248800240804c73029d80804008004554f680080660805d4f0094d4800c3554dc004e0801541018d8080680803517000ad08088080264b0c71a08030028740001e080023b0e3c94801a1e97700024080004f10ca9880280800af10905888066551bd400140803afd00626c84900800ab50890948198080005908002d703576d004a0427600048080737f012df0806a2800003896214c01e08012371935c0802c8d47c8000602c074001eb31be0001e08008dd11ff6c80480804ee9000c7480281630d40006082d4190009a8803c0800185924180805a,
  0x80694700146880ea080250103680c8376080ba170003a8809602ab7c009008012df00243c800cbca3e400080803b9b0013348006357f38007c0800313d17a20801e08044510076bc80201092a4007c080135d0109ec802c55447c001c080011931185c80323036f80018081047b0058a880180b1758000c0801a11000dc08030080020900aa60803c7809c8009c2c08f000b808008f5199a4081922a36cc00f80800a313d91bc85f207b0480018054ac8001808003470697688036062f640002196948000608ae6c00962f8b40002208002e7053f6480140a12cc000608000470800095042429001cd0bf3000020e90d40016080005308002c5078ea1000208026050014fc8046d944300018080009d0337e0803807e9b000220804b7700081c801a0807507002c088042080191500259480be0dfea80018068838000ead7db4008e080002507c8308014,
  0x8002dd412c74803c0802da1005a3c80122fb128003e02c59c0012093630d00003880d208001f376772c83360801247046078801e080a1b7005a8c80300586cc00400800151755afc800801b8140154080031300576c800e080018d22a19880100800161975d38804830e748009ead942c0046080b5730004b08084019e48001e5e29fc003c080364f0016ec80742935840004080293f0188dc803c081de15001a94800c03140400061038a8008a080fabb0005ac80de0993180068080d459000238801c4bf150006e080299b019b74815c01e2bc00c0040b7c019008003fd018d2c803009dbfc0008082faef000544800a080091d00397880020800a9f54f7cc80163dcb18007e08030550081e4800c03e274009e08023350713088010080002f08000e30b0ad9001e30b3040054087315d0000e4802a0eed40001811cbb0006e0801d09069454804e080042d004a088060,
  0xe18240006080040f1f19f0803a08009f70047c4807a31496802b6080311900938480240814495003aa48018027a44006e5036f8025012ce8800b6976ce4000c65b9340004081fdf90002c4807801e7d4001a08017e900e8b880047f3c500002080dcbd0003ac80280800c613528fc80bc08090df000b24802e08000431d5638809e117fac004604ba20020621a91c00120a0d3000247e12f800300c29c80034067da000060805d1900a62c800808003b902324c80b816788c015c0800241031efc83a2080a03f0036d8800c061b000014080e197007798802a0801ab902e4d4801801f06c000a0a4f40006696fc6c007a154e80000c0823f77000658806005c878001c08011630374d080e0080a9bb004310809c08018550034b8816808010e7005dc88018378d58004c08009c700e16080d2082580b00051c80060865a970002108006,
  0x8f0224002a080fe090000e8800a08010c1038bec801a0800191842bf0802808017d50871e08068b3a0d002580827a370000e080720802263000a4c8048043864003a0bd28800c00232f800f008000610cded8800808044290159b8800c42d5b000e40800139076c48802e0802cb3000b948024080002b08000f105ca6d00080866cb90000a48006725ba80058188808004e0b528400fe1b482000580800e5930ef1081dc08016e50e3c08802808001330187c8802a080f38b0001a4801808003010dd7cc806c08021c100f1ec801480c0a4005a027c100030081a3570005f080540c22d803f6080153d03c944805207e1f8006c1659c000060818055000174806c080151136b2d480da084dd8f0003988034024840005024bde000a608021af075d5c801e08000e308003550258d9001a08089f500023c801e080098f01cb68800608668c00224f261800bad6985400365bbb28000e,
  0x8011e7201a9c800a080eacb000750800208003a905a19c80103199bc0012080a5430091f88018080443f010f3880320438f400100800fa1002394804808000ef05265c80025e5f2000249e5ee8000a09486f900000c80420800869009c00817008024df0009e0825e0b704c00100800c5b004b6c804e4aae5800120800529a23c6c800e080091d354cf8802251da7c003c0801a1700735c805a091a6f1000018800c0800047080008b0b2021000208aab4004808046f900d59480060811117000dc080160800bcb0590ac800204751000820834a0b0000848078080708d002bbc800608116fb000ff08008080019901790081140bd50800884d82a802c00800097079cd8805a081542b0001fc802240ea5000908cffd0001e7aa174002a08001f308002e70209a100240800c9d4ffa88802a08013bb00fa748056080fa5b000f8880100800199061338804e336a5c003208037070011d880a801b41801063068f400c8,
  0x800c95004820801c164bf800320800f47178694800a5df39000020801931001424801e080021d00f130801008491990001b0803208000b32e735c800c7c2dc4015608000e908002390433d9003a0344f4005aa86240000e08003590358ac805a0801a3f056f5080360802f4504a12c801836205c02f405d1dc03ea0fe85800300805d95002c988052085c72b00003c801e08007db0381a8801408087a9000730803407c908003c771f90000c038e9800720800a81008664800627d9c8000801d7c800d208005650278d4802a0a4fc0001808000e97020d08036080357106d58c80164ff368001a08005170b0fa4800a080121d159c308012080029559f88c80780817aa30002c480de080299b0010e0800e429bec013c1c28340174024fe40332d2dc00021008091990010a0802e2de064000e311ee8000a0309fc00020806db1000910801202564c0054,
  0x5ec54001e08000df417da0800463f978004210b774013e118e48001e0805b4b000f54804208005db060eb8805a080783d000324806808b59f100004c80ba08019ab00e6e080463c6a740008081f5cd00011c804c4dc5bc00420805d3d003be88014032740006a100554004e080018d0905d0802008022e10160d0803a09c71400540801069398a9c80080800c3101084c800c4f41ac0030087350d000104808407fc7c001c977afc0078080c18b0003fc80180800e7d0ec82c808a080033d01cb78806c080003b08000676f68a10012243b9400480653c4003c080016f023eec803c04a22c0036218730002c080002f9a48d88010021258005410f5f000320800a570aafbc81960800a39001b60845608008db0d880480060800a63b69ce8806c0343b0004812b4c0002a17dc6c001e0806d930002708026080008303244c802808014b700155480440801a9302264c8036,
  0x3ea0bc0030083aad500005c802e0800eb100a830806c0800209080021d0817f900320805507024c8c801c11072400120801ba70012a8801e0800251006bdc80388db9240022080d2f1000558800601b324004208006bb003138801e02925c000208009fdd739c881c2042ae400520230100008080201d0c808080b4c5a4480016080402104bc0c804e63c1b0008a08143fb00021c80da0ca618009615adcc019c1cafac00b64a5198004e0baff400461c539001c40dc7180292080015b02f5bc804e03c13800540801d3900f4e0803c08015f700196880380800abd00c658800a08020b90022a4801e14c9880006080130d00c6cc800e08bccfb0000408006080287503a57480600f7ae4001c0a4eeff00000c80b001f5dc001003be5c004a080445100072880040801f0f001260809c082c729000318806e08039ef0225d480e20803e650167888188526558040e,
  0x806209000f6c801808016f90078cc800e34fb58004850dff8004038959800920814ab30003148060080d58b00026c801c970494003c0800089175ac480020800ddb00b6808064098418002c080033754cf2080460800e172a467480361e04c80042080392902dffc80bc0801f1b000a7c813808dfc1b00004c8010080bf0b00021c808409af4404980828b7d000204805608004e10039c8804208545e30001cc8028080044906af2c804408056f3000544802215037801740802291004b908044080118d002498804e5fb2ac002208082850003d880320800b8d0824b4802446c274003603f8b0002e08000354e89dc806c06ae24002a08003052bbc1880c00802ddf025bd880b0081368006002150806b408516000041a61d8002692375c0052029c5800068fa2dc000e0298c000040612a8000608079d5004cec802408004551ebe14801ecb4af8006e,
  0x80040f01446c800c08005ab0121bc80fe08016e10ebbd080240801d89002668804e080228500639482c408020ab000d3481f20801c8b001e20800c63d0a8002a08016e50052c480060800da300689880460803c5301a6c4803c88d3ac00420800a9309b160803219e5a4007e12b60000160225540012080007f04da30809e0782740018080c17300028c8214128b14001808008f90047c4801e080003d06b8b0802a080017b00af8c80440f282400542489cc007e0801ab9001f7080640f5ce800540342c0001e0a9770700000c8026d5ccf8001601f1ac0038be2a4c006a080010f08001372fdb890038081509b000118803c7440a00102032cd4000a0802441005e688024157380004208008bf82b39c803c0806b2700120c827608000430a5168832a08002f9099a5c822a22d1d000060801f490015a4801e039c380030416a38000a9510cc002cab30f40034,
  0x815b8900010480403fe25c000e1962c800160d157400080800f6700aebc807e08007c9279310803a08005d500b4248012417378005a1c73ac005ac6bb50001e0800d1f0033cc801808001259efcf4808a08007c36f0930800203f524009c06322c00b23aa2b000ae1554e4023c0c832402f26318a8000e080eec900522480340800cbb001c14803c07d1e40042080831b000bb8805a080bdd10016bc80085af5a40018c2c18c003c08294310001fc803025d56400660801337188a4080d222363c000a1adf1800742afaa0007e08041cb0071bc8006080009d08000c57c3739001c473ca0009208075eb001774801c6ccc54008a368fd000de08865c00440801ead014b048066080023b0321a0801cc0f82801860800481244e24800e080033b00818080040812f4f000d08810808165f700022880620804db10042a4803a028d100036,
  0x80036d022c00803a080913d000774817a0811ca5000168818808002cf1224588012080023308003d700e09d004e0807019000ba88006083637300034c81140eaac40232080b6b3002b508014045b480114080298f00f560806408001f3007ed880020808981008e6c8012081315d0010d0804627b9040048080009504b74480140800bb9004844800a083aed1000348802604fdec00046f780c00ba7f461000b4173b6800240800b2d0094e0806c7a57e8001435de200006b4b4ac0018080051b0065d4802e08043b5002478800208001a329750c8036081468700030880240810aa50007d080a802578000780cc6d001f6082e75d00099c8002080102b0020e080065743040036471b080006080060d010cc480180803c4f00aa5c807e08000c7271030802208003b9040f8c81560800bf528b30082f6080184301376c81aa080131900ca408018080a65100421080100b0430000c0ac0f8002c08026dd06b500807e,
  0xbe0f802060800dfd01183c800a08011fb00b0b8807202445c002c181acc002408b5640042080003509407080480a80a0002432a77800185b7b580028080013300d3f8802a0f07ec007e0800c2500e268801e04176c004e0cf510002a0804c0f0014dc8050084bf710001cc8096080296f0067708292b4483c00380802beb00059c802e0695a000360801dd703f7d4809c08000ef080013701890d002a3a4748005c0800d3f188f5081d208bc07700003c80480803f7d00b9948008080064701686480a0080146f1421ac8014080017508001df016e2d0052080290300e1608192080db17001764808c08b57d100004c80223fe160000c1ebec800662daac400020e2d78006c080006b06c5e080300800e4b018b008018080245f0007708010080332f02dc30802c08008f50022b8801e02749c00060809f7700ce90803c418e08000c08007510e88808046080092b01e54c802666bdb80054,
  0x807e43000408802a27de6c001a080c029008e30800c6621b8000622475c000a4070280038084a58b0000388058081cbdf0012d880381d1ef8001e0804f07014234804008c8a4000269be480040080004704eb288024086c25d000120808a0802b550007a483a44181fc00760804739044538801a247f240018080357d001774805a2a194000820590f4030e08082df0084a080220801345000ffc80920800d8511a6288012023cd40016336a68003c17de7000261f34a400060802203000a58800c0800e211d3f80801c7544b8006e08001eb01f76c802e344d9000c208462250000d480280801727000fcc804abf2ac8000c080155f02a050804c1cea08001e08157450000b4803602e5f00068038980025c080007108000a704705902d0081d5d500040880324f6874004608004ff02adf88014074b9000120f643c0096cf72400034,
  0x805a4d00d8cc803e0f92f80048080065b003f28804c080103d0040b080081aa8800018037610000a82fe84001e01f8000014080139307f2c8801c080a76b001860802008079690055608016029bec0038080062f25a4a481200801e4d00ce3c819e0800dcd2ce9e881b60801c3d00e70480040801fe700116480063212e8000c0804ded000b108006031fd400562f8a480010af6e78026608005d1007354822208890dd00002880400a57c80008080009d08008c301ba8900641d4e70000208029ed00083c8064080026904b35480260805d4701d6988046d09b9c00020801cf900990880220809d5b000b1c801804d3c4003c0800ffb0023f4803e080063d31c2e0801c08edb7b000018801a0a57dc000a08926cf0000608038095590004c080015d018b2881408f46e802980dd058005408007550dc980804a08000df010714805a080210d026428815a080a3db00020482a0a982c40066,
  0x865839000098801007c2780072080015b95495480240bf06400720486d80002080064900254c8072032710003604250c042c096cbc03640800a57013cbc808c02f0fc0010080085d08570480240802d4d016a94804401a14c0036080878f002c90805a06e86c001e080e6cb0014c0801c080112d00331880321f6544000c080035502e7cc8006050d800034080984100124880121cad9c005caec194009a023058001e07203c001208012710a33c8800c08048070042f0801a080005308000e90a89950076080010701f890805a0ca164002408017b30014f4805608000bf088bf8800408024c500f9c08068a4b210000aa645d4000e08007db0c2bc0805a08477a900004480d260f7780064081405d000720835408003cb2aaf988404307790001208009ef40333c801e08026d5030a7080160626f4009e08001011b05f880dc032eb0001208a3e43000054800c,
  0x83144500016c8214b3a11401ee082076b00008880641c07d00030080251902ea108062080258d000c448076707340001e20936400e60dfbc80010080137b0015a8801e0801d95002694800e0800bcf00d940800a08155f5000e34803208025ab0008d8804cc311100012d9389c002a1b883800180805197001de8800e080e071001c6c800608001d3080038b00b121001010f7400008081495d0004d080b4,
]

theorem S0 : RSFrame.seg 52999819000000 52999819996946 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100141054014111450015500411514500141451005445110410400010015400505510410410150404414000551100144050415115000410010411141050410550411114414415415511145515451055514455551455114555414455451551455545551555555155454514541411455515455555555555450551515055555445555555555555555414551555455515555155454555555555455555555555551555555455555555555555555555555555555455555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999818991808 0x0 D0 8598 = true := by decide +kernel

theorem F : RSFrame.finOK 52999819000000 52999820000000 52999819996946 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100141054014111450015500411514500141451005445110410400010015400505510410410150404414000551100144050415115000410010411141050410550411114414415415511145515451055514455551455114555414455451551455545551555555155454514541411455515455555555555450551515055555445555555555555555414551555455515555155454555555555455555555555551555555455555555555555555555555555555455555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999819 * 1000000 ≤ n → n < 52999820 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999819000000 52999818991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999819 <= b) (hhi : b < 52999820) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999819 52999820 RSData.cov b hb hlo hhi
