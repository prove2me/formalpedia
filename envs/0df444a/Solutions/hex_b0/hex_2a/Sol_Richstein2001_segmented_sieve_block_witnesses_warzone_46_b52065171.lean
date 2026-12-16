-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065171
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:34:45.331622+00:00
-- url     : https://prove2.me/submissions/1bccc64d-6277-4d24-a84e-4d8115e08015

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065171. Every even n in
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
  0x80de4d000cdc807c080075100771c802a08001f3080038f01f4b90012043fa400060816ee300262880020803a150006f48004080a80b00c0cc803613a82000500800065080010d5e7a8100240800c11011408801c080008b03690080d8081b5d700099080066b2494016e7b0b88001808003f1201798804a14944c008417b48401600800d1f00e3f480201788a4064e55e7000016bea6f40026080027702e8e88004080e3fb005e8080020803f8b002cd48024283bec007608032e9000cd8800208003fd0060f48028050a3c003208014210f7c1080729e9884000408000c7ae3ec48002082de1b0000a0801c0801d891a93b88092084d2e50000948012078b20001205b7d4003003ab7c001608039290321908018540fc00072078cb4002a0803c6b00b8388012109aac00600813fbd00372c80da0f3bf000300800371082cd0801c064428000e0800aa900be9c809408000ad46c1ac960e,
  0x33df0006c1cb6c80004173af000600800313076a70808408007cd03dd58800608008bf24d224802008000c714c774805202c98801fa01dc8c025008009e304293c806c080001d08001cd07fe8503fe074590001e09bfae5000014800c47762c000c08784610001ac806a1373100036080028707c8fc8030080a427008e5c802408009c715ca8c801a0800ce3002a88801c15321000242258e8002c121a3000a60800e4b079e54805408006fd03963c802a0b6958006c080059f96d290801a02de0c006404a2740014084294f0002248054650d640030080017f034ef4802a053db001fe01ba3c01f2080079f186af080de84bd5c000a080015d0147c08084407268024e080010d08002a502488d019e758360004c0805f3501e4988054db95a00006a1b16400123cddd0000c0844a8b0000a8805608031ff02fb34810e08047c302afd080ee4c569c0050,
  0x7bf6c009827e39c005a10a1a000040806467000a98818c080004f080009707af4106bc2303a80046081720700045c803e08000df17764080184c1510003a0803dab01b894802408028070823a4807e085e6090000488032080019902ea74803a08002c544cd00800c0fc6a8000e08553090000bc802a08015c5004b28800c321ce0002a30c61c004e14b670000608005d50224cc802e08007450031c880cc0800dcd0018f080060ae33c00444bafc4002a0802c870018e880060a4894002a08020b100f478800a0b2014006e2d8a88008408009ef11569080be036dec017c0231ac02920800f0d282a68832601dbac00de08016db1a90508004080042700a3f880441cc40000129a8094001c08024f700117c800c02ff1c006cda56140188709aa40054080067f0d775c803c05bba4003a08724cd0000908006085d41900015c8020515644002a,
  0x1eef40044028eec00220800b1b004278802620165c002e082b001000090824602a2c402d808063170009ac80280323f40038ac615c00284300140062270dc0007e38e39c00220b6e8000380a45700006cd05a40010081a30f00227480d20803a6d015540800208011154250d4801e134900000a33b6dc001403448c008208040910008408020080028300ea8080c6080546b00803c800c080028702b634844a305a3800529c779400084eb14c001208001fd047ef080b2021d74019421e7d400e41b5cec000a0801e130710e8805a08021f50aff8c8050038dc4003008199550018948070080737f000dd4801408005113cc38c8084160dec00520801e95001260803008002931d88c08014b44d4800f00800821155eb8801c048300002a826bb4000c080016f01329c801e0802ea307c6688012080099b00cc548078,
  0x801ab9001f74801e339768009c080006b0fd7a08116408fec00d60805c09025de88044080a81d001180800c0800db72539b8801c0800c5f1284f080440801b830479a880040800f17013da0805a0b9ebc006c0809c2b00029480de02e4e8003808016d9002108803454c180005408008530173288030080009d01ae088050081451f0000b8801c0302a000440837b65000058804808019ed009088800c0982d610000108030080070965c4d0805208002a10d779c81b0035514035001b16c0030193f3403f4043a040002080a1fb0003e08024072088001e020a4400120800a3901b90880100800b230038e880180800cb30025c8804a2ef1ec00820804e91003e70806603278400600800acf0068c4804a12f010000a08395c30004bc808c15d18400ae019cb800280800b118c99b8801a0802c35002d2c80ee0377e801b68e9464017c0395e40018080b0510004848058,
  0x80ef450032108078183840003c01def8004e0800a9900cc2480c608015c5001260804208009d9003b7c804e77f28001741150c80012080a1e300528c81a079549c000608021f501d648801808001612962b8811a080fb4d00321480a20806983021880807e1b76ac019e28fcd80370080153703b56880260800eb10367548028080085d453594805a1fc548000c08026c9028b008080029e00000a0469ec003008008dd0cbb5c80cc080346d01a8d4811a4dde4000569c8894000a0800025080016f3a8901002c08006077c9f28804c0da070020a0800c9d0082748050081e05b0017548006138eb0001607b534003e0801eef0022a8801008006c503af08802c0816c670012b080a808006410056e080fa0228e400e01eae1c009c07e874009a0854ccd0000c0814080eb40001208014210259248024080349102fd2c80a029373c03ec68b54c00103d98e40024,
  0x350e8003e080e1ef0004f4800a0801b91002ce88048040ed80012616824032617235803eecaa03402220800955008a48801208fb2c00200800b290029cc801c08004eb05fa8480181146cc0006081152d003360800c3dbfa80008080637d000688802e077a0c007204444800720807c8100233480080f81c4001808005ad002e1c803005302c006608002ab64b6688024075da00048081fd0006a080073700c9b4812e1d93e002580800e8f0097908028b29260006812ef90011208001d3254b74805608006fb0a4c0080d20812ca300031c8054080307d001b34801855f1b4027c1559bc000608000b504bf80805e04e2c4002408057a100044480122028480048108f7800600804c21000ac880a81078c8003e583c84006408042cb000bf4805a034bc0000c156f48002002d3880012056d34000a,
  0x156a7000240800c0b006358807c2b8ed0003208e2e1f00005c805e0369f00032391fc4015c7c809401b60804d2f01f028800ad28b140038163bd400220801e0b006240800c08007f7002508c0ea08006dfcaf16480140800d5504859c800608009890017208040080385f00b16080420766ec0002224d88002e07c89c009608002cf1c34d0801a0856047000284800408001f7077eec80484b7404004e0801223069b28815612df2c02844aa3dc007805ce84003008001b708006f100db5d006a0dbc30003804ece002f4c66f38012402f970000c08005bf0726a880120800fb301d19c80b60801c4b000a48801e080151116a5cc808a081960f000508804c08cc323000060804a05c45c003008019b500161c801c05052c002a08019a3004ce0805408508df0000488080082059f0000e8805a0812b7b0000d4802a01cf1000220b9b7400960808d23003900800c,
  0x800209017150805a40703c009405b95c006e040138001cd20780002008003d708005ab009bc10048090203d000010802e1f4a3c00da0841b850000e080060796c400a008060ad00408c804e08000e90800337059659013e0708b400123688f80018a99308003c08023a70009f0800808001cd348460800402e1e80026080189d023674800c08004c108f62c8040080019103d7dc80b601ec0801c0083afb500013882461c6f7403b6080148d00343080047fb0d8001a0800dab0024a4804802e03c001e080e1bf004d988006080251900abdc800a073278004201d214000e0810763000868802406a5800090080582b0267208022080def100015c806c023d84002a080d933005490813e15750c006e0800cb900246880a20800eed023e6c804c93b3dc005c01f0f4000c1b84a400460c5220001208008db04b3fc8068252904001001dd6c036e,
  0x80075700345080300800af300ec708008020120003c952a18000a08002811af52c80200aa58400dc99f3fc0006cdeff000020800e5900850c80481164f4000c06e86c022c08001150bd2f4c1e80805b010029b480ac080588d00030c801e080283d0154c8804414ede00040042d2000bc0800ad93c48f8807808000e50329d882fa0801c450fe6cc803c345b5400340800fd90051e4800e080005908002510bcd39003605e0e4005208007cd5af648803c08000652e7c40801208005b33bba94800c08273e30001148026495328002802c238000c736e9000422f58b4003e08d0d0003c0a8abfd000008806a080485b00c084802a0325500086083ea8300007480229b54a00072b4273c025811951402cc01af9c001e08727d900003880a60bdbac0012080b6ef0078a8804808033670008b880440801ab1037990803a080008b17988c800e096d6410000208078,
  0x3b52c00860806a7b004360809a2ea03402b2080290301027882a801a75800520802e0d0028bc803003d884003808d660300007c80240c6a04002408013df0037dc803a399240000e08176a7000a04804208076c30012a0806616fe7c000c080349700d6cc808acde8f800360398d4000a0800cb55e87f880060959340036080004908002870704d102240a50b8024608010b1100bec8004080013337470c800c081cafb0019148008080029500ff5c80060804643047560809027c380000a10000350696fcc00c0800d4f013254804e08018e50281e88042080c7ff00063c805004967c01905625cc0338080034702548c809ad75a70004e0803df30137f480180803e650362ac800808006bb0bb304801e64a5480016080a4c5004644818c08001cf5e6e9c814c333824017e080041912ac208056374a4c0054083584003a08006ad031ae88008c8d8680048030fc80034,
  0x80bafd0029588042080023b01bbdc803204ea1000281bcc00002408018490098588008076018009a0a00fdd00000c815c08002dd187284809808001a500e83480300806f530018c4805a0b43980246085758700010c8046080351700eca080787fccb0002008122c90011b080280801741000a2080a808098e300033080b0db06d0001008004b100fdb0800802d40000240757480046aa5434003c0800493015294805c0800a750a706c80ca08083d7002688809802f8a8014e0825cb70000fc818c08017e901314c806808029a100de0480220813ddd00057081d608002ef0050448078080037301c8d481ec03f2d4006a0800565002aa880f20462a40034080006b08000e92bdcc5000e03bd4000ca080094d6655bc8030080027700627c802012488c001208005170457d8802e088c40d00002480180818e6f0007d4803e08053f501fae0802208016f700336c8086080ba61009910817408046f900525882260812f9b000b048018,
  0x7e7dc00540a912400c637c760002a0802875003fa4800a084aea50001c8800808000df870e38803c08239e9000230801e0caf6c0072c44330009c7625c800400800035374bf8800e0801f91045d0c800a08002ef0189a8803c0800745019590807a0800cbb44686c8054080026b170d9484a2080d0ff0004b0814c08078070002388010074ad8005c080058100cee0800c08004270e0af880300802ba501c2c8806c499b50018a0f6474004820f0dc004a1316c800fc080055d005aa08070166ec0002a080150b21f204801a131438004609a07400723a0ff8009e997664006a08414af00004880d4027dd00148275b80000e080d9eb0008248030080467f00503c80180804d8303155c8058d0fc44004808013af0e2c74813e274848006c080020b7a454080fe0815f7900028480b208052e500042081a602794402a608003b308005570094d900602f58680028,
  0x8006f1018d64803a7623600002081affb000cf4803608004cf01759080846adc6804d80802c7705e128826a07d46c000c08087850094d4802c08029d7001d3c808807bad4002664de18007e19208c003c64f54c00121d3f00008a080050b104b54807860726400224952580014061370001209452d300001c803a08006a31e19c8804408001991281b0804c0509e8001a08000e93d78f48040080085f00cdec801408aa3350000bc804c08001fd0800251079e3d00720805777000480801208d631f000024800c9cf9cc004405258c004608006238259f0804803d32000380806b0f00fb90808a156afc0066080e66f0012708090064850006a0800dd521582c82240a361c032205faf000fc05ca18014a0804ce100d98c803e02f1f8003008013f339d198808e0836fcb0000fc80380802c870055dc801e08000170b7520808208008f90076d4803001c9ec0014,
  0x2fd60001a7019b4000a0800199080033700b4a900020811317000c1c8030080392302ef34804c0814a010001748018080690d00612c809008009490078cc806208015f7002ff880180a2cc6f000008802e08000b3080011502996500020a2178b000008801c08000350acf808072083d7e700005480ba0d0db800bc0801a7d0052f0809c08019cf03a28880d80801867000ed881482d5fe80168c024a800140803daf002ec080069c75f4001802a4b4007e080038b0c1be88060092578f000028837008000ef623388806c08030b901a430807408032ed011d38800608026530698fc810628c5f0004e0800ddb722ff4803c18296400a20ebbd800c0330558006c0804177003d20809606ed240014080016f0177d4804e07ffd0000c08051b9014ab880469d178400d412788c00220801a2d019b60803e57f2ec0018a12c4c000431ad54000208005090266d88022080958f0005ac801430871c00b4,
  0x8001f3398aa08082080043f0a1acc817c0800853010b94800c3664cc0016082b6df000c60801403f1b8001c94d4c0000c01f5d8001e049104002c297cf40060080481d00b9e480ee08003fd147a38804202f84400183a146c00a81ad18c001e4e0d68003230468400122bc5d0027055787001ba0800161080020b00a735003c0d9b3c002405850c0066080063d5331f08038092ba0008e0800a9307b714804e09493f500001882f01d850800ee01b3e4001a166af8003a0802f510317dc80206160e4003c0826af100047c803a08cbec700001880aa0802807049aa4804e08006d309d50880580899580024080007f0311d08006080159b00639c806e0805dd30095d8803408004431af6a0808c08003a91e55a88030c24ef802a008233d5000218816e4a5a8c005e081f09d000150801e075eac006c0803215062e44805a9374e80354,
  0x1e2340056080058f003070802208006b90e5a34801a17c6680004080112d079a70802c0804b850020c8807008122b30001688104b12c900072239af400ee020610000c080017f048d0880080a89b800be08003592077448032080b939001448806659155c033408004cf82136481c8080e005005c1c803e080bf89006b788076080037757fc9c801434be6c000a019e6000680800a6703767080f403088800324171e400160cc588002c085ce930001c080b20b51c40012080127100e8f880ea080015b0bc34c8056092ce1100002880520800f07152dfc803808001a300d8bc807e696ea8012a07235400d8078eac00860800b570186e8803c0264200006080511100031c80161bba4800d403fec001840801c4b0025f880500802969000938804608018b900279c80a2160cc800201643c8023a120f44020417866c009408001bb0c55d48002,
  0x284d80040b3b5d8000e12d624002e558870002c080a6490013588064080051518ac508216080326b0018fc818cb03184002008493730002bc80304d6044001801d2240012080cb990020f880300895549000088809001f648002a03bc8c03700800a3104686c816804574400c6080060d04b10880060800af301440c801e080321d008fa0801a08004eb007f04801e035d100022048c0c001a080bcd50079488072101c14002a341480008a165164000608000df080014b058d61001c080051707a02880023aee840010080061702457c80366182e800c208230950001c4807e0800f43005ee881fc080002f84822080442790980636080046308004d500b4dd0082097ab80054267a80001208002a109e04c803e080156b017960808a08350e100004c802e0800c9550973080480800ab500d7a0800c080012505d798801a0802c09009be4802808005f30cb24480140800257092d8c8010,
  0x800eb719f3ac800a0694b000080800139018e00803408026b306a8d8801e080025100fc6c80bc15937c00780804ce7000d2480f409341401aa080080f18f5588066080427d048774808608000a7060da080280800a7b0102f080141595f8000608133330000dc8048080013d6880f4807005688c002c047404007e08009f7093f88806c034c4001ea03d49400e40800f43001f2c83920427000010080084106306080200800a5709f620803a08098b900029480440842e40016225a38000808022a3000ad88036080a0db0021c4801e080094909f7c0802a1ea0940046086ff850000608038080dab3007d50800c080092f00222880647b88500024080092b024048803e17b45c00ae0834f450007f08274080017f0fc04881ceb6d594006c09f21c020082eeb4002e08001250281b8803208de2570000148022127950005617230c004608100a3000168809811b3a80030,
  0x314ef8003e0a1dbc001608027e30d7940800e08000c70173fc800cb354d40036cc0b200022aac40c002071e81400941aaf3c004a09476c1000020804c083e08004a03a54c00b208018d100825080a2080274d00476480260800ce30166c0801c08003a90895c8839e02455c00287f04dc004a0b0be5b000008803608de74001c077c7c002a0800ae506b1f0802a1de86c0032034ce800ee40bcb401200800cb5012624808008008dd046dcc802a1fd8a80018208f48004e4ed1b4004c08a06850000e481c4d17644019c0804e0502dbdc800208a45690000e080820800455004c5c801a0c24e8001e36ec8c00a0080023b0a0f8c803c0800a6f07e05480e4042474042e899150001002a450000ec73c1c0022081bacf000090801e08982c002608001e70f58e880185b43f8009c080dea7000460801e,
  0x14d8dc005008de91100004c800c0801df902063c8004090797700005480de515ce80008b32df8000a08541850001148158d89f7400e4080df6900094c83fa024ee8000608080ab00e2ec804a08000b30f1f5880040800bcb0116d08056037e3400040801319000edc808a0805975012408801408017d51712e0804e0813f5500182c80600802627003ba4801e0800cc7011d08804c02c1f001261cd6c4011c3d8fdc00160e9ac000ea08049df0034d4810e19a0d000c6b7065400440800fad0cf2ec8046080059305f1908018080013d6e2b00800e073e0400280ba534001404295c0048080015d00dcdc806603c1f000301649f0001808043ed00148080b4c8231800ee080357d00093c81ac35d02c058e080055d017de8801c0800a3175dd70804e08012af345f54802a03606000f808003f12e5c508082080050b09f57c801446f7cc00480668140046,
  0x47d9c000e9832400042c58e7400304a66ec002a068b78009a08007cf028f2c80a80800a49006e3481340805cbf009d6c8184080043f00482480540801181042c6c8078d446cc00203a531c003a1fc0c8007408a95b300002083a20814a290000d4825c080025f00ef348012115bc000020803c1701a03c80060800c4148b35080362392fc00160811cff000408801e08001f377b824804408011ef048064800a100001f171cc0800202974c00d208005db0083a8802e0801aad107e4480664d4ab000f8157c000334080100f04585880669ab0cc0098081bb9500011c804e08001150fa90080660800097029954801006d1dc006e44450800a0080a2af000f7880300801697003ca8802a0800209011f9480020800e3501ebc0805a028e04003c026cfc003a0800265007da0800c093419100001880c80800a6125f898822608005db02ddec804e0dfe300062080008b03c6448004,
  0x8178790004c8801a131474001808007c901e31c803a071fa000561fe7540040082f9e90007d4803808001cf033b84807c0ef4b400260800ae5001540870808010e701a1d080180800527020c8080460a428c0072020070000e1117e4001005ec440042080010108005110207f100080800265080041b006d41006a08010a30118748060244c1400180800409156714802a1641a80050030818003608010f1014254805a080144d0b793880d044dc180006b40f0c003203b248002a1e931c00343a872c00602f2194002a080375d0008e8804405060000400804ed100d38080f8080010762395082da38942400480b7ec4023a06f9a801b8024d780148080025f0cf0a8803603f2940014ca95dc003a08c97000560800a9300c8e4800408009550717e4803208248e10000e8801c080045d13d580801e080002908003f519ba2d005008003e570a2c48064,
  0x8066070002cc800c080022d0067048012058168000a04a9c400780b97cc0006080079d0654d8801e0800a7f01203c804a04d0d8000c08003b905ce3080ba08001bbbeda3480180801d09004ea4805e7985d0002008011391823b08052081109300015c8002080006b08000c705db1900180a5548008807a71800380c2c6800de080758b0006bc84bc080241904cb5c8330080975b000c1c80460802beb000618803608019b501b5648018080821501314c806602f2b000120801bd100150c805a08058a900af9880068d132c000e12a4900064088ff8000e0800bb900d27c80108d22a400320b6ab80034080d951000780807808131b30000f080b40dcfc8009008028d9001ff8801808001e7026f288002094b043000014803008085a900511c802a080004708000e9af96a1001608e12b1000024812c080184004e08011a10cd5008048080040f6648f080081158a000820800eb909225c8030080959f0104ac8042,
  0x33874000c040f3c002e092070002a060b940026c30d9001ec5ae308000c04480000520801af300318c80120800d790051a8801409adb0003a08006cd17d0cc800c08077c5001314800808018d701ccdc806408adb9900003c803eaa5c90000c080238300f8c8802408064a300a5508028bcb3800066080c349001b0c80322b16b000581211a0000c01f18800120800aed00c15c801881c81c0018031d4c0038080008902a794806408998ad000054803608006f13a9920807208e76f700005480600800a39001fec800c08001f7183c24800e5a6808007608d09c01b0a8747c0486081d5910012308006b242d4005465211c0024080042d035364818030d4ac00200b501c00cc0800f590f428c800608002691e803080e41a9d580012080019108006110090ed00a81f2e84000c0223e4009009118c002808003cb0aded48044,
  0x80028105d88880140802fed00251080c401a8f8021c080221b01e570803808002f9194600800c074c180006080a7b900766c80345383ec002608004b1039b38802814a0d8003e095514d00001480180548cc002e0801675203550804e1b59dc00380806179004964809a080025f0729908092080076d00658c801c02fc6400bc0879cf30000648250040a7c02309a614400480803f670009348022080269b00064880060805c4b0213248032080202d00650880127c95a4002e2ca8e8000e082129500010c801e08000f100ffe080a608021a1002a9c824e01f808009a11021400262762f800ea0737a4004c080f5cf0006cc805a481cc8007808001e708003ad0084a90014080020b0410008004074328004a1235ec000a17a6900018080025102c520806616f704007208109e700039081465a619c044a08e8ad10000108276065b240010083e1cd0000548020,
  0x80d1bd0055ec80c60800751a8f45082e201bfe4008074d23c001e080890b0016f0804808020fb000c80800c08010f1001bb8801e15947c002808003050800557006d15003e6d68a00018122ef0037c0826fe9000078800201da3400426f5870001008df3000da16043c006608002f501339080460eb92c00260801541009cc88010b26488005a080078b0029c4807e5ffec8000e080d6c30004cc806a53d25802cc0805345000460804608005950260ac800208004a315de508118080108700b76080ce0805e450186c4802408008ad13e3ac80402fb91400180801c73003f9c8006080161b1a5c8080021ebd7400ae080189d01aba08058618270002a090f20b00005480aa273e48008a08255e3000a9c82c80ef5440008105aac000c32bec40112080052907d1d8804808018c7008d1880200800ce30305088156080326b00095c811e083cba10001e08078080016f033db0806c,
  0x4130040084080d9f100012c80080800c0b00764c80963abae800ca08008a502ad1481580f118c00d808033ad010f04814a03e35000045040a800e61cbe9c00545ff89c00781a8b7c006408046b1004a6480c008000f10297848032080281b003ef88018080756b00023880600800185010748800a1713e4004808198190000cc80660802597012a088044080006d03fd1080600800c89029cb0801e080124108bf3480400a87ed900000c844a2931000192080044901968c82ae02338000b80800df357f390800c6085c8001a0325dc00de0e1da800880871ce9000138800c080013300b9a0800e080206300b83c801e085831500005880041063800090080032b07ae20802608a2961000064802208013d50143d08026084c3f90001b4801008000b501785c803e0800049080078d03e0f900541db9c0004208b1d61000064802a0804f3f0009f8802e0902c40096029be000980802e07003f70818a,
  0x45c6e80186600ecc00ba035db8001c0810631000cc0801e08034af0677048006155cb80008020908001601dff4000608009fd001770800c082736b000798806c0804a5702814081080d1a9001c8080009708001bb0259e1011a0acbcf900000c800808005bf02fbfc804608001cd01275080bc10b248004c08003370087c081442d8268001e0840e3b000114800e08006d900d6a0801e084948300019c809661de18001015598801c2080025f08004cd0091d502640802ff502f10c800202400800120800337080049d00f17d000a082a7a90000f080202b6670003409bb38002c08004bd04eeb0800c0808369002d28806c082ddd50001a08060080668b002860803c080338301415882b009022800320801d1b02429c802a080a5970087b080040804f67002808801a08008210241c480280954ff300000c80a40800955077734802a0b79f8029808029ab002628802c080018d080080500b6e100485b80100028080041b020d008012,
  0x8011c50039a480460ab91800120822a1b000e4c80260800be909e39882dc596aa0022e0800dcd00196c80f65fe6480010812388004e08005271a793c80860800a936e44d0803c080161b002a988064032fd000240941b8006e080a7ed00347c80a254e278009420bb0000ec088f1e5000128814a1c3e1c0076080021d007ae880120913d40012269d60007a0d28d400701b14640074080020b0e387c85220800b2d1a0ba0804e08262510004c4802208174070001808056080d3c9002ecc8004664a6400302353ec00420800265171dc8800608464390002dc80141fef7c002e0803a63005898801e0800bcb00e22c801801e3e40072080263500328880142acfa00042094595d000034800a5f71c80134100002537e0a0812c08000a7080011502336902080bfbc80060080aba70011888006080169f000f0c806808001a5018b2480420d0fa80076075c84007a,
  0x8b3f9c005a05a9d0002208125b90004a4803c0afa04004208001a308001d300b01100aa06fdb400ba080008304602880a2080afcf00050c85ce56365800ae4bd5b400a223c0b800600802c870be57880080aacc8007008013571068788020028e98002e1611fc001e08048970473a08020345b20000a6d8864000203a92800703553c8000809c0c80024087aa89000110803c08002e3038a2880660334dc008402cc3c00d20800b290044e0802e2ad6bc004808039bf03f084803c08014e3000a8c80e02d53e4009a08001f340d20880f281228403d8080024100c33483ca08000f1d59420802c1575b800180838c090000588006c15634001608003352383e0800c0e179800120800ed540e354803016068c001809541cf000024801e0825fa5000a0880a2081aaf1001794801207fd1000380802773000b0080281090b0000e,
  0x8000171c2e10807808084650050a08032080554f00448480400d74e400e608022250aa270801e08003011988e48004080009d01c11c8072a7f538007e030fb40002175b8800300a235800161d3e2c00a40b6cb4002e08003fb01add8807a02b564006c08004e10945d480ca080b6830083288038205a680174022a6000be07847400267c686800840800061080025f1213310048679880002808f68c300003081981185000030080035b047ee08048362c700008306400000c0800259059998801c08019a3006e10801a085778500004480600c925c00b205d28804a608058a300976480d809506c0060865de4008a08065fb000d88801601ce6c005408043f1000abc801a0802881037780801ec95194001c08028ed01679480ae08018551c4d30802a0517bc0060080268f00182480900ababc005a039168003005c7a80002,
  0x803a1500252080c80815f530000d0801e52b10c0010087bb2700012c815e11de3800ae08025cd00c7e4813cd792a4003208000e508000ef038e010036025114015008009fd001d7480b81f7f0400301f6b6c014c088a48d00002c805e08025f90cd95080e60f209c000602b558004c080082706a0e08032083ebeb0000648018080edfb006c4c801c045e4c0012080029500807080200576b0008a080020901573480164b6750000808002810332208076a710b400967ca95801283b412800760800b99631f74803c0800757004a7c8312046a70004a0cce95300000485aa080001708003ad101899006e0b204c004821a9fc00100801a6901d934805c087b1eb00011c801036378c000208001c9010220807c0800167035aa8800ed9ae84007008397db00021c804a08363d10006f880360800b9300cdf4800c250954001c080565d0096fc801494ca7400240804453003a94802e,
  0x40cd800cc0a42a0008e080b8550006848306103d88002008006f7019e88805a080f0e30004c48016080009d080061f016ed900c8688a380060080043f0e0cf880a608008cb00381c80060801d71000c30800c0805e45000b88807804ae3800240800eb9005a6080680747d00048080035b00e0008118080008908001bb023311030c77407800080617a8000c080152b196fd0802801d340001413191800180800bcf028f48802408af2d700002080d20804327004acc8006135d3000462d31ec00200837dfb00010c800a0846297000270800825e40000c008016a9001e80801c08001a30133f8803e03e88400167c8f6000622876e401500802345001c9482b650a9900006080102b04454480d20800c772e3aa0805c080018d0dd6a880480801a3f0199e8808e05982c001a23a7a8002a080564d000a7c801c082e5d90005dc8012080022303592880de0dae44000c0805579000bc48192,
  0x80577d0036d480b80251940054080157d00135c800c03f75c000e023e18001e080161b01adf482dad4c6e80032080030500db1c818a08096ef0027f0801a0801273019954819618ccf0001e082c99900042c80320800469ad6230809408002b300eb988026af1a7c0004080007f021294801a020bc000480820ed30003108088084559300012080b606deac00ac44bc5c0198090c54006c080775f00485480ae08009ad01b94883cc0800577002be08024037cf8001408004d553d9508012080020b057074804c080085305af6c804207e0900012550ecc00325c17580006080022dd99b5c804e243e8000061bfa040042080744100143080a8080078b0a71a0800c0800257331dd8809608259d9000074801243ee680064080096b002190806203befc010c04bc84021e07a4b80070080006b03214880e40800dc7179a308080080050b0030b08036085a13300005c8006,
  0x9b86b000aa080088308008db001bbd023e01b0600072080017b072d8c800e0592a00084071eb8006408e047700003080620330c40010080115f4439c48002348c58000c0837c7f00007080100805707001c5080de080001f681bf480e444f6dc034e0800bb700513081bc02101800a408013ff188ff0801c080013308002cf01c639000e02e8d4004e08003f5165e608042080545301100c8060360d540022031338009ca1f76000b003c64001200801a21002d80802a08104a1000a648022113748002613c06c000a0800abd03c82880084247f800be080267b03edb4807a08009ef21cef8811e0d21140138634584000e3895c0009401a4a801140e94f0000608005ab010884812208175910020e08040101e20021e022e34023e0b5a5800420a161c001408008e9003bec80520ca1880056080149f001d8c801817c2ac000c,
  0x8009591d46fc800802c62c00640804061001b9c82ae0803161005830809009c1900034057ca8002408003b9004b00800808007ed06dff08018453a40005896c3f0002605e0040010059d9c005445bf3400240800b6f001674800808100a50052848076672f78003c080040700ec40800c080088310f9f880120804d83000e4c8072080b9dd006420800e080832d0001b4802a0b473000280916e00020081a30f000fe080760660e40270080e90f0019a4837e5746380084081ff010000f08032c359ec002a081f8b9000308802808328d5000768801a080082902879c80deb21c1800586375a801ce08003a9009e3480b40800fbb002274808a08e627f000030800204090c000c7994e4001e080368b00d0788012028dfc0036020ab8006c8678900048035440005408ef7800fc080008b08000a72fc421000c0808021006aa880fc8165900010,
  0x747bd0000e0800e2151a3048060080651100220480640305f40018043674000c9a6734008c080599f0004fc805e080552700033080a404ea180058080013701060880141c7e100022080178d003a2c802c6c4264008808172330011ac8120094cbc00326fb180003a0800f07252a74800e080068510a1b08004090fc3d0000188018080034705aa68803e08009ef018afc804008081df00d3ec802ac4cbd801a44723e0005c080020b00fd18804c099e1004ca5e1c24004c080005308003590b025d00b4080128f002bd480260829b79000d90812c080640300d14880188384a8000c056ed0000402062800149b272000400805db90025208014082d79f00009880100a69f800380fe3d800940800ab5368c40807a083514100004c80540c0b133000004801056bc5c00600800095197274811a0e0190030206eb6c002410bd540286080074501c968805a,
  0x46f24000608256c1000128810c08023f3003db0844a08002dd080047f00a885000e16720000a801b1d00016080006708001c903ae0d00501ca5cc00640802db500e5a48014080025fd791348010325e9c02d80407e400c42a8bbc0008364ec400122b1c18001cc76290002a08000e9046e9c805408004c100e88c809c08020ab116a84801408001eb080023b0075bd0078080115f17749c804e0801e3d0092c880460cc7140098080018d011f6c80c64cac00002a01ff540052199518006201e53c00d008007094c314c800e4ef788003c059ef000ee08003d13b3f94805408000ef05b08c80ec087f4a1000154800c0802011000cec81c80801a51000f1c800608008290b300080409f8b80003659a834000c080023b080083300791500ae0859e0000c0871875000078800c08010c9002eb08098080d643007540805a457e5c0544082140f00015c812e49d7080018080038b01e0988064,
  0x219b900040b7eeb001740ef62800900c865801ac08009e30202308258080c70d0027208174082803d000128807808010a3004fe88030080061101caf8801c152bb0000808001e79c7d208060034fa000b409342800060817fb30001cc8016412c8000560803c4f0013b4806a080384b01560080120800493024bac8042099618000e080094f09f854802e0800bc305efe0801a5178bc002e04e390002a265254001e25c8c000844ff81800f0080125f008388846e0804087001e2482be0804b59003480806608009ef92394c8032080037124553080f00d9af0003c0801edd024278800a084d417000054806c08001cd08006f100a7950012057d080006080800f0125dc802479d9340002901f900034035058002c8d37f00036080129700494c80847df6e4002448ae04007008066eb0219fc803808334b500013c80061407c80018050918005a,
  0x80013301ac64802a058a10005414128800481352b800cc080008b08000bf074a61009c0802593007f08821e51437c0048109874000a0714780096080c2ff005184800604ab50003e43a07400160802e2d002a4880120800dd3010c8c801a2b8e90000a08244d500093c805606ac9000220800737004f4480180801b6b015e1c80840802acd000dec822a080085f075b0080420c1217d00000480400423e4004206a5a802ea08005cf5841d48046111f48006808039fb000698803c08000f108001df0846d100360804ec10016f4807008031ff045dbc802a08013f9015cf080d44538480030080329f065308802e337efc013806983400c008006a3002a3c8002080049d005f38800408004634a92b0807408002957a09c88012080189b002c8c806608ac8801d2d2c3b400b4080017b49a64c804a2f61c8000608009770291448016396f60002609272dd000014801e082f8790001b88054,
  0x80130d25ad60802a08008cbac344c80b6080927100d7e08058673ef00044027ba800840801c7301efa0801e080957500035c802a0529100084969fc8003a0da874005c080a3e50055348004080bd9500123c800c0b72640096080c137000c30800c080221b00319880960839a370001ec803208000e908003df050e59004c080ed1100045080e008199450013f082c20802c9f00225c808c0294d40016c085c80012ae86dc0020b1d15400228adce005121114dc00fa08007550b1108800208002ab00a7148004080068500d0bc8090030054002a286de800240e574000300800f070099608074080ce65001228802208966d900008480140ca73c009c0800107058f4c801008008ad00e6648048080098501cf8c80083340640012affb10002edbfc24014608024d9001ec881fe080580300530c824609c280003c08003c74ccad8804831ed48001008003cb006a68802a,
  0x9fe0400050080e1b5000da0811a09de0400b4064bf40246441b1801c80813b2f0013e880060fc70c010057ab0c001e080008b0cd320800c082e19b00091880381b80a8009c6c10a0004008000251abf20806629b83c003203c7d0007c0800685003648802c654c2000360ab304006a0800e090124e080720a8c04b00000c80b002427400f4080364f0013d4804e080016f080040900ab190014083abd700005080c606acc40046cf0618018005326800961993a4019a08128d50002c880061f427c00400803ec90009cc816413eae4019002d9cc011c08020630714f48012b5cc28002808000c50153d88014249550002209ab51100000c8068080351d009dc480100818a9100015c80144abfac009a01a82000560808465001ffc80d204c250033408008a5003888806c1f2c30006028fad002f0141e500148,
  0x4f3328005a0816fc900035c804608000b502ccb8807808020e300232880ea080b08d0063fc820605f8b8004e982844007208d03800be08012cd17579480c811247400100803821002db4817c025bac02ac080025104f5d48012080c895000aa8806a080061f0402b4800c080bcff00846c8084c00744004808002330fc654803208018fd1836108006080239503eb0c8004d786d4008608247ab000650802808001cf041d00802414fb98000608008bd50445c800c04d55c00021232b0006a080006560480c83c2045b9801000801d210772c88072198c0c00740831dc00044028ac0008080029303b074803408012290127bc808c21b29c00346e36f40030080144d10817480ba1e8d780174080864d00fe1081ec08069c1000d688092082830d000184801e642f88000a05dc54001e1356a80014080385f020c00807e081a7d700037c801e03c4b80004,
  0x24448000a4d4ec400620804e37026e4081a2080085d0106bc802a0807a9b00517880060800047080010f0fea0d403808009050129a48162c92eb802a4058da0000e5559ac00161bea18000e0804577000e6c80049060cc001808000f10447fc80660547980050081192300015880540be450019e0b0e34002e080004f0f77b88024080184d01b0908032571bf4001e08884ad00007080640800e591456c8802c080094902213080520b02d4000e55b6500060080055701fdb080b408041b7003db8801c55f29000de5dd6440084080019914412c8066081520500012084aa080c8930055bc8180115fec00080aa35c00a23e9c3800480d7308001c0f03f000780803af3000540808cb32528000616cbac000601ddb0001e08001b103664c801e08000d310d438801002230800da08075b500043c8036080affd000158806c080055102cb00803c,
  0x8010a5009d8c80cc080bb090024e4803208459790001c080c4082647f0000a8809e848b24002a221c18004c0800a7f1b0d5080a40809c65000518814a7cc8d401000802fd1033dec81d07542040022080074b0c96908014095eb8001008009a916f93880860801a7d008404802804cb9c00983215a401ba08084ef0002b881145278e001220800df301cbac80d6c38190007e08049ab0102e4802c08064930075a480160801da5027b70801e0235d4003802380c0072080224b00842080100288c000180525f0000e080051b62d40c809c08010f3016a5c808a19a128039a080094905e0bc80062243b8002c6111d00024b72578007607c464001866fa8c001a05be08007217566402e203773001744aace8002a0804801002e9480400802e3700054c8048080103d04e3cc80900800a670056ac8032080033b009f80804c26d3d80068,
  0x6ff04002a0a7dd0001203db44001e0804e2b01b8f0801c080c25d004a58800c080993d0005a0800808028ed01e3508066080098501ce448072a8fbe0004c080001d0bbc388110081cc8b00008880a6074d54001a0800b470088d8804c506c700002080142f0977cc804e0800a1f00cfd0801c080358d0494b880ec0803307001ba080e40847d4f00017880ac0b3dc0010a08000df08002bd01f66d004015492c00180e981401ee0822a87000b60811a038104001c3c79140026080fa130001b8804628cb0c00620800551426f38813831b2f8001e7f1da4002204db0800380804207049b388016080553d00242480246415bc01040229dc020208019151b2a78829c2f918000a001a040001808001a304ed508006081275b00012c80a8080788300354c80240800e5d08afb4803608000e3b85c0080e001d0c000c6d47344001204fbd000162227d40054,
  0x2583b4003e0800611059f908018080de4f0001c0804c08006df030be8801408aa00003a0800d03007dac802002ab540010080013304e4448078081eb150001a480300801b5500686480189a48d400120b803800200e1a1800e40804dfb00118080720802467009454831c6953ac018808053e90033bc80d0130524006207d090004c080623b00fdc880aa053ca400420821ca3000280831e081e2d1000124800a7e60f00032069df40028081123900066c8018080002908000830c8ff5005008006df0215cc805808003470bb22480180801c2b004b9c80c803cc74000a08083e900037880241a23e000260802831001c5480222d32d00014339f080030080026b4416c88036019904025c080017f0189cc81e60a9d8800ea080036d07068c85b80395dc0030080006d03438c80320851b000180800a8b024b20802e0805b4b0003fc8002c20840004202096c000c,
  0x8008050197288060080f961004c68806c080029301323080020804717003dcc808a08000a701aca8805a0800a21004784801e08133730004b88034aa1180002a548a3c001aac053800040800eed04cbf081c8185820030608000e310122c816ec53058034e08000a308000f108e53d0024080022d0159b4806e031678000c08294850000e080420804d8300097c803c01a17c00ae0847341000098801c9f9cf0000c01c2180056575ee40024261fdc001008001a5363b34800808003018b5a7c80340b223c003c08054530259a48014b2253c001808001b72ca85c800608010c90c03508022047eec001426a16c002808015d7005304807e08001fd28840880f20e398c000c08180cb00061480a608000f1017610806201e07c00fc089228d00008c816008062e9000fe48008080d16b00026c80960b20e801380d938801de0802011015b948260081d7850001648034081399f0001a4800c,
  0x82e54700009c808a0325c8001404cdb000280807b3b000d208050322e400004080091d05a3188018080062b088038803208017cb19d1f48006109738004208047a500418c80820800e7d505410821c7c120804d00801feb000728808408001c10084508078089dbd7000040801c08009070088388026175354003a08208e70002288036080139d01857c8020084c0ed0000bc805a0a4bf57000008802494ade0005408081190002188006080650b00526c8012086175d000268800a081bae7000bac812608007e100733880140800d3d008440800a0800ab5003f24804e080110b004290801408000716889b88022082b1d50000cc806c20af8401320800dfd02a168811a08001e702d384823a0801a930c60c08030b35c20001a08128a50009bc82762825c002e208009d9026c84806c08165430017d48028080001d299a3c80140801c450232948018083c8b70001e4800433e9dc00500801afb0009ac80880807e55002de4800e028c280010,
  0x804a8f00054c81080830ddf0000fc8128038a8c061e08000a7037e088064080010d0800371012901001e31bf9c00ec08000a308000c55184ad00489bf6e4000a0298c8000c080074f727f50802408042910182b880c21e9b6c001ea558d800360800a750454dc802208001617e8bf8802a082580b00087c80560cd11800ca08006fd035484802a0800137080033d05847100080819def001580803c081b9c50004a8800a08004bd01f32c801e080001108004c11e334900660804c0d001d7c8006080032b0794a080120800eb9241a4c80140801aad02779480600801307043d0c81723ba750005a08008230024b480ce08008bf00bea0854008008e10254208090af510000480808153003e30801c0cbfb8001e0cd7c4005c0ec7d400820802dc706c840802a137b8c00420818653000b2880360809aff000204801e1563c00038272b10004c40ae38001a092c84003404eb040056080082700bc50815074df7000b2,
  0x8043e1004f308022080003d48516c8096080ba070008408002080023b10c81480420838dd7000118800c083628300022080e808037c9002d3080240800bb70016f88044032d800022080a2a900081c80143443b40042080e73d0001f080a601fa34001e9a6cc802720800e3b049d2c800c08005cb05b0c480d80801aa7038224806a0233b802f4080009d08000b302b7a1000e08146f50008a4829891f50c008c0a7edc003608a3d00028969780009c02eb18011a08000df06219c800c0801795000fe480260800a2115cc50801e1280a4004e049f180006080819d00066480421b6a480012cdc0dc00180319e4002e227d48002c080079f030140801c070f0800481071780008cf9608005408011d108864080060801a3f027bb480960800a1300dc28800408166c100048080145bd8280030040468004c081fd4100012080fe7cccf400c60f20f8003a,
  0x80100308fec880061d76fc00246e742c004a3fd01000102368b000141282e8001c080826100e430801a080521500f004802e208140003e0832d7d0000a480520800a1300a92080a426a4880022082fc6b0006b48012080a11100b4f080080800c61001ee0802a08151270011bc80460800557070f8080b410678804dc08000c108002d7068121005808003a10060f0806004c4d000cc3799c80006043a3402e809cb040014080244101d9748006be1b78004808000bf022d08803a6a8d8c000e078d280042080290300061c807c7c09a4000c14262c006e08022bd112018801c080047f13bd808008080067f0905b08022087594000e08008bd079430806467c3f8011a08003010ca83c804a072b80003606385400a227b4b0017a080059302b81c827a182a78006e0805a9d00076480ee08085f9000e10806e8e59a40004080030500858c800e,
  0x36ea0001e5433540050080062f00d2348016086005f000108800e2dfd1c00460800b9b001a7080067029b4004a0801169001510804208041bd000c64806c08013370030c480842666fc005e39fb10020c33395803e8080026900c22880e4028140002c09f8d8b000008802208012b3004be481fa6375d0007c08079930019688006065bec000e490690005e042654001a0d3660009a053184004204a98800240e48a0006c0803c11003618804808010bb385f08800808006fd1850488006080080f02fcb48084080357b006824800c94b814000a08050d500d398804408002f902bca0804e080032b03a33c8280290ae400d4408904016808007bb00611c8058080011b080013d010b9d006008008ad001d348036af2c90005c08022e511e4788004029d90005008040f9005cb081b61b75bc02e2682ae0001208510c0034150324004e,
  0x7f68c0004408006a300b8d8801801f23802a6080334100245c853e317c4000420800805a6d5748008080b43d0002ec801e08000c10800115390bb1000a0800295080044501389d001809b13cd00000c803e093e3ad000010807808006f125f840801c0f8658001e0ed414001e08c92d100003080660814287003114801a0801021001130801e2761f400160804d83002e9880ba01aafc000c08027950366b4803c0800ab5008c64804e303df800ea7ddfcc0056180002b0ad1e8802808009d90028388032265c240096080175d0029c8801805ab98001c03bc4000d4086f780120151be801900800f170093a8818808000c72402c88048097078001c080089f0040e0804245ed240060c4ac04018c0d6d1c03b001b82c001c0801807000c9c8020067abc001c0825865000bdc80120800095080011503b791000208644c00461ea7400024098dbdd00001880140f97d000b8,
  0x983b2c0020083ee990001b4801e025f0000460b088c004e9087d8003209bd34000a0807a1100096080021893dc00101259c4003c19716c001a2a5cf0000a18e57400d80810933000c6c802c0802ccf001e4480ba080d82f00050080e408a9e801e00800bb72ecc888010080003b1e87d880180800a57b21148800c082d95500069080488d7f8000268d40dc009008072ef003c5c81a40d94fc02f4b6bcdc01120800251017040804e0809e8100147c804e080bbf9003408805a080bef3003e94800c47418c004808002b303cad480600802cb7001194801e8ad3b0000c09fdc800500800b2d004bf8803a0800a13667e8480440804879001564802a03e7880004080109d0d7760807208189dd0006b481322d4f6800720cd7ac0092050710003a76dbec001408003df00603480240804fcf0003bc809a080c575007b78800804c6a80034,
  0x126f6c0384080108521a08c80d8740cf400b62f233000480aee80000608044ab02774c801002166c00060f6888003e08be64005a0859c230002388034084e10008c080493d004298804c0800095c4fe00815c08002870222d8802c0d58b0002a0808b57001e7c802e065f40006208091ed0022fc81080806689002fcc80ee49f4d000360518ac0012080032b69ab00809e08008e100b11c82100819ba3001e7483a8080077307f82c800acd76400012080035f00c1ec800c65cb2c007e080199702ff58801ed3fe3c006e02bd90001e08010af03235c80220804cf300129080863b23cc005a08020ab023110802e1427f4000805a6dc0010080033708005ab00aca5000608001df0800449008e3900cc0800e5d0067808096080c68500090c8254051ae4001c0800611006714803835fe3c00702a0a44005002132c00a21dbe4000c003104004a2,
  0x800095080022305c0a1005a08027b9000804801a0805b1f00275880101eead8000e45e0e400760800557005490809cc0769800680641c80028086f481000138801a9f256400240eff5c00720e53d800040801f4b094290806c70cc68001e0800d3f088e3c804a178948001e2991bc001807b604001612ce10001e23afb400121895d00042769fec00f6080074f449d008356761f5402b20c98f0003008080d70061f0802e2041d40098080993b000c1c80b808005c90b325c803601a2c8000e054d9c002808a3a71000024805c082b06d00009480043e40b400020831f8007808014710070588046280000367622cc1ac021754001e08060e900063880040804f6d026ee0805a081224d00011480260800a574b7ee08046080003508003f105ee85002a0800bcf015f00801e0801cc90123b4801202bb6001200800bb9003d20802008000c508001b114726101f6,
  0x8019db02bd9c8006057b98001c137e80002c080570100125880240817aeb0005e08010080214f0024c08018080db5500123080020802e6f015004804002d24c007821b214008a08080c900022880600800aab19957880240803ebd006c00801a297124004604fec00032166fac001873bdfc000a0837b55000558803810003f10059d8805802d828003e08002812c333c80162ca81000ba2f9d3c00a2164bf8037e23d6e40350080430f00e44c80240800a13474c7c802812768c000e08027ef003d48803c0f5e90006c08b46a100002880580800a9f2938388020022da800a2080064d02951c800a08000591a3c108026bed4bc004608001b708001c900b65900a20c288c001e037878004e08009a3086a24802602b7b00118d7f4c0012c0837d8008c0945b00088029c40004408007733ce91881f20800c5f0236cc830c0822d5100094c80ee,
  0x936edf00004080167a2d1c000804d1ec003c08225430010b4801620000037d1ae0c02a7dd5dc000608001d31f110080422a70bc00920ea3f802b00808dd9002658852a080017b0a3a84804608002a1022e48801279884c002a0800edb0131a0801e080004f080009d116d55000e0808f69000368803008001b104a6088058042a6800ae162234006008005db081f9c80085ff084004608002391f3980802a0802d3b01647c80301132ec0032137a58000c0800611002710801c0804ed1001278800e0805723000bbc801c08bb3c003c08006850025bc805008013933e293480821b0828001e20ac9c002608009590043a0800c0804fa5003bd8803c045970003a0da07c00360801d3f189810816408000e304aff880360801ab903b89c802408001610800397021555026e06a2480098083451900087885b20237bc001639ab1800c608000ad0800175379525001e08001df008d9080361679040050,
  0x8002397dd35c804c3c06e4009619e3780054080016f019ad0800c0800427011f28803c0735c0001208038dd054144801a7a52080006081186d00327480120818f9b0006c8800c080260f0008e08036080045d0567bc800453edf40006d77f60003802af10000a45c0240108024b0401440f1df4076a04de9000300827b00034080b141000e88800c081bda9000330805a4d4ad400120800107022d588068080316d090f98801008000c527cc48802654458c003408001fd63dcec80260802659012748805401c12000280800083020bb08012080007108001a537c2250026c5b120000c0801b25025fa8805a0e809400f008012bf012df481903288540018112374004208004b121c1e08008029dd0000a06114c001408024f703d9ac80160801c3300c738800807fd9800060bf87c003a87dcf8001208003df1563b4809e08012cd002578803c,
  0x2b7140005810281000380802329000920801c744918009601eb340020020444001808002330822d48006d2ee400060080003d4323808016a7e70400f0080058f00429c803e846c88011e08000df019e9c808c4e839c01b6080336b00047880ea08001b100877c809408009d9001cd481620800d2102e458811408000a7080015d30f1b1035a02ae4c0018aa14bc00326adc380028080039701cf388048080c7630001f8804a0b1344004008002570142ec80300ef7cc00146bee1400120800ec3209368801801e3b8003c1a56c00006c16334000c0808617001d24803408003cb1430f4806222f51000d61a27f400560802141047e28812c02224003d235197c02a0080d94f000e24811a0807b1d00df888010081b27b0001f88018080008b1c52b880320e60840010080031dbe1a3c80240801e4d0092ac809c562ee400fc08051490005f48050,
  0x800dab008a58800601b2d400161f482000140802ce9025eb88004d04af0001a02056c001e02e7c00030c7892000420800d2b014c14806a0800aed44ffe8806c08000b3077490806808001cd3a33a0814206b16c0342082192300112880c8080b1790003c8802a07088c0112085d84b00003083000804b4300045080086b31400090080009d0ed820802e0817b99002364801e08004fd1219988008029a88003677c44c00060800185080026900b201007c6f06780062054c2c008e08033d3001fc8801408012d1000d0080301828600064468a98002c08000f1023d80802e0860287000294805c083e76b00004c80522192b800da30922c0322080050903051080180803229000ea080681d6cb0001e1e7064006a08068ed002dc080200fb180003a5de8ec00020c5878000c1e4fd003d0030a500068080033d2ce7808046050bec00da,
  0x81911500015080380800481140a2080120800e87014b3c80a66a7fd000b60809cfd0053d480a2080049da65d40800a080235900a494800608000670800295025321000c03d608000823ada8000c664d600064081708700061880c008001afb05d5883cc413280000e39320c002808056890002ac800208b8f090000508036080067900662c801c0257f4042695f3a001e00800043b7cde0800e1772a4003c33f83c0078bf95ac000a0803463000b28800c08011a509f5108020aea67000120803f3d0009ec8004082e7c30002348026154b880042861344000a0800a3d14b02080b608002dd010f54800c034ad40030080055701d2f4808e080025f08002a10316e10134089a9c700002880460d2744001408001c900b55480482fbc34003a0801a2d00b7c0825a0804c4b0009bc8114100002b39741480040801bef0115ec801e08005ad0328e0814c115298006a08001bb02e4dc815608009890f988881b8,
  0x8018f5000bec80180809c970002ec802a08007c90a3f488154080004f080008905622101941747280286104f64000208010690776d88078077eb80006080141b00145c801808716b100002c80280808e7500053480d2080da510002b88024080012501188080cc32425800080812e0b0003e881260800ec30fc844801c427b0c0026080334706a3d882c4080032b00698080160658ec004ea7dcd8001e07553400602064540012080592100be0880423d2054000e080c71b0031b8801e080481902ba2480e417294c000a08000a708000ad0196e1004812e430002608013eb0034e480b80500ac0090080020b00b4fc8024080149905b974807208014e7018e5880de08026b3005604803245ff380250080002f0864a880020286dc002201b9c0002498fa48002c08008f90286a0803cc98c3800e208040eb058a4c80ce11faf8016c01e630015807f0c0003c22934802bc,
  0x208c80062475bd400c430228c000e080015d46d2c080460802ab9003b94805a10c800002a0802e7f00a6a48032080075766564880900807e470002688370080319f0017b881026d65e4027c0800a99009cfc80e021ded4013e4b9dd001381a222000f612d454000a080110b0017a0800608019fd0011c4800613f3f8000c0801609169f508002067bd4004e8c335000ca0a15bc001a080b9dd007aa8805808000df09a1888020706138003a037ac4000e08053810281788030080010d080013d147419001e1405dc0256080017504fd4080060800a31002c94809e03ac18001c99354000320b98fc03fa080e1bb00019881800800443277fc8809802aea8001008000e9080025101303900260804fb700d894803608098cf006160800a80f58c002408002a1155844804a08020c514bab080c0762cb0006008009c70185b0800408001df08009a3008389001e3b60040050,
  0x80045d0e6010801e0801ec10010148014080629b008824802408830c900001c80ba16a41001c8080009d2962608012090ae27000034800a067c68009c080010f080011b0faef10042114cfc013e042ab0021805920000400801d8716a880806e02965c00660800199702da8801608016930433ec80920ab26b90000088066080100305bcac805e08550000180889b0000c080064d4e2c58805a04617c002603bf9800186e0cd8001229f7d4005206b4c0003c080531d001a588044080008908002dd02b0c10028653b500122d38394042498484c00620800f4d004720814a12df6c0216021e20007e08003732db7f481e608013813a7c98801c080b9510008a08014079ad80052032b440018610e84003c0610d4000c08004d50563c4802a0ff480000208a5ac1000044800a147f18004420ed20000a686bec000c080266f02bc5c8006,
  0x80056527cf5480080436c4001e1d6978003c0805cd101faf0811405aba801c8461c480040080061f080074f0029290050032f4800dc08006410800805002e21000808008c3006470806a11c544002a0800b51002238803e080c86b000dcc80ee08005d50a5a50813a2c88bc002208032ad0079988036265c7400920809185000fe8834c8bb030005c0800133045a4880226e8b0c000208afdad00005080160800b8d00242480142fae0c004c5568b400720800f0b007c208032080072700f0bc807008013eb004494804a2f7328007808006a302fed88228150ba8010c0b5b90003c0971b80024465b10001a0801d890e5d6c800a080057704b078801e535854003019d934003608022e10923a0800808002f9006c708012082a209000aac818c1c8544007e1867a803ca08003b900567c80080800f7f0d9a8480b80802e3906116480060801aab01147880380800c830403d8801c,
  0x24cc0008001a6c00004527e68002609dea400040800b470146648026080189b00092880469ee0d40002080981500f30880b4080332b036ca08030116a40011e45e7e4002408a665b000084806c0bdf6c004208000f101296080180800067127530c06c0801051000e8881740802ae3027990803e08b594002408012231975e480ae08b910004e08002ab4c339c80060ffa48000408052ff00066080140217d8001c08035d5000b408084607d2800d891b6180462080010d080024b044d5500360256080062082388d0000d4801e080712100090880d208000df09a3f480280804aed002f4c80620334a0005408002e3024b38800408002bd0442b0804a0805c890029b4800604cb700042a43ca4000601cac00004364cf80128030cc800280281b8002c23f740008a1924ac00ee0800f530031b080aa5175d4001c0277140048,
  0x1adab00018080289f059a00806008003017830c0803c1b0198003601d96400540e547c003608032170012d8803808008cb26a32880040800cb903fe7080ba0801951000b4c80eca6cd24023a1e24d000600812dcf000190803a17976c005408625a30001ec80481d5e5400541c3cec001440ed240022328650006e09121400a80819f21001e8c818008005db0165dc821647d20800281afbc8003c0801c13002e50802ab7438c002a0768780066024c240012db1a5800d40478d0004e0785d4001206d3d000220800a678517fc805482b7a4002a080037700b3108134085dd4b000298825e0800bcf0821d4807e08003b308005d1006a9100040808893003bb8801a03ec74003a080013d0fada08036080c7bb001494802a09c660008c080089f00422880460801d090098f481be0803a1504268083be0800943c1d9ac803608329110000a8806c,
  0x25d15400140800d8104813480b40801c33004ccc801e080013301e3e880360427dc029e03c9c000241a9d48003eafbbb400420801597003238800cc743e0001e080147500bdec801606730805e208003b90126fc81860802acd0530588054080025900d68080024e34fc002803c75c00140575cc00960801aa7003838801008009ad003a98807a0435ec0030080acab000424806c34b2a4004603870000202588c00072024fbc000a0800ec30ba7088008b46698000a0801115017e74804e080010f01fc988044080188f00218080780b2ff001c80802417000e00806c11435800fc02e790019e080629f000cf480de0801a93018c68809a7f1dfc00c22000007d6a680835401d4e800580809c7f0001c8801a08008c3001ef48028080013301b144800608005170d3158802a0801a21003f3c8042644340000c080092b03d428801e080004308004690a6a05001e,
  0x854a4b000198800e12a7cc00640800f53007884809c0800617045c9c8048080029535ab4c80366ee8000096092e9d50000248008119b84003a080006108002e707c83100500836dab000050803408000b3137d1880120800905009024800e4fb8a80004054f00002a0dc44c005a98dd9800b4ac9ef000082aa280071e03834c00200637dc00120807af5000460805808019a9005c708006025fec002602b4980034034230005608014210010548096080621d0042b88004080a331000210800e1021cc000c125a5c0016020cd00012080006518522c801e080708701365080360800eef360a1480b408100c002c0800f95493514808e080351d00070880126373bc0084080009501d844806208012d1017998801e82513c00060da23000180c142000723da3bc0096773b1000422383b400240a667c005e0850fdb0000a8802a,
  0x7bbe280016080167504677c803c0800097385df481b60801df512db7880ce03958c00427e2738013c0815b0b0002d0815608008330173ac805c6d223c000a15ff48002c15986000427e6d84003c07a36c012002ffd40102044f20034c089b845000018801a0875317000154800c0802ea3073dbc8042080010d0149488052080163d107a8480180b5df400366cd458000c23622000c80bba30005e080d661000264806002fe2c001e08049d3010f68800e08125a100356c807808096a700019c807608001a3010f20802a0801c19000a7480440800d3f0071a4810c08351ad0000b480c20817e4f0001888022c11cac003e50f48800deab7a3c01ba080041b0135a8804e1e01d40006043b90009c0c3c78002408000590800071584fd102120bd2cc01ea0802cef007a58801408004a9052030811a0800e3b00721c811402963c009c05b4240022,
  0x802615001884801a081978300017080b439750800b20803517002a24854643741801880802b2700203880b818d8a8002a3b2194000e07c41800365c94c40034080d5b9002f948044297b5c001e0801f99015af080188bf780002470e3980034080008302be3080020809cd9000ae4801050e1f40054096ede1000024805a0800dab0077d0811002f4b000366c79fc000a02c910004879d2e000984617d001ce080275f00098c81f2080009d2d1d50833c0800977527ee880a80e0758009064b7780012080472f00a49c803408029050c531c802460caa40002080005917a2f0804e08077ef00032c80042b7844004e0804fff000a50801e0243240018080085301143c80063ea648002cd4d860000a1078140036080f17b00012082ac0cb2f800c0080b0510032b880540893bb90000608050039a0000340822db30002588020,
  0x801d9900250c801c0802ea5000f3c803c080013d00d32c8050080155f0ddaa48066080f65b002188801608003fd05e944803608002ab080040900edf1006608000b502aa448078080139f05f76c80120c8310002a080017b184fd4805c6f47d4004699c8280056055ebc00700332ac000c093f1ab00000c801a080058104bb60805a08d1f1d00005c8016080010d01ab80802c0801f750083d88046080134900264c80081bf164001c07920c004e081378d000c78800c080715d0067208294080002f08001b75bc90905be08000e501082480c60800b5da331108042080092500537c802c09ad40100001c800c0801f5106fa54802222cea80032080385704309c805a089cf8900002080360805a5b00c4ac80186d736c00065e0e380016080153d0119f480c8090dd9d0000148040087836d0000cc804a0280b8000a09b364003808000d30126a4800603c3e800660271c4002e0fc6300056080018d01294c802408089f5000974801c,
  0xa9cec00260802897006058804e08001c908006c500ebb50064084c98d00003c802008028ed00164c8016044358002c04d4a0002a0800af300427c8096080006508001010362e100463a1a240134c7c2dc021c740dbc00d608cd30900001883180807a9f00550882e80807dbd00d7b8801a6483440040080062f2be2f4800606b44800808f7c28000c080a469006af0801008000490310b0808a08004fd0106a480482cf934003e01acb000100279f00020cb3450001815eb60003a8fa4ec009e0800373320d7080180800e3b420380803608066e301a9cc8028106c5c055a3e395003cc26ecd80036082c9210004b4800408002c500f954802a0800067080007f12fcf10036563004001803d65c00249aa81400420806965008fe880262b99fc00521227a800020a5ebc001c3d19f4002a019d2800080c9c98000a08013930dc08c8020,
  0xd0e8c8001602f3ac002002480c00600821d3300053c801803970c002e080c857006ea0802a081495f0018b4806e08011a70022908028080f0a9003060801e08000350783cc805a085e685000030802a08002e7005b4480120800f47072e88804e08001b700ab54803e099417f000020803008000f13c4d80801e080c6f100049c80460816889000708805a052a94005008031ed047fcc800a080017bae2a90802a4cdbbc00240a524c0024080082710e9e480420809805001d88801e080280d0052bc8036080008b0231c0809608001911470cc8008080043f01d8ac800a08022f70b16f0809c08004bd021d3880022e77dc00c004f354001e08002a50107a88096107be40028025884004814757c05ae08000c1b4f310835203d704000e06b93000166452ac003c080006b028e54805008014e700febc802e08000e908000fb0186f1004e0a6afdd00000c802a0801357005dc0800c080195103bb088014083fed70001008016,
  0x800b6f049304801c08afb8900002480421fc2c00060080004308000c1046501002a0c9b64004e081ee1d0000f080de0ebecc0044082211100094c803a067d58002c0800097097f0080480808db5000470805a0800bf500b5b4801c04bc9c009e01e5c8003a09463a500002480fe817cd800ac080007108001cd025c81010a10000498385c4834c0b9f1c001403a604002e0801a2f02463080bc25206801d84fdf5800620808fb700034c80600c97f29000004804662ede800081852280094080038b0800463005461000e08005270bae74805a080514700eef080540802add050eb8800c2332f0008e9eabf400420558f00054db2238001e18000250eb854806c0800edb00648c806208103990055308064080063d019b7880740800959097a808030080012500dae080244b30380040080006b53cb08806e0391dc000a2fb33801f40812a5b000f808096022ec403ccc179a40312,
  0x800907b9c56c803c079edc0004080800b004dc4809007e924005402223c00301d6334006609075000620800823006cd4801206b6780156a3f8f4000408178c900063c80301a192400380d8fdc000a08001990800281070e31002013bb90003408011fb0018a8802a0800b9b3c84cc8086080101f278408803c08b6d0004c0800b99001fc880ec080022d03872081600809f77006a20805a080146f0d03bc80ec0800851009e8c82aa080727f00ff00814a080016702a24c803c080434f00684c8044080044f8b929480a208e1b4d000028816806beb8000428ca10007204cf44001e2f4150002c134488000c080080f0086c08042080202d140104802a0803cc7004f28805a0803085098f5480100a6a97300000c80aa08040a3001c4081da080033705efe4803a783e5800305f2128000e11881c003c0758fc02b8903464002e5f68680212080076d0a33fc809c,
  0x1f358007c1b29d0002c0803901004a08801608002a5123d8c80ce043030012c080904f0004888216048d24025808225ad000194831c03609c008408008e92a249c805c0fef5c009603a898001c01dbe00006996ec4001e0800685086b3880540805cd7000b10802a2647bc010a080300d0110f8800c08173c9000d3080880801669000ea0802c01a3c8001c063ab0001208000c167b1ec80140803a5b04373c800a0800455013d10800cd227d8008a0800ce30b20a480aa092e191000010801608000430390e482780800a570016348328080119b00111c80140802c09013c54803c062fd4001208024f5003680801608000ef019104805a0810097000960806c1067b8000cadcaf0000c094fc80104174f700064080078d004428800206e614001c08037f100338480ce0800d2d001c308234080048100486880840800ae717ca80800a08002c512d62c802c4c4e6c0048,
  0x36d74000c06fb7c002406075c008c080060706b51c80287c329c00261ce790000608213c5000d4c809c1d7a5400220800b3f001b4880140898a7f000040802808071870017d08006086ab1300003c811a080004f0c1ef0802a8cbac400920800d69041ac880780328e800400803c35004068803008043a90005b8800c081eedb0005d0802408039eb004308803028fc980018696df80012cb9094000c08018a706105c803032c63400500873d40058080386f0699e4826608020630014c084cc080e3230037c88018080011b0fe2f8804a081b5ef000364800c51a14400286e724c000e093220000a067824007e11d4b000960800a49013c2c80120808c5d00450080420384240012068bf800080800d8b0274e8800a08057c5005244806c08007bb00582c804208030230017b88012047ae4006608003010914b88024022560002608029c3042f1c8006,
  0x34d550001e2192c400c208047890053908010080064da09dd0801808013af0067e080080800b2d026ab08012080103f0018c4801208000ad080022d020e890064225780000e03c7fc003a0803001092e508026019b5c00fc06278c005808eee40006130110004e080060d01911c800c098c0f7000024801a093968005427b4e000220aff7400de019e6000e08d736003280800b8d0e253082e408188c30026f881f6080134300291c807e0804bad0014a0802a080688700197480200805e73003f8c809005c744000a08002ab20afd8801808004cf04c66880320802a4f0015ec800608153c5002ba88018019e08001208005c9005f8c81060803b2303f978805c080f21d0009a0801008002097cec00803608006851f97f4806ea2837800820a2894003c08a0e110000e4801a080187f01907881f2b40b4401561b3e38004608018f5029ff4821e05c5700276c9979c00a0,
  0x9f2d0800220827c1f00009c80a208013c3000e4080a8087e700092086a3eb00002c807e0b1770000445a938003668474400bc0aaf8c000c08002f5005774806408001a50e0b748032026fe000a6c86b5c000c081016b000474805a08001b7076278805c08005fb002a5081e608003d1009a64858e1ec41801360582b4000c4160ac002a1a6370003002a1b0003c08007c9002fb880380800a81a84bf8800aacca64000c080009508000a7020d3d000e0800e75001600803608160b10005bc80fa081231f0002a080480465f000120801607000aec803c02ac6c0054080207702102480061f8b4000381e9590003c111b0800300841adf00006880303c9308004e5db37400fa265008000e0803c97047354806408005810260dc813208863b90000c08048b58ab00030158a30023c01d3a8004e01acbc04a25393880024,
  0xf317c00282e20540008080e7d70035d480dc0d8f540012080018d047d3080429f411c00380945183000014804e0800e270068c080040800097035da880060ee104000c02169c00440baf440048ba3a24009664a2300082080161900774c805a0b48e8007808015f7042f18800c08000b522203080080801a6904e98080480897d0019c0803b53015c1883f2323b64005e08006bb008f58803c08318410001208020080021d0086608048080150b128ad0807e23f48c0004080052f019ddc805002f8e4007802840c011408a5ec00ac08001df080040f019b55004447a9f400ca1af5e0007a1f006c002808008e102e10480a808003d1989acc804808fff400783775a4001a08020a10833f88024080160f0031d0807e0d12f40052083bfb10000908026080962f00a15481546abc2403ba0803c7100271880a4080452b01a3c0802a0803be10037dc8012,
  0xa1cd4500000c804a28c298005a787304001c03f3cc01560805bb10169b0838008005f31a13708016397614005c08018c10942ec80a808088a50003d48058080017b08002bd012c25018043280400d408012af002164801e080110b0118a880b405a760002208008331a382c804808001f752812c803e080016103e9b080840d62280088082abff00034880aa08024d9068bb48012027a400036080aa8100c874800c2a2a7c001008e1dc100003c8050061094000c0804751015014803a08002a5034170803c405a380002080750700034c80340804c99000c3c80600afdac008a0803a1f03a69881a43cc39001320801f510010ec8068080a29500295c801828e8a4001615dc20002608001f708004a90173d5000a1c0800001a057bcc00ae084cd00012080014b080026508526500b208000954e40c8805c082f0ff00019081b60bb1b4033a080064709d9508026080474b001094801e11d508001e,
  0x666500003a023304008a0305e8001e04f52400e005ba7400d208005cf0c9968801c080c103001f20800875751000040764e80014080927500026080be08013d911e0ec80421c16a0007a0806511001f2480d2376d6802220811a79000124801608006ad00e358841c549ce0001c080039700fd9880140800a67102340802808002571c0c50808a0800b6f3ed264803e7cd4e0001c08014cb000be88014080c2e3000680802208003fb5cc0dc80425abfe800361c746c00a20e7438001ac1cb7c000c2ea0fc003a080008b080009d03cca900180800a570021788030080528100c9d880620801f4b00493480340808cb1000a44804e0c81900018d39a40001230e66400080efd1c000a084f279000348800c08001b108001f70e00a1009c0800fb30faa58804818b118000c080ada5000a80801a080143b0016548006d5b840000608001bb1b3154800a080023b0088e08012,
  0xa7f0a8000c026ce0003a08001af9c309c80e6087d2ff0000a0806663640406461367e800780804c8d00f1c881ce4a291400180813ddd00039c80121f62180014497180000a080134f0ce64c80205e4f3c00100807cdb00b0f4800e080004308000530420b100760801aab0dd3f4802646b8d8000c08018df006a60802e1f0014002059a31c002808042f1000ce4801402f47c00a013520400aa0800067040b288040050718008608008e1003ddc82700779bc04f62e116000500ba8000076080009d08000e360b5bd000808013f902556480a00ef34c001e73a418008c081be5d0003108018080069d14f440804608011c512f834801210fef0002c15ebe8000a0bd84c00128d1500002a1cac4c001806e18400140807c8b0004cc80340aed44000203cce800a826ed78005208004b100e01c801208003ad019f508068,
  0x7c9a9400321d6a880010080092b017d4880300654d800060804357003d8c80022354380036195b5c0040084c4c50002ac808c08005990357c48070080cd2500021c8116034d6800be3bd474014408001f74cc70480c60811aef000168801208004fd1b71c480960804e1701f128800208002c5187234803001a804003408006790c4a7c800e0830dc3000580811e08005b300db24800241eb40005a0b9824004e080017501045080fa47b47c002c080511700055c800608042dd035b8880280800083080017b090ee900da19084c002208001fd031ad086f00803ec90027908032081a97b001384800404484400120871e000540801c33002bc880140821ae5000650804c0408a8000808001fd0a7848800a080035f080037700e3c5000e080567500c2f8806a0221ac0014027d24002a060388004008087dd00a4b880f8a54f18004625b2ac009e4620d0000408634030000488038,
  0x2dee8003c6195000122b7fc4c0156022bb0020808003df38700084dc080122b00261880640804229025680807407676800060800a49156d64803408003ad00bebc8006080de4d001e18806032cf2800082a0ad800421a0d5c000631f5280030219188009c08312790000e0801008001f300f3008024247ae80086667c3c004c01aa54001808000c503039c82f408024dd003084803c07dd84000e0aade1300000880121ed384002a5a851000180804be9000340801e0b88c4009ca805cc0132c27388005a933a3c001603c888001a14dbb400040801e2b0012b480121f53d8009608000e3625aac80980806f61004bf482ce0800b470573f080cc0801ee30008b8802c080051b0046c080780813931000130814e080049d00c41480f858870c003c08028d5000c1c803608022f70007a0808817a5700020086d49500011080e2,
  0x80354101ed30804c08419030004c8804208010690fb31c804208035bf000c30815e01bae400ea080023301060080060800259035d0480dc42a19401d0019e94023a08075eb0001e8801e1fdd140006185060001c080d537000198809602b074000c50b7ac00300800409125904803c05deac005c0807183000b5480460800089178ab8803008a89b3000048802408022a3000a20800608004cf2e82f4802a0804f3f01ac4080621cd02c033408024850364d48044806374005e080115f04deb080c80800a7f0e4dc0815c279368002208000ef080027703c715009e08074410026d880c6080034702be1c8172daf1d80048080c005004008803e0a7f8400060dfe80000a13a7cc001208006790cb2388068141f38000608001af1657b48048075274000a0802a9d00520880900676c80042298c2c006e0805f63006928801c08000ef015870801a0803b7b0071cc802e08006232c80808084,
  0x6146a0014c04b89800960800125d9a33c803c08001a307c09c8004080169701292480b46e7984006008cc94006608000bf066498800822fe98003611444c001e97da5000227d9db400140e9d14005a080713300c5f0807008020ff06711080360800241047634801a081799f00055080ee7b635401280556dc00fa0803ea10008d0800e041e94007c5ce344000608013d918d11082460802f2700272484760800a1f0fe918801e1faddc00064b5950000415139801681daca800068dffe400aa0b25c8006a0800095042ffc8006202d5800120803db5000b34802cd05374000608007b516939080240dc108006016eab8003408002cf00aa4080920800a6f001bd480f40807fc90024b480565e6918005408039eb01a660807e080228500883c800c950f24000a08000533cf8e88014081ee350005f080840802c090045e8812c,
  0x1b90c00060b4288000e08054f700038c800a83b5d8002603631c005e080015b080035b02a0910092080102b0017d4800c0220640034940bcc004e08000c1121350802002921000be080003b0e2a948050080f12100016c801c02967c00600800cb508b4dc802c09d96c005ab99590006a0bb6bc017c085a73d00004c80c408002090acf8c80a808005ab005a2481340812c9500015482500592ec030c16c2fc00a2253e7800182ea89800240800cc7001e30803c0999d8000622bec4002608052eb007be080420800a97043e74802457538c001e5a4858005459117000364d651c005408007ed00211480109a41540020305714006c08074fb002dec80240803a6d013ce4810808000bf08001f31987ad024ab8522801fa037e4c00ae080031d006f0880c4080a2310001e0804e080033b7f0f8c80480800f430de0e4800eab9f38007c,
  0x9e00fc0112856bc000241be5680246080478303471c80fc086ba4003803fa3400360246b8001808098b100026880363d204c003a283bd800e00c7598003007bed8002408000970d492080640d0848008c02234000361ab1a40060a29ddc002a08023d500334080223fa04400420c02880356080062f00334c800409aadc002401bb1c001a08da6ad000028814404ffc0004c30dab800260800c730080bc80480802d8900251c804e0533f0000a159324000c08004fd00ae9c800e0802e57004b68800608048f700116c804608000592bc410805c08063410016788198080127d0ee4a880040801a05008460837a080cdc100048480f418d884003c0808d710030e480189ad73c00a808008e10054248008429bb4000c0369d40058080079f016df4807808056830002f4801408b508500003483b8216dbc000c,
  0x2ca4001ae080015d00abb4809e08012df13fd7881500800277014cc8800a084142b0001d4803e3a6ee8000a0803173012264808a080c10003808001332a2020804008013df002fa0800c042e2800d208008dd2821d4802c080010103df348100391b2402a2080db730008c8805a0804eb301190c804e0503a801fe080031302e0c480a8904f84001e0800e954350d080340a486800120801ec50186b4804e0800ef90026b880060804f25031d34803c08008a500653480fe080007f0bd928806a08079730001ec8044081e1ab0003c480300800bdd025ef4801608040b7004020800c0800a7b2905388024080f2b30003c0801e0801e01038e14806e080003d0a098880c608057a90031ac80040813c4300023480660a2078004e08003c7087fcc803c0d3434000209e83c9000010801c074e68006208057d300265c800405577c001e081dad7000090815c08023a700b778836e08000d31a444c801608004cf04d3108002080065b0219c48024,
  0x84d6a10000c080c2081be1700014c8006080079d08ee50805431b338002a08003fd23abcc8064081159300102c80300802eb100269480c01443e400f20e9c3802b00a6e78012e0800ef90015ec809669f7c0001c08016c3019fc8802a0b76b400020800883003370801c081a70d0001c88026035e6c00720800af30060c880b40895ac50000e0800a0801f4900c4d480ce04a2900058080031d247e0081c803f9f0008a0812ab70003cc8020080be7f000cac80d20805c3300927880120800737038ee4801208004810066d080340809215002ad8801e08000e501ce84812e0801afb0010f0800a08012fd001a34801a08032cb000e38806608009ef1d0864807e0802f27056f20809a080694f010f44802608003130be960801e08006a11e826480360800b650c8cc8805a05ffec006a080510b0006908188080011915046080fc01ef0800a003aa28004a0800a857a7c448088080308501d34c804255aa00003c08000ef1c18f880a4,
  0x5018d0042c080b0cf000ac882d2080080f01f33480ac0800e5901284c8012080d88f0013f8800c320e80003802e31000b808002932604608014448df8006408e3b0000ec11d74000c080316d0018ec806c07f00c005208002e35154008008048eb0002e9180b4004202e770003228d8f400be0800059b701b0809808002a5015800803c0800061029348802e0eb02c01b215302803484ae9e8002e21d44c00063e38b000860805a9d0082ac8106080007f068178813a08034af0091fc802202c700001826c130001e4a1b94004e0800823d76b088138080038f01e3a880f808048b9033e78803a34d36400c808001bb016bdc801808018d716f25c804808004c71cfcc4804c080c41f00344480360800313b697f080ec1690b8006608005db0077a480d00800b6502d8348120626ea4001a03c458014a1100fc00fa082ff570003908168,
  0x801f510c1f608178080038f00f0f0805c248c48002e08007eb07143c800c12fc3c0048080015100c14480e60565e8003c1a3930001603c68400620800ad9022c00808a080033701502c80160800b930867c08026063bb4004602e158006e080023b0842ec8030023ddc002e1dc8500018080015d03fea0807408004a9003b4880dc0828cbb00018083920805ffb01157c800c0ac9cc052c080028100903c803808324d10001cc800a2968c8000c08000ad01a550803819ade0005e0801b310012e4801401a50c008208b368002608004432234a480120fe8d80004080cbd7000d80800608092410004bc80480800c830779ac803e147488004608002390cc80480020804b1f01284880100802afb00106880302d93d800420802beb001fec8032151910005a4f804c004e0817b870005e080b2080125f008a84806c0c8e8c0072080e2c100270080320800757159ea48046,
  0x8000b3046e4880506b4ad800dc0803215000ba0800e06e93c003c32e55c0058082cc1700012c803208035c3010bf880640359d0001873614000788418f00012080074f003f6c8006080091dd2eb20807808000efaee6708002049c3c007608075e5001ec0802c03462800ba0559e400ca080023901c3e082c408005a7005fe88518152708010c0800233080030501df11000c0800653011358802404b210005c0800d130012988046080000d86b794802608052ab0003a080240c7d48001e0d279c001808372eb000094801e080007102749080780807741003a40809a03c054004e080031d005af080d2080089b3a6efc800c080298f0063e4801ed2b2080026080058104b3d4802a0805cc900786880340802cff05e71082342d1f38005c08000a3048ad08046030ffc00120801ce117982080208aa2a0006c08027770091e881003848b800e073e488011a080110b004a7481da,
  0x195d7c0006027728001808001c12e35e8801002f658000608391f100017481260800287415d408042098366500000c802408003ad01395c80360800a9f003588800620a33c008a0808e750003d8806e105e44000608001f7070100800a951aec00aa09c47c50000088006080824300152c80940845efb00023481820888195000020830642f19c01ba4fae20019e0755040126c12a3800ae6fd104005c080364d00cdac801e080955700482880040800925149400805ca8b678007c08825ef0000308036b80e6c0098080082324dccc802a634420001602a7d400380804a890266ec800434acac0012027018005037947800a8080027700b2e8812608153c00061590500090080008b163790845c08076b50007588072080307d056aec81bc234cac007c622bb40020090038700005c808208000c71210208012021894003008016f71a8e848012,
  0x232eb80016080170900d554805ccc6394004c0e8bfc00361ac6400018080033d0392d080380ad4e0003a0806f1f009ad4802601e46000720a147c001008064c701e924807a080fa5b00017880a83dad380058080006d209cb880c0361488008011bad800541777c0028008037a304eb40838011b4c000960804a81001e94802208685000081156c0003c080142f02c7b8800a498aa4008652e218004608000ad08000b50a9be5016e03ad4000800800fe9002240804008000f1aad54080120376a40054675ccc001e080919d002c5880360800dfd033dbc814601a9c0003c08002bda0f868803c08006850705b0808201bbdc002c08002ab00834480ba6ff38005e02138400036083aa290000548002025af0001805d820000c080175d07e748816c080083f0021308068056560001e080b201000784800a08005d105a510800e,
  0x80f445000748802e08008537b627c801408086cf00080c8036927668003a0822b40042378c90005a08014bd0171b4805a08eede300004880e043a3f8004e0800623172294832e023c100164080c3bf0001b883640801a87030cc0802cac08b8009605a55c000a0cb748000611be24001483bc3c004c0409bc003820371c008412eaf40012082ca1d0001408076394c74000c04e96c00546d3e2400240a56cc006c08001f74359fc8042080069d0af2f08006082793d00012c8020080d603000c4c800a04023000260800905003214801e76a458000cd43c90006608003d705a46c803a028bf0002408028d9039a38802c0831b85000070805a01970c056e306780003042e0a0003208003b351d13c82a65eee5000fa029724005008001330593cc808e080013d08002f500bf4100321e8494004046254c001a,
  0x803ec9000a8c801208003b90483a88068c1c6a800288261e800f60800935030054800e0651b0003c08134c30001288042082a7030003bc8016080002f08000fb1bfbe9008a08001f3028a34803622ac5800480800cf1005238803608013f900e4e4802c034e5c000a08002411087808030d679a00014193228000408115f9001bf08060080007108004a902be31002a06b1cc003e085b4e30001608028a5351000240c9c4800e01af288003a0802c3501ec848030080098907c524804e080031d015348804acadeac0064080016101a6dc8006041a90009c08000a7024ca8806c05eda000e69e5f24076e08023270018b8806408064930015f080121eb514003807b2e40006097f7c100001080040808a770010c88024563340001e080a91b00066c80380800ed1014e4c801c08177d30001d48002b8a498000a0801dc5055b548054080010f01599c8038a4a394005e0801f39014850808c,
  0x801e3d00384481a208004fd00c9c0807e080dfd500075c80d80d476c00720803335001c50800e020c1400160819f21000138803c0509d000da07bc340012204dd8002a0801a6901ed6480a008005776c8c64825a0804bf702cb1084660800c2f002cc4803e0831b950000688006024db4001e0800883a75c408006636e8c0006159848000a080071f0079a480680801a05003b5c809ab62b90001a08001bb080046902413500222b6938002408005bf005f70807402d758003c08009a9171290804622bb7c0032080020b00fc80802808008db003930802a8096dc00240800dc7401c048024154d7c01640809c5f00058c803001bff400345556cc0054ca45d4001a080011901eaa080340f7b18004839c4f80162178794012c08019a91806e480d40fcd3c02e85ca964009608000df080016f01839900400800f0d02de28800c08007f70121b0802a023c640030,
  0x334f7402900812deb0004fc8034290ff400961038a8000ed058ec00b8080246b0460ec801402edbc013608042970246d880fc0800313032280801e080008353898c80c6080009502a588804819eee8002c9e5e70004e1802fc00ba0800fef1fd3c081320808927008aa4801c0800dff00966c8008080083f0189d4801c080038bc9e484809608011c3297270807a08009fd6a6bd480462278b000440800053047a08800a854ba400960800493034248804a14b6fc0006080152b017bb88054080003b080006b092ce101ea06375c022408004ff003c6480ea159610008808000e5158a60803e3eb04c02a0080a29100016480c6836f68000c095fc0006c81b8d800100f4fc8002a0ec5a400120800125080015d14b0b10048080bb4b00294080b619e0d400a2080071f05c1108060044890001c12985800240d7c700060ce04f000080803eef009e00807e,
  0x8676b100014080de0808f1d00731c801e08003371a0a08808808003ad025488810a0fd32401620906531000020800c01af680036080181319716481140f11bc01d402a79401da10c418001c0807859000d208068ccd91000a8075700000a5356a400d22fc028001227b154002a08005cb0ad490801254432c001238494800960bb5cc01a605cad000e8080020908005d1007a41000c877d580062123a84002810018c1002d6c804e0bab5800ae1e01ec001a0953a800640837b6b0005a080f802e190015679e9c40166825b88002c080013701bf20803a080044908005c9007b85002a0800c5f3454f882e407a41000420806b41003f0480040802051008f6480020802c170013c0800408136c7002688802408107ab003330801a1fb3dc0036cee390002208018a726097c80020729e800ee08001a50944dc815e08711350001108112,
  0x44997c006241ec70002a844e8c0076081eb7d0001b0802c080079f86add8806c08003f1275b008078120250004839578000940802eb10016f880725e0cec0012080051b006990800816cc400070186a20000cbf0028007e0803091003a5c80840a8c0c007a0800f4f017c30803a08418370000cc800808011c500b02c803c08162b300094c803a08009c76733e0816e080d1e30006b4801a080335b015130800c677288004c34ea20003c5a27480002ad36e400160800773003078812c085494100006084c205e434005404cefc00920804cf3000d70803696cb3c0018080022d02c02c800408003d103e31c810a08069890002788010080001f08002e322b2290068080351d0004b880407f264800020802b6d000a1c801808016f902fc8480040278ac00080804fff00e2f4801802b8ac0006ae01a0003c2b42d800280335b8008608175f30008ec8006,
  0xd61f040138080031d54ee8c800606ccf00050080135705177081080801b471ac4208148080017f080082300def1009e081fef700116c804610ef78028408007bb013700830c4389f8001c080074f1072b0802408002571b1e7880140800fb50fd1c0800a0964aa700000c806e0805e2d000cb080a00825cf9000b708014150f580064080103f020fa080180816b3b0008108012177654002608003970c1880802e08001153be1ac8038080006d0c39c482b064d064001808019510009cc801235e80001160800a972dfe5480ea08087a1000400800608197cf000c14801e08042cb000bc8808409245000160807dcb000234801e0800a1f002478802a080a2890008c480260802da100104880640209a0001e080683f002304800808013930a74f4800a080011b0fe88080540e266800304848180038082c1dd0005d880f0084be2d00009884f2080107957d964800a02c490001804410000180800b51191d30803008001750d6470801e,
  0x8221e3000f0c8042080002908001990ae1e100240b9988000e96eecc009a080004906250883081f8f680040065988000e080159100f4048082dbf4f8000c145bc00018090d5000c20800e27001c9480e2080041b260148801e0892d40138080036d2d38f4816a080023314ff9881321c29ac004208087a90041e0802e0332ac000caf8144004e0800ffd1d7270802001cdf0000a2bf0140006080b28b008310801a0800af3004e94801e93d1800004084ccaf0001c8801a080ef4d00119c80b482748c00d801ec9400160800101549f00861a052dfc005a51b4580010080003b052a588012082b64f0001bc8006080067f009dc880060816a5f0005648012080063d0070988018a123980042045c3c0086791158004e080015100a7e480580803c5b03b6c4801a080ca7f00170880280355c800540802ecd09576080480692d00098408aa0000a,
  0x8005ab0039c080a8034bf00348cc252001640a57e800040805c3302d030802406f348002adac7e400360805633000c48800e0829255000184802a096cf800183f132800242937e0000a08006832ae0f4803c080e6ad00021c81b8080004f046564811a054230021408504c50000a880ce080371b00105480723791a8002e03a67400900b12dc00503b1cec00540593a4003c213a9c00161a81a0007205736c000e0f1ba0001804efd0007602763c016808025ab056a5482dc077694005a195fd8001ecce6f4003208017c90009e88088080051b1194a880a20801d3511b14c8020080161b001714801004386c002009aeac004e67bab8004808009a305c4b8803c080141b011cb080760dcca401b88462fc00789583fc02500802cff020094806e08049b5027b788084195980002e,
  0x800c9d00171080383d85e000340804dfb005e388020357518003008004c7002eb8800408339710005708006080010f0947dc800c0807b1d0003b4802a080163d03fca88012041a5400064ecd6800142174c000540810f570018688030082bd6b0000c8814a083525b00049c81da080bfa1004b70805e0a7de400680803db503f964830082e704024c3fe2ac003c0800313005684808402033c00462d8340002a080183b00ac2c800c06177c000607834800a80800b570216a8801808017f3000e28806e080109100362c801c08033ad00648c800249ec50005208002f50364bc8018914e8c003c0800bc369d0a4801e080016f4cf818806e0800557009be4806a080169f244c38804e080f0c5000354804e0802861001a40805468b9c8003c0803d2100e82080785fe6b0003006ae90004808174e50006c080da1168b4018c080009508000e35370c500d226f810007c5e1bc8000c,
  0xbbbe850000048072080006103058080640801ce101333881f4080bc3300a9f0804c01c6980048080490d0027d880d208002f501334480440822c1500070c80480819fb10010cc80e408003e504087c8022080023b040f20800c080a585002d48805a08005030244ec804208002ab02fdf0809e08000c5080074f01342d002e08005510031c88008037358001c08001cf0800355026d9100360803c1f002f6480180800e3b2a423c80d2d5621000485335e0003e2a668c0006080782b005248814e1f1e7401ca4843d8000c02d6d0000c1d7208003a07a334001a0b977000344385280032080a6e7000514800c0819ecb00087480960801d9909cbc080600814651002480807c080001d080013945ef5900960831693000144818e0800b7b04754080de08002690214dc82ce080098f105e28802003825800060801c2b05984c806a079788005408001a347f82080541746a8004808025f7037db8825808009071ea6088176312a1c005e,
  0xa9835c004c25368c014c39c434008488094c0102080045d260e308054080012500d14880d207f5a4009473f89c000c08000e5014ebc801e10438800060800d3d2d1eb4800806e19400be0888f0000e080132d003574812c01d8dc04680833ca300017c80640800fb3003cb48012080293f0048c080380453b0004cd9ac88003e0801727159a84803a0823a31000bb880480802fcf04fba8806615ee2c0012215e68006009192e1000018802c0800f5b092a5080ac080836900e95880b00804d330006688064062d90000c0801ca5028ea8804e0802e79003174800e01a920001c080006b08001c9422da900260837e8b000064810e08000bf0169408028080097755d7f080540320b800300815c19000b58800808991490000c880a20cbea1700000480d004dc4c009e08000b508001013bd2090228582b68000c104f30007637c1ac004e08057ef0002e8801e0812ef500108c8014,
  0x80cf3b006fa88096080b74700b4cc811603638000f40800905bb5978840e02e2b401d4080040f1cad54806208000ad02381080280801271000e40800208005cb06f824801e0801ecb101080803a050cdc000c4bcbac005020015c00120837757000070807e080064db0e20480100804c61000474802608000fbd34c68801e7f353400542a44cc01020532a0002209738c00060ec31000aa080137b00323c815652f1f00064080480b0007388240410298002c080368f0006d0804c0805e1b003948812e0814e1300184c80fa2eb28804080801cf3016a28801a12eac4001e2954d800525d1e0c0032084c391000280800c08015bb067628803a039d14005a081c9af0012c0802c46ea180024080b4e3006c20802a57fcbc0006080064152a0c08052080004f08c064803e0806809000fe0803408033d30004688068086767500008880600806d7f000388800a1cc05c0044,
  0x80d23500228c80a20d8b58000c0809151002190803e21950c001808062510057dc800c11ee6400ae113ef0003c037cb8003a4ca4fc000c0801931008a24803c0810b2500033c80423ea030003c02776800080806085005a68806a08023b1002cac80081747f4000a22e69000320804e1d001274804ca108d400560800cf700314880a6080078d113fdc81e2115b58049263adb400e4599df4000a25cb78008c080ace7005c80804624ec1c000e080098f0fc4e8802e28ad0c002a080010f221a1880200803085003568801c08006556e38b0804404a6c8001c085ac77000210805c08018ad015dd8800a08000c125083c8044080ba410006bc8016082569f0002d080c62f256c000c01caac00020471b80076080135d0c4a04803008063c500060c80360800223008790803208147a100016480780803533001604812a13a8f80012063c840036,
  0x800529011780804608d3fc004808b7dc005a08009a91d9730805608005f308006ad004a75002a06e0300058080014b021c00808008000e9024700812408000b50d86a8800c074a60003e59b54400580802b4b00437480e408000970800185032c1d010e08001190800161077b5100e008dde1300001082d06a65b0040605414400080803c3501fc6c801208017230481708012080afcf001264801608050830090608030080abaf0002408020080040f05ff00801c0800e71001b1880062d9f3c002c036fa40022406b6000140ae0b61000008806a30b67c00380800b2300703c803c143d3400060683300030358d50002a08028bb002e5481b0080300d00636481140805917002aac8022082dd49000090800c4f8b8800067ad74400080262ac00708c94840054053514004205217004220969dc029805a81c009208001d302c888802a32f564000408004fd0d08848018,
  0x800e7d008c34800e080337f000458804008021e903f198800808001611deb8880280802b31003f48800c132b1000a20800f1700b13c8206cb8d0000fa08000e90619d4801201eca8001804ba68001a080050901fd2481482aff0c008c05de54003c081979b00077c80063260c80036080060701f3f48034080456101a4b480120801ad5034560803602250c002451d53c005a02af4800060833f400cc096688f00000c8066080020901aa1883920839b5d0004ac800609082f300002880900801ddb025318806c01cb20006408011592d7a88800c081741900018080ec0801de1026d6883f00216c8001008004a302fe3880680802513101c78800c08018fd02bfc0800c0802a97030238803a1fed5c00540802b4f08d4a4801808b206f00009c804803edb4003c0e54340002cb59100016147a74003001d8a400241000029d45c14800c0801e2506bbd480a808005fb07665c804a,
  0x800cb903d5e881aa47608c00720801aff1f05d080161b7ca4003c300ffc0036dc0f80008a13b78c00420800293101d48800e341fec00165ea8e00026081662b000134800a08000ef07d9408006026364001ad5b80000a00294c000060800ce317e74c82d24d519000d82bc5e0013608004c703d41c832c0800eb9000fdc801c4322340096080016f1b72a8802408013f9170a90805022e9b0000a0802ed305936480c803ea34004208006d9025468804008137fb0006a8804208020ab000b7c800204fd6000124e424c00be08018d9093a80802669331c00702a939c001840d064003874136400520816add0007b0807e080178d00216c802a08004cd2bb24080960803c4f02187c8054ce091c0026037220024648438402ee13d88800723f0b4400c006bbfc006c7150e4002e0800d1f2f75a0801e,
  0xd2de24006c08104a1000bac801408040bd03a774801e0832a79000068801008043f9003e8880980803d19000a78819c080136721eb50804e0d848c002c555ed400a825e524013c080290300063c82f4080008b0646d48006058f2000085a5090005208001e71dfd6c80721f9ae8001802e308000e0800c41416e6c8042080de3d003968803c080083f238e4081605a2d00011013fb200174081a8f90003c8807e0800e5700463c812c08ddd6d00001481200fcb8c01c208010b1000ee0802208009f506a2248008021994002808001cf04a7cc8078082ef3d000744805c01b6ec000a019f800006081b2ed00008480240812b3b00090c8042080016708f958806205110c0088080285b00ee44806c02463c01e20805c4d000358802208001cd01389c8002080038b00a2d08016081ddd7000c5480660316080006604794005c01d67401b6080202d16d6188090080df670018c88270,
  0x28d6000100800c31003a80803e080d7450007e4802203834000600804ccd001e00800c0362e800ce02403400d802b984009a11c598030e08006553f89b480c0080d3eb0020cc800a03cdf8005c08007735a8900801c089b8d30000a8819a0381ec014a0802acd00110081c201e3c400d008454bd00012c801e08003f12824e08072b40edc005605b45000222e1ebc00780803f3b003b1c803626e2f00038c80e00004008000c12209808038106930003a55070400aa0742b802a608292090002e480fa080835d000d9882060229b4000c0800935da3b948018080f4a30001848022080064d422b50808408001c92f64a88026080112724667480a6021810005a08009850b11bc803811998c0022091e1800360819c550000fc803e08004c1015680800408295610006d880560f06f4008a08014e30128f8806408001a3080025900d95100388ce4800136,
  0xa968801420800f43001ddc82600854e5100002c806a0352800092853b4c011802289c000652fda000126784a4005408003051386b4802641f708002a4ae6fc00d008077f901386c8170080010f08001b701961d00641b426c00ec643364001237625000481b8a2001000800029111de0802008000ef0d8820801c0800097080028709c79900e608008e9020f448030082f39900014c801608000bf01e6908044080b69f0003888022859524004e0800acf05f028817a0817f8300084c817c0818a43000164822c08002d71d29ec805408000c11a5e0c802c0305440006080962f0046b8804008063c1000558800293602c00300802063000e3c80ee6ad628004e080685900195c80740ae55400dc088770700002482b8c1beac00020803fbf01a218808e85ebc400440e1a0c0024080701f0055c4801e08102df0001c08022040f5c001208000df60f88880140801b05082ff08048,
  0x5f61fc000c080138b01452c809c08c33400b40816a230001a48044081a2c100010c807c08010730248048006080141b1220d0804a080097730f0dc80e808055d900039c80e415d014011008f204001c08094130006b4807e257af000480800071080010107d0a100360ac776700000c800808000c1080014b018975003a355a70002008049e5001750804e08001df14896c8078d237dc001c0800469080083f00336d02a811de8400ea0802beb015bd8808ed8779400f02b227c01163c9b6000e8080030508003fb00add1008c08002ab080079f006ad902c4080e4170003d0800c080028704e75880220800d0f20406c80020214d0005262960400060846259000420807808acf550000308020080130d006b30803408001a5ba8d188078569178012007bc780032049cdc01ce02e25802a432eb30007403c328001002f328000e020f9c000408207fd000264801a01ebb0000a08089db0008dc8062,
  0x80629b001c208098080032b0fdd308210080012500c710810808053630008808148080103f0df1d080ec08378ad000058802e08066f500048c803008044a1000a44800c0a0b7fb00000c800e0802db50014d8800a0800cb50bdc3c8020a384b40022099d50014a080089b01a40c82a601bb10017c080e761001e98801e08083690002cc80240801e2b0033bc804c638f64006e0cfd4000240801aa70396e880220804d81000e94801a0800aab1b62008028080224b0496b0805aa20f6c001451f554001c0843d890001d481ee08000df03cbc08238c845100018080121d0091e0804a0301cc000a0800827002f88803e0800aa902560c819804d0fc0054090b7cf00001c803003d75c000434c6bc009c2c4e94001e08002f505a7088030c51d3800c8087b2f3000068804c080085903edc08036080903700266480f207355001ec05cb18012c0c61c001b6c9a5f4003a080a1e30022e08036,
  0x60c80006a08035dd0397748302080059f00ab68808206938400200cbac40046080064701e22880500800e3b00330880607aab18005240eda400b60800bcf02b52880b4025c00006a3aab14002c0836c230004ac801c08497ad00003c801804caac037e134850006656ec440036080159b003438803234aa640012162670003408027d1009d388086080793900034c8028023db400f6080010101b600827e08003d700a3c4804210aa80007e31e0c4003a08031a90051f0804e08003552436b4801813c9d400140803f0b04157c800408093f700de8480988645d40018135cbc001822dc84007c1a037c017c27efbc010208000df08001910c7c910226090d40500003c802c122614001008005e7333e34804e0803d9d017b5080ec080215f002e5880400805f65000948803c0802573002460802409b5a5b0000188014150fb0002408000b30800161159f290064,
  0x802fed010ab8801e684bc4003c085830100003c8030101754001a0247300042080013308005030105a50066052be0005884df5001a608017b307858484f81c4c6c005e08000df01d298801e581b7400ea08020ab000eb8801e0840bbf000054803008267e50000b480680803f3d00037c81d436bfcc00343aceb400060800065080006b6f77a100a4b3e0a800240886d4f000050801808056f30003a0800408277ed0001c8800e08025130041a480340cecf4004208006a30791d0803231982c01ec08013df02863c801608353e700076880240619e0002007e820002808696bb00003080f80834057000320800c080388f00068880dc0801a03026490805a08003d10d8ad48012080819d000438804e0806f610113ac805451d79400663814c8009c0690f0005c0c1f18012a0204cc0026085398d0001e880d605e314009e0804369008c508144080c253000218805e0802ba900b10c8056,
  0x6fc3400460205f8001e070a1c0084080c7a50047ac801e08004b1008fb88014100002f7d1d7080120805345003c64804e03071000be12354c000c0814ecf0003fc808c080089f0747ac80ea0800eed013db0820e08271010001a4810e080b8f70005288014029810000a3fd20c003e0813dc5000200801009b5e0003609a50c000602e3f8003805f318013008002c51f8dc884d4080268300315080186144c0000e025cf400d801da1c000c6b5ea4004069372c00c8082588f000c048028032d6c0056080157f041870802a5fdff4000a081097f000828802001fbe800e40256a00066080a81d00038c803006bc6c002a1a48e00010080ec29000b408002080ad53000cdc802408001df1b54d4800c2f95f4001e080753d006d60804608008230164048062080043f093f50801008221c900135080424d33ac000208015290116788058,
  0x10b9e4000606f81000480ddee0000c0803f8b025cf88042084b340078080189b08c604806e021a48000408d41e9000030800e2269b4002a3d0400000a0c4dc40036080037700768080063dc854002a155ca0007a08032150034ac80369331c001ba08001cf2e692c8302083555b0002088022083dabf00006c801886403c00360802173000858803e080201d000c4c802e0696900030080119b01a9d080360800407332d9c802402a87c000c355854000e08e89800540800d691a8d6080348952d8001834bbe8001a1260c4001e0c16d8003a0272ac025a081c97f000550802a080222b061264809621947001420576240012080042502d198805a080649300890480021f7030003ad64844001a08008ef06818880a6080011903d7dc817c14d5bc03424d87e000a008009d9021ae0803801a4d00006,
  0x981b4000605d1f8003e112a74000c08181510021dc803a0800175047b808030080025f281820801456bfd8002e08004812a4494801e08029ab015060812203ed5c001245e4c80016080582b00108c8006080dc3f0003c0803208a37c000a08030df06df3880d20800f3129796c830202b8e0012a080f637000c84804208006f177e848803c8d7770000608584a500003c804e080039701b25881280801b731a0c0880c4024090024601c8840020080025108002dd00877d00060800985c0456880de0807c3700aa84807e08018c10158c080040249d800ce08030fb006334803408005fb085ee480188509a4001408067ab00c0f48012026be8001c0b1a80000c08030230078188056080556f005854802808000530461348074080821f000464808a087afbf0000b08010080b3e3002c7080aa0800c5b002f2c84500834b130002fc80060803217000c708022080457f0003cc800c08025b1006fe4800e08001f30ac408802e,
  0x227c64004261cb4801100904261000028824430c00000f208070190009948078080062f005cb4801c0800833093954804a080052f006820803a166194001e02e7d0001a62bf04008259fd78002a092c4cd00003c8078d96d7c00a84b6b34047002ca7c00240800509024a0480340804dcf0049bc80060800f4d00af988002080470f033d9c801802b924001c3589ec0032080035f00bd688084159830030cd2ddf800e4582d3000e418c248008a080c46100124c80160812b6b00061880300804f3f00268880060fc5ac00600393b4000c3c903c002a228cf00030084690001403b8480046a025dc0006b65bf0000e0828013000124800abcc8e0001e0314dc001e03187800da080015d08002230bbd3d03780803745001c6483a202474000220808ed300c414802408005cf3a5e0480560bc218003a,
  0x513d4003008005f31a32f4800a08001070800335024f190014082069b00037080a203464c005816425c0008080ed8b000394801e150650005209702c00500b8cf40004091472d000024811408006076d185c803e029980004c10000951ffe48802a091606900003c801e08002a5264288803c083cddf0001e0805408000c108001cf17ee7900263512e4010608019b1003f60877008113db00010080040804bd9000c78800c0347a0007e0e9fac00080804b4300098c803c18451c005e08061c90119a08014080157d1fa038800c01b6e00004080006b091a5880141b9a3000ae04d9e4001c1d130c010e0808cdd000780801208006df002d8480840b7624000c0803a6d00cc3c805c0c1f24006008004490574cc818677f768008a2ee75402a0068344003001e63400360300680078080187f0026f8803008003fd2df4d8801608002e3080055700caa5004208046df0013988036,
  0x8000c7040e98805e08001a302e224804e036c300026080177b044ad480161a45e8004885c63800080806467001438804208024fb00113c8040080002b06f36c807e0839b23000498805001b12800c00a64780030166838003c08019fd0b1ce081180800e57107b50805608029a100122c82caa861100208080088300ada080c83614f000060800ab501f64c80940800c6d02d41480300ea20400020800dbd01c1688016080480b0003cc80445046440010080dcf9001a1c809009ed25b00000c808056516c009a0804bcb010ad0804e0859e970001bc80980804dc90254bc812601f0780034080179b055d708012081aa710007a480fc14c634007a611b4000524bee8c000816d60c001e45f6d0000a6ec67c0014080820900046484260d36880330cb63080022080019107944c802402358c005a087c8070000788048080122b03190880b408000c51623f08032,
  0x8026ef0339a4808a08089d10001e8801c080368b000f0080789d017000440b5d18001608072d7000384800c65dabc004e080293f0047b8809614b284018e0801319002b6082a001a720051608007bb678ebc801601e6a800387171b8005208002c50776f480060b2ba8002067a548006408000c708002dd044521000e0afe5c00360cad98002e099bcd700002480620803f670082d8801c080008b03bc40807a08001df080021d00e78d0006080100f007cc0802e0800d2d002c1c801e08117d10001988044080003d080006dc12f210010080004f0800065078a81000616449c007804215c007e1dc478002c0816769001570802208636a70000848104045874031c01dae40126b60ca0049e1a92bc006e08004e11793788012a073bc000c080275f0ec75c802808007552e73f4802c1312b400463f493800aa6cf10c0004080040f00612c80140800259008a64804208398570001f08024,
  0x800cf742f22080363dbd24001e01b178001e08161030000ac802201e4c8002a080ae4d000fb480020800fbb0b5ba0800c0f80f800220803d790008c4800e0800eed0198c88030034dc800160809f8900197480920805ae50015f882dc175840014204b87c0038041824016808e230300004480845c36a40186080092f89d7a8805403d940000a3bb89c001e081d7f700033080300823c590002708078738ba000443aed280054220250002e080022d013614800c0802777000a748038083510700011c80160807f310005a080e41a92c8001409c4e3f0000108024616798008224459c01c208561c700012081b208022e1002af4822c0800d1f3d3fd482e83fbd54000e080091d2f7d78801e06b44c00100800827010e8480022dc238002a0347540028131bbc00020b4cb0002e081e90d000924805008e95ab00001480040800359767db48050,
  0x11e8dc001e27b9c0006a23cbd400120809917005da8800c080303b0006908026080094d0337248048080298701f964801ed8e43800ae0b13ac0006118eb0003008028d9008cb0808e0802e37000d5c800e08066970009e8800401e7b0027201c79c04c2094c580186b4e7c4000c1cdad4004608030710040988032368be40024420acc0072020818002e0800277018894805c0875499000034800a0db840001a08aa5bb00007c80820803d430046f880b4506be000422b37c4002603f71000160830257000054807e080010d08002bd0a2a09002a08def4003c03918c000c08001f700a02c808c362f8400d603f600014008005c901e38080c408079c9000d0880500e6158010c080011908001750351c1009608006d30134f48378082662100056480de0916c95000018802418d1a0010e0800ad900660c8014026a4400a2ad42d8003c,
  0x80085f08fcbc805abc9f6800ee198da4002608001b70101b0800c021688003a08000a330221480380852e7f0000c4801841318c002a0818fad00019080400807e430006f08080030a90003008004450061d0802a859784001c085d8f300003c80300801a2f1dd0248006080cb35000cd8804e080013702624480c0b74d7c003008028db000804803e8868e001727da93c0378019cec040e121dd0006603bb740074020104007e080c03b004780801c090f9f900001880440801d7515a040801e1de2dc001c12bbd4001a10001f31bdd7880063f2654004e0800fd30088d0802a064a140018249184001e0817ab9000a708058041400001206156c005a080176302df78802a5d132c00380defa4006054258400301515ac001258a2a0009a3b1dec009e09553000ca13ab5c003c0801e4d008ea48014,
  0x6bfa3c001e59cf700002080090726e984801e0801df502ab50803002d0d0001c08007cf65fec880681b9d78004c085519b0000f0801e0800449363684806608a5d6d0000d8807e01e114005008030950490c48090083805d0001ac808e08003ad307e9080800805b1900f4f0800c080854f000aa8803a080110b01edec80080800ce5400894803602a8d800cc1c58b00514191b3801e60803eb90005948014080135d06fd94800608e828007c08004c100e43080ba080003d3e59a48012111fd800860b83d37000004808208035b705de888026080006106638c800c01e0f4005811a7ec01560800277019458807a0c56bc001001a0f40002100001f22c9d08084081d2c1000178800608003130d52b4801e0800e570542e0800a08025e10012fc804e2a0750007408000d34a6888801806386800d60801d4b031a6480de080020b062df081d60803aa905329483c618ca180154080835100e3d08002,
  0x1a198003408178ed0004b08030080017b046c508002372724000c6a45ac002856408400b604d3480018080067f17309881ea05457c061a051860003008002c5007b808010080005904c920805408006fd06ea18801e2cdf54005401bbf4000208002f9caa6b0816c03db4800240306f000780800b1b0872408038028eb0002acce60c000a0873a8003e08013ed0bf78c800a088460b00004880120802b990019bc8026080751f001bf8803c08004190bf950802808000c505b860800202aac4001c15848400b60802eb1087f68802e0800443362db4804826f19c00207e0fac008a080cfb3000118819225b454003a080028301572085a20802ba3001534801c030c3c004805d7ec00200802c570020fc804608005d100505880420800067175c14801e430788006c0897c3f000030801e12012c002a0ca9e00026080030501fdbc8004,
  0x7bdf0000c08004631e5488801c23d120000c080664100d7288008080915100056880182a9628003c085b85f000250802e0801f99079d94800e08003a90ff3888010080332503fd08800c08001a50800359008ca1001e0745a4001208171e50000c080420ac2fd900000c8006080102b003ed080a8080006108004d502da21001e675b34003629fd48000c0fa920003603e9c4002a07062000140c31180046a90344008c08005815723e48022082996b00045086ae0800df300101482525e91d0003c2ac228005c0812f5b000320800a02af6c0062080496d0152d8803608007d300a09480307fc024001c5faf54000209a9c0000c08012bf0068088030a14cf8002a080122b00916c800a080243d0026a0806017c3a0000e780c04002a080026b0080b0801008003a9086b5080206c9d70003c080170f0252c8800c437140009c080018d00bd388048cf9ea80060,
  0x8001f708e5bc80363dea10002408014e30d3f1880160a06440012080044f004218802a080103d0a98fc800c0906c270000248012076e18000c02c7300006084c66900021c80080804e9b000a9480100c2dfc00441df7140030bf596400960803623015400800c020848001c080013908ceb08014080066521153880dc0808911006450815c549be8027606b6dc0596080232f0ccd00802a3285d400220803e810010c88038080201107a6488012076594002808003cb01149c80065b1808001a07d884000a080004f246d50800208004bd011ad4800c092190100001c80a808002e75a7cdc80060801115035a68805408102710002f0802e080055104470c801807604400c8963f7c0076020c88011a11526c007ac710e0001208000df08001190244c5006a0804e8b000978800635badc00c20766b8034809e788900000883ea0800ac101502c806608002517e9bf8809c,
  0x803f3d00269880788590a8001c080790100351080780802c0900588080ae08020fb05dce48030081479100012c801e01b0a800c2080a31f00891480100800e8f02376c80aa0802add0617b0803c0803e1d00fa28801c04b420002a0800745da4e04806c1b665400b608590c3000118808267d9dc005c0802905006a2481382c2b7402a401bbac01040800be1001e1480b4080048b0380a48112062f400068081127f000530801e0801e0b00962c805208011ab49629080908c0010000808041b7014420801608007eba89c3c800608000ef02f9b8805408007373e028080f0080da71000660802c080944500225880480809f80058db18d8009008002f54c19e8805a69635400b008024d70008e48250051b940170080086932191c805e0807e67002e98803c080064700e16080262c905c003a492c6000780502b000680806a8d00c020804609669c002017264c003c069e6c0330,
  0x80001d08003770b9ab540300828b0d00020480542161bc001408032b700a30480b20800191470040800c080809500bcb8857e08011c507042480100889015000144800e0819cb100143080400800f0b025650803c081a5af000c48806c08001eb08002090088e1001e081610b0001a4800e080189b01fd08804c0800de50037508050042c70002a02e2140046080007f76bf30802a4523940008080c8e70002248016081116d000120800808091c9000250801c0800593026ef8801e12f354005a080cfef0056b8806e0cdd0c0022289068001e4ba1c4006e08a31690000d080ae6e4994008e080022d024798808a2053bc0020080310900247c803608006bb03e618801e080b6570001ac80b208007d3003b5880aa1797dc009677a1a8046203cf7c026a080156b02f54080c008025270047c080066b68f4001c4b06b400420803bff000cd880120361bc005a0403e000060805527000c84802a080001d07bfc08014,
  0x97464006c2bcb3c001e0b0010000608091bd00051c80cc0f1efc000608b97a7000060801208007cd0236ac80120802fdd003a98801405cf30000a02f274004e08004b10145808144184938006c0800305011b20808c094f2f10000288066045c44001e8edb0000160801c3d08b3748056082aa15000118801255333400600801b6b004324804008001d30454a480fe0808b0d00053880580bf47800540801bc5005bb0817601b4b40136080094903e628828a088317900003480240806b9f00561481aa5b9f2800de3b6084000c0807a9300992c806408007c93be26c804e080aa95001410801e08008ad09edfc80d2080ec6f0003f0803c0801807006f78800c0b6ac000540d6188001a0db274001c0807af5002124806014ec440014028f1c00726876e0018c0a1c38004843ea18008e08001bb2203748038061b4c00364de3c00076,
  0x8281710002fc801c08015f702fe148002798400001e082cfd100020c80280e7f6c00720800851046b3080249eb6380032080064764fc0480100801369026d54802a0800fb5002250800c955008002c0808eeb000d00803434339800e008019c7213e3880be080fd2b0008048042ae94f800080800c610916d88010080385f020ec8803206cb8c002e185088007a139864019209bbddf00001082881b7fc000d80803ebf000650806408000e31ff7888018a1c35800ba080194500c7a4802a0800aed002490800c08152950033a88044080085d00f730804609a86c00c01e35640014c57a8400de04ff40002e0800b150015cc80180803fcd008a2480123e5d10002408006470421988128081ce8900018882f408001bb0ae0b08198883460000a080006b058ac480062535c0009605295c001a086c6cd0000a080160800af10060fc800c0803d3302318480320800329006458806a,
  0xd2e0c002208000951a9fe880905d229800bc1345c000720ca75c003a7bfb28005c056b90004220deec006c0326ec038a0800d012ce9c083f60832c5f0002d4801e080d3a50030b8804c039d80000608005bf02798480140bb3b4004eaafdb00028d39920002a0802c57039f6c800c080bbb100024c805a08011ef0b2ec080260297ac001608000e5081d9880741396a0000a0800649002dfc801e25f29000200800e7d1d9110800c0862ee500003880340b7e700096080f4bd0047ac80540802b330026f4802404e324006c0937371000024801e0563a000300800419007440800275172c000ab5db98006051f25800365618f400780826a35000144804e024810003c080055718dff88072081cdcb0002ac8434081600f00053c83c0080018d044f848120109184005e01f3500008081e2230000a0800a0c5ae40068,
  0x2b8ea0004408ba00700006880160800829005b2c800203069800480801de1004928801808001b10ac5b8802e160b9c03b608008c30072a080e20800d85077c048026080041904b970802a447f14002208109790001388068080adf3002c488016086b8c011ad92048007a0800f2501ebbc803608008db004d388064083f4c7000420810408001af080023306915900a008016eb000eb880b608b26a50000648018031034004c080654d0005dc80080802b1300bcec802416159400180800d03001cb4812408032a7094fd480021d00f0005211d48c0012080007f0d4ad8803e5c083400a00800233080071300d1dd0440080bd0d00520c81cc033a44008002aa940022053850007808000113471c0803808000e3076570803c08948d7000028804e08ede5100002c8006080069d0024d0801e2c605c00220800815050df080064e936c004a08018770009d0802e0800313308754801808001cd166f8c803208183a10020608042,
  0x8303c50000f0802018c3d0000c0800b1b1eb918803aa15df4003e03afb8001208162ef001e04801c0800f17001af4804a15a138004601c284001801b90c000626085001040800aa902fdf880106394f80036742014004201d448003c08001b7039e40800201dc14001c068b8c001ed651c8003c08002dd05541080081874c000d205d8d4020a03e3c8004608003131461e4801897e504000e41c93000cc1a0a38008808021e504efa88066d5906c02881f0c74014a0803b2d04a208822a1cedf4000c03f0a4000408000b308000bf175195000e032c3800466175a4001a06fb1800601017e80006d5b434000a08001df353ec880b40b2980006c7ac56802ee1f005c0002af85980028db85f800720ce3dc001a0801ac9007ee0804808008dd3ab6708058,
  0x8000e5012b58807a0801ec1001054808a23dc8000042cb9080080080013702aaa880160807e9d000444805a080d9570005b8807ea4b9d4002a0801367002e68805a08000a308000c101944d00a828ffec0032080008b11afe0800a7899e400c208013eb000b98801e08196402a00fa87400b20800b290de408818e089d6eb00006482bc080032b02b23c82780808285003914802e08021a10652088018074178001a0805245001dd48022080062f0c3ea08074087fc2b000038801808043270178a8801c08024b5005730806638889c001a080759d000290800c097c48003005b1d800187328f8001608035c3000e7c803c080177b00186c801808008530dabd480320801837047ab08022094661d00000c81341d610401840803b71061d4c80240b4804007808616c00080809c2f00c6748016037e4800a49016c00082019c5c06aad69508003026ce48000a085e56b00009c8012,
  0x8059f502cf70800c080009d0b8f388080082448000a09d44c002a0e6370004402a658000a0801bf70263dc803cabd02c009c6118bc005601dfd802ee080041b217dfc805a080206903dec880160336540012027b28013819a38801503bd858025408002c5007fc0801c0805c4d0281288014081719d0001a0801c1532b80008080019908001cd02349900545ead10007e08009a9b62a8c80ac082bd5d0008ac80a208002774d21588060080014b71c958802a04284c00e0213c1c0006081330f001c48809008023bf02a6088094080003d0457b0c08ca89bf800d0080438d04ec78818008013912f1cd8801a080ffd900139c802a08000f1010d50804e080178d00107c801808004eb1cc5048012170900004208001e700ade481ba06ef28028a069adc0252080d933000df0803a0bcf04001e0800823004860805008017e9004000800637c3fc00100804ecd000eac8126,
  0x8000350ced7880060b556c0018a969d4001e05bbc00030080006b08002a504db2100083dbe50007238d304002e62e9b0001e08002510129b4801a0885fb7000020808808001750800683009ab100f20254ec027c0dd0fc002a096820040008002090b04608006080cfd10005dc803e08013df000c2881ae8af4740012080150b043a58800808005bf01bc2880422917e400180829f4b0002b4800a03ca80003808003f100e99080040b9418004808003ad0255a8801821f6a8005a0a4cad500000c80300808cc500197480140f93ac002a28f2680018080a6990002688004b6688000320800f07565a3c803c84d4fc001c1ab6d4003c080157d002db480bc086cd40060036be4009c243d1c033419ee3400e40800e5700f4a482b8c1206c001408c274d0000a480cc080280d000df480cc080103900997480b408135b30000ec804808002390cabf48022,
  0x243ff4006a0812c25000a38805605a43400ae07cb20001e080013d5c2d54804208030d101dde08012069bec00480801feb003dfc8012080087100216880d008253f300007882c608010c92cdbd4807c3481ec00600803f3b01a43c800e080134507ce08806408001675eab808204080107300223881c40805387002d108012021e4400460ab5400054080224f1267c8801808141f500184880de08000f1010cd4805437464c001a1bb110001809b8657000020804c081881b000258806e085a2ff00017c801e0800971007a3080720575ec00040800f67040a7c801a080db3b0003b0801e1bd7d4005402250400182023f405c45f0d8c0204034c3400060e43e00004080009d01af28801e08004bd07e11480b0704f54002208191dd00064880120802ab90092dc8008080003512c67c80dc081c09f001734801807458c000e36ac00006608009d93f328480d201be9000ac,
  0x80107300403c80f0080042d38eb74831c0808ddf0037d48060584ae4000c0f804c00203e512c006a03c3c000c808006f766b3908096081057f0010548130080686900180c80380819def001144815464e6b4001e0c41d000140823ec10002088016a219740002286418003c1f160000300800503003d60803a1bde24002c08002f502a914800408004c100d3148006080f87b0015c0804e081ad8900066c81e6062f88043a0828bbf0000dc82021156e00062029104002a1078d8000a0aa214f00000c801208000f102a69080200247d0005e080060701a4fc801a0802429004ee08030080083f0d3700801c3f3d380014115ee0003408071db0050e8801a25898c000c055564005802a27c000c080045562316c805c44e84c009403339c00180800a21d788fc80d2080033518f990808009b3377000010802804d820000c080782b001ae88026,
  0x33dc8c03020240c8004e0fdc3c00281232ac0012081bb80092023d14007e08039fb014f7881621a14b4045ab78b50000c315678000e162194006c08000830327a48012080427d001cc0800408013432cb5d88012c36774006205a370006408004cd3beae8800e08fb86100004480280d232400140e9bfc0028081449d000ad4807e08004a3046c0880484261f800620397c4003ad1f46000d81b5310002c0801337078f58821c1f3b2000dcd022b8020a080319100560480320803c17042950800404edc80024afc62000145f6338004e12870400de0bd6a00058033ed0008c082f94b000818809a08016a91612a481ce16048800440816ed700020080307a8fa000400c89a000320802e3f002b94807c0800e6b007d1c807a03cd70000a08021c100b8ec80aa08012b90027888012,
  0x800199016c00801e086d3a900002c801c08009ad7c7bbc802c11a94c003032e8340006085a7ab000068801e62b7b4009c47581400060802a5f084a5880720c8aec00040ad1fc00ae083f233000300807a0801dd7001ccc80240800e57009ac48028080007f1d34cc8032081510f000370801215d65400b804e4a40066584e50004252146c0014080025710a93c8036080abf5005288802e03fcb4004a01a7c800d20801ff3014da48012080055767cea080480664d00072080b5ed00061486b85649cc012608040db004c5080b02afa10002a080181300c6ac80160800821047910802a184614001a18d2380016023bd4005ccaef8c004008007db08d8f4800208021f506e320801c0800e21069f18800e0803cc700de5c804806a18c000a080036d06643880061c014c010408005b300544c80160476e8006e08009a91179948010080763f002cac8108,
  0xa8768001ad5212c000a0800649005640802a0800745002e8c8024baaf44005c0dc51400040d4f0400260cf0e800821499c4000c08012bf0021cc803608004eb002e50803e0844c29000154802a18ff40002a08016bd00a9e4804e08052090013d0800c08047990007e880be08003d7003edc804282e0d800207039a8002a080337f001afc810c08002f900afbc818c68b91402beb1361801020803e81001bb4828a0801cf900df6080540801eef00072880580b0fb80002080909b00133c801608088d3001cf880080800869001ef8804e08000970187cc8046080c5950023a080a2080268300bb14800808013df00698c80e40802d1d004a2c801e0804aef000778800608001bb08003b90313cd00120896fa70000f88046040b84000808b3b0700006480e408029230277dc800a22e420009c0815be1001488807808023f902d0a8864e08a0e7300009c80cc5a8ed4002a04bd500038af2f8000c0,
  0x800443ab138c808c080d3210001f4802220b398003008002c519f0388014080327b0049408012073d5c060615ec50002e03df5c003c080099b4e9e1c801e087180000e1029ec01fe080a4c5003538800a0802fc3000a2c801208008230abf90803040c83000ba080061706366c80ce08045bb01d740803c082f9a5000578805a0803fe90028b4803c9f570400466f0bd000321484e4001817e99c002207e8e80032080410900086c8028065d0c00540806fcd01b65480080800f952d035c80160800a854067a080b40f49c8002408f732b00003080240800095036ac880a8080136d00256880c00700980086c7fa8c018a080c77f001e1881b008004252f053880500804a81002b8880220202bc0024029db4001208006f10347e88014033a60001208004eb6669bc805ad11758007629a2f40104080037100f77c820e36ca0802245d52100214,
  0x659700246082dccd0001d4800830e2fc000aa824c000920815a91001994800c1a6774001c292c2c0018080101f00429c809806161c00c6b06960000602ba2c002808000950dba44805602c818003c08003970996a08010080085d8acb40809808007373ebe1080069f3fdc00420806053001300804e0805f33001154802e08375670000488236324b6c0096082773f0001f082d0080925700773084b004f450000a05efbc000e07f9c0000408000a7085ff8808c08006df0023e0808e299994000e0eb44800280e5cf8003e435f1c0030080bc1d0004648004488c7c001208000c53e9c708066080049d777924803c14d06c00c00815e1b0000e48012082fd49000498808a08498b900003c80200c848c001c02cc04000c0800b1104a6c48030,
]

theorem S0 : RSFrame.seg 52065171000000 52065171997372 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410514510414554554545514545154110515514515514555545554554555555455555555115545505515555555551514555555555155545545555555555555155554155155545555455555555555555555155555555555555155555545555555555555555555555555555555555555155545555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555155545555555555555555555555555555555555555555155555555555555555555555555555545555555555555555555555555555555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065170991808 0x0 D0 7590 = true := by decide +kernel

theorem F : RSFrame.finOK 52065171000000 52065172000000 52065171997372 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410514510414554554545514545154110515514515514555545554554555555455555555115545505515555555551514555555555155545545555555555555155554155155545555455555555555555555155555555555555155555545555555555555555555555555555555555555155545555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555155545555555555555555555555555555555555555555155555555555555555555555555555545555555555555555555555555555555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065171 * 1000000 ≤ n → n < 52065172 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065171000000 52065170991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065171 <= b) (hhi : b < 52065172) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065171 52065172 RSData.cov b hb hlo hhi
