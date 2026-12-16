-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065243
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:43:15.604886+00:00
-- url     : https://prove2.me/submissions/750b461d-068a-4e2f-8059-7a2ba2f3c781

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065243. Every even n in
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
  0x9b55f10000188044b39230006a0802a8900b634811c080161b00388c801e42654800166b8584001208001d300a368800629ac6c001a7301780010026d18000c7a892000020800fa1005b9c800408040db0038dc80660800bdd43eb5880300805d13000318801a0861ea1000044805a080ec4d005300804e021d24026808225ad00033c84ee327e6800f4348c90001e080121f000f6c80600805e730030fc8068021014000a08006fd00e070803008113bd000450804e080015b02c9ac8018080f8050006b4805638ec58001e08022bd000a648072023e2800a603080400360801459001140800808015c100a510801c080003d080096b040b79003c0801f7b0bce80803e08002c516bcbc800c1db91c000408007091adf3c80a208026c90745e08030067bc0001a09a96c00420875a570000c880720818e1d00016c803608016692eeb08800602cad40010080095900576c80181284841632,
  0x8751c0050080230b00dc9c809a080085d0022208006082723f00017480960253f8007808000f1080015d013069004234d28c004e499458001a1118b400060821c8002418781000040800abd00871880425bd5ec003208008cb002da08030088d9350000408016080006d075bac8102080d783004b908200080b4c7007d50830a0800821016f2c821208006fd7d7688807e32df04005a08001a304b09880460556d4006e81e4400004080336b0007c880c2080856d00234480420800f0b08a2b08018083a0d500058080a816a3f000220802f11000f248050cf79240012080580d002638803a08d760300003c8008174e44002808203db0002648038167404003a0776100024262248002a081b0e300012c809008024f700476480680b10040034022344003e0803b4500650081423b94cc0230080ca2500333480ea0800287476228832a1b65ec00e8080037309441c8036,
  0x614a400360800b650048988042083f49300026c81ce0a100802be080aa17007e8c800601c250004604e8f40054080b92f00018c80180820def0004bc801a0805beb000d588046155d8401283af4bc01b625c73000ca08011fb3cad34800e08028bd00350080460800a9f3c633c80120c2130002401ab98001e0800d8d013c8c8054095fbd700000c812c080382101b00c802a05080800060805c2f0003848050080501b0039bc80361d072000605dfca0001c0801709122e0880780807dad000558802408003b308007bb00453100241251d800303ffac800060801633033c6c800e080023b08c1a0806481c768001420f390002401eb980268080238300976881a608009f700499c80e40b1d3c01d40a46bc01fe1865200046076bfc000201d8d000400804ffd0012308056080133703442c801c080050b867e7c801a08000c10293488006364a0c001c,
  0x1adc4006408034ff000924801428aa8c024408008270218f4844a08041b7008b0881fa0801dd703447480102805b4000c0af2cc001e1320f0003c08002f5034038801e081898b0004d4803e085382100008080100803215002760802068a3e0006c08024c500eb28801e019744004e0800abd002ff0805408004d508006d90041a90058b88eb800140372d0009608069e300cddc806cb72a3400460801bef010260807408038530046e8803c08020ab01120080401216800588690d5000380d2a00000a0800871004524802a0802a250587e88008daf5e8002a046aa400462e2378002008010f3001958805a080279d01337c809a080006d026280805c080abc5008188800a0800683007cec821c0801af3196c5c806809d70c000608009710bf72080460800e2f01ad248002080002b2c2190805803b2e00026d196e4002a0801e8f1516c08096081be8f00010480043f7c5c0074,
  0x803c8500c938800608321830007e4805808000490994148020252ca4004608350f90000f0801408001ebbf2d68800a08026c30006cc80147a5364002a0801d7b024598815c050b40005809171000060827df900027c80241d417400303d320c003208002ef01f528805208000a70182f480142af9f4001c0800869008e2c800e1e825800100800e1d351168800608060d9026c4c80b40875b9b00006c8038080013d26c0b480dc09ee440548a418a40124080477d008dfc802408080f501449c80180946f1500002480120800011262d28802a080f847000684803808016bd0b34ac80400802e5b0008dc806017990400980804e8b00608c801204ac900066afe7b400e836c26400c208002a107a0b080400800035080016106dc51005a46836c00260800e4b005ff080160800773485514805608033830011c880100d7f58001409845000943772f800560814287000af480066d24700006,
  0x1c5cc015e08008e903337080645413c800180817c170001988008080173305e948805a407c0c003a080386f0046e083e40d50d8001a080010101dc54800c080250709b1bc801e080db1d00229080760800209006d748066090b3ad0000188002046f7c0030093b62b000034804e08004e125d7088058080419300037880240801dc500606080a41833580034c6525000c008000e308001f30de6f1003246450c00e40802b690032148210080a37b00c57481fe0a5037b000008801e0b5bf400100487d400360800a6f01a6a0809c0c850800a415bf200010940bc00014080276b0091b880060801d69002ecc80041cba8c0012080d03d006420805c080160f0b6498806c0c2930016002cc70003c6e3aa8009e096e8400a001d0dc002019be6c00e2080037301bdc8806821a5c8027a08000df514aac839e1fd48800782c9738005e01e63c001a,
  0x801d4113d860803602a05c004e032f7800d608e502b000054819808022e5007d94817c252b24004808021af0014ec808208056ff003810802c080247900bd98800c080105107e7c080120800b9b055cc480281a4e7c004808039bf0177b480984264e40046080268f0d3c8080140800665005be8806028b448004201a16400280a8238b00000c807208069650038a082a828bbf000700287d0015c34daa800f0378dc800141fc0100072080493700171482e60800eb90207c080a80c5730007410ab8800ae0804f630005e48016081ad5f000180800e02741c001008194990023f4801a0800f250034d0805a09237400660843e0d000070805a080143300313c8028105f840026a6c34000186a8e50004c082938002a084793900015c800208756dd000020803008026ad002540812a08000952aee8c800e337c90023e047a24017c8fa52c0028,
  0xa1ff40410080101f00ca6c8016023a90003c0806ebd001998802607cf240012080069d1c1b58803602b25c04480b445c00900406ec00088be994004608088ed002df0811cb35c58006c0809311009f40806008006bb0797008010080a6c90002a0803c5edfb8005408265fd000e40801a01f19c002808016cf001e8480f0185ba4008c080b01500023c80726c6b600106080015da270ec802c080074f3db8bc802801be94005a080038f279618809e529624001608007cf00b9d0800608006d90146f4803c0802eeb010194801255db08001401b8c00042080497300084480a00800517002dfc800663ed9003360800dff502d348048080e2f3000894804e080031dbaf70882b80800a6300c7f88054074c4000920216d4000c08dd6b100001480646b8f140014044d04004844a76c002a29da900096080274d0006c4801c0e05440056,
  0x80144514dfd880b40800233059610803c0800dd300883880b40830109000150809203097400940206c400503704e4009402f88c00320805b4b0016a8800408057b500207080260825ec001004f194003c0800eed32439c80020800abdce349880340801565008040802a3cbfc4000e0692f0003c025c58009008065f30115e881029ba49c03de080033b156328821cb741c000ea0c6f2c001e0809841000430804c02f41800321000047086614800a29aea0003c183fa8000c08028ed005bb080429d797c000605538000062607b4006c506bd400de080139101f0e08030087ec59000180802a080035f00738c8072b557f8001408004c7387aa0805486fa9800c4619b90004284aa94002a0804c8d00d158803c024c60005a080130d00f24c80200801ba70396a4807c08000833363fc8086080013308001370a8a19003c0803b11000890803a,
  0x6fb6e0019e37b34400280800b03003b04801405c654001c5bbc2400669f8da80006080eb07001efc804208004b1004c38801a0800907003a8480ac12bf1c007a08007b500a6788030080357b00b8488058082d359000078800201aa8c003a17a930000c0802e8503304880626460cc01a207821000c8d8b3e0026808000c708000f107c1d101260800b230137648138080028100648c8294080032904a484802a03c19800440802635072f108034ce15e8000208021c7000fec801c082100d0000e48042080187d005ec880240802717008a608050b5fe8000601df9c0000c068bb800300804ce7036178804e0811ea3000c4c80220803f7d000468809834cd980024037ff0006c3dbae800540420d000460cae6c03ea3047d002240841b6f0000688024100006b4b2380801805a95000280800089096c00801a03a4b4006408006ad065a9c8096,
  0x817cdb00035c803c080541301700c809a0804adb005e80801e136854006208005270afd80816e080b48b001d8480168176f8000c8c2f200014080afab007258801220c4ac001c0800bc30064d4800604deb000620802add05fee48006080029521b2008046080919900ae84810a10bb600484032b68009e0801e1304c6f4803c080102b015ba48004202404002a48d6c80018080008b098598825a080e43100114480ae2f80a8009c08017cb000af0802208016970012e480360804e8b0008a080060231840026093488001c0800c5b5ffeb080363ec0340134368eb400640386dc0008080a76b00c8b48012080074b00eb40802408001c10086788004c0f2d0004a0813eef002adc806c07966c0064080009d018f24807806e94c00ae0b27d005d806c5c0007284fcbc004067d04c005608009d90205908010080c3c7003930808a08003fb03a0ec806e,
  0x8004cf011274822827f30c00e408003590efa2480022a9788002ea9abbc000e0800a6f1213408012080621700adfc8054080127d0017b48042080c5770027b080d60ff75c00260270580078080103f06be28811808001010800301066fd9005613d5c400604a831c01301be5ec002c90a2dc02400800df3001a24800a1f3260001e37f07400208ce4fc006608055c9000f08803c08436cd00022080300800f4f1cca00803a0ac926700000c80424e7728008ac81c3c003e0800c5f025c78803a080199302df6c800808000c107d564803008009e358289c804012b30401ec08054df00093c81da086fc550000a8801a080aca9004454803602a98800060830289000a1c8058046a4c0008080364f00ba7c8004080235301e6b480aa133cc001f80804b0d01c6d08268080619100330080d8395fd0005a0807ca30003fc806e84a1c000360812d55000bec80b20564900062,
  0x19c740302080028d00d6d0803408185170001088012080a09d00ad94807a080d40500143080541f028800160804eb50017ac803e0800c0b0814008034080017f0187f880c20803a51064484802a08001c15d6c4082e82167f00036270fa4004808005e7036de4801c33e09400d208019ed009a98800cda7f0000140812cf10002f8801208004a30037e480a0100003d08b824800608006dfd6345880240f2760005a0800c9100bc34808c1cbde4007608000bf14e2a880483410e80134084e2d10000b0806a080319100b37c80c22950e8003c31f5a000400834d3b000060801e0806e3b01326c81160800dbd470ba8803c080018d09664080280800ed100c7b082120347ec000a080015d00d18880a8080046900559881e274e8ac007208000e5177440805e107694000e08006a113dfd880480804ce1006208801e799a6c00fa53e1b8001e059cdc004208021f10027d8805a966fcc00f0,
  0x21374000c08012bf078514800c0400340076080009d0800239069709001e080030100972c804e0806b1100dce080024a6dac000c080026908004b100a4e500161001b80032058a44001202dad0004208079a3002c8480460757800092080021d01933c800634e3b003f0083b7050001708016083e8c0036080cabb007338813a32ee0400180802cef000f74802e5a9ac800140363b000520800161249ce481e20813b800120a1aa4001266910000285b5030007204aab4001208004c71090c8800c080c6350010b0806e08002c55228b4806427471c006c08073c011c737624012a081df77000a0883da02f3fc008208076db0002108132080031300c72c801823c1e4001403146c00341ae35c00020800047080004952d4f9001e7b8594008a086998001c082f7b30002a080724ed38c000c3f75cc006261c8e00046,
  0x802ccb008b80805a0800611002d248032427b58016c0dc0b00296080042700d39c803a08011452c8a70800208044650141ac80184a9bb4000a636a980020a63358001e0807c930150f48046bbbde00012981144026c5ad4ec03a6081e4a30002b8809c080c277001f20802a08000590981fc8030395b740002726b6800720db1240022080657d021b40800c08001a52b6a88803208edecb000014800c101fa4005a0802c3900087880120805b3d0011e4802208006071c659080802910b0003a08001af01863c800e08006fb01ed00819808009773e7590811e082e73f00011480560483e800ee0810dcb0047ac80a201d4a801200f8d7801aa19317c000e0801d990779c880660ee1fc001036aefc0014091a91100001480780802a8b00952481a2081539b0003308236195bb4002e100012541665880260a65ac00706b88fc001e080153d00c8a08026,
  0xe5b0c007806ff6c01820803c9700ba8080c0cb930003061787a40202080018d00ddd0800c0783480030c4fbd8002a0800259080064d008afd000208013ff0dd4e0801c031a88004a08016f900208480180806bbf00617c81246f51e4005c0d77ec003a080002b08000610e6191003c080017f045948800805e65800460823f9300054c804a08046010007b8804802c438001002fd780026086b540052080014b0c29e8800c4ef45000bc1e2558007c08001d30433e080540800c9103d8a8807208006470f93cc80420281d00222026fc401529f4d7800460295ec009808058bd008e84803008e8289000034800c0801c8101cf4c8040080a3870001bc80f001e9e401dc1550d402b82068f400f08dc73c0030080f4750005548010034a6400420804d8101d3588008080039700a418803401ce30000c080018d00f6788084082daa30002108018,
  0x800ceb0552ec803c0be1095000004804c08000b517fbec8020141ecc0042087a58001e0806a37000af480780815cf100077c81aeb55ba000203a8c20002814aa5000780aa46001e254b2240096080510d01a8d08006070ce4019008a872700005480ce08a0f4f000058809c08020fb10dc90801e0800b89055b0480040800e9b63c72c8044149b1c000a024b70003e03f694000a080c0290005408060582780001e08003f502466c800208065c5011240808808fa3af0000308084024f18020608082610041d4809c4045b4006a0800ac104ffb080fe0a499c01120800f4f002cd08164080007f080021d053349401c0800251015ab0802a3b39c4001a194c180090106fd8006a11603400440609bc00a20376180106a115c40164081c73b0006dc8018080006b07e1c4801608005a71a5db8803c24420000260800d1300a4a480461f8648005a,
  0x8008c31c16dc80f00801f9703eae482ba0804cf100209880a002c478003606f1a40008080c2030089e4804022bd440038080871f0034e4807c082298b00006c801e4187e800e6087e38b00013c810e084c325000160818c83f97802c4080055d049100808e1fe0b4002c0cac540046080541300f30080440a94793000008800a019ee4002408029f307398c801412d474001e08004190ca6288028080156b0053b880240dd820009e08002e308004630056b500160862e39000198809c08001b100f780803003b5e00072080bd710006e480de01f08002d610791c001e603b28000808003f18c70288004089880001408076b50043d8801e080c41f00133c800c0801dc519d6a480241e29cc034808002a12343bc820808016c302e02c800c03849c006c066954001208001fd080028705c029000208053830013c4801e739bc8002209684c00600548940018050a84008c,
  0x8001df0c1b4085160b089c0004080028300912c806c080080501d2ec80d202a93000022c01ac0012080267b015ae8800c080199901f5b0806a044bec001250a3d8001e080bb0900068480f05acf84005c0743ec00280832ec100021c8020080417b00046480460800cb349d6e880f208019a30738ec80120771e000420814ecf00028c80cc0320bc00ee080015d025f0880f8037b58000608052ab000b5c80c408006fd1dbdac804e8067d800900d273800300803a1501fab8807ac0409401000a803bd00000c80ce084af05000058809abfe94401ee186248001201edfc00160800851621be8801a0806bef00029c8072049cc00268080c06d00051082120848ad30003bc802e0805c4d01a1f0800608003d10829ec800c0800a938012dc804e0807415000ff08030080357b052b9080500819bb90000b08042080551b004a1480889af524008608002f52fc1b080600261b0000a,
  0x80f04f000288815608006231590848042148ae802f6555134011e0809c670006f080e60800a990246c48058074c94008cbc902c002a080031d048ae8800a52ef6c003807dbcc00040d2414000e98b4c0000a08000c108001df05f40d00d4081db6f00094c807008197bf00039c803e08030c7000608804e2b8bd4000a037248002a0802a6d00324c80064922580048028d88008412ca8000861f5fec06d004773c008a0806a7500384080c6213ad400140800935134b54806404e414007a0800b290016d0800a0826add000a8c807817b0ec004e0a22d000740805db90014a880060818ba100017c801813f60400180302ec007e0b32600028082dabd000150803808001a311b8e0805426ca9800b418e17000ae0803a670004dc80840648ac003a0800c89004cf880060697a4006e087c7890000b08042da267c00c6,
  0x80112700bf80801293a034004e08010910d00c0800c080f017001708802e1e57840086275e400012067b74005e080102102bce08060080055d019e60800c086dc55000048801408026590041608042080ff8b0007f480223dbc1800b40801ce1002e50802410eb280054664ec000f028bf60018c188718003c08949510000908054615b58003052de380086080236b0210dc803c0821713000634802208000ef1533008024554a4800420800a57037bcc806213567000700802cb701b5d0845e080087100a43c815609e81800400806b05011748801e019a1c002681caa000e27920e4005c8a8054001e08000a380ebe8805208318c500009c80620800bcb00140081b608543eb00009480d286f3f000720c366400280817e87000864800c080033d04758c805006fcbc003a1113300024080050900ac6880180378a80062080721100067c8016,
  0x80e1f70004948024080024100d17480041c9764006c378f3c001e0ba8400080086ec000340800f0d005358806e1f1104007608013273f4e9080a4c2a69800303f83c801c808012d1003de88028080016f00a068801a08018a7102bcc801c08006fd028ecc80200800d8501aa7480ee08004550150008272081577b0008748022082fcb1000138806e080314500047c8006128e7000820800517011fdc802413b9b400300800e7d204f3c8024080b61b00b88c806008009ad5cbcbc837e08027c102ba4080fcb1dde80002080077900d2ac800c080047f0292c48028447264002c411e2c0006154448002408006a10104508072ccb1bc00460ef1c0006c04f60800068ccc94003808030590016c48040055ecc0164085d8650000348060080524b004484808a080aaab0005b0800a0f55d400420cfd680062a02c04018408041110075e4826c0bb15c02ca,
  0x801337035ff480ae08004a3008a9080c808013bb1903008042081b569000cdc8036080132d140030801c0803eff0029b8804802c77800a2633294030608005ab00f048812e25059400221124b8005008232800220245ac003203d5500036080283d000c2c801c082d6b500021c80300800101783ce480500800c31139fb48088080c2ff001b848062023638010c5e7b8000e4026808006e0d6ea40022d79988002605125c00b485ed3c00c0741f7c00ac44a414003c08001a50176f48116143ee8000c080236304bfd0802e0804e2b00038480080bac4c00e8041c1c044003c70c007008000970376a4802002111c002e0802d9d0031f880720805117000aec80303deb04005408289cd0005c48042292818002c7bb59000121b69dc00661df32000909dd24000ca11f88c018872112400fc,
  0x801093005f3c80120809b7700a070802208239e90002648020594bd400122c1a180012080094905b39c805e080085f08c928800e5197340066d93f00007608000650440dc8060080013901dbec8104080055112261480a8534e9c00b42e292c019008012df02cf34815208022a3034670804008015250057f0801214576400260800191139160805a0806efb000a3c80049e535c01d008017e900378480160a1748003e2ef97c003a01dbc800840810e7700012080f208018b900221c839608000fb1d6b10801c0800de70017e8800e08054e90023cc801008071ef01a4b4803608025d90007b0803608011d10068f48024080254f000aec804a080002b0f4f5881fe0800233011944827c0800305007c0c801e2d8c080010082b7cf000438803c02d960008408003370074588006097254001a2970f80120082ca3700029880100800d6901870880720800fd1019fbc80ce02fd9800ea21e894013c,
  0x31cb8003a789a4400200299140022080377f0061b080080800185032120805a080fc4f0000ec800a08021af00f408820408000531bbeb080de6a4c940026089fc80006902a7400f00800ed100e20c80305f36cc00060802f6f001f30800a0800407279d5c800e14d7c0003408090c10013c880060800a674605b4800e0828bd70002f0804208040670005b4803007062400604ca95402c47caa5c00b20beaa0009608004551382c48374080976f00019c800a080049d020b088044026a1000700855b050000308006025c740002178480000a0801c09000c0c80440801e13001e14805e6b8788000e08009ad139bdc801e080121f06c6d080fa2e119c003e080121d003b60812408001c1009108802a0802c57064ac482d85bf19c015a72012000500800dfd00e6c0802a081cde70000dc801c13aab40138080beb700102c838428eeac000c09933e100000c8008,
  0x81544f00027c80240ac0b3300000c8006192198001208002d70dd8bc800cc8687400780613140014083b2d9000424800408631bb00009c808c080f293001a84803a01dd60000c0808159002988801a2d17fc001c0689c4001808021a1002a2480020800191baaa7880a00808c3b009738804e066a5c00800845db100008c80a8081b2c002a137a68001c080111500d3508020068c9000160800bdd213dbc80200800167049d148046080684d00b688827206b404019e048d1801c8020558003450bb600020562d60002208002090653ac80a2080010f075eb880c6470a6c000e09317e5000010808a080024b0090ec80042e010400185b509c0018080032905180480120f9c9000c2290b3400100809e5f0001a4800206ddd8000abf0ed4009e0815fa70000c880663ff5cc008208974a1000048836c05ec5001bc05c53801e8,
  0x80005308002591d094100801681c000160b0ebc000e087f39f000038801e08006791efdcc80164f04700066080015b03df4480204d7be400dc0820f230000fc814608010f3034e40801e1689c400303bd89c00040800d8100a3ec83fe5a662004003ba66000540803dc1006348800c044a60004208104290031748020031124008208009a9005ef88020080025105dd58800a053f7c00f8080e0b9000484801008007e103038480060803b1b001278802c0804ded008cb0801602ddd4008c6e277400224246f80008024e0800521becf4000e0808587007c1880b4082382b0003d08016080015d03b1b4803c0808fb7011bd480140800527003f34800c61a5040084019e44001208000c50800557014901001208002d7008f848016080013d01c7d0801a08005db05b64c8088085658d0000e481ee0ae310001e080042702906c868a087a9f5000040803c0801d9f0634788172031fd40024,
  0x2d97800380811ccf0003c8809c08001196c589080b40801a891d1898807c08026f5027210801808003c7005ac0805004e3a0019201d54c02be08001d307100083f00800aed0a50a08034034c98003009706800bc0800b570c1d608046082c1950002ac8038080aac900359c801e091e5c50000388028182988001a0802665006964800a080013908b65080080803b9b001c0080220800e1d049a64800c08007d3010e2480180801feb01aed48006080397d000a388018080184d005ec88096138d2c000e02ecf000280ffa2000b60806fa30022548018034acc000a03777000425ba2ec003c0802af101cf8c8096046e78011653b60c008e567780010e080233500543c82c6080080f5ef4d880fa080335b011f7c82ca080052f00d1d08068080b6ef000580802e0801a0510a8148050a4d0dc000a2d3510002c1e8e48000a05ca3c001208001df0148208026080065501294c806a,
  0x80240b00c09486ba080112702cb588012080003d2aaf1c80480819c1300073c8016349098002c033b90001e080113900de5c800c056f540016083a51f00021080060801d1b00a2b4800c080417b02853c805a0802f81008a48801808001c9009dc8808a4aff3400960be90800083773c80076080175d00d1f4803268f31800520890a7b00003c8036082147f0002288012063e4c001e08000df12c888804e08003cb02ab3480860831b6100013080b40b06467000008802e0800c0b18d74c805005f71c00be9127b0006204924407905c03c4003008010f30016ec80240aaf94001e0802195003558801a0800eef0052cc80640de54c000e080187d065b70803c1fb7e80016085d04003c0801273008a0c80a8080397900075c80380806f9b001b8c80220887859000030805c08003f1b01ff8804806bb280034110ca0002408001cd009498800e11c96c0012080549d0017688010,
  0x8000ad080018502c9dd000608013930047b8806e038dec00040800ddb230574808a080358d01d25080c60800cb905e2cc800e0803995018688804e080585500223c804608000110800029771c01004221ecac005436c294000801ec94001812be64000402cb74001e080be75001a7080240c9eb8003008f7c9d000018801a23dd94001616429800122fb34400181b309c000c16a244002c080264b004db480cad865d0003650a4bc00f0027774015005a92402d0080083fad8c5c8414080a5fb001974801a798bc8003a2ad04400320802867002650802e08012cd00180c80260800d3f001988802a04b70c00120df030006007adb0001808004450f72e080480ab9700006336d6400300caff4009a02a33000060c2b44005408392e90003548020339614007c02aa5c000eba516801c008001bb61852880e6,
  0x19fb4003c04813400b2080020b07fe6080140809f7d0084e880d6080a4ef00386480f0080155f0022d48042080017f00c6d8804810000118e2df8802a03857400260801bd100683880c60c1d8c0004322af4003e0800293019e68812a3c8a540002080049302c9b08010554790006808014b70018a0846608077ef0115bc812005ed7c005008113b7001c4c807e44673800360398e400880800bb90ff23480440bc3893000004802a0831fcd000160801e026f540060082272d00017c80220801b47008ee0807835595000060800151048fe4803e0806b1100099880160990a8f00000c801406256c005e09a1b8001a08081af0006dc800608024a1000a78800408001250479d080720813c7f0001bc80c22a85a80012086bcad0001cc80220800065048b408012081041b0002f4800c08021b5000b4c8068067d2403c6080657d000aa885102cc1f800120804ce1009cdc807c080013313b2f4800c,
  0x3a2ad0002ab4157c005a0803167000988801212dc1c001831cb64003a080685d000780808c080009d045308844a0825cd900007480640dc284001a080188f23e23880420806f3d00b6bc812c03e404001cb11cec0036080ac4f004278801e2e45d4002a08004b100706880321e88dc00d02654c4000608001d32d3be8802419af10006808026b301f16080160807de9000bf480080801d63000b7480600804b65005c548094634ca4001e04cbc0012e0c85e400e208000d308005db0221a1000c0800043a09ab880ba02d804002cc7643c00b208f1d8003608070bb003384801e080183b15825080080791e000640800ac103277881fa0809cd700a004831c74628c00fe18a37000a60816f1b00264c8008560a74000a080004f55374080080848b45000050801c080c367007248805a0aba22700000c80020800b1b0175c0802a080009708f52480060394a00192,
  0xc8bfec00720583080038080913300dc58807008038470253c8803c11ec20005401fe480030233f5800384a0b88001008016c300cac883d829c238003802e1c8003a0800b5164fcec8030080773500201c80900838a1f00027c80080e6f2c019c0805399002a0c824815867400a001f0ec005008016e526c734800a0822b5900058880382654c8004c0812ca1002b2080321c6574009a080016f4af058800644e7c4000e08006cd07ad208060080619d000460809a06087c005603c6400160080b43500198081ce08003ad08003b90055ed016405d41c001e0da02000040801fff002358804407501000283f3c00002a080035b04416c80382f722c000c90352c005a080da290079f0819609672c006e085bc210000388022080478901425c8030080014b0e748c81e06044c4000c8ce5cc0042080a9b10051d880140f3ec00078,
  0x80078d283678800a0807385000a4480123409200048080003b08000ad04c651002c08004c10051388078487c5800b8080f8dd0006d880200800a1f001738803601b80c01f624dec002ac869718000602961c004a25dae80006080445100035c8052080f30500049880260f6a7c0012080035f01e098802e080286107b324804402ebac015a0800e95171750809008036e303423080660a5e88700000c827e4e0488000a9ee854009e080015d08005cf00b019006ca290800408082f1df00041080b4be06180034c1dee0005a0800e0924d494808a0813913001ba8800813410800240801edd040280800a080092310c8fc8086080615b013de08022080f2570003e48032080283f0d06b8802a0b7f44005a080027700b4d080ee0855a5300006c800c080004f080069d04bf0d001e0800eb700138080364108140048022e0c00360808f4b0055f8804208001070f19148012046a10004808000bf080017f0ae061008a,
  0x25bc4002da29925c005608008cb00c160800a34fe2400240927fc900003c805a45c9f0002c5e8158000613075400160801e71007ec0803c4ba12800420828c8b0009e4805408d206100002481d608066290050b08192080082118ebfc831e080135700d450804278622c000401f584004408000bf08000c705e2a5000408080470022a4806c080062b006fe480060800a810255f0803808005b30cbae0801807ce50000408eff39000018800608b3fef00006c800602bef0004e24867c00060800d2d026b08800e09ded4002807cb9c003837ea54006608003d101748080289015f0006c16a9e8000c0800593007440803c0a606800120800083080040705307d02c00266fc023208016cf03654080060800449d1660483000801867002ebc807208045530005d080d2045e0400268c64a000ae0805c1d00126480060800c9500d598802a08049df0090f480520529800014,
  0x80091d3b9f1c804ad11d40001267cfb400820532c8002a0801e251567bc803808045a3000494800606852800240800e570020808018100550000608189cb0001548046572358005c80ff0000d00853d290001e080960d7064011c7a36840078323b04001c08000590ee04483d2d6f0b001b608005110087848020bd2dc40018b1523c002e243948006c0807a9b0002a080380369b00096acc8ec0012080298f006f20801e0807705000dcc8060080769f002f5c800a0325b0018008004fd00a770825408112910011c8802447f1a000881fdd3000f8030da0003c06b3a8000408003c700a1a0804e273954005c08ceaa30000348070131bbc007e0ed030006e080629b0003ac800c26bea40300080033708004a90076ad005a0800b6511f828800a0801ecb00ed6c80184a8be400362e951800780393180014,
  0xa1118006808023b1011ba8802416b5f00018080642700376080580800287203910804a08de54000ab2f038001a3f9ea4002a08000a7056f0080d801e3d0014a1b6f7400061a129000364bb8b400180a8574003a080013dab1620802c0800a7505ce28804219c5bc02082a6b4c016a080064d099b2081789ff93001ec0800dff00124883180800d3d008ce8802405efe00128081070f001b70802408006471b1138801608007eb001e548032080036d0a3658800670e854004666c3600036073ecc0002080c3830001708006080132d034864803c0686b400ac08000b508004bd020c6500780800d13001b0c8032d1d8c0000608001f37153fc80480800cbb006f0480b80290dc010805e26c018c0802363000aec8360081f5403600ea1a40020a3e76c0012b56538000c080098f013610802404db48000a08005bf062cdc8030,
  0x809ea100078c801e08004cf00ab00803292006c000a0260b8005a08003f106cd8c801414441c0016b80c80006002ae40000803bb30008808043270085e0802608013f3014df48046118248005a08004450522fc80120802185039210802a04de44000608028c101ec90803609dc23d00000c809e080018d6ab238800a08040df042aa480ae080011b01264880f0080023b017ad8845208700cd00015480645d537c000e080009d08003e501e83100040576a800180804e5f002fb8808c656ec002260806dcf000234803c08000a306b9ac8030080a001007cec80780800755031bb4801e080a543001ef080020250fc00c401a3340006080085d18efb880420801f7b003bc480680800b23013744807e0804369002698800c126ad0006c08099e50003e8801208070cf014714800408441400c60802fb300f5a08090080005908000ad896941000843ac90000c0b3fa8005a0384ac005a67f2b00004,
  0xfe8c8003c7240b00240090dd41000030806e1c669400240e6d040060649754002a080a49300da0880480801c99000cb8803005d668006ca78730003408020ff007908806ed28324004608000110d1040800201aaec00640802287000d8c80a40800125038bb4844e08000891f4eb080ae08207ef0002dc801e0856d3b00004880320800ffd00214480d20809007000250801e0c703c001008e9a400181fa28c004e0c2e68000c080586d000db0802c8ba438000a0800bc30026dc800e080162506fef88024080e4170003a080340800b7b010c988008080214f064958801808001e787f008800608001f703458c800a08007790ca6c880b0334af8007809b6f8026a467eb403960223a8020a063cc4001e08016e5004a788016080015b0800167135ad50024021da400080801843000f04802a0abd6000401810200054080006b06ade88176080665b0044b48028,
  0x19824c00980811ce30007e4800418a9a40044080023300c22c80a8080247f0038a4801c03831c00186f40ec0026080187d0b5d38801208000f1093754803c416da400a608007b5096840802402d3480090080307d000f188042100003d1536b4812c6d26e400cc664794005a0800dcd0012f0860c080004737fc988002080e2bb000c4c8030288d64001e5296b800120336bc00820fc3f0001274ac9c003e0801cf3023c30801e08005650cac4c8228068834007e0762f800ae0801d7b00083c80160859200006498fcc0012059550005026f05000040830c610000a88002bb71ac00583e418c0014b623ac0048080065b00abd4802208209a7000cd8801a2354bc006a100000d08000e5539df100c2080955f0007cc84ba08005b30a6968807281bed400c0080007109e6c48054aebd9c00c65e9380000c01c9680030,
  0x802f83011cf480b608000d30800377012d91000a53576400720801a230020288006080004708001cf0457a5000808046d5021e9c80ac08007bb26c604800c028c8c0056127580001e61c08400040805c750086f480300802d1d0007bc80020c6bc800303742b8000493eaf000421359fc003c0801f67000ec4800e19ed18001c08008f578a8608044a847380016084703500032480660800737006420801208002230092ac80060805b0f019bf0803e080061736d54480ca01bea00026039ddc07ce0d2e68002a08030b9002f6c801c0800359005ea48110080576d0099d4803408002b309303c8008080095f68842c808a08000131618c0808808023f9017b50800ecb3624001e350ab800160800199117bdc803008007279727a4803808010bb16acb480100800f5908de64800c082ba8f000234800202f2a0001076458000080800c950e0690806608067c1000b2c800a08002ef2e79d0800c222a080006,
  0x10b7f4002e236418008408010b102b3e080121c7f340006d4d63000680801ee3022c60802e02fb44006e08005db05e838807e08000590a128481da3e9048000466b8b002b208000ef02d78c80c21a49e8048a07881c00d20804d29006c30801408184f9000878803a0ad394003c1d5e6c005020357c000612e870002208921bf00006c803006668400080800ceb008fa48048082398f000bcc803c22912400160800bc330664880421c61c4000e080078d00ba38804e082288300008c80340800443080056500a68d000808058970154648048080006708001a302d4f5004e08000a7019c58802208952d900002480260802065000748800a0a6dcdd00000c802008011273a2aac805812d22400080802e010010f4800415db9c001a095b58100002880520806e9301149c8050080ee670006348010036abc006e5ace78006608006d307ae0481983befc40786080083306f6a08022,
  0x800a9f01a3c4812e1b4468002a08021f500115480220800137151ec0800e073bc40094080023b0c7bb480800842781000214807e032f8000420acbd40094463404003e48d5c8000a039e04000c0808357000bc4812c03a884011a0801343289e608032034c34003605c5f0001608140210000b480440809cfd00212c80480801c0907b2b48012120f380024093157500002085c808000b508002a112e071000611844c004a08002bd08003fb00a0d100101d385000140800251080035900b609001e054c2c006408016db00882c80620261e0005202aa44001e096f00014409191a9000018808c0846d410004a08024180000d4141288016057aec001a059be80036020e34000c0847cef00004c8010080006b08000b503951d0020081d2970006dc801c080170f00666c8032141338001256cf6c0004080518f0002c480660cfcc0006829c6f0002a08007ed033e14800c,
  0x80010168daa4814c08005956f7db4804e08006f1003058805808ad32100007880d2085064100003c801e08018130f7c388026a11a840046080011909aa70802a043d64003c083f661000474807808003130487ec8012c1a850001e0805b010009fc80180801ab1080e2c809808c6e5f00001c8076019bd802b80800c614dbf3882d6080169319ab5c80060801e2504dd00801808108d9004530801a08001c91e43948058027414003e08002090287308016080033b08005b3005f35001a099c4d5000010801e15c62c00360800427004b38802a0801a510924d4809c9b62ac0052027198032c0810e4d0002e08036082b06d000c5c80902619a4001c04f8e40018dac0c4007e080312d000690800e46c3ac0012212db000101423b0001801b2a0001a080098f05902c80482ea66c00de0511a0001e082ff4d00052c822c08001fd9fbf4c8390080023900cd148002080a5fb0018f8800c7854d0002e,
  0x80af270001b4802208029e9002da880120808e2500a014803208ae30000408009f504b048802c032db00018a19080010c08017a501baf880480399a8009e08104a1000154812a08060df012c48827808024df0006688040080663100031880182546b80054896400005c280fe80004080069d1e2040800c04d1480098036778000a080c11900033c803e0803761001e9881720800e9500d2cc825410b1fc0078071804003c904ebc0048080443b000ae48006135f080006032b24000a95f7a8005008132cd00404880363cf4dc00960802d49000880807008003b902616080fe0804723005d0482e8080402101678480460803379004398802c0805d3d001430801c7e32b80096080606b001734801e0a96500020375c70003a1fc9bc003ecb8d20001008001b702b500802a080356504815c8030080040f029b8c80425d0588002c09b629f0000108022,
  0x356ce0001e080586d00c88c8030080e80f000d4c80640802867002eec808408003f1080078d0069b5005c08121db001a2480100bed7c0038080c59f00329c805e053a3002fa0804fa90336e4803e0800c610028c0801208005f300de94802805de940002081f5230002d8808808033eb000a98801408000a70492d08010080562f0003908050080fad90011f080063a069c002801e834006808065ff001b2c80cc0218bc0340080184d0db81c8122080008308002a10213b90142080402501952480140a1f5c0006085bb73000170802404d3d800040801d75014340802abf465400ea08000c508002cf012f790032081b65500037c802eacea68003e367474023a079d98009408089510003c08008b9b5d0000626231c007c02250c00320827d6d0007e8801e5bb0a4000a080013d05eea88018082574d000a38800c0805d130221d0804e98102400060296e800781843980056081be8700016c84c8,
  0xe55100028080008b106f8082000800a8500778080be0800ad913e30c81c80801fbb03b34c809008038d70048cc8030080059f02fc4c800208083d70006d08010a53c90000e080cd930006ac80e405dc8c00ee94c830011a0814fad0017ac803e08018d902692080160803367000a44803808099490001f480b40802bfd001b1c809a0800a63002268800e0823ffb0002ec808406e9740004ba5db4005008041e700df9480400801115007494800208159950002f8805408005292911d080f6080010f083e6482285d7cfc0138a3733c0118080166f01a40c839e080d50d00020880ae059a1c0040096badb00000c800c080184300a44c8030738c54002a0810c4f0000f080206bab50006a080052f080073700342d0006b62b90000608bbe0500003c8014080076d0035fc801e0800fb519ffa0816c2a25f80026b9218c002e08005bf4622a0802a49ed14005c08007ed1ec434804c080c1db004c5c8006080102500c5108308,
  0x2c9e8000c0bda80001408009f558547880661a3e6400be086111500003081aa2fe20c008c0807dcb00bc84806c080045d04b52480041528ec00140800dcd002dac80460800599056f70835408003733a53a881440f85e0001a26f71c007e080153d0066d080ae08095e300ea1c80780803edb001b048010080050b007044801e022b78006e91f1cc000408008a501d5a4801408059e30007f480366f457000dc0813873000378800e091c7c0394049e54001408005cb00c3348064046c2c0014164b3c0016080da150004b080125655240006142e6000260800985016d54802a080df33000880813208044ab000e9c803a1e1b7801460809991001e44830c08016af1046b481180800af106ea84801e0803ee70015a8801a0800e27005f3c802204596000060800d034f6884804a08451ab000380801c084c5190000a8801a0800e3509583c802e08020e7016b788038081610b001568803c,
  0x80013700fa74800c04986c00260827013000b80815408234b900013881320800e57067d4c81920800ceb009ab0801802a360003247fabc002e0398a000b65121ac00421ecb5000361afb0c0066081b98001876b0b8006a08040b100216c804402fd2c02ec08041bd0031748012081b57d000150802003755001308cfc7000740800bcb005488800c15e290000a28c08c00b4080463300045c808c080025f02db0c81560d17500312080019108002bd0094ad0048154484004208d1e8000c0800089039f80807c080ef630001c8807218c45c005008013691f2ff480160800e5906a338805425ecf0006c080080f058e18805ab57c04002420877c002c24b534003a080011b080063d0110d101340344a8009a058a4c000602ad68002c080025700eb30812408959470000188042084f21100003c8018390b04005408037f304ac34802a,
  0x42f2c003c08072d90009ec80520f6d50016a080bb2700068c84140803ca7015494810808022bd00ac24803a058c50004e0740dc007a080011b01450080347ccff800e6080166f009bec8064085531500024c801a08017d5056b90801008023510018f0801e080333500093c80080800bb7476e9c80300cd03c007008000fb1571ac80f60de708009609e7fc00500818ed70007b480180806553001ffc81ba080042d20a048836208009fd0033a4804e083263f0000f881c6060f6c0006080036d08006850056110066080007f0328d4802058d50c004206adc0001810001eb024070818c0801c09087418804808733bd000028800a1aa39c000c08002390e57348006cf9990000e74987c0082093570007e3758f4005008a5133000094807808005956a450c8016082bed300007880980f01480094080013d18420084a0170240007c080094d002538800203064c00460800065027c18802a,
  0x633f0001a080bab500070c804003d1c40020080018d02e61c809a080036d0057488050080183b0251a8800a0dfa1c0068041e84000418ecc4004415f554002808004090e6c94800c0800923004aac803e2ac130009408004c1bbe1c8804810da7803320809c4900095c814a04046000300806ceb006e0080180801ca30a14d081507159300186072c2c00fa08000c106441082c01a3cf0002208002f906021c802408092710097ec800e08017bf000ea88004033000002608025cd076e94807017952c003c080815f00183c806c01f464002a08018eb0f62d08002080366b00ba948028080c7d500381c80740825c2d00044c8046080244300061880540be4400026cca48c004c8d717c001a0802d6107a97880f4080004f17454080ce05aac400ae2987c8001e49a6d4000608000b5080014b029d8100220bd5ac00565e6fd000420801df90008d480f0,
  0x8313d30001088032080201d0041a4808808004c10f369c80260a7d5802460823a71000334819e0804fa9004de0800a08007db009f0c800808008dd4f8334804c08005cb003b0480180924fc002a2b2ea000081b197000580803d75061260808c57db680390080146f1bbdf8808a080023b03558481da13df2000460933a630000248012080015b019a10803014b77000780808e8d0001e0803c0875967000078803002fd18009c080085904f3508008081c8c5000f408024080016f01523881da08024dd003a04804812a924016c0893941000024800c08b5f1f00003c800c080f751002bec80600836635000594800c059cf40030080bf3300080480181802c4006208000430dac0080340821839000768800608001cf00ce94800c080079f0177b4800c2dac74001208016e10a5f78801e08415030000b480541ac81400060949f800cc08531df00003080a408019a900279881a8080073748bcb882f00800aaba4ad488004,
  0x801fff000ff8800c080229d00b720805208332ad0001d4800608157450008d0800c0802335001d888012080163d00354c80840800737076ee4801e08000c50f3cf0809e277d3c0040bf1d5c003208003cb01fdf080300529900018080051b080092b002fc1000402a6d8000608009d902ccdc806e0712d0004c93a0f801940801aab04699080940800167080044f02b00900380a5415900000880540802807032a10802e843264016e160d58021c08009850c4e60800608002cf53e0448032a5695000306e98f00048080096b0028008058080033745d4d08002426d3c00360808bd50008e08088080089b6da970812e0804adb0193b4813808132eb00065c806c080650b00a62480601aa124014e0800595354510800808008bd08ffc08022020f34002c0c97a6b00000480280800b15032e4480b670e06800ca05b0bc01e808036f702829480641f719c005408024fb01e9b4802608003df0283a8804c04aaf00024,
  0x8002696fe20c80241c8c44005e602e68000c6ceeb0000e100013701cb44803c34b3dc002220c868004804984800324f0c9c007c080fb4d00026480960800e4b068040803c08cbc80014080db3b0044e0802e0800d2b013b54801808007cd00e46c807417657c0028084a4dd0002c4804e08016d905bbc080e602074400ee0800119080020b0bc3b901e80807a69000b088042080047f00364482a63ee68800ee080023908002f502d5dd00e6036970009608001df080043f023b7d000a035f700020032110000c0334480078082dbfb000088802808003051648f8802607445c0034096aec00900eb68c002a84c33000540800a3d00184880aa1248a400280800199207ef4801ab23630001608024d70051e480a2080026500eee0801855485000020808f1d001f7c80520234a8017c080175d00cd70809c080d4dd00161882fa047a7c01240226d40272,
  0x21e360001e08004430800529005e0d00060808c1d0003c88004039690002008004cf087430801c080006b080023b05161900060c9cb4002008009f5006c5c80700800373190df4807a032d580094080169f0016b082540dca680432cf5d1c00640800eef00e2d48030080059302dce4800208000c712ffc880dc080a4ad009a20807a0800161014f5c804008055e7000cfc80540811ea300018c8032c45320003008000b308001195b090100540823a8b000ae8800ac4022400080804d4100af04807e08005d52dddc8801821def8004c08003fd0086d0801e0805d47003abc801e75d968007e08034bb000c8480c80811ac0118080135d08241c813e0c2dc000020800d8b1a5654800a27133800540800ae5080a008186025a640302080037734b0d081800819c3d000dd080061b4f4c0054241c840048574f24001c4bed9c000c42fe4c00126554e800bc080044505e4c0811828893001e2,
  0x888f2d00009480d8080863f0001e482b00800e274f6f5c805a021030002a08021d700b994801e08007d33b3400808a30f7a4003001b42c0008033d1c000a0801afb002988803208738c00ca0800bf500771081349c4bf8020a08112eb00058c806c0ac9dc0016080002f08000b3055b9100c00bc0100074080af2b0062a8802840000039226f8807208007db009b348062080016108001bb00ee7100121f613c0028affac4005c15bd64008208006f7040ce0801201c95c00020f444800180582f8001c080026503c5708042080102106a32c803e08761e30000508028080103f048a80803c0800fbb4387088084029700018c0803a4b0050e885ac08098c900ab908008080040f039c8080060800d0300d90c806003f8cc00120249d00046081ff6f0002f480ea05b170007a080157f05c284801cb78754001a215450006408389b3000108812e080068535d7fc806403a8540002,
  0x802f4d07ac8880181d635800380b84980004048db0004e08000e9a3f43480d81dab94002c0803d19005f6c800a6285a8006e12c6dc005a0800ed1002e5881900a786802d0080705100064880a83c7788002c14ed200004044e9800560801459001b14803c0801ec10926fc80180804c0f0005448036079da8024408004b10037b0818811b1c00046309eac000e0800419008cf8801009de55f00001880141677700012143d34007608000a708000b50b7841403c18d4b80012080047f06ec34801a204bf000120801e07007cf48060080051b008f9c809c080009707460c800a08049d30471c08044080144d035e78805806583800021c1a1c054c0b69bc002a0804f81001b5880280c41580078032c58009608006d9186b7c808608005e7bb02a080120801c2b004b5c802e02e560002c09e5a8005809da58002008266230009688042,
  0x80022d0480ec8012080d9b500386080464596b4002a08019cf0a6c80809c106788005c021710001223d2140054509b7c024004accc0078080046932f5b482560ac60803bc4aca5000c4073de8002a0a9554001e08e549f00001880420801c45000804800c08000e5018f9c803e13bd0000340800409005808800e180f5c00be641100004a032b0c0046080041b4e01208050398ec0001c080015d080025903bcb9002001cc88001c29fe50003c080034704f5d881b2080c9df00047c804208003fb0048d08016333d14000208000c1080023b154c01001c08004637ad468802607a8dc000c065ffc00e22d4b60002a080279b002e2c80320bd088016c0304b000cc084441900010880aa08015b500e0b4807e2146b8019624c69c006e0d67e000f001e640012c080040f1734c880b80803b890005e8820c01b8e00034,
  0x80138700a714806c6e40c402ac0a701402c408012c10619b4804ed1b5a0000a12ad7c00120801e070008888054db0b4000fc8bc0c800504d68780040080070904d478800ed7668c00167edaa0003608327e30000cc801e08005cb008a18803c0805705001740802a07c59c002a0805387000318804408517eb00023080460a4fc40030089d9c000e462a18002e0819b2f000504802a033c4800080802d65017f18802202ed340084080006732016c8050039efc00a62f3730003e0c2b940118bcb1c404c25bc7a002e8062c700032190fc4004e08000d3169b50800c0c9e68001008005d5008b3880660370a4006206cb38002a0ab014001e1111b80006080187104594c80224378c8003e0883c3f00002c80040804ccd009f0c801436fddc0004080287500402c802008001d300d58c8078,
  0x80002510da4c80c6081e751000080806a4b9cfc001816df34007e080058f05ec80800808004250e5fd0802e08008510075fc803e0468e8003a080012500c21c8024080006d080013711069500240839d930001a4805002419401060f3df8012e0224bc000a9e8e48008607e85400220800f31182c888074080015b9e1bc0804608003710119dc804208002c508005fb008371001e0802afb00cd2c801a0803865000dc0818a3a77cc05c601e8e000163ae264004208027c10ace908012090d4a1000054801a0809ff5004598801c08095e3008be080020801cc9083e9c801e0800c2f00dea080ea080092b7a9f24808e080083f440f70802643d58401260800a57103988802e08003fd088c44802a0800095080055d045ee9003c346110008408000831bc01880060ec1fc00020933c800280801247002508801e0202ec006c08017d506f024800e063fb8004608000e300f90c803e2beb30005a13369c01d4,
  0x872e4100006c8036081500b00337880780800f0b0642188174080013d00ea60830c01a92803fe11b6fc00dc080097108a654800208009c7012d70804607f35c00420803f7900078080320800fa30123a4801e0808d7900c260800c48f958003a03a76400120802089000ed08014080357b00d4c880280800397024ca8803e080057700de44804e8a9be000060801d890055548036cf641800180800191080059f00afa9000a080288109138c806208008a5003f208054083a795000068820e117f24006e47e280003a08002bd02fe74803807024400a808004c100be1c80100800083080010f0de99d0098081426300017c80540873031000034802208006070039f0804209cd44003608015cd00a4a08068288010052e086f23b0001c48054080843b0013848016080016708005ad01332100140823987000088801c082a4510000c08014aa9ea800242fed90000a0803a1500b904800c08022b7005d84800c08003a12cc6dc8048033e7c0038,
  0xb9178015828c028004c0800eed0025b080a20801d9501ba44803e01d4500148080064704038080a20529ec00080800a570025e4802a080269f0ea548803a0800607393e4c8044b5f18c000c08000c5017aac80360800f67004ef8801c0800301013da0805604673c0052080d1d7003b10808c0809815000c088052cd6cbc000867eae401728471a001c402a178003408014990017d08044bcd688001290671c007008619c0006745b18001806e568008009fbc8000a0802aeb0a079480a4080c0ef0022b480f608234b3000e6082800800199a6e1e0813ec2337c002c08002330d1b9482c44c2afc000c846c94004e0309d0005804c320004810d5b0005008026290036b08018080ace1000800805a128fd4001002900400140811813000c1c8034022b54001a464ea8008e089ac4300003c803022881c0024,
  0x800359004460802408da0db00005881180de8b8022a080033b08004b1007b650088080098f00d08c804408000590f007c8006082d92f00029084060805c0b023a9c80ea0804c79002550801e080004f1ad44480300801b7f03b6dc801408008bd019514805808006d9077b448002080035b08ba38803a324d2c0048080089f0038f4805003571400040800233146f948012081c447000d6880f208014cb005f0c80c4080003558a6c48068d96ce400540804801001274800a1afc100038080014b04bce080600800b6511d320806c080357d00d52881c80b10c8008a082d39b0001b480c008004e10b0804807608023dd027fa8802a080b2c3009bac80380800c9101e67c8034658674015008002b308005770064bd012221d9480082080022318ff6c81681035b4000208004090d1fb0803c5d58180004080f08f0041708006080294700783c8054080ec5d00015c801403926c009a0808095015c0081f87e12f000962953bc00380805527000bec81ae,
  0x8be58900001c8012020d68001602a114003208002230800409009f2900060845f95000064802808000b5080023907d1cd001213bdc80020cf735800220801357007df4808c02582c01f808e7ccd00003480d8080033d018b2483b411a5d400be18a1b800060803ec90051fc80ba2549b800ce2c081c006664f3a0002808049df00093080020c7f945000004807c7f953c005407caac005015f8bc00460bf940005c6ea638003a080046900c0cc802a0800ae704194080aec0b4cc015e0800f593d8b38808e08003c700a5b480c2726698007e08000c105ee5c81cc08001f708dd748008c8122c005e13ced8009e0800ac103cd84801e080bc33006ef083000802b3f011e1081320806c9100dfb4801c03bafc001269ad7000300805e570024f0800c109c0800120801f97037c2c8002081b1ff001450805808007cdb2eae080780800493009990800c0800a3d00214880bc,
  0x80cad9000340882c0800035080014b0aa119003c01d3d0002a080463d007584800801dbb400400800b6f068f1c80140ff22400542edc0c00160800337031830805a750f6c007808001eb09a68c80721fec78007808016d906faf8801208381430002c4801e07e8b8001413d150002a080248500d0e48012045bf800125db9d4003602dfe8002206d8240020221794007008001750ca644803c0a3ef8700000c805c08015410888d480240807ce5000e9c801608000b5425280800602159400144c298c011208018fd0c2e0886362472e400267ad1900048080035b01a9608010080002f055a408050080821500f9e080400867f5b0001208038032cf0005a08010390028548006367370002e08000d30112ec80da0803b110372e0801e083e4cd00004c80360bdff800300805ca7002558801c08092e70106208060b6c52000860802c8100e2fc8090080722f00203c800c,
  0xbb664005a0800287621a488042080098fb2d43480045675c4002402c4b4003c08113bd0000fc801e085e873000030802c080092b001eb8802807f2a80002080470f008edc80881fbe0402f6c8aea8018a080014b00cce4801a08043c7007b40800408001f30074888020083e5bb0000f8800a4afae400602973cc002c026ef40088080364d000dd481c286161802700800709027138801e079584001e08002ef01c1a0802c08003cb003a18800a0810d2300063c80e60f13b8000a0800fef001b8480200810f69003afc80185695f4010e3b7458015a0802897002814814c0804fb7002024801005c8d40014080157d0bd19c80220805855000ed0801402b9d8004e06d63c013808020e7003f6480dc66d7dc0012cf1b60000208054df012b148006096c70007e080172304d8e48024056cfc001cc7f374000601e2b80018043188008c,
  0x80051b00426c803808235130003ac8012090661f000010804c080016f0127388008024b4802ce04f0ec01e80816ec10007dc80280800af33a253480562d2de000d05ccf40017a0ad55c0014020ddc001e081165d001748801633216c005c7602bc0060080152b0a247c802a08025cf0056b080520800737004d34801a08004a30a9df8801e04d6d400d64e1110001a0804787000d3480b208000714e97f881380800dd50084a88048080a7ab000df8806e0d229c006c080074f05f88482760801c99063538807c0800071094b00801e041f9400800f3cbc00123189e000126e308c00340800371d7e9d480308ab43c002a0835aa10001e0800209efbc0034046e0c00560801cc9003688802a023114030a08004cd006720803226a23c002807b78c000e08078d30016108010027c90001e08002a5110ae480480800d0f009264806e38dd1802ee,
  0x80015d010a28806c0800f1726f430800808002d761cae080d609c4740080080004904ef34802208005cf062d3080a8060ba0007e121b8401583350240118080cb5900315c800c98d8dc000e0c35b000220800293469f14808a2edf88000e0801d7b060aac801e0e82e00036081872100032c80b805cc7c032608004a90261b8804616866c00a208001df00a938801834b918001414ec30003016381000060ad1ac0016080082902a46880e603cc940160080dbcb000a748260055b7c000401d18400380b3ca4002808018850401648002080010f012e6080240809017000aa8802e091764003c0800a492474c480780801f850e193c802cb117d400104b414c00e437f7f400140731b4003c08c8baf00002c80b40800241018af4824a08027ef001818802a080009d08001f302f09501582062940094080009704e12c80600800949064be48024,
  0x803e81001bb8801e3f7454010608000c5850b30802603757c002a08236e10003d081d22d803400441a5ebc00060873c801e4088634b000150811c0800641015b18801c0d5c00002a08000e5016fec804409fe840078029144008208007db03ec10808a0a674b700000c800e080004f4dd80081980858cfd0002308372080078d033124800a503ce800120802f110025bc801e0800425131d48802a074ae40002034ae00018c94bd000a01a0b5000a2b1b4e4007208d9ea300001880da40017401980802ab90091b480220800b9b018d20801808009a9096b10801404efc800ae0802aeb007a5c80280802f75003b04801e080047f0985e0800623b1c4001e0804819000678800608015d707e6fc8038063c2c00840851f710002d48124099150300002480ec3ad8c402be2286c8005808019db00b838804e0800515128664801a08000c708391880462b82f40012,
  0x800a7b04455c802a08004e10cb67080140800bfb0c3c988012cf8b7c00040805c390050f48008049b7c007608512dd0001e080260800a7510d2fc809a08058d3001da080120800c6d0022ec804a032f48000408026590281a080500801541003800800a0805c5100597c80140670c4001807579400120b0db0003c080102108c258814a080a309001acc8004025614047a08001191352b8802a47f9f402b8077cac0068035be4005a071ae000120804807001784805a0c88e80040db95b8002c1686500082036324006e0801367001870804808008e128a0008004080008907705880a4080de3d00065080240800a57005f98803608001b701f87c801e03704000040805539002a78801408000e50fffd08046085920700006c802a0f4230000e0807685002024801859238400240bf7ec00460802d1f029c1080360803079064cec806e09eb4f70000088012021aac0066,
  0x8002dd0112a0804c0803d030007c8801e0c3c3c001a0df17800040809deb007b30801408009d935f4e8804675c78c0002083abd700011880b208005d50064d48024080021d1184648062089d8f7000088802a277d14005e08000110800065231769003802d8a80006022ed4000a080008908000bf0befc9409e0845b2100014c80ac0805e9f00198c80e60801c55023668806c0812235000c70802a08003130a66e480f40800aed02b52484c208000f1080033b0227710236080b6630005bc8042101c20001c0e33e80008080009d0446d8805a080011503ebfc800c06ba34000c849cbc00460801613018c488060080081500dbd8800e1ac6a4007633ed60005c080010708005e7012a2900e4295de0015a08001910cedcc802a2df34800361a4714001208009ad0056e880480800a2110f5a884866e9a3c01f40803d0d000a4c80c6080003d0e5268807c65b98000420c1fd4000e080461300d96080240800a610da8b8800a,
  0x805815000e4c811ca93dbc00100818067001a7c806e080fa51000460803c080006b22cce8816c0801d41099870801a01b74c00484aeab400060c35c0001608001b10c8f6480321bf1700004080334701b8b88062080083f02477c81c0081f6ab00029480a89583ec0330152364017a08342770006c08012088ee350000b480082dac54005401cf54001022d40c010e75ba780032080246b04bc2c803608282e5000068800a08030b9003dec801a0803db5013f3080228d9c84001a080058f14c3688082461e44003e131de8003008029e9004058803c263ec0005a0801ec100194c806601f040008a080061f09ab44805a1168d8007c071a00010a0858d8d000074802a080059f00c508804808006c50f2078803c020bd0019c081411f0001c88056080015d080023900d96d00dc08003d7007e548348080aa8d003ffc80ea03837000ea080024b08004e1011f05012605e23000c8,
  0x18ac8c007e0e3b68004a080041b518c1480180569ec0016080166f011ef880147c2110000acb925c008a08009a90021188044024b80001c312528010e08004d50f0b4c80ae082457d0006f080087592c001f613616400f014211c00421c3050031a08010b102021c801e079300003c0802cad01cd48810c08001c90b04f0806808008ef0057e0802208007510fe49c800e08000952cce40807602a7ec002a0800eef00ae00802608151510000dc803408008ad00321c80260803ed7009b00801e08006b9008c8c805e0800b890c1158814a3a9e9c00860324f800ba158f5c03f00b9a74025023cb2c0006031c68000ca28610004e080023300f744801e3157680062024d84000a080f0d90004e0803802f75000ba788e6c004608001df08ceb0803208000fb080017f04aaed001229fa38000a080c27b000ccc805a08006fb044fa08066,
  0x5110001720212ac002a08013f909ed18809859e9280376080813100108c81560800943147300803e0803a0300a7d4800c08002e302fe3c809a0203b8002008178d50009388046abd704004a08398210000f8802e5d40bc000e33b7a000902680c0004805d110005e080037739323480cc080947b003594819e0611a001f2908ae400020803a6d002f788028032ec8005c080e2790003d0800602402c001e0800175148e0880a80804bcb0071f8802a080051b346cdc800a0a587000080800ad90014e0803666d094003a08052db00bf40806e05f4c4006c080238f0027ac802808002bd1aa8dc800e18d82000ba0801d8700293c802a0816b7d00011880220800d87009ffc81640406b4015c0803ae50151cc81560803a130037788082080005308000a33f1bb5022a08001857e3a30803008008f9039b50813c08006a10cc22881d050dff8004e1b87bc0012080062f0868b8800a,
  0x1c25806f6082a5b300032c80301d8a54000a14b84800240800a210fc8d080660800f4d6188ac80900809929000534801a08000e9012a70800a96eed400320800eef000f2880460b5d4c0104081afa500008c80120800065083d408016dbf4d4003206bd50003008004d51c2d3080640800aab8ce81880e608005ab010bd4806a080025102bed8835cb39b7000180cea8000400579000024080009d080086901e7c9007e0803e05064554804e080848300036080200801f75000920801008027530477c08014037d48004e0d567c003608016bd0158308024b3dfb8000408008bd005940801a0800e9500398c80be3c8fd0021202c51c028608001072e15208042080181d126f2480120800295246528800e3a5f8c00120828bbb0000c880340803dab001a70800c08003970bd52880c202951c00540802501000964800a081600f0006a880980801b910cd6588054080247d017fe0800408014cb02a34880ec,
  0x10fe74000a0801c4f084ea080f8080006d178310803c02f91800520805fc5000c848026207538003a2bbe7c0002080429d0241d0800a080094900c9cc805a08000ad028578805c045190002e0c44f400028e1a700028080003b080024b19d161004e023814000e081c97f000f6880e2031134000608093b5000828804422f850001c0805507004f38808c081f65b000a0080300f9620004c080004f0800133051439000e0859ff900009480ea08d21801ce21480401d20800b1b06f1088314080016f08001fd048a9100fc463e08006608071f50012a480827d743800664c4bec00242e42440036080082900a788801e16773c00320800dd50319a8802808011d7003198804e26cd24004404e50c00222c10300044136b880064080007f2d0540806608009a9cadfac80060800ad90a6d88800c1e99900062081db1500026c8004080258d00b22c801e0334080008,
  0x8002c507f4b8801413682001481d973000020524cc00040827e99000504801808006a3003d8c803c081a759000414803808000bf080022307a17d036c080c1db000bcc8046037de8006c080007f0210f0802c0801697006c2880fc080fe1d001c60807208020ed007f048040080098f00f1bc8030080050908008bd003445001e5b2660002ab04894004e1688700036080163901eaec803608001cd4b2ad880cc0804ccd01f080801e1b7c74000c0801529008bbc80260801565088c60803408004eb48bc58802408007eb0087f08048182760006008008e96ce460802c9382d800ac085fb0000e0801cb500b7948090083727f00067480340ce22c01f405aa7c05aa1000083206850800e0818eb7001474802890efc4001408006c52294cc800cb1c574002a08006ad074f50800a0802c87007e3c80b046610c00e8080062b0025bc800c08007510253448030080fa97005334805a05e1a000200803dc1000ee08096,
  0xf265000ac08026dd012c78800c08001f7080026902ad2100aa082feaf000124802e0800ac1001cb0803608000470386648008293b64003008028670058048018080033d06a394800c4e6494002e0c0b70002c0802351065af8801072139800a420af100292080c45700476480b008006ad0022dc80540800f4700172c801c080095f114b1c805a08016070018d8808c08578c500014080b2080020b03e43c8446080281b0026f0808e080a1530037d480803af094002a070de00036080191b004aa480043db9b400240806aa300d8e48002080f2b9004ba080820800a218fceec80a208002cf096fa8806c0800989552a808032080d8fb00035c801c6ddc6400481509b4009e73bf0800700809073000618814a080058f004a4c8110075d1c00a055164c0002081bda90002c080600803437004d8081ec0800259006868811441648000de1cc564001608016a902d2b880120800f595f4f9c80020dd3300094,
  0x1dfc80016080006b05f2bc802a069c4800f608017271cb624803208e88fd0000388082baa6a400b61663b805020560dc01020800191145140800808004a969f6b08010081e911001110803808018550015e080043e63e800960800ffb1229dc8014052e14000408000e3062fc4802016f88c001c0d99bc0042021b400026817ae4003013a434008408b530900002c800ab67dc800f0026538014c0807b3b00178080ae2b4d9400c48ad41c00c208000c506a648807c250c20004408019ed001f18801e088b82900008c802209a3eb5000018806e087895f0000f4826a08001390800679010829032a055a0c001c67947c004e080024112dec08020080004f08002590352010004c8bd280018080cdbb000228800c08005816e0cd0802c7fa5d8007c04cf20005a081f2fb00105c8024bbd27403b0080444b0265c4803408005770044ac8020080003d08001330a33950006,
  0x1af7c00b44494cc0072080062f0e09a0801415476800401ce9d800b608006cda097548022080074f002a18801a08006790684d4801ea07cd800466715ec00367780e0000688dfc400140800d6909f4ac80040802e6f00509480860879c80036081171d0013fc802e024750026608005b3006b8480a80800e714e0afc801e08001c907eec880b208034ff000f54805c080ded700049c805e0800a490025e0802408007271142e8802a2da7f400122cdc6000a44b50180088080ae71000258830eb652bc008e08024c5013230803208008bd0020ec80586c885c00380801fa5000fec804208004bd2875288088a8a9080068084743b000248809c030e3001bc080bc5d001538802208092410109bc807a1ba58000040bd2e8003c08009a300360080240800133080041b00c9190050125318000a556d4c005408014cb29b20c815208003b900e63880c6088c7b900008c8012,
  0x8014990d93e080841148e8036c080055718ab00809e0d182400060a36413000008808a080032922983480100827f9d0007ec80860804a23008d5880340800fb500e7f080264b7f0c000c86ae2c002801e7740044c96764001c43a6ac001804a634004408000fb08007eb00e745004216e920003408005cb292cc8806849d37800f00808dad010a0880be08027c5001c74819a8b5848012a6781ec045c0802a2f01199481860800f7f447480804202ea940030035d840008a0a80c0066179740003a05d0840002024968009c0801115023b30803c450758002208002ab0063fc807a290f20004c080ff71000168800e4efd9c004201a51800300415e800ac080024184a710801208020691611fc802c0499ac004e08003d1654898804808004cf00767886640800a1310800081d605ab44000608024cd00f3c8802202f484000c,
  0x6a4bf003a004fbf00086080abfb007f3c8040027ad4000e131e7800642865c0007803d710002008004194ef7d0806cd42238000c0800d2173e5e08022068544000206a018005a0d954401189b66940030084c8df00006c8024080006bb0a3cc801a05c968005408000e902423080780806b11000b80804c08030c700fe88805a080176306cc3c801202fb50006e0804c670024148028c7a19c00208163d403ea080312705a6d0800a16efb400420800239010e48803c080205f0015c0804a080015d07bcac80a80d5dcc006c38eae4005e080d0ab001bd880301a76d80080080006b08002a508eb8900464f4d6c0162080bd8f0002b8838608087c50004ac80040802e3f01cefc800c47daec001408000d305f4ec800c08201fd0016b480a208014b1000b388012080e917000efc8052d82d600006080036d0065f480540c2db40050080058100dd448076,
  0x800251056bd480246afb6c005008022bd00d00c80160800ac100172880660804627000f6c800e0810d210006208028080015d080026500f631004808000672adc8080020ecd44002a9a3ee8000a0800ae5031df48078083165700084c806008004450aa15480f032706c004401d1c400243f584c00943507540066080010f080039704d641007e0800259008dcc80ea094eb29000030810a08004bd011684830a0800095080010d020869023c1a94b00030080011b04a710802809b9a0002a080044f1232ac802a080050346f9688012093db4b00003c803c235cbc004abbfe8800040804879005ac0817c17e31800180801b310b98288048ab98f80060080486d02c948800a0800d8b80567480720800427626c108036139b0c00560800c95127d1880100beb18004e0463bc002a0800a5714971880720801cc9006e7c805406edcc002a1fba0800541448a000800829b0f00062080d01815000188,
  0x80031310e2d080780423600036290a9c004e080194901375880260800b9b20c59c801c0800d010011648006080007f026b0880180800761001de8802007064800048b653000f808027c5014ae08088022e3000d4080078b015c98801601ab2c00561cea10004851b44001ec033c58023a0800eb7051ea482fa56c080001208b94c000a149868003015790800080801039001e588052571764002a87cd200078d8e850002a0809b63000324805a080090700a7b8808a2cc7e400200800623a68a3c80540802831004c4c80842a216400040804133000b1c8012987af8013e82da0c000e0807e9b00f3e0801808072250008908022083b89f00008480f80800d3f004c04833c2cbd9c04560818cc50001d880181391c8001c08036cd00681080505c3a500016bda764004208000ef01dca080180816dbd0008d0801408014210021388016,
  0x801591001ad882940801307001ee0800608004bd1c81f48046080b28b0033a8802408002a114ba408048027a500006268254003c08006bb0024b4826608002331ac96080847ea3780004057750002a3bf4840018080c45500252c807e0924f000e0960d90020e679224008c08001df02db2c80040bda8c001e954b2800260800425005ef48016b31ba0001e04d13c003c04b8f4000e08006fd031810806a08003730e082c802401e38400480800133027e7c8006200118001e080015d01544480140802c350067b480601a8d5c006c080e755000134803408077e1009b1c8012024ab0001a40c42c00160801f7503d7708018080013719bc00804208118a300012c807208000890f8ad8806002e15802d84213d8013c0805077001410826c0f455801b4080019908025080bc0802e03012b68805469e3b000b40800fe9016f7880c60804d8d01106c8046,
  0x203d400341b2b44001207eed000305bce3000660480b401fa0806971000b30802e080464302f8d480b008011d101eba4806c4d300c00e8100004924e58c805a417198003e022f540016080033d26853080d8080141b035700805c0245c801f0132c78003c080046900fc90833e080358d0030bc801ea486b80004027450000208024f500130c801e0807f33004b70803c080d2e3000328803008237970007e88070705f18007208027af04cdac803805e19c0028bd576c001a58d0e0001c0802eeb005b38805408000471b5b80803046f320002a0890f400f608002dd00a560801a0818af70000a48012b258f8001cbc025001260806bbd0049148024080085909eebc820a0255d8018c08168dd00045080024a8184001207df08006a080b38100363c802608009f7009028803a0800b65014514807208002d70dd190802c080580d0008d88168,
  0x803847000a6880246bf1600066080309504ead4800808086b3001264801e080187d008ca8801e080148d02949480460702c00032085ed40054af90cc01960b37a802eaa5ae34005a0807be90002008036062fbc00480810dff003cdc803cbdac04002a08044170003f88012080fa5b0002bc801295d89000104962300024032a780020db9e48007e085b2c700002c805e255ed000aa034fdc01a22ab868008c08013df0015e080f4080100f0046688012043d940038052fc4004608000490800209032359001e0811557000144801e4447e00084080002b08000fbb35039003003e7a80086080fb1b00023c81548756c401f4080151724bc8c802ea4a900009c6c1908003808005511b884880540252d000a808041f90018e082929c5cac000e080042d091ba08054080222b005a9880488cf1b80030082b555000158800aa26a44002c,
  0x82ef3f0001f8801a0800aed024974804e0802f4500099881ea085387f0002ac800602b8d80020080049d013da8808e0714cc003008002332a498c801eb9c850000c080024100c888802628c8140052033558006c0805a01002df0805a3aa6c4003c080067f002544800208040f7000860801c080033710c908800e95ac4c002e08001190800133032cd1009808003a9017bc081ea65e59c006208347530007a881b60f3634015608003fd0c2fb080c008003050bd050802e315d2c000208900d100005080360808821014c8c8010080c7ff000f3c807808001c901557c80540800a8101160480d20800509044d4882e20804b250287f4802a0803167000ab080420806557000c6c803e0960d0000a05352c001a08053450004e881e4036fc003cc091df070000488024575760001402fd280058080014b9c7ab880020800f6b003f3480180803ff101cccc804c083cd2700003c8014080281b00a564801208062fb01d1b08004,
  0x2534bc00340806f7d00057c8074080ce2f0001f480120802a97009cb0804208023330021c4805a08006df48a74880ba068a74009a080008b057270809e080364f01159c800a05e8c00002080574d007f0c80061b1ed000820800b1b003ffc8014080a75700abf48036080017f01a49880240800e7503dc70808e080a6250002f4800229d890005e0b30940002080006504b55080826fe424001808000a308003c706c77501b2055928020a9e28d400fa080f121000870812008880e100009081a6080375d0004248012080038b08003c7007061009a0f5a54000c51a49400364a3568002008004bd004498800c080107900421080060247c4003608030790019d88034083d7a100015080600800683003ed0803608085a50018fc80560808c390001b880580800b5d018af8801e0800bdd02b29c809274019800ae08008e1567074807808001b108001df01d585023a01d9f8000a08000711083cc80780bf57401764fb56802e0,
  0x1e333c001a080059f7c86b0803a08b684300006c80ce07262000cc02066800a8024f680016080f44b00276c800c1174a40042083264d0004b0808408003f10098b88084107220002c076018004c7a0e50005608004c1045e8480a80806f7900043c80cc08004d502034480584378bc006e36ac9000b40812b350001188328080644901357882b412ecb0000409cfd8001208022c0080180e84000408014b10d1cac8032080eb8001008023090025f8805a080040974186480540c8acc002401a70c008039f3f4001e490b98000c081df770008c0808e080224f00069c8132080204d000fc0800e0e3a1400120cd7800018080045500635080308eddd000060802b990016fc8010080c917000ccc8062080060d0077008172080082700fe1c80b40825033000b1c8102080110b316b9085181afd8000220802c410c01bc802433e2ec0008,
  0x80021d0bba44821008303c10003ec8142493770000c080001d091ba882d8080363b031b288304080010f086640802008116bf0034008018095ecc3000010808206a6d400ce080009505e930800488297800784166e8003e0801d5d001f7c803408009eb00e964800208306350001708030080248505ebd0801c0802507011238803e080b2c3002f14800c1168b4003c081275b000304813253b858000a08001cd080062b00ba55000e042b7800060800d1f488a1480162c0ca0008a08007e100551481e20803565017d9882381ad1c8031a0835cad00007c805a1ffc10001e2a889c00421ccc300004213af800300c21a800320800905006fac805a089a10006a081695b000f6c804a3ad9080094080071f016620801464c28800640800427018e708008080035f0a996080a008002230800425021c6100421a57dc008008010af2ab28482b8216d9c01d80800b8d960d5c80184efa2c0054,
  0x8008f50030c0814a08f55c007a080f9310000f8801008005036c39d88024080b54b0086d080a8624d80000808003c70133d0801206eb64002a0806c970012e880163841ec01a008000c703101c806008815a5000034803608013ff06d120835e0800089080019141e1dd000208009252e0660800a0800223011514803c080286100057c8006080069d0021d8801e0bd6e40036080058f003ba081dc0801ca3160748832e0803feb000f6c8014080392500082c803413119c004409a4ec000c03a594001c04164c002408008051b5ebc80360801a510033f080444e9aa801620428a400fa5267700008843e200094187f6800300811197000108802c080006508000e9086c01001ebeaabc001c0806a69000d5c804a058ec800040867d4b0000308018080040f065c40800c0274c800ae08002570c2c6480180d28c4005c08002bd0098cc801008044bd000e4c80620800287050080800a08053f5005b74805c,
  0x80a7e3004b548104d28c740066af66d000123c066400480800aed01016c8046080134f0e583081700800c0b0035b080820d5a1401bc0883e93000024807401c6e4007e01c3f0002e08002510685ec808c08037d5000f64801e0ceae001740b3168004856ab4800941a1fc0005a08043e70150b4801203a90800140800a13014140801e080004308000530557bd00d602d1f80054080831b000b10805a0246cc008403b04c0174d60c7402300915ac008402521400c40ab9b4026c093fbc006c3b9b54014e3a27b00002080769f001a14801e2e47500006080003508000950755bd000a080052903c2d0800c3325c80026080485b01372c80d608152ef001f20804201b60c003608000ad080048103ff31001e0803a030079bc801e0802e3f00ae78800808004c7019ee8807e08006230138c481060812b690009608062080e6ef0001948268080115f0b1b048006,
  0x800d01048a9c800c08047fb00a9c4804608001df0250f8808a1e55bc009c080090702481c810e0805c2901e630800808018f50009a08058080002f21b79081225ea54c01ae0805e690040b0803005b410020a0806265007fbc80848299740032dbd3d0002a02dc1400363bdbf000783e6d80009c080fd9f0046a882bc08002b30057f0800e08003a90123ec80280800089080031d0288e5005c548e7c0028080051b00828c8086035b900036080029508004450171ad00100801a89011d5480620800161911c0080160890ac00b008023dd04211c800a0800b5da12b6080200800679036da080640805c4b02bd5882240803af3000b90801608004d50eb614800214e160004c434478015613a1fc00624d3a2800b4080c30700433080dc080036d012318840a08031270a01b4810c08004bd003564800641e08000061f11e4001e08000ef0d7148804a0343c400160800e570f1f68807a0801381008bac8010,
  0x1f984032a080ca55000188808a08131e70000ec80123cbae000280800511002df080800809d9f003b9080b82c17e0000818bb90000404de0800120f3564004e0801b590c64f8802a08004a3011c7c805a0800653237d80800c080c1ff0001988030c7117800d2080035bd65c3c803814c44400340800ceb1815b48066368f40002a080045d00a9bc814a02ce680032080113907ae4c804c08062fb00030c800cc53f34002608adc33000028807008004490068288014080e963002ff0809c09719804f8bec91800284a64d8000e0813d510008bc80247b13e4001608011631a12e88026364f34000a080159b0025088048025818002401e090008c677d8800d6932e2c00307d17d4000e08009a30037108028023ee0009007398000aa080205f000b8480823f1cc8014c0805b0101ddd0800a457eb4006c0801efd00105c8014,
  0x8000a3080017f054d21001e674a540002080061f00b5a08024080220f016dc880b40802b310023f0800408003fb013a58806e0892a610000a48040080429101733480361387e000420800da300cfb480c20b1838011808092210002b8804e0d11b4019e0770700168048600027c0801a69074fb88044080004903ec80804608003f5022ecc8050080038f00d43c80720801fd3000e90802408112390000e88034080138b0047408008081ef1f0003b0806604e5fc00760800d5500c5b8804a0801e7102d7dc802a0800641005290802e0d21a40044026894008e0820843000690802c1bc928010e08008a502db7480461fe03000421112640020693c4c000c080346d012de480060975dc9000028804008053b900094880620809851000314801c22e69c02de08069c5004b108058080027705454080440ba388004008004e103988880300aa658000208a1ea30000c4806001bb0c005a08536630000a081da,
  0x8027b30cbafc800c085a3fb0002dc80260800e7100c670803c0808eff00bf1880463cc1d4001e099ed0004e080226302c64c80b0081b6010003ec80761c7dd8003e0ac8ac001847fb64000a080da5f001b78803e03d43c000408055fd0002dc80180800a4900591c8036023f88002a0800283007914804208002c5a5b8b0804e0800dfd0017c4801e0803ae5061848804209456c00ba0800347034f80801408001c9080032b02ba990028080121d1162c8802a0801d5300186c803220ddd0000a74f31c003008000c7080061f025ddd001217fbc80048080321d00a3988030ae2b68005c057c1001d40800ae70b4b0880d2b0aba404ce08044ab005378807e08004bd0048ec803c08e5c6f000074800a7235a00042081ad1100012c802a08004c10e64a8801e0808ba300044480120800a9307c6c880480837ceb0003d880660801b251c8ad48096019fe0008a05772c00320806f1f012928804c080cbc30005708018,
  0x8016cf0013f4800608067ab0010188022080307d014c348006537f78011c080da510012e08028c9b1f0008c088b93d000058809a080011b75e51480680808a6d00109c80420809ebf0004f080340803d2104abc88002083e71700005c815c1add9401ce1318d00060186010060602e874000c031b44000a59d43800140807e710033708016080db25001bb4801209e7c00012948dec006c08020a108d90c80d208038570070e080069a5ffc007804f044006e1143e8004e0880eab00004c800c3a04fc00220aa9700096064ecc003608006110ab0d8801e0a5d14000c16f59c004208000c101b120801e08f265d00003c804a08009490036d08082188c64003c0800469387a2c8068080bd5f000a948034080047f030bc4802077b72c051009ab1dd00001c82580800067080015b02689d0040363f5400a8340a1c007a5109f8001608e16230000248024,
  0x8014e302ee248006080004f066198803e107b3c00240a1174001e071258000c0801139006c2082ac190b38006a0800d5501c5fc80260800d2b004708802e080122b012e7c806c0803b3900072c80a8080071f01098c8126100fc801b60800125080051b00fa7501f40800773024f148034080125f002d0c804a02cb480018083c3b30000688058080009d064cf88018083437f0006a88026081252100083c81420bce6800449b92a000060800f5b2c9e54800a080033704da00807216635c001a03d07800d620343c001a08000c7526f7881a408000d3014e408060a969000024086d8bf000028804608b728f00003c81ce063690020a50787c01a00800b3f2412ec80845bff0c001013788c003e0932d2b00002880822f2b3c003c0824e65000b7c801e885ea00078028f50000808234f50002208016022d1c006e08000bf02d84880460e4b4c002a080746b00ff188002,
  0x800cfb0478388008080042d97ceb8801601f284000e08027b3009fe0800649ffac0028109b54009e08009779721a880042cdb4000382c61d005220800f0d41726c8286080038b035a0080b6080007108000e52be3dd008407f894002e0835500056080283d044194803a0800239053d30803008000250fa7d0801801b180001408284ad0000b8801e08017410201f48058072174004e3a4a30003208f4181000014809a0366a800a8080021d587cb8808c080042507289080120800757115274804e080018d08001cf03617100343d54c8003683bfec0072075588004208023c50018e4817c081449100235c80580801e2f01667480420805135001f0880722ae6ac002a080003d2137b080500952ba90000108058486c60017c13b83803ac08003d1237cf0806e023434003a08000ef053e8080149cc0e8006c080254b00068080840aa1b80016080083311bb84807431c8d40010,
  0x804c93003d44805a080154900edc0802008036bb05ff00800a080172705f7e4803c032dfc004e0807d090015d880061c9e240018080011508001a3072805006808435d100016480d008039ef06ab6c821608008efce19008564080202d05b4888012147114002617b8f800660e4ae4001c0567fc0032080018500cb208070081f76f00108080e408001a59b13d880623393dc009a0800089080028101c8c100380801237003cd080060807a59001e948022080051700c900800e09c3dc0082372ae000560801b2508d6ec803604a138000c0361d000360804a5d00038c806414901c000e1164e000420804b0d008fbc856e45e40000922e12b400900631ac00340a6c5c012208007091211f08036080051700541c800608023450af3e8804008002592332f88012083e9d700006c808a080d159004ce080b408017231b5d78802a081a23f000ad481320801367007740801a0800b5d4e9fd480240800cf77c71448046,
  0x805d4f003b88802a3c312c001a1b6ee000f602c1c4004008000e315da94800610a2380030080c091003828801e08001df00c0cc8038080008908c5548018080c6b9003a4c804604d9a00056080751f00c8e4800c01e1cc0012c277b8003408005b3096870803608001672b353c802c0881d5100001c80720e5bf8010c08020c3021cf0800c08081df000948801a080753d00032c803c0fda44009a0836bb10001c880980281d800120889fc008806b2d4008c080708700936480de0800f0b4e6ce080ae083e42b00061c82c20803c1f0003c084bcb68bd8005a05639400f2be67900028080064d0880208068030af0000a0806bbf00255c8036032490003808023bf002ae08006578f44000405388c003e4c76b00004080009702fef8806808002f5004dd880e208004e136c51c80447af4ac003a080017f00ef8880b60802e3700aeac802a08000d30954f88022,
  0x663b4002a080c3c70011b8800c27282000247f2b2800360803b030029dc801ad7e088003c080341b005140804609dbfc000808001990156ac801017847c003c08955ff00002480e408013ff002fdc804e080181d0025f880480802fdd0059b880baad9334004a38be50002e04695c000c0272f4000c084d55100039c80e6080631d0007b88058ac0a58007208002f90f1f1480ba104cd003145fe98800f40801c8d00252080a20872d0700006c8176080824f003af081da5e144400fc088439500001c8028080307100c1748090080062b037ee480180818c0100144c80bc08001fd0800419011b8500180fff1c005ea3c2c0001416d8d800240800a13303430804605b83c00060e1168003c88f2c0003c08004550119b88050ac96a801da71367403fa080d5c1001f808002080f0cb00082483a8080008308000e901b83d0028080145900a014803e7c5ca0001c,
  0x257778003cda64f00012080022d654a148002158548007e0802531002f0c80240800ed50240ac800a336c3000440800acf002768803408001f70b76c0806e03788c002e6ddaa8008a05b1dc001808017631004f4807e080179527112880ae6c25d4033008015370d7b448326080120d0055c0828632cf1c002c2225fc0006084aeb7000050809a0930b400180984d6b00000c800e331c70001cce2f98002608006df0126a480240814a4f0006948012081577b0000e08034ae9e280008080038b01c44880b40800293008300804601ab7400c608015970080e8806870a0680004084e065000150802c08018e504dd9880640802a2501a070841c6ace28014a08001157363ac801208040a9003400803408017bf061938803c09cd20001a028384011a22c7a800d201979c009c0800053080013703447500660800f4701a3b0802a080bcff0006bc801608058c1008c108042,
  0xdf95c001a092078005a4514fc0042048d000282080017500ca3c80c40800599016fd4800c0800e6b00f9248044080312100236c87620802ce1002e70800a08025d90012e4801a3db368001008021dd0de738801208042cb00366c80140806871001d3c80164e3450000e08002a5080045500fe3d000a246000000608324a90000b480121453b0002a080092f00a44c802a3b2218006e080641500b06c808805676c002433d94400060df458002a28227c000808020330141f4801c229434000e080015166da30804e480724003a6e03a00072d48a94003203c4a800840a40e3b000010801c0802273050808802601f6e401de0800989001b90828a0c098c02642dee34014a0800bdd17bf60800a0832c3300021c804a0801a8900713882102a6248000a08001190205ec80020800043257840806a080031d005514804808006bb1dcde48026084d6210003708034,
  0x22394002208004a9006fd8833e0806e7b0002248046084ace700003080360801acf0c3624800c0805b0f0008ac801ead76900002280ed4005a096fe800ca08004fd01b9e4803014d7bc0026047108000c0d22c0001029baa0001816f5900056080403f0014d4800c0825a630004c4805e083df490002108044080819b000218816603b0c4011a08036610120d8823a9c7ddc000218509000400800df304869080060802dc70043748018080007f080023309378d006e08017f5002ab88022a6e32404da08002cf04a520805408001af00a8a8807a0f44fc0030080013905f144802e0902e81000018804a209b7c002402923c002808000fb074fdc802c08013ed00cb6c804201df80005408018c1001d18800c048440001201a98400400804b4002640c6300018a662e0003a40a7e400300374c4000206e5e8000608266890004fc8028,
  0x5df21c00600800b7b00bb44800e1b0880003c0800c31001b2880180800a7559222880543a939001240883be50000a880f82e5028001c080019900d5c080086d14d000960800779004ea4810808008ad00220c80d0080004903170480480806661001f5c80208a745c00720c18200016216f9c003608a38a70000188032093772b00002c808804eda4006e08004c12b590881483f163802ae02456c0040023ed4002a080086901b82880080801efd003c888024080020b20f060808206bed4002c0802669003ba484060849a8005a0805f3500f39c803209f320005e17862c00ba0c1830003e08006a359b0b48078028064001c079f5c0090080468d0110c4802a9177480030080243d10da48801401ee5000580800a390187e08020911620004833dc10005808029a70d3020810e0782c401ac08048cd00166c80900801a51000c8c80d8,
  0x79af802d6081c2650010dc80e201987800b4086fcfb000060802452b7c800020808759001654803009da440046080ef9b000438800c0802bcd002190804e6778d4001208041f3013ef0801e08016db05997c804a080163d03b54080280800293080033700ecd10024080257300526880240800e2f0499e08030080f9a9003000800c080007f08000d30311b9003c0805bd5001e308050080b23f0029f080040801ef703b5988072080e657000324806c080075556483480b4080010108d234801408000a728c60c804e027220005e0625a4002014bde40024098a99900001480220662e8001249ad9c000c2a873c0036313fb00006080267b005634803c080f3af0017dc807892916c00800290b400d20806b7501910885080208c8002a06f00c00200800c6d02251c805e0de1f8001e08026ef03f324801e13104000247eceb8003608637c007207d8c800600802eb10011888006,
  0x8048a1005cc0800408004c7284568801e82aacc004a08c56cb000068803c131f3000c40801fe701a4a8803808024d70024f8800a080095f0e59bc80540bf3dc005a08d168f000048807e080027709bc04808a08002ef1951c88116081fb6500017c80e80474540396080024b03ec1080442cd278000c08023950036108030080009708002d701ea31001e080944b00031c80060806e3b00b37880060800dd3226c1c800a080701f001ab8801e08034f10111fc80180801b83091074810a286f1803e208043f900a224805a08019ab0022508038081380001c3454f8008608073810162148024c0e44400240800abd002524801c08001f70236c4808c08005ad065d8c809c0808ab300119c80880955440014083923b0001c4801208009a3003d88823867f638009e01d82400ae034340004c44c178001e07a58c0078082bc2b00093c80020801c2700494880040800bdd002d308036094cd4007a054bf003cc,
  0x1f644001e0800fd144a408804408002330f31a080520800493004254800e08008050cbea0801e0d4264007208008a53d97c0802208012fd00b13c805608006a100a5d080821f40c401b8082140f0001ac802e0800f590093008044084e0f50000e8802408005bf039050802808025430052e082d6d98504054c08001c10800251090e35003c08005950259a4801402e414001c0801a230021548002082a025000140802a081517f00344c804e081d72f0005508016048a8c003008007e1b48dcc805c081267100151c80640811db5000b94801a01b5f0005408023e3000a48800a3032dc00080230b400a2071c80002a0800e9b2bd2c4803008ec0e300004c80d8080cd5100014c80181db7b400240800035068794800cba7124015608009ef008320800c04adb8037008000bf1347a88026080263f000c8c808e0800449008b80801a08002690e84a48012022318000437ae200260ad3c2000820738fc000e,
  0x80315d06752080540dfa38003a1a84dc00480803dc900063c801e1ee568003c01c50000f8082058b000170867008015c103921080141943080064080033701eb40803e0316c4006a1ee8b000b60805d3d00817481740813ba9002824802e0801b3b019a40801e0800b3f1c6c5c808cd56b440004118224003c92435400060631e0005008001910692c08024121dc8002e080817f00120c801208018b30040c880424b7b9c001a8c7440007c25a4d800122a1e84002a08009779a9fb08018d7ca60003e74776400c002cffc005808000350b20d4805008016f7000bcc82dc083a7e30004648288080e63f00017c82ac1b651400220828793000210802008042cb01e37080ee08001610709bc801e2fc6b8001808006530800683003799007e6862a400243a5b7c0014062c0c001001f464001808c73c000608002a183aea0801e,
  0x276b200004080963500ece88006080118d0e05d4801201da4800020822967000074804c08065e3004f748044041134006008001cd940eec81547d31fc0038638ef4000c080109101033c800a2fa6000020034540004608000bf1454ac8008a70854000a085fbc3000090804e0813b8f0001a4801208005990412b080d25f1f0c00e026740400a20c8a08013205263400ac080003d080058f06144d002a0839f1f0000a88060080217d0ab01880300c62b8005008088d300a138809c080013704a66085880852993000050802207545c001808008f5005184812209d3fc300000880a2080006b070abc800a08001f31fba80800c080079f00a9c8801e0800a310619d4801a0800337006e18805a08415e50000448016080154903f8b8800c080143b00cc00804e080061f009f9c800e0a95c8004c083a9af0002d0806202d55c0052080064900313880c605096400ec01b13c00100800043c5f5bc8032,
  0x800aa90250b0805a08020a101026c80440801b2314e894802a08032ad000680808a08006fd002a1c809a33f82800ae42b0c4005a080028d01a3b8800e08018d7003bb4803a090fd8004aa8a394010c09a908f00000c827cd7109c01da080026504af4081a008000bf8338008054023db8003043ff5800360c4b7400948cfc4c00240809e8700372c803e3e35a0008a6f4acc002ebf0eb00050ac66d000581987e0004208023a70124748018021c9c0128080013d13de0c801034730400080800f0b06b80480240810ca3000634801e08001cf017288802808003ad004098806e0800f1700e88480d60811939000210803e03b01400041ac94c087e0836d43000670802803b580003075972000120800469008634800e08078e5001b20800a08026f5008ba480060810a1100084080200800101068380801c0f2448000c0800257020a30800c0802ce1081d98805c,
  0xb0e5000480800fa300d0e080b6087632100019c80120558b000c629cdf40004027d2c001a08003e508004d500a5290052030aec0044c97c3c015608002f502c27080a80814009000be081ea0801afb18a344830e08eb5001980c4900006c080affd006088807008040a9011418803e0800dcd0282c4801608005036ef5e0803c08020650102d880560960f4b00001480280398dc0002b13518002808004ff1a74c880662566440014d5adec0010080028d5ec73480ded322e8006616f584000e08004fd0066a080100d0500001e6b6b5c005a08169990021308006080041b7cd97c80b4035afc00aac9f42801f2080ff0d001ea48322080010d04056082960d784c00160806217018fa8802c0d30f0000c08010a30b90c8806405c67000080805d6501fa80801605c9040030083e4e900006c8020247afc001e028c5800163405b4001e,
  0x2b6f00035227a854010e0801b6b001ec0803808464030001f080640ed7f800cc071d30003605f6940042080006b3bb68080140837e130001a880524040ac00140800a63835c3480161207e0006264cbac000a0801f49001ab8803e052e340030080065501a824804e4b7270005408007db160c18807808003f50799e8831e080b40d0018ec84f011cebc000608012d101e870800e1fcb8c001c08007550030cc801e09a2c000c0083940010e36d3d4001a081aec90016d080780800283110800807608009f7009c3c80480bfd240026080017f08002e302b299001e081202b000f5c80106fd0440008076aec001c08003fd0189fc800e0800b9b005678804008001f7053f88800e0822b1f000db4820a04b7d8064606f50400080801c99039acc801e08052c900455080400801e950b3190802410000e90340688072398304004208030710075c0800c08000b308007570223f9003c,
  0x81198800d008027c1017fb8844c08029870049a08072080553d0016dc80460808f830074d0804207bc0c003e0806f530003708004080046300ac68802605da4c000a0e1f18009c080ace1001e3082720800de52548ac809c3bd65c00784d524c002208004ff0e25c0801e0800049080005397521d006804dd7c00180801a93006844803c033bcc002808004bd016d04801e08002ef02868080a208003cb53bd6480260802f27028a3080ac0800e350554588030bb5348001203cbf4005a832f20008c504358027a081fb7f0000cc80b0080888500071c8136241a5800365bcb540074080030500646480341dc2140014080854f002e24800c081c32b000844809a0806f7d000eb8801e0803bb901bb1c80de103560000e080384b00a3cc80ee0800e6b01cb78814a08016d30c189c801a080089b0379a080185ff210003008003d72c0dd080ac0800397004d2880560800c950023ec807c09fbcaf00000c810a,
  0x8000c10800209016311000c080149900462880400b32080042080293f0005dc80687f8bec0094080021d02f96481d60a7b3000460804553000d7480480a94f4001a081d6f900118080541cb78801000801b3100598880f008073850036d8805a10fe3c004e0828efd0009a88014080486d001280800418c0a800f808005cf003868828c0352b0006602c8a4002608164030005388078170168000608044a100c85c80361641b000a8080002f77e8e080fa0803aeb042b9480320e189800a808005a714fd88817408026ad0b76b080d20800bb929453c804003767400aa08059b3003218807609ff65b00000c802a0ad568004408003470a06f0800608001b100a844804049332c004e08273c7000438802a0970f8700000c805a06a9e000142ba9c800120808047002044804614b338000c0800fb32171d080301f6ad0005c080180704bf68801e0d358c006408149f300096c809e,
  0x29d3c0018080175d008874808c080062b00682c801e83f2b800340801c19022ef08030163170002a366ad4001a08003b93cfd4880040803ee1028740806c08006230194e88020080099b003298801c08083290101708006a8d92c0020118ec400ca08001d308003f102ecb10062295bbc00820fb658002c08035b70014b0803a0804ec100039c817c081d07b0000bc805205c0a0006e054824001c0f825c002a0800071744228831411a9b0002e1f0ee4022890699c008a0e145002b22d3f24016208001df06f8e880381280c8000608211ed000274800408058ab029b14803856a08c006008002830100cc80120800d870f5bf080420800ad9053a44801005501400180a154400800a56dc0012037348004008007db96fc48804a08000e3036e2c80180801bd1000b5c80820281d000501c195001fe08066c500a90c808e6eeff80284,
  0x80039708005ab0062c10016080189d02e014807807ffa4002a021d5000080446c00052080041b08008e1003a2d003201ccb800280e43a80012045534004e03dba80044087f74d000020800c0800a6100f938806c051bf0003605368c00700b010c00a406d37c000a08007610654d8809c9e8170055408027b3001ac881e415426000f008041bf00b2808116082a4a30000dc80781d1dac0016b74938001a080204701e29c80481a264c003612f6280022081b1c30007ec800c0802cad036f9c800e0801bef011ed0806a0802b6f09522c802011aba4002a03c8680028080f319000ee8800697944c003e0800cbb3aca30810c13a17800020eb8f400280801ab920b2fc80080804a390028b48028080015104e80480845e6be40008080ca93000f64837808086d1013724824608167810007308450734c30001c0800989032268806c35a8400012,
  0x8025bd0015c4802a0800bf50a2340808a080d65d003d6c804608000a302c52082d8081e2bd000190802801bc600012961d04002c02ede4001e62de68008408175e50003e080180647b000346bf14800440805419030040802e080b6e300018c803008001d308005f3014bed003814f614016c01a7240380026dac016208004b1006f58800c08c8dd7000020801c656da80038b12138004c227e200042038b44002c0441a4004e080011b00ef68802a080235100cd94811208707a500009080980800f7f003200800c08048470024888052020214001215f1e0009c02b218001e08002e701e8f4802008baec002a08043e7005b48804c080033d1ffc8080244433e8002c60b720002aa8e86400d60f2ca000080627d000e2080fbb100018c81a408026ad00867c869e08023dd001ee8801e58d8dc000a0840145000378809e080fc970003d4801e,
  0x1177140024328aac002008016f703ad0c80bacb8a78002808089b30084788078080c1cd0001388006080228700b6f4804a080006b13862880040c1aa0000c0bdaf8001404bd6000108343c0002cacce08000a089c69d000024803c080046314f52c80f824a82c006408015050031448038036adc0234082f6bf00022c80e408005034ef764802231f440001e0bbaac0014080062bc9c77c80ee0800305a3bf00800c8721a800a40800151b16e208048616930014e080236305c58c80300802f570a335c81b023c07c024c081a5f70000cc80142fccd4000a08001c103bb208012070a1c002008004a31f1834802a083de7f0002d8801808048070028b88022080bb6100417c8050080020b0e903c8048080139f01586c801815d42c000a08092c30011408050080f69b0003e0815a0800869001f8c81ee0812c1d000170827ab6a09c00d8080055700516c801a08097510063288012,
  0x801fb50055a8806405892000241a902802ac0438c0004a084c73b0000c480360331c001c0080048105604080c8080645d000d70801822f2800010080022d05b0e080180800f4d002bb08038049840003c038f1800ea08004452a86fc834c0800409ab9c548006080591b00ba3080361cb6e4003208003d108a800800cae26a800120800bb90051448022060a800026080010f05f44c81ec080334100bf7481f011160c003c080055d190404802c409604002a0ed5780060234b780054080127d0217108060374a10001cd474c8002a22d1fc0036131dd800241e0e10003e48cf44003a080772d0096008078080389901d5b0805a08000650562d480141ddbd4000a212be0007208003051820ac801e0800ad9a5390080da080080f8160f480be1460d002581b6120048808000a30e3f5080ba080895100052c80180801a6b002cd48034,
  0x801a03009f1880ba080044500378c8096092ce800665ce6ec02420806c7d000b1880a00801f91145a2881d46984600324081c9330005b88048080028100772880081ed50800300c3118001e20218c003c13996c001808011270024dc80460673c8001a1c2e24003ad4b5000006081342900014480a80806ebf016c2c802001a024004c2031cc0044080074b1251ac80060800f172f7ab880880805bfd000ca8802c08008c3010d908018080ed1f000620829e09dc5c02fa9622b000c00cc030000c0813ddb002ce8801e080765500024c802c08000b50319dc811425958c01de09daa000141270e8004c036c60009c0e75e80056515c5c001e0836f3500028080645c5788003254b884003c08ae6c0022080018540d898804e08000e3080013d32fea5000c08004bd00312c802c325ae400b80800301004d048078082a42b0000fc8002,
  0x80016f080028d01bad10022080026500768c80120800eb7001998800ca42830000e080145900b35c81260802e33010918804651e0ac0024690a44007808000b301620c87c20803be10095408006080015d45879c8036081342d001fc880120800af3bd04148026080351d02af088034080028707ce90802a0802c5900546c803008004cf00c27c808c0807d6300031c800608004c706b4988090080786d000428802a0802e85042c44804c01de5c000843c3dc002ac3624800187408780006030b9c002a081023d000358808a08000899eeef4801c1151f4001a0802a2f050a5882160207a40330395c84004e08000df08001d3036e51004808002b39e38a080d2596b34018035e1cc007e08103370007c080240800dab001928800cc27b6000280801237335730802408374090002e8802a0801f51001824806c0603e4001815d20c003c08005cb0171cc8080080b24001c022b9c00361bbb50000c,
  0x10110c001206f1e000780814d0b0026d0800e08067910097dc805808697f900012c80440805f630008a4805e08004ff1882e08008080014b132c70803605bab40012081de4b0019c0801c080467f00061880680808cdd004238804e0804bdf0005e481e0112c6c002a08000f1130378803a08020ab00869480020ad7100006093995b00001480220800bcb0a4340808ac948cc004802904c001a08025f9023ac8801c08215530000908056080a3e1003184807273c3600042070acc001030276c004a08020270197d88046039ad400249e58540078035b740096085385b00034880960803d75012da4817008003470a052c842a01aa7802b8058098000e63a24400820b4648006e4692ac003a8a1008005044a5f800240800eef3f4010802a5e423c003c3c02bc005a08000bf1b9ef0805862d2a0005408001b108002e700f3a9000808001613ada68803c,
  0x8053ef00b838800c08080470006f0822408030e501e84880a240b1840076080067f033a688012082809700017481387cfa4c000c082204b000084800603aec00014028c780010080077300364880180800665004f68801a783bb40046084079b000378827c080351700cd5081d0041210006006e2d001060800a49006e9480f808022310042f4804e0aa51c7000008802408003a9055130803045fe30007e080001f2ac6ac8040020e5c002a080ec7b0008a0810e9868bc003865d43400583d5f8400b40208d4003e0fe38002140ab2580002080118d042454801008037df04ccd4802c0805689000c2c80040802653001b24801408002f50264dc8016080015d059880802603b74400a60800b8d0032888072308424011c31f61c007e083f48b000170848417200800067e6774004e08001154018e0800608039830692dc809208003fd04fc9080640800e1d10786880d2,
  0x801b5905d71480440807e71007d0c800a276fd8001a08010a5022a2c8006080047f06d62880640806ddb0021c080480804459001b90815c08002f50b3808802c1c292001620810b7d00027481c808028d500188c833c080474b03139c80301df2f400942503ec001808004a901956c804e08000c708001cd0528010002080080500416c801208003350fc1488040080015b010308801a080362300044c805e2b74a800ae03e55c020419babc001808248b90010ec800608004a3020298801a080beb5008df4804e0d5178002e08258170000fc80140e6a5c008208004d50a6050801e081a7ad00018c800608000e512f5e8802a0b17d400d499bc4400280b0f94007e9281a0002a099d7c70000248096019c2001880891d9b000070817a058424006c371fcc01ce0847b5b0003c880160800b3f00141c801ed9e48000a408013d501724881381f4e8800821219d40014082f8a900026c800a,
  0x4fb2c00520801b2500f37881dc100010736d300800c1f1e88000608080ff015884800c08039a100733c80646cfd2c000e0808e910013a08042082965f0003d4800a72346800488a0cd800443a8b3001f208316630008cc81ba02f41800480802149000c78820a11df9c00c6d92ac800140800f4f074380801c0801b6b012318800e08007bb164b54804e0290f00168083be1f000040810e08000ef080011511a26d00060803e290004488024075770000408007579a9008801e45459c003c0462b4007e0fd8a800180838e6d0000488048080007f929e3880260802e9d01829c804009c5a0d00000c81280806a403c008009590a35bc802e0355e0003205f9e40076080f0c5000390801a2d75f401d80801723019014801e5714d0000c08035ef025f98803c08016e12a10e0800c051408003050aeb8008a08008db00666c802a08001cf09bd00803e0ae2d40010,
  0x1fb940001c02ef3800480800c0b0020588014080004708000830dc691003a0596f400600800be100f7d4800814af4c005808e9a40026082f1310001f0803c08004452861c880b82ceb480008499be80018080bcd1001498803c01ca9001186ccfc00170dbee6000c4c95c88003c56c76001ceaf143c001e0800137791aa8803204414c00340971fcd00002480ec080035b006c7c802803e34c01500489fc03425f5470000e080045d189914c03002a2ec00340801ad50015248008592fcc005407971400180829b8700005c80781c1af4000a6f49e000140425a8002a0869ee10000dc801e90ca18000c08035810041908064080013908004810159d901c20b5b3c001a080033504bc508048162c40006401de98014c02ab6000d0082cd230003c0801e02ea7c000c02f19c00c6080003b07d8208002,
  0x800fbb0164b88002b1abbc001c4ff074005c0800f95067ae4800c08010c900196c8036413c20008408012df065888803608003a907e604801c08127f700059480ba080c56b000240803254cab4010e05c240007008000490800259056d6106980800a6703ac70802250fbbc002a6864a8004e08011ab01502480080ccfc40084083a140012041140001c080094f230658800c08000d33b79f08048080040f6f29a0800c0877f590000d88024080082724798080140ac918001e08008ef00238c80180def74002e08000590f1950805408001c108003d1007ea900a808035410166f88044080007f9550108064d1e90800a453a100012a72d1c400260802e1f0114e0801808014b7000dd080220b3bec002c08018b900127c802e0aa868007a0392ec01600801ef7011a24804e4a19d8004a080d2a300032c81ea0800abd001f80850a08070ff00e73c8024040e0c001408060bb010234801e,
  0x80002f080050b06f66d006c084b08900006c801e80d7c8001e2a018c0054096979500002480440800469113974804808419d50000ac806c08010790e089480ca0800a93959ee0808a02d12c030207e7e803528703fc0014081110b00436c801608017cb0857d08080022970001c0813711001458807a05236400040800dbd024c54801403499c008a080658d0003a0800c56bc48003a080220300087c804e0801b05000ac88032370514001c15d884000e0b4680012408001b130c588802c080298300092080240800565002db880060c821c004e080187f000cb08028080038f56226081040800239013708805e08046d501cfec803c6c6ce4004e5ce9c8015e0800cf70017848052087b4c900013881a408009070527a081ec080a17d00e7a8831a0800a9f03e62c815a6b9a60001a490f0c001c02c24400180807ef100579c8062080037110ae0080220800dc900329480e60800b23004690804c,
  0x8002ef1458608006081cf990011ac80088287ac003cc3187c006a034d88000201abe401740d018c01c805398c032e0804eb30007208026237ae402320d65900006351f0c000c0800c9100146480d2080011908004cf01b6490002080236300082480c408084130009cc80660e5fb000680f0080001e175edc003a0b78d000420802467000d44800c79458c00146061ac003408278510001748032080051101a6c080100800c6100be208014076348006408221b70005d0803c01a6b80014081df99000fb0800c0800a8589c1c8833c08051df02ff0083c60ca294005e043d88000c08007c32c1d20803e08006ad0455cc80103ff42c000c08005ad842e5c800e0519d000280800b7b004980801e080059310a7e4802c1d41b400402a6fb4001a08080e10114c8819c080005908001fd028501000208001e706cc9480be080fed7005580800208002870159bc8010,
  0xc795a3000004804e0806a69000640800a1690a400360800647020f40807202fed4039c080276b01fd9480e41372d4006e080602300b1808016080028100780c8008080012515ab1c80300800fe90e0ef4803c0832b390000c480060801a3f052ae0800a2250cc001e06a8300026042a4c000c5a27a4001282f0d8006c0801faf00145080522b6d0403c846c0e40048100001f0d195480103e2df4000c080052718e5d480200800871219a548028080a0e50010748020080152532cb1c8004077b2c0032080028d08006490084b9004c0806c5900ac2080320f08e400be081a75b00210085545203e8001682fdac00082d22dc0042606fb8006a080db910010a48018085dc400680801733057f7c80a0116004008c4e7e64022808049d301a66c80220809f7d000228803808008e10023c8803a0805c05014274804817442c002a08055a90010b0803008000250753f080a8,
  0x80398b00148880440800335020e90832e049194006008023f900d14c81f41140f40138080007f28d63c801c0b00040002080c8db001700801c5976a80030088b180020080003d080040f044d690208080060d029928803c0803c11038220807a547d840016022f80005010636000041255c8010a080cb050084d4801208013f9332ba0802808000b33b70308056124064000402d72c00480804e2b0012248044080059500686c81c80243bc02d60802e3700123881620a7f740022046bc00030081023b0001e080022d8ccc000a0802221000f4880560a7dd400400401c4004e2625000026067874019c02e02c0066b5cd10001408018710036c88046065bec0014081576700214480880804d0500039c80840ccccc005c080226701f96c8010193704005c0800223037f6480be0800287014cd084f40fffb8001ecc3d840018,
  0x1482a000160801f9d00c69c806608009fd007158816832383803c8678e180012080cd3d003afc801c4ab3ec005c080e2fd003b24801207163000b408000bf417088810808004e152764880fc2c5d600040080004f05196080180616b000440819ec500129880fa227cac0012083c53b0005d0803c0803c0d0121f880b60803fd30006a48040063ef4000e0800905272410800c08267d10007588082080030100576c801e08041e70007088014080507701c4308070080030508003d1005791007a0816f1f000d94808a073298034e03da8c043c080064701686c805c080031301135480242ba2b4000a08002a120328080020800133097994801c08005ab01089c800e07b7b8000a29c76c009c16731c00a81e9954002c0570a400ba3b14c0002801f83000b00800a7f1d0b90803008042d3019b7080e23391d400060800cb50020a08060114ea000e428b4980090,
  0x800cb306717c801e446a7800244da660000808104ed0001f0802820c1c0000c08020ed0ef29880ce0803c29002bfc80cac3b05800f0114b8800140800c07004eb08016c087cc00387b9bfc000c200b1c00ac080aa5700372c8036080babf0006a88024254430005460edd8001a04f8f4002208000df0234f080f60800059029cf4818e307aa802aa0808ddf00045c820c08021410017cc807e0330a0002408000fb017ae8803c032d20004e198e8400220800287417000800c08b73530000a880140754c000e4080670300063880420ebbbc00c0c07ed4003a0804643028f80800c0807c19000d9880120802f7500ff54803e708b1800d603abfc003c29cdb4000e7eea9800340801a6b00456080320f0adc001c08eb19b000024809008008db01d97c802a2c9970005608001af02c95c807c08020290008dc80720813c21000a9880d4,
  0x8016f9003c0080c608013070051e4807a01fb8000220826ee700006c806e08001a3012620807824d630009c08016f70082288070b8b4c8000204e9f4003c080040703a4748024c249bc01860811b37000c58801c0800d0f00cdb085542da19800520800b9b00171c801803930c01040800557c4e7ac804008070870100ec806c08002bd0192e4804a0835cd50000e0803a0c3ccc0032080038b0145588076025b0c007208001615391d8803665301c00c2080bb2d000b98802e052254006e162f700010080fe57000270800608037d50194c480184eb37c000e4a47d800f412993000080800c910033e08018081909f0009d08058080e4310006c0801a08031190117448072080d2a70001488222084fb670001b480042986bc067a0801723017bd880400cc978006236826c003a080038bc25dd0803e0b7fa400060801499009c288042a72bbc0006080426100ad48803a,
  0x8045bb000498808009bd9801b608017f3002f9c8052100001151d3f880300964783000018805c0d4e400034080993100b1d885dc080009d03a9e0800208044c00064f35d00054080c0310018e8802e080065b82170c801e080026b0121b0804408037f1000ff88028066f48006808038410005f88010081f9b50002b8805c5e583000180760a0006a0803be104b474801e0800c11005910809808030670878608006103c0c0040080420500045c80385777ec002a4556500022099a48f00000c80125344f800ec080009d08002511ba91100a20805f11008e6c8018081523300013c80b27faa48005c0800185058c40813c0852c9f00034880f00864cbb00007884fa16298c01780407f40002080010f062780804808004e104fa308022080013d0eaa5c804a08008ad043d38800a8bb0cc0006118608001e0804c21012d5c802c080075761cae4802e08002d72e9158801808023a7069318801a08000710533e48052,
  0x8046e500cd0c807822744401ce0839c050002a8806c5a8b0000d23719a400a208007550026488028b9c2380030d75818005a4bd95c002a0819e230001e0801e0802dd3011cc4800c0800a1f00f60c804e0805ced0002d0800c080564d000768800c0800293029ac080c686afe400f8545ac4016c12b0940012d06ae8006c080106901725080480801a211f5de0807e22542c000e08164ad00026880700800b2302a4988026a472a4002e08000e540c8c080207e7480001e08005d504147480a20802011022900837c070f98000608006ad002cc4804401c0c4005e98a438001408071510138b0804608000e508a8c480320901f33000020803408013bb1163e8806040b258002601a0d400841e5e9c001c5126dc004208008f500b20880ba080f96d001824803e081643f000368805a080028300a6dc8024080524b0003dc80781d393c0088080007f08cdcc808a,
  0x800761099a6c804c0800af100248480420808acd001b00804e094344001e2b330800e45b22a002c60c443c002808003b30b88e48062080277301a9c0800a26463c0018031b6c003c4a7624003ed6e388042c080648d000df0803c09fcbbb000008802406d4b00066083028d000244802808001e71f1ae480189ea5640218080531d021a0c800cbc2214000a4a2a880024080129700138080146f239800400800f4f00b3b8801e08002ef0140f480620806053008c78828008016e500d36880b4202bf000de08010930039848012035430006c0804cf100538880320830f8f0005e4803c08000c701342c80106857940270080195b1ec96c80b60801e49001090806c724cb8006008003e5003de8805e08267490005f480025191180054218b7000220801db3007e24808c0e8d9c012c085f8b7000074806aad9c2800300800cb33497b88050028d780042,
  0xd2674800300800f31041828802801b8b8001e0809d5b002c7c81a46beb9c030e1479b80072080ae2b00014c80060800f950010b880480804adb0263a880340800a9f02d360801a183a1c00b20330d8004a5e1e1c00120a0370023a0802275002d64816c01d4e4002c08313690005448036b7a400000a09885c001e07e75000840a08d8001e059ba400262748a00046083f07100006c801e0519a800300800bf5529068802a27f48c00b605aba80012080040f080048100f2b500420915b000343ab3a8003e0801d7d01f55c827c0800a97295a5c86fa08004453006c0801e5471dc001408013570011ec8006080569b0174d080040802fe70012a8801208002cf04692c800671a9d8001a080246b0967f4801008004ff266de480140856b1b000154800a0800aed017fe88026080af0900018480340bae640030170634002a08001c109bbe08002,
  0x800161052884803608070f9000d0880b008228c7000158802408012b901a6f0809004cff001ae0a0df9500000c80ae0a0a5800740800a8b137ed084061abd4c0020083d4c004608017cb002aa880180800125060768805a0800c9d00438c815c080016f3bb074805608010c92964d080244176680006080120d001edc800406f0fc004a08cb083000020802409d35d3000008807203319c001808003ad0777948012080038b0077608016080b0bf008244800208227690008f080f0081e1210002f080409d2f300150037290017a08053e902ea4c81a40629dc03d2039f30000208ed5c0012081e5bf001798802a74ff9c003c14d56c002a0800d810216f880400804d95007578810815d0c8001a0231ac004008002a100c30c80023ef480004008002950930008050080434f0009208006080013708001750d711500b41641ac000a2c863800e00800b51011ae8802e080d8e90002f48092,
  0x8fa99100004c802808027190111cc802c0805107035e4c804c354a14002c0817e33002894806608001d301ec5880306188d800ca08002950085d480aa620660001808000df04da1080b4080e95100384880040732000020080247d00104081f8649bd002e0887430006e08082f100224c827001f12400280808b93000a74804e0801c4f00085880120800065162a748044069b44005e08000d304680080023b8c640076084147f000270801e08005571556dc8012080051139e3108008b39ba0007c31c938005008108eb000958801208013ed0281a48040028b9c00ce3b8558019c080063d04bc90820008004490053f0813e0387bc006a080176307c44080425aa8cc004219ec18002a08007cf0045fc80260801b4100282880540800259007ff0800407d4480048083d50700007880300c6d3800240802ccb0030f0800608004e10088a480200e9b340042083562100026081ae,
  0xb60a8008aa52c5400461a5698000c080186715f0908054204dc800082b8128001e0801c5500188c800c082532b00031c807e53c0780034065100001e0e7cb4007408001af00a28c802808009e300179482f008007730027ec805e080db1d000b708284080d6ed001b68810611ae0401b8080067f0054ec8120087780700005c800472516c0078080738501c554800608044bf02c0b88038316a0800580800a8b1e45a88030081576d000ac88012465c9c0018080038b02652c8038088611d0000a480047af67c0062080080500a4388072056b3c006008294c700017c800a08001cd08003f1015ae1003e07c28c002e080184300091880c2894cdc000a080014b02bd70801408098fb0054e8826202da4402960803259000508806408000a30245d0803c08010930238088096086b771000144808a080450500130881324f134c020a08016130e2fe0800c08003ad02890880260801741004b148018,
  0x515980082076e2400e605cba800ca080c8e30050c480780802089000da4804a6fb2c0001e083319300025c8006176228003a084da4005c0800a9f1bfd0c800608794d100014080120800851007cf4804610143004a0080011904c87081ea0800c2f00723c800808000a306f284803a080357b001308800c0802cef0005a0802a0a865400320805cbf002368803008002a10064288004910bc000368913fc0020080659301b454811808002330c8eec82527a5d40000e0800119080015b03298d000a43a07000380821e5900022080180dbe50001e0800c774b74b480480808a5b00c90480967ffa080106080028701adcc808c0800d8119793c803a08005d131e2a080c00842f1700006080c80800907003a3081f6071934026012ebc4001ec9d3880024080155f072760802a080122b00e86c803c044e94000a02c4c0003c08059b300cfa8802c05a01000046247c80020,
  0x800985003544800a02b8300102100a64002608000c502774080be05706c04b008cd0c037a0850f5d000050802a08f3001000034804ebbe400000c0a378ad00000880700aa7780018080004f08001bb10e5890002080003506764c80120f79f000be08000c5014bec801a0829c9f000100800a1083fc003279a0a80010083a31b000438800c0813333000150803008001cf3714f0808608106390023548088080036d02c934800208032a70150b080160800b6f007434801254a080005a082cc51000204804208013df05f2388014080044f003b2080184099f0004814fce00058033510000603ee7400a202a8a000c2a64b64043c089f6c500002481c864ee1c01fe0801f5104e70880140e40d0001808000fb50d88080040c9b8800f00811f510002288002d9265c001208afad10000b08042080101f0069048004080fc370001ec80f02a0b9400081e7c9c0066,
  0x1b2134003008008f90141d48076092bf80078080e575000258818e14845400520800d2d001ab8809ebe40cc01ae080c473000180803c0809b770001f880a40800233028340810e08006790023fc81b60801607000ed8800c076d200016082b85500009c8026080233308576880340800f4f0a40408038bb9270000406d428002408000c109a380800c0826e370003788020080107302220880180801d3f01d048801608011d70026348012080047f053e3880421902fc00cc080220f0613a4802c0841e630001e48010164d3c000608086d7001188806809da9800721741b404d808007d3002334802a0801dc5013b30805a17e9ec004e0805219001b00800810aef000225e6734007e125d900140080063d060e508066080103f038bb48066080021d009788800a5f6f34005a16a91000f80800a8500e120802883ebf000381246a000060800e2f08c0cc805808009590066548020,
  0x4eae8010220e48401720792f00032080071301093480a20c90b8005e080089b4812fc809004a424003616d7c0000609a11c0054080025900b19c803208018671e3608803a240c8400440801fd3000734801608059750016808044080548f00036884240801f99000e7080f02c6c100246026afc0002a1a5c0001e08207df00016c8070080244d01c08c801a0878bcb00005080ac796578002008022730102f8801c033de00038080025f009730807e080013d0192c4801c093485100000c8050084d33b0000ac8078080e995000bfc801e083212f0002f08060080074f75d57080ca080a53b000474800e2fa8c0007c01c9680006080997d0002c4800e08003b9071e6080367706ec00be04c218014a0a53fcf00000c8188082021b0009d4815a3328e0017c019d9800400808c17001098801a1f6724000a4174e0000c3aafb8003208229c90007848048,
  0x4358c001808102ad000b44803008000ef080010f024a55004652bc000030080366b0361e0804a080433300e75c80160830cc1000060800846c3d0006a9ff03c0002082ae5d000118801208007d35bcd5c800a080634f0005408014080146b006d58806a0801ec700a314805a061410001a0800653024f0480c60e9dd000cc089a9f9000038801c08000d3080016f01d881000c021918003c3a125000567db6ac00220801ebb04cb00805c246f28011408000df016b2080a0a2b5200096080014b0390e480a23fc990013e080151f1f8894804440cb04007808006a1225fa480360852b41000130820e0444b4002408031f7000d8c808c088ed2100011c817808c42402f0021334000a0acbf0000c08027d1030af880680805df1002c18803c5a49300034471a080066ab207c00260800f314fd030808a11884c00a20800cb5031e98802808003370063d8804a155fb4007e,
  0x81b37f000604805808104290006b4802a08002dd0d07a08002a38fac00de0805d47002f60801008000b577ad80809008004bd0c20a080080874d11000130800cd808a800040b2830000c080046945067881a402d690000802cd4000240431c802f20806079005124837e5ca3a8021e081312900057480a002c4b4002c6df80400040a9936f00000c80320ac8bad000008802811f9e8004408049e5005780801233245c00280800685038bd4806008005273b943c80f00804453000534801a08000b577279880120cf95c002a0801c4b001540801c0800c950038e8802cc615700094080006b08002690c1cc9002a0f8d240006082c1dd0002e880665000dc003071fa6c000e1a8a20002475ec1800480801d530073788048080127330b4f8801e08021350098b4803c0802e9d0005548016163f9800f02935c80270089b6c500004884160808bdb0001b4809608004c1027a008072,
  0x8004094fcef08036724bcc001405a95c007c0803ee700564c821213e7c00016080adf300173484940802b99042dfc80a8080098505b61c801608004630cbfd0800208001e708002950189c5009c116df40004080930b0002c480305b677c006608000490999008012085014001a0b0ee800280807b8b005748801e5e866c003c08001d30167648032080e6150001c080d606e91c010a08049190029808172199a7c0126451e90000244a0bc0006080084102224080640800347005e3880180801c2d088c38808c080064d2f7ad0801e080078d0311fc80240800427033874801c0808ef700440480020d10b000040807bef00676880260800665055714801208014bd00f2a881740574d002320a9d340096080002908002bd059b8100e03f02c0001008406510004e0809c080017f68797880e6080239502fe54812c04667c002808002090506f48080ab286c00100800d8d004a7c803011ebcc0008,
  0x32b2c01c4066884020a470de800280801c13000d38804202e6bc00360810e770006a8804a0205ac001809c35c00a00803a4b00261c801e080070900da28801e0801ead090bc48014081afe9000a94804e0800b5110d1c880047ceb40004a080aabf006c648022080e629001e1880421057a400202716f400300808ac100177480100e763c00a86af70400266880a8003c08025f700ea10812a09bb82500000c82fa080031d302d48823a080103f02e37482a6023868004805f5c8001e8a3f5400500800c910073dc804e07f1000040080663b00dc80801a0806b9f0003f4802418c8cc00b40529c4000608002b3005f50800409aab8001a080008904bcbc800c0482d4001e3fd00000f008007bb00cbe0801e08023a709e0e4800a0800257017010801e080062f01302c8116655ce800580800a1301e6a88074080004903bb30815008001c908003d7023d7100a0,
  0x80193103b0bc8246907fb800703574c80002067a6c003a08000e9114cf08048121f2000180688b0005418acf8000c0808f230003f080620907e8d00001c8028082d04000801ca0c0058080128f14e6a4802a08001330173b8803c0800071080011b0d1971002690f7e400700803fdd000d5c804807c7ac002036bffc0028080002f08001850af47d00065dc9d8000c05be600024021f18003608007130d9194805c6a2b14009608004493bcb788148515958019209046e900002480120874e3100009080060801d2101c1f4805408005db0697a480921ca8e8004808058ff0005c8804e080b7cb00047c800408053ab000e6483b40ed60c00620803cdf00ba988004080dcb7001a708092080130700485c800605f080006a131b2c00263eb3a000546ad158003c08024a1006ec0803c08079af000ab8802a0802bcd05a28c8012080048b049810804e0808540028,
  0xadeb38013808006fd006248804606471c0090059f1c005467ab8c0054c13d7c009e080134f01d1508022502254000e0827abd0000b080284fe600000e988e34000a0800599080075100345100620a9ed4032408024790d6e1c82400b901400b808109930019d4808a3789c0006c080045d8bc60880301ebb98000c080017b08003e5013651000c2084b80020080217d0101d8805e0802ea502e104804208f5713000018803cd6d5e0006c08033a30004c880140a36a000301c39000082651c24000c4da114002427b664003c080003508001b11d7ffd000608024430006a8809097dd1800060804f67000b94801ea976100018080193301b7808018080020b080051500d4110006098ea3500000c80ae0842aeb000318805cc2bf9000220899a0100006c80d4c057ec000a2791b000f8080a29b000ec0802a08091ed00f334808a050ea802b2080556f00036482d0,
  0x80e4710044dc81dc0eb38400ac080006b0aefe4815c11360401d608003c700660880fc08006bb011f908384171d880082056cf4006229d1a0003408007730559c8802408077b90084f080066a821c004208000c1b7ba60801408004ff25bfe88058094d44f000018800e0351dc004208e2e800280800ac1025d888092080359b02cedc805e5f3e98002c2177200204,
]

theorem S0 : RSFrame.seg 52065243000000 52065243997810 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410504104400011105101154015151410004544510144501551450004115500554100155144405554550014455104104414040111104155014514114505405054414511411400544151514514145114111555515514514454145104014014514454015545514504505504554154515115501444114555554504514514511514504515054555145114555554515145514415554555155510544544555554515155014545555555155555144155515114545515155551555514554545515455155154555515545555555554114541554555545555005554115155555555154155154415515154515515555554455545555115455515545544504554555514555155455514555515115555554154555515155155555155555505555555104555554555555555555115455555515515515555555555515555555555515515515554555555545515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065242991808 0x0 D0 7568 = true := by decide +kernel

theorem F : RSFrame.finOK 52065243000000 52065244000000 52065243997810 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410504104400011105101154015151410004544510144501551450004115500554100155144405554550014455104104414040111104155014514114505405054414511411400544151514514145114111555515514514454145104014014514454015545514504505504554154515115501444114555554504514514511514504515054555145114555554515145514415554555155510544544555554515155014545555555155555144155515114545515155551555514554545515455155154555515545555555554114541554555545555005554115155555555154155154415515154515515555554455545555115455515545544504554555514555155455514555515115555554154555515155155555155555505555555104555554555555555555115455555515515515555555555515555555555515515515554555555545515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065243 * 1000000 ≤ n → n < 52065244 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065243000000 52065242991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065243 <= b) (hhi : b < 52065244) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065243 52065244 RSData.cov b hb hlo hhi
