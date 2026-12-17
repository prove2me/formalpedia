-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065355
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:59:39.349664+00:00
-- url     : https://prove2.me/submissions/9e73727a-d9d1-47aa-899f-92c3a5d31a7f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065355. Every even n in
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
  0x80305b00072480ba2e29e0004e02d1ac003008000c113ed54800a080922f0004b0803008576190001b0802c51e7e8011e0800407023664809808006d3044354801208004cd006fc880220800ceb06afec80600d8894001e055278003208000c70c11bc8066081125d0010b8802808008f90048a881ce070c14002601ac20002a0803aeb0008cc802ea5bf10009640b1ec000c081a17700038484860801fd30443a083c63e7dec00245c4414000e08009eb06fc1080300802ee701c270800a08150010001448026081ee770009108030080ff8b000110808e03735c00c009aca5b00000c8056068d8800429648c400300800c61592afc80060613480006064c24007c04aa540002084faa5000050800a2585dc002022c55c000c0844e1f0000a480a608005db4a611880aa04e30400180db73c0010080249b022254801808001b1009f6c80120800f6b04c9e09634,
  0x240210000eaf0d54000a08613310000608020080510b0037a080760807dd500462c806e08018c700162883360a321401ba02e4e800d2ceb11c000285cf9000540806c9701c6a8807008012d1001248807208009f50017dc802611d358007601a964003048c51c002c09a88bf00001c80120804a6b00037080a008035d5038c70800e244e34004c080c895000654808c08017410f5884842c080296f07badc8004080016f08001c902d20500260800e3524f518802a0834c99000704801c08021d7024c0c80b608009e3003260813c0800ab5068388806e0800fd3002e3c817210e138005a08040f900195c80200815f0b000c94802808002bd011ae4800c05d99c0024873024003285c42000040804aed028bd88020083401b00006880046e577000380809b2700f8e0802e0803f4100675c81880801d210109ac819c114c54015831ce2c014ea2081001be0321c400b8080008b08001eb0a7b750038,
  0x32b8c000e08062170032688024100008b02cb608034080031d014028802a0800bcf00258c81040c3b9c035805040c01dc095594007e08e0a8001e080060708006bb00411500285534940054578904002408001df00c594807808070ed004d1c80446d700c0006a15fd8000a080ba4100ab9c8038082e6250002bc805208008ef234030804e1a63640078081d8570004ec80fe037148012a2d009c006008010a500e2d480fe07fa680016083843100005480f8080164f014b9c812a080005303c7f8818680e74c0246324990018808008f50d046080220804f3f0072cc80020801ebb11118880180968080072062eb4003c101efc00100803c29054f8480303653ac00c002651400740843e37000244800a08003b9080061100429100360803e2301797c803809b7b0d0000148072028cf0000ad6ece400f8086f93500010c81f00801241000f5480b00800c0b05d26c80be,
  0x3a8a08002a5e11fc00140801ad7001fe48004607a640042081b40003c052f38000808000df0280b8801c0800035080035f09d801001808ac039000030800818e24000646abc180074036eb000640955c0b000018807801b9d8035608010790024ac804e08013670081108066151eec000678bf78004c20ffa00026043bec005216b81000080800599025d60804c080a0db000408808608046270093a480be0800a67044280801e08d714002a0802e330225f081e0080024b017f1082ae1c0c3c000c0835a3b00005c8024081c5490005748018082eafb0008bc807e08020ff00e6f8800a19892400200808675007fe480ac0801bc5001adc8032171c3800300664b800be5a5c1c00e027a474005e080023b0070e080680405d0005a029b64002808033b90060b4802a080116f154428804e02792401c207e07801a0080521f008398800a,
  0x80020b01ff548096080002b080018d730d21006c0f6c28007c080019903a1d08026080037102b82c802202688000ce0801223005dac80947a6d24048e08013d900c860807c08002830f9a688002080004708001c1044df500126fe38000840800c2f085d68800a0804d29004a4c804e0849a80084100001d989f4080365ff4cc001e08a20050000188038034dc800760809283008bbc800213a85800528f9154005a08005f3003060804e08b0d4f00003c804a1b6a90005e1970ac006008016af164d3c80060632b8010840e648004208011a50022ec8014088a523000064804e080d8a10009708006137b3c00120807079002020802e0800b11c546cc803e08020ef000de88028b25a9800e00ecc18007c453b40005c100008927b9d881fe080075700de4480040804511024d44852406034c004e080ae13000920805a08008054f3da480722411780028a39578006c08009f511fb20800c,
  0x80021d028028804631356c012208000e504c97885be0865f2f000064800a9914e800bc57bb00000a06d29c00200a18b93000014810c0800b8900147c803201a9b0002a080003b0800059071fd500d224795800280800ef95089f880364a93c4001808001253670d48024080062b00ff9c80060b1738000c13a8e0005605aee4002a08003cb6dfa60800408057a9002718802c0820d250000808006472e64007209563000f40965e8001e0526bc00120804679006798803012217800ea67aed400f203e6f000a829f32005826587e4015608022210036708024080043f3a3018802808029870014288018080121f085968803008000c10d0c38806601cd1c003c02c46c006008086c30007448002214000002ac9ed94000a080074b077d788018382158002a932d6c002a080064100fcc0802a080e8e100018c80a8080fb930001748008,
  0x7b97d4015c291b64001208000e50800119114db10020b2af90000c08009230043e8804262bc7c00120a74b00018080033d005660801ea0b6d4002808054eb022ee4802a0ea840000e082c5670000ec800c08006175ca0bc8018ac645c003c0c21ab9000004801c764bec004e08001e7131cd080080803cc702aa00804c0786a8006c2b3710035a2a3bf400b608459c10002b0849e25b734011808034af001a348038080095901b274801e080022316ce98805a080119b00b66c803408001e71f1c94800c080991700183c80060800a930090d8802c0800e5d01c940801246e2ec00163dccb0000683663400021965a000100800607202d4080361e5e2c00067ad2b80054080326b00cde0800208024d90aaee48004080189b09b3c4800e74b7f8004208007370b675c80423084b0002e0801549011f94800e7e3ce800b201bfcc006e0801ad5000ce88030,
  0x800089048eb8801e100006ba569b480322d5bb8009408000170800043336f0141a00800ae7001fc0821c080125f003da882e80802d07005468800ac3642c002ac44eb0001e08015371db2e4802608f38d5000038807008000350502f880900bd6a80008080187d0009b8803a08046090098948002080006708000fb804ec100100674a00002036b14000a0801d99001c98807a0802a7302203c804e080251900a61880a00207d800b4080f6350000f080121d1e040048027eac0048027804007ed461f0000c0800de700322880367a4384001408065a5006fdc8046080451300a0f880081770f8001c08006795156d0801808016eb00192080ae0804e2b001e54802a0804603000a508048062e20005010c30001d4080079d8be86883c408094b500273080540800779015cd8800e3a1824000a4903f8003c036480004208007ed015ec4801e080011b080017f049bc100180f81f0006008028610161d08312,
  0x801f0f004bcc801408003473ebc6c831c0835bf30001ec805408000c708001f7016f750060080092f36051c8008081136b0008bc8024080122b001e94800c08021850015a4801e08046c902ef90803001ab10005422b328000a5535e4004208007e10459f0806017db100018102360002c1b37b8013808044ad00e1688144bcd430003603a5a4005836dcec00327bc5f0003a080049d0311ac806008008e101cefc801a0eb6b8002866c5880030080014b080017504d17900741e97100442080017b08001d3101dfd00380802629004a248130163df401860a7af0007204fa1c004a93f8080042037094000a0802a890034e08048081f3fd000870803e0801a1102a6a480c0329fbc003a080078b0028e081d6080ee8100074c806a080374500246081b20803cd101e314806c0805d550003d48004080260f00a25480540a89b400020f1bd0006621c25c006408000fb091b0c808a,
  0x7eecb4005408021b50125bc808408005111cf0ac80340803ebf017c4c8066051990006235746c006414a5ac0102080234507b2a080aa9c2a3404b4080064100270c830602b8d8001e08327e30000e4800e3c00800058029a900014080b40b001478803609a834003c375f34006c08c06dd00001c807e531b30003c03963800063a669c004608101ed000120801208047290010bc8014a7ede40028081d4a30000e4800c08000ad01611c804abeca380018bf639800ee0804b2501ca3482ac01d82c001401b5cc00064de400000c0a5816f000008802a082e5c002e103d5801fe080397d003a5c8372072e880026080e5850008d4804808005ab00419c80060820a4d0000b08066080038f08004090082b50018038bfc00047b0bac00020800d030363f8801c080050b00d83080180807c69007200803ed7539c003608000a308004450325e900fa,
  0x5084cc00100805fa100057c80140bf18c0028643824007e5e714800260c1fa4f000004803008001fd01895c800c0217ac00060bff380304080055700f780817a030b7c0284080a4ad001984804e0801b5900bb58802a12c2d4000c01a7dc002408c66370000148016028b78001410c0a000101440c000320852bc009a08006550089288006080265305ab1c80420d48f800440801fd302dbf0802e03621c003808000df080028701946d00b20adbe0001acbf2e4000408001cf04cf8c815c0802a97005d8482a2082687f000e6882f408005b30265c0815c080099b0180c88060080a11b001fa880820811bc300015c8018080c8290009e480320a033b7000010800a5a896400720829611000e2880486f76f8004208009e33235d481940811c4001c080109d0e58b480022e844000420fe68c0012020bd800041a3850003c5ee9180002,
  0x8068590003688094080016108e710824e06b4a4005e080013904bc48802c08119ad0001a08430080008304290080c2310cdc0054080912700194c804608001cd2794388060080089fd719a8802615c8bc0006080067900743080060809c2300025c800a0803c4f0090f0803008001510361b0804e086cf4004a03bf800064d682e800380807e430003e88078074338000c08004c1ce7bc080160816fc90001bc804ecf4848001a08068b100629c804208299950001c0800a01b4740012080199903421880f812d388004e07a89c002434981c00a8972efc004808001070c44ec800a08033cb002dc0808c01a6380022080107b002e14803289c50000dc02797800ba0802d0700129c80061a2cc800620801e0700c8bc8028050dcc003c08039010509ac819208000133baa3881bc080044900f8a08026cef03c000602f9a8001e4b90d4001e0800f7f2034708072,
  0x80286700b8f4800a080039708004270043c90038080007f3a806880840824a5b00044080165fd3b4000e08014bd004c788070080269f0180d8802c808e400010080580d024ea081940832be70005d8837e3d993401a440ea64007e08001c900e318800a0800611010c748030080067fa65e0480120831f370001e0806c080dbc70057d8804a0dd01400285fb80c0042080044520e3208020a54f60002808681bb0000f0812c10000116accc880480822b470004f8802a0803ad500048c805a058da00092314084006408010f3006c848054022ddc0014080033d17065c81aa080dd690075d080a808001f3019c00816c1ceb880008080024baa3ae880160800e7d0158f4802a0803835027cd880740460f00022080004313f32c80860800fd901ee20802e0800e5d035c04801a0805f57005230800c08040df010678804c085600f000120802c080227f00c2988208086f6d9000138802408002d76b6a308014080067f1a762880041af1c00104,
  0x1da240044022a5c003c0a77f4000c17a8a4002a0802383000f88811e0763ec00d204930800b008049e100fae8801008143c3000168800c0805c77003870801a01d3a4002a08116b90031d8801c51ce70000c02893800869fc724009c080a2d700cd64801807711c00603ba66401540800445a881e480b4a461cc01ce0800cb305a5e8802abbf17c00720800ce5132420829a0d24140008080427d015e44806a05e9f801c208055f3000d1480ea08c033d0000908074080402104fe688016080001f50508c80120803259088de8803e0809bcf004f24800c09b77c001008001b7131b8c804a08003e50104b0804e1e6e8c00540801633311c7480d202a9880006094034002209b868001a0800de7012034800421327c0038780794004e0a3f1000900807d75004af08058080244d0014a080140812491000de881020816c7b00020c8114,
  0x810d890001888042081cbdf0000948024205d54001eac6cc00028080048b08f0d0804e0800e270b7eac807e01b5280048045ee801380800bb7178098808a080017f869ebc86240800737155bd4801a0b198800180801b9102e948804205d76c0010080040706bf4c800820d91c0088081495d00057c802008470b100006480340808ba90001ec80020521c80022080d76b0018b480144bb5e4002a06263800160817acd0000e480207e7a9c00300812a85001b6480240800b5707d804802a080303b00118080362b318400ba08000b3167ce0801e080139306c21480400800409017c9481d40803775017f64804403b0ec005822058400740873d8700007481d206727800180838525000318800608000ad02961c80260803c17001c30805a40e8740024cf4274003a08085fd004980843408025b1004028814e028d7c001e080b327001140800208832c700001c80ba08016250150b8800a,
  0x19d20000a44325c0086404d80002e08003b94edf2c801e0921a8008c080044f0cb2f0803a20c064002ad2fe88005a02b14c0014093b3670000148184442c5c00363627d8001e0201b4006010ac4c00540800161068b44802608007c903e87880300801e4f000838806a69defc01e80364cc020e06db48000c0800cfb1ae050804a027dfc002e08042f1006ea081520b7c48900000480660b8010001e0a35ac00280302dc005a6e2530007a0806b0f0005448012080007f0800125159399003a59c9ac0006084c1fb000048800e64762c0048ca0544001270e66800fa78261c00fc082d09d0001a484e2080290305b3d8810c08008510315c0800632958c00440800409008cec80301eb464001e080099b34ea90800c223fd8000c08006230454a080760802291059904801201c2f001880800c07001640803c,
  0x8006fdd36a4080180800ab5001830800812e300002a8c2874006a05a3d8000c027240002001e68000482240b0005e141b6400062b07e8000e5e5f04004208bb595000038809a08002651cf7f481101168f40022080031db1cb708024080016708006a10108d900f80800eb100875880903e6a0804f8085387f0000e8803a02211c000608003df30b7a8811001a6a8002203153c018e080448f00f568801e07d23c00b219ac5800021a07ec006a8c403000240633480008023318002a081a4650006d48054045f940172064c380036080d6310013bc80080800355658f9c80180842e17000044805e85afd0000c0809580020057fe8004e0800f6b0d41ac8072080096b0d472881a808009770070c8801e08034a500894c80905619e4017c081d15b000224807e268c58033002f18800e41dec1000a8,
  0x80159b00a93880f0080a805001248802a08005030032f4802015efec001e141448000a08a294001a2afa300066081ac990010348052031b60004a02ed2c00fc0a2f1c018a0800d217c818080ae040284001406995c05a027023c0034080006756b47c808412d35c00080946a3700001480584eb1240018247cd4003e467ea0003a08005cb003b9480b40807591000504800c122664001e0800dc901173080322f4c8c0072d9d6980022080012510e234803008023a708e47c800e32ba08003c08082c700035080420804eb5008e1c8126036220004c06b5f8004e08053b90073bc80060800641031c20805a3a1e7400540801b250b05ec80383e839c001036720c0054d0dcc4075808011fb00502480360800cf103505080340800611054d088018039b880012266004007408000f101678480222f1a680024,
  0x8004bd4d9640805a080235106dee480ae08c36fd000030809808010390e0780809408000a71ca478803292a88c00420c89f0002e080023b0414b4801a080fbc50031608174080759d00029880ca8d6e64000801c684002a1c6f00003a0800161080046301065d003c4cbccc008abde70002280800e9b001710806209cbbc016608029a1038ee0828401efe8000cb15600002808012b905739080c8081d00300062081d20d0584002a09ddb8005c0801445000c1080721998c4002208083b10002e8809e08002dd007ae4800a0807fed002058804a1d67dc000a080187f01ce90800e039d5400340800eed6a296c8062082b4b90006f880d6bc3c7c01329e20f802360800e1701fa5c816e28b6d0008208024d900128480c80804d5900c5bc803c03b63c003451c59401e041258400260801619005b908066a1d96400063800d8003c1fd5a000ac,
  0x80020b03b25080ec080179f0024b8804661bffc003e0802e9700443080ca86180402f406d3bc03ba0804409000420801a20bc6401064aa1200024029238001a080078b1690648010080766300954c807208000f1196320802402afa80026186734002a08003a10fb2e88030268b88000c08008f50571c08070086b8f7000120807808d02650000308002080a7570030ec8004080c1c30024b480020800683017b6080300800eed002780806a080521b00054c8162080e0b90001c8804a13a5b400120800301015b3080300803dab0011b080240801069371c3880060800a8bbcbf4c81180800de5190a64805c58a2c400062fd4a8002462704000a00800049435600803613a094009608005cf20ca488278080d973004178803039c248001603dcd4002a08329990000d88092080363b00407c801e683a280090080d8370013588042080010f42415c81500807b77012b448024040a240076,
  0x8075d90079808024056268006001c728004e097d34008408002090800223086f4d009e0800095033f08801008014cb00865880c20801d3f07094c80360804efb018f5880100deac80006080388f01104c8024080042501c32c806c0f5f9400fc08004e111ced4801e096d980020037178003a01b24c005a0803ea1004ce08002054d4c001008006ad030954801e080038f022bc08048080024186b41080a4c84668003a08009a3001c2c805604b388005208022db01b42c8072a34f40001802943000b608000bf080015d019ce502f85a6dec023008017e1002ddc83820800eef196bf0800e0caafc00760ef80800329d1804009a230610001802c400001a0802ccf000d3c80067100c0000c81bcd800602b8e680004025f20003e0811cdb00043c807c71d5dc0074080063d0215a4808208125d7001080809c0800c91001f68805c032e300070,
  0x8001c9031600803c09d558000409a98000388295100022080089f00f35480740f247c001808750c01b60801ca30007b880240800a61061400800a4ea9d4000606fd20003c08d949b00004880380adf48001e0803ad5022e34805a0801a93000a788004080001d30ba00800608009350610bc806e080083f0275d8803a0837f4500015c80b60892ec90000c8837e080040f256ef48280051c3c003801d4ac00048d65ac00180822111000c248006080022d08002f501f849000e080032b3f125c80040803127038ed4800808006170082dc80640801e6d001fa4805a080003b08bd58800e4ea72400360801f0f09be708004156318002a080031308005c9006fe5003008fb73700002481460827b110007e8805e080a0df0004bc816a0800c252a09f8814e0800dfd001bb480b408001eb3048cc80064d84e8004a0c3944007e04ffb802e8080130d41402881b00803229013a38803008038dd012838806008016f90239688004,
  0x872fbc02be67d0c804020358dc002e0802a01002a78801208009890203f480143b0464003a077e9800260800409125c2c802a02e018007608071c900dbb4804208020ed000828806e080373f02275c800a08021350009788014080045d69fd308010081b5570000f0801e164a54002a0804801021f00806c08002ef0130388036080443b007dac801e08024f7012780806008009eb391d40802c15d258000404d82000b00800371103700801e04133c003608c88801060800971639e9480f0080251901287c804a8485d801c2113e3c023e56f3e80294050a90007e2325cc00546730d40038080338300a21480300802b99002d74804605a8d000140ad88800520801697041004802608002ab00adc8801603e55c00600808867001194808008020e3000a8480060992acf000020807c24ff480002080122901eadc80940a33d0d00000c80062586f00038,
  0x8012cd0016e0809008008bd1d76c080021aca8c00460821b9f0007b08008069da0001008001a504cc80805a0803707000414801808007c900513c803c0801a2310f2e4800608023630040688090080570b000e5880200800161016bb8806c08db869000020801608000b3080026907ae5d0072080059900303080542ad248042203111400160800509017bf8807e08011814c3d3480843256a401861b75d80168080015b0b1cd8800c4ec84000384c5ad0005a080bb2d00016480520820e79000078808a08138ef0000fc80380800e57001864803008e4bc00661ec1d8001c0805d3100693080f003759000140800cf13e1998802808086e90018188002080ba610079e480220803347000d5080020800f31003c14801c080d94300093c8036417858008008256bd0005c8802a0810df50006bc801e0800db7058558802e080022d0069e4801e0a75e000500800c5f8cf800810808000b308000c705fc91003a24a89c00200807a7d0003bc80e4,
  0x80f4c3000de0806c081c26d000348803e051ee40052080015d080037704a749014a01a49c00920a5eb0001c39715800020754cc002a0b8fa0000c080efc5000148804e8f1bbc00480800059066f1480040800b996ec70c807e095f28004401b8b00010450930000208007bb04287480182bb54400c6023d100246093e240148052074016e08026b3004a5881104d76280052080f69700110480565cc6f800163d2b4c001233490800420817ff900009c80080801d690c1d8c8012080161b002080806c0800dd500153883ba080bcab00166480160800565039d38801802a138002408167050011108030080298f097530800808000d3578d208012080203300d31c8010023cdc00600800e5903959482782087cc0012080293f0866c8805a0835a010000dc801e1adad8032409bdb0002e080044501e7448020080803f005c8c804e080947b011828801c,
  0x804e530008ac80200801bc5006e5c8076080006108000a3437da9009e4864cc00401b906c0002cfa178000408003df007050802005aeb000460803e81022c2c805408009f500174c80542e3e6c0002080013762ec10800a08000c508007d301c5850090080062f03135c806c080275300536481500810c4b0004d48072080028d7fb900871c0c8d38002a080016124ef5c801c0803a790014ac809608039bb003990802a082790b000bdc803c034b9c004408002a5314eb4803a2b7d480012592314005608007e138967880788f9f48003c08008f9040c30802217c25c0014080401b001eac801e0800a7503dc788054a04e400042100004fbb0ffc8034059cf40018080065b1ab1f4806c02a294004e08001e7472c508008070ea000220800d55001aac80e4509a2402ba26cb60053e17910c001e08023ef01bcd880306612a8001e1f05fc000c08c6f5900003c800e08004a90e5dc8801c,
  0x8033f102c3bc801e84b228000c08019b523b33080060803ba70004fc80340824d7b0000b4800e080006d080040f045f41002808e230001e080eab3002cac809e080246b006c388024080064924ef3080420836479000344805a2a2368002e084ec4700003c80c6080074f001fb0803e180000ba1791c801604ab380048080157d03efe880266e5f0c00120557f8002208052c900125480062e6e18000e63d0cc0018080bedb00365c801e08001a508001e7010f71003c9a0138000601a9a400066ec08000460800a672682fc806808003b324fd0c8006080016113d828833c0800d21032c20806a08041cb000cb4868010f384000a066bb80060080015b120018800608001f708e83c8032080107b00d5e880342d3ae0000208046c90008b4802e08006cdca0bc080300801981050a60801e080051b43b33c802c0800f4f010834800a843468002a08007553e17d480080800abd00655c803008018850106e4801e06b878000a,
  0x800a5700613c80280991a1f00000c80062117b8007201bec400620800277006a00802418a958000a0804159000bac80180959ed100000c80a8472df400f8d1b24c003c0802d43087ee4803c080035522030c82ee0803c0d025ad8820803205800680819cd3001d98807809f2dc10000088082023ff4006603ab1801020800e2f0038dc8042080010d33f840806608003f107e7d481ce08024d9012e288014080107300bb10801c643bd800200801ff3063748801e0800bb90031ac800608004a926edb0801808027b9024d4080120b804c00120804193032ae8801008004cd0042a88090124cc8000e0800167415214800a37d11800260804dfb00256c800c53873c001208001070d0e808046080090500d3a480b6086618d00003880ee53b434004808000b508000fb018b7d02ea08429800f43ebaa0036c08007372e4b0880320349dc001805eb5c002a0800029063020805a8f6ecc0024,
  0x8005b300c4e0806e08006cd117bb480460560b8008008008530052788072080c91700787c802a080160f02ff008064ab0918003215fca40090019f54009602e3b8040c080009508002770954f1002c0800c2f0068c880ac080021d007bc0802a08022a311040c8008090bc250000148052073908008c0898e01000020808e080360500609c815802951c002a0dd680005447456800422d7d8c0004080143b008844800e523d50003c0800599002938808e0808b5d0012fc8036080025908007ed0096310078080062b0129c0804202ccf4005a03c9d8001223f46c003e2130b8001674c90402ee02a3600008204310041a08133c70000dc80460374100104959e580016042ffc00b6634a5000e4586c58000a08013f9180dec8050625694001c693084000208021c70012f8801666357c00a84d616c002008001c900943c803c,
  0x8011d1137b8c8072080735b009258812c7ef9300068080008908003290282a100a202bbdc0018cb549c008e08007451f95f0804e6cb1cc007808027c109393c802a53c370006c75ef28001a11a2e4008a086f90003002ae9000160800ec30cbf0480080a70bc00b402f2c40018a1086c00060801115001db0803641dc940042090a6000524d86bc00020800805098588815a083d445000384818e0800071020d6881b00803ebd00d778800c083aea90000b080d808000b302b400800a02b4ac000c08009a90c0c9c80da3e13a002c2081c4dd001c74809005be6c001e0808ce3000240801a086f0670000ac80120ae690f00000880a8985c8800181bf218001c0809751002070803c080044f074bc881ac08642000540800773080078b002099000403cab0006e3c48dc00b808001f7086e2c800c0fad6400a80807c3100c1a48132080b11900217880fc,
  0x1b12c02de80ef40006c2f94c8000a080af13001dc4803c08014b12c865c802608056830091d080461868f40048080037702484c81940859deb0000ec802408001e7212adc8064080b80f00021c80080907c4004004b9cc0044a5ac1c01988c82ec000a08030b9009360807808036110008d080a20a4b8c003c07112400d40813f3f003904800a08004d500b5c88026039f1c00220801279006f788114080f1a50003c081ec0801c4b000dc881be085abd500029c81a80ec604011a080051100364880260800c610ea11c80461a7870000208005e70f21c480120d8c88002a08001cd140d94803c080250701daac80300800b89213c8c80940800061148c8c80081624b40088080010d08001670254dd024e0826bc10000b88058032ef8002608002511c8374804e0801d4b0d0540801608001cf015aa4803608020650023b88054c7278002f07639a000700800883195cc0800801bcb00022,
  0x801f5100171c80380c822400360800097019da8804c080017f00d530802608005ad076454800a080011b1973d080021f0e5c000608001370800313045921003608008ad0026448088082db230001a4808c0310c400280800059080009d1c479d001e0800611006900814c08100790028b88016a340c4001a08006fd3f1e988040080004f08000e5081be90126174ad400920800f0709eca8808208078e500d7c481e62136a80168438bb8002c0801d41070d20801c03cbe8040e080095f1eb964814c08005f303667480300315ec001e080011500d22880340803d0d050c10800808000c513a7e0804e08182c900074c8010080092f01a97c80260800d790044f8808ab815dc00540c92cc000a0806b2d004c0880180803cb502e0988006080025900d464803232e298000a31809c001a080015b0ed9e0801c08000295829188020080042d3e6ae8803a0800a5700410480240800d2b0027b480e0a97744001808011a700d10c81748eccc4016c,
  0xba4a800e201cb9c000c2feac40138080b57300417c80500803ab700462480cc345a3c0048320fb400d008000b5080013703b82d004a08003fb0b2100803408ccb7500004880140bdc70000a07206c003c080c905000144808a50a6f0008a0800be10c941480aa671b78020a081d06b00009481c209e15610000108372083313300065c803c4631a400040804177000d7480060e16600018419070002c069808003408002e30192f0801a08002dd02cd1c807c7ff02c0042071ac000a8080793f00327080240a4d78003c08008bd002010801a0813a6900067c800a08023f900070880540800eb9066fc08072080011546c764800c08add1700003c805a08054130004b0805a0801e9504b0b480c608042530007b08074078ba8007c08003d108004ff00c8d1002008025b10b6ad0817208005f3003b4c802c08fbdc001c0804ac502ca0c806251e348029408018d9001c7085202281500006,
  0x80700f01155080180661e000d806933000c8092752f00002080ac080097126c118809608000e50ad37c80980810b9b00016c80340803161027444805a02397001080800a6f04e6c0814609166c00d801ba94010c097224006e0813cbb0000d080180a67e0025608032090082148048081261900045c8002227d20005a3d786c00460838e0003c0809815000eb88044080060708006df0033a1005808048f7000e1080c036a8900282131a54004a63ae5802bc0602a000720800f4d01eb4c8080080009523887c80361be7b00024099cc80004145680000819151000ac08237830005e8801e080a3c7003f9c806c0808f5300432c800208002cf00ee008018080004905521080060800bc300416c804e030508004c073470009c13add8004267a28c00a408006470178dc80e4b037d40096587e48001c080093508106080e04eb1e0012c,
  0x1fb60002661a1ac006c0b590c0066080433904db70806608053470113ec803408061c9005f4c80a8080021d08009590079d5001e0804165037bf0807844ab40001a08000c5021e248018080085f98073480a00817ef900048c80a20803b5f0175f8801a08043bd02c72c81660800407014e6880320800a8100de0483a210f3d000161335e40012439ce0000e19c0dc012008f9cc500001480c006bf5c004cd2f624007e954db0003c20272801e60803e4100738c8008091dbc015421faa4001a0800065c93a408010da66a0003006a7400014040648005208027af001f2c80980e76ec017201cda0003e085e2cd00002c807e09170800ea78b2dc00ee251838020602fc9c00306e16a400ae024b50001c0800043080008b04acb90032625a0c004008019a300947480501883bc002e080032b26167880183218e800cc,
  0x642a80026082bd47000094807c34a694015e0dbb6801d2080188f11f604806815e4a40028161d6c002a08001611ccfb080240801aff0fb0b8801e0d97c40084081fc4f0001748014335ffc00c4c54c54013a0801a69010e4080340800f29001c3881226b5aa4003a080060d0250e0804808039af0003f0801e08006f70135fc801a080b50f0015e0809a3f44940056080129703f340800a106224006e0e51f0013007d9d0000e4cb60400ca0803a670021c080681582700006040204001c080644f00027c81140802a6502bb54834208000e3157e00800c080127123c148809e07d4dc006480f8bc003608006ad003df8807a08002770090ac801e8f3b8800300803ebf0519e880b2080033d005ba480808f779c000605c2180024030250001625b384004409afca1000014803c200000582c4848054088e0402862b48500138,
  0x8006fd0103b0802a02703c00120802267032b68802a290c0400320806f530005208010080025702bbc0810e06dbfc05903c370c000a040e90002002d8f0005804aa00005c08006df2d9e78804608001b108005d500a74d007208bff0300001880380800b9991b3e880181e5e1800dc0800827002b8080fc080027735b3f88002080062f005f0c80120800b29003f2080a203aa74001602b7700006080065506b01c80620b8a20009c0803e650075e880100800a63807ac88032254c8400486f0b14009408011a7016b84812024f2dc003e020350001c0415f8005408450ad00021080ec08015b52acf688060080587300126880f60803eff04c5f4803a08000971219088146080759100046c85107a0d640004080051100357c8014020be4000609029000042be0480012080922f000dec8006250b1800a229c28c005c08002932c585c801c0800047080085903f0fd001e,
  0x43d1c002a01ffe000fc080037700646880068a19bc00140816d53001384809a08000e908001c9139bc1026a14b19403243de4a40104080016708001df02603d001e3eae20000a08005930106ec8038073b7c00406ce424000e221cc000060975fc300002c80280f423c00f608000470c96a8806e08598c70000dc802854900c002008063d90003a4804eba905000b4080108526bee8803013d75800040800aed7d98e0819205ec14002408889c00680821bc500023c802e0800f250cb688800e70410400a00800a85421f74810a086a9f900002881180802231008ef882e4081eff10000a0801e03055c00c60800d8d00a9188048080022300bc98804608001c118fdbc810408450950002e481307b08ac0008680b54000c081d1bb0000ec800455e3cc006608000df7fa6e8800c08002098a74408032759c1c0024065dd4009a080169f001020808c0800ceb005788801c,
  0x3a776400300804c6700184c80160801a93003588806202182c00460ea0d8002c07834000c4972e5800ea076e54012809b0ca70000148048345f4c0042080028d0e6c0080100801145008e2080140f774800640455d0002408004938d010881220808143002314864e5289b800282707f800240806bef004bf0801208a9877000024806632f64000125fd65400181000043080004f0a58f5003c0800481021ce4800208006fb002bf080248f23e800640243600036080033d95d81c801a080033b0049c080289e38b000020800b93027c948028400884002603b0b000126663dc000a73f4b8004208058f900213c804201fd10005a080ab0700065480da3f0ec801083230d8003a02e02c002a0941b3b000030801269210c001e08003b9038c7080180ca7400042c07e84004a080f8c90006c880280800095044a188072,
  0x8000430c579c8032080069d00ea10810e080006d047824802a44a1400240acccc001bc080034787978880ee7c57a40012080051101936880185388780008a1b288001c0c57f0003e1ecf44006c08002f900df9480f00dd2640088080b60900072c803c038604006e080107901b86880f408001b1057c9083ba12e7e400ba057b5800241b4aa000140333c800100800b3f09f3a880841a79f0008408000e908001cd142e490008074dc8000c080010f5268a080283f6f90027c080221b0f0438804a0803a4b001594801208004b101e3e0801e08100b100103c80160809b8d004ab8800e45f5a400840e095c003608004c7037468806c14a850001608001d3331be484f477fd0400120801675000b68800c08001257af000805a0809073000b8c800a08006df28e2e8802408003a90048f0804a20a734000a080094f009eb880562bc8bc002208001cf53d9d88032,
  0x80793900165c80124df1480030080385700040882a83a26980036065aec00640800e75312354801a0297d0005a5e8a3c00720806aa301dd38802447a55000fad64154000c080042508007c30048e5008c09fa2bd0000148022080091d00f4f8818608309bf0004448074080046305e6dc82740864ce5000024808608006ad00d28080b2519b040008660f2c002e08e8447000030802c0584d8001616487400481dccc4000808001071fd27c804608001fd69e10080cc020568035608027a7003b548034080026b0966cc8014331364002a6e0798003c0808a6d008e60803c08003730800577008ca90082029c04001e080013d01b04880080800c91804148801208334270000ac8106080080f016c38813408019990ab100842a23c49c004402ade4002a080015b023e708018620c600022080144d0034a480240808353004b548024080016700c12c801e3befb0001209fb38900000c806c,
  0x8001670578648026048218007e1300dc007208050d5000a48800c080015d0800595010b8100220804d2901112480aa08063e901cbc88168605678009407bab0045c0467e8004abaea4c000a08036d10085508008080f11b001180801e0801537004f24801e691568005a08000df0800377019d85002a679f000030080083f5a5e6080340f7998006e0800419019ccc80060ec890006a01e2c40012080766f0005e8808c0800161327f40801207b12400280788ac000c080085f01337480ce59d428014208000fb08001851acf35005016cfc400280e9b74002a0800f0d12e19080025b2d34008808013810051cc803608000a30686d0802c0804d05006a5880b808009430033a88062051fa400b2106aa001280801c99007bb082682000005b7d5c0c194080336b006fc8801c0800be1006ba0805acb2b9c0042081285d003498805c080039705eb50806c080263f03105880707a65980066,
  0x8006650304988032221b4c00600801e71000e6c800c08002bd0264bc801e0804ce7001400801c039ac8006008483c100010881025c8134019a0a93700076080118d02879480020800c950068208058057b700030080009508001370ad1f1007e041f34017c080177b000b84809c08514f100008c80840800d870c65748238083ee870001a4824e01cb1000460800119024c84801e0800d1f1885f8801422006000120800ce30d493c807c06ecf4005c01fba4000408088a5002cdc80660800407cc79c88012036d74003e1890980064021cf000620226540010180000d4caf64801401f75400063d74080070090e28017a0874eb500003c831412119c00040f1e8400b43f2de4016e16755000ae08001610154a4803e021268003a019aac003e54f2f8008208001910229ec80740801a05013a9c805a0650180004083329f0000c0807e,
  0x7bbdd80014080402101756080220280a400200800b5d005cbc81980800e5700604483420800b15002038800c08f29f500001080760800ac1001c7480600802e9d00b81480740e4dac002844421c0060027114014408000c7298764800e0a27cf9000008800408000530507008012450eac005c08015290c705480a2080032b080045d0051a1002e06552c007806f9b400021db9f0001e0804459001c54801e085df8b000148801009001050000188048743628006808000b32a7f28810e0800067080010710f28d013c080017f08001df00f835000803125c001ebde61800160838ba50001a480c608052c701c50080420957e8b000024801a32e948000a100001708000bf20072500540800e9b00306c831a9a7c380064080164501a730825a0801241001c0c80b40fe074003409b6cd900000c801e341af0003c297ca8000c1abd40001e08265fd00006c8008080cad9001f3480480d5fc400221ae4a00054,
  0x2c759c04e6039cf8001c08008bf002940801808022750010b0805408000ad080010d01d9b9000c019d70000e0814a4f0001dc803a080007f08001eb08d9c100ce0bfb6401260800c2500162880a808abd80046cefd9c001226119800d208004eb0039b4800c0800c0b03cce480aa0800c89012368800407be40000e08038e3000e14802e08000f103223880380800ae7161c788016066b64001492c63c00820800d0311b80080200800397014fc08010a4c9a0004462e59800060802947000704811ebf1210003608052ab035ff480300212ac01b008003b9080040f004cd5009c080062b002f1c822e08689dd0000908126080208911e92c82e208002bd006900801847043000062ff3dc002621d7f80048082eb4300011880360522a400121e5b28001e088214100004c80c404263c00fe1beee8002a08102290008e4802408063c1004f4c802a1be048002a080009d02324c8046,
  0xbfd868004c01eff000da8077c4008808001cd022014801a5ebde8003408019a90019b08002080bcd5000d6c803006134c001c0804255009aec8062089431f0000d080060db10c001c152874013808d6e1700005480420800683022038805c26fd8000240812ec900326880720800443007c9481480938af900003c800c07992c00140818b990008bc800605483800880804e4f000a9881440801597001ce084380d84b000ea065d8400d4029ecc000a081f25b0004e080381263d000120804451002204802a02c3a8006c2ec9a0015a08004ff6d230c803208001910218988004c93f000014080b65f009e6880180800e710d40c8802a51211401200d77d4002a2703400004418c680054083e2c7000390805a05250c002608000490a39308028052bc000020c88dc0070d09fd4003843b05c007823da34015c,
  0x539940078080098502781c802c181bc400180ba1a53000004801e1e0428005408012bf06a43080880805c2f026b80803e082650f00097480340f6ffc0002aaf9180042b89c64001e08002952f8d48801c03222000c808156d7001b70800608017d5016a2c801c0871e3300006c806008152630000cc821817afdc04f6080078d80faf0803808001e7080027700b681003a03351c00200806f9b01160c803a0300a8002c092300000a080052900ad64804e301fb000086dec400018066e5000300800823062ed0801c03d21800ce083adc0072081cf0100036881ba0800287080055d00fa15000821dbac00060a76080006019e4c00ca08013d9000ee88048081a93f0000d8800602bb24001e08007bb001ef0808a29b86c000e4d8f40000c495ff80040027f18001808007cd625c98806e20454400c01fcedc041e086416900006082cc,
  0x89335000e45b1458011408082150003a0809005f44000300800d3d012160805208000e9047de48050080044f080d6480340800259080042700942d00060802947001f6880a808004e1735dc8800ea7f63c000a0800b6f09a698801e01bdec032c3bd80c03de0844c450000e8801c100011b066f60801208009490bf3c4803005568c0024080634300194480120f36f00008080c59f0019a0801c0800b89004488807e080586d016a4c801a08835c1000028803c0800017155cc08058080097125ed5080069c28d4001e032268000e3358dc001009753c001208107a500013881142df540003c0841a3d0001c8806e14705c002e0a8db000140813447001b888054080277701c040801e080098f2abd1c802ea78818006205622400c4080068300321c803808141830016ac8010089467500003c812226cd9802d451c1e001c2080010115a65c8116093644d000010801636fbc4018c,
  0x26b24400a6080005903bc288026080bff300014c801c0801c73000a8c8012080015d078180804207800c001e080648d008f40802cdb43e80004080018d014760801a06058c0016080002508000e307170140c0082d96700018080c0080008b08003b906c001011408006bb0057a88084107df005b204626c000c08002a5005ebc80383871f400060b31969000008804e08277f300005c803a08944ef0000788032080017badce4c800cd472e400105169840002429c5800040801d4b009ea080365fba4c003e062548004e7a703402460800301066530801e0801c8b02c77c805a080554f000fa080766c765c0078080828500080480c00802bcd00099c8020a0285c006a080d979000150801899ac8002cc08337802ee081c0190000d4805e08001af0b055080480808ac1002dc080960511140014081f29b0000bc801c080296f0018b4802606e8e80004b64060003c080062f042a38808c,
  0x2717400240b98ec002032116c001c0ac77c001808087c7000354801e0805ebb00e65880060a41fa900000c800c10001c12c07cc8032080007f053d408028080510d000870806c080060720cdd8801a1469e4008a080062b0388d080b2082865d0000b4803269b4c800dc033db0009086373002ba074b8400d00801aab016c74800c08005d148d314802a02fa9000ea21660c01dc09f3c402b60803e41000eb8802430f0f00060080399b001590804a2e1ac40006080448f00ac3080040804ecd000c488024080036d033cc08008080055d08005ad0038f1001e081921300047c801e080c70d0005d880b80801ad50275e88032062c44000608003290dfe6880d25df83c00280807f3d00603c80a2080052f9b712080fc02c1480008053cc801420273fc005646fa480016ce7b4c0020066f5c01500800c4103b8f480340800265080038f019885003e08030fb0017388042,
  0x500f800220aad540006080a3ff000228800c080930b0005a080120800de74cb234807e02fac00008070150001c057fa8002a019734003e08003350072f884aecfe39400de08002937120b0809e0346c4001c0818cb90000b48026080035f015a3080a20800ddb0cfd3c80ac0800db708388c80a20800b4737eff0801e02322c00320550300028080c9eb0001808006868a1c00080ec9bc00100800347008acc80900807c730002ac804208003fb0080a0801808006fd0065d0802408033fd010ed8801e3d8174003c054624002c08001eb080021d05eda500822a850800500844cb10002c880669e5afc00f004d9a4010c7a0bec0114080022d01cf8c81160800a49007460809c0803b21067798804008090af003be8804e0803f3d000c6c806808035bf004d148216288970029a0801feb09c32c803c2f384c002208009a901c320811c0806e150036f880e40988a00016,
  0x26b7400080800a97001cb4804006c4a4002a01f27800140806731002720802408001374dc308801608013bb01fb9c806608001df08001fd0a22a1001e0803cdd044a6c80420349e001400801a6b0f1720824408427f1000078819e08000ad08001f30bce5d005408007f701bf3c81bc08001eb023694804e0800d0f0f14a0812e03250400a6629d18002c020ae0008a1684c40064080139f029e1480140800eb7002c9c8034da364c010a02ff6000180724900010401670001408044fb0021388040115ea8010a2c8d5c00220bf9d000600941443000030803208004fd0088fc80960800859008bc0801808018d711f2f0801e081c92d0001b480c008001510563fc8204080052f94f1ec81ea080e9a1000258803003fc18001812cee8005a08029a70102cc801408409ab0001e48052c19ab800500802821002ab8807e0804ded001ff4826430386c015002261c00e8157df40026,
  0xfe8b0004208000a708001370377dd007e05a330000e059464007e2035b8004615f45c012008009e355ea2c81321bf61803660eccf4006e08030cb0007a080780800dc9001eb0803c0901ac500003880341923f0000201a32c00160801afb06f7e080900300000038080108705b7508046970a4c0090080044f01491c80fe08546800e2080111521da64801a08004930069b080280e7d2000620800ceb002c148034080071f0fc8c4801208001b114d4b0802683730400183844640006021098012c239c90022e0a4474047a08087590010a0813e08241390003bc804e2ee48800c01523a8003a08000a701719c809007d61c003633bb680002443a7c001c0800883017e14805a0916eed00004880140512b000103cc870003601e4bc0018020f4c000208034ff002d7080400800053080033702caf1007257b10c0030,
  0x801183231f94805a71fea000d0080051b00b4c0804e0fb9dc014c08242ef00052484380802419000b8480160810d11001ad0809c0336a80084196fb0008003d310004008009850871b0801e0a9dded00000c80f606f7980054080eb39000120801208003f5d17fb48026080055700541080487a3560000674b6cc00520800c2f009ab08020082f809000950806610b1b4004670219800140ae3700058080146b0015c080bc08a00270000c8816607c1ac010808004a900540c802a091bd8700001880f0080006d080017503ebc900b008002d74a5628806429013000180817c75000ae0800831bbf000701228b000864f9954001e080048b0045b8802e0510fc003c52d55c000e0ca6b800241c0fd0001e1be60c01200814d3700040c801c049ee4008007f8ac003ca54c0c00ca0800e1733621080e008002e7155cf0826a0450940046,
  0xabe630000628bab4001001a01c0068090a64001e08017e90be29880720807f13004fac8052100001f5a675080d86ab4e005541ef2c8000608071cb00042480340804d6b00660c802a080326b05ee90801208005f3003bf4803e0b65100024101738001e080210d002f448016080069d05c0a080060800e7503c804802a0800fb35cc88080120800989022c5c80ea080062b0475f8803e4c44040022080238f001bd8805008080a50003b880182175080058c00af8002008021130ddcd8822c080008b08c5b0816a0619f400120820903000368808e08032f309441c803e0803059001a2080b208000612cb71c82f00800185015ae4806c2dbc84012c119eb400780b444c0102320df8001004b498003cbf0160003c09bd18000608001f7010d4c800c2d1f8c000237dd8000940c8ef800140803a670247d0808a07a15c010c5b8ffc0038,
  0x441d0001c6197e5c01a002a85c01661df92800120806c9100819c8066080177703565880560901d9500002c80c40800ae709177c80ecd656dc000c2575dc0028506844006208002810c8b40800c0844ff900005880760801445014064803e047ec0000652cabc00640805f9901466480560800f7f00c2c0800a08012fd008a6c804a8988b800a25297d4010604dec80014089fc6700002085b008000a307ac40800e1e9be4002a11fc500058080263b001560805a0805293006eac800c080c1ff00015c809603ded800c808117370042c8806a080443b00173480366b62380080112e08004c08001c1013bc0802408001af01339880140803c53003a90805a02f2dc00182e4c3c00721214f80030080183500db88803008008712216c8801e0800cb900bbcc811a01ee38016043bca8002a081106900179480080800bb900192480a8220a9c002a,
  0x800257033a5080e60800e2100160c830a4996b000d80c25800078027090004201ef9c000e02a7f0001608cfdc000e08009a3174bc8801205575c0016081a79700154880540800e5d015330800c907ab8006218a6cc00180800e4b01e4b4802408037c90143a480ae08015372dbc0081660800d2d35019c807a08018710a6b408210bb13e0003401be5800240e35b000840803b71002d7881b2080cf650001b481c80800d691dddb4821608012af026d38801008002331222f8800208003fb012374808210e060003c08028d9044e3880561ee9cc001e080017550b9c08010080014b02ffa0801e08005650072e480243adb44000208020b90d0978803c0801b3b0012a080f00267400028137190008a1b70740066540870007e085a0f100009c807408004070800511003bcd001004842c03240787740068a2329c00540317bc002a080011b094628803c,
  0x800161019aa080141d9bd8000c024ee00052081bf3d00039c806808007d3053f6c82620805c0900bef880c2080044f006ea480a60802f41014298805610a8fc009c08082bd000dac8022080e4f50068708078080312d000fc080120802519099384801e672420006215002c005212f5580044081a19b00019080580800fa30011408038269bf0001c43453800442314f00046080059f18edcc8444080151f1a99dc8026084c2df000230801808003f5043d80800a08042dd00db5480300a446c005cd31f5c002408001610119a480e408004d5026e0c802408073e7000454823e081d1cb00018081e208017410050b48118468bc4002c0441dc001808093e500664c80100803af300123c800608010c10e73d8802a2b2b640006054798000cb6c6a0001401a5b800ae0873c3300004c804e080083f001fc0800635c06c02040803577078bec821a08081df0005b880500c81580124,
  0x27784000601ec88004611b9ec00021caae80034080003b08003df12210100069ac68c002a08007c9058f208020053e60000a20402400080800119080018d03c76d003407f28400420800283221a30803808004ff003da08024040bc8007205f0ec022e08155b9001378818601c3fc00e80800bfb62fff4800825291c047e08000c502ac3081a6030dfc002404d29c003a0802d4d01087880020800683259c34800a08000ad080021d0197d1001209528c000e01b05000342dbc580086082582900031c8016080009702be30802a023e8c006c0800df31f1bd4803c9d2c5400505d95e4003a080023308f898801e0884955000054809801b2740046058d40009e01be3c0414080f02b00098c808404edac002808002694d430c80428e2d8000140b5b080040029c280024080012504b4b0801e400efc001408004b108004c10048450046,
  0x84342100004480700800c831159bc80d212b6b8021008025270159d8801a0808df50013ac80223a779000080800013125840801608fcac003204703000660800a1f2ac2ec80280802f4b000eac824e32970804c08a9288008a1e0264002c0a5db4007805465c002e08000491d19c0800208df04001eaade8000460800e570d578c80027da670008a080694700044c803401d6340044082309900010480164e54c002b8080166d004e308072088eca500009c802608000c1080014b35f3e100120365140046081dc21000210801a0b2b4400827c9698000811db38001008006530032b8805606d43c011e0801bbf014be080e00801d750021e0801823bd3000161665fc000e08000f1080015d0679e9000a080564d0007d4808c085257d00004c80f60800883140c30846c0321a802a008023ef012c18807842da2800140801e4f025e20801c6b91480032,
  0xe0da800f21e848c00d00804b0b00c3b4803008019b51b524480ce8f6668000608b87e100001486ac097bfc010a0a51f000be080badd00323480300800329050b448014c2288c00100843957000054802c0bb8c07000004802a425f800004080009d08000c127c169001a2030ec004c075b3400080a636c00160800ffd020df0802c026a68004608003fd008e1480567210a0020808000a308001af0bb3510008080045508007730059c1001e02474c005e34639800380805d0b000ae88016084fc0700003c80080805b0f001484825e31c2a001200228a00480ad5ea0001c080944b000c78805a08001bb07776c80120803d970004b0803208005150046b4807c070794001a01b58000340802fab002fb88012080101f0c1e6c8030a7535c003c113f4c002c109dbc001c080033701f20c8002226ef8001c0800167080029301c4d10066023fc400260800a2100cc888066,
  0xaebf700044082303b000178807008016692cf058830608009e343aba480b40804dcf01589480fc3dbb34006c08000492017ec80c2463600008e0805cc30245c4802c0804d3300511480485cc36c001e080a6c1001040806c95c588003608127df00032c8052036a98009e0695a400601dad4c001e08d520007c080028038c08025cf002cb08036767804000a7274d0001408014b1000b78804601fefc006e0801ab9043b80801c1b6b28004234398c000c08003cb456f3c80bc0504f40024cd868c001e0800f0b009cd083461d271c0246036be800060801d7d0397748044209fb4000c08051df00e2f4806406fb1c008608044510040a880420aaa14003007e664000404e60c005608006fd0072808018524150005a0800fd90dc63c8030080026b03131c801e20000074b0a00801c01cd58009c1f9fb00024,
  0x9f7dd4007e080001725fc0080940833aff0001f8800c385bc0009c08000c534d8988188080040f49d12882140856f2d000150801e080275300090c81be0800b29009c68801c081e76d0002a080541816c8003e09640c00122b2aa800940800469042f9080d208007d31d50ec80aa077858000c4bcfa00016049ecc002c104bac0010a09c7400c20800e9b0e01888172080013d017f4c80b40806fbb009aa4800208002dd3e1688800c08008a50cbbf080dc02dfa801320243e4019a081187f000b0080ba0809a4b00037c80e410ef2c011e061d580032080568f002b9c8048080465d00643c8052080017b080032b043a1101220809c9d00154c8042081bfe50000988004080762d01b420c024036ac800540801327136a708044b37ec8003c449030005808000710800089d64581000c64def8000808010932fc248809001e008015a1467e40174b4ab5400144047dc0022,
  0x2f9bf400ae08017a5065300873e08007090eec0c801e1fce68001608003010800593006ccd00067613d0003008040210165f080d8080121d01bc00805008000830800107032c61000608006850c353c8012080006703e9b0800a0974ec900000c800c05ab7c008c09fb491000014809a0209e8000608004ff07b87c80960800745105180800c080144d0566e88006aee0dc00020820315000a2880340803871014430803008000c718e250806e08016eb19a1048124080cc8b0002048042080402b00067880860814cf5000c64807e01aba0014201d13c00320800ce3010108809a080092b003eac81320802c23006ea0812c036df8022408165050014c0800cbc63a8019e080b951000904815008000950477d48172daec38000c094c293000030807a081b14f0006c480040800529002b14804a0f9ac0002a080f6970005bc803c2da27c00040807be900024c80181f032c0008080546b0108c4805e080110b430e30813408065710002688006,
  0x8468cd000048806c01a820000616d64c005408006fd00cd2c802608001d32f8fa080282f20b00014080224f00c698801e080bfd500085c80169fa20000020833d910001c4800a08000ad08000e904dda900120e2a94008008000b3063c7c800a122cd00026a38a0c003482698c005a064668002c1ebb9000289974a000140802af100bcf884240800fad0209108546080062b076b3c803005013c001e020718005a080044f026d9c805c084256b000134800408017950048fc800e32e7480006a3964c002e0801231134310804408012b501c528800c064a30000a1b16d4002608522bb0000b080240800ce501cd488004080013708005290246c10012087b4790000b480bcd83bfc004218886000b2219fcc003c05802c014c0805d6d00978480400449c4002412d0ec00062260c800202f3158000c08026d500200080cc08092ab0002788006,
  0x800371080055100f71500aa1c53b003d60801a1102526c800608002935298d88002080fe8f00050c80100801a6b01428c807201edb000125de094001233d938005616e6f400280317640024086cc6500003c8080080022d080026502cc5d000a089418f000030805c0939b800180803b9b03075881860b9fb8f000004801804c28c004601faa00014080429d002cf8848a0802b3f000fb4805c0800773012f4c8012084d8b50000c8805417d6a0036002036000100825b9b00024080f08bb1200050b30a4000ba03c6f4004e085a3910000b08066292534001e08004811131b8801609e43c000805f8fc0022028b48003008005273d1898804208056ff00270c800e1de10800103eb1b800a208000e504167c801803dc1400c207ba9002681d874005c608053ef00073c8082c77cd0001a1bcee4009c04e9140042080031d567ac08004,
  0x80006dd9b3d88062d9a524006c1683ac001218d528005a07879c00460801025001b78805c083a93d000550801c080042508005db00775900b40707d000480801a230299a080ea086a05b000084801e1c2090014a08005cb01f44c801405bd6c000a08001cf01c8c0801409d02af000008805404b0b000cc081e1af0002d8801c080338300906080b40831067000618802008003290466d8800a1165bc002408003050160d48014084f41d0000d4826e0800133082ed88152080281b002a7c811807734c0024080023b02ef148080033d1c008207e7680092080193100b44c80cc069b9c0024080353b0022ac803666d238003c0805623013c108058d198e0002654656c00040c1f8c00500c0df4003408002a108006b9006385003208014a1034ea08078082a5e3000070812c081f55b000a188022091c74003c01a574004a2a47a8021a6e1cfc000c7c10f4003c,
  0x226740020080614b006f04807008014a111cd54802608002e300af2881660805f95003b1c80060818197001200801e0f962400120802c690155a0801266239400d208003e55213b883020ab2d40138094a6c02320804445008100808c91f1c80028bea2680014080114700287080580800ab50071408032081b947000214801c080142f00c9cc800c067c74002008006f10210a4805402836c00240808e63001e1c800a0837e130003788024080aa47003480804408ea74b0000588024081053d005450800aa0e9b400da08001a508001bb05a36900160804f07000ef48042080020b2091a8806e080008908000ad05f56500ac9c8e74010e594d3801162895ec016c0800eb725d52c8042080019100c4e083ec08001850452c880c4080003508000590f3c01002008029a7003640806c0265e8002a172cac003c0800265056204801e056ce0003c0a500800160334a4001e86af00001e0800427287e5c801e,
  0x504bc003a084a8e100007880680d86c800a80803cb504b418828c080595d02af608072374afc003e0418c000280800199080067900a5f1000c0800be1002a1881820780d4021608975fd00008881b00814d80064072480009c08009fd9b13d882120802635009f748016a691e800300805411003b88800808001cd00d208800a067344003c56a684001408392d10000a480041911b40050082b11d0005bc805a0801b4100257881180662e8001e01b3e400060801f51000900803e081a07d000154800c5b6784001008004a30add6c80b608ae66d0000a0805e08001b700858c818e01b3680408080016f323e18804603e5ec0036bc2e00005001ef2000baa53ff4007e04cf9000660802afb00106c80300805bb10029a48016081636d000558805018c088002e03ba6c002a0800fef31c158803608087f7006984805408000470abe348002080059500cdf08076,
  0x84975d000164801e0852651000038804608dcd3f00005481ce080202700b13080fe7559840046080055104105880c608010f1003d7480bc0808a8500049c816208070630033a0807608005e7040794804408002230306c480fa4b9b2801ca08066070209b4800611cfc8001890ca88005e081f909000714800608003b30149a08002082be5f00006480342a843c0074c51964018ad3bb88002008009d930c568806c073420004c081d1c50002288056052bc4003c0817abf0005448040080074fd9238480fc080160900864c810e08000e3080011909cf9102960801003316fcc804e080007f2fa8c8801c0353d000060708fc003052cd4c000c0b504400240805d9501ebf48030080b3ed003f248344081e2f500022c80460800101080023b01fd7100b40802beb03538880060800a932ea004802620c710002a080ed2f00076c800403678c000e080ec7b00083880840800067080008305a231003408000d30600d880200e45a8004e,
  0x73348000340800151080024100acc9008417619000120bab0400440800445080051b00a03d001c08002dd0498fc804a8587a8001e2e986401fe3578600024adf42800168e443c005470a5ec003c0234fc003801c69c001c080bc4100456c8054239ae4001e428dc0000808069170073f0800408001eb0165d88030036798002a095a6e700000c803c082171300044480540805ea500174c805a0803941045ea0801ab095f400280801c55003e4c80721a96e80060177b8800720801d3500b39480061f3d88028873501802900800e0904c088803c0803c89005ae08010080260507e240801a58d4dc00460801c19022b00840e13b45c002c0802b690101a480120b21d8005e08018fd00ca8c8006080031320e4a08008022210006601f93c00341092cc00320b1e9800460800a610195e4806208013ff0297e880720816f0f001a8c8018,
  0xc5d4000360800eb7008dec800a01a1c0007a0817041000424801c08e25d7000024807408000a7032fe4800608002e709b320804e0804e8b0138dc802a33c07000ae04f7740060080074f005dac800a08008dd416400804e08017b30093fc80560800dc90012888010266448012eb5b3d4009c0800827007e8c80460f1368007a6f75ac00d6a5856800c80800089029458845a0c7dac0002080021d036470800c83f07800460800527005034804885cdf400ec46cdb4001608005170037f880601e3828005001db5800822afbc4000c7a9f7c00481cc5e400140f8824011e0802197018318809c0e6e50002441af780012080acf9000d2c8048080055d002cc48068080277300586c8088223bfc008c02fa94015690bcf0051c0268b80078080247d00ed08801c0a7d90002c08034f1006628802a0800b2320ba3c8042,
  0x8059ed020b448008043c84000a08001a5023ce880020803f8b008cbc8088080120d221154800e2122b8007e08008f521f304800c08073810027bc8030675034000c0802203016a2480280807a23001cec8008080093505a2bc807c6b06640008127754005a082789b000130804208283d500016c8018080ae490004048012080010f016e6880480407a8000a051a8c00200800ae7005584800a8e782000081bb0f0000654ccf4004c25db5c0080127eac002416a95c00102d1d34006e08011d74686f88006d240c4005418e5940042080440b0004108066020da400460800e8f0af3f8808c08000ad08000df01e441001608008db002ba4803808009a3075bfc8022080010fb4966080e0080ebd50003e0813c080619100073885b2080023302cf3481880307e40028080031d004f1480300bdc6c002a08049e10405308078080165500c240810808002410d39b0800c5bf248002c,
  0x68e9f0002e0800269060f0c811c128a14017401aeac0010068b1402e208006850b9d308234042528000608005ad479bd480ba5b252800143149c0001e0815e9f00065c80188ab47c002a08000a3060400803c0801f510eae98801803e7e80018081debd000098800a891474002a080016f2e5cc080540aa8c800080c561800349aa160007408035b700773880c6030cbc01e40818ead00009c801208084ef001a40815e0800f5312479c801880e27c000608071db01c3188018080094307a7988004080010702adb080900588f00024080004308000c5a76da90042051b04001e0800b7b013458803203dc94007e0801a87037f78802a0859e1900020c802a08297190001a0802414fd9800300800fef233ac880f6080bbf90066ec8028090864035a080048b004c38850a0809c0100507c803e1d97b80012896a64000c15113c00242c75a40004,
  0x801d7107007080420804f2d0009ec806429f0f4001208028bd0009c0805408dd2df00001880020d081401e60800053120d188144084aab900004081a4083398007caecf00000208000fb01967c800a02d7f80032080009d017084803c087c94005e08069a30029d0804e08003a116a8ec805a08001bb07860080084960100046159a8c002a0805d79014970805a0800dff09480c80c80800d1f09cf44804c08007e1034efc800c080027701c32c801208001a508002dd0675d90024088801f00003082cc0800293116f98820808006cda18038802c58eeb000642835a800bc0840ec10001308066bf0744003a042a50001e11af0c007e038628000e26acc40094080023b05ccc480b40803e77034bfc805a0802069005c5880140801069073e10808e08024410007d4805a025aa0007808016190801308024080063d01be58805c0805a95003250800c0767180006094d84002a0807e9100a0788084,
  0x8012410b4a08808a080004f08000b3154f1500de01a6e802d6080007f039a14802c0b59940060a4866401c6221ad801466ece94004c0847d4f0003e48030084b97d00006c807a051a60000608001df080025900f2bd0130083deef00006c808a08006fb002220800c0802c3900379880088ae9a80148080f01f002e68803e080410b000614803008000e30f35d4807020f61c0038080094308190480160859c7b0000f0802c107258002808df53100001880960800925022d7c82de02d98000cc080095994c658801c0801b05002df08050024590008204a22c0062668cd8004208350830006c48276079c5801f2027674000a5d08a0000608014591d2a1c8042082793d000270807e3bb9ec007808004271bbb74803e0efc08001090de48007a080669b012b24808a13f540025c08007570504488062026ee402440b44ec00083bf674002e09e7300050,
  0x8a3e0057c06d708012c0806023024250802e08005db00a17c80840800c910253448002050608003a08005d1c4fd94804208003cb19c23080680432e000283e091000a2080e5670001448024080006708001338ffa85003e0807efb0090588030080009d027038800c0800125043130808805c040003c5da03800480801d6300a848809608017090974dc803003072c01920800137061d288014339fa0000a25784400020800e9b0b14a88076079a0400200805395003e74801c080309500120c823c08086e900304c81240800551276d2c8146080057720efb8812a080080f06576c806e080147100ca1880280989e8000e08000e9d8901c806c080017b080017f01061d010c12c1bc000c96d6ec00c0bb1ed400420800acf16cd7080200807361005870803006f7f000600804d1b002090807808223910001a0809c080b47700165880ee0800e096dfa7c801a08005570080388042080eaeb000604805a326c200034,
  0x8012b908bc30801e080fe9f0002ec80300800305006044800a01c9200020080111500c2e08046080a60300a59c80e4080020b0800239029e5d01e80a38f400480d8e5c00120802225001c48804662a354000e08007bb3bee20804c0800d790115088012635b440048087150d0000b4801819436400a80a99bc00b60a2f3802400802861002f08813e035a94018c2a587c0046c116b800429d946400800801e4900196c807e0e3258003c49cb70014404f13800180428a80070080015b0283c8803c0800dc7126f0080180cc570003c080022d0079388014080007f055df0802e080083317fed480181ab9440048081e4a3000384800c81fb4c003c080017f00c5dc80066b28180006080472902430c802c08010fd00d9c48046083f2e30001f8807210e2dc002a080fa97000570803c08039eb00a3f880cc080029316fd4080d40393c8003408009a9014fd08008,
  0x2c4864000c0bb2840056080035f0415a08070080079f07bb408014ade658005a080157d019acc806aa2315000380804f6d01a66080060803bd7039fbc800408056b1003474803808010bb0f59748066110b1000fc275a6801627e1d2c002a0838afd00014081180800373077f10812e0856a43000044812413d49c010a380d38025046a808007a1d212c01320f5d2001de08127330001bc801a4f4650004c0800bfb072b28804ac6078400720800cf1001760801608044bd00e5748014080188f01124c8036080cdfd0005e0804008009c736c1e080380ea7f0004cdafb38001e08003050054248020080eb01005164801633843000380800043053c00807809dc10001c01ac28015e032c8400521800013704a188012255dec00b408003e5036e1c80360801f6700378080c6080110550b2fc82246832cc00dc50bbb403c00a3efc0092,
  0x19675801e8172e580012080098902146c806607715800340800115080033b0450f10012083714b0000cc802608003a10098808054159c2800ba08f5fc006408000470dfdf4800c0cabcc00300800089080042504c4650186334ed800480800fb51f67588078080771b000d3882f4ac1d3000140a267bd00000880520232bc008a3adaf00038835120001c0802983038178803c056f70001aae3554008418991c000c080d2a700013c8028080006108002a508618500325cf128000a0805c090074c4803805c1f400240800a8b56b04c806c080061f045b4480ba0297b0006608016ed2888cc801808006fb08612c80dc0805dfd002cdc82ae080055140678084f002f1600044033c08004808007cf3f6158809608068ed000af4802e08000130800337189c010012316b9c0018100004f86c6ac801e1ee550007a0800eb70010fc804610569000801ec8b0003a058fd4000c,
  0x801ba7006164806a0808a85002628800e552d84001e080307d0009a08030baa90000228b533c003001c074002a080ed110002288072080403f001b5480786df8cc005408066400200811abf00034c8024080663b001edc802208a41490000c0805a164b74000808c4b6100007c82920802b3300250883d202a2dc00180800ef902166c80440b570c001c9feea4002006d114000c033a6c000c0bc87f100000480040808ac10026648006080125f3ad9408026083a0c700007c802a01b460029a08002410b8d6c80dc08023d50db3e480da0800083080009702db81000482e438002408029a7000b1080240803e33001e48803c08008dd0cfa50804e4f3eb40060084a75300015c816e080055d004db8802c08030d10012a0800a0b02bc000e3529d0002a08188c5001a9c804e094e4000fc0fb4e8018408030e5000cc081ac10001a500d778807208151e5000a24808a1f949000ac,
  0x851a4c0076080017b3b09d0807e208404003817203c032e0ecbc8000e08b10c00100808eb1012e34800e0801b3b10f01080060808131005e1c800a080d8e9000270806008000b308000e90e12d100660823cb900054c8024c793d4001e080235901c380804a080d6550062ec800c0800373083d048058080c7190016ec80ba0304b00054581d1800420804d410184ec83b00869b3f000044803a094110006808142270015a0804c0245b8000c71a3f00048080361101ce60808c0505a800c4080008b08ac008044080448f00c29880161873740008081ab4f00037c808e86e3e000028da774001008001b1080068500c93d0042c3a5a80036abceac003e33f6d0007208741c00880802abb03cc6c813408040bd002e6c81ba0841b3d0003c0814a2ab4e4006e0807a65000910800c08016131f3798806c0800fa7003ca080186ca490016208030550725548160080c541001dc48110,
  0x84311700006c8018080edf700299482eab9912001e4080094f02b848801e0801bf7001c74804e019c80003c0c6b880020145ef800640834447000600808cd44a5801060800a8100162c801801d85c0006080055101ea208102085734f00009c807a0a78d35000008804c3c339000720f8bd4003808000bfb61fd4800405235c0078080076100921c803803a0fc00cc08339e9000664803c080039700653c802e0808dd3002aa88018061ab800140808a1900043080120800bb90c659c803c084d1fb000044801c080102b017ebc806866e83c017808001af5e473c8180080c5db0018fc8038a1ab6c002a0820d11000f5880420802735030164802e0c00d8018c08013d505dfc0805a0a23b4022a02e6280286055e9c00022133f80006927704002e080142f017c40801206c774003807855400100a2a8c003201de18009c07c510005a,
  0x8005e73c2b14805608010af00d4f0808208024f701a2ec801a10a5e8015c08077ad00116081b6241c4c00d603751801d4466e6000142ccc18004c0807705001620803242fab40034080012508abc4807208ebc8d000030806e1e301c002208000b5032c10800608001a36415ec804a0e1530002a08006c50a5e7484a40411940010091b240054599754001e08acf07000030802a080008b0bf9dc80725417280014080eb5b003a1080780800329019cc0810808041cb0003b0806008008216032f0802e08d844f00003c80c81d65dc01f2500c6000c40830e950003a880060a959c0012080298f002fe8805408000ef0303c08030080227f126060805008004190067c080160800be1057bf48026111cc8008a023f5c00220a5e700048d226a00054080023b4280b8801a0891975000034804011c5d4000c740d9c006e100e5000700c1d700006,
  0x800581a5c350800c19b75800160812785000f54803c08001af08005170117554014816634000a08000df0816d88008d03618003c0a67a09000010800a08017a5060aec800c08003a100b9348014084ed4b00034c8088080045500d5fc8036080f0d3002820822e0b013c01dc081cdad000124800c080e8bd00422c80ea08f18e3000020801c2d1a580048046f38001a080680300256c8216080431f01523880d8095fe1500002880540802d6101d4a0804c14dd6800e62f37bc00d20800abd0034a8801c076da0001e08003d79f642c800e928918003408000e5130020802c0804253009f688016101cc4002a082242d0011e8803008000e3080022307465900800802333003358801e0801ef7000c64814e080014b08001b10614d10078a772a0000801f810000a080118d11952c80b4080059f016404801e02bdb800720800f470045b480ae32533803c608037d5006624802639a3c000160800f25004fbc803808004bd00fd348034,
  0x8017230b955c803c46b18c0006087e47b000108801a0c3d0c000c0c422c00300805c87009574800a167e9800440800c6d077c00808225410c0060080017b6a9d1c805a08018b3000d08800e08082b50018dc804c080022308eca48006080a105003d6881ca081eab100086c8070080097700290483c2081b9f7001370826890900000561c3d0c00c4058944000c08005ab169a1c80320803b11000970800a0b66040006585f3000320815e1b00028480360802fcf00572080a6196e8400e61870480052082a0250001a4800e0800b3f003ec8801048cfd8002c08901330000b08018422ce0000608075a700187c801808011d700220c80040800d0f26652c8114080058f06176482460803b7b04ec78822a0801e95027334821608096d3006e4882620e798400720802a2f0be4408032217664003a100001f11d8e8803608006fd05f364806c0e4864003c08a384008001a93c001e,
  0x619f8000608013d5040104801e080001308000b517b50101ce0801f85000b7c81b60907c8001e0965c7d00000c805a097b480086027a3400420820c210006388018021aa8001242e35c005e9c84d80564080092303a56080060801b5900102c800208016b5027910805a08001cf8740b4805a081772b0029f8805a081097900019c800a080049d219a2080020800dd500d54c80181d050c001080c9ac000e0800943ad7a30804c080052901162880680802a830122a8800606832c004c08003b9179bd4805a15a590006e07b034003a042120000e0815bb9002564801c0a8b4c003c3409a4002608a418f0000888072083877d00039480c6609578014a080062300cae482e80800b8d00ca84813e08022e1001a3883781eb01800a80800bfb8c21a88016098b5c003c080026b02216480080aa09c002e082eb6b0004988006080204d006234801808024df00126c803608010033de480805a,
  0x4263000008080085301e310805203168c01ec178404005002ef6c00520b2e9000424b54240440080f88d000224806009325c00420a1f180004111ea000780800059085d70809201d77c0076086a669000060803c08000e5a9c8188018080016701936880080f0c08001c0846dc9000330812e3387f4001c080051704b174802a08038b7000438804408005e7019b8080220801f4905b88480563252b0004c0ac548003c08032b7005e80802c035cf800b80806695000fa880420801aab007dac800c0fc60c0012080b795000e5880c00817035001e7880020de02c00420810df50030b080100ac6b0003202720c006003cfdc00282de0c4001801ab5c004e08000a3115a7080440802969000848804008009a325c4b8803c6a0ad0001a08014e30c9a048022080569b0014b880382565e80016039da4000c08086b30094bc804e,
  0x80e8db0007bc80720246f000380809feb00028080ea08005038c9e7c8010b177f40002080554f0012c8809692c6cc001001c44c01220805827018e388072080c10900016c805a5a826001f20801a3f0229fc805e080153d2766c0804a0802fed03c68c80460b7960001a027cc400046e6e2c00de0806c67001d88819a080071f1f3114806408043bd000474836e080089b03757080160aa2bc003c2a12b4006c0939e4300000c800e0807dcb000278800680ed5c005208001993596e8802a0a16ac000208033470049d080e208004c1178cd480a207993800560800119266df480f0083196d00022c80040828729000174801208002570a4970803c111c78006e1324dc0046023550001e42cc3c007a08007c30e26a08016217e84004402d6740078bb1f3c00100812e870004a4801e08104ed002220800c541c08008c34c970009a03630c007e,
  0xad8aec00480e87d4004008019ed001efc80421e2c70000608002f514bdc4804a081d95d000290806a08012bf01011c8018080952d000e34809608012292ec2c08032083568900007481ae080f38f00120081be0800ed500f51482380804c0700bde480021072f0001c08006533ebf08804207e54c00140813dc900013c800a18ded8000e43fe9400b8080615500a50c80120801ab10362b8800801d168000608ea36b000034800601d240001e080611b0218a480ae0b4e18009a0809d550092dc80921b06b0005825b9600026080240b01122481900801c45132fcc808008038c90030a480160800335231b5882de085f0401500803ba50008d48018b73bec003a080015b08002f504fc99006c080009d5b21b080203a9c9000600801a11007ab0808218102c002a02f50801d45cd390002c0465e8010e20b6e400460501f001e808056f300bfe08040c24ae00006,
  0x3a65000326908e4002a080010d01790884300827dff00085880de082db1b00018c816e08002e7019320807802d87000e0080002b2ecf9080120250340136283860003008000c11a9dc0800e0800043080038f04cf25007e080006b1e1a68c01c0800101155bb0805a080326b00150c800270b188003c08007cf4aefc0806c0810f190001e8800c0802acd0052308028080045d00708080200800ac10c23c0817808070bb01e81080369a0a1c003808044230041e4803c0b46dc000c08013d5001aa4806c63e3fc009c080030109107c802408c870500001480a0080e5cf00012c8026039a0004d20e54c401be1346e000280800b65594810805c080013d0193e88040080127d001f088036b8862400b00ca514006c0770fc000a08002830058e0802408001150a2d3880920958ac01260801bef01a1e880240801f750011e0803a0253bc00ba2f0b68001808b87800269b7b0c000c,
  0x8000d326f31080180800737a4748080149719f80088080042d004098818c09285001da080090704b144802c0e5da40012080022d080035502a80100520801c2d008b8c80800815a690008fc80040e8d9400ae080398b00997880a408011c3054ad0801c080bcd100052880143f9c1000940850ee1000198803608003770e811c800208001f70d3aa880042e8b70000e8bfc1c0012080160f0095b08012080127d00209c80240800e57011c848024080550702f044820a100002915c02880e408008ad0384a085ca0bef7c002a08009e30019488096023c5c001c080019143107c800608ca8610000188036295d04007e03ac20002a0804db1002454804808790850000848012085218700007880300225a80018a22e38005c0826f810003b080880800463010a40806e080067f1fe79480120a0c40002808011a700a890800c08230750003488002081ca8d000b6c804e0834d6f0000c8803a0804cf100158480480808dcb0004ec8012,
  0x1a215002a4032a7801ee080b2f90003dc800a02f4a8005a79634400260800133011b7883d608001c9079ca480f039ab24003c52acac002636d3d8003004c79800168ad08c0006080004f080060708415100862e3e14004208024fb005f20800a0804bf7009c0c800e080010f0301f08012019bf4000c02f534007608000c50bbe1880080ff4480108080427d0011988120161b880256080034701260c801a0800f7f001df88004080046905724080240ed7c800320807a230165dc821a080047f048d20828a08003d16b708c804e08001f303eb70804e0357c40060080060700622c800a08001e722e240800608001b105d3cc800c066744001e0800a930397e08012080052f0251ac81a4080b5670012fc803203ceb000f40839aff000198837448b2c000163beb9c006c01b78c0020037c6c00cc0807db7001ebc801e2afea800780332380004,
  0x4a0bc001c080125f3a0a34801e08000111004a080800800a211a0560806008001b7037ca080720ab854001e21460000522ae4b4003c23a83400440800a3900b56c801856968c000608bb907000020805208028750021848104080028d8172d480120807d8f001490806608758d10000648036163f58000485f7700042043ac400e02a3674009606c9e0001e080009516cc9480a608027a70043c8803003ab7802c69ed2bc00b2080a21300043881ee080c4d3000364823a699868005e0802e7905f5bc81aa0c4ed8002c216d10001e080dd530045d4801e108e3800b8083263f000048803e05f83c007c02fa8400ae0e47680038933628002e4a76840008b5216c001c8b095c00260802903031ef8800408000ad1629f0814603f1ac005e023f8800800edaa8005408002417f000080401a77800038,
  0x28ddb80052407fdc00241fdd540020080d397000b54803c73855c0018080bfcf00793c805a08001bb1b2e3080f0080ef0005416e4e800422952a4003c080629b0026a4806a081546d000168802008000e9015868815a08024d7003dbc80b00800bdd012a4c80423f28c002d42290c802546b8910014e08025e1002d54803008021c70533948048082e1bf00060c801a08003df01dfb080541f4b7800307ff9e8008208000fb084eac80780816723001d34801e0a3428008c0282e0001008001bb038640800608052930003e4804a080947b002ae0800c06fec80036080089b07645c80c40801a89003d2c800229edb000fc85b3c8001c088992d0000608170080035b10c70081066e8eb400600802ec100ef7c863c0dd2bc000e08001c1046720804c7a377800740800a572d8de08028082d8c90000f0801402ff08001c08000e508001c9018b71000208005d5133b34800c,
  0x810601002a7080768cb28400ea02a63000320b411c07ba0800cfb015b288044080358f002f30803a080030506c0e4800613eff000620801511000ebc800c080134501172c81360800a636b6aa88044033560006408000b308005bf01e7c90012035124001e03e7d8003220f33c003401cf7400441f633c002a08001c1149bd080b20801a930008ac8008080038f1dfecc807c081c18700045c806e08002870485d880580aa3e8015e102764000a03937800020c01cc0034080020b09636c81343ab30400584c0e3c0594080013d080022300ba8500ea1590d80008039e18002208014cb002c34800e0d7858001e04ef2c0006af4c300004080aaef0001c8801e83e8cc00145716dc00de080658f010a688004080008b051a2080b40800647011b38808c08039fb000a60804e01d5e4003a080022d00be508002027854000a0809fb30014888080,
  0x80067f7668dc826201b75000321b6314007216f79802b831197800a2438d84001608031a90008b8800c5f769000720804b0b005e14807a166228003c0800d4f08f2a08094c33bb80020080a243009cb880160228fc0066080006513320080540803145076d28800c080004308000f16fb1c10072093e1c001408018d9003dc4801808004810a050480160ef4480078080292300a1b880500a2c3800360801ead01606480940a3716700000c845c0803ad50044dc816a0801795005ac880040e8aa0006c15fca8015c0801ea101b210827e0d2a54000c248614002208021a1004818805a028ecc000e08132f1000ec88060080b3c50008f880104214b8002c081e9df0003508042080425b00ab2c801e7a16100016080474d002964803e0981f8005801b258001208004637bb5ec8008d6c8a4000c03ca3c0040337104001e24b1300080,
  0x9a3240168080175d01ac748048080b657001acc812c08021e906b56c80520800407006c0080300800dfd001860802608002c501384c804c0801c4f021834801408002810080ec804e0800c2f098098801c06e6400030081cb9b00072080a208000ad080059f01fa05001e08002951e1860801e122424009008520c003c0ad75400060800053256200803c0801faf001248812206340c03040803dbb05bf14806e0805261000f20803a0800cf7010c5c8036823f80015c08250370004988038080346d003218800ac16464005ad6c410001e08005cb11d00c800e0714980052080092500554480600802ff909ed54802a08069df015a8080b60803f7d00354480d6080015d01387881c80827043000f48802408067ab018ab0803e08007c3008734800c3d7324001801a7f40004080016f017e148008082665700062c800a08000d35bd2e08036cef6dc000e5c77e800166aab440032132ba8006c942c5001fe,
  0x53a70001608003b3ca51bc8098080047f01eefc830c080040f1cce448004b5f86c009c06b16c000e4d52e00006080747b0010e4806a05d0c0001e080040905f42480120482a0002a08003a9415d34804e08046c9000510803e51ea64008e0925c8006604eb9400545b383c00060800223006d68800e349f0c000408008ef0035dc80143d7fe400249ed0ec000a2644b0006e081f1450000c4818cc69ff401a20800b23001a28850622d68c0066080a10f00a820806408079ff000e88801408018d700c0d0801c0802195000b58804a04652c007e080281f02e708802a0808d8500097480046f32dc001a1ed8b8001c08025ab000a20801805e170006c05e30800260800a31011c6c800c274d54004010e054009e08002ab00c3988028080c349003fa880e63fe93c0574080aefd00045c804a5967e00030080016708002f50197810012,
  0x8c614002e0800d030078a880261aa0d40052b10f78004e9a863c00202a08bc009065e23400fc8531e400120800de502bb8081624e6f2c021a080043f691ba88098080122b00450884900a9c6800180b6dd80006080011b02fcc4802c0800cf7005dbc80280801d0900582c80720801d8913c650801a3f413c00cc79300c002808003cb2e7c7c817c0811cf50017548004080017b3f030c809ebbf55800dc0800cbb00c1208032080dff100184c801e0801e250079408016080218503e8748048080063d0049bc80740800329223f94803408053870003e48008080587301deac8054080f455001bd4800a089cad500001880da02f1440006468488000408001eb015de0802608003fdac178c800a2b3a400008097054f00001080400800fb315b1f080026e17c400242ae6e4002a037f90001c080009d018d08806e35d0a403184c145c01d40803b03009e84805a,
  0x80092504f56880280208980116b3e93c03a208278770001a8847a0dc88c002a1786300058080064104c5c0800208010a5006dc4802205c9e8002c0800167080035b019de10072122d0400160808ad1000510802408005510f5a7880140800b030056e0800a0f846c006808465350000f4804c01ef3c004e01f7b80014080170901c4208034080026b2b55e880540800067145bf0801208283870001bc801e080044f005130802408770530000a8800201ffcc005e08016db013938803808000df03bc18807054db78000808009e300bc48801608011ab00935480960802807000630802a63e814005a080184904f578801807fb18006608000e90600cc8066080050b00936081560887fc70000248074d9957c007c087d82100005482b8080012502f97c808008039dd00688482da080fe27000150803e073924000a0803e81004ce080182c5590001a01bfbc001e15dd80001c08ae5d70000188032,
  0x5f690000c080665b0083c8824c0806e1500cb2085a008196b70000a08138b2a0f0002498124800040800259bc7360803008001c101f680806608024f7004c74801a473180001e08032cb04c2c4805a0828d6300025080181be120001008001cd2049c080060800c070072e48078080315d000edc801e080017508003710221890024080032b143340804808000651827f08060b0dff00018118d400014cde848003c081a0ad000160808a2b63e400402a540c00bc08342130000ec82ec02bb2403fe0221c0018408002413798a8800c0801b051174e0803808345b30003d080480800617030160807c1e35b8001a9a1b5400160d0608005a08199f9000d44802a0802eb7000840802610493c0016087ac3f000048806008586550000788026082f32f00032c80724c2d48000a45fb04000808017f30073dc8036080607900f9688060080477d00bd8880781e5848001c082bc090000608074,
  0x1a530002e081165100056480780803df306048c81b267cea000460800ed100e94c8092090f18d00005080183937c00060080002b087a00814808008bf05337080d80803e29004a40806005eb00002cb10a7800100802f41003e58802608a427900004c8016080013708001d30267f10036080079f01389c811408001752ef7ac8002047378000605b37c0084084d2a9000104805201efc0000809fdd0007c0801723004f08840a080095500182c81fe080267b0f4688816c0800a3d462810801a027f64008e65ce80001408a7fbf00002880540826dd90000b0802825c4a00006080022300765c80260ab4c8100000880ac082ffe30000f0804808b211700006080142cebc800120816325000fdc800c0802225000724805808023a7000924802a0805d13001548802a1b947400800802c2303091480c60801e4f0fe038802209f710700000c807e081f60900007880660800641003cfc80444eb9fc000a080166d0053708050,
  0x8005170117c8804602fa3c006084c654000c0803ee7002454804e08011fb00e5c880aa081646b00064c80461218d8004206f08400441d173c002e081c30f0012f0807802aae0001e08086c5002ba4800e08002a519f95883300597f80064080346900c420800c08003d766bd188054080016f235fe08036326b1400c008018b300099c811008005ab008104801e4fa46801000818d6d0002b8810a08080f500c8e482800807b5f0009cc8008080028d864adc8028080018508001f701080d00da3e0ad0001601a99400c002f55c002c080b587006bcc802a0afbb800467b762c003e08022b700e050804808004bd9b83c0805408031b10015588034054330007a5116cc00644fdd2402967a53b801e492e68000141033d800160800cc711b5fc800879463c0084082834500035c8058080247d001f5c808c0800ddb0014cc8036080132d012fa0801c0800293042a68802c,
  0xb46b6100000880280800139147c18801e06d0d400380800653701f848004299fc4003802731c004e025958002853cf8800fc0807a27000ff0803e03c67400d008004431c2f3c85b808002d7324cb480cc4c0adc023a080079f4462c8800208038c500a1cc80161381080012080003b08000e35b3075002a0800c0b471db0800238c2e4001e080fb75000130806a08148ff001a04806604bc90002608016e5010874801e080003d039e68806c08007d3033bf0800a12e0dc001808002bd00fa448012080874700679880200b48f01000008806608002930114648018081cf0f0008448004831ce4003808000df011074801008008831c431c801a0238c000660800eef005e1c851c077704014403d424018080c20c009a08015110d770080140a02e8007e04f75c000408017b9170cac802a08004eb0b9b808068095a86b000010804c08460210002b8803828b068003608058ff0004dc8012,
  0x80025f00915080c206540400d60af08000860451e4009c06e25400ac080045d02b76481ee08400310000f885fe03cf6c000e08001df1a3950803a080c9bf0004748030080e3830007ec8078080fe0900089480240c8c040036080052f0030a8800202b4e4001c08360230000548006080091d002d908038080010f112240802a0802e6f00518c8042323a0800820a2548b00000c8042037560001a080006d07df3c801c08126f70000fc803e0801b250beb68806c08003df007a60801608001df3b96c480320800115040330805419ee38002408174550000a08004080083f04dc2880260a5854005a080391d003118840c080058f3ada00850008000b508002a5065c01001e10e3740024080b62900884c80400803d2d00063c80180835cc500008480141e90140028080062f2f5c8c800608006a1007cc8801a5da8ec002802b37400320805c2f0006a080127b6604004601983000b408020690080288020,
  0x21c6c00720818ceb0003d88002080199900790480186b879c001201fff0006a4b840c0368080025103d5048012081a7f5000088805a08001851754d480368a2d58003c8858300046080015b0269dc802a080063d2f7870800e08004eb011a4c809c04bd9c0058082c03f0004a4811008549af0000a4801201a3f800580801fd3028578805a4a8e54006e08008e1161318805808001f30383b8826408001fd01b990800e080094300a664806c88a78c006008000ef08001a5045785005408001c908b27480fa080008b336900817a02a33c0264080038f08808c80da01fc70003c0812c490002a88022080006120dc9c80441847e4001008004c100faec806e080059f31e5b0800c071728001e092cd40054080f70900016c80100285b40036d087f8000608005031d54ac806801b9ec003048572c0042db82e8001e08033790031f4802808000430a25c4803808180e5000134802e,
  0x27675c00680b6a8c00e80802add005d0c8008237c14002e080a6cf0021f080620802e790029ec804808048190114dc82ec33d44c00260800713428858801c0801b6502676080b60801039091154805203f270001a2caf9402b803035c00c408011e7005ba4801e54fdf8000e723de4006010f784005a08056230084f8805a0b6d64009008001b10112dc80b80800aed24c90c806608a302b000078802004d218000a1c9d1c004247163000c80800139b6d220802e0800bc363ecac80e4080014b03c84c80129f76f80284080014b080017f01c03101ae080002918609c801808000c504b5ac803e0800a8b008098804e08222a70000a4801e0807b77017d708004b31858001e0801f75184ecc800803271c001e08007bb91cb2080040512280050031738001e1a866c00ee0254a00480080103d00a1a0800e048a840004898a94001e06ab00011a,
  0x8017d50029c8805e080043f00be74801e08042e30003608014080010d1d1f9880609279b800240800337019bd0800a0620f40050757d8400be0802ff9000d808006080013943056c8020d5d894000a0802b270ae1e0803c0c8c28000c0886101000030809251f25c002a1f2398007808525c5000098801c1bb430003008004eb2e0c5080a208085cd0007bc805a17fa4800300807c1b0003788066080332b00846c813808844c005c01a774001008017330ac40480666088c8017c081d747000ca0822208031ed0006c4809a0240a8015008051b900031880ec03d0d0005e086de230000848098167a74004608c8437000078800e0977ec000608005a704bd708046080808f000fb480627e4580000a0aaf71300000c80b435a414005c0803cc7012c1480840810729003b84800686577800e8080071f0e9688802608122f900013480840b0fa40028080020900e8bc8054,
  0x1abd7c00b608046c9000d2880940823737000150815008000b30800251089911006e6e63a4004c1e05c4004203f5e804e20a01a400ae0800e8f0f10e880041a5650000201b314003a027198000e081057300214c8064080402b00158480300fec7c0002074750001008027770007b0806e0812037000e8c802a08000c1080840802808861c70000f08002378f74003c08002411bd8ec800c200ccc007813d2fc00ea5db9a8025e0815127000374805a1fb118003a0803cbf00069c804808005e7002a9c803819f03c008408041ef04b38c80c402b62c002a07887000aa65935c00585a4674009c02cf7c001806510c001e045a680078074fe801d00937cd1000038809608099f1001514801c08002a12a80dc800206ee700012cb913400900d525c0094081b253000c24800c0801e4d016ca480aa03ccc80540,
  0xcd32c0038080102b022ab480120800089080009703fe21001ead101c002a0802a55000d108054080303700a148804c080033b8a3150801e081b20f0000e480540371640084065c3400c20800fd304072082b83245b0002a080091d013b2c8034080602f025e6c80a80800a9f04212c81980e9f34000816331c0004080042d00b6ac8032081eebd0000b8801208004c70a50dc803c080069d008264805a080472f00101880460801f010007bc80120801a2101ee28804ac840f400a801dd1c02da0800059080084103246100300843b31000300800e084f3ab00029c80640800cf10c2d848006170a30000e080e417003f2c80882c9f94000c0c563400180800b89005f4c800e0801a93001780801030fd20008ab871cc001e02e35000aa02ec04010e01c4e0014808001b109b55080300803e33008550800208002e70c45f48018724634009c080f1d500042481920315a000a607d0c40018,
  0x8014e3019cd082380802d1f066420816808ede41000030803e080010f03979c82320810a2d0003f0806c083bf80174080019909bbb080260822fe10002bc801c02688c0036080247d100d4080c60805ba3005064802608060bf004208801809ac280028080092f007c9880481b1b48000e081a95d00034c8024080172700a88c80ba0804f07011a80802a52dda400c008f11c01440811a730002fc836c0bf79c7000004801008003f10582b4806e170110005808002f99f46208090080012504fc80814c08154fd0032f880361490cc001e1be2400010080201d013b6080500801a87000880803a080074b005ae48044081c4bf00017c80400800595032724804e0802ec300391880ba080135d0329ac801408512e100002c806608004a9038e00801c0803167006af8801e080307100054c800e08002098edd50804608013370089f481e60818805000288805608020890ffa84804208002b304f588804808003df0dc808808204e5dc02f4037eb4003c,
  0x598d4002a07ba20000260f0ec0016075ed0005001a0b000820800e21037524805a025a88000808001c90109d8804e0457cc000a12379800a80318d8001808001cd01db688026080235900a6048004a6efe400860ad668008419aff000343345d80020b9649800e4b810c0000a080175d018e4c8254080a98b0067cc85c4089950500007c806a08037a30016f880540800059039180804a10aa4c001808001df03139c801c02e734008a0800dab015a50801e08072fd00453c804a080065b4ca32080160d8684000609337800481e4428000602fba400020854dd9000118800c0800241c1423081aa0800a750015d480166e1810001e4169dc0018c52aac00080400fc001e0e1c28003c051500006a5e2564001e080d5ef0001b080b408052db025a28807e08003cb008064815e1b52900060,
  0x8067ab0008d8800602902c003601db7000420d67cc002a0803ee1007388801e0645f400280800199037464800808002777d9bdc802a08408970001a88012072754005a0801d9f16acb0804e08010a301b0048018080161b001c9480242d9014003c080188f02431c8034080002b0a6a04804a0b91580042080b0cb000fdc800c0601240016080832d003780803c08002a1006048805a09cc6c006ccd1814015c022d94001481336400e808002930c8ae48066080001713da008026b97bcc00c60803a79000b68801e080f2bd001324801808194f50002d480429440a8000c0a3b2002820801795000c7c808a88bad802fe398ae4017608006d3618e208058080003bd30b308030080392900b61080901d2a7000240355c80006080109d0477cc80060800029080074b06ddd100320825e73000e74803008013af3a9964803c4c54f401300802aeb001ca4804e08001010536888012,
  0x38d240008080019900cc2c803408001f7115a9480022ef240005a080048b0044ec80106cac74001e08000952b443080ec080043f08004bd008339004c080017b3bd6c081c20b6bd4007a4c74880024778780001e080003b06e59c8016080078d27ad588012080059317f9048056080300d057ce88028081165d00271880a4080082100407080ae11852c04ce0800b57025d1880162084ac0018080026907644c80020800283080032b011649003a081f37300033c801a66e150001208088d3000cec804c478644003c031a1c0038080139d17ddf4802429c87c003408036f700a614813e227d60001e0861b4000e0af28a7000008801e08180a900019c80b415e954003608093b30018e880040805567000f30803c0825ef500010882d0080d9eb0002b880a804b61803b4b02fe000f2561634000c485c84000608016bd004d78804c1c8300002c080063d09b768804808042830337488018,
  0x8027a700454c801c1babcc003c7a541c0002080074f006ec8800a0800277103bb4804a12bc0000180803215017d10801808080a5001c60804e080127100448480a2daec40001c0b8d58000e080b3e3000f4c80ba586538019009454801880216c8011a0802b3d00400c80a808030d10067f4837808004fd00c09480221bda70000e08009c002a0801d69006c20801808002ef012ef0807619d814001a264590004c0804c9301c488801242f92400120801795055f5080480807dbd01452080320803e33000b3c803407280400182494a400020a226000dc07c6c80050101ff800405bc3c800ba01a1e4002608016db000ff8800a0a43ef300000c81101be98c03fa080165520886081e00802e5b000720800c080004f0303188066080357b0615b480920206d80018d7da580006080138700fc7c801e0800bfb0072a080100800f070032408042,
  0xab96180068080118102c9d88024080095f78ed8080540805c77001ca8805a860f3c003608002230121b880160800e753af2b4802c0b2b64012608006d30055888022100005368817c800c080268f00735c801a08005270131c8801208079b1010a448054080031d0216048078080503501000c803c5a7e74004c3000003d2336c802408319c700096c808ca43a64004208003ad007738800c096f421000010801c0819891002508809e080493d001774800408003770a2ffc80200b7efc0090080121f0115b4800c4b841c0036080366b011f90801c04c39800560801a0501327480400cb79c03c623db400570080125f36ff608080080032b005a20802a6c90bc001e08013490019f08018a21f60002e08005d100605480480800e7d0024b4800654c528004a02347c00520800a99026490801a714f94001807885400180fc7f4001e0917e17000020809a080023b00a8b4800205fba80006,
  0xc0da4007a0801a8900c32080120800c95004bc4813245bc78000c080368f00af00803061f2a00054080006d12aaf88028031cf80032bbb02c001008013bb04874480740800d79008b0c805ada966801a808000e52241788228080163d036948824633e964003008056ad000384800e4cb16000060808cad00e72c80722168b0007e08002e71895fc80540769c400300ba24401140802d610007b48042080d979004dc08010080005905e56080c208614cb0001e48036049ff00046084851d0002348020080010f01093c803c0597f400401e4b0c00900524ac003602ad2000420cc53400ae168c0001ce080029508005a7005c65003c0b439c05760800251060300801e08c52cd00009c809208141d30009e08004083acf10004c8801a0800b990081d4801e0800d87002d68800a26973c00f20800b5100631080cc08007cf0020c88096089d8f700007c800619ffa00064,
  0x8003551303d8800601e8e4004c0801b4101b684800c07c9140062be99e80004029eb00038080421f001180803608006110100dc80720800a490233f0803408001eb010428823008009851828d881ea2e8ccc030216661000c00a9bb0001c08002a5005c58802008023c906519880460805b97000c3c803008208d90002948020c6bb1c00660bff600010080e9e700168080780a52d000860803c65001b0480582ef2cc00b03f3de400a208013ff007030804608000b50800115032dfd002a080009501c170800808002ef08006470071c10004032748001435aef0000a33312c000e08008bd0075a0800a080eacb00117c802a08006f1033c48804808198590003188002080250705b804812c0ca315f000004801c121d04009c08005e70cfe348480080581500c864832a08004d501cbd88078080041b007e18802008003471327b8802808078e500307880120827d7f0006cc800c08009d9015c248038081156f0015c48004,
  0x3df6e8035a0804a0f0042a481f80817ed9001b14802408001990406dc80180802ddf04d294801803bb7c005408064090006bc8210081315700107c80d64ede18002401ffe000140742e80004423cf0001e08014b1010c74801e080022314fe0880300809a550103c880087132e80046d8f414001e0800281633e40805408001b108e81881be080048b01fc0c800c0800de700ad9c801608ca1800060800cb5001a04800c080dc7b0035f4801e0800647027e5880c8989cc801389869d801c8100000d08000c7a13f39000a08002bd0c0bac8012080003504d5b0809608d3d9f00002480240805273001adc801e405c00000608001a50b10e4800c0800a21006ffc80120802c2f0016f8806c08081df00102080c80800989007690807008006c5299af0805a080193104ef8480900804d41001b2480e408000671096ec80ba080028308002f500fae1009c14770800080802a2f051e18801c0800b893d78e0805008001f700b540801c080426100856880c8,
  0x80050b039ed8804c080065b024120803e0800a2160550480120800199060ac0802e7c07dc00440cca8f3000004802a0722d800a808031ed0071c88010aba0f8001a0805efd00029c801c04200c01f43aea7c00ee08165050003488062083350b0001dc8136081cd2d000288805c0758000004080085d010c6880385771c800120803f3d00443c808808163070006e48050241b1400120e707000e2081d82d00077480c0050c94008408000ef00ec6482900bbe7400643b8f8c00140800ceb0712c4807208004a34b4610813c0800b930027a883ae08000b50267b4802008011fb02179c8042081bcf5001e08804221ee84000a08055b700a7a08042086ca0100003c802c0800047145b64801854238400420385d000182320a0013008106d90033008024080010d0800167017f29007a08000f10800277021a8500b2080041b329820800c0800059080006709157900209a70a800a6292be4002405ac540026,
  0x975914003030e0ec0006a386880042037334008e080051100d6c8801a080076d1eebcc8052080095915efa0802aa7fcac009e08b8d0005408301ed000058810008000f101060882282ad30801d6081b713000b9c80244cb31c00342f0db4000e096febf00002081002b03e0003c0829c53000d9880800fc908020a025cc40120083470500037c802a080009701e50080520800e5733ab24804208017b900dff8805a0800b6f00b21480420adbe000549e6508000208004a30190648198085291500010c800a0800305044a90802a08000df08002ab014335002008019810291ec803408000493e55b4801408027d103b8b4808803a14c01160800287103bd082aaa380540002080642100e3188046d92414002a0803cf10036a8801e08001df094d3480540848023000054801a460d00002208066b90022bc819e08000a3076f8082a008004255fbbc081dc0803f910078c8802a061b1c001e,
  0x8012730016a0804c035a4800a466dd80005a0802e2d000a6c802808019db007d4c80180abb19f00000c8086c328c001001fe540021208136f90002a483c6070f90014a08024190200cc8004080021d10500c802033610c000a4a98e00026080049d02cf3c801e08eb30d00005880ac08001cf02a6c08036020574001208e2b7d0000308026084f6810002bc8064080a37300038480a46e5e2c009a080033d03d92080ae0fd4c4005001e38c002808ec74700006c801408008dd01e65c80480e1af4002e08059570012c0824634f6ec0002094f900024114c9800486c5fa8032203aecc021801e3ac003401fdac006c08002a108002e701b3b500a2d885200020080f605003fe0807c0800199023e98800c0f4470002a088055100006c809e0800d1317a7008048117850003402746800ae01fb540032080020b03eb58808e2234040014,
  0x81b1b700077480120801e130144d8806608573770002dc804201b1c80048080097133ee38806e235c6c0228087e06100002c800608066890002f080220268740006080d7fb0028e0802433bb08005a0facec0012080030101260080800805803007d0080341c05a800c608000113225e480d2080006721d33880180890b8000e09b64400640800e170062dc8068082bae900068c80d802869400ba0800871015ee0808a0b7cd40534080034708003d100b8f50064a4544c001e086bad100012080080800d8710fc908010128b50001e3aec6c000c799794016a080b6630085d881486741480030080199700370880c0080122b175638800c080016f080038b0120010098b1bf30002452acd800580830b8700049880fe08001c1018e24800c032da4005a43cc70000a08002bd005ff4804e38da2000080a6450003a08015910fc0cc808c4338ec007c08099bf0001ec80b6,
  0x800c07007074803808deb9f00007480161e92b8005c0800cb905dc80801e0c005c0042b56dc0004072e040001211f364001208001fd0b10d880a201b42c00e408078dd0039b4808603cd6000580800425115ad08162080005903a89c8032187ad802b008bd81d0000a8813e0554c4028e0800ec301e750800614dd2c000808bd54005208016150aeab0800e02deb4001e08269770005d8803604406c0006080128f000f80800a082c0390003cc80440801ca300563c800c49106c0054080775f00039480042df2ac003099447c002c080201d10cf94804c0842ec900003c8008080475104078482fa086b780094b3d7e0002a07182c0002080e903000868808a080bfad00a49c800408041bd0021e4800e1a7970004c086b3800086ca858040820880801aa09cf2c001608000fb08002870d591900380814263001e68802e0526740030,
  0x80cb71002dcc80120808e000725fa17400906a25c4001e0800b47002a6080061339d4001808010f300caec802a0849cdb0000f080a208d86400260804bf101108080ac1a4f18003e074a74004e03adf0006c0801f1b02dcf8801e082e16b0005b48004080012501a04c806e0809151011f38804c0800859a4f880800c11a708000c2821b00042080016708006110107ad00b614f2a0008a0975f4007608006c5043860800c08002e7623ec8805a0809c5f0012fc803208012cd020f308054080064900f7d8800a08cea400b001ef1400220828309000210812203665c011e0800a4905d39081580806bbd00e720807c080105101546880420804e35000594800e4f6448001808057010002c8811a83ec3c02380653640008080085d0310c48004116e140060080015168ce14800ea1494002b81382b0009a0803e870006b48062026b280060605d680022,
  0x80051b47ebf08042080139d00be44800608006f7006de08086080023b03976c84bc3d511c01f2084a0ed000428810602b584012c080021d16dab480260803139001f2880ac08005a78d85b08002080003d08005db04e8450084080109d2c9914801e081156300317880040805281010620800e7b29e400160803037024e58809608057770002c48018aec06c00360a28100012230ab4002c09339400240800259013dbc807008005ab02841c8012080f95f0029b8835008009f5143428832e08026ad00231c80200ccfe43000004800606a04000220804dfb006384809c0800c2f0bce44800e08144910001e8805a08015110029248012080109105c2d0802801aa00007e07aa0c002c08022db00644c800c1ed2ac0030080337f00154c801008001c9153684805c080aefd003ee4800a08015b503e1488026094047100002c81380905f67000014809608003290082a0830008005930057a080cc0a0f74d000008820408027af0490408022165e64003c,
  0x70789c02040804be500437c80b86f672c041614b26801aa079dfc002210001bb03e400803e1c27e40004084759900027c80080800239030cd480120800b6f7820088040080091d1ce61880780802e1908ec08801a0800c73232d3c80163feb08003e0800869025c1c80b20804e7900781880260800af302dd0c80a005cae401f8c9d5b4003808002b3158f2480160800bc30dd880801e02d4a400061f513800c0080009708000a710ba0900140471d000546e187800600800c61015a1885500803a4b000528818e1bd24c0010080becf00044480120802f7d0004f88048079bd8003801dc68004e037dec003644fea0000c08003a1035dc8805a080048100ce44802870caac00562fdfc8001604cee40002082571b0001488076070e6c0062241dc8001ed9c6640016078d50008c087f4a10000388034080030501fa70801413dd98001c,
  0x802a130cfef88088081087d00010880ce0800e95002134805a08d43b7000028803c08047fb00a280806c0dd6c801321163bc0040080012506bfc48018081dee7000ad4806c08098f900c594804e08001eb167b208098b7c9b00142080370701a12480440811e150003d480eea300f8003808013bb0108e8803c3fe86000e2080821f001284803c08004a32956bc815e3ec7b8019c0807d63003a508038369c8000603418c00076083ea5b00011481a0772b4c002e0800b7b467568803210037c00b884c6e400f20801505006680804011f70000c20801acf08473c80ca080312d0506b88026080004f080059908c445006672d210001c25d238009c0827cf700036080da59ee04001e09193f900001080a60801ad7027ce4800608036cd000fd880e008083e90012b8801608008510053ac80a801d43c005039c964001608004c100681080324dbe9400220800199043fc880d29a320c0044,
  0x84bbd500006080366b2a34004a6141e0003a2d21840050080f3fb00024480360382a0023a01d99c00cc08de37900004485880862ea50000ac806c01da7c000a08034810028f8806602217c006008124910001a480028e56f8001e080869900272c80520800b5108242880128ee2c4001208004d500bd60804815b7900008217a00003408003ad07eee88012092e8c0030080011902f37c80240805243001e54803608016af0403e0800c086448002aa2453c0024099e4c002c0fe0fc00160f11b800781b9dc8001aae577c003c080065b0263cc8004080df4b00041480120a7460004e08002e30070bc800c0801997001bb48044176b6401560807115009fb8813208108df00578c81e402eb9c001e0360f0005a40a03400120801607007b4880540805b1900051080120f2d54008a08ae5800300806f0d0017288050,
  0x80448f02083c804e08050c900399880ba0815edb0029e480460804d27006858801804456800200800815006158803602f26401481bfda4040e181d70031808000d30800191208bc1000621de24005c0816d17000a64803005bb2c000c080028d0077ec80280576840020122efc00160802e2505ca78801a080009d06502c8036081140b0029a8806c0800d850349f080240e3bb800040819787001080803007f620002a2314d4013808080150094a4804a080353b0054f8800c08000b508001af046191001c1867c8002c08011c500b1e08096081786100040c830c1d031403d608004cd3b811081580800aab021580802a0e5a24001608000e30165008020029d40006a0ddbbc008a084b26f000048802a086bb6300003c806608002cf03214880420e085c00fc08005d10fefc48008080107900124c80160e0100003208e2a0f00001480129ee958000a080931f00375c800c08004c70f12848036,
  0x80983b00af0c808208002396a1bc880860804d1b0028cc801e0802b6d0005208024080e66f0004588010886548001e08002590890dc806c068964005a721dd0001a44c0bc00702433e4000208003770e4ab8808209ebb4f00000c800c08004438ea0dc801e08000c73de60080905bd3a0003e080089b001fcc8058bcb98c000e08300df00017880de05208401d4019b4c001e0804e350184d8803a08011ef039864800203f680008a0800f6703235c800c0ec18c0076080ce930012488018080d2e3003fa8807e0d113c0494080763d0039c4822c08193f10002c4803e0800ad93a3040803a0806e3b0006e48006080e1cb0071408036096d74001403f8b40034080d2c7001a7c8084317154015e0807e05000b008010080b49d0007e0803803cad0000a02901c001e080146f00a620804a080332500229480520802d3b00ceb8801808022e101d6e880267d7d540052234738001a,
  0x801345001f7c801e0875bc3000028800c080050b03f9e080580800f6b24ccf0800c10002d70076f880440807e9d0005f0802801d880000203011c004656fcd00080095150000a0356c4002c085cbe50000ac807e08009fd724a4880400800f672645b880c80864c800ae01da0402581a068c036c08016c30a24dc8028080995300066c800608178f1000168803c08096350003c0800e0441ac000a0802a4f009030806c0822a8700013880600848caf000048807242c18c001e08000b516f0c880060801aad00438c80c803851c0150080082126cb9c809c08015410281cc80460801b6b006d38801ec23724005008021c10a1edc807073e4ec005a13b3a80066080058104299c80bc02c5ac011a080005908000970359f10004966be8001e1da84c016a08000bf5dfc28844408789000101c31100050080ef4d0006508046179cac001808000b3080010702e7c500120800a3125d9108062,
  0x803dc100d9f88068080065b061d18813c07d460033e08004c700332c8318b7e27c005a02ed80001c08546070001688048096f18006e08009d90392848016080a039006b10800e039ca4002488ac6c00300800313007c5480e2ceba2800140800f5909460080160ff21c00440809fc100040480160801549001fe0802608118db0008a48022080101f022e308006080035505ed7c8006397608006c080425b02c2208038080017f04b1d0800a2aec0400900801d7b0008dc800c057c5400c208069e500b3e08054081d8270001788016cecacc005a1abc68000684cc54001208002ab0821288060030a38002403462000128ceee4002a080015b0354a880480804e9b00058881d403741000cc09cc9c700001884320803835033e7c841008035dd005ac4806413173c00c80800277113c74800616b130001e08026cb06de1c8010080006b0800923025b8500180800bdd0032c48038,
  0xa198880042045644003c080594b00c0f4800a023b98000c080de3d001c20801e0815b41000b7c809e080222b012aa8807208a2d6300004c8012c51f2000160800347080035b00531d012e08011450031488024090ff73000050808a29de2c026e1a63a00050d15d8001ba0855fd90002f4814607d980011808065c50101708006080061f02eadc80180800d03005c4c80240bc874001808004c7006114800e080134908b180805a0ba7c4000c07aa4c0010567714002a081642f0000c080de0807a27000d74806208000610b8f40801c459c7802a20cb20cf0000048210080008b068b9480ca0801777025b30820c57e1e8002208197bf0000cc802608020470296a8803c0e03300012094ec400360802ba3013ca080c608e5021000014809408014e30395c4800613b8a000ba080002b08002595a04ed004a0a1ff800100800e750028c8803206898400d608010bb024768801a08002e302dbcc8046,
  0x811ddd004b5c840208013eb03576880225f5404000e023f6800340801327134370801a0a443400703d69d40002080568d002b28800a08004bd0031bc80c8080a5f70052048054081da5f0004ac80400804faf000f6c801e08076690058b0804210001a5063ad480740801e49003644800a0800089031d108014411c38000a853cec004a080015d05bd00803452d02800023675dc0058c60a5c000c184ca4007e069b10002408002e3005a18815201aca4002e117cd800a20803ab703530480320804a4500212080b20800cf108d60c81c805640c0468080016f00bd3c81fe08033250033608030293c4000120800101035bd4803e08001850263e080284ae4d000140377f800407ba2a80008080080f3a79f880060216340042020278003608006652b9514803608399f1000110808a08086a700943480120804fa5002cc880361aa404003408104bf000354818e,
  0x800bc30d85d880768681ac00542a9954004a5eba30001003e8b0000e56a6dc003c2a3b24016ca82d6c003816028c00c429e9bc022a1f30280046023bec000e09ec90001008000fb02e8f080240800a1f00adb8807408008f93e9e00800c024a48007e08407110004fc801608024dd026ac080ea080016f0e5f2c827e080006711aeb0816608442c00b41ddb34008a081ff1b0001f880ae0801bc50010d4806206132800a229198c0066080501d000f38801c0821ae5000840800208bf6bd00005c80240804f6d000dac8030690c4c002a080399502684080180800af10420d0803608016f900a9dc801e11ca080078080041b00a3b8811e0285540044080259f00e39c80ac080085100942c803827a02400d20800abd0eee58813608009490e379c804a0800e170025488004a32e40006008010b101f3808072062b44002a08005ab0052088206,
  0x80024b437404806c08ba3fd000014803410c20c006e085220d000130804c02ede80020b48638000c818f200016115d040018080038b00a47c802a322e900264080358d05dc4880c608006070256d480025d7568000c08013ff00c40080120800d1f035a64808e080b951000cc0809609a7cfd00000c801a0800bf5255760802808321830000f08030080008b08000a30454b1005c1cdba8000409d230004a290014000608440350002b0800608045f501a1bc804e08d90800160d8edc00148a7b0400668b989800662b8e9c00127ac938002a3829340012081090d003fe08066170f9c0018080283d037fac808806a25400da08003130192e0805a08125d1003c04802e4263900534c6298800a8021e8800b0080281f003bf8801201cde4003a056d60002c118d380006091fdc0018080378d01d0a4800a08333df0006488080,
  0x801d8706398481a40800c5b001fa4825837a67c00120b39a000cc276f18002639946400a20800755ad2598804c08063eb008ee08050083226d00008080066679e4000408409b700006c805608a726700004080360800805037c0c802a080051bc9a400802a0882b2500002c8010080095f2baf9480420800a75007428805611da64001e082204f0006e0802a08038e10009a480b44569dc003c5ba1d40070081b6eb000354801408018c703305c8162080034708004a9014a21033601ea3c0198244fe400d808030fd0597ec806a080078bc82800800c08044d7000948800808404030003e880220802a1d003d44803c092fa8700000c809032dccc0018db807c0042080025101ad4880381cce980004080033d876c9080021dca04001c09b7fc004808099fb0058d480125e3320003c2b3278003649a574006e08001fd5e45a082867011e4032c0869f3d00017c80406222240008,
  0x8009ad0d8630837a4b0f64006c39842c004608d8b80072157d34002a1b3a80004e080c98900066c803e08091f30002c880ee4fc5240032080a757003f2880160de6cc00140800043080042d0e1f05003a0802e0d001f20803208174d10001c48028080018d01b6cc8056080009d08001190d4e0101d21a6b1400300a36afb00000c807a07719801980800191080027703e859001c7126e0001e08222a3000294800208054490009e0806c08004e10bcbd88030220a4800a0054b580278407798028ec026bc00d608017ff003db0803808003fb005cc0802801c7d00024080076d01ebb8810e673464002a080332f00067880080a7648000a0801ef7000ec48018080037116c374802608002cf041bd880340db2d0006208002a50106b4800c20feb4000408050a100669c801e08013eb003810802a0355d4003008006df009cfc80148bd2ac0178080259300090c82a208004c10a01808142,
  0x102604001208008e1013b0881fe08007370022cc80700911dc04c8084c8c700006c8002081c8bb0011f8803c0e9de0001e08106910001548040080cc2b00834c8006080015d0f0bb880200800a9f0eaa58801c08008bd003a20804e0e88e4007209ae600020080016f00f560802e0807a5900029480260a4d38008237d244000c0801ac9001284800e0801f1b019240806408065ad000378800604509c003c0801ab9003e1c801e08010394f7dd8808408000c110a91080c00800f31001a70805011cc5002ee6d96e4004cc704ac0062081bd7b0000b8804037f51800a80801b050d7d48818e14200402da0c970800363605f4007889112c0074080eb5b000754800c71d874001e06946000280800b1b0310b0801208004450063b4801823df24007e460b00005c06713800d6394cec00f819d51c00962dba80006008004bd01244081d8,
  0x2faee80012081e7150001ec8030080f60b005f64800e0801795086758801c0759300042024ce400900800a7b00240c803c83e46400149defbc008a0802681006518806408002ef04e9308288075ea002d0080004f08000b5052201040a08154d50007c4802a080044f003758803c080251300b5a08040080549d00216080320843a470001b480361fad50000a29d30c0050081c079000614801208005e7ae0358805208011c30029c48020306b84004e0c7c880006080268f00902c80041ad264000608000d314cf2880ae17502c004e08000c10140a0806278b294005408004635fd04480488249cc00424740a0000a0802ea30062348014393c1c009a080016116c530816e78c59400f8029f84001e03e13800a208002bd01000480341adb7c00080810f79000e74803403e64c0024080049d061a34800c161afc0032b13280005a03f3040090,
  0x3191600090080050301be0080420800acf57b5ac805408147a1000454802e080045d01ee8880c8080015d0800557019d490298080535d004158858a080c6a90016cc80240850bfd0000c480520800d79002c88801e080041b021f0c80360803cc7001fb0802c08d5d9d000038811411e6f00018080789500d42080044f4ad80012080016702259c806201a0f0000c080018d080037301065900040818af900225080740889c4d000028804e080affd0046c480060c4340001c1341a8007808006b900d3f8800c080011948ca80813a0806065003274802a40b0c800160800e6b04e0e4800808020b9150b6c8016081090001e08026c300093c8026575378001608042cb01ebac803208026c90017d88294154c10064008ac45f00009080448fbda80046b585c4000803bdd4001e85d510000641275400240802acd001e14800a087ca11000078800e06de440040080650b000dec800607e1e0001208009c700c87c802a,
  0x488ec001d42133c800160800fd101e27c80181ebe74007a0800049080008b25ec99001c10000b3078c90801e08003e54380e480ae0803e2f05fc8880a86a231801b8081afed00101880483822b8007008080ab00418880083acb580064080305b004ad080981907c000581bb550004203405c0006286380006c124908009601c5540006b1eb500078080bdef004680802a2b488c008408112370009e48002081c0370003a08024080a7d700525880a28bb29c031c03b334016e100380000608001f7052134801e0344b8001401dbf0005408002331b8b58806c072b9000ac12b11803ce0800e95001bac8034080470f005b2c800e080034708004fd00dc5900060378d4002a0814e670015e8804e080072701e33480b808043e103c9cc80302f08740056082ea0002a0800da300341c801c0861bb30000cc800c08002e708005cf006f55000c06678c0062,
  0x8a4b7b000074800a04bcf0004208001b161d604806c09447c000c6df8e400d4053cec009c08a245d00001c80b8082008d000c9c8074128a64000c141be400460801f9716d28080a2087156d00009c800c085da5500006c80381e5a64000a050be00234080108713942880ba083fd030001a480140800fa105b0f480fc083d4ab0005ec804c1dcdcc0002083362300011880900ce5a800dc080363b001b908252090bd99000024814c20042c025008009710b351480080f4d44003408004a340706480020227a800b4a1ba900024080e2ab001e28800c65c0f0002803b640007e084883f00039c805a0ee950005c080015b03eaf8801210565c00a60800653016f988074080327701310080a0024540012c0818017000708807a0801e95016ebc802862645400740808131000a0c80541e997c002a085368900034081da08000c712b02c8114080122303691480d2,
  0x3403800f60c24e4010a05a448019e0828ec003c080589700257c80041304040042c96d980018080063d00e418803c080042d00c750805c0802b550009f8804208014b11f3e34809a0804bb5038340801a1c80a4010808024af00073c803c0820bc100009480760dd5080008080c8f90004888016080017b02cc4c80c64f6230027ea8dc4c01606b10fc01da748aa00114080177701ace8803c0800a85008ac0800e18844c001c08068bd000a7480960808341001d4080f6080012504758c802008005150cf9f4801c6680340002b52548000c08014d50263c08030083703f0000a080ca079e6c000805080c009005209c001c0801d410167f480020800139017c60803c080119b0064e880ee0801ad5065ebc83800808425000824805e8d9b10014013a8900082080221b00c18c809235e048004208000e5074174803c100013701159c800a0be7e8019a,
  0x801a2f005b3880740800283026fb0801e080033b1a3b5480242421bc004c03fbc400266719f800160800335005244804e080004933e94080500800be12421a080664dd17c022e080009d02c31882f2080377506236480260800de5069cf88096100005306f2848022080023300b808802408004ebd6ab508020d4fa1000e408023f90040888018090ab8000a08001a3023ebc803820752402ca08056150059c0809a11882400240bb02c007e080005944c3e8803c080007115d290805061ad5000660916dc00100804e7900924c8006081fccd000558809c080029332dc00805008002ef00bea080a2029a6400460818581001290803e0664fc002e080019108001eb031d59010805e90804a008022e50432f8800605efe4001008001df00e40c801e0b8b00000e08057010003dc804e4a948800100876a800140804031004c00800a037cd4006e08003130070f080160809eb30006cc8066,
  0x278e880046080156700435c80320801279003268801c0963f000260800f4700436c802a08058d5005ed0802e080033700e6f4802a0b81a0002008004c1066ca0803a0800d3d3e349c80841216ec008008006bb0063748018080086900898481cc01b9fc01440803aa502661c800e080264b00ce3880520801cf3007dac80540800fa70082ec811c0248cc01509a66dc0036099d7800580769f8005c0d3c000006664aec00ac07551c001e0800a615708a080a809a41001d602bdb4015a08025cd038190807808010f1277740802c08004ff071dc880044f1b20001a08008e10033bc8054402b24002a088c7130000708072072be4004608001eb08002f500edc100c228718c001c08002a10c49148002080025701b500814a19501c002e08000d307b4b0802ab686a4000c0800d8b06b214802408000ad08003c7040bfd00902c7da401e602e5f000c0d6b2d0000c,
  0x8a5d000360802903007a4c800c08001cd00b03480363903c00002c1384c005e080302905e08080240c9c48005007f7d80030907898002205f7fc00fc08bd040006081150007208060cd0011dc804e0257d0009e08cb0fb000014855008000590439a4803208095cf0036b0801c08001b1aba878802c0800607002960801203774400360f4fd0001008004cd01b21080f2085cd1d00004481480800b510376a48012082b4390000d880068871cc00120809c230002b8800c080570b0003f0800e0847e7b0000c4800c080142f0482248028080031d00dfd48012080145905c92880500801c271357488018081b7bb00015880120800c410325648018389224001808021c103fd0c80d209e7dd1000010801e082252b0008ec80420835cad00007080224f440c019e080457f0003f081dcd9be1803d6080152508febc826c8abe0c004e0800e2f0017d8800c0828e05000140802808000fb9e1c90802c,
  0x5fef4000a080139f090f788038832b58002408001990588708022053ff40024080547100be44806008011630602ac80263ab45804b40c9b7000200800067080017505015104500816ab9000b50804619ade4001a0800ae50ac130804608001f306ab3c808a0800c3100513080200802159002690804608006230565ec802c6b2edc003608019b506760080165c57f4003c08002bd005994801e2249a0001a08001a5033d9c8028080363500bf7c800c0800b896ba27c80145d943c00de0284e000100ca080009009ada000440801ab102dce88048104138007e2ca34400360800653006aa080960808f9f0118fc805a080065b00710083a20800e750293d4801e0851e5900038080280800d1f15c270802402ed8800302423580024081f7690000c0800610e4ec001e080026513c068803005eab8003c712ce00002082e5fb000064803008058bd001424802807c554001e,
  0x926cc800460857c4001e51bf400012080033b1689fc802a08004252791988024090600006e180000b4d61c481e4080085d058fa480a49d28ec007c10053c0006080060722ed50800c041f28000808027b300069880400cfa38000ca384b00086083b285000044800c08053ab01ccb480160800449075f00800208009e32d2924801208002c5329e78801620316c00aa0868a8b000058801c0808f1d00c660814007702002380800355011c1086bc25a038003a0ab45c0012081190b0010e0800c0841f8f0001088014080370301dc6080061d4b0c002e08108a70006a88018080040f5bda78801828f218005c08070510044e08024080025f5c92488036080102b07b47c8024297b9c0012080c5470011c080060bee2c0090080202700136c805e0804b65010ff8801208046c90065f4800c08006f1026cc48008080083f44ce9c804005250c0012022368005c0804d410002f0808a,
  0x8c4a40007e0802fdd002d7c8054080151f017f2c803608243190000d080fa080118d01b8ac81a608005cf225e30849c08026c300436880a833d248001a4085a400407f8b94008a080098f0cb160810e080007f0260ac80f20809dc300b560808a08045a300067c807808007e116fe2c803a0800cb90ea6488060080a5e90003a880260801b250b5dbc80340802c7700423c802c082a8590000a4804825042c0028081716d00263480800800503b8d02480060800f4d2e6010802855cc200012088ee4003e08031d5038200805808d4443000030807a080f4df00133484ba0f2f88006813ea58000c30ca00000c0800e35089168804c080326b000cf08038080115f3f2360800420fcb8001808031030004f88030587c5800304410480086080050b4fb7ac8076092c70014c0801039003c988006c5cb1c000a4c8be800600800e59023658809608266f300084c81d0085365d00003482681265ac00aa,
  0x8000130800059358975013e08001df4cdbc8801206ddc4003c98d3240072026bf800440800c070e9c00805a031574012a050ec800de08403a500021c828a080433701a428829408001d305050080289150f00026057b2c00280c9ec400b0217f9c00180805f4700352c800c080080f2a798480126bed08005a4bb0840016081e4db0007f8802a02889c00560802e070283d8800a05a06c001a1a39e000040b4378002408023f9008910804a02813c013c08008e900243c81fa4f993001180800a97305ca08036037614000808003a900bc6c80305ca38c00760814c45000a9880ec0800161021b00808803a6b001bc04ba3801aa3c7d6401402004f400a809ec540054083c9c0010080090539cfe4800608097cd004680800602b05c002c08014990142f480820800b2d0095b88008080107b16c28880121188340012,
  0x82f54f00025880a40800679026500800a30d8fc00440808cf300560c8006081088b0022a880726cac04003a01ef000008081832f001f108018718ac0003a0803be300cc9c813a08061c700aa3887024da60401ba080001708000c5335221001e0807eeb0130ec8012080033d0b8e0080240811041003a6880620803cd100127c803052d4ec0040080085f29f67c801e4cdc28001808019b50008b88002080dc850026d480189560fc0010471d140008058cf4002208107b7000300813808024a10ae57080440b8bf8000c08001c90198508004080005308000b50a447900de080049300d3a480300801ab9009fb48036080e7470021608026080030501eeec8126080191b004be8832a05056c030069a174013608000a30280f8808c167d50001c080b27b000258801e1ae5b40014a383c4000a0c4a40003c07771800361959b4003608002a18d5910800e0d6ad4000c08fda2100001c801c,
  0x8000d3080028d0b624d0018080006b08003c7025fb500781cc5bc009c02326c021c080044914986c859a3ffe60001208123dd00176c801608070a500dfb080266ab874001e09037290000588060083e7af00018880340809b93007da080a4080b1730002c8805ec85bb400540f87cc001e08af2e300001880ce08030910022e48070080013309b58c80142f13040076571fc8003c08008e90416d080720290c40026080046903c280801c08008053e87e880183885480084080012508004930156f1004e0cfccc0056080058f069db8807c08040f70021f08012082e37b0001a4801e0771f00008081314d000160802e0802aeb0010148056080165500ad988058080025702110886600ac788000c1d46f000d2083adc500045c801e080035901c230806208054b30003d4802803e6ac000808107c0016080003ddb2d6080200800eb906f0208006141de4000a032ac00036080224b006b648056080032bc2bb588070,
  0xcd1565000004806a08001c116c680800c8258e8002604d45c003c0802921000b5c80180800269953a34806020654c0006d3631800b20877779000114809e1b005800303faca8000a082403d0000cc800208020e3000f50806408000a70552a8802a080406701d33480980823b850000c480ae01e608009644fb64007e2f4d40009402227800740801613025450809c08001c100d19880a6080d4950001a48216080229100750084e0ae8c40001a0800599005b9c8018080424304f0cc80060a4da690000108018731d2000ba0e5d5c000c09387b100001480280808bd900227480120807267000a20800c040e480012080215f00f984802402895c0006080055d465870802a0825bdd0003548138199f14003c08005bf017cf4803058d7cc0008,
]

theorem S0 : RSFrame.seg 52065355000000 52065355997102 0x410400000110500114000114101041455410455451554554550550515455555555555554514514510554554450454514515515514114515555555515515554554555554414555555551415515554554555555555555555555515555555555515555554515555515515555555555555555555555554515555555555555555555555555555555555555555555555555514555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555515555555555515515555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065354991808 0x0 D0 7637 = true := by decide +kernel

theorem F : RSFrame.finOK 52065355000000 52065356000000 52065355997102 0x410400000110500114000114101041455410455451554554550550515455555555555554514514510554554450454514515515514114515555555515515554554555554414555555551415515554554555555555555555555515555555555515555554515555515515555555555555555555555554515555555555555555555555555555555555555555555555555514555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555515555555555515515555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065355 * 1000000 ≤ n → n < 52065356 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065355000000 52065354991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065355 <= b) (hhi : b < 52065356) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065355 52065356 RSData.cov b hb hlo hhi
