-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065181
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:36:45.579945+00:00
-- url     : https://prove2.me/submissions/8cfa070e-0e71-431d-9dd9-dc62c54c7f8f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065181. Every even n in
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
  0xa6f80001a0800ae50a45dc805815e87400200870b290000ec80400802f0b056bd480180800c9109c7ec806e0654b000640f2478007e0f6084000c0803347003714809e0493a8004014d4380032309154001020b20c00061fa208004e76d334005c0849e010000c480182061d40048080137b2383f480040801ca511febc80c608002f9018300810a12335c06ba0424280064080006d0ab630801808001610800239010f8100320800de500335c8090a8b8f4000a0cd5a800180800db71d7be880420370ec0018080a22300bf64800601b498002c0817639001160801206ed34005e080368f007740817a1b2784001408035ef001924801e0806869001688804c080048117b71080180291600066893acc00261ee72800481ac24800642943f0006008007615c1930800e02c714001e08e7a8002e1868ac1622,
  0x40848c001208009f5001c68802608030370433dc8028287ea4005008045130413d48028080024100a9748008081aa53000c14801e30af1000660639ac00280268a4000c164b14010a059908003604bb44005203cfa801501cea0800da0802d71037f7c807c08590630000cc81e80800337024acc80ae080007f080036d089c01004019f68000680339b0006008a868f0000d08024080016100e6a8839608186cb001abc801c0b5eb4002a08013df000f30805a046ac4002415e4e40006c51738001a06c28c00046d647c0036080026b02a9c0800c3acfc8002006b25800e28e6d64003208002bd08ecc08180375bc0020aa87ff40274080015d72735c80321da0e000ee036024001208039bb04eae0800c0800fb300a0c88012080d7a700011480686a4ccc0024081233700181c80100821f19000b4c80260804549007fa08010,
  0x2bc460003408000a318f1088012080cb99000834803606e928000608005517787c480020fa0d80046080075709a7ac803c47ae94002a081a903001ec080560535840058080cd57003ce4801805cb4400440805435035714803c080652f01651c805e28c75801269d721400920800949002ba880107021c80030080085d002ec880e608011a50725e481240838ec052283cd30008608030fd01f9948022199260002a2eb66c0008080031d26f09c802e08033c10052e080200800607875e608004082d121000108800808019b1044c48804808002830225b8801e731494001238c33800460d2bac00140c905c00d8173ac400160803ea1009d08805a08a2f1f00003c80bc080aca90009ac805443013c007870dd4c021408098f9002a9c8050080010d45f1ac807c020fac032608013f309d9d882260970ddd00000c80560800175031600c07c33c378001e,
  0xdf53000200800ce30c0c1080220800f530017dc806008101f9001dc4806c254de4009208008292d0d30801c08320b7000228805a030e3401e861d44c026a2c6d800010083c7bb000420803c1000061166038809e025354000c0659bc007230c170000a0800065080049d04005d0056080037108004c10134b1007c056778002425911000aa0800eef20e0e4806a08002390079688044050600002895eef0009c04c848019a0802eeb07bf1c8082080024108002c50315c1007802679000540800c83451e78801e08003010155dc802a08d1f800020800c0b008a04800a0803551007e0080500818ae1000560802e02e14c003cc13f4400021bb548001252012c016e080049301730882c40827bbd00080084fe08018ad001ff48076548e38003c080c1c30003608018035370005c08080ff00216880060349f400180c95ffd00000480b80803841001ddc805a378888005c,
  0x8033f100c75c80b011450c0010031a94001e08001b70cc97880600807d1d000e88801e08018c100e5ec802a080b8c10036a880622be0bc004803563c00304a8abc00fa08000e3080015b05fbe101f408013c300656884e4080112d017c10815c08007cd00421880a40804c010160f080043de88800320ac51400060533d80058c52638000c8ec1100024028578001408006a128dfc08016122a6c00c002c4e4000e08034130010e8807844f1980006080079d012254801ea9c3c000280803eff001f50801a19bd4c005e0801039046b0080e608077e90017ec805e0805d470004f8823c280a00001602667c00f80803c850003d48180080647500029c800a080724300075080380605e0002a08028750043ac80e208000a745cb88806808016cf1f5c68802a0807d8d005eb4826802c4fc000202c3f0003a052f4400024d8e2800ac223c800018,
  0x8003a1a830f8800c0800bf5565ae080460800c6d0025bc806208006f10054708006022e4c000a080044fd90b90800808114df0001a0801049fc80000208003353369a480820a38180018c65aa800680800fb300c65882700814e430013788154b6907003200400f0002e0800af30077ac809c14a534000e0323000016080a45700029480fc1d8f14011602df50001e08084650001f4804e0baef8005e1458b40012100f68001808010690058688054080921500042080240800443007638807e080293f019d34801436667c007043755c0008197c9c0018080122b04659480180940b4001608189050017e880140817b850009b080be0ea6b400e60dcb6801621e2adc03d20801ab901eb20814a99fe5400a2adf2480058088cc80006277c4401140a25f4003008007450683f48002051440005a08046d500bc8c801c,
  0xaa29400012080febd0003f481740fdda4008e08070ed0051d8804849ace800260800599002a8c803408001af03d68c807e033978003064486800240805ba30014708012080430700a3bc800c03f51c002402925c00120801ec70d1a48804aa02efc001c06b5bc01f803fec4000e1092700060133090000406685800e00a2b3800a804107801185ed7d8026acd69bc000c08001a517eb0c806e1a2160007c080094f0486a880380805273000de8800c0801e170ce4208010088740000e027ecc002e0fb95800740aa420001201a744003c080224f0022e4804610000112515f8800c08086ef005b20840ab19f940048084edb70000dc8058080005303902481b00804bf700da3480023486f80046080085f00546c814c080e76b000814804c08001330265d48050082930900008c800c1e5fa4024408014990a58c4801a,
  0xc9b04000300800e870cd1a08014080221b006988801e08003135c584c80060802047000a7080160800265037884805c09eeb4000c0fcb2c001808003e527d44480040802b970364bc80320805df10016e88046d551b400440a51cc009a0860d55000030801218000073358d4c08c1b1bbc00060800a751238c88022081e697000114803808185cb0005bc800608000ad080024b05d4e9009608001a5080025f017975006008000a70189d4805a0b9b18003a08002e7dae80c8020288944003408008691e72548044083f1eb0003ac800c76f40c003a04f998026a1806fc0068056b4c001c6a584c000e0803d3f0073c0803a080bcb70002f4807a14b8f800e4089c01f000070816e1dedec037207517000340204d8002a08085db0075fc801a0803fdd05cda081ce08004cd00741480160802d3b000a08807808023dd00229880060804291022704802c01dee4002408002dda4d454800a081ad5f0007f88014,
  0x541bc01400f3c4c00340232bc003e1e7cc0003c0735f800b20c6f0c00cc080e933000984801a0a278800c60800f59001c1c800c67ca14004808097330005cc806c080380500a7bc808e308070003008000132a05d08036080002b7cedec804e080010106db18807805b908006c080003d42c0c08068080253d037e508018080166f001c4080c0081db6f001540841e085d62f0000cc802c2090ec005a6b9df800160802b6f077934806c1ef33c0002080223100659084440801b7f02489880240801fa5160e20801608000530800371124e55000c08a9b4001a08002b3006548800409d320000609b5fc500000c80180802ba90035048044d874bc00360800f3100d6f0801231772c00460805a29004d40804408012792239b8800a03dd4c01260805c3300a4b880440804d6501ed30803c08003d1005228807e080d97900043480161916d003d804050002f4035ef802ac,
  0x7ae900028080ab9d000b40801e080acaf00cd148020080038f381d9c803001b2ec003c0801c4f0bc3a480b8087f6c028e084fa09000120804a31b5bc0010080384700080480e00801a2f063134802a0809fdf00185880220802cef0115a4807408015410b77f4807c08000c51047b4802a08010bb1db3208014080cb09003ae880707ce258005004e7d803220897ec50000e481208bdb2c002a0802e010019e0804e255c3c0008080edd90026d4805401a534000608004a905d34080660a586c00ba080009d08000e5020601018a085befd0002dc80081307a4005808137b90000fc802004ebec01d8098c34009208001b7021b0880be1b087c0002033ab8007c07b3600018080f1550014d0805c644948001c08001679a6980804831c3b000206eb7f0002a080067900cc2c800a0c9af800da0803d85019a0c80ca89af0000f82d8dd00258080c641000ee0811e,
  0xa2960900000c802008000e5080021d016cc5000a03e67000180b30a0003206f4f4002e080005307986080020803067009b0c80603a3c540046080094f006b7080421dabc400300d6a9400240e43b4006608003132234b880c008002f5007ab8801a0800107078964802e0806c5b00058880d274dbf403ba08001b701b39080fc0803dbb001ba88044080623b0002f080180a1f00016002e44000360801ba7004794800c5ee69c002058066c003008001750e06b480e40898ed900004c826e274cc80066666024005a0801ad701a8f8800c0809da5003120804a08027a7000914800c6e14dc00300805111002254811a081bae500172081c6029bd4008001a5dc00340809a7f00026480f00847951000084804421c95c00061bab3800b802cf5800bc78db1001300800949008670803c080008b0e5398802c0205a0000408118bb0003188032185b840012,
  0x801345012908801c080078b12024080202d640000fc0800e570cb578803a078b7c002008114c500013c81561a48a8029408002dd080032b01df81011808005cb18789081be08de3790000648156044f1800c008002332d0548800408016ed0562e0803208053b9001a8c802e08004a3010620804a3983a4003c04e7cc005e080028127afc88024080018d02013080420801c8101fa94800e2109b0001e495bd40010083921700039c80e408032170888cc809c0802861008844808c07a194003408003a90a8d2c80440890b6b0000c480100801afb00e88c80240b92bc011a0800b03007470823cadb23801260c7ce400960445400022080497300186c812c153b04003e08004fd0058b88096745d140168080481d00b704800a01a8c8003c3c3720000e5a6f1c0016080648501d80880200f198800644bdd70001e08022bd001e6c8078080bf33002d8480307f056c0030,
  0x8b6654015c080762d00429480464618e0001408f9c800100805a1f000318805a0bf39400688effac01560804f8700228881061ae38c03da0800223101218801608009fd001914803008046df00df2c805c080047f0c996480040800859080099b001d950218035c3c005408287c90000c480307ae42c001208006f100e6008016080044308006d30049ed0038050e7c0052080efc50012c0801808043eb000450805a0b9d6c003606d77000c809a56cf00002080160823afd0004ec8012080031d0655b0801e080010702d36c801a080135700d2208042080040903963480a85af13c00b40f7aec039a08001371486b0820a08066e300024c80d40ec63c012a1b7e600156081af6500009c8014021acc000a080156507c518801e08022730272c480180806511016b9c80145fe7ec004819cf6c000c041cb4000a9c889800140ab4400012093c99300001480a001acac0032,
  0x80169f000f3080a4080115900350881ea0aa39400180801a21001d948012080b98d002ee080549442c8003c0c32400014477008000608000bf0e7554800a17ee180030080b119001038803c03b760016801a070000cbbf96800680abb9800c60800833010aec80306b1fac00dc037adc008008005bf00af2480c0080018d06fa5480a2080002f055300839608012b544ad7c810e0801025260d6881ce3a9534002805340c003c03d5b4000c83928c0024081387d0006cc800208009a3342e3080280800a978b8360802a08036e302b53c801e08a0f000302e24b0004269705c002401f584009e080019903bb48804c02d8d000240807baf000c7880720800a3dab96848042046920003052290000d467e4e80100050118002c08480430001008022303114001a1b92c8009602287c00760811e150004508026,
  0x80001d08000970f40b1005a02a33c023c3b0464034008021490065dc8072080038f0117c0803e0803925007d8c801601e5e800240800d81026df0803e080076101b65c804e080307d00080880227f0884005a08006b90069c0800cbc8e48000e0801f49001454802408005ab1fc094801e080045500afe880b832503800840c111001f212e6dc013808c640f00003c800808002cf00c73480ba08006df0022e88004c8d270002008000fb08c05080120800cb5841e5c800689a740008208789fd00006c800e0a2920002a04df44000408000a7080032903fa2d00140800e4b1238cc803c080893900299c80d608001df2e603880b69c24bc02bc2f1c3c003c08006073562a4802c088846300002c804605a498003808051f50022d883960819f750000c482260801ac90009908068187e800094080036d133b48805a58cb54000808675790000f4804808002e73b2ff4803c080412100e344801617b9e00048,
  0x53f00014a11eda4010c080ed11000834800c10eaa4005a08074410003d8802608016d90b09b4801e02ad0000340803ebf007ae8803e089e3ff00002c802449451c0028080018504716c802608503ab000308802e0802dc700537c8092082ee95000398805273d064009ec5bc2800300a76d8002a2c2694001885b3040004062b2c001848426c002a203958018008001eb048d68805c08024f701d15080f408bdc2300004881c2080150b046d0480540809de7009fcc83d80802a8b04422c801a08016b500c848803c08005c901e940809602cc3c00ac318774000808004cf00705480220800a8b00157880080800d2b0aaf78801e01b47c001c080328d00876c808608021a1000958801001a538002c68962000820805003000b64813408180550006a4802848a8b40080387f4401b00800251b2d4dc8048080018d01f78c803a08002f502e2c08044080279b0005f88034,
  0x6042c00505a2c54007e08002a54161808052042384001208036e9000bb88014780d70001e0e79dc005216eab0000808001bb84b020800c051ea800a80bfc980046080075793e964800e3271d0002e18f18c0008080033d14f4f4800c080042500abf48054080038f0192dc80760fd668006e100002b155c24800c0208f4001c080131900ba0c80140801ce103be9480060f77c8004602312400900537e4000c019e6c00ec5b61d4019008d39c018e56e9c0026e4d126401d0026d34007c0808e7300036c80600803daf038dfc80420801b310008e8807208000fb052fec80180e3cac002001976c005408039cd026074800608000e521fe8080124083ec0040080006d031b548024080115f00e58c80680806f0d00745c802a0802795002c9080100800a851ac7f080a208010f100dc2c80600801f39069b4c802412eb440602,
  0x6b6dec004225a44000340db9a800480803bff015f48805008025930010d8801c6a3c50006009ab30001e080008315b2d480c0812e8c00c60199080068178fe8001648fccc0036080013d244b00800208006f7042fa4807806c674002206c58800067cf2540050082442100071c807002451c00480801feb008cf48018080010f6192e480b6080363b000410803608044650020cc825208359ff000100803408007270092b8801e21ad7c00a408001514404c480c402dfb4018803eb3c003008000bf012ebc801c08001072d413480600803b2d00e9f4801a08cb90007c6dc2d8002608027d107cdfc80b2080032b8e79e880120808ad70024b4805c08001cf080022300a6cd009a0800a4902422882b20800cc70481448008080016f01a69c800c081caf900014c80181b5c8c00420cca18005e9695940084d0f32c007a0800115042d4080a6da0184036c,
  0x804fd9008334804e4e4da0005c082f591000068806c08010a300d430801e08023950256848012080030103f530803c080187d031d18803428677000860803c0d001c1c81480802f7d007a34818808426dd00049481f0040e0c00a201f4400032080044f00388c802e08002bd01020080560808ce900076480420800bcf002cb0803608002cf1ff6048030080bfe30003a48034068d54003606dd7000660800de7005d0c8032080120d2dbe00805808026530030f0817c080b01b003a5881ec08005150089808148080285b047a30801409eb9d500000880dc0800377071f108020080038b02adf0808e0805fcf0004d4805a23400000240800ce30033a8804275fd74000808004b14407bc801c085e82500003c800205460800483bd2780004029d9000060c44940096080ace7000198802408f250006608035650004a4803e7da088014a0d638403c008071db000c4c80240c0b0c0226c82da0000e,
  0x8005db00f408802c171d90001608e1f9d0000248060080c12b006c0c80120800a390239a080060ef07c005001ad9400d0083d1c300024c81ce4c027802a611d7a4002008bf55b000034804615f2a0003c080002f09e5c881262aede4028e0802c9300df8080a2080d2e900546c801405a6c400181656a4002409f41c00300c668c0012080012508006ad019bb9002a13297c003a080904f0004b0804a0314bc007e4f13c000a231b47c00a20829201000178806a1a7e1c006203b96000463824c400680800b5d02438c80de082b871000a18808a019cac01cc03773400a2080003d08001011178b9002408077e100fff08044080dfc30050188244203ac0000c08003e52587f88078080063d0373988066080006109026480260802b1300212080d6107dfc0234a7312400de0800449005eb0800e1baba4000a1ecd20000808081430026b0800a,
  0x803259000ce881d2ba4704009c19dacc0086052a20004808002810800337008ed1001c080013d4e9618803803c35800401806d8005008004fd0e57a8803408076f10010e08020081d93f0002e0800a09c756100000c802a6cc318004a0823c51001264804606bdd80074028130000a1599b4004208002c50bf928802001b208000a045f0c0002d3fc0000780829467000170802201a55c000211ad78000a0800d2b0050dc803c08001af080024b0229d5009e08000970431008646080440903e07c806203a8d0006a0800469075dbc803e081c7c90000a0803c0ad31800120be784004c08183f5001e9c80080a4c440012054808004601cdf4002c0267f4005808015c10098ac801208016e110b6c0804a080ba1700787c81081e28cc0028080bafd00660c80181cddcc0014087ae1500010c801c0ac1ac00440801940106084320d0000788030,
  0x80036d0325c4801208003df24383880280801337007cf8807e0801091027054804208018d902d8b88006080066500eed48008cf646402442ee594005a17c4900020080065b0964108084080127d00155880303b2e28009a082be250001ec81340546ec0052058158008016b56800645ae940003e080f7090036bc81500b5d740660449764002815fcb40012037410005c723608001c5dd68000140248380028080018502c178800e08023dd0c49f48004420e7c00ae0811da7000648801205e0740012080011908002a1011ac1001409c5a5b000008801008fbf8001401a57000a80800d3f81e780813e020d8c00ac080747b003fb480140aa7140034080741b0002ac80543e52fc005401a04c0276810ea00008080096b0b79d08018074420002e0805149019f1480020800655008bc080b408001510800611014c4900880800a7b7023d882c0,
  0x82e62d000308800a08017a5001884800e0c0a280046080368b00108c80f20aad14d00000880820800a3d18ff6c8062080035503c2f0806c0800a9f255c88816c51eee00018023f700014085dba5000068805424e560002e08007730c3e04854008058c015c080029502bc8c802a08074b900439880380800bcb01d6188006d1c17400223003780014d387d0002a0801613001c34803408013f304d4b4807a067d600064af9398000e083b1b50000f4807e080438d04d180819808019ed0520f0801c0807af90086888080080327b000568801008000e9080040901f00900080802aeb012938809408001910a17c0803208b6b400b20802033076e18803c6bbf8000e008002ef674fc0805208001a30101ac81080819f3900057c803e02b7f000540d3868003c025d90046075f63001b6082b9b100069c80d839e6dc000c0844ccb0001a4806e080002b08001372c9de100300801c990235c0801808025cd097910802a,
  0x3ea5401400243f4006c0e23c40012028a0800280962a6d00001880183a6e18005a08008211ed9d4806c0800acf36e73c80f204ead8019808001613fbd0880160d764c00960800c2f0bfe80804203363c01580800aa901a0d480460801273000fc080985b511000d80849af50000a0800c08053fb002e4880280801f91018288800c08142610001208006080186702682c805a080580f001fe0804e22a18400c20bfc800052080277300266480fe09190510000208370080001d1c0e0082300c1a60001808fa05700001080e408000ef078ed880900809ded006c68801008003370fa398803c164310002c05aec8005a080767300022c80b2022c80001a088a15500002c8046055ec0002a0833133000474800e080e2ab0013308030745b10000a0835dc500024c80801a02ac005208001f3022158803008003970075a8807a1fc4840078073a2400460809bbd0008b88038,
  0x227cc002274ba28003c080010f011ca0809e15f94400280685140134080014b0264bc803a01bc4800500803d21000c3880100a8ac8006014abb8002008052b1000d58805a08004d500e2348102080290500eb0080a259df0400761648b00002080d64003a03f0480080080153700fa188016080096b092e1480020800e4b001f48803c08002bd0469f0804808020b1003860804c72e68802a608008cb001d7c831a33ce98010611a9fc009606d6b000140e1fe80040080587b007f98801a104cec005e0800b2d081528800e080215b0777c480102c7c6c00660805c6f002670800c025128002a0a4964000e0848ebf00006881560800035080018524791d0102080085102f94880e217ab1c00504ebd7c00282af17400240800581032334805008018350076fc800a08001a50f7a58803e04ae240034080013772195c8284080070922319c80f4,
  0x2066a00180131760001a020e0c001e01ded0004c08018b9008a48806c0805a77000540802a14175c003072857401381a6e2c006208068ef00033880480800209027a88814e047334014a0800329016038806e06445c006a067548001e56ddbc000e08003cb00e450804608004ff073b3c80080800d5500b2f4811e08176f50003a8807e15521401be100001f21d540800408002230a15088006080009701abbc80080806b9f0008a4802a080312700057880a0057cd8005c035ad00030080758900bd10808208037df05157c8032a4e5e800de080c83f0004f48184080015100f30cc13802d0fc02587b09b4003e08000fb021538805a454f64003008148fd0019cc806c0800edb00215c801c33a71c010e5c0e380006080018d08001c1035e150032080f0e900069880ccbaa420004802b9d0003a083b7fd00015c823004eaf400be9efb8000f2,
  0x80352d05d63c800208266050002f8803c080644f00082080120805297000a7c803c0898f5700003480661cde7800120825efb0008b4802a080aa5700028080301d0de0003c0800b29003758814213e62401ec080351d0028bc8402081219f00022880064043c40014080024b2423fc80ee207108007e2118cc000e080ae71000160801e1705f401725e1400007e272e5c0002080000d0800133259901007208a34c3000044801807e3bc003c02677c00283a76c4000e085efb700003880123e704c009a08f130001802d480000e01c0c4007e0803fbf00096882e60818cc5000ec480a408009f51164d48030037444000c0531ac004601fe90000e08022db111fa480f0d78054001e06572800cc9ad68000ba0ba104014a0196e8005e401b74009e085480000408031ff004788805a080c18d0006fc80b0022b140022,
  0x810ca90006e4801e080089f007fc88020038b58005e0cfa74002c4c433c000c0803bad00053c800407f5cc00240805803007b0c802024ee6c001e147fe000700800107179a00804408029e3004b38800c1ac4e0007271647c008e033ea000da08280d30000c480ea08449f90000588192081d2fd0002b480be1ff18800d2a33dac015c0804cf30020f4803e0800f6700c820806a08003730129e483f2bf0248003408009c70537c0802a340dc4004208002a5b276b8800808002410df5b8806608003715c7484801808a9bd900001c801201b17800481db9580022b5929c0002080081506da6080b202e80c00fc080041b00416480d2080139d115260803208276e3000064800a08005e701f608803008000e508002590964c900600800c8302e2d8806e0bcfc77000004807c08009590723fc81aa080b82b0004e0803808025cf0028f08022034284004e080940100489080740800f590038d88046,
  0x8023a700e5a48038046b7400460801f67157c6880780879a8009c5d70800050226d60006408008f9007bd880366d56e400363dca40006c035c28003008005150db2e880360927cc003e0817195002660804c0837469000078804e08c98a500002480061feea00030898380003e080373f012e8480106275dc00b40800a85025134804e0bc460033608035e703b2a480020802287001010800a02c52c0024080059501527c80e64b25b8001e113eb401f008000bf08001f701a37d01e8080234500275c806c0803e230030ac815482ebdc000c080ecbf000f8480386b8d8c002408204850014bc80460259800024080b380002be53a4006a3211e0004a01da2c00d836303400100803b81017c9480320800125080014b0e82e900300a659802082d9ca800480800e3b0af0f8826a568284026a080004908000b50843f1000e0801139024ac48040,
  0x80137b209ef8801408002b302da708018090ead50000408004063738001e080055dd24b54807e080487903888080924d26cc01c008003f1005fc4801208083dd0009d88554099b66500001080221892ac029a6bb1580006082e0430007bc802a0250c800140f3dd0000a0372fc00120833abb000168802a0800eef10542c802a080b4f70006f0802c0801073030dd8800c080017500f8c0808a211bec000c0a2a94003c0801777261074803a08322c30002b880ce081b205000a7c80360872dbd0000e0802a0800943005c6c809a08008510074288006081a309001644802601a6c00028343d10002a0802f4b0004ec801e0800b15030a20804e01f3a4002c080ede30020d480d0084da310000b4803c8c02bc01c40b5a740576082328d0000a0805408011f503d708804e1f222c019808003295bb224807251f878003a080007108003770802a5001a0f6ce0002208007e106c27c8006080023bccbe508036,
  0x80050b011c7c8066080033735d9f0800c0803bd1006dc8800c080156b02f4008006080e6d5005fdc806e1e87c80016080062f57138c801e080affd00015080b416a1d800020b0864007c08000c108005d502ef450066080006d1f33808002ac0bec00300842a150000648018080204701082c80f60800209092900802a2525d40046028da000c6acc074005c08006ad002aec80100b34e4000c0874ff500012c80147023bc00a21d38580046048fb4002665b7600016080f9370000fc803c0a12440096080044f0314d0800c0804855003ee8809c249b40002a0810d2700039c82400800a99d69b6c807a0800cb3137e2880760fa3ec038a08009f5036438818e084de8d0000f480581160ac00202229f400a6080974900132080600a1520004a08080770001dc800c3c01cc0016d61dd8003847e4a8009608a2d4002a08016db000a78800c080cb530003808034,
  0x801e3d00167480320d88c00046084f9fd0000cc81fe0800bb9313cf8818603594c00200a1c24007e0801aa7041c30802a2c3ad400a837efec001e258f500028080ae67001a4080180804c8d02877080080805c4700c98080243492f800be08b1f250000248024080016100b81480302bf95c00382f8124001608006f700bb0880260801115008e34804816b73c004e9494000178080048b005430800e19a51c0084048c74001c080141b024804800e0ddea8000602041c00520cfbe801d007af4801f208002ab007d84802e04a1d8001e0813c1b00035480020b81c80120425998002a0800fe900fcbc82a00f7054003a080092302aa8083200803401002e40800c08004810041d8800a042f6c0026080082300386880362dc5a40040093510100000c801e080003d080016f0e922100420800251080038f0075b500240a40c400480802a250d86548024,
  0x29434000a143a78001208011451020fc8036093af9f0000188044047e300010081aa410015f0800c080083300c19880200803ee705f4288048080203300102881f2080220f0c868c80060800611002678830c0805ffb012ce0807804b61000700800b03034ad0802c22745800d007324800b0414c2800180802a8b026d08802806aa5800600783a80054082220b000090803c0801b9100b9b8802601c6c40022038d78000e08019970008b4800c08008270262dc800a080214f097a40801e080e8ed00146480ae080094901aad88018089b0800140245b0000c0c0ff8000a080008b08006490443050020bcb91c00340b376c004201a388007261584c0008ac26ec005246752001bc01ff3802d00804b0d005e08802430468000f80e2f70006608f0fdd00001c804c01d9ac000c0816e410019748032410dd00016080370704b2c48030,
  0x800dff1074e480307e9c0c0014725fb40034081a2c10001a4802004984c01e6080172700137882a40802db3057750801a23425400520294d8001e080003b053acc804e09cea000ea06d44c01a01f401400be023eb0020a50699400146b5a5c00060801709029f08808208003df00c66c800c085c60b0001a4800208097a5000178808208ad9b900006c8050080083338e09c8060080ac5b0018d48028080112d07950c8032080016f079eb08028080373f022500805c0496d8002a08034ff00559c806602a8a802040222e0031e04d63c0178080009d3b68bc801e08173ed0000a88054455cd0000c080a349004d58800e0497ec0010080080508325c80200c427c0046030150005a080a6cf00c4ec8008082719f0005b4800a08008e100a0c8805a2cc8ec00860800971002098801008001fd3b4d6881880801d2300e37883520800985002ab480020800265099c808012,
  0x1aef80006080205f0136a480a40806d2500400c809a1a418000deb4c39c0260bb7ecc00300800d79001bbc8064080008332940c80020800ae500e4b88046082665f00084c801a083e13100012880f09cc7e80130c621a802cc13a84000a2c90d4c00585968a40032317558003408000590d72808020086d13500004080060812289000454810604daa8004408007ed0323e0800408000fb0308588020d64a68000a391af40012080021dc14fa080800829afd0000a080d0035580010a085734f0000ac80220802c69000858803c08003fb050250803c8e1bf8000e0800c8300464c80160800097134fd08074080067f008d68802808016eb161598817601db9c014408056d500389c829eb9be48000ed00b3402ecccc84c0018085ec43000084803c08001d308002e70186e500720804a870405188038056af8001e02273c004e080022d1e46c080704077600006,
  0x271db8002a0800aa919d214801808008f500480c802454bd0c001808018b30bf5bc803808000a7110954807008002f5007914803c4668cc002a08361ed00018080060800cb302fdb480685a0284000a08000a705d81080245eb8e8002a91617c00268d0c98008a2d4a14000a21e88000020553ac00280801d4b00f1a4805408003fd00a2fc80420800e872b20008012050c64001e455460007e0a3564900000c802c07039c002a133f580148081a953000cd880f2080253d006f2c8064080010101c5fc820c426c1c01c090867c017408000e3080031301319500381993e40316080fceb0005a0802c3ced3800240800ad94ee3008018586c30000418dcf8006805a428004c01aee0000e0802c17000ae4804e08004ff01b9b88034080011b0177c080022c82440040051a5c000203d0b800220849eaf00008480120562500024,
  0x80933d007bc88052080033b020364800e7ecc3807ba0802875004d4c80060848da9000048802c083b7001362b6c5c00260800577006608803a080118d030aa48014080064d06ef2c80420800115020078801008005fb00d36880025f3c6c000c648b0c000604e070006c3f188800045e55d0003e0800bfb16d02c8004c839c400060801d870b2860806e5c7784001205e1e00010080002508002b30984c1001a07621c00960801a510278e0804604d4fc001404a464000a2fdb58007408006a1003bb0819808001c907870081440820cbd0000f881680606b8047a03a744002a08028df01f7208004089ef83000018806808005930f9e3880be080011b047454800c0802a8b000e4c8078080133700cc2480146c433c00040800c11001f8c800608029230123188048085c4d70001f880a8080027708006530072d90012080753d00221480020611c0001c100d58003e03a19c003a,
  0x8005bf43aed48012a650300020080040f01f6f0805e03f6e4003c027c6c001e082feeb00012080864480dc000a6c000001340ce068002208116450002648008080018d08001c906b35d00c430306c000608009ad01cfb0807422a12800180b3cf8009a080264b000f54804ad1d4d00030080037302aa3080840389f8006c20b39000842e752800fc0811900486029ca4005808013af1313ac80a202bb900006080ac57001104805a07e1b000680fa100004e03bf7401120800c950015c08024133698006208113170002848072080510b0003b0802808033a1002a008030383a60000c05da0800260800d87815aec800a054858002a190d1c00920805d17016cf08018651b800016080384700188480300828ac90005c4803808008a50024ec8028080109d35133c809c1e9d2c004e080004708000650d93e10060080028d023520808c,
  0xacd880068082b5670001e8801608100330003cc80080801297012de4800601b59000720800db700f11c82220801b230c590880d21bad2c00347fc77c00180800241080044500a8cd0008083a1950000a4808a01bb48003a08005d140692c801a362480004c080ba5f0008e880e6080bfb9000b5481a808053b900aeb481c823eefc000e08012c10105a0801c080103d12ebc8806008c92d1000018800ea478bc0100494e1401dc1bb18c019008000a32f415c806257e290002a08029e3013bac81ae08000b35856c080120800757015fb480260860c5900005080121f1cb400220802d610008288042080160f002694802c09bbe400300803bb900607c80168d2280001a08010f104285c80100800e211e1b548044080100f036afc80fc0802077000e2c81440da35c00ac39ef7c00aa0db30803ca01ba4400a840931400a4aec97c002e1dcf7000420808c810001bc803c,
  0x729b64004e0800db7214878803208399af0000dc801608000a70377e88056081119700370c806008024410de2cc80580802e850021e48212ced8d800e408000b30bbd5080760800acf0b552480020809fe500b360806c0d9108006408247270001808194080011b05e61882b80b50dd3000008803c09c6615000010801e50739400225eb270009c0863b3b00004880d2081b15b00009c80321ab930000a08003ad27b8bc8024085c27f00006c80360702a8001808015830046f88048032bc80038080094f005ac8800403243000d805dc0000fc04303800269a5704006c06703c002a0803853004d30812608032f30644cc8132d87a20010808050fb0046908436080020b03cfcc80320800c5b00170080120800f6702bc6480040f6a5c007e080023b0a6ba880b6081415b00032c8052080014b080062300f5e9003c0800e6b35db70801e02d78c00a803d9a4002423a9cc001e08003970dadc0803c,
  0x4d4000014080e7e9000158800604a43400940804d6b03945c8066080015b0128b88026cd33b4005444f6cc0064080efc300063c8152157b88005203c8f4001a08108eb000fe080068b03c4009408004a900defc80320800aab0dd1b881c808003e5708e6880d8080e4530001d8800605ae9c004ea21a60002208005bf00da7c8008aefb3c00220824ae70001c880060800259012da4800208008e9036c288682041f0400360239b8009608000e5080022d12d86d00144dde3c00060d37a8007063a4e80014727d6000b2462f240014db979c002e019f080024080147500af508126cd8204003808b16a1000014801827636400040942c9900000c8024081b1b7000bc480c608001390895c8806208005b38900bc8012089a4000220800283008bd4800208004ff00c0c8801e080ceb7005d4c8072d4fb88013c01ab20003c0800af30107288012,
  0x5a2c400560800e7d0017c08036095c840064080010705f99480b4080015b01265481285938dc001854e3ec00640800827004f14800e4afbc0016e08538a300007c801e025b58001e7829fc005e08016f70b0610800c08023dd004b78804a0652b403f61cb23800ba080badd0007c48010025c740036080048112c858801e03680400ba2b3ab8003c080056501fef080180800511004a40801a01e71c007034ccec000c080169f005ff4801a08007376fda6080d6ce472c0030080067f76a4fc80781c566c000c0801d090838d4804a0801a2100c728802e080d7570001bc80d208013f90a0308801208101ff005b8c800608494800a40338c0001c08000e302e7e8804a01bb24005a3700c000300809ca30085a0808a029fcc004608005f3003fc0819808001070293d0849e13da6c000808b38db00004480068c45780090080083f00a058804c,
  0x1f9eb40020082939f0005e4803c397364008a4ec9b801c004a8f8008475d7a0003c081e4610011b8802a16299c002608000c14bb7f8806c8dea50007808000e935a9808046080003b080009574aedd00682463f401b60800eb700186882d0080409100099880b4080074f010ed0804208b2ac003c0654d4001008ce819000024805408101590042fc800c080026508003c700bcad0044190c0c001608007c9006ea080b40b0478005008125090005788028084915d000168801233816c006e08a40e30000388022080021d021c24800c08011a722f28480180e8be4006eaed4600072090e1cd00001c82c2101ce8026c08056e7008fe081e008001617acde08064079548007a80c5b40022080122b0bf2e080540801c3300d488802a080355105f2448002b10f2000160801c4f035424805a080028d03168080148ee508003a0807133005cdc807a01e4f000405bf8900042,
  0x296080030023be800221291bc000228f2500006098e239000014800ca329bc0012ca19a8000c0800f4f0054d0801209338c005208460450000a880d2083b59300005482be08011d1022a28832a197a24001408004e122544c80586acbcc00b608ab30000601dd94000a291210001e08105230004ec8002564cb0006c08000c1015bf8812ab825ac006e28dcd8000c143750001c080132d054378800e15b194003a08045e30044e88054d5e040000e46a96c00a0080150531d1cc802008083410017d483820338a0039e0801f1b1524dc80180806ae70009ac8018044ecc00280778740044081a5ed00035c803c03abec0040080166f12158480420800fd1012930807808438770003c0801856091000262cdde40024080075701edf4805a080904f000928801e086cb5f00018480fa68cf28006608011152b9fbc800c,
  0x80011b0404d0808638fe0c005201f4a000780800fad0156308008cc69e00016082894b0001a4800e080591b025fe880060801cf90431d4828c4c5ffc001e028c6800380800a7f4e3538803c080ecc900595080160813cdf0004ec800e14fc48000a0800ae500596480c837d50403780801c19000aac800657a97800100801979000dc8806c0800985018b70804808011d7029fa08006081403500111c800e0800e8f06e3f8804608000538c4c9cc0060817daf0001e08138080028d2bbf9080445704b8003c0bce30005e080015d00c4748024080031351d59c800c0800b29002574804e52c6c8008a1b506400324b1e4000464364f4001a080a6f700020080181651f000480800a8b006040802808002a100a230812c09553805dc0800641032be0803c0800089060798818008006a10043388168080021d0164e8801408003290250f080406691b00032a63ce40024080037701e07c8006,
  0x8119ad004d4c803801b764004e04c3d0000a080069d0879cc807806033c005a703098012e424004063408001d306177c80200820c3f0000a4803008005cf00fa0c80a2082250d0003b080540e4518002a081ec470000dc801e080163900584880643b99d0005401b9a800363d2744000669d3b000720363240060080064101e63c8062080c99d00230880d80270c8006608025bd00143c80180805245003784800a08001eb08001f70089b9006c1413f0003c091cfad0000488066080aee5002874802413ac0400cc022fd400061e7da000e68e858c003402b3bc003204b0b800e4080004908000954c9a01005a08010a5005f8c803a5a259800b408000d3080013718a1d100545d68e800c808012b51635888028080055100c70880600801c99000c188042080032907983c80c80802a5f000cf4804008125f50038dc810a0802ea3027b80813223f794038202e0080024,
  0x8003ad029cf080b808001f300d2c082ee1e50f4017a080010f0359d080262f6e84000a0b26500038080008308000f10251610012649c4c0030090d543000014801206acb800360801f5104008480284685f4001a0c91180010080d7fb007668801208ffe41000024801208005d5096d208008080267b0012d08010080491f00123080da05f2fc00161a41b0004208000e380efbc800270d3c8006c0c0490015c20a448004208295990009dc87ae053d18000e080096b001eac8030467cfc00527b5898007408147a10003708058896e200006080b2a9004bfc801208003010ca6b0800c10c6f800621ff204001008061c9007e9c800e08001a50182988030080011b080059900cd290004088dd000e408dfde10000188032080281f001394800608006a101a8188018080296500131880483b0ff800b202577c000c08000dfa5f984804e1caee0003c1628e80006,
  0x1ecfa001dec4059c00240eec5c0018082168900009c80480aacb3300000c80320801d41000da8802408013ff000f50801e278c74007c08007cd0cfaec80541359b4001e199cc80218089fe4b000068806a080096b42aeb4808c080137b377f44808e0982e000b404d3b8002608034a5001edc81ba080401b04b888813208077ef002ed4800e0815adf0000b8808a34d17c003008017b90596a480180865cef0000748028045fe4000c080009508388c809e8c525000ba080028708002d700c4ad00a008085870004d4802c36bc240034062a540074021df400a801a9cc011e08d6e530000188164a4998000de080280d00854c80060800649090fe8802a189aac00160b42b8006c080201d0009608044612bf80112080005303c93c83a8019ca4000e080134f0014f8804cb3d33000aab3168c00284cb27c004a042c68001208006a300544c8012,
  0x87e569000078801e50670c0026087800b000040807c0355c8019808084470025f883ec080d2170002c0807e0811ecd0002e48004922cbc00440805a0101c59480522164b0005a055c74000e944cc0005e080007108006410254dd008a0801b3b011670801408001af027e48800c0812689000110800a0763bc001e12fae000b429b368002a069dec009217bd8001922d82f4001e08006d3004820802e08001751124c480200801d99001e8c8022107c40000808007370717108228113720005e0d08e400840ae18c000808113bd001c6480540801a7d04a7c4801c0800265308e8c80120803a8701c75880a4080039763fdc0804c080894d01297880063db0cc00060807dbf000870800c01fb48003815e8180090438ec8000a08d316f000054803c57381c006208016cf0aebc8801c07c0e0002a0809793004ca4807a034d08012a08054eb000a1481b2,
  0x8016930d8d808024144f780042080142100b064804e080bd190022088210d4311800ea080107b007d3481260801a4d00cb28818c08000f12f25c080ea080fe5f00011480020bbcd8001e0279d4000c4f78dc0012080823100041080400801307007950800e05f614009604421800ba90b7dc0022080032b7420b0808c080169700ed688052d4c31c002c6a3bbc00882472b4000808003b903d9c482f2082c980002114274011208018fd0107d0841a2881bc002c080015d047ca4801c08044d7000474803c0802d6104572c803e6b23d8002ebb16040078c3df740056351200005a080003505872480cc0af9ac0004278c7c004eccafb000780807a65000960800e080f07100084480063ebd18001c080018d05c4c08020d3b58000c608045e3002eac80b40800425080082300465502161b1e2000e408092ad00f668801608109030004448012,
  0x8000b302fdf0807a022b0400601378f4002204c758003c85a400003e1a4db4003a08014a10b217081880800427bc9000829e080051b006d2c810a080d8d70027b080520801567001a1c8006080194900d800800e0807e4700e3b4803408008bd04ff14847c32dc74000c080ece7006bb4801e0800259036250805a01bdfc001c0801afb018a5c80d44306c4000a08071cb0018a8801a0825ec5000c94800a0a44c000022f5c64001e0802635000700801e09416c00100801e13010764814401dc9400380fda44027c8c571400f479907400540805afd01a5448002786be0007e080b14d00015480160826ebd0001f880b40ef610002419fab800361c6f2c0008080db6b000ab4801c080d58b000804803808087bb00b9a4817a08003df09d6f080160808eff0096848008081f9630007fc806c2ead74016208000e308002bd014bd901c03ae168012201c634000a,
  0x6189d8007808052a50340f88030309138000c958da00096088729b0000b4805475f27c002c08063f50014cc80240800f170032ec8018100904000c39e93c000a149790005a08011c506624c801e080006d0d5de08036a9122c001a080014b080025f0215c10028082b9690002d0801e080041905fdfc800e08840cd000038800a152754000809b72c0048080007108000a3041a7500be08001c9080033d008bc9010808f9b75000018800208001fd007c248012080055d1747908042d97054001e7719500060080002557823080d008006c501773080fc08082d500b568806e0814ca7002e0484900800427bf11bc811a0800cb300250880d2080141b004e84807a9dec10003c080031da734e8800a235374006c1029e400081e307c0048c2c73400520800455005418804e0805a6700279c800c6f0a5c005608001a323c85880221c0ca40014080046300cf5c80061cd17000660800b7b0d127c800a,
  0x8001f70263308042028f04001e01e5b000d8080065b00de8080220a21440006c5c01000269401e4002a080497300e83080121b2dec003c0801e711944a480060806859000958802408024b5000be08018082663b000c508040080101f3f1ad0800208d0eb3000014801607e0c000241054f8067e0800d8b09e3f480540814c23000a74800e03a7a8002408012291618d08028103fe00008080023b009b30800a080169f06918c80140e7e4400120442f0002a25659400640488c40038773d34001e045368000408011d10025e08026080032901f8ec8028811d3400020800359053b40802408000c54d1c38807e8eaad40012080be8b001d68808e0ab72c00320800b0300f688803ca8e4a0004e08004c70036448006080079f0c1f1880602278e8017a0d01bc00e4b844440502080b40d001998816a0800b8d0016b4801c0756b40012,
  0x8a8ac002a08000492554688032080254301138c806c364054002a08000652f23588018a8e24800420b1b5c001c080009d0c591c801402e97c000486393400b408190fd00098482a65b33f802888a6558002008001eb079bf8801208004a900359c802808006f100582c807e081018001a08007e103db1c80184f80ec000a08004690811b0803216da5c0030058244006cbd57f40214818d8402009c5adc001e01cc300064100001708000a7635e39002c27e3f00016278cc4002008ae19d00001c803408229a3000ef4809c038bbc0086132988000608013af130e5c803a08002d73d0de88050080d0c1000248805a70775c002a0613f0040008001750244b081208fadb0006021513000140803f0d0015588064061c20010408002f508006230077f900c40800755140850819e080071300219c8014064414000c02d2e40012,
  0x8002390bb3c08042062c24001e31c48000520800283493824800c17fa9c00780800463148434803208016d901e530803a0b6c4c003201c048001623a66c0026080008308004a903aca100124e2c5c0016031470003004125000360807fcf015084803cb1afec017408000e940bdec807e080001316e10880300801777000fa8800e030a3c004c65922c00aa027440002223e9ec002a0857f550002b880ae11591403b60800b291b5c20800444fda80014057c70004e0fef24003008009ef04a954800a2e3020002a16989c000e08019310cdc7080121530a400160b69a001320b36dc034a094bc80012080041b0035d4807c08000a701f14c80320802ccf002df8800a0800c6d00ca5c80184c86cc006008016e50ea6cc809e183ab800422cf6bc002e080637f0002e88150048be8021e080032924a4fc8088,
  0x8079b100210880c00802e1f000d88801c08009eb07a28080300800b7b0259e0804808045c7000cf0800807c880003603202c000a066f0000140f7a78002422b190002a1bff2c001208002090800283006ce900300807d9f000d28801e0aea0400244d73a400540be84ff00000480369096a000700fb34000b037762001cc0452b8007205aeac0144082e6190009cc803e081ebbf0000a08036080088309267482080802581004d4c804a033790001608012fd01377c805432dd8c02c044dcbc002a3660280030088ef610000f8802e080783d00f96c80422f5b4800fc047af000421d9f0400f208008290030e8805a0800905007a6c804e1f1b5800e8080011b03a0988030080078d009288803c17bc50000eb5847c004601f2a800b08365280054091ea3f00002080fc5dc508054610843c00460806c5f01ddf08008,
  0xd7ec68014c08005bf003b3080640802287003a68800c0812487002c70805608002cf0800313019ce50082080166d19cbc0804e349a34004830fb4c047c0801ee3012964804c18549c00300807217002b2c801444c7040030081bb5900105481f20801ec700707881264c68940042080024b0db1e880420800655195be4803a08000df080020b036211003e023c0c004008002650deda4806608057e5000f7880180807ba1000468800601f89c00020a11195000008805808000650800101034e1900489a0728002a080fd510002ac800e43e5480010278fe800c608000bf4724648020092bcc004e08005030051d0801c0804d83000348806209308c001e089b353000098805e080083f06576c800c08017f5000f848012080013d0111008066082f0630009b4800801f0dc003a0802e790020d083785ec5c001fe0812e2f0042fc832481501c00620800c5f04b0c880960807385000dac80040800565005a24801e1124b80008,
  0x21c7300046b609f40050080095f004b1480a001a694004808b824001408010870011cc80460803b210042608048081ef290001b0801216053c00120808563000f78803c0800821012ed080180830ae7000060808c083e917000218800408027b30ad7c08006084f84001a08023ad06a180804608000710800101a259f501760803a5100900881503109e8024c08037df001c30801005c07000300805a17005610801a0962d4006a08008a54fb6d8803c04305000e4080001f287d188008042dd800120800ddb13157c80a606250802604f520800ba02d10c00400199bc00320802239003d30807667d16c001e025968000808003fb007f1880960802b4b000cc480060800ed5031c008040027780009c759ee80056080247900eccc802822f074000c0811557000714804208271b700081080ea080015d01761c806c03ad04002c080013d12b0d4807e0826c8f0002308064,
  0x3a090036c281fd8013201a5ac0024c7d86400400807bf100078c803608005930073208002080017f055244806c0805ba302bdbc802a0800167019a5080340801105196128804e0315240012080187d0018a880c001baf8003608bfb4b00006c801e08036af001ce08042064b54001835c97c0060080033703f26480323d8268001c01af10003c01f1b8000208005d500512c801e08010c900e58880169493ec006e0800e2700dc90834008003b9044730805008000ad08000ef170d7100a07c07d000ec081e649000b1880b208034c900ff9c802008006650028b481cc0807c8100300c802c0ea7c4005e0802e3f012e888018ae24d80008080015100db38800c08002e30080b0801c0800119080039704e319006e0800a4930dff48034080107906dcbc803e192b780040081168003c2ba9400020080fa9d00140080844b815800480802065073fb881fe08054df005d748342acf6d801ec,
  0x80707500085880140801b410008f0805e0808159000594828208064850148b0803202ce9400d0082e25900051c817c270644000a0a6bc00026081284d00148c80124db09000480800083029540808a058b2c02a4024b34018c1b501c00bc1df9ec001e08010850083c880060800a1307ed8480180805c0f0015d4802e08000ad33a5008008804130005201a2ec00240800d69018bdc806693a7580026082cc6500035c820808000610e0ed4800c080254f00956481ce05bbd8013e080cfcd0001148014080266500064480240805a2902cf0c80160ad7f0001204e5f40002080077900aac880a808001d308002770267690034080ad5d0022b0802c0800c6d00767880300d0178002421c710000c080041b015248808e0801ab10091d4801eb9a0c0000c08008e1003078802602983c00481e48c40054080080f01dbcc804017ccc4009e122de8035a080357d0038248072,
  0x80793f000610800a099a86900002486aa29fbd8000408080410002408096058bcc002a08005ad00b7c0801808121a500183080ae0aa2b9300000c800c0800ae502af6c80260b2af00024259198008808004e100f61880120842b8300006c80140de0a4001808014d502c29c8028080107300186c80080800647003c14800408142810025ec803c0801c55001d9480120803b2d0005b8803c08000b508003d10723010012080052f02457c806e080282100140080cc0b6a3801128d474c0140080587b002914801e06e6f80034100003b042720800e11ce6c002208007ed0405c0803645aecc000c039894001a08065e300057880dc0801139007350810207a034026494adcc010e08297670000788216080221b000da4806c09806400500bee975000004800a33b8b0004432bb580018080b6a50008188012b96adc000683ce880084080095909a9c080dc0a660800803de6e80028,
  0x3e992c002a080164f00ede0800a0238140006035700000ed17a64000a94371000380800cb300b36080222e47fc003812140c00361177c000060824c05000ba4804002184c000e06ae38000c33b080000c080169f00c208808a066f94002802628c001e0800dd50214f880027230c40012080079d0c18e08054080315d001238800a029334001e08000c708002d706d3690116080026506f3a480dc03af4401ac08005295d30a48018080067f12207480420802f110012e8834c125820012c080002508004c70e2cf9000e43cfdc00540809fa300038c804c08324e30004d4807808089b30012e4800c0800977061ddc8032080003b231e00803a080268f029094802c080481900c004806008006530045ac805a01dd40001608003b96e42f480fe9380f8000a53ec5c001e0801693002bf8801a0800b990016948070080eaad00060c8002080018507937080100801a6b000e108170,
  0x82134000120277a4004a08054610027c8801077b2a80008080002f087fe880280802755001968800c08002391a17b080180801537001140807e03a14c000840c4440052199a1001580e5360083a07ce34001e080b3e3000230800471323800300815b150002888048080485b00d84880060800fd1017a848048087365d00011480060864b2f0000308020657a700016080fd190027fc80aa292a50002a0280940036101ff0003c0d4db8000a3cdf2c00ba0800223147630801808066d100036080063f15b40008080014b103094802e8f230800180818b9f0017b8806c0801079024ae0801208006b902424c8014080585b012cc4801e0801a890128a8801e081c8c10001b48034b3e764010806978c00060390a80018993858002c054d700006030914050e0237480054082936300084084860801ee30a5e4c801e17d3d80002,
  0x8007090162b081020669bc0004084725b0000548050087190900002c8006825518001e0879fcf00011c80161bb430002c0aaa3800605aaf2800660801345001ab480a608008e1180e40803e0800c11091b7c8058080e73d001f748056297568000606719c00be08078250005a0804e9381840086063ae8054c0800c5b015e6080044491d8002a107e5c00240800de5002364800208009070082b88070081fd77000948804a0687ac002408059d10095b48078080022300ad8c813208591b300002880e408d253b0000208034080467b003228801e189174006c08008530202d4807e080033b02d678801a080287509397c801e077b2800ac0708600078093f74b000030800211c29c0018080074b02a89c80043c7b3c003037baa400680aeebc001c25338c000608005db08dfc0801e0800dc70013d4800ebc910800522bb57c00d2080072702f2e08030,
  0x67422c0396c43890012ecb2e1c00c608274d50003b8803a08618df00003c808a24a3200038084b9370000708072a255f4003629caa0002a04c6b40004b74be40048080385704941c80300800d0f0359c4803ec42e080016080a09d0002c4801e0e0af0007408b82710000888064082248300048080a201d3940050080aceb0038cc801e080c325000e60802808000ad185f108012156f3c000e4aeab000121e2ef400183dfab40036081f7d5000bf0802a08000470c100c80720803611000ea880060949aaf000014800c080008b04907c80100809f6d0003cc80060824b8006e0807663017e4c802409c875100001480b208003d71d9d00806e17785400660807807011e1880520b732400f008014e700215481ce04a7d804ce88434c00600ef9ac00aa242cc8000c0800fd1097b5080104e72900002ae4da40018080259301f9948006,
  0x8001a308001cf01b2050188081e7970008748036082e6e5000070800401f938002408000ef48f1808074062a280040080aa81000be880d82419c8001a05dc1400ca42ea6000081869b0005801dee0006e03259c0004080064d51c12c802608f28bb000050800a0c975c002a07ef48003808272570001a880ae0824d3100050c86ea0801231001c5881140f0b80000606b30c000408001390105e480180456cc005a1f5b28004e08015410083f4802a0805bb1029e98802408011c5000f9080060800223032afc80380813adb000514805a080062f074ea080c6ac24dc00780802ba9005d14804c0638dc001a062408001c0f1ce0005c08014b718a35880280817b7f00142880180b51880012ab1e6c0030080079d79e0b4800c081a9bf0002f4800c061d34003c205dc4004208001b110975880442d3a10000a0800d4f2e1fdc80740816069000d7c82bc,
  0x8011ab34a4e480060811ff9000900801aa98244000a08029ab024168803c01a3400006080010d08002d709df45003208010930142d081600800b51815310802408001392df198801a0936a4001c6ae96c00960814f47000150801a0811ea30001b4800c0800a3d0e36d48490da649c016208044d700630081be049edc000a08007eb0ada9080060801813124e84803202c300002808043b5008b5080060804e8b001194800e08021fb00a9788054022720016c08e9f77000018800801ff18003a082d20b00063c802c0850a1f0001848028081695b0002f480666896d0001e08053230028d48030c09b3400bc0802a5f002e54800a3000007388218802008027d105c7088048024ea800603a4a580022080cf6d00018c805608025730015b8804e08ce34002404598c03a209c5c0031609042c002c0800089080013d08c24d000a080a6ab0005b8804208002e3013a64802408003f500bcac80260417700022,
  0x81355900032c808809458400180a6f70b00000c800801f49c00483c1c240036080beb5005ba8800a080501d00042c802c0804223000e0c802a56b1f8008a0801db703d51480160d0ed80014080529d0091c0801c0565380026080023b0094ac801601bf900012426d8c004e080023900ff90800e08529eb00002c808e8b12380036081005d0009548036085bda70000c0800612723c004a0800cfb5dc62082f402e688020420be7001f808018eb04694082700802c4103dd20807002388000060800713016ecc804e080103f5932f8801e080ec4d00044480480e27ac000c019fbc00980334fc001c187d0400840801acf090a5c801e02d76800060802335053f34800e0803bff0208608004030c18002a080006b43470c801e080156705890880500806db7003368802a08175d500297480fc08002cfa73324804647187000120a46a7300000c806c16e93c0084,
  0x8006a30936fc80d4d8cb0c019c080017b0121a4806c080013929dfcc8246080832100f810806e0800a8502608c800608000f1262e888036080795700118c8010080139f2ac984814a080055d033d3880120801e0b027174810401c21c005e080040774640080084a1370006650405c00842da51c00765aa6b0003808000c108002ef033641005e0805777015f3c80083bb12c00d20803bf50004108442083598900074482a20726580036080136d001b8c80286bb434002c080d187000434807e084a02f000068805e0847cab000054803c08018fd000bac801ecff13800300513d80068082135b000248800a084721f000054801a0802b4b041050800c0801c13008e28801c03f0c0000886555000b408013af005c988018080116f000f0880640800283025fb08030d45350008a0802e79027a5c8002575918004e08000b30205048036079ab001cc08003fb05dac882ae28be9c048405d7a40050,
  0x80ab71000244805e0811771000f60844a080092f0094bc80020800c2f025b0880780800fd3009028803604898c00520806863021228804a080006508000bf060b55007201cc90002a08002230070e4800401b144001a080335f0010408052080026509837c8032080c64f000278801c08023b1001e0080320b836c00b407ab34001608011c300ed7880080800f072a3a28800c1c90a000160a9dac003c0801c2d0678b481fa080cb3500089880ea081afed0000a480a0080259f001614815e3463e802920803a5b00498c802a080253d060000804208043e7050e7480b6a0c330001208009ef0029a4805e080006108001eb026cd1006c08a8bef000018803e0800e3b083f5c80e2080017b02eba8802a79d4b4007802e4040012080187f0195f0800e12bcfc0012080019100b87080120800071026f5c8078080026910a7ac805e080df2b0007e0808a44739c0080080247d0076ac80a82a92e401ce0807ba9004a6080f40800269008d488042,
  0x80037314b878800cc8e6e000e408011d702b78880320824c37001154819810a7d401440806b0f000b448096082d2e10000d08004080394d00de78800c0804a870022b08020175f30007804820000460800a63301bcc80c804591c000a08003e500d590804e080102b3f8694801808005ad0197348036080056508006b9004369004a08014bd0a88bc824c0dac3c01a208011593e3bc8803c080143b00f9f080381fb4c0024a0f0ce4005c08053ab01091c801e0813b6b0000e8804c021ea000600719a000120800a85055614809e08002776f9500805a080074b005d5c801c080374500d2cc804a21e180000a4b12240060080071f3767dc800ea0dd7000ac080ca3700208880f6021e1c001e632e500054080078d0d21f8807e01fe3c002c035c9c007c08009f700dc2c80980801c550014b480581b609c03c60800301008fd0802c0321c800061a074400040809ba10019ec80d4,
  0x805387009718818409ff9000240c6768003808263b90000c8803c08001b1118000802208b477f000024801208021490ee2a880d4516cd0000401b1f8000c08029a10006908012074bd4003808043e104291c8018081fe7f00032c800c08016d900e7a480221ee2b000b0080098f001bd08004080dded00097881a40802f8303a800822e1f92b4003e0801fb500891880224d40fc003205b580000601cacc00a8769d8402b00803f3d00189c80480801da502fa548060082c74006819ef5c00060801d7d00078880540803c3501baf080060800a75205714800a096db0008c08135fd002798800c0800dfd2a242082320807dd500116481140800c957d8d64803214c9b0001608002390754a4803e3e62180016080b2ff0045fc807452d30c011808003d10106bc80c83db0bc019e08025810626c880dc082a209000240805404ba98002c08c31ab000040801ca303680048,
  0x8773750001b080300492f0000807aba0000418f738000c08005090d8240801a02b124001e08d2f0d000050800c06c9c8000a8931b400620f7b20004e25c7b400d208012fd01e220800c6a7188008e04dbec002608012b90195a0801e08033b90036748052a69a4000245af91800ea0c615c0044080429704865c803a08020c50a03f88002080062f00678480120804d6b000b00808201bf5400d208c120d000018802c080296f0b8c008076074e8c002c0818f1100019482100813f87002c44817aaadfe8011a03d3940132124c300072083fb4d000044822806c97c002e0802597016f808018027690007808018f50563a080080e99f000be08003350535bc802408001a30cc7bc8092080218004008002e322dda880200e7518001608007eb384ef48008a30c6400520300d800de1a952c0078080110b001b0c8272,
  0x805deb002acc801a08005bf02224080a80801b3111af50825e0f007c0258080e0d5000c1482b22cdd600208a865d000062728ec001e0803749019848803e08235f900022c804608001250dcbc08062af70bc005202e8a800a20801f8500225c801e0d8cd800623da3b400700800fb30027cc800831fabc000c080060d13f12c804c086ed400124ce8d000b4680418002a08002831d9e448014081d0930014148016081234d001d40801e0800223078bac803c086c57100018c80140884a010000d4804c20223c002c08135b3002c5c8042080078b002ed0801808025bd066dc0812c01c89801a40800d2b0633a0801c13b078047c300af000180802f05094c40802a08025ab002d44802429ae8c004e094b5050000388028100006b1dea8880062523b400260a06600340080022302f0a081f40802ba3028b5880460800a970032f48024026d540020081870d0000c4800a,
  0x800265085ae88008080a913000298804801c6d800a008005ad077ad88048035da8010e080051702d08480420801fd30ebe18806e080146f2a256c80040803bb701a274802a0e0250003610d0040038080040743e4e48010081510f000294802c08019ab115b7c80101f13dc003208000e34642b88004080089f016bf0806c0800d4f002568803008001c9008778802a080127d0065ac827e550d4800d082f8a8002408878c90001208600080005308000ad052621001e8160b4006c087bec90000fc8054023a9c007a29da70001e0804a1d0032e4803c3ce35400542a7304000a080b8c700018080020806f7d0002bc800c1f616c00060a64f80006080138103df84803012c40c00340439ec000e08009f702e738806001e99800540806053005200801817dc5001420325bc0038080050b0feefc805a0800455080059f0046790012080307d01f10c802e090276f00001880380809bbd000a788022,
  0x80489b00338c819c1241ac01e00801df90510cc8108038d0c00680362d400ba080f043000380809c0801079088a18811a62f11c00520827fbb00039080182a69c0010e0801edd001ac4800e080a5a3000158801605fd240042573e8800ae080010f02b95c8036080ed5b0001b0800e08daaf1000034800603e6c800045c3e2000600804813000ae081d60268dc00d805596c0358081e413000a1480080831c1f0000c4802a1a699000580800a970349808014037f880034081a8850002d080c80800bb74881e0802201fd34006002fe2c001e13aa60004801cef0003016413000500800355419e70808408001cf08004cf017d090060020588003c081cbd900085080188a4220000a06755400660811bf1000840805a0a592b500000c80740845b7700017c82e201e3a001da087e07100001c833c041b7c002a080206300cfa0802e08656930000e48066,
  0x67c6c002aaf9d80003c19f898007605664c028408002f5006f8c813e45e4f803343f57f0002c0833e1b0001e880360800cfb121eec807e1353b0002e080fc29000294803e08047350135c8804c0800047041400806639132c002a08001cfce1960817408001f30d1a188006080001d0a6c5c804a08033f10013488024080f9b90025d080281ed5c0003208018b92521dc801608005cf036ff080020800b8902c284802240cf9800200275d800a809cf88025c0801ec5060420844028ee2000180813f490007f0808213ad0c000608024dd0d21e0801808080bd00da10801a080065b010a54800c21170c006a08027ef00f330801a02ed6c00300e9f44003a02b548003223d7dc00a208000b33dcea0803403dc6800085b8398002409a520005203195c005a082f38f0000788026080017b2645a4800c08006471b91e481ae4f6398009e,
  0x1e5784001a080092b0983208160080e45300672080fc080079d1a90888024431b20002a080f17b0007bc80260840463000080802404817800180807a7d000a588004030900001e023bd4001e080096bb0d2e8802a0806b27001ac48072034290004a038f4400420800f170011688054159ef00028080161b0035408032080e04500020c80300801d7b001f7c82e2080064701e7288312080013308004a300df1d02c408001cf431d44804207d968000c04a330009608049d3009ac4809008057ef0011ec80b208001e701ddc0801e04f56c002a088fb00060080023b1918b08018080052708c7c08012080a111002e44801201b828000c04bea0002408008ad00b6e8803e0804a810235b4800a08001c100a938803c041eb0002a0f624c0062082dc9b000398801619707c014c081715f0000d480ee080440b000a388024080f1a500405080c242eca4005826d504001850b884002c,
  0x159ad0007808004b1012820803008004490056808042089bce300001c80180280c4008e088119f00003080860c81ac002401aaac005e096ea0003c08017cb009e2880020809df1007b5c80160800427004578804e080028732ed94806e564280008e080322902756480c00803ec90016a48062317620007608000e9080012504239d01ca0362200214ab2ef8021008003b9006a38820008d4d9d000028800c7df240000c08226b7000088801008043ed00124880485aa908003e2238ac003a08000c7077658805a080b54b0002c48006078498002a1e594c001435ae44004824b0d4006a080051714dfd8809001f12800026ea19c0024080904f009434808a080277302283882e808620b9000038846c080137b0b8d4080725652e4003c080baaf0005c4801487dd0c000a0801efd0b3388803e080005356307480521021f80042094054f00000c800e0802263002948800a,
  0x800199010214803c080c577000a0c806a01b3c0002608011a5002b24803008020b9004204821008010790a97d4804002d72c00240800a75541b3c802a0800f310037c88030084520300004880cc3e9ee000c013c9e0000e10002330127e48090080004f07e40c801e901c88006a06abfc0006090bbf3000018800e5725b4006408053b902df0c8006319068004a080892d0120dc8018080480b0038d48034337fec005a05b1e8001a08001af01a0cc80042750940042080002f11d07880d20819f9d00030c80661bdb7800060846f3300048c804203ead800120812e410007a480060802f2900154880060803ebd002394800e0776e0007004164002308458a006e20806d7b00d5e480440807a230033f4800a080401b006180804e01df9400240800d8b0176dc8012078b28000241d394001e080099bc1fbb8802808053150054488018046ff80018181ba8005c,
  0x558fc00008421f70005a130f64002a2c25680082080006108001a30d06ed00a2039960000203308c002e32af00000e080166d00f0ac800637e088000c315040006611116c000a540ea00074080006d0439b88052080018d0c48fc8056080055700ad088450081dd13000148812c109310001606db0c004e0801cf3027258801a0c7c6c004808004fd005f8c80120b1100003408007cd9b9cb8812008024af00202881b8080eaad0000f8814a0808f3f000284804c08004250764048024abaeb4000c080006108001c10ab06d0024021204002408021f10008dc803c080139d364ecc80140800161180544801c458fc400f24f4030057c082df79000058807e01d02c001c01a01c00060e1e28002406d110001e08007550b5c8c8018080321d000dbc800c080049d1148c4800c0483240020080010f01eb8c801e0800a63312f8880100800043080028104e4f90026,
  0x8000bf041568800c08009850c639080860803edb000764803c3519f4000408041bd00f08480060800277019ff880260801bd700113c808a08014e30291588018526c18000a2b12ec002468ac54008008008db00cbbc802a0284d80016080017f00939c8014c95c3c00660800a997a30f8804c0d70a001a6a2206c0046080025112c31880203b9ff800364578bc00dc01a82c00ecabadbc004e0802f4d011d108166080a49b00021c81c2080014b1474e0818e080046901dc2480a2080142100118080b208336a700006c801808030a303c4bc800608007e1ae522080240810da50004f8801a03c85c0030022ae4009608001850ef638807e080ab070001848018232a24005408002b300790c8016455a1804d60855a0b00002c80340801c81011f4c804a0d2c100018281800000601d644002208034190009f08012080471700bcac8012023c28005a080ce8f00015c82fa,
  0x8021d70061a082080228f00032ad740c00280800aa90323648020080023301fd24805208482050001388008080006b116138802237c0d4002c0f6fd4000a0c91680078080017f01db388002021c64002a08007bb30e7d0809408000297516388248083439f00005880820805dd300174c802c03c32c009a080103f00a0388186080211304e5c4818e080022306338080824fb744003c080044f01539c808c08003b903c76c819c41121c002608084410011a8802a347264006a080102b26a9c0807e08000df03549c801e0802225001de8804463d280005a15c0c40048080b9ef007b2c80060a7f30003a0fa4040038081908b0007ac8040727e840086080041903c7c080280801a23000b7080a8081a7af0001e0803e02d78402760805179021998801615240c00b00803e8700042480160803dc100150084b04a08e0013e08056890004748032c1d54000121cfc0c000a,
  0x5ddbc00b46115a4041c169c9c002219ab80006e080016700ea5c8066ba3218000401ab500026126184004e08019a90019288004bfcee0001a200bfc00180803dcf037b748004080009504902c80561a8e580028080028309e148801e08003972196e48072080566b0042a88360080189b00cd08800c08000972eb780809c04c9c8004408008050036408018021eb000a0080094f055dd0804e0d445400267c90a8004208005db004b1c8082b93a6000080e1c70006625d66c0022080cd3f004d4080389b7d900024032578005e0800fd950919c80b40802c8100ca1480f00800c950389f480ba0802afb00ad70807a09ebcc000646e2f000880804453001c80801a08006df011cec803c080098f0070e4800c02c4c4005209c4f8005007b1b800be02189404881dd67c004202cd58008e1526640056,
  0x836e6500026881c08ea50803f2098f7cf000014802a4bce60002e080046300d4dc800c020f94003008000e3080010f031045003e69a690010628038c006008586cf00015c812208183b90007408052080010104ecb480323d39e80028c516d8004808a508b00004880240226b000ce1400fc000a082a0bf00012080066be02c001408000292324cc8030603b2c001002a1bc00068d28e000f24844e4018c54867401f60817f9f00052880189402d80054113e2000b4100264b001c08815851522800160806ff100cc54800e0fb0000036786cec003a02bf20001e080012501bc9c801408055a9019a8c80ca0800377005ad8809e05bff400900800f67003884801c073bfc008a0802d4300ca8082c66a3844006408001d3d689cc812208001b1055ac880120810fa30004fc8016137a1800181024980026045bcc00dc,
  0x8007cd185f04804a0806e0300030880460a8719500000c808c085f94000c0800397013a7480b41fed8400122457d00028141e40002008002c500d700801c081f7cb0016688084080249b0279c081027324440090080179f07e96c80201b170c0096080d0150007f084ea1856f403aa8d85d8004001e738000e080fccd000df48016080568d0003c08026080f80500070c804808026c9001144802a01f6700028080b939000840801a3aec0400062880800082dbce04010a0811eff0002a8802a083073f00004c804c080015118e2a4800c08001f702edc48036da8ff8001a08000ad08004450351ed00d608020330036788018080064d007668800208000a7080010d0207750052080f74f0011408020080041b00e00081f0080003d113460805408076b70053b8804282736400500800df30020e480e40812ed700391480f008000bf08de448016598f8000360800e5901fd7c8030080004f08001cd2fe405001a0801cf3024f808054,
  0x992a8015c07a21005680330c000120806a3700c7d480500b5e2c004c027ec400c229a0a0000c0a980c7000008804e08180c0084155744000421d80c00203332cc007c090fb4001862a03c001820199c00121d9520001294125c001808010911a0a84804208170db000108801e0801591094f74801e080413300309080680239c0004e0800515250ea480ae0535a8003c4c86b0000a080b6ed00015c80186655ec0036080184302f1608042080103f0023f4803801f67c003a080016f01c308808c6b6ea0001204315c000418f84c002408012292992bc803e080017b08001b10791f1006a080079f002a5480140cf7e4003624ae9804f816a40800e21902e4025a080b9d1000b2081567b8a74000a080015d1191608012096dec00024921e8001c080210d1221c0800c08027e3001ff8801e,
  0x82672b0006dc80d808010254302dc82fa0800ed10664b88022080080f008f1c81aa04ae2000de0e8e84017a0802149002df08102080110530941481922ef8d800500a6a68001e0804ce100166c8076d1658000500802d3b011ea0802a080def100026c801208069c5000368800ca00730001804cba000042b1328001808003c702ea288050776b78001696732c0032080015b4e8788801e080052700613c805808fe01b000024818808000a308001a521e68d013601f9b002d00888300056426bfc001865ef9c03d826d45400220800527018de0809649581c008c0801ce1044a2c800a0806f61001a5880080805d4f0006b88016b09b5c002608001a5486700802a08004090409dc806a619368001e14c574000c8f799c00080800e751555ac800601c3a800100803b89009588805a61a544000c08027770008948042486af8000c0801f0f0023a0814c,
  0x3fe450001608029a7036f24800e18db580094080042700594080140809d3100422880120800293080085f006af5005e08000f100fc48802408010f31012b08012029f34001a0802b4b01b7a8803c080008b0b10a08006080472900b02c801c59d504003e08054fd001220802a0803d3303980c80c008074b1001b7480a0081d5a900018c800608054c500744080120a439af00000c811a080107336ea48800208ddd1d00002c819008000a301f85484b608087a9001398801e0800233006f8480360840d5f00009080020805c4b004c1c805a0b5fe8005e0805cc900306c812c020e5c009008b3e13000024800808079d5002224802a080591b000ca080300808405000500801203de5c0022081095b000408802a08964c0068080997d008e54801e0344c800c008003fb005b18811857dc08000808016d90011388040047fe8005c021bc0001c080d9f10030a8800c0800a6314c73080e6d2f31400465a706800080800ae528e3888096,
  0x800ad9210588800226ea140054019e8c005a081683d00062880c005fa28007204bc5c001008003fb03a41c804808001fd08002a1055fed003c0875e650000248042024b2804a00804ac300a678800c08019b1006e3080460a353c005a080013900b7f080300a3a10001e7d13cc00080800e2700968c809aa35f3000260805cd10003a4810e08008bf08bb08816618f63c00e60809bb10020308004047c28004e59df5400020810280006080134f001e8c8054080189d000d94801208017c9149f9080b419d6c800060646fc004c0511a4000608008531d2518803008007cf0110e8802408e25bf000030803646298401ee459ec804de0992137000024803613f4a0001a0802141007cf4803608001fd02d1008034269cb800900804e530018488006080279b01194c8036080124701d70080140801639000aa8803c081edf90000e080d2baaf4c002e1e79200158,
  0x42a6c00ee8269b000300801807003570800c431c88005c04bd000042082e76900008c808a0844d730000e8802a0849ef50001cc808202751000080800089a5da00812635a364038408780950000c480a602aea0033e0b554c002e0803263000d6880240800043080004721bc4100200802c9f01a800802a233914004c086c04001e080b5ed000258800e0813711000224802809384cd00000c803c519eac003c4aeadc0036c678f000200806d0f01135080d002b9b0004208264d70000fc8042080205f006018804808002870a6d2880b008018431bbe48803c0917c0001e3817ac00780873d0b000034808210000111b5af080f608020b900393c81aa0801e0b00a9b0800e080254300367c804210002410bab3080cc085071f000038806c08003fb006dc0801c08043250036d8816840cd8800b40800035b2bc908264080061104d658811608033d3079cfc801208027b30108c8800c0801159001ea08034,
  0x240e480012038a04007c081de870002f480ce0889bc300005080c008000a301b070801608005b3010044807208001e70171c080200800de7022100800414fa480012255bdc008408000b303540c81944a8d84036c2af8440006080ae2b0062c080464e474c001e01b28800a80845e80024080006d15762080300801ab903210080a8082f3d50000f0802a080300d0037a4803008499b1000474803602bbf0000e09ddfc006a01f920001e0804d590021b480900813b2500051c801823a1140062083f9000162222f4000208004270270a0804e0802a1d003b44801c08003a9123fcc801e080179f003cf08072227064009206c098020a02c76400ac02bb3c00ae094ec00456080043f01e414803208000ef080017f228251002408007dbb333f880820801b2f07db7480620801459043460808e0801e3d0db30c81081afa240002041f5000160839eb100018c805c,
  0xb820000780800f4760b4f0800c075168008ab312ac00662fae580030080004703f438803266241c00280801d4108c1b482f0055d2404ec15ef5c00363b0620007008004a3392100803e080637d00028c80461c72c8004408000df08001bb034a3100520e88e4004807f014000e080f9310010a0804cb10f78006e7148840010055104005a0421f800080322b8000c061fd0004e02b07c002208001516079b08006194b2c006603a7280048368748000c57ad10001e0800bcb007f5c8008080193300de7480dc2cc3ac00080801fd3000dac80f40805aa3005a2481d408019810064d480061a20e0000e0800329015b5c806a19e1b0002a0802b9700738c819a08000a7080010f01722901da08007cd28e9dc810c0803ebf0003e48198080025108005e700918d00682e529c00766dbb1000b6080018d04f2348042080001d08001d3287f8100fc,
  0x1946200006791774004808b3f4002409398c00a20803afd0133588012080060d384554805208002090800337011671001227e76c000e03dab0000ca4a2d8007608000530acfec8008080634300058c81240807c310090e480260800935002468803c0216b0000433a908000608038ff005604802004e26c000a2c0d4800140844a6700008080467aee9c00600c4e9c006e080028716470880725e750c022232323002b808016bd0558408366080101f04ea9480120808da70004708076080393d0023648002080094d5db66080160804d1b02391c8024273d8c000c5fd684002a08006b90090008072129ffc005a08033f1001f9880320802597011ffc80480788fc007c080043f8b629c801a080412101c86880161aea0400240800b8d00492c800e045e7800341ac67000120800f53024084802a031ff8004a381334001608003970271c8800c,
  0x9d37100132080010f080022305ac9d01460800d0f002f20809a08007eb055b6c801e081fa6b0001b080e008006110d0030804c0817387001278804808000fb01240880bc0800a6f009cb080240657c8001e080055d008e04806a0c406800020803325005b0c803c0816e05000584801e0e2600052008003f14b87c0801203176400060801025001290800208021e50208dc802a08156230003c88058080154900f258805047a9c8001608085eb00570c805c6728b40036054f68006a080401b000f9c837e0816739000198800c0801cf3013a10800208005fb017a648028081ebe90000e4800c07d484006808079cf008734802a081a1e3000fa08016197e1400742914fc0096081b90d0000e0801008010790e37c080248ce5d8000e02639c001c30b1e400140806f79000fc4807e0802e7f0049008066080127301967c812407c8240102080092b1b2178802003e07805f8020058000801a0a80024,
  0x236b8055a08009255db54c800c08019b1000a6c801c5bf374007a087cc5500011080161eae6c003c03e9dc000808009d9020a8c800c605a34006a080260f0022b0803c080003b04f5d88186083fe5100003c81c427ff8c003c08527f300009480840946540006944918001ed9d01400400809f8f00e36480141f3d14004639de48000e080a057000b24800402a2940096084c18000c08003550800455007981004ed621ec009c04adfc0014084bb7100003480dc0812fa300023480de08000830800097045511026a080003d04b50482c60800ec30044f0803c08fa9b1000058802e2f12f4003803f46c007808012b9002e7c801e08002e7007e40802a493dbc0070080008b08001e70d9f750012979248002008005772282f8800408000490725a0802005d520001808051a100c01080360814c450003c48036080040f012568807008993d900001880622c3b540102080109d09c3b08070,
  0x80084100c194801606498000140802a5f000538802410000c1227bd0800408001377bd578801408e46a900002080368ed2b4004c094824000802f9bc009408010b14139948012ab4980001e0807a6901035c802a08004190112b080300931da900003080d40802e930034a8800c04ced0000ac1584c001a080011500e6d8800a260bbc003c099de7500000c801e08016c3003240800e0489c40012080a3d5000280807001c1a00020808160007e080025700eefc879c093fed100000c802a08be20b000078801205601c000c080009d5308a4803208006497352a8800c08003290401e0801204513c00220368e80038080016701119880f40d81e000320800d0100267480b408003f1016e74802208018f5047790802cbc358800280803eff0026588008080006508000c70632690102031cac000408001911229dc80140800907002ec4800a1893f0001e04d99400601bf3540066,
  0x801549012d30815a08002390cc27c825808041e7002f1c805a9cd5d8007a08206c002e0801bd104e918800608000bf16ba7480fe6d66a0001e3a6f1c0018080121f1e43dc80460805c3301567880204daf3805bc038a30003c0803c9700172880020800e9514a28c80220f8670003e080b26900035c802a0804031046c6080f6080c4eb00018480f41d7c3c00201d606c0046080123101e1808036080d94300060c801a6967a000280800a7500849080300801697003a5080144dddd8002e29a60c005408d0b40002c2a8000028d193d0006c0840c0f00004880aa080295d003b2c803c13189c0010080e9b9000234803c40523400425a2a90001808022db002ac080020801e7106df24804808004fd01abb4804c0c55ec01d602549800d20801ecb01819c873013332c0078dab4dc0036080359b003eb880060800db704067480320983d80036,
  0x80007108001855256c1001498ef180016081a1070012b48026080033704af6080c6080135d0012a48060b31a9402b809741401ba045f9000e6c0211c0114428b9401bc080486b006f4c801c080077942c87c8012777be8001a08028bb004d8c8028a1172c0036ae8ad800ba03204c00420800115236f40801e080098f01babc8012061e60008c080335b0004588042055eac001e0800425302ea8804c08014e301e2d0803c08001a34113d880d4080de61001b70808e0801bef0a41fc808c0c78c401da08290650000588004080017b055020802a080179510cb848008be7104016818b33c00a2080071f004168800a080552b0020048078080002f0800557090fe50014080b93b0053b48312080034701f5b880e80254e8000c21dd7000b4080022d011da880420800017080005332d8f500146fce44002208000a3090dc8803008001bbd7464880020b171c007e0800a6702343880340803b1b00b3d08020,
  0x2dbcc000a080383300de30803c031f38016a59c1c4014808000d310820480aeaa632801280800281006298801608033a1004044800208004c700360880b208000df019b0c82dc080036d042eac81da1250b8016a039904001208010850e4e50804c0851f25000198800e04afcc000c64733c002807be1c000808000fb016964801e51eb7800909521d8000a0803ab700dd1c81040471a4001c08004811497cc815c3ba77400060805bd50055b080bcb246180060080a0c9004408802208009ef1664dc8008020fbc005a080009d02c330801603e9c40380042d9402c80853b3900021c815c3946a4003e02c420003c12b1c80016adf96400145ddad4000c080240b0020fc800608107150049708058076c80001e080014b054aa480320805ae502a2208040080033b004e608080024d600022321e1c006e17f5400100,
  0x80e7890005f4804a0b1478004c0801f9900ae00802c4702a8002408013932493a0806408000614037b8805408072d900093080422f496c0042080106900223880849f59a000660840ab90000cc8042080001f2656b08206080652f003cf4833403da1c014a05194800020801021000e24801208017e9073ea0803c08058f9006a48802a0801d630050b48004019e6c004a218cd80042a11a24001005445c00860800a490080c8801c07d3d00150080336701971080d41a9758002849f908013a13faa4000a8534d000060248c4005c75c7940052080135d004b488024430bc00062080644f001e1c818609f77002640804ce70004d880ac0800acf03dd708140080025f292690802808029c3008280803e2280f4001c03a8fc000c092d07b00000c803201d090002ea8d2fc003e0d1de80094961770001422986800d2,
  0x80bdb30054bc806a3632a00072080687100039c807e080c3ef004440803c091f68002408002777d0280802c080673701f678804606515400b4080006b08000ef0846cd001a628400001e08001c101589c80a225d980002408001159d0e08803608352400760801e1306bb208014b1dc5801f20800f470014bc816e100002f2943c8801813f3e80052080b173000834801475e914005e029c4000260800aa9020204802aadcf6000d6080089f00c69c807a5bc7000438080184d00181080820805029011094807a3e9188001c08002f51667a08084ae3588002601a464003a08001bb08009d900820900020805f2700175c8054087ebc001c39cbf4005a072f00000c351738004e0270e400620800859001a6880ae2be96400400804a8f026c34800603a8600012212ae4002a080065b15b5c880f0a089480024080017b02c10080c8b411300022,
  0x80154915028480d626451000540804c1501dfe8803284863c0004802824002607d69000589c8b80007e0801a891cdf9480e004f67c006a08039fb044970805a0800a999d7a8481ac5e5d9c0118080282107770c8030027984008a080392500054080060e40cc003205629004fc0801609041c5880480800a7b0041b8805a0800eef18ccb4800808002f500a58c80960800f7f002cd8803021ffc8002803dd5800560804e1900155c8018080393d00244c802a08005b3086b2880520bc3dc007ad14ee000cc0800067137458804610f6d40006024e70000e24a364007e08004bd017558800608002e37631bc8112080008b04aa7880a83f7f38005c0478a0000a0802eb7015b7c801808041090017dc80320800e7138a1d881c60a21bc00620801d8901bff88082080011b080022302dd5d0426080107b01dd488038030668002e08206950006b480184aa5f40014,
  0x46d4800ac080138b014580803e03eb24006c4ea85c00fa080156b198798803c080010779bcc0803210ee0c005208003f1029688809079c48805e80800049157818808c02ee500022054ce40012080d5b9001ea88080877148005406f6a0002408004cd19d458805a03ecec001c0803ae5010bfc8020036b140012082e6b100005880542a7160001c0800edb0097688008080124700233880220800fb35fcba48192188f10009e102af400340219840050083363b0000d4804c0509c40026084711f000038803c0800bfb00427080cc48dc4804c00803cdf01d02880180800a57005388818e080058f1c537c814e0f837000264b36a4002e0800a6f008268803c08034a5001e3080500800745004a308010025050009210000473369048046080008b1fe780803208052eb01c37c8082138cd800120800565028b3c8032192f70001e080008b01d15c800c,
  0x80030108003e50049ed028408882410000f481b6080b21300aca8815c1dc0f0033407ce1800740800a5700bd80802408035a1022f88800a0801a2d001284802a080341b0441308060080242901bab0804801ab80000e08ae2b700002c804c08002f50b8164801e027c90003608009fd002d5480380800fa30051f480cc03c3c400cc08006fd00923c8006080151f01929880040358b000180fe04000bca390a8011808003ad1307b880e0080793900302880069b86c4001604ab20001208000b512d89c80f020432401e2ca9eb80042053d4c00520802cad00c3f084280800f4304aaa0809a02be3c002c274cac002a08034bb00fe8080d608005a7ad7f6c801814e3ec0012154c80003e08008a506198480641e9bac001a2daf18003603a89400302006fc00522ce0c801aa080074b03120c8050099af4000605d518002808017bf0013c88038,
  0x318a40034080fc4f00261c803c42da04003c22e5f400080807b010009a4804e0800815207ec08034080137b005f8880420800425a7b7c480060800eef00b7d880540800199094da080069e484c0086080aeb9001fa880a20801f7b13e9bc80940800469184974808408007570140dc801208084f100081080f606597c004a0802063052e108028b8e12001402438200202081ad23000084813e25d820006208005952095c480601884ec004208065f300039880162a1cbc00d4156284023808085a300024c80260801645048008800a080632f0006548044080062b075bec80063b912000100800ad934b0c0801e08022db127d3482301b02240028c17ba4000e08ae1800227c5fcc00545e4184005c08eef2700005c802e6738d8005c05e280002408052a5003ab88034a36bf000a808003b901ed8080600805ced0050408032080328d00b7c4803c080025f0240ac80f4,
  0x41b48003c080006d07bcb08016080006b080008907335d000808001b7080033b00d43d003601a008002a0800509004474800a037920001235b20c002402b3ec000e10fe88006a01bf84003c5d0b64006683fb8001ac08587b300003885be08017f500a1fc803408007c355887c802a0226b0005008250090000d0800c0800c730112b8802208077e1002d2480e00800fa700fa34801c085ecff0000b480120800c610248b880020805b0f0215d4807c08001912dd6bc80c65c877000600801a35011cd0801e34e7bc00564405d8003a056b8c002007c4ec006a03dfe003b602d35c001e08041ab000a28807c5fd180001203b634000c13a634004e080657d0016c8803c0816da70006f0801a412bf400520801f9d0250f880840814e870016b0802a0800b9b005ea480623ca37800100ae8b8004208006fb0038ac8050080050305e684810808002930077b48090,
  0x800a9f001a8c8036080ece700074080b40801cf9082b08801e01e87400120e8648017a028e0401d82ea07c007207a55002240826b2b0000e8802e08018b3077ea4800e1defd0003a039774006816bfa4003a1824d800080800029080008b079109006c08001d3033f7080420800371005074803609a713900002080a00800f4700162080860804e17015adc803a08271310001e0808a584acc00320d8908006008370df0000f8808208012410d7b8c81ca08052c901033080dc22cae8001a427924000c0800283056144804008a57c00aa08004cf08c9088064272f7001020800137d59d44804e08004a900be5084da050274005c0b059c004008010a512c8648032080a693000580800a9c276c001e07f050001a56f8dc003c05aed400041d1324003c08001070d9c5c802c82597c00b402324c00481316e402740811a3b001d348092,
  0x8009550226bc802a080026529d1c8802a01c044001425c12c005206d87801dc080085103f61081b61f71a400f408031030005ac81ce080046309dc808006080153702961c80aa01f5e000307bc1c000826ce49c0090069c840024447e04000e01db5800480800c893be108801c07b8100008080041b0800757003b6101120800ddb00108c80720858c3d000048807408017f30cb2708010026430014406e4a8001408011ef0ae86080300825a630004c081723a4e4405884babfc001a09fec65000008801808010e700176880060801bd70064348024032474001e221cf8000405097000320802ccf000a9c8064286d1c0032080b4c10012408088080010f01a310800808111670000e08066080059530361c80220800b6f00bfd080d80805e9f0005a0806c0805e39011a188072081c8d9001014830c03126c00802cca04001208027ef000aa880040eb560001a,
  0x8001df0dbe948218083353500008c800a0a9bf000483566400006082a985000174802a0803c01059a6080180832dcd000150802c1c9d68001e08071210002fc800c080055100409c8018080009506812c802e080d67b00016880540802983000b708038080010f797660803c08ef81900002881cc0800067a2021081746a55280002080016103eadc8022080020b1ba4a0807808018df017df0804a030bd4004601d370005c04f5f800c408000a306a59080da08071d10052dc81ce08007c30066808274c77b38003201d04400ae08006c51b1aa8808e0338340038040b64009a2f66580008084cb800284a94d8006208001a308001fd01050500821023900054080153d026bc8805408020b10205e0800e080094f001eac80640800757acf644806c0a6a04002608029e3008d28805a4dd74c008e67da18006813b9f8000a0b5f1401f420b364010808033fd00104c8028,
  0xaa6b8f00000c80180800d690045b4819208002090211e08320080010701e3e080fa08008bf00a52480080cae26b000004807002195400089ae134002e180b7000f0080048b1f7b5080c803dee000a208025730006a4805202d04800660800dab023b74818223bb0800040804b85027a2080ae0854bab0002648038d05c5c0004080266f0023c4802008d4b400460802333025440803e1d7b14002e080009508000b5b9dac90126080049d263124800238f078020e08006f101370480260806ebd00fdd0806008006473733f08130080013900c8d0805a245484003c0806c6500032480720801b2f00e28080a80800199ad11508080046bd0001001b630000808030bf03cb00809608280c70002b4812a0801e4f008e808080080026b02158080f42adb48008c0836125000080801e03d1a400a00353dc001e080076d019f6880600800115080036d00e8c902000c3a78004e0259ac01561d18c000d6,
  0x801fff04ce8080061b39d4002a6b49a000040800607002b38804208e7fdf00003c80c60af2d80042042474001208008cb496da08012023ba40002108968001c0f3c00000c081339100022880c008164390001f8800608000710549fc809e0266e000101c050000d8055410007a0800bfb197c8c808a0941811000028803a7e4a7c0048b4d2b400180803ca700fe1c816eb732e801b8a86538023a08002ab00a1cc819e100c7800f615b0bc001e080044f013c90805e2693f400ce080004f08001cf15cbd900580af008000cb008b0000237ee8c009608064270022a08028d644900096082d8090001d4807a6d8e5000120800e4b061b1c802e0a40d0003c08026530afff8806635730c00aa08034a502a9b880288231880030080151f17e9988032085e89b00007c8060033c04007c287b2c006009e09400cc,
  0x80067f027bf080761db89c003c0b02a4002c0f2204001c0810c87001af4812e082261b0001a0815c08002a53df5b8822836b8d800340801327356a308038080015da46c8081b6080064d3bc8b4814208042830118508008080007f080062b03578100160801dc50013ec800c080040f0a9a7c8026c3ac300004080136700292880120401ac000c0809e5300cf2480600800281009d448134080100300c10481e00921d4004cb3eecc0044080044f490f6c80640432e4001a0803455003f08801606c354006c1abefc000e07ed58002808012d1004ea88006080d19900171c80180801933000ccc800c019b6c001ed34cb8003c6c12f00006081bceb0000b4802a1e9090003208013692c746c817208010c1545e388308080107b004468807e1332dc00040800301080035f010135004a08059f5001120806c08002f908003cb00b9c901740809887002e60823221f03c00240b10e4002c0807efb0003ec804e,
  0x7e604010e08302dd000350827c080641500f0288168080012508001b7014169002808000c5014e38800243eafc00420d02d0004031adf000240803079001968802c1b27d00078080050b4c92a0808808128cb0012f0801ea2bed4002408013f920991c801206cc180030084d2cd0000788002080e7170002cc803008015f70033048342646ee0001e08007f700abbc800405a39c00840800955036e34806c3607bc000c0802a89017bec8018080010f08001a3175c5d007808022630a9f2c80540887bfb00005480ba2372e802d8b999a800100bd04802f008002511f182880160aeedc00140b35cc000a09520a5000030803008006df400830802c08066c5006a48802208072ef001a34800208030850115d08046080328d000834802608527cb0000f88082080cc230002f480060806f1f000978801801d478000c0cf8a0001e080fd0f0009248044080094d0089b4802a080001313e368810e182914001e,
  0x801ab91723fc801c06e0ac00243633fc00241a546400181362b400500804d5103a18480100802ce3002274800c0809f4000c03396c003208002391d0480824c09cc373000008801c0800617007710800c1a1d98001e3efe44008c42381400de084d90500027880420804cf303fc8c809a080035f0864308062081a0c50000f4804602ad800006309d44001a01c3c00058151770007e080335f00053481ce08000ad08001011304e901d6080015d0800335011abd01fc08003e506326480f008468470000848078080841100ba0c803808000c70c8b2480060b6eb8002a08002bd2da2ec80288e4214005a01d13000380830c000064407a4001e416048015a022f74001806f204002c080051b11dd24802423d0a400b25d4fb000563fd2a4007c0c2e8c00d2486dc800320780c4006c08057470027c480820800257080058f0061f901ee,
  0x80132700209880344962c0004aac42cc006608005b30a00a080964d7efc03f0080481d000de4800a01ca40000228d41c015c0cfa9c00fc0b77b400040802fe700285c801802f67c00140800d2d00343480a608006f1003c60802c08f4e800420e4ca400220805ea5005ac080603d1100001e08000df0316a48006121128003c5d00c0003c080048102f508808408000350b2bc08026080a7fb00169480a00800b3f27540c80e4c80814002a080004f04dc8880482bc8a8000601b2dc005c036f74001c0800d790d595480567e986000a60807f6300e48480c20cc7d000f6d9a3b404da0829bc9000170800c08052ff00b1e8806a080033d02dec4800e0800115080037700f3c9005408556ed0003408046098b44000605347800423e2bb4001e44c20800781b0648001e08015c10453e48030bef044002c0812f01000124815c,
  0x80038b03b6b48028658efc002002b16c004608156bb000600817ad14174027834212401061404f00008080014b0df000801c0800c898c25a8802c212f90001e08031030005cc801e79c61800ea08db4cd00005c82460803191017d68800a17fb740080616f1c0088300b1c003c57096c006e0e0fe00012076e4c002a080010f080059900ff89005a034c1c00100801145029874802a080307d018480805001c1200066085a9c007c080276b001494801a0449d80058085e65b0000a880060800b6f00b46c801a080b6d700b04880b80b63e80632080033b08007090045d5013e07c01800b20800e8f014fdc8050080141b05dd54807008001370800175023ebd0012080d8cd0010e0800c20a2b80074080094f0b7be080160800cfb37ff14802c064354001c36e34c00300803cd1000654800e080023b01a558804e0800fb300eb7c802e08003590104d0807808008ef001980802c,
  0x1bdc8007abb636c000a100001f0cab008006090c9c0036080a5dd000198805c0800b9396c230808808065fb0003c0806e3a0bc4001c33d92c003e0cfa3000403a1130000607f9a40066080061f6be788800c0814c1d000cc0804e9704c4006c08008594507a4818823d11c012a082463d000bb8808c08003df0045b080ee0806037000864825408022bd011ee4824c082811100016c800c0804c9900b764807e08007db174760800c1d2af8005808000a325bf48806e01abe400540804a3900313c8054416dac00520ae0d80018057c18001a1be57c002203126000060af6a4002602bbb800460805fa1017574800608072b3000c9080360801e2500144c80aa08022e508afb08028080184908352080b608091f900f2bc82b075cabc00f609a158000603f5ac00b40801c1904886480441bf8e4002e0801ce1003f90801802e1a00002,
  0x4f065c000cc7cb6c000ed43b480076080127d00152480b02d2354053208006fd180e88800608001c921015c800809904c001c431d54004a33cdf00006291b0c00183c292400be627df8005a080354100618c801e07228800140daae00004a9da780038080024b0096b8801c0802795000930815c027588001e08001af080075500e0c500202be73c003408000a32435dc805008021b3001bc4804208000ad179d50803c080137b008048803432ccd000200d22f0005833f4e00098080084113a4b0800608030370021d4803a08099f100bb5080140805bf10006888010427fc800182e90980014034510001604e4bc0086080013d082c48808a0376940294088f9f50000f4852e0a0e40008208091d900147c801e03ba000054026da8000802f3c8003601b89c001e08038330023e0803c086be80010,
  0x5aaa1c0794039ba4001e027398000408042910216f0800e08039a7005254804205d8b000180803d9d0021a08030bfe000003405d708000c080628d00798080060801807002634805c085d73100010c807e0814da30025408048080024b050e108022080042700c414800604d76000203e7160001008000973b7480804808178bb0000f0801808001910d4f408012080018506e5ec801408002872a4ae48156124c5800406e716800aeb24f04004e08004e100dc5081f20802383006ef484b087ae540114081cb1900069c804208006830b81a08018081da17000510801a0801b41005924807272bee80012080034700b2c4803c08034690025ac804c08004190046ec8050081ed0f000094804808003553e96e4802a0800dbd04b1608102b6aa6c000a080033b00c6488018081a1cd0005888032081325b0025dc802e080004774a9788012080084100e7fc803e08002c5006d88805e0801231038ab4800e08000c1080010703c2210352,
  0x54b3c4036e0800115038270816008000833b541081e60668f4007408003475163348006641bd0001208021e9002eb4801008235c70006fc801208019fd00bfe880309175f8004a02f71c004608021d70066d880360e2c14007203be08001a1701bc00b40971a400c4022d04003c08d2f400eccd3ad400a008002090d677c83e6080658d015f588114080005908003590e93f1401c08035c301d6e8804e0801d3f0053ac804a6296a800060a607c00480fefe400e408399bf0000dc8048080a37b00063480105e44cc0078085eda700005480060800fd3001fc8804e06366c016408436cd0000f4806a080006d095a0080b4080050371f6588038dafc78001608000610800329052eb5003c08026b30136448002355780001e08001cd00af5480361778780004079050000c19753800440797b00012080269f003c8c8082080089f0022388018097c8bd000018801e,
  0x141420001e1261ec002a08033790351f0805a080565f028d7c80061e1590003c08002390081d880500802a6500f4d8805e08012c10b952c826c0800da3044b0480542afc2c0036122bf0008e03f0e40018027ad400360801ae3009c78804808048cd000eb8801a08020ef00d624805820265c0054082e44d00024c80120833875000258800c08067450003008146b2264c02dc022f4c00160845c4d0003908038080691700ce20806408006a3092c28802408004d59eb710809608204a10000e4803c0810bb3000e1c80260872433000020803408070c700058880e078fe7800d2082532b00065c8100be4a54002c081b8cb000bbc80360800623028930801008120f50006f080d46c3338000c08000e90231b0800608026f500956c800c080c81d003f348004080011b16bce48078022794006c7e312c002a04e07800544188c0002a080008950f064802a0a567800480f5418004e,
  0x2643f40022056148007801f368002030c358007208281990000bc8132080df3d0010d0821082f6f0003008012290410f08012062a44007e08030df0017f08022080184d0009cc8048643b9c005a080020b03874882340fe760001a080174106124c809a08170d50002888012081f82500141c803208000c7024550802e1ddc54000c08002cf01bbac802a0816403000228806e0803fcd003b84808e0801fff00ae308054aa0cb800060b532c0024ce4ce4002c237f340184bb82ac014a080432500588081d601de54007608005db0161e880e608005bf008354800a0801ca3007b488044294080006005ee4000180800869019e7080222ea7240024080020b00960c8020080014bc292b4807c261ad4000e01d570050407b668001204f8940052088264b000060804e0802f0500209480260d63e8000c08000df016b2080d027c0c00090,
  0x800493008df4805808004494b9564805a53497800380a7f480064080017b06f60080d8080385f025710800e0803445041dec8082080045d0adfd0803cc95c28004e08000ef06f4448030080ba2b0005dc804e266ee00392080fa99000644806003d33c000a08011a7016c68802008000b5080011507eab9000a6695f4012e4e35d8001c0800067201fc08080080076d0fc74080341251d8000e5b21e4006aab01080084084f69700012080385f01d0015008022390784d0816c0801433345f78802408002d709bfd0804e0b51340032080b48b000350801c080060d0048a8804e08008530be854802a02b098004e0802b3d001ddc811c08004cd357de4803419a81400060801319006cc0805a080ea8900029480e44aee9c01a008a104034e02bd68000a08314690004ec800e08a1f6f000038805a424bbc001c080915100087c805a08043930182e88008027ad80004552f00004a,
  0xc8cbc00dc9eeb0c0066080092b0059a0800608003cb288c0c802408000d3080013d027cfd00260801525008c80800a081e67d0003e4801a6283e8000601fe340022031458005a05f1b4005c2b3ff4017208beb3d000078816a0805ca700d6fc802a061630000a3c04bc001a080019908002090508e9002208036af008e74801208002950096c080f608033a100270c84ac080098f2cc59c80040491f400149c550c005e2f12d0003208024f507adc4804e080046383dfb081300808771000db080180801675001b00803c15f6d8002c5b4b7000580800581034f8080120805aa101b834800609e8500014080051500954880360801da700467c80700dc88400d23817380020099d4800d8548348006608008690b3ac4804ea29820019e08005a705d464816e03a7080078080025f096448817e0819d87000654807808293a500047480c8080025901726481a808020330010448038,
  0x1b7f7001300800509005d3080b6b2c99c00dc13a2a40054083d54100051c806805fa3400dc083cb7d000084802408000291bfe4c801a080157d001400800c08008050078e880a6080008913ce8484ac080bd0d00043c80a87735cc001c0a48bc003c55224c002622fe58000608004cd12b24c80c6084f0730000e080280240f00092080254f0006ec801009bc64d00000c80ce08009f5018a10804828196000c60800e951352cc804e0802681048958802208037d5004314804208007c90a5270802a795054001e0813d8100186080540803841000a3881ac52dce001a2089338300003c833e08011f500a1e0806c01ad58008e6fc4bc003008021b5001614804201e108003c080a0ab0015f0804e0800e350212c48006098718004804e1380008080240b02fba880040800059080007f24f6c100060803119001b0c80145c16dc002808000a30ca59c8014080543500df7c80060848380132,
  0x8360430000808024081cde9000dd8804208001190136648018089bd9700002c8042080001f146900801608053ef0008c4803c04062c00020811881000bc8804008009ad005e98801a0a58ec001e0b32d8000a4a673c002405eb3c008c080214f005f1480580810409000c24805a08013ed34d2508014c8321801620924a6b000034800c0800a7500e78c8204094bec0162d26440053a0856c7100007c8010099114002a551b08002a02a72c00247632cc000c082563f0000b4802a366ab00056080011b013424800a399510000e8f9564000a12a9e0005608086ef0001dc80520cbf7000360804a0f01a0c4805408024f7004b8480060802e57007dd0803c08009350330a8803608223ed0000cc802a08004a331a7188044347050005435bd38002e0800161080018d184735007408083cb001de4800a0b8e30000608059b100030c802a0801a2f009690810e145e6c0002,
  0x200480034080000d0800047d890010030080001d176820800c080021d120a988002081052300063480d811611c007005a744015801dd74006c27b9b4004e080144d00aff084aa0800f53131c7481fe083a7a100008080120800305006ca48010082662d00015c8066081c6d50000f0801e08254e9000384802a0804045000ae0801a08003d700c68c802e0801633241e3080540801a7d00a998803e080279d00193c801e08029bf097e5080040800b890902288024080011b0c79208080484420008e080004308f3048080045d9c003602a8d800105f8d8800020802b970350d480040fa11c00140800b297bc7b4801008006792f243480fc6f5afc004208001eb01eb8880504a6eb800228c95d4002608be4d50000288066080042d08004cf00714500100800469094d94854c084b6402040801327009bdc80661ec660003208014e301f274801c080035b0258b48020080149f01213c80e417a76400ae05a7a00090,
  0x80064700c9e080460800e570038f4801e0d5c78002a080014b08002510638dd00320800a617719e0805a0860e8f00002c80c60a56e00004080154305383880ae2be8c40126ce9a30007a04d3440220a58b2c01fa565be8005e08007e101e5348020020864004604434000e40823bf100010881d00e57c80028a2d9c8002a080716300072c804a0869d690000e08018085b6ab0001308012161b9c003c0802bfd005a14802a080006b06320080460800935004d7c80085086240072732880009628de3c0004080004704d2bc802a0799c800840800d3f0606f086360801307338a3c803808023c5000b0c804c0801fe7000bc480380803703063074801878ed74001008001b1094674c02c093ad5f00002c805a0eb07000faa3734c009e08000efcc2980801ca01a18002a34a70c003e080922f006578802258ddfc00020800cf7018790801e080121d005c4480c6,
  0x380000308000176f9e39008a0649a4000c0329c4000e0816411000100801e023b1c00b80800859005b8c800602e458003808000ad080038b024a190036084b0c500004c80b82396c4009608004cf00dbf0824808031f7000ec082d0d7cc20015c0805107000988801605d234007a080903b0107788054080236b02c2a08034082743d000ac880f008010f306457880485f5ea800f28db34400d8080e4cd00328c80400800a49371d84800809b174003a080170f011fd0803c024f18006c01f320004208393790000848054080e53f00069c818c08025d900222c80a408007453b1704800a081e3050000c0807e23f2d400380800107085cb48124080a6c9007fd48008080061fb677f4800a582bb8007a080444500103c80340800f95010fbc81e6080555b016440811c0804a030043b88094080003b077ee08098043e70006a0800fd9001e3c8260171e14004808123d90030ac802a08192bb001148806608001f30380848006,
  0x3a59d8009e0801475014924809608c14f5000050802815888000d417115800780805ea500b198802a0800cf101db84803a071d600014271da8000c08001bb01a2a0803c01aae80196185fc4001806b06400740802b3f0012ac80d6080048b1ed84881d4080011508003550152d10282024da402240800acf00524c800a080015100fed0805c16e1d8001206574400120a6a90000408078a100f918801a509c2c0016080094d0c3198800808005cb00291880480af86df00000880880647e8008c080727f00cc4080a669024c00c60801c8d022278800878c7d80004530fd00060061e9002f6165c5c003c08a505b0000ac8006099a79b0000208040080009d01b960800e08185ef00056c8280718ee4013402d8fc00760a92f00024a064e800181cbc7800324583ec00160805921001ba880aa0a19140012acf9700034,
  0x8057af0006b4803208049df04460080181ad8b0002eab09e4000604e5b80006080024b020634801268b2d8000c08000c136e160804408018a7004dc8800c235780002a0800fe93b8c9480280811e6f0000cc8008030dcc00a2027478001c08044c900a410800211fbcc004608002515a864080020b3adc006a091de800680801b5903f3f88060080074bbfa2488004082202d00009085d202851c03c43d080c005008011e70057a4801604bac8001408008e92244d0800c19e9c800600808a4f001408802e04a1240024080045d17ceec8012084de8d00033080020c5fbc000a0802bf303220880021cb0d40010080cd930002348032080134f0fc0708054af8308002808020a101d958801e08011391f32e4803e0328400012080374901b82c803403cabc00363b77c8002c02d3b0003408003970c4a2880380800469006bf88004080044f0e2350806c,
  0xbe320003c11e7e8001e03f804003c11dec4000c080010d01407c803e0805fe300026081a808004a357a7d08018088da00078080468b00c9f080082e7660001c0800c5b003d98802a0807a15000474803208001cd0461908066080189b000cc480420e3c2000a0080062b007fe0802a137a54006874d46c01c8080043f004a24817e08000c708002f506d5f100240801cb7001638820008002c5066e68805e0b9934013201d3580002080056505359c80349de864002c87496400ca08005ab14523081ac30597800280801a87035538805608000b508004eb01717d003a08000e3044f2880de11bc2c00080800a57b8a3ec807608037010004b08008080e2c10015a0801608003cb004d1c802a1d26e0000c051d68003201b524007808000d308000f1028b8d0090039514013009e22c0026051dd8001e2103a400900814b010015ac8004b1d944085808a718b0000548018,
  0xe5544003c9d3d8c000a0800f530688988072080038b08007270069fd006e2c25c8002a0809a550010548078246a1c005808022a30047c4803205e160000a0819993000444802c080509f000f74803a0d4d0002842520c801140802c9f000af080360800c11014b3c803a5ca0f0000602b9a4003603358800380801279131ea88036082e41b0000a48426080038f00f49080060804c0103cf648046020238005a0421bc00020800851023e0080340800df300e868805a4624bc001e79c3c8001a08024cd0096dc81980805d3d00641c801002e9bc000608005d118b0288048080084102f4a8803008006f7345af880543de180001220a7d4001e080179b0047a080480802b8d02307080ba028cbc003208002331f0568803624de7c00581f5aec004208003ad081e28805a0912997000024801e0c6e88005a060ccc00020809053003c508022021dec0006,
  0x805dd7004a7080780800c9500bac080140803bc3011458801208287a70000dc802a66b1e00012022aec000408162b3002ba48044080748900b134803cd6de6c001602a078001802eb180020080040902db6880120802bbd0048f480d208003f50060b0800c080595d02fe18800c080eac5003ee0801e081423700034c80fa080c013002d308104084c9803040812ac700036081aa08000bf03f4bc8152043b08007e20406400280a3508b00000c80b00657d40004080745d00027c802c029bb4001e080009d080018d0e4c21000a01fac4005c0800e3500123480160800b5d238ff8803e08069490004e4804c12a67400020802f45000530802411e358011208000970de144820616ded800ae080131901a5fc807c06f03c0024080417700806480a808006bb2a069c801a082a3c70000e880640ea030007e080010708002b301ffd503c008026f5004404811413743c004a0a99525000008804e08be2e300001c800c,
  0x1197bc004808004c100a5f4807c087df11000054800c1d9afc000c05a63c010a2b7d88013c08376010003608006030c3c005c478b7c00060802ba301691080180800241137e60806c080823f00075880900dd8a801080c5b1800160295a4009e08014710011508090080de9d005990803c080478900069881983d1468032a0801bd90548bc8076080166f0025c8802408002870076e080300802cff00678080780800c7701953080143885b800340801981000c0080d22e1c1c0108041d24002a0801675036498803e36bddc012a58a2c80012244b2400380801e8f0d58ec8030085782900023c805808000e5080010f0ec61d002a080149f1fe3308020b69b10027a11886c00480800377007a94804a0806fd3008b7880cc0800d8d169b4080d20803607001b74811a1ae3e802746aed8001be72c91c002853fd6c003208320750002f0801c3bc50800b4,
  0x2325c003208007d3001c58805e43e7a40024080260b000ad48044080075104bf4c8006728ba000100800d0f47604080300290a0005a02a66c0026027a60003a0807cd5005dcc8036080010d080024b07a101001a081246900214c80c4a9b534007e0804819017868816a0800e7d00179c82d011a914004e0800455193c788034699e10003c0814ea300364880e408005db31a7908108d8d08000c284bb840180be56d40088c48e94002008016eb002d14801e5a5ff0005227de24003c047dcc000608082070058c8800c226230001e0811f590014648002080ab4d00881080101cd2500018080038b005ee080021d992c0010080011507f5e4801208003d113d98880360ce0940030806d6c004a08074e7001228801e085893100002c80720f81c8007002cad804f80802eb700cd98818615d794000c02ccdc00080807a6901630c8078,
  0x80151101cfd4808c0814ac00300806d27000ea480220801c730057c0804808008f90076b0805a080016f06f594802408015cd05b02c80081090f400d6085edd700010881d408077350004b0801eda75dc0068039bbc00640a57a8500000c80140c301c010c39cffc0192863bc800180804ac300862880740833ebf000200804e0212fc0106080062f0297d8826c229b800012d34d440012084bc3d0002a88048038908000608036e3037d7481860803761000c10800a08000b508005d10194f5002008000670600a480040bd83400a40800cf70f3f6480780482140028084fd27000084800e0980b000e20219b400de1e9330019a1580ec01da052d3800460801979052b248006080762d008250803c77f538000c32b80000120800617034b84815e545ba002aa0805c890004bc803e080020b0e64d0804008001df08005c90085b10056080018d00b26480225a77a00042,
  0x80099b03b4208190080035b0b4f00816255d244000e08001071cfb2080105568000152080183b21ac4c80b45b0bf4002e046f68002a0526d4005a08007270773d081620800293040f5c80742150d40052078840011008d1a000d2081752700023c80cc4aeb340022080051b021ae080386303b000d80e0f8000ee0800a990403a480b60801025095fc880420815d85000eec8058090bf400a40807c81011c2c801c0800e1713347c8072080015d04e42081b29e8f2400900806751000cdc802429cc2c002a080c457001b808036602d74004c32d264001e0800d790198c080080341b000ca161fac00980851a6f0002b4815a062538002a080166d0023dc801e058cc801a60809ded00084480880ffe7c00020800c9d001928802a08076730009f482826dddb0027605dbfc002808c0940056087ca69000028803002f3080016,
  0x26f98006c082285b0008808064baebc8000c0f0960002c0801867023ab880c4956640007a08622bb0001ac801c080020b2aa29c80d40813b110007b481fc0800ffd08802c822e08354fb0005e88002019e4c000c085a9c70002148012089dedf000028800a0256d40026080fb170055a8805a08437ed0000bc801802b52c004c084a740006117d50005a080e2ff00027c80188130840132080a58500334880922951bc0078082bb61000bcc80ca080016787a08081b608001996f45b48032595f100004080052f085158801a08004091007fc803608af8fd000038812c70135001a40808cab0011988028100003d1d9d4880600800035080006d26f959001244a5c4003e080356f00a3e8819c080398300468080600886dd10000c0805008006790717208022048f54006208004e1007aa880ee0d8aec0212c35338001e14aa6c000c30eddc000a2cec5000a2080549d004ee48026,
  0x8072ef0009d8806202d88c002a080748d0002308070080004f9488708030080260503bd3080682082a0003008005f30800008016045b34001e01ee2800a813951800e60800be10018bc81840aa424001e0820207000078803208003fb0145b48036080314b07f948818c080135d054a1081a215072c023c0806f8300213480ee08001a5112d28801805fa1800e4039e40002c3da7c800e404f7200060080041b1952e08022088a39d000084801a0814b850029f88016080139100344480020800ae5009b1880d0080135701204880024795ac00347ed6bc00380803bf5037e4c804e0642a00016083053b0003fc801e080585b000348805006e708012a0801fbb0ca8e4800e0809f3700042880e20261b40176430138012408000670480f0805a08001a500ed54809c9ed2ac013e0800fbb3780788164080b069002980801201a7dc00640e433c000227bef0009c,
  0x3972c0020042ee400104a97b4000808004a3051a6c802a08279050000c8809625f01c019009638400bc74002400a62a02e80008021838024a08000a3026514802c08003016256b483460f7170011a18a32c00380880add000044801e0359f0002208005510359048006080138b1e70e0801e080ebb7005304805608a328001c080008901b48080260806b590087dc8012080122b0a5ef08078db60e0005aae394c003630d600003c0805347000fe88160a028b800300800443093438802003813805f40800dcd035ec080eac1f99c00240980a400220980a000200801aab0bd0e0805e03ce7c003e08000492466e8801c084265f00021080180396000044053818001c085a9e90000c080060cbc0400ba0807b5f00384080cc08092a100f4c8809e043a2c00100800a850021e4800c349914002a1229a0006c,
  0x803413033eec8070080543b0099e4800e0801d750132e880100800581d15578801a08000e908001b101b72500760c0c480014043660002e05bd1c004e08e7c85000018804208021c701d8a4802a08115f9001d10800e0850e370002cc806a0808d0b00c4e08002094c0400122f5288002203fdec001e0fb0e8002c2aaba00054080245f00348883281ffba801b208001a30be2ac813c080036ddb19ec802001d65400060b0600001008136000e008090df007e20800c5c514800b80325f8002602e18400d81d3c8c002e081abcf0015c08042080958100486c805a296418000808020ab007628800a08000c18c0acc802408406fd0005c4801e0801edd132d2080741558d801f20801c270031dc80100802fa5002a2480060800c61004a8880300af908007a08026c300a58c804e08065a500daf880460800151a9e5f481ee1a281000940801d4b01a29880cc0802e2d007bf08012,
  0x34c97800400842a970004088012d0b6b40014ccf4ac00a808d76bf00002c8010095ebc0044080010f01a984800a20d9f0003c038c88008a08001676ae0b4811c06ce8c009608058b50009a0810c027b58010a080fd190054ac8306080099b01a28881aa0801a170018dc80220801591002d3080421e1e9c006802095c001608010fd0d1eb080140800ac10a3fd880040814cd1000720802059bd2000360287fc00220800649032bb080c008004490e7bd080360809c5f008db48062080111500e3c082082b3c50003008017a50636f08018080dd35000ea0803601e354000e080f38b000188801249528c001e080629f0038188028080003b0800083051e2900542cdb40004208000296a6a94802c1c36ac006404f83c01b8191c7401900800071080020914b67500f6034da000b40802da900061880260525ec035e06a3b0002c0577e80082080a28300330c8008,
  0x8011c5002d50800c0b0938001c080059306f72080185e98f0002c08186830000f881c20de35c029a080183b1c23a0804c0c55080032080277300ad0c801c19eb94000e080069d00fbf0807802572000881506f0009008004c1090b70806c080013707bc78805008028d50052a88022080ae590004d481020800cf70152108066088de1d000054803003c15c005c4e8ee4003c080f96100031c80540800cb300117480367b1780001e08120f5003cac815a080c3d3000150800262401c05b208020e7006ef8800c08936d300005080120800ef90014848004080049d02c43c8050da399c000c086df2700011c805415a6b4004208011e7001c0080040d0ab80060065358002606d694001208000e503ecd8802a08a5e400580877d4d00003c80080801169307f0c801808006ad00845c802a08000710e6030802408002b305b798801c0cbc1000063af59c00620800167080024b0135e1009c,
  0x8001a30149988010401388016e0807c190004ec802c04e71c009424bd8400c0659d24018e081947d0004f083b808009857fd10081640801da7016828801e2722fc00ac09764b500000c803005c8140036083c7610001f8802cd9d68000961e8cbc00360deed8002408006ad2337e0807008009fd7209c0806c05545800a404bce00064080042d00c4f880747263b0002808083350002a080060861afb00015c8006165cd80044467c00007008007d31e79e080909dfe0000ec0810873000ed8812617a52c00780d007c016c18d79404029079b0002c0800511008dc88004092fd000021c6c3c00ee0893f83000030802408003a905ef68800c0800445223e90802008359cf00007080309033500040080015b0107d0800608d7d401080800b15350a9c80140e2e04007e3d74d000b208005a70075fc83a40802f0b00580c805a,
  0x9f684006e08066800400807ded0005b8801a0801e9502807c800a0801087015fc08014087966d00012880280eb51800060826cef000bc48030088547d00002480a20c32280024080079f1b0f30800c5785f8001a146d8c002807f95c0020081eaf300076c80580800dcd003aec8090080026b08e05c809c0878e2300009c801e0800c957cfad0800c01a1a8004808006ad495fd8801202e2fc00aa57611001d446c92801e40806d270008a08012080050900369c801e080052900bf4080200803eff00218080160809ba7000534801495a1c4003a5b1cb800a80800a3174ea28801e97910400540800cb3869a54819a0829b5b0001f081a8080078d68ac00808c0322280066081589f0000dc8184026c7c000e08030df013f28802a38708c01d2028500000805de900010080f25f00015080369770640032036a00002e080047f062d9c8008085de810000748006,
  0x2abe8021e04f5140064082c7530000e4803c10c4c4000c0801faf00fccc8032021fb00036080c9bf0011248010080074f007a7c801e08008dd032fb8801408016971fb740802e08163c00260806b0f000218802e1e8814000608005c901b210802c0e888800543649f0008802ad20006008035a1001860804a0801723001994810c639b34015e0a7f78029e14b40400ec080005326286480ae08be1ed00005882220800d2d0013f4807806f13c017e08011ab275e98802c08219fb0001008030084acf30001a0800c080201100ede880640801e8f01b9c0801202c994002a11761800c636c60c00060843475000090800608014210b8ddc806e0802bf900b2b8802e13257c008406bcdc0002080061100b2a0807c08000610800083161e99002a1de3a4006808003a10d5dfc800a085e96d000090803808010850035c085dc0800e7d4565c881ce0b19ac00b4080156b169fac8010,
  0x83f7ab00015880ac08011a700b1608018080110500c930804802fee0000c0800527066ca8801a7c3024000408006839d77b4801a0823f0b000628802408175f9001eb080040804ec10042488042080427d0022a480301e1d7c00500802ba9000704800c0800a9f004c84802e0519f00048080008b79b0008026541d0c0094080a10b0039cc813a0334b804a408002950653b0828e218764007c0586a4000e088b53500002080340801871003a6880305e68a800425725d4003803d2f4000408001f7cdaafc800e080094300ebc0804c08211070004c880b404d7c000c00803bad01c5c0806205fb1c00281ee364001408033a3002bb4801605674800503922b8004606221400c2028fb8005a03a964001c5eae14002a08030fd00df3880081a9798029a0826d6700019c80a6080020b00c2b8810206906c000808083d700b28482520800f0d24e8a0813c,
  0x802bcd0258dc81740bf3d4002a080038f7006a0807c228e88012e08000df08002770d2d0d010c080364f00bab4805608041bd003148802e4a6d84005a2d5988000e9a76cc00061f71b0002a081a9ab0021ec80880e84ac0050080867500803c80e8080001d08000254a5d1d002a09d03800080cba98000c0800d131c7e40806408026150cc07882a0183ac801ee08018550723ac82b8044a14005801bedc00f80759f40064084db6f0001a4801832a4a4003817b81c00540771c40006233890002a0934bc1000034804602a75001740800b5700283880260fd57400a21dee98003a08f484002408015bb0098ac802401ab74001a08353330000a0800a0606e400120800cb301459880207af64800120807e290004948082080159b12e8808020080610900c44080187c741007e020000056d02d0819808f9fcb000020802e0800a970233f48026,
  0x607a7000300800fa30018308002080012508006bb014a15009608012cd002bc0801c08008bf006078805408003c72cfbe0803e140cb40108081f64f0002ec802aa11800002802eb30000208043f9001e1c806a561618003c0ce760000e0800ddb0a2ed4808a615a30006441908800120802441000d448038080043f0041fc80220800b650d7070800e08007c9001d8c805a08012bf009d40801c0802d0700c6488050080d169002cd8801c080009708000ef7cb93100b40803481001b488014080c41f0001a080886c8070035a08001b101d2d4826a0800097068bc8802602869c0046bb815000960805f3b014ed480020638800048cabcb0001c8276e8002a080042d17052c808c1c47ac00161033e000420800d3f00272481d4060ad4002c281114004808d1ce100004480242f6e9400180802b8d00551c800494e47400c80800313065ffc802e17fee000620800a677bdd848120,
  0x80023b7ae4a0802a089ca67000054804843d6dc003808067850058fc81e4080089b00216c800808acd4700009480280912b4005002f08400160800d13001698808a080d1ff0006b48008091709100001481080801ca301bcac84de0800107080049d026fe900c81a6648003a0800fd9028b848018befd04000ccc3d5c003c0812f3500044480140801e4f004a6c801202c70800303644a8001c08015b50048c0801a081a42b000284814451b9e4014ebcb488013e08a5ac00022a092800121ce904001c08002698e1094800e59cc90003c5f90a80016af659c00381bd30c0084080e2bb000b9c80700805b4b026f64844a0806f530029a082c4080010d912378800e080303b0108ac802408015d7001324801202f6f0002808020c5049380801a0800a6100ca048004097becd0000248038026054002213bab0003808005bf0552a0803c08003b9012da8806c0805c7500515081c0,
  0x805455000900802c08004e10121b8801c08000119a1550805408024b5024bb88030080059f0102d885d208000f1b55c04800a0800335005c70805c08000d302aea88006080013308001f7068435000c01b7b4000c068864001c080025952511480321521e0008e095d2df00000c800e080071f2a3ae880103128e8006808b031700008880dc8805c002540801afb0018f88010289b78000c0343e000b02f8c0000180e0bd0000a08000e5080041906078d0062019988000401a7f0000e08016b5001bac802a080010704da80804608129fb0001a4805a0f9240003208003e50c37948028100be4002c0801f510066ec805408056ad00151c80640e1dec00fe2f916800ee080007f0466a482c602fda002640805a0d007da8803a08010210ef8bc80481b9ec4000666dbd800684c460800241789d00022080079f0463bc807e08048b90015f0800c16be58003210c1ec000a,
  0x25cf580102080075100b954809c027b6c03ae08cbd8500005083dc08000c508002230f91f9003c080005308002dd151ce1004a53f63c000608024790008008046080481900057c80241674540026080004908000c107df21001e02590c002a080dcb500013080040801f7b0009a8800e0f3dc4001610000430800083070e01000601d2a400c003207c00080476bc006403233400020800ac10024f8812405a5d0000e01fa9c00160fb6580008080004f069b9880180805053011e28803c0f53f0000618c3dc002e2a658801340800025121a8083dc080006502677880082ee388007e0404b40028782bbc00a8191fac01d608006fd014ed0806c29a29801de0229bc00660800fe905979080120800dbd1e3dd48050082e1bd0009648024622894000a080394d001dd080143125f8004602abdc001e02b80000140be3a800ea080042d00c7848082,
  0x8003fb906410801804ac60006a024b940020080758b01406c801e0800e5d02b2b0800608008511064ec80364a2a980208082cf2f0004c8806207914400720800d8501762080120802e0305cb6c808e6dc620000626a87c002c08458b900007c801c0844c7700006c801a0802a130aed90814edb4efc002608000e9080029502244900120562cc0042339800003008054e9002aa08052080055d013c4482a819875402da0804325004ed8804a080aa8d000634806a2d55b0005408005cb1de008802c0f685000a008b17cf00003081be396ff400e8040a4c0090087f7ad0000fc809602623800260800b1b217bec80242849bc00049cec64001a080189d003d888024080cd090001a0801c22ee8800141f864000280833d490003f080060803b45008754803c07f0a4007a080005908000ef342089004016dd18000e07bf140046100002972ced0801404d1580060,
  0x80085d108888807a035e34009c091341d00001480a23664b80096089bdf500004480300802965001004808e03b64000fc080006d08000a33ba8e900b44edb60003609f624001e08007ed0079c8800e514414002a080064700c9f8803a081de55000a2c8012656850001808022ed009300804208577cd00003c80180802ba905f46c80ba0a0ed800c608067e50026f4819a09695802080808e7f00292881924ca784001e0822f21000258801e0f7bfc00360800269006000802c52ef5800240817203000260801e0804ce700ab6480640800139016dc4804a08085d30004788024080d82f000380803c02bcb8000a0800cb900eb44803008001c91a13cc81e60801faf102e2882e808008e901f2a8802605d8cc002808002d7bad0ec80140828135000514800c52864c0094080445900317483360800b99973818817a08036f7000654805c80d0ac000c08227b90000bc801e6d4eb8000a08086c30036fc8092,
  0x80024148bf80800a01c29c00620801139005758808ea28b440014080092502a0648006994a48005e02141402c40d113c02166f5a4802a80800d2d60b54881a80e0a48000e08003d70255f4801c080006702b5fc803608016f90f1ff8801aabe3fc00344c8594003808018eb001f9480340807aa500a9ec8054080122313e2c480085a9dfc00060a1c30003c080315d0896c880540a2f35b00001081020803f3b0030d48070083d6870005ac808008004e10133e4800a21eb9800c60802717046e6c803615e9400002082909300077c800608000470875508136080002508001f306cd2d0464080232f0020cc81bc02a944006a0810b25000150801497328800ae25cef4000c089846500006480460d4c88002c0806f2f001a308100083b4830000f080660801c5500ea54802a100000d7568d0804a4d2b5c001e0806037008bc0802e4c6efc00800834b3100011c80340c23ac0012,
  0x15f84c02a82c31ac002a080028d005d38802e084694f00008480180837c4b00006c80320805fb3017d88802ec10914003264cec8001e080178d019f0c817403ec9c002a,
]

theorem S0 : RSFrame.seg 52065181000000 52065181998634 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004104100401105111144445555555414555540154515155145154555555454555555555115555155155555555154515555105515145555155555555555555555155155515555555555545555554555555155154555555555555515555545555555555555555545555555555555555555555145555555155555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555515555555555555545555555555555555555555555545555555555555555555555555155555555555155555555555555555155555555555555155545555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065180991808 0x0 D0 7704 = true := by decide +kernel

theorem F : RSFrame.finOK 52065181000000 52065182000000 52065181998634 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004104100401105111144445555555414555540154515155145154555555454555555555115555155155555555154515555105515145555155555555555555555155155515555555555545555554555555155154555555555555515555545555555555555555545555555555555555555555145555555155555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555515555555555555545555555555555555555555555545555555555555555555555555155555555555155555555555555555155555555555555155545555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065181 * 1000000 ≤ n → n < 52065182 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065181000000 52065180991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065181 <= b) (hhi : b < 52065182) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065181 52065182 RSData.cov b hb hlo hhi
