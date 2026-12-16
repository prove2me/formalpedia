-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065050
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:17:51.836342+00:00
-- url     : https://prove2.me/submissions/76e3d06a-8481-4f97-a8f0-ac3f581e0add

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065050. Every even n in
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
  0x6c33600018030c30004e080004708157cc01e0800a75202ea88048080017f04dfe880080801f7b00341880241bae700052080fa5b0055148030076dc400020802f750728a880282e4a7800bc4d0720008e9f4fd4003001a49c0042080299b05ec20803008002dd023880800c0800259012c188026080933b002bb480343000003934c24c01a08032e905ac808036064f9c00a0081a2c10006b480540800199201ec4807a099778007008006f71923d8870408024fb005450802808001330987008018080074f099030803e146204004e5957a80082080546b00b82c801a080002b32a0808036081c1cf0003ec8006020758000c39f350000a58fe6c00a80835cf30000cc800c088c5f700003c80500831bc000a0936c0000c080692900c2e880020800f4f01a77480420800d01018ce0801e0806e33003a848036080652f0011788004353b50000c08206e1001068800c0800ed10096c094a4,
  0x57940003607d36c0060064b0400225a7b9000cc0800e213b197880480800cbb0016f881700c303801081926c800b2187be4000e2256f80178089336100007882c024fde8000408000fb049bc0800608003fd0040d480300516b4001a0828ccd0000e080b408001070a8d28809c0806fcd002d80805e08009e3002f6480a40c4ae09000004802e08000c508001d30b91610014080018d0bb088805e08019b5000a44802a08009ad004ae8808aaa8d1c00740840ceb0000c480ea08041f9020e48810003922801be028a84001e08110830000e080100c15c0004402d218000402c5500084080139d04cae88038080eb610002a881bc08038d5015d4080120800d3f0079ac801c08165b30005dc804e164c88000608000c10194f48096080636d009a5080246837d8002608012b913708c854001cc5400067d35100034080251901ebb88054029ee0003c0205980024,
  0x8003cb038504806408046df0006cc805c08001df08001eb0d89ed00163964c8006220663c0052024fc000300801f9900192080085a6770003a821ba400140275a4004609f200b00001880200806e77011cd88004080115f017760801e0800bc30016ec80360801e25065448802c08003a1392960808847db70000625f464018e0800a1f02d63881c80800c070034288034080008908002f502f2b1002a08016e101380c8006080f7f10009f0801a022e8c0060042bbc005e0800f0d00fc60804e1d582400263b3008002a080fa6d000e2c804837552402a60b37691000008821004cb5801a2080c73100015c801801c71c000c080050b07d6348036328dd000cc07b528000c0800c0b04194080184307d0003219c514004c756dbc008c725324002ec69c60007a0817ae5000b8c80b44d774c004c71315400660820db50001e0803055e4800020,
  0x800c610048488024080000d5cd0008020156040001e055f34001c080059306ef64801e0801d710be4108008043900006401b9a8007e19e7140026080143b006710802e08001d30095f480f00a1fadf00000c80deb34d6801e20802e5b00474480461feeb8003c08004cd1d2110800808002cf080041b00e06100cc08016a9000dd882ac038e10001e0bd89c008208077e100033080420801aad007cd48024072ccc008408645a10001bc80a2827cb8001a272324004e08b549f000068802a03b5c40090080121f00203c801c0835ecd0000cc801a0804ee90023a8801e031d8c0042080c2e3004f7880040810a75004aa0802008020c50047e0801612eebc00060800133921b88800c020a3000306ffe1000ce45230c011412dc0c00a8080e87500205c838e2ce14001440853dc100010880062ec26c0020080337f001acc800419ead4012208000d3080044902b42101e6,
  0x896083000048803008331f9000078800215e4640006080037308003ad0087b90024081ab8b000dd080400be65000660800623596ab48030080b2ff00b97c805c0801025235334802808006fb041c1c80a8080017b712824805401cfbc00d2080044f1898a080c808011ab00133082880800a39009b0080960800565006194800a0800c11012fc080b4392da8006c093180000e080082750cfec833a080094db57c7080060594e4000e0834b80004080aa710018c08026119734003608005ab045f5880180b93f80070080009708001250324d9003e2e105c008208003470313688014082306b0007908046085c44003e08cb281000058807c1a25f002ae3772b4008a319060000c2bfa1800109c89e80012080156702460c804808694730000b48062c3719002ee429be4009c08003ad003de480720a8b680022081c91f0009b4802a0802a9704212080e0082a0fb000ca080400801b4f00a620800c,
  0x800827012024800808001c91191d48042081ec9b001648800a0dc20c006e1e7bb8004808014b103c7a88030080179b001c2880108206f8001a0800397021dcc80cc67052c003c040dcc005408a0a4000a098c15700001882840fda00022c080150502149882e80b11c8000c179640004229906400080811ecd0014bc8006043d6000360865add000074804c08006c500ff84802c12886c00060805f7b0149c880060800241063ca48040027cb4001e295dd00008547060001608003cb13956c806e0800445d141a8804c08051110198c080320f0f64004e0972400060045080006408001c1014148805a080ec4d0007d4807e0b425801ee08511250000348130080f821002754824e23ce1001b0cff71000040995280038081a25b000668809a080036d8b031480805ed7a4007002006400243d7124000e082b0730003a0801c,
  0x84ac2100003c802a0800f07260730802a079c8c0032085bb010000688024080266500f910802a0803661001a9c800608012370059f080720215e400120cc8f8003c0800b9b3430f0806c080551b0005f880165b15440020080041b036df4800a0816b490000d88024732c90001e821e2c04b203caf0018008123eb002cf081440800d85002ea8801e1577540070855bc4003e4a4490002408016c300225880220800fbb0d065c803208048a10010a08046212ed4002a080008936630080300842a0001a2e196c0016080f2330003c080363f3294001208014750e66d0801208509f500003c802a026fb8001e08000a7080017b11f1b500063eb710001408006bb0022a8800c0cbb1000365ed4c4002e08006cd134c2881ca0800aed00437c822606ab7800ae8328fc038601a620000a02222400246fafa4000c8908bc000c08005d5005544803c,
  0x6940f80048080002b0e90e8801e148674006e0801e25014d208034080101f19c038801e08012fd2cb89c801217c5c80002060f14001c0801ead0039e481040802f0900071c8274080005902becc80980800fd107ec34804608003370c9f90803c08016cf07d4d880120800aab002e748042080f21d004ad08042080095f00c8dc802c0803c5304c0c4804603535800e608025b100100c81a408003b300c4ac803a08004c1015660803e080015d07937c812608022750941f88004461af000f0413490001408003770127e8802e7e40a4001e0802597003e708042ad243400320806e93000788805a0925ec900002c801c07a484001e08012c1002ca080383f43d000700800125080035b04d851003ea0f7fc00280ca1c4006c12cf3c0020d636e400420805903008998802236ce94009608004bd0800641006919004208047b1005ea483125896b000aa08589bd00003483c408252df00078c8042080013700d9508006,
  0x803259003644801c28d55c002c080b8af00032c8006080317f035c788084107690008e4c68840026080887b00a38880122331c4026a0800d3d0010d080ac24ee380030080da800565088dc00280800b1106d794810408040bd0021a4800a0838e9900006080440803c0d04f2c882680814f1500280880540805fc50002a08048b2f530001e08004bd17679c801e080e46d0023e880320800f0b012f4c801e0818a43000958802e84e43c0012080138704d6288018080021d5d2538806e08397550000d4801c6f479400800883119000044802a0802f0b088d60801608026150023c4806608000950bf44880bc080244d000d10855801c340001606b46c0074024674004c081edbd00075c805408006231cce3c801408036bb00160c800ace94f0001472cad8006a03cb64002c08003d71527ec807c080044500795c803e08039ef000da880300217d80066080f517003004801e0802c3901dc80807c,
  0x3695000060197e40034162e9400023dad98001c0a7ac000389b9d70008e080d5400446a945c01929a53f801980810dc5003e6883c4086e9f300009080801deb10005208002ef008cf4804e080003b05a2d0802a0800ae5058cd4807a0800f0701002880906fe608005e203d54007a08009fd00ed888004044d30000c18ffd800205ecf48000cad0f00003a08002f5005c04804808132e9000d4480180807a110047dc802c080107b00302c8010d9ad84003e08005150059388072105fbc02040803c01008804814a08001377a92e88490543228004a08017090093c4800a28ecf0001208003970056f48002054c9800420809445000fd4804c0801d3f000fcc80620801c7312d198801e03e1f4001220c678001208004eb00ed74802207584000300837f930001e0800c0a3998003cce097000483c62400026,
  0x80229d013db880060a9419300000c80320812b7b00015880e208002f902df54824231e4a0005a03cbbc001e28669000280800b9b0a18208012080051b0049d4805405b08c004208015b500177081b20803fbf0091f4827036edec0124082405b00012c804e08001eb0186d8800e01d734003a08033cb00c73880da81cf74002e0806e1500b9888012080008b0499a4803808013af00cb8c800c080240502266480720802507000968807e08003a90720ec8046c59e5000180e9880008c019e08004608000a7080017f032c4d004a4c0d680004080025f0dac4080080226f0006607ace400e2040620018624837c017402f1fc00aa08032b3038d88801c046c2001ec08013bb00bb0881680800bb703fe588030080058106c2e880c80800a9300431880180a3e403000008801e04a96c003466e6340036089628000e0c284b3000004808208002e7373d588032080b48b00575c802a,
  0x8003f5005514802008116db0027d48058080062f017cdc8014080100f003a0c8016082dabd000240801e10ca94005604a16800361ea10c002a088983100005880060844975000104808e0801d8701c5f0800c458b38003008016e5003d38803003f8b80008077a58004c08060850006f08032ac7624001804e1540022080130d029aa880620804ccd0006a4888e02f5a8001c473700001e14d4140036080134901d5f8801e0b87ac000c05b5fc006e5202c8003a39a5b40008039904002830447c001408018d905fe9c802a108c080028080da1d0001f880140801c9911bba0801c080013902e1588054080402b006d8080122097cc000608028df0009f08002080084101778c804808a893b000034802a08014b70039988004392be00006080c5a70030248008080111501342c80100bf424004a08085f9000670801c080259301bbe880a2c1b264001e,
  0x8017b312aafc801608153af000318807e08009ef184bb4802a5f89f800260821b5700013c807c080007103be8c802a117d50002608354050006ac801c203ab4000235d758001c69537000960c095400a208013eb0c036080b608975c007608007ed045978803008055d900e44882fc080089b005f9081b40800d2d02032880720801ae302892c80860801a2f01b9e8812c0800c5b166100804074c2800048035fd000060801813032c94802a01e9f0000202d61c00060832d850002808078885950008a3686bc0042bb5ae8004202560c004608004bd0036d8804e0ddb2c01680800b3f02cc4c8020080004f05e8bc8016a506f0000808013931cac00800c080c37100012880760b070c0138080015b08001cf0d61f5033c1be0f4019e0806037009ac8804a1623ec00101fdc4c00aa0800db7002ff080301caff0001e026aec002a08043a9000b20802e,
  0x80008b08000fb02c88100620558c40016ae37b002300804cfd0069508172101bd401e861bdfc0126080289f078a90814a0800f5908b00c80c008084ef00b5e480900800551018584800a080077312d968800c0ef7900030080032902a5108038c1fd000024080003b8e29e8809408018d9001350801a085f06b0001e4801008004b10042cc800c08058c70007a4801e38020800600800dc902cec8803e080110500bbe480040800bcb030f3c801e1e049801320823d590004ec8134062a2c02f4080082703b464803c080303708836480a61e5cd0000808000b501d5a08024cbac38006a08005a701101c80300ff3cc0048080026900a08c802a0c7f800038bdfa3000341c18f8001e080013703d824803604710000600800aed1faf40800208000df4671148058083868100021c80dec603300084094f9d500001880260801f1b037afc802801ec540006074e20000e0b46740030,
  0x8004190712d4803e2190f8001c020f1000563352e400ea0a037af00001081aa080363b0036a480f608016150a5af0818008003c7008630806a036c54003c0e2eb4006e4a5f88001e21f6c4005201fcc80012049c8c000c13c01400c008009c7001e6c81520800de71c875880e408009050118a0803409c59f1000018807e080689900075c8072295de80096b30d540066080094d023ee0800608006114394dc800c0802a65010f4480ce040b20001e08033f1004d84801008691c00266fbb8800340801d5d00c45080bcd42748017e08017ff0374dc800e08002330b2000802201ac6400300800529065bbc80180199d400ae08006074bfab0801808555df000060802408004557c090880740803d7900467080120800ac1001f84804c6a5024003c338a3c00020539f8000a8657f4004a08007cd0317508042080008308000df0debd5001c084a4530002dc802a,
  0x40e458004e841a24001029b43400680800bcb058364804008022e5000ad4805008a84d900004480463f6d50006608000b508000ef1c7365000608016450ed2888008037628002808c7acb000048800608013bb0046d48086c7cc00002a08019a302f3b48022080006b06be088006080016f02b584802c08018b303831480600917a19000014800a3d0b3000320800985431584801c0800185779514801408f6af3000034803408000590800167057685000c0ce93400bc08008ad0a83a48156081b3dd001198804c0801ce1004cb0806e10604c009a081dc4b000120846a08047c300c43c804808f788500001c803c08040a304447c803a1ca730000611237400e608023dd00063880340800eed1a1f3080120800853048e94809602ba40006e1bc634000c08006fd006b6c801c084120700057c802a08001bb0111c0804802b770000c080490d000318807e080079d5952548032ad92d8000a08009f704ea5c8012080055706f480801e,
  0x800a7b5ea5c881ec08000532d3840800cbd976800141e9f8002047eb51800340803d43001b3080140c7e980096571e1c000a0802159003a9880540800a852e4d00803c08007512e01b8800e0a5c74000c0cf7c4003c077c54000403a92c007808005db0672cc810a060ef000046bdd68004208000613d2534806802270c00ea08021350258e0803602d69400640802c9f01623c8026173c2002880800ec313eb9080480269800016082bd93000c54800608ed53b00001880240800335127800804408050c90004b8801c0801b2f0a53c0800e081dbbd00074c804c084d3b700021c8044026234000408fec83000024808a08063d90027d8800c080b26300015080020803b9b006434801c46c7ac0042080243d04ff50807803d260000c0a606800360800295531d8c809c0801247000f3c8018080acf700bc04808a26ac60017c851068016e080e7c50006348462,
  0x80004308004d509d62500b808420fb00033c814c080139305a2a480060296080046161214003e1fdf30004c0605e800362f1ce4007e0800e17001110808408249f1000078800872d1a8002208002513e757c80260805d13024338803c080138b115df08076080082101c73480322024e000a20800d851cd98c823e08001013b3ca080ba528dd4000e0985d47000010809a080881b001fbc80aa0a047630000088096a7acd400d223c5d8000a626f34004ac7ae30005808017f51f2660811024d540000c51f8a8002208020270636e4801e78d3f8003805673800f408001070127b0802a0805d79001a7c80aec19860007e2a7614005439a23c006e0800409006f2080060922137000014800c352a0c00060808c81001150802a080125f000d84801208005ad0136d880d812bbb800400800abd002bf8800c4442100044036398001e40727c01ea,
  0x800a3d23dd5480189ef03c000ab6f9e801f208050470007d4800c0800059100008903b37d0054057054005c09229690000148012145768003c080028101dc60802a0804339000f8c80281a5374004e0800fe90010208056080032b01db04808a0d68e0004c02f83800ce080a585001c548012080050313a0988028080164f0028f880500b5b22500000882761c051c02b008000e50128f48002142cb800820805761000eac802608c5a610000288052028bfc009e080157d2941b880760a14e7d00000c80cc019d4c000c0802629001ac480180d7ebc0020080016f4127748016080033d008a608074346208002e0800de5028284800e021f80005a14bda4006a03cdc801b8080a7ab000718803033f9b80060a852e80082080003d0800043960bc502900802b550005ec812a22611000b6080ed59002bcc803c08075250002248004080107900342c8054080100f1643dc802a08002e30d7748800e,
  0x69fe5400b808003a90975e48036097d4000480800065047730806201d474004202cbb8002a600a5400a2bcd0b001140800b1100f7d8825c0a5990002008005ab0d9c90800a091854002c073904004c08094b5009b0480780800f430031bc802410000df0c527480360802221049968803c08009894fc290808c3010e80096080683b00d8148064080092b12e8ec81ee02507800ea0803e0f000c2c80120800de50048d0800461a38800120800f2900504c809e08001df097018800a0838bf10005dc802a0808321001b60801eaf71e40024223df4006019794c00aa050428000a04553400cc0800b8900c11480c008002ef1abc7481fe0801387003de080e0080010d0305e0803601d37400540b554c002a0942f800c64523440016080a9430020408026085b0eb00010c801c242c640054081460f00057c80ba86376002ac08006850052388056,
  0xbe170c002004d8cc000630ef3800721b2be4006a0830d6100048080020801ad70ea93480340802d4d00084c8014080069d011dd4c01c0800a9f0020948018090c84016e725808002a676f5c00200802c59001a84801c37db2c004e05fdc0002a1ec4ec0006080566b002be0800c061b480012306b7c005a9c0cf000e0087f65b0000b08124080089b051d988168090d3dd000018843e904df400e4094c4f100000c8092168fb000043bb4b80014082e3ed0000808006438ee4004e08001af00b45880a204e244006cd8abf4002a0873b80022cf3f9c004808023090091148044aac9bc003c080622100221c80040637740056080166f0078208054080c6410001a8805a0806d2b007ce48016079758001a06949c0054311ca4004c080094f098f9480360807b770001f88018080035f004d288032080063d00304c8024,
  0x805d0b00fdb8802a342d640028080868700026480380800025064f64801c080099b02b26c802008024bb060c34808408076c30006ec808403c11c017a096a8802b20800af11d57748052080280d0191a080500801f1b000940800a0a3f14001a02d39800fa431bec002cd7a434005e049950000c08cf5c9000078803c06d560003208bddc70000148070080348b046b9c802a085b549000228807810ec18004e08bd6401ce08000df01c560802c01cf18003c08343790000d0801002e650005001a8700184050da8005c081557d003310804e080396b0521ec801008000711320b4802a0ae24004c48c59d8001e13fcf4001663edf00048082a400018a0e270000608013f311d6248050080059300827c8028080a72900159c80560801541013358802a08008c301a17c8012080122911b7f0800c08259d90000b880de08167410014e4803c0ba5140010,
  0x1fe5d000aa15df6c004272cdb8000a0a146c003c0472ec003e080cc23005ff0802a0240ac00a008000f10800515010e5501b03e89a40122786f08004201c87c00660825367000ad881a20823f3f0006cc80e01aab0c008808008ef00cd14802c0805f9900753480b20801b4100df68810a0820ee700025c80100800d1300492c800608000a7060018809606291c0116080089f003800800c08000df06a978801e082368d00071c803408209750011ac807a0802d1f005cf0803633e50c000c23b3c400340800335019d0480600800a9702f2a480020375a00036080020925933c802e080010f0730c88528c84498001e0800fef059574802a081596700103880b0080062303cb08800c168280008e31d5d400f2080338300a580814e0803f3d0340d4803205fa8000160801e2f02583c805068144c0018080389902c0a480940be494001408145c7002cd4801008005cf535434800e,
  0x898ebb00009c815c03c99c000c319314000805920400280800283045aec809608013ed1b3618803c0800029080063d07a851001e16218c00321065d0001e276a3c0064038c34003008001c1080020b04b8c5017c080890b00e49480b42bb97c023208064c700a2a880aa08001bb0bd524802208005e71b26d08026580dd4005208000f1a01ac0805a3fb64c00ba080a3db001ab8805c138e200042080c77f00016c801e01be20001802bc100048080ced7002ae080d00800b650294c0800caa956800960801e3d0013bc803608006470034b0802a08611bf00003c80e008014a120048c8018c87fd4011808025cd006d4483ba0c4ae801880801feb0026d8800a01ae44002c7f333c000ac5e758005c0800047baf9a08054081f7ff000878801e1000049785f2c8030cfa3cc0010080169f0023c480020f8a98003437afd0005a042d1400a226e21800e4,
  0x63f8f000220800aab00348c8026179c60002a080afab0005ec802805415c02d20800529014c6880120806193005b0c80468f3e3800b419980000b60800f29001b0480827d685000540800c7300a09881560802b4f04a39482520806485002cb88026c633f400824215d80002152fbc001c08076b5011ebc8038080031d005584804cb4e724001e19e318002c080150502f1d0800c666d1800a20804ee901316c813e8f0a9800540800137020090801808018850109408016029cac003c0840bd100030c80c80808fef00fc1c801202fee8003408004490069008044080b91b0072288324080642b009c1080b405fff8003a08aa5c001e5a0bb8007a04fcb400a208026b30034a0803007cb8000880a1cd000240805491003978806c1dc910009e045fec005401f03400d61aebc00024080170f00e5c8806e0804289000e14801c,
  0x3de0000445541f8005e080082312342c803e08028df0083c08088100000d894630802a1b83dc00e62a613000420814b390002a480160800257c793e080aa02119c012c080d6ed00116c8172216ab0006c08b114500001882ac2de16000980815841000c10804ea311bc00660802a5f00be1880541ff7e0000c0803ee1004358803a08021590e32a4800e0801609069ab8800a8fc79c00240802c57000c3c802a080098f0154c880029fe29c002eca37280002082760100017c801202d9800010081bb09000120807808002e3024e7081c8848fa00050080188f0053c0802a3152d4003c0b02cc002e0802d49001188806825d468003c080075700373080be1c1c1c00b616a668007c200eb0025404196800dc080336b01f4d08042023dfc008074d674001008009eb00573c802c0802e3700a03480180829687000bb4802e0801db7001698808c,
  0x4fe780050080b119000d8881360816c7b00044480180815c8f00054c8090080f80b0027b4809808098f500790c80301857c40028043d3400c6080058f005460808c0800101028e38810c08002690800443017eb1002008c814300005081680800db70060e081cc051a68000282b97c002e080a5c1005058803c0800fd902f7f0813808047b10003c0806ccbc0b8004221d614000e100027702688880040800a1304bcc08014080443f00a328804c0800373004e008036080232703392480080802ccb05d19c800c080146f03913c806408079910005c4807aa310f000d20331240054081268f000e8c812c0854f4d00005c80c40800751002f04848e1058d800f07ed808001608000e904494c800c5a34140050029d4400044af91c0036550650005c080035b006458800a202cd40008028994001002d39c00720391500078036960002408b0c800060828e2f0003e48006,
  0x8009ad011d64802a15bae0000c08021970071788130100001d080006d295e19002008000d3016fa881ea0dfdf4005008000ef0182548004080068311e1348044549514000637ae58012c080009d08006df019f41004008003fb1dfdc0806e0b4e0c021a35c3700020717b50000a08018d702922c80080804ffd0021ac80300848f65000164804608048b900a92080321cabf402280803eef0027c48016086cdb500018080d20800c5f01d9c480320803c1f0007d880940801039002490805408042e3000648805a0801d71004e3c806e172e5801840801afb07ea50803008005513cf0f08080080066500395080c4168a6800800a5808002a0815dd90030c480be706a5800680801697001da8804808140830006b88030a984a800d2080aa6b001b8c8010c2f79c0086160c58025e9e4494004008000952346e4801408001150171148064094bbe500000c8006b11770004e0800d8b00239480240801ae300096c8042,
  0x80346d001398803e14c29c003008003d7003ba4800a08a97bf0000a8801401bd1000180802e2508288080120928240096399c700046080b92f00021c801e01d268003e08016bd001ccc8016080017f00edc0801e66aca4005a082e87f00009080140a93633000008801808125650041688034211650023408079b700130880d2071f64000e080bbb1000428801e0b25c4002a1f3268001208021f10894748024c8e2ec003ac0fdf80074080011b02f2f0803608011ab0584ec8030c48de40340093f31900000c806c080352d042b1c800e08010031389708030080307d0220f0802a08156f5000fd48024019b2c000c2bf8440012081171d001b58802a080149900104c803c113d8c0006448c40003c35c46800480800ae50097b880340801a170008d08044046208001c05dbd00090026cd0003e5186a4000a70e5a0003601e4a40020,
  0x8005e7007f8080483a3c5000240746e8001408ce34100008080107ad120003208002f908004bd011d9500225213580014081942f000470806005b7b0007e0237bc000a0800989015cc0805a080011b01a3c4809843e044025e2cd56000480800e2103c5f084e0080aeb90029b08042080c63500040c801052bc3c00540800b1b00642c800e8c991800040800e57296820800c0801c4f000978801a762f8c00580804b0b009e94800c075954001e233bb0001408e052700002880ca080215b012c5480060800557007fc88054080079d0202e0801204151400b40802273000b04806251415000104022100018080006d0800119118201002c0800d79144278803a080004f06e064807a4b254000a20be7ead000004804c082e8c100030c837408072950004ac837608032a7003570804825d400000c0807cdb017058801a0362cc001e080899b00a6b880040bb6b00024080002b08000a30f7f090030,
  0x1dd24004a9e5ad8005808007f70025f88068586ec800540801127001c3080540800265019058802408b8ce700002080100800239295ec08024080065568fad8806e0823cfb00076c8046080006504b69080a808001c102a2408108019a10013e0805d55028014840e086a4c50000a8801a47dc5c004e063e1800460f55d400140e0324001208036ad008a70806c14c9080016979b54000e080478700709080460800f7f46a70c805001c5440004132eac0032080526100153880b40aaef000600803d6f0274d0806a1c9fbc008a1ac8f8000e51c31c0048053fcc001e0802e1900434080040801bf70c1578803e0803b03005cbc80340803d370214a483da0800511003ee083d008001a507f500803c09937800060219e4002c0785d40006b2946800160802f290185f480320800065080008b1a0619002e0de6e4000e096a1000a808059f500064080a0,
  0x7f74400180801c730007cc8036080166f1efc388010083f533000318805c080079d0979f0804608000a702360482c60bd218017e080f8dd003d5c8110081fc7b00048482a40800737035f348054080006d1fcca480260816097001700800c292238006a0801e8f002184801202d6f0001e0800a81204ef4800ea8d5e8001608177a70001ec8030080010f08001c901812d003e0be7f0003008024bb001550801208000e307c9ac801208044fb00041880100cca980014023120004608038c900543c807253e7d000540801d6302b9388110080035901e26881080801d21001b38851604a63c003c0801633166a5c806408069b3001a04802c0a04b4000a9d218000a40801e710080f880880800cb93c47888018029fe8000c180000708000c5576a21009808162df001eb08016170cf4005408b536d0000248036080018d0f95d080480802359000ea0800601db1400300807eb900386480540804ecd000aec80240800ae7407724803c,
  0x2bbbe40006bc1e6000180393b0000c2e953800060825105000064800c2fb9cc013e01ea2800be461cac00d20804409002508849e96852c007e0818721001f20801ea8882c00024d71a000121d708c002a023e88005a08702b30000dc801e080a0e5000578800c09746000480814bb7000310802208024c50120cc804225729800e408020290701408032047e4c000c0801e2f0d2a54802e08020c5000f78804802455800380801163000e68801867f08800e21255a403800da2cc002802c7b400743a7e9c002808006bb1388dc8020baf82c002e0802683018ed0824840834000b20801b23101544800e08d00e7000040806a080043f10692c800805b1d4008e081fa330012c080300dc260003e444b84001e236e28009601c304001c0800dc90058bc80360802bf9002568805a65c25c0020,
  0x4dee0002c21dd18018c0804bf100041080a21eab44003a4e50e8006c01b5a0003e080015b0bd9ac80226f9ae000300801c130b5b00809808007c9591130800a092f055000024807e0802753050dc0806206e28400780979cc00a60e5bc000c8080019901b6108022080aee50006b4803c1e720c003608000350800443157c090042821f3400320882a000240800805007fb8810261838c006008015d7001304800402cacc0318044b8c02ac89340c001a0800d03001d3080060800a8b0042048070080011510aeec801a05f2f000361f7bdc004c080028300aa1c80320800ffb003e78804008001f3022668803c080229f11127080f201a8b40004080602f005a24807a05a190001c0800017080006564303900aa08080cb00083c800c08ec4c002a0802287132128800c08015491583e08022035364006e080158f091c40801e08007db5f57b480340800ae50dbf248098,
  0x80092f01400880063af2640070d0f8e4007414c98400a208051a1021bb0801603b64c026c0801bd900b2248402027a5800d808005ab005d3880240801d350cc9708028080014b08001cd02814100446505280004080029500acb0803c0800223080022d02b2a9005ab33c94013823eecc0042082d32b0000f0802620415400100546e4000608010af038fb88008159178005e6b0fdc00140800c25016564804e0d24d8002a080855d003eec8106080e915000108818e08000f10800529016a0d002808f7fd9000024814a0812d2500013882d8084aa800cc0794e0001003624000140800f250048f8800408001f3024c9080063e349c0002080133734ab00804e08003fd02743480282220cc0014425234002a08001c10a1228815408006a10075f080240e9bf800146e3680007e1e038c0094080ada50012b4801a01bed80144047960010248fbd400be,
  0x8003cb00cf24800e08021a10010f08004080827b0001f8800c02d030008a701eec00120801537118c08804808047050097c88050a783b8000c598370000a0519240012463ed800840800c952270d08062032ca4010657b4600030080258d02d900800208190f300014c804607479000a4080e1610004b8804008019b5005e08803808075d100027880e802b908001e081c23b0016bc8030080079f08ccac8014463a8c005a0801475004d9080d60bc52c01561638d8003808069d300bc98805a0c1f0c01ce1b702801b408001bb01b51081280800a63142e20800a0801073152a6c81080a3f8c001408003cb053e84807c1819bc003c02f93400140f02ec0024080326b008834802a1488e00040059820004e08346d5000114800c0838cfb0003cc80620f2f18006a0370ec0002849310000c08015c1001ee8802e0800f07021384801a,
  0x800f6b201198801e0800095073eb4800608003b303ca8080140250e800400800b4700c498801a3d120400102913240056080006d0d9b98808e080096b02d60c808008030790007e4802824912c005c1253ec00c4085cc5900009c8138036a74048c021d5c000e08067910222088060047a08004c08003d70bd6f08054040c9800120a8874f00000c8026080041b00d6d88004095a05d00003080380811b8100172080721b869c000659f0b0005408065c5003968806c0800151013fd080ee080014b08001fd0ba84d00360800971213d6880320802c2f001d8c804208001394e5c0080d008070190002a08098142490001c0e365800140800eed0097f080720c5b7c000c0805d6501235c80220278100018080004f08000ef02d8a1045e0800fef003e448018047014007212211000243b606803104744f80020b30df800220817e15000abc8014084f7a5000044802401aa7c0004,
  0x8016ed001110807e02d234008c77227400b80808ca700086480c80848ad300003482c20f244802c00eafe8002e82ded4000c08005e70800757003085001e0801f010075a8803008006a1007bd8801e080007f021c6c808408003b9010cd48050080346902acc4802808044fb008ebc8026083620b0000588006663a6c004e080a63d0001a0804e0801bef0a49848048080de9d0071b480fc080468d005164804204b488000c08032b3088c60801e08a000d00002c807008004d500689480ce4360e801745ba08000060806917004abc80100802ddf00fbac801808003f55a9384804808084ef00486c800807c3fc0052158e20000cb00a480012029acc00c8080186703f28c82461831180046080c36700504c8042081ab430000a8800c0801ee300b5e0802a505284000c0801feb02c55c804a0800049080010774ba2101da0806e9300020c803a08030df05e21880721afa9c00b4084dfa7000054800e082751d000a108004,
  0x3a99940082080014b04233080024e27940016032940008c0806ddb00422880c6639f5c00beb2b060016a038fe40028080f04300069c802a08008c301bdf8805673fdfc005e0803f3d00054080180ccbd0005a7de5e4000c019f140002123dc0004e27f9d4004808056b102cc6c804e08000a708001510c3a29043c08186530001808044045fe8004204186c000a0636600018c09b70007404fa1800d20800f5900eef481c802d56c00900804021019edc800c08001fd0099d48028080098f00378c802c0801279028814801e08006d3006cb88012080138700945480421c3790002a031ccc002208002590065888024a20990000e08001250bba7480100800f4f04b21c803603a878003c08002ab59ff70801808001151aa660805a0b7ccc000608095bd0026a080320801ba700eda4805e0808cc500abc0806608011d7432d44802608fbc15000058807c,
  0x805e07000a6c8022b55b28003008000a708000d30c65e90072080122300228c801a0801a931fc7f0809608000df023b7c80040800fad0026c48056abe05000220e96dc0080088907d00001c800c080051723bc64801008038b7076a34806208002238afd708010099e1000900800e2100615081da080077300606c803208019991329b880c42ddbf000720fd014003ea5f4900046084ef91000174800e0809725001918802a319a8400de08018fd081928800608bc98d000034804003363c005608013f921efc080060801b410014ec8172479850005008000e3909790809a080269f031fa4802c08019cf00646c80120804e79002a80803c027628001c175650001808002770094e0801a0217ac00ae856450003a06efdc009008004490361bc8104724aec025607c75800e4080006708000e3051901002608003d7012d9c80de628b08005a04f22c0046066dc8003e079fdc0024,
  0x598b5400780803a030008dc808a081a16d0003d8807e159dec001e080098f00c240819a0800449006a84802408023ad02304480a62b7f28000808005b309f63880180800b8d002c6880a6072084000c9389c400c6063048001a2535d4000a37950000d8d26090011a08002bd096ffc80ec066ee400220801ab9033f008134043f5800b80802267016de881080806ae1004668801a076c34001c0837240020080096b0332b480123b6458002440fa00000c3ead2800460805d6701e03c801e08003c78eeae08002080d6310021a4807612d95001e00800599004bf0813e08069c500333c801a8749400010082a3dd0005a0814ab13564003e080092f0a4e3080e806f24002120506e400400819a890001ec802004cff4001e0805957029ae0808e03981c008a080017f011fd080da0806367018c14800408064ab0004148044080d37b0003d48030,
  0x3eff900010080014b080015b03309100a2080075710920c8062085c49b0002088016089411d000024802402fd24000208039eb01dab080280800bb753f340803c080686b0018d8802a0801a69175704804422cf54002a08007cf0024f880e40810cd3000370805e0990240068080227306bf8480660bdad8003003f4d8002808000ad080079d018289013a08edcd100004481fc0800043080017b24d43500020356c8003a2e0f2c002008dd7cd00005c804e080038b0079188064080006108003730ac44100aa080da4002a0451a8000c30628000100801d891780e0804e080056509042c804208023bf0275408068123a70011e08002a102b6d481640809f2300049c826a0d5088000412fbd0002aca8e1c001808002cf0800679005cf500020801c55000c08802a081c48d00055c8046080454104f728801a41293c002e2056c8003c08011814181a08018028ad000560cd2d40042080068532d340801813fc30000a,
  0x7531800260804963031c9c84bc08028bb007ad4825e0800059080023908e55900180800d69732928801c0800107080043f021781004208052c9000c0c8024080a83b0071f48044080d7830021bc801c26a87c000e080016f017398804208041bf00a5dc8016080017f3915d880128c95ec001eb187a8000c3073b000320d36ac003a08002f918544880300b0f88001e8703b40002506c48003408242cb000b70800242b2dc000a5bb8b8003008025f9000858800c0803f670078c0809002aa20000c510798008a36f6fc00de30fb88004a08c1ca9000094801008009d90bd45c801e08257b30008e8800e0a0e7c000a1d04a800441c2df0004c0801d9500079880cc08001c103c36080a8080010f08001af1b0b7103b00802c0901471080183a7680000c63edb800a008000bf08005fb02c8f900ea0c3444011c0800fd100232c800626d490003c08001af04cb388042080027773657c8072,
  0x80025f08006f100ad1100920d56f40010a083cc00140a3b4c001c0f0abc01b2080119b005f08812c75d15001609e355000140800b1100d378805808011d10151988044046af000a842bf0001ce8ecf2400180821f530014fc80040446f400060800b2d001e60806c080955d004608806c0801ad5005cd0803c0226c80018136ab800120800c2f0a24448008c9cd540004083c9cb00059480360805b0f003ae083ba17ed1c009e100047f03d4f08040b2005000060801a2f006fcc80aaa8197000300c1db00024080394d000f988006216fc4014a09f44801ae0801aff051234800e0a17d21000010801208075d9000a54801c0f2f94001208017f50abf308024080013701d7a8800803e33800100d0e48006e03c40c005a216c2800cc28e670009c1d327800100aac88002440065000120712ec0042,
  0x9df08000e080529700676c8054700a0c01084e5c74003418bc34000808001cf03130480300b129c0022080096b004de880320800c7709e1d480301dd57400160803bff010f9880560801f9100652c821408001392141dc80600801849009e1c800e043ec800160287ac0026080062b172f30855819cd00000460f8b8001e05846400141351fc004c1a11d4002a0a04b8004808008bf02fef880140800043038ed0808877be60008608037a9001a5c801c0805dad000d74809843aa7400460a74600074080263f013d088016114084003c0870f330000fc80500c9bec001e08054350004e8802808008ef5ae68880e401b120005450023800e60800ed500974c8028080079f0404dc802c080363b00092c809a08b800d000030802410000b3301938802a0803bcb0004ec82e208022e500d65080501488b000541ffe080028080024b1f9d288024,
  0x80538f01afc484c4080003d08000e90a81fd014a08000671157c08022080074b01d49c805a08001d300ec28802cd441f00012075a1c00ee08003fd0113708054138978001a083844300013c800c2da3fc0004053364004e089808002a1ab23c000e0af7980022080243d09f4bc80620864ff30000a0809608244d300008c8022080009d08001672b9231000628f80c001408115f90000dc80760800fb300147080020805aa9001004801608016090038a08008117dd00058b188e000322a896c006405c6dc0002080007f02aa30805e0801273023ff48060080184300d50c828a19ae60001e080690b01147c800a01aa90001e561a4402c008124cf000bbc81c01d2524006e08ecb8003415e310001208000c708005db02a00d00020806b05018c088024b66f20005261e834000801ed84001c3d4ea4003c083d37500006c802c080b81900164c80280b4234004e,
  0x5a086400540801549000aa4800c1200fc00480811b63002ff4807e249dc8005608004070043b480120b075800760803749021354804e0800db70057608018080017f0442b0800c08053fb000b58801a0da32c00400b50d400540800bcf1686b48036080045d098cd0809602bcec00242552f40006080047f003f90801a8dafcc00960c2290007008006790a2870803c02209803ae029db40026042850000a9bc46c00321128b80042a79da4002e039618029408c37c30000908116c2cd34007610a0b8002021ce78001e02245400300c667400360808f4b002630804e221aec00343a3d940092d90058006408002bd6c6f608012183534000e08008ad002ce0800c036388002e081423d00102c80260881c4100002080280800be10018f080383b846000600801073588d60801c0802441006dc88006,
  0x801d750c5d48804a1af3b40028111b34000208000c1039f80800c080128f012308801c02265000449a2208004208020ff073c4c8036082b5800100800425074268827e08db7402f886d30c004201e64800200230c800189f6568001212982c00340bad8c00060466e0004a01ac74001c083e3150001d4803eb79598001002bcc800bc080028d0d39c08072080006d07255c811a09117db000038803c0812469000170802406a888005a080481900256c80707c3f5c0042080003508001198cef51001e041cc4003617f2080020032218001e0487e4000a0808d410042d8802c08022db000ac0807e05c894002208002ab08a180809220862401a208087b3005dd8807e0800c11001404811c5d083c02c4080122b2a9cd4807205db180028080bb4b001638804a0800ddb003fdc80780800a9900eabc800a08ce3390000308006,
  0x7a5940007608017f30d67ac802008083330030ac803c080023b0e48a48084080160f0097c480ac031c5c01bc079344002c6a0e94005a021d48006a06fe4c00ec63ff3400420800b1b02c4e8801c08041bf0061b080368878d400080800071069e748022209eb0002c305698007898aa8800d20800b570069c4807c153ec4004e0826f350000f08030080ac610043b080060802a8b07961480140ca58c010e08003b90c9be0814808005ab521af08024025488000e2428840042080723b00eb48808e03d194002a080a061000a9881161d0344007008016f921cd2c82d20803dc90005f881181e83280006080198100d764806812a8ac00180800c6d00ef148054080a7b100043c8048083628700016c80602cbc94004001b3cc00740800a571f19a4803406b484001208000c5229f20804a071554003a0800f176901c882580820aa90011b880c0,
  0x36c6140042080278005e080097723f724802608205390000b0801e080037118cb5c80343e2e2400bc08c9e403663094d8000c228790000a07002c001e080018d95c4c080740800397056068806c080016f4bb38080ba08018c70026e4801c080e525000e04800c0c2544001e08000c508000df034981001e154e540026084a1e300008880880436f80180354798011008189cb00021880760811677000624804e1665c0006608016bd000a2c801a4baf4000780a1361f00001080160c4fa4008c080022d46ad5c8066080015d6643c082fe08000e3080010d048d2d00f29af06000b81f9890003201e07c003c0804807000d9c803a0c1ce00024080044f00e508800e1a81bc0034080417b01a8a4802c08008050a1104802a080a6510003e880040bc6a0000e08015f7076684808e080605f00f8e880cc0800581003b7082520812d51003bdc8032091fb80048080013701b8c8803c,
  0x15fd5c005608009c742f80880103e5458000e08007ed00703c80160800125171f60802008005ad5cda6080640800089080031302428900421fa3f4002008004cd0169548012080a1ab003050801808002ef07630080240800329080040f00c7b9011e0a452c000610000255a6270801201dc94000cb5e9240050080112d0204a4805408111fd002fa4809c23d584014801b50402be1eb74800b408002f5022ec080482a8670001404a728004808042d301859880180802173086f78800603dc1c009c055d5c006408001f7080028701278d0084080307d00717c81c20800061080006b0c4a11009c08c985f000018802c080285b01ce2080060ce99c0004bf77a4008008040a300319c802808000d309045c80c008005cf1cde74805c0a41ec007e0b853800460910fc300003c823a0802fc302659880141000035534b208018080009d02213080241e1388001c0261900032080038f01544c80b40294040024,
  0x43978002209e013f00000c80ce082445d000238825e48e9b4008e0800cb9016050806c080001f0b85d880121539cc002c0800dd5006df480b49618bc001008002590fbf4c80b02e510400060365d8001608009250054fc80b6046d9000720b0b9c00d60ef940006e0800a85003284825608018d1021d6880180800f7f640ea8801e35e884003053abf400380803f5904d05c8006542ad0001c68845800260402a400ac0fc9e400fc06eafc00ae028ec000360800e2117096481fa08e1deb000020806a0aa454004eb3c0d000500800f43055030805a0803ee70010c4800608001cf0bff5080a003d110000c11a558006e08327e500071c800409d0d4002c0806845001e1c805e080c613002340806e0800d8d00171480669fd04804ae08078e50013d4802a08213790001c8807408000670fe600828c08000d3334b488020029468003a,
  0x3fa38000060800943014034802c39ed34001e1d48200060080036d0051a08010080abbb006900803092dea0000c08024f50235c8800e0839bbf00038c804e080181d005090809c0509f800040520b0000896b68000942e4fe8001a07b7e4004c069564000e0800bdd045a70805803d5c000fc0800b2900f378816e08009a308f7b481f2080b25b00751881c8c3c94800081c382800481f08c8003c01dc20003008006b95cfc00805808076db004830802a080421f00564c8002554f7801a2080025f3209ac801a080a05b000680807e0800c5f01055c8030081d36b0001ac805a08008db05e370802a080121f2b9d7480400800277080052f007d4d001a05f228003602b90c0004072a5c001401a264004c03bf7c00cc01a034010e08001a309e28080500802b4f00116080640806f53005fb880380d7f18002a2c5ccc001c080dc7b000204801a,
  0x8023ad04a22c807a0809bc5004d20807008000a70408c0801408155b1000368802408002ab00aaf080305c3810007e0b828c00368ac14800f00803e3300b6c880280398b8001e057834004a0800ae702198880284632d80042080a0fd0012b480aa253f60006a0800a7b00a47c80149762a400580a806c0138080538100113481b2080006722c160805e0626dc01860823edb0002e88006080527300089480660800c2f0bcac08014080025700a208801808002b35c156880107f0d28008008084f10028588016080107302f79c807a0800dc90282c8801c08011d1028d70806608053ef011154805a030c9000382b38800018082c9b7000110800c08000f1164468804208000e307351480700354fc0026080c2a7003e088012416da40034080876b00029484b2080201b00869882bc5d8520006203cb2c000a08124450009d8801e08124b1001a7c803225302800462f10fc004e,
  0x801223107f70808a0e088c0006081d3e7000d50806c0813b490002e8800207040c001008630f500003c8012080085f03d050806616ff44008008003d100a6c4800629eb88000a080067f06c774801413c154007608f9700024074c2800147ba5800060084db8100004080248fdf6800540679f001f8080652f013ae08072545554002e0deea000380804df901d87080040834a80060080277f008e3880d208043cf01c38c80440800e17007b94808808047dd01479c80248e67ac0062080005308001e709d1e100840800167080026502c24900240801387000f5081084b8bc003123e867c005464b6a400109b8aac001208293c300063080c00884b410000f080721dbd94004e070b30002a1fa8440006026d90001e081b7cd000294801807e3cc005008100e100327480760801039026718806c080001d8e1e8080f0080010d1b31e08122080fa13000d0c8064,
  0x80c641004ec0800c08b4a6700001880d2baab84001208009d9019320806e0800d21002044800a08002810800313006db10030236250000c08009890c7218802c082e8cd0001a0805808024170009f0802aa256c4000608011ab0a7a30804808000470777008062080045d01f57c802a0804cfd0046a880c403c8a000180803bad02c850835a08009596fccb480a82234ac000e080be9f0034f080820abd5f700000c801e37371000260800f6b04badc80c6c064d800b4080006b5f1f70804805ff0000160801e13013674805c22163c0078080771d0001dc80180819b73000934802a563768003c08061f10157708058753a80000c080026500caf8806c38037000360800a9f0019a4803206a640004208000b3051494802e039ae000088a07d0038205d35400c098175c035c32669c003410bec400321a0b7800040f2c40003e08106af002c9c8004256e540006,
  0x803103023d78802008002c508003e500e24900180801e2501e1d880182caa280010217e1800382f06380060080009d08000c5228c39000409d5c0006e025de4004c08027b3049d04802606ca0001b001e0a0010c90ac9800540800053062a60801242c87c00cc06a97400bc08051c1002e1c806a0814c9b0001c88096080006708003d7086ebd03da1fec380030088d98000cd10c8000760801e170086648008080136d002a448022142740000e0837ad100005c803408c49a900003c803c08042d3000d5c806c0950940048080000d621c5480620802d4300512880600804465012928801208014b100232c80640800683448e9c80020800a5702999880222bfb3c006e081825f00087880d208003a90c6604803446f104001208bd88700004880e62e9cdc00f60806c830016a082f408002870160a883247dbc9000e40807091000ef88016021684001a0801645030cc8802a080139d011fa4803a,
  0x9589e0004e080023b0857c4803e08008f900bb588058080156b026dd8804808008c30147a881160803085002df48040081a35d000e7c803e0800eb101f2e0817205895c002c03c13c000c081a9c90000dc803a08002870be5d88002080073700292c80d64d6748001e32172c0218080433300053c818626273000187ddb0000780808447000890807e0808d9b00123480c0080022d38e0c4806002d96400646e6c4c0018082f6650003248030099da4005c08078970002d4804c0a0d93100000c80cc08022090009cc8056080493d002ac88016082d2750003fc802a0837fe7000048801a3d12f40010095df0700000c80624400f0000a2b4f340024081127f003d8c803c61f98c000e022820002e0800c0b0bf8a4837a08007570b83f08016080143314292c80180771e400123990f000da02478400b8080049308c4fc82c608006d3047da080100f7bc000207959800064,
  0x800fd100ea04804c4148ac003e0804dfb01dfd880b408001cf00fb9080540808a5b0117c8800608002e70088cc80360a5e3c5000010804c499d28040e0807925006e4c830e080060d2804608004080043f080047f00d159000e08018eb02e264800c08f69c000c086b3170001fc80240812e0b0000ec80520800b29001c20801229e98c005a0806c97000318803208085a50015ac800408013691c9fd48026080013742e6908004080159b003108801404c6a000b411b44800127a25940078481a8c004608004bd01b5e8800235aa7c00a008000671000d4801208004810053d080480802197009a20815e14f2cc00a608023d50083b880860a30f405ee080035507c870800610f444003c0800481003cf480222178d800489c5aa800060819bb500029480120800be90024a8802c03c010005805ece000320d276c003005e16c000405349c009608035090283f880aa03085c003a,
  0x1316ac002c260104005405d6d4002a6344d800120856d0700025c802408017e9000f9480060800071080013d1dca21007c080010f488bc88020080098f01c4f88118d074d802a808004c7ae5d088124156de00044031d0800840810661000c50801c0800065068268800c08015bb0024c08002bb4f9c003c0af95400400809373009b34806e1b47f8001e220c34002e081d1fb0001b080ae080b3030001ec8002680290007c1f13e8001205f37c002608004190bc818805808486370000a8806e9fdd2400100801e2500ec94807436379c00520801a0301aeb084220809f05002134819c0801b4100e3dc82c602879800240801d3f02590080045f1ca80024b1027000a208000470724d480020a68980012092cbf3000014800a576390001235e2fc000c08fe440018080035f005ff4804a32d290003c0b29a8900000880280e7948000e,
  0x801741024a50805405ebd800980786b8001815efa8004207cc0400d202404001ae581d6c0002084dced0000e0804620a99c001e08004ff0f838880441779100004080022d02725880080800eed3abde8801c08001371d664080de080619d00759c8056952c280046080051b00315c808c080399100694c81780801b370022a483c608029ab0006188014a5767000cc080fe4b000178803c08002a501df80801209fd5400a2080207712cfb880589f8e380044080026b0585208052093cfc007e0802f750015c0802a080acab002094801208055c90003d8800e9a486c00a69e89200020083ed010000a080180800e2102bc708082c2ef740014bab794001c240dbc00200818cc50001dc807e8a025000520800cbb00b6ac803208005570749a88006266a1c019e08052eb00ef0080886b6010000206e7bc001e085d0850001908018080c17b000f80800a,
  0xa7cb00005808019ab002730804a07a3bc000a04a98800060800c0700588c800e08093f7001a808034082715d000df880320801a3511a574802ea24ab8000e080048b09c2cc8076025ef001b60b430c002605b6d8009045a83800b4025e7000700b1f9003a805f82000fe08008831ef2ec800a086809300015080260809c010002cc806608001e70110c8803008c44ed0000588034049b30004a399754004608002ab2a9210805a0f2a24001a065eb800305cbf18014215f5dc008a080009d0a107080021bb86400360802923003b80804808453000340804e85000d08803008000950417a88026039a24004c08068c50002c48008082de1b00032c800c0800d2d0017a480f0080aea700548c830c0806c2b0009d481f27891c00052085002900036c801e1271a00008080b1b30058f08016080a97f0042e480389acbbc000a0800737358fe08018,
  0x47b3fc006a08011d115a7b8801a3c805400241a6fe400160b1ea000241000029566c58800e080134f1b26bc801207ef6800540445d00004080305b002ec88014080ce7d001000801e0275e400340812805000924810e0c9cc004740801e2f001ba8800c3047400032080b813000d5480300837b07000154809608021dd0f7df0800c019a68009c080224b088100800a079e6c0032080701f000548800608606d300007c80100806a0701aff4806e08006a3270380801c20bd28003c0800d2d004d70805a1dc7cc002008080e7007814804e26e9c0002202c19c00327ceab8008806d2480038227f98005e080205f05c64c8072bbabc8001a080999100563c805408250db0002a4810009ecac02480803853006164802a05b4d800420803bd7000794800c02e4bc02682b61c4012208001614961988006080154900b704802e0800191038d608050,
  0x800097395bd4801408e5d9f0000148016a3c71000300609f0004e080007105bc8c806608005570073c881707c0b68005401dfe0000602d3040040052794002408000b331e4ec802a2b0728019408011591cc6d0810015e1900048080007f080022303414100060f3e7c00180ffc3c0050080b5ab00270480be0800c5b03ffa882dcd139d001460fdc3c000c080fc6100010c809408001c90092f4800208077050007a0803a080071f00396c8036080002908004ff0b940100620840fc70001c48010371c64000208012410015b8806c0a1b400028762750009608046cf0090e4804a310a50000608001cf0354ec803634cb0800a6080c9370013d4803e251b10002808002330800481014fa100440800fd11ed918805a13c6f4004008004cf003234841c15b23c00ea0233c800e8083fbc500007880cc029c1000b408f9e8001a0800a85cad29480ac03297c0050,
  0x8000b53734588054049bf0001801bd2000a453f948003c1c71200016434b140026083264b0008f8829208000430800449083f7d025a06269000281c82400006353514000c080086987e2a4800e080007108000a3029f81001c08009c7096228800c42d710003c080471700082880f60dff5c00c608031210270c080140800c6d0014d8805408070bb017510800c0299480028080843b002e0880ba080014b1dd68480c00ec334001a08001b13e37a08022080e81b000fcc80060802cdb00105080320801d5d006dac80060802239000b20809c0800a752ddd68805207bc8400ec082aee300074c81440802e1f009ebc83fc080c66500961c80f608053f502ec008088080e755001650803808067df005780801808041b70004308022879a2c00660800071080055d021841003c08dcb970000788014080007f0800167030b6100b8080020b0800241045391005408001c102b24880180800133019f68801e0ccc840020082134d00079c804208018a7000b68800a,
  0x80491f04298c80e486222c001e0846403000470809ca71418000a08026cb001404801810e054000ea3c778003a0326f4002c080575f00c8ec80040807b3b00075c805a0800eb70513908018082d9550000c0802a0802753000804800e08749000ca044f34009808002b3040034800a046d28009603fdbc02a01639a400083d87c4004c031a3400380802ecd051224802808016eb010044831208000e5149880805c1962880010080011b021ca8802c080480b000850803c0801fe700bf08800608003b908cc3c8024081fcd3000124801e080002f137438804c08052e502af30806e08005297a3f8c803a04656000201eb7200058b4eaf0001408002a1021968802a08069c1005bf4802a3dd1e0002a3605a401da7582780018081f2df0000988028293478001408024af08cdb0816e033a3c005a2b54a0000a08008511b1c2c8006080036d010ec08024,
  0x81f5dd0017b080520738e400440afa5400be080be21007b1881aa01fadc0032082b70001008064a30037b080068794d4002c08226b70000a4803608005f30db0a080244abfa800100bc0e8003e51d18400169d1af0005a03b85c000e08008a502854080421f436c00240800a7b830c8480128c88100090080cf37001a30830a1e4d9401a60804ecd00245080debbb5140010080e4c700120c80360800b65004158805408345b9000060803e05896c000cb4d49c00340803b110638c4803079ae44017a42a7700014080008b215b8881020291c4001008e4c4005a0815bfb00033080500198b000240815661000118802a2051e400100800551002b74800c0802047042f5480180801d9514c9ac80622069780016425394008668d7f000fa08030e500072c82184a605401e6723d000138080040f004f30813e,
  0x9a2a1c001c080013d0411cc8020080f8ef0001b4801c20565c0062087dd00072022ef400300805b97001f7c80040804109001314806c0803001000bc48038157f24003c085c0db0001248046080299b0065e8806ed1d9d4002a2265c8016001b76801ac080b1070007d080480800071b3fda08066080ded10008bc809601b5c8001001e8e80014085ab390000a0805208024d70c5ba4808a1a0ce800d4059300024608019cf0a172c80f60800607003188801c0800d8500c45080500803fdd003af0800a0802ec3013974800615fc90000608000a728a0648078080033507dc94801808000fb068f04800e3e82380010081f2bf001668802c14ecd0004c30b2f8018c6d5ba00162cfb48401140800371028e9c80020814ec70004f080240801c8d009638808408004ff033fe0803a080037702a234807822e56400020800841161e58803c080010f08b600802a08006490071ec801e,
  0xbb843900000480042ec29c00600d725c003c0804f2d000dbc800e4dec2800b43344f000522d1134002c080554f00329c8048080195b030e44854a0b049000e601bd3400280800d2b04008c805603e288001608000ad29ac548012370488000e0afdb40036080045d0042d08004d70b380014b01400002a080105104a8ac805809eba40002080025709cf98801c1f764000bc080848b00039880300800419067808801e080762d00585480400801cb5000864801a2311d800820801ddb00b6c4806018c7ec002408d4f0b00003c80de050670077c051f8800480801c8b001f18801875bab8003a668a9c001e22dd48000c084f831000030800e0293d4000a0800b8d001c808006080077303c68480360803259091b4880020da00c005404999c00283bd234001a08000fb029c48800c080393d00044080061c222c0018,
  0x8002a108a774800e0806c8f00038880400800557061c088056080ee210001b480660ef60000dc08000fb04f218808a080002b0d0cbc8066d5adb8008001d608003408000970249008044795448000408073bd002370801a0800745139bdc800c080023908da7c8012080959b001c0080362679bc004e08267e5000208800405b53001045600c8004e08002cf01c4d4801c58596c006e03ad680012c406ac007c0800acf46b12c82c40827f7100012c8372080041906ff3080380806f9d001b40802a0ce504000a080940900e9e8802c0875800006613dd4001202dbf0000c08d3ef1000028801e080026508008150090ed002a080031d008df88058081e76f000528803e0804c0100448c806a467838008c08001370369d08046081d21900009c803803c2b4009474235c002001e4e4001801fb34004c080016f0a0344802c0cd27c00a2080055d127a7880180af48b10000088072,
  0x81246c018c08000fb010b6c80fe53056000b2189ccc01e85501a401900800277007cec80260810f690003808042146074008219c2a800300499c8001a08006a1004a548034a987740018026ff400720805281003c488002080282102a9f480c0035a8c019c080013d5d111c8074101d6400520fe9a0002415748800200800035080015d8eedd900720800f07009b44804e027418001008001fd080028100757900900808a4f0003d880921bb6cc04d2080110541eef08008080038b0048808028080052700d6b0803608004ff0e726480420804285016440803208003710140b480700803551002b44800c08008212e53e4800808005b301af9c80120852c4f00019080465d8f0400120800a1385530080ec1a62280022074b74001408a650d000034801095d83400081a89f4004e02ac1000a0755df00108080103d0c3de080bc0c1f8800a60889be500005483e4,
  0x70944008a604a58001a0803fad000ca4801e06a828000a9c6ffc0006080014b0800167040b19001402464000401b9e40001a08008bf0046f48006080d5130002808084080e6ad006f28802a080099b0082fc8096b1efa8007e49933c01fc080010d08008e100fe3500e00804783031bd4802a13ba30002808000112db8e080060800119117eac802a01ecc000741820a8022c080010101140080d252473c000e0802ee70094408034090df80050040ad8002a087822d000034803006aa54000a0801efd002df0802a6dbf0c006e3ac1c000662577c402fe085d33d00025880b610fa8c00100690fc001811e854000204b2980030250a78001cb56260001e97c944000e080514700035880ae135a0c00f45dc7740080c551d4001c08006070383f48038256964003c080510b0032bc81020801ddb01d6e08016,
  0x80094da5b668801201baac0010493224000c01a61c0002141d18000a9e4ccc0008084b4270000648004080267b0dcee480800343340060ac4224000a0817abf001fc8811a0801d1b102bc48008068cec0004019ca400a8259af4005c171d54002814028c000808003c7043724804608090af00052880e0080039701a378803008003133863d8801c080081521e76080801317a0013c080025700901880300879db9000108802608007130099ac8058b44adc007a2f5148044402c990026a6153dc000a083f8dd0000788036abf8640080084af7b000044800c6e041c00a81231ac0006c05c4800040803401009780800c08002a5023e9880060860c9500003c803e01cf6000100b2a400014080041b0114c880103208c8002c0816b49000620802a08f854005805673c01ce080039700438081686cf9300252,
  0x8059bd000ae0800e3d0e7c004608013bb005da88018080441700c3a880440803ed70008c0803c27f3f800cc0801d750858d08058080005308003d70ebe01008a6b84c4004a0820533000aa8802408006b900aeb0801e02d7e4007008003b90800443005c35003e717ce800040800bcb03e9d0849e08000e90800125067fd50134080223901d0a4804605724000200802ec1000a0080849517180012081285d001d748064027b6400f80ec80c00903dd40400ca08025f700085880780800377237948801808003710098e8803606afec00320803dcf004318800c080b11f0037608028080ea430025b080241570980012021a74001408085db007b8c8042080089f008008805808005cf04dc5881340817c590029e08018029110000a0801b310bae04813408004bd02159c805a086ad8900008080a6085e17100018c833608001df135c18802c080009708001c1041fb1001203fadc001c040ca4014008901490000dc81a408002a100634c81da,
  0x806e17006ab880280800a490026e8800c0801d7d0056a0802608024d900260c808e080305502a61880380844f270002188220080386f005aa880500a7728007047e5480044026bc000640803ae10004f88012080010d02ddd48050c37d3c0012082731d000a7080063efda401540803f0b00933c804e08004a30078c080f204e10c004e080658d005ec080de089f3d100002c82023af5000036023d5400300814c8100029480da75ad800040080abd7000c00803e080152b281dbc80103f3144003c084987f0000b480c8083e6400b40800935096e9c804808b51ed00001c802e08065ad0040c8809808b97bb00002880460800119080029503aaad009e085e3730000b0800a93486c00983aa78c000a17b0380018218bc80044153a000070023760001e08017f300c38480cc8b63ec016eca95f001d6cf552401800813e77002a1481b40f5ebc00060831cab0008708018,
  0x1800007080008bd4450500029560e0008808016db026850805a0593640158081023b00098c80e40800a1f0077ec816002b7ac0042080040f1223a080064e58ec0050387db40054080834d003b5481cc26e44c025a08002ef370780800a1ed14c00260812a630018e0800608009f702c75c802e06cd68008c0c0260000c08002e308004250068c9001c0800e57045510805a09d6d4001216738800a20281040002160ff0002ab94284001805c41c004008063670004148030a6962c011619e7a001500809fc700d90080280801bf700c9f080060802c39026f34804e08003df00f13880320802bf9002504805208000650800175294f0100aa080503f00a8d481920eaa48024c343ff000480801f0d021aa0806a0800edb002ab480062afd8000240803dc100a398806808029ab0c5038804c08000f1043e908002080d6af001bf480100e7ccc004a01bf38001c022560008c,
  0x3996800d615918c00fe17f420009c0800c2f0141988082080089f00395480080b530401c2080c77f000ad08192080156706bd0481080803dbb009824803c080cd1f00799c807208e57f300004080d8080156b011b9080ba080017500f28c806a08001d326c118801e087dac500003c804e083b7d90000908018083138b0000c0800c080065b007818801214496c001e08100e10006d8805006e8880042080107953998c80e225f3200206080094f0069c483640800d0310c23c8080082351f000e0c800401b81c0008a2a684001e08009a900caa8801e0800dff06f34c801c08005090101c4801803894c0042486b700248081538f000400818408000b3040c68803c08016750025808014484a68003608002959554bc804008016e1005e5c805a0294a8002c08f8767000020801609d776900000c80320800e9b6eddf0803c1b917800100801ddb00b388801201d36400920801b41005dd0803c0801f4902fd88806a,
  0x802d65036ac480ac081829300015c80089616e4000a079428001208002a102543480060803acd0658c88008301c4800069dce04000a08018d1009198808c09a3900048080013708e1c0805a0801c730746bc80182e673c005408007bb05d88c8028086245f0000cc8002080089f845120800a0805c4d027dbc811c938b24002408080ab000604801e08005152e90f0801808278590008e080900801145171040801e080014b080051101612500fa753630002008012fd000cd080e808001fd17bf8085a68a867c00381cdd14006a265e30005c080c83f005228805aa4b6fc00ca08008db0021f080262ddae400120800f170fde80804e1e2144001625c8a800140800dab002350801232ef6c0004087daad0000cc8026080427d00467880540905d490000108004080044900c708804a0802dc500a33c80103b75dc00020814281000230801c0802e79014628803c08001e7080023303c9010002027f74005a,
  0x800c41087a60803cbf121800240800b51002fe0802a08015b500169480180489c400180800f2521c004801e0800de5003010801008001c900a710806208058ab00070480300800fef0019648078c1cc6c00a003528c003c08000498e290c810e08057d10047b880444fb22000841df94802dc08018c102362082fa12200c001c2eebdc00380802a8b001bec802402bcc4002e080280706c2a080080a3619100001080040b1858002a02078400786017ac0038080263b09d7ec80cc0e372c000a0800301030d988018082e37b000138802a1a4fb4000208c69830000208070020e80006808000ad1083708010088506d00003080141a5a38003a080061f3bb65c809808c4489000074815c07432c003a08001cd0263b886c69e9b740030089a72100006c8002037148001c89e7d0005608005a700448c802208007f7043680804e726f3c00121143c0003e,
  0x992f540058088f23300003c80b6080dd87002638801e51c35c01ce14c59003a808000c10c670080dc08001cf2677f8804e01b36c000c0804ec103591c80148b25a4009608007e1003d40807258e1dc004e021ec0001208025010019b4801c5e27bc00360801231013398804808000df05df788072440c34000c0801079005064804a08047fb015f28800a080049d010c1480060800b9b001ba8805c080f413000e008042087e8750000348010080235300810c80360803f590005d0801808016bd16cd40803cca2408004e08329a500012c80d20236b80044080064700ba8083040268680354102db0008c0f5128002a067a5400283893c40050d1af140022080029500c090801e35bc44000e02a208005a0809469000c8c80060800b11a20cb8801012ccd8003056677800240894c03000090803e0800371007864801c08000fb0a6d34809c7a9fc40062,
  0x396d8001402c0f0005808018e51c3680801217ea640006733bf00062085612500003480e208001a3073d58800c0a6770002c080b1e500ae98800a0802069003a1480181403dc007a08000fb08001f7027561000a082d41300099c80660789c00006080161b00539480240800dcd0081b48032080078d00830880120dc59400100ce28c00740c115c002208003770140b8801a2b089400906e26240018080139307445c817a08011470b77a0808a080e5850013848628080b58d00345c803605a450003805a860004e082ba810000d4802490cd6c0004080016701212c803c100000b08000a3adff4d0012080178d003b88801414c7b0004e08504c0036080377f01571880585fa9d80008080166f0124e880187c51a80016081484f000d1480240801d3900d7dc8048080735700a854803e08954800286a7d78009c080065b066990803e13ffb4002e12d1b8004a,
  0x800119339e94806c0800fd9006a5c803e2f2930000a08190bb00015c807208000831dc11880420800fad00255c8024085662900030c804e324d5000020816efd00094c807608282b3000060801a1b6694001e0809e870063d08006080000dc1217c80160802e0700f828802a0800fef0743dc803208695110001c08010080001308002f51a2f210098080005946e2308118080030508003a900d74104e80c9f70015419b19800540802d4d0298208012081bb5d00198c8008080017508002ab00d43d002411a494001208010a5065980801c08021b301aec8805a08042e30113dc803606cfa8004a065f84000c0866bc3000064807c08001fd5da914806e1823980024058660000403193800a808003fb02bf6880622f0e540012028a200060050ea00082080b179001104803c08006cd05facc805059945c007e08000b53e2df880280800bcf03f5e8809808133e70017f8801e03f0c402d62f7d60035808027a7009990806c,
  0x30808001e080098f00223c8028080001d080045519fd1d40140686fc006c08001c1080026b035265000408008237b0d1480440804f2d01bf148012080410b009f38802a08013d500229480160e8068001a05332c006631e488000a02532c001a01dd700016080029300bbbc805008010bb002d648036261068000602a1ac00469c7b60002c09d348002808ca18000809228800bab5d8ac01600801c4f01feb48048080024100cdec80d2081e167000c0082961b4f9c00182e6ba400160801bd91e8b38803c08000490db6008026092141700001c800a16f9200024080040f0e4df88078602b98026c080187703587080ea0805ba300effc80540507d4005a080529d0012a080840800277022e68805e080b5fd008184804212d5d8003c07bf60003c0800e3b0909a880142eab00003a0828fb70000cc803e0802d49000e5080120801297003074817e021f900096,
  0x43c08004208010f30b412c805c0a39dc00ca0c65b8003803414800900801e4902c0c8815c032a1000c001eb50008815ae0000540803e110065888054044c1000204ae5700046080009508ea1c802a3a5990003c07435800420800773030f3c803c080026b011a3c8032064c8801ba08066eb00dc8c81e8080a3b7004d9c80f419a634007808001eb01479c80ce023e000042052b7c006c9d51dc00162846580006080008b01a70c80269505a0000c080026900bf6880580807ced0042a88024080056503b0708072027d8c003808024dd07889c801003339c006c059d3c005c01bf1c000c1943fc007e8eb3380018080010f2868e88070080025f027e8883f0080ba79006ee8833c0465f0005c02d338002a0800bb90016f4801882796c003c0800d8b31283c8054080035b00ed2c80067d1c080018,
  0xb00dcc002426e494001e252708006e0f13dc004c01d40c003208001df040c90803a081c9d30017f4805607fd90016c08019151f9b78803c080691701524080064f4e7400440800071090ee480f00a885c032a0802f0b030ba880ac0658e0006c0809ded0041e880300800c0705e6c880664724c40006086ea6100003080600800139aa6910809e0800527054134803a0802eb10a3f208032080018d080038b03604d003408002e70166ec8008a178a4005e08024a101c48880120801f910008dc803e0803c6b00047880580c232800200863e810000388006917a1c001c0800b511af49c8018049d34000c080c6a1001e848096750cc0007808003559938d0804e082093f0000cc80840821c4000608002cf116ca08018080e8310014108006080035b03195c8012080089f0023408032080ed550004f480ae081395100010080587bce10000c080138b057f48803e080233504db0480043978cc0006,
  0x8000e308000e501b60d0050080080f0d2e9c80340802f2700cb04803202c680003c02c0a8001e351b4400340c3a2c0044ae3e840076080015b0199b081e20d8d3400d008032c9000564801e08002510c4950803008003f501c9508042080085d02669480507c0294000a0474d80140082040d000638800a02d96c00a449182402e00801fe7000b1c8024875c1c004a0801bc5000ec08018218710003c08e4245000058800408003c701a9d0801408089f5002908801c080410902d4b0805401f668000e030ed40006080044f13fa20807c080585500076880020aa10400403b4d74000608004cf03c438802c08020c301708080400800053049800807a05774c025008008270182dc806e080bf89000c708066080013908db8c80600849cdb00008c80763e49d8000e043484007608002958621d0800208013af37b85c805a08028ed0005988034080150500cf9080123fcaec0060,
  0x800be900aa1c804e080091d00dae8808a08011d1000eac82520a6aa0022e080021d04430480180818b3f0001148006309be80050057e18000c08032cf0235108016080801d003ec480ec08009d906181480960800083061ee0809a3b391c0024080220f00a44c809821baa4005288cfb00042080017f00be8c804e08008ad002310807410d9d8006c0d5fd0005a05f044000c08007e10229648024093a73d00001480ee082d56f0000c0801a080e42300122c80820800c8300226880380a6e28026439a2d0002e09090f100002480360802309017b68811a02c58c001483fe1c00f601d240004e080143300fcc4802ad40f3000b20611c402487b7c84000c08204eb0000d48006080011915c3b8805e080009d080058102cf1d00141263140046dac29800060800dc71586648048094ca400321babc8003c080097102a110806a08003ad71ed7c802a034f08001e,
  0x527e9c002803b2bc00720800fb3001e4880240800c31168db08042080004908003010bf0050018080166d0246b48042080047f003a98802a0800b8900345c80481495bc005477ea1c0050081254700108480701e344400120801c19007db8800ca8e670006e08017ff000a648028080149902dbf4802c878e6400060ffbe0009a2952e4000e080031d01a830802808009f70507c080420803d03014db4815e080249b00620080220800a7b00294c810a08004bd0c6ff880180802e370009c8800c08062ff0211608046080086985866c8012027d5000c00803a130654f082fa0800db7004b8481e208018d1001118802408012b3020350801c0800f6b2c95c8801442d4b0002808007c9033a80804a08002e700fd6c806008057d1000944800608001e708032080280800fbb002f1080aa0c923c01fe229d800018082fb730000d0805208017232a966c805c080075136e75c801e080357d038ff88058080403f000f78801e08ff84500003c800c,
  0x17c84c0018266d34002e0868ca1000048808408006f101725080020867d4b00014c80421e3578001808001a328a91880be08000e5080033b01fe0d0096080115900501080206561b000ae080c3c70013ac802408164ad0006d48036080020914594081d20805aef003cfc810e0801105046f80834e01fcd4021e080226305e3e88010030ee8001a096274001002a24c003e01fca8000607b74c003c08022b7010024803c080170f03e9e4800408069b3011f7c805608044230097e8803608020ed144f8c803c11c8840010081e72d0003b480320273e00078080011b080044304a3f1000a4808f4005008110e30001c4802208007370059b880020811c5d0000ec805a266800001208005cb003af480c608014450320f08052adc19c00140803703008f8c802e080078b00fa3880062314a4003c0804ad50096e480aeb770f8000e080064d1ff3cc80e456d48401cec0d058030c0a3419700001080a2,
  0x233bc009c02dd84000c8c8b5c0066262ed000a0028530006208385ab000044802e5c181000320f0fc4008208042890054a8800e080229100ed04801c0d69d4000c43b54c00b008000d316337c80780804a89000524809a24c88800800800043080055105e1790250080275f00094882ae0807e6b00ba74811e0801e8f001b00806e065fd40012080002f080010d0a3a01001c083748005006d8580016080027708002f5036cfd003846295c0036080575f01436080120800bc300c92c80400cb75400420805bf10026e8824e08029e300993480160772b000060887c0500006c80146e0ddc00480297340040083cdc0014109784003026326c001e0f4f5800120800fb30017fc8052082d00d00066081ec080020912c0a8812283711c00ba08019510e263080dc08000d33e33e8810e14aec4002c08001fd024ca4802205b560003c08d8fcd0000188032,
  0x8e344000e14c180000c0a2aab3000008806489cb20006008001a308d7208008080022d08167080a208000950800469018d1d001e080ba5f000230801e436dcc0012080810d0008f0805a8f0dc40004143ea4001e08e58230000188002084278100004480cc02512400180802ecd0022fc806c08000610ff80c814a01e140009a080031dc8c91c82220801d410072d881f849b138002c076600000401a8f800b603c3dc00880d3a04023009f7baf00001480540d9d5c00120801583001850802808000fb0216008008080236302111080280800371855de08012080050909681c803e6ed7000004080042d00c49880262985f40042080199708c248803c0803ffd032c90802a080abd700017c8018502874000a095a78001a2081a400160802db300abd88002080186700203c802208002ab3cfb10833008037f702f1f0826c080d973000868802421e170000a0809a1b00a62c8068,
  0x7439a000088372900064081dea50000a8801a0802f0500581c80040800fe9011f4c804e47d8d0001e0802c350940d4801208001bb07a970803608006b9818a9c801a096e87b00001080369f9ea400244ef77c002a55dd68003a080985100069c80360816087002a7880060875e1500008480480809c97004efc8066080ef4d0019e080260807bf10010cc8052080afbb000ed0801e020fac003c085831500020480487fe9fc0018080368f0012b4801a3279e8000628000055d69c4804ebee0e00090038800000a08185f9001e0c809c08528400185208e4000608ec50f00004880240ed450005408d7f80050080138b001828800a08003df0800617003f9d00724e243001500358500114080165507153882e874d5b801ce08000e906e2bc805c0807fc3003e2c804c08005ad032e448024080150b1178648042080034700492080a4022d680024080f8d7000370801e268414001c,
  0x801229131a60809808044a10041f0801c71d408000e3478c40006025ab0004808002b306c20080281389900036080263b00d17c8008ad6e1c003a080001f209040801e08062fb002904802004a71400304afb3c000a0800e75001590803c080017f01204880120804067006f3c80560a6646d000008806a0806ff700030c8020085d2590001dc80ac081f76900165c800870ccc4003a08028510037c880140800fd3007210805e0808491004794816e020d78047401bd50001808005116522c080140804c7f00f868802208010f11770e480480ce52c006808067df001a84803a4975800092080d23b000a0c80340800061080048b03a945011608054130002d881180501a8002c080d099000ac080240a4d79b000008800a059d9c000cb54ab4000e150b50006c0847f93000428804608001c1236e5c806207afa800841c0280003008010f303f8e08534080089b6de538806c08004b100a8208040,
  0x80ce40100080033b185394819a039260002a1ac7f4000a01d8680032085462b00020c80284fe3fc00c608001190800199168d99007a0801df5023444804880e5640036034a6800de082619d000334816c080095f013dac804408003d10cc01c801e8892700064052128002a6432840030a5897c0060cad4540036046bd8020a03345c004a0800b7b20dce080163380c4000c0800751a65e94800204113801025b70a40408080247f007414805a0802807000ef080ba086f2450001cc81540855bcb00003c804e0828b170000a8802c13834000700ec460001a08a64c00220801633029b38800604c284000e0767c000222d5f04006e08008bf006b6080c4094cde5000018805608032d1001504808e0802ea3051ff0803809f3a0002a01e26c0040080028300b6c480c6037e00026c080eac7004798815602584c032e,
  0x80792b0002a08018081485d000210803c07da180026080052f003214809a08002cf012fa8800608001670be53c802a387bb800241179300014086048000a20ec14006e27cf08001e020f240004054aa4001a080002f08000610e4ec1000a08deac00249f345c00061edf980030080157f018cd88090669ac8033608012af06447c804e08001990215d08182081288900088c8114431e0c006408641290000848008344c240010989244000e0800d3d2450308058080283d013920810801b51000e008151c3000850800a08000e308001910146ad012805ed9c002421882400e808024a109b6dc80260814aad001e28826e080017b05214c80de08000b303bf70806c08004cd00559880620816f390009ec80580213e4001408005e700273480cc039554001c6ff75c001e08007ed033f9080120800aab008154808608000a70c40008066080f937004d3c803a9b16c000b6,
  0x801d3f012a3880240802821000a80801a78b014001008001df0777548072034818006008004b18a84788030097ae80042080431f002e148060080030102e7348030081c5dd000084801a01d410003a8d1bb4000c080977f00e43c801e08032cf0006a8804a1194ec0252840f70001008005d50726308018080c8b7007e00807e05eaf4013a02dfd0006a0c9534006603ae30003e080420500117480880996523000024803208001b70a790081261c7c24001c08001390cb214800c31109400069d9f08003e0801223000e74804602bc50002cc43ac800240275b00276082058b00015481860b8c18005e024a5c0006085af850000f08068039be000c602f48c01b008000f10800293014a2d0028030a44005427756c003e08054370256c0801208ac10f0000448042080d141002df88018076b0800160812e050015cc803c0809257008afc8012,
  0x80388f00042c809830271c006c080082701141c800ab9bb18003e766f9c003011378c000c12cc1c0004080087107884c801a5e12a800fab7c21c0126080258d001e1880120802d6100699c8008080475d001e1480041251840026080028d010060800c0407480036080071f010264809c08650a700002c801c0805a2f00b63481a608295430000e081f017d9000084080c1970022088002080143b178a3c811808015671092fc80740801d7101313c80480b9554025e0b52d00006080300d0010dc80240801a170015f4809a0810d93002f2880143181a0004e081e3470000a4806ad2b19000020acf1c0016080017b08002e7017f4100120806403009d4480360b19f001702dea700030089e8ff000050803c0844cb700048880340800827d72050800c080928300ea18805a0aca6bf00000c809c0d014c00360800ce50802e0818208007d300a99c81a41a091400c608053b90003888040,
  0x3d70040038080139d012184804608022ed004e18800e0808eff000214803408028bd0015cc80a40802add00396480180803dc9000d9480be57a59000b0080062b0696d080dc080051b0bf9588302080006b080033703e795016c08007c900732c800c1346c4005c0800cb5798874822208000d306a4f8806608049df0064b480703d5fe40006080d1d5000810801808001a50332a08008080100300bb30802a09e3d400120800067034af8800435de700042230ba400141d0c2c001e771758001e3b28ec005208178c90001c880080807d4d002378801e07d5640058a9f2840042080017f2d4de880806301b8006c81871000360b7f4630000048064081eab1000504803008052eb01332c801a23e028002a15834400280806fb500120c801202a5a00060db91e0004208007cf0426e4806e1d894000300b79a003b2035f64004e081918d00036082a60803805009a748030,
  0xafe7f30000088022080179f0b3364809c8b14cc003e1c98a0001c080040969c3d88002084647b0002bc8004b6b164006c0807c670017f4803c0806db101c344804e0800a57018510801e0800493080092f0036250048037b6c0024080484700a7348048080002b1ac55c80fe024f10006038df10003c08023090165588418080004f080010d0caa890248080370700698880101648f800fe080022d080031d04322d001210e848005208018c70014f4808c0800f532ae8cc802e080075512c300802008004c700d34080220803979061b9c800808006ad006a84800a08001f702d798801212cb7c00260800ed1004d1880d2081e94d0000ec80360800a39018c08800a09213c001a08007f7051290802808016e50180c08072024aec029032f0ec022801e8d4004608006cd13c860802008528610001a0806c01cb8800184388f8002e025a9400a220ecc80020080448f000d58802201dba4003616a3880042,
  0x800d85103a7c80600b72dc000e0807f790010f0806a0829e21000d5c805c0680e400fa08004a31896f08032479abc00240801aa7000b8c80f40404c4001a08fb5f1000058802e0800101062a6c81340c52b57000004805a08001c9027fd080240292780130080043f00c228808c080535d025f1083f0593d5000161abd9400302cce140002095817f00002080460805413032004802a08006bb7baa40802c01a3f8003c080114700da908196c6336c000e085875d000058801653eb84006c080099b00708c8042080118d01a4608062086e85d00005c80581cc4c4003c785e7400688c9be4001c081d8a900027c801e04d730006e080807700250c800a08000293d6500801a146fe4001608261730001e080fe1706fc00300803d3f0019c4810e08013910255b884b6c0bac4000608092e7009e90804008079d901035080060e27dc006e080063d0023f88010463ea80008,
  0x80383501121480321aaad0000c09d826b000008810c080007f0344a0803808005a71f723080100915300042080009d02d7bc8072c9d9f8004e0800a6f867eac8074d4bdfc03a8110254005a08d6a0045055aa80002208023c50116c480382fa7dc00043cf2ac000c0f25ec001e080167500e8508054257868000611595c0024057abc001809923c100000c8018080637d002de4803608053470003d8803008001f31a8a8880080800f5951176880600802ccf025c18805e113e8c002c080f9110011d48028089e5ab00006c801a08b609f000020811a0da41c00a0da5df40062084742f00008880fc08000c10800133194651014404095800121cf84400161847b80056101ef403a008014750212048110080028710d114800408011a10c48b4803008002e700f2dc8030080024b00bf04804e080036d0532988024061ce000140206f80004088b75f0000308042,
  0x150b08000ad4bb24002a55d4c0003c0806bff001ff8803c0800329029190801402a9c8004608a39c00b6110b1000dc3cef580510080009d309a08802608003e52b0eac802418ba4c0006032938003c363bc0003408071cb0081a8800c080059f002c4080680801cb50f68308018b02c40003cafce98006608002d701103c800408040bd007ac48018039cfc00ec08012b90c53e480060805227004120804684d47c003008007c9685d4c80b0024fdc0046080b56f0008b880787ee088002c08004b127dfc08030080178d00f3208016034f8c007a08004cf0038c08184081cbc70002e88170480238001818b588045014cc08014a083754700005c80100800a310054fc801808001eb23ed4c803c19ac04007208018c1005e988012080c12b000c6c80300a8235b00000c800208006f13e83c0800a08000890800095050fdd000e0801813037bb0806c5d35c80082,
  0x84d4c000a2c6ec8008408005f300b4f0807a02c33c000c080025700755c802e52a41800e00800dff03c26880c60800407010c04803c080205f004e1480060800427012518807e56905400040803a13070e0c8050134f3c000403f51c002a1db8a80074080158f00a730804607c86c0012067080000c0800097080022d03289900e00803703006268801c08001012937f085342a65b8000e1cd1ac00101b306c000e4776d0000c0800e1d063538803c0806b0500f6e0804008007ed00c06080380814435002210800c080004308001671748d900120800fbb11d3ac801e2e0bf8002acbcddc0096035a68001c0800c6d13a10080480800a1f016110800c199008002c080022d00b60080340800359004f3880d416697000ca412af400500804a41007e8c809c0802659041d3480e8080c18b00200481a03351d4002432aaac000a0816ff9000e2880080800ffb13f2f88030,
  0x8002c50508b0808c08097d900bed88046cc17c400361fb240000e08028070aa98480880800065080039703243d00200803745005ec4800a0804c1b001a408054080008b052908801e2d0f2400424e63a8008a1ac4840020080079d00d17480760803581038d7880143dfcf0000639aa0c0024081a2c9000244801604f8f0006607941c005601c958005408018a702533080bac3b4640454080227300888c801e0800167080018502fa490066076fd400d408020330255ec8030080e257005d5c800a9f5f10001e0805bd500729c8008083acfd00011c80160801223291648800c036a8000200816d77000ac080220800a8b039e9480140315bc000a10f5c0000c0800be1826518801e2051ac002608039410591e08042080486b00065c80246b05e400a02974bc0032080385700d430802808043250014a0812c60763800e0080023b14a9b883dc0804c01015990800c0803a6d03d3688086,
  0x800f251ae3c8804e08004ff285294807a08092d500036881cc0800119012600801a7874d4007e318130005a080b14100079c807c767a8400180876cc900018c80304dcfc4005a05226000c008001a388ea20805c02c258000a044094004e041538007a082832d000284800a080058f8a099083b089149000542403c8000c1acd5000100800f17017430809801e680000c0811bfd001bb880a6088281900003c804e98988000240c77e80012080b2bd00096c800c0800e2100492c801e080006d08001bb0b9941003208034f1021364805808000a303db54800c09b004008acbfb80000208002510c9fd4803a080def5000498806c080112d3e7c90802a0888dd500002480b6081df5f0013f08042047eb400a8080134f0044a48006080094f002db0801008000e9080018525dcd100620802d3b05fd8c805e08138650001b080aa08008ad267a0c80f00801795000d3c816804ca9c04480297cc0006,
  0x4173f00242462dac00240a61ec008208012412bd28080f0080b8bd00066080140bc5a800404e3dc800540803e0900ccf08066080018d8ead9c81aa08001f300e970808608008c30465348012083439f000700805208053990007748008c4c76c004e0cfad0007008006a1025290804202e71c002a080b5af000708805a08004810457a4800e0810691000688801e046bc400d208015c10094a88042063164006c081d15b000404801e04ed70001606b814000c08005572cca0c8006021c600032085160b0000ac801808610b50000c480100801a170d9ca4844609ece002b808033470080308034080138b348528802008ee699000038802e081cd1b00042c800e0c31f0004808000a74309008042d7675c00400800c910093b480420236b8000c0cf66000a22dfa5c00c80804087001f6c802e1c40d00008066fa00048c47390002808ebc0000c,
  0x2a0650004603324c00080803d97001144802a080290504dba0802e08000350b637c802c080388f000944810608102290002a080360819bdd00090c8048080006508000a30be9ed004a47b45003a80800065026840802808008ef01b7b08014255e680004081c8610006c0800e03dc2400a008006d9059ff480ea080050b021f9082ea0806e8900b954804001bc0c0012080021d08002f9045ee900180da058001208003f1006564801280dea0008409e29800020c029d100000480221272f000060803cf701a244802637be0800161336ec002608001fd42df00800661283c00ac08000df080018504304500bc082c0ef0002fc818c60a364004208147050000c8806408005bf02904080122a6a74000c08005511b4374809004ee0400da08055f3002fb0802e080035f095ea48056081e1af0012b8803c020150000408001b70649c88006080ce51000114805ab972e800f076eac8004a318a9c0052,
  0x801271003544809c06274c001602445002b208000fb023fdc81b008af2c700006c80560800cb50047c080661ef44c0018112b740006023ed8000c080013903452080060801c0902318c8018085ff8900004c805a030fb0003a080a91b007e54801e080094f04128082e2086ea4d0000cc8146083a63f000590803a472adc003e08001e7034340800a01d9f40044080025f137b54800608003050083a88004080013d5958f080020801aab02922480600801f0100166c80180805707001c6480720822dcf0001a8804631a3dc001401bb9c00e23cc840019a08004c70243dc8010100001f787b84806608031730784e0801a0804a5d0070c48052080079d0739388044502fc0003c080004908000c1073599005a3ec74c00d60832003000048800808001af488398800a08005030a17fc8062055c0000d2133874011e07dee0003609e7e40032ae0d70002a08d73400ac01dd3c00aa,
  0xb2a78000a1ab3ec00029d1d20003008088f30010c080d274e754004e08017b3007a808066045464003a0f744000b6080017b0de1dc80124c7570005e0800d69001df48024080095f00f12c80360807121000240803008020c3002a608048290d9000540806e330002b8803608011390278dc80260800161b3597080a0080006d08000e511a5d1005cd04038009c0804109003a4081c26f664c009c08006f716393480be9b3dd800f80804255002d988318080052901e6c8800a080169f00bb5c800e08aab99000038802e0cd5fc005409d85cd00000c800608031ff000ee880120a005c00060802da9000d688020081b163000488803a1ab44c000e48081800300803b2d019f7880760816fa5000e64802a9639a800480903f6100001881e002a318001210cc8c006834ab4c004c567804009608d180001401b9b800767edf4400245523fc0008,
  0x81c669001964800a28b810003208000bf05f44c808a68190801ae01d78401a01baf24002e0801813001a4080900802acd006de080b40bdc4800180801dd70270a8802c081385f0005b080060801a210b475480a201f720008a780ed401244bc7740080024e24000c6f631400300800e213f821c804862a37c00841281f40066080651101526880d80803cbf002be8800a195fb4000c0513b4003008028db0af62c8020767a2c003a080013d022b788030080409102908881a403141001f801e4e0003e08237430001b480420617600082080203300a71c806604917000421bdeb4000208033d3002e188012080094300b83c801607a148006845f6b802f828000037c14a8c062081101d0002b4807003f66c000e080c893000278804007543800560b78440190080ede3001b24810aa81e38002204b2f4000e,
  0x802f1101afd08098099d4000360800593002d04808808001df08004cd01bb3500360806641003198800e02ab240042080c98f00042881cc0800b5d01bf608144023658001812afc80024078de00006166ecc0008080404300df4c80dc25ade4000c1e29ac0056026138002a080c76300040c80300427fc001860d41400407718040014c1c99404f0114fe40044037f640064024144000e0800815003f10804e2f56dc00060801d89039b3880904a40c800780800b3f004c488168bea7b80006492db4004002df54000c08007c3003f3c800608023c50641b8806cba726000480812bd10002d0800e0abf6400120460d000340c76f8003208001fd01388c80580800b11252f3c80061eff48001a0800b230063bc808a0800059349000805208021950653f4803808001f7008da482321289e80060085fff90001f88002,
  0x800af100a65c80060311580086080025700ead4808408f42d700001480220801e13086af0803c080044300b418806c08003f10750c0801408001fd0650788006543e8c001829a4f40016813c3000263aaf14002a080ab05002bd08030080bafd000470802e08ed11f000024805401c95c000808001253eec3480340805ffb000b1c8092023dd000d20803feb00830c8016100004723e740805c08212e7000518804823376801c81a82b805340eca80001c080440b0047b8805408006472fef2080261f6edc0016080662900a0988008393748006c08325c7000140801c08005d560eef8801e0801ff302487c801408006df900b2480400800aab03246c8024080ae230012cc80060801f4b095c10800601b33c005a080003d080007f0618f100660db5f4007a3c7630000abb64f400960801aad007650801a153fc400220f3078008a080005309510c80f009315df00000c80ce08018f5000e9881cc,
  0x80010d02229c806210d3c8002a206abc0042081b9bb00136080660808f9f00b2e4801c0247d4001808148e700060c80721543c8001e04fd04003e02bcf0001e080336b0458e4805a04be6004f814a850000c0807a1500155880dc1c04a0000608003a908009430042cd002c24afdc001c28c7dc006006b19c002436140400141d7d7c010808072710032cc8042031780001208004c70af264804e9004c000c008075250065c08030089912b0000a0802208005775ad65c8006151170002a2e8714004241d378001806a278006c080033d023550801e08004070191f4805408f0151000054804467568c0028069fe4002a080011b04482080420803dcf0013ec81100800d8b002f8c802808027d10111b4803c0800a9f001a94802a08382c90002a0806e036c94001e0e8688003a45b79c00321ebdd001fc080008b09c798c4c2,
  0x2e26cc02720800251030a10803a0802665028a34805a021ca8006e0810c7900038c800c152c84002e02c088006c0806f8f0017a080660445d4012208079f700023080e403f3980028092abd100001880600800043080007f2ceb79004a0825efb00100c802408003f50905d4802e080224f001e00800e082dcb500007c8004080039740e21c802a0acb4800c82036180018897818001201ee6c003a080c83f003cf0802c0991580184124b30005008006d904a1b0804c12b598000e0940e4003a08001df01c188803c163d7000bc3cd0780004d0f83000421b5e5c006806fc7c00d033d70404ce08002659e3b8080080800281019d50804c0a0ba800140ff3d0008a08037f100bad4802859a60c001a15f6b80082082cc210005c48054cdbce4006e2c80f0004c2d87480038080116f0031b88018080094d057e98802e,
  0x800cbb05739c80360801fff002e8080b41813f8001a01ee0c0010080025129c42480a4080c9eb0002a4800408a65400603c720c003608004930eae88801e03759c0222080226700145880360800ce300186c806e0800199080035b00a881007808001c108002e300b391002a0800bb9246e6c80606a87f4005e06f9c000300800067080006d9b59e10038081b37f0001f08018080bbcf000c40806c0801cc9005348800a080055d01fc5c80080801d1b000b44808e406938003c081ae670000f0811603c3c40118078d1401cea01b0800260803bad00151c8018080283f013e74801c16371c003208000ad0186a0802a08008270a372c801e0801b91048230807e081c79f00010c817408000970e30e480040800b9b0158ac80300819f2500009c80020837141000040803a08037a902bbe4829c0ad9bc005e0890bdd00010880360801d41000c9c801a08009e31ec1b8804e16ad74002e080010f0a31408068080064129fe70808a02281c0184,
  0xa2aa400074c49a38000a0806b0f0045b4801804587c0012080260f009ab0803203c604003a7d03b8005c080074b9547a0801e0800c410018c4800449ac3400180803c17003d448036398b80001414c0d80012080014b080026b0501a5000a115620007a080033d016f0c8012081ecf70000c8801808001850800199036099003a0802e6f00a404800c12a104000e073270007e03aab4001c1f22f4016e08c2e000560801877003cf480180f2e2400101006d4001e080080fb118788038080833500020880121c871c00e8080294700d14c80980800f4f1108cc80120800a3d0025d0812615edbc02d60814b39001108807891011800840801dd705bdc0803a08005cb3873cc805c08020fb070ad4810c0279fc00120808eb1001a58806604c0a4017408003292e0f44801a9f7d300010244e9000260800a493d225c801e087966d000148802808003b300d1588006,
  0x800265009c1c80181d9614002e0802e3f004098800c08002b31c2c30800e080023300ac0c801208041e7010510801e92dc4c004207f13000161a5e3c0096080006dad99b880c03adb38006008005112d46088048080017f03d6f880440800eef007000800a080e40b000abc80320a335e1000008800c08005bf0479f0800402e2d8001a19dc14002808fb0b100003c80125fc4c00036080023908002d701860d015e066518011808000c1080026901af59013e0800da300290480d408a92c02140822e3700048c808c0330ac005446df44003608022b70011f08052080b4dd0001ec806808015bb0b038480522cc0b8003c0800b472288a08078080004703ec10800c39ce2800080801b6b15b4b88070080060d6dc9f880120800cf13fe2ec8018080265907f32c80325de050001001e4b00048344d00005c080bf7b0015f8801e37c3f400e426fcec0084086bd610000ec86f408009f5007014808a,
  0x8020ab092fd080320803571009dcc80225aa42800209dc088000408000ad05e68080540278e8002408001c908002330082b10032088f7bf0000ac800608000250d192080760808d0d0029c4800252b610002a174efc00a01d394c03d2193458002c0810dcb000260801e099334015c080156b000b7480780800fa35ce454804208de781000068800a0800f290027cc800e0803ebf00071880480411080010080581500d81880cc0690c0001401d708001c083f9d90004e0802608eb96d000014803052c6c4000c01d09c005e30db6000360521c400aa08031ff0076a080160800fb30323ac8014099e82900001480c621a040000cba4118007808005fb130b28816c08004bd005760805a088ed710000cc80540cabb4000c08382ff0000b4805a608ad8016808000651d26f880d408000b30f19c0c4080801a210b64b0803007f390002a7f694c00420800dc7009da88012,
  0xae7d801da081e4401ce1494e801c2080059500689c80ae01b48800a0074f28005408001f76115b08048909840000c0c2958009c08018c7002eb0803c094258b00001880241f07d000060800c11004e84800c08112a500453c8066084a36f0002408026033afc003408000610256a48080080319f0096ec801c1e918c001e08000b5057918800c080002f0800043059b81001a08017f5243044802e0d0ef0001808053870036c0800e0800463db64cc801e081d86d0001288082080085300219c8024080b2fd002424802a08009590043f8800205833c001008006a10073d4801a08097b700425081fe01e6ec00460800097027c78805411f3400002080285d004eac801603957000060805beb0002dc80660560b80012cb45040006341448004e14358c002608344470000a080c00800f0b00be608274080020b0129a8807a0809ef900016c800a080552b002d30829c0b3ee80004,
  0x85b92b0001f8802608132e900010c803a04d7d800982ad8880198599c780090080f9310007b88258281b780252067f9400060806e3b0026088064758130001808001bb05fc40800608003ad01551c80260800c11a250688010089a86d0000a8804a74431400cac9f1e0002408029e90331f8802a052104002a15d9500072080510d01a09480200800ce306133c8022023298003602a78c002a08000df0210488014b6422000160347ac005a080c7a5000d80849402a92801a20808ce900d83c801a099460006462440800020c4acc00280801d7500ede480c6062b08009c0802c17084f00800607c434001e07c3f800440800c410023b0802a4133cc00467da4b00012080e4530019ec80200803ee7000a3c8016080013300e64080800808ac10008c0800c0803401000598801608011f508589c80f60800841da0610804432cc180150,
  0x80023b822bb88054baaec000200252800022156144001e0800f1700420080720800d8100d1ac80f80801c8d01c804814a01a248021615a5d40076bfb38000240357a8000c0800611d5ba60806e85fb4c003408009050fca8c809e089365b0000a0801864eb3001440800be10180c8815a03f234004ac80ce00022082f59700068480420801087006588802a08003df45fe34806c188334002a08006f7109398800808018fd080e888018080017f3fb518800a04896c0062080023925d8c0807c7357c8028808012b9034f3880c6098db4019453593400ba081886b0009b0804e06ae2c01322d83b001020800c2f00b62c80940800649b09fdc802a0800581009f9080242ac9a8000e158354004c08009a3026cc480060805071001548800805f878004e080467902dd0c801e080c911008f2080f40800517049a888012080022d080044300a74d007a080949f0008e08064,
  0xdac28000208cd04000a0807b71005e2080206af1e0002e08011270cdf8c8008137894002e09bb08001a0800337087cbc803429ff940030736fa4001e0a0e6000960800065080022308d325005421210c004202b188000e06f50c000608003ad0406a0809016f40000ba05bc0c005e075cf00254080020b01aba881800a303cb00000881a80801237209118800606da64004e5e545000260801741001fcc800a08709030000f080980806737004de0814208036cd001944813290b2f800440738b0005e969a14000808e9040030080148d01ec34801801a74c001e0b3e59f00000880460802a2f0b90f4806c08027b909f72c804854d14c005c0fac7c005a0801f750a7e4880d0080007f08000c502f0b900c803561801740809a9d0072e080240408f80040176988004408011c5001970806a08069b5001e0c805cb5c2dc00ee,
  0x8d54402740803103005e2c81ce0800a3d0203d080300866f4f0002108032080007f08003fb0700fd001e192dd000100802dc5068bb0815608003710800821004435003c081c4bd0001a480660814141000240801445ffb8001208001eb00f6a480b80c1ac40008479fe4006c080660100152c8016080004308000a30432f100d2080005903efac802008ce15900005c801e080009d5cbab08004081260d0023888002080732b010414802806fb1c006c4d514c00c208002c508003b90056a9000c125600001e0800c5b011bcc8018083785b0000c4801844612c002e4b5fb8002008005a739c3f8802808316a3000168800e08072cb001b7c80640c17c4002463897c001408040eb0009748112080038f08004d500ed010038080006729fd10836a080ae590003e483c802668c00340903fa9000024801e08000c50636a8804208000ad08002ef05ed95003c2188ec000e080052729b970800a3a443c003816cccc004608003c70bd7e080a408003a121e8588010,
  0x803745000a748032080259f0049408054739c58004e9db2b4005a0800fbb061738803c080076d1865508052580c5c001ad0bae8000608a5df10000a4803a050ce8000837313800220800af1014cac809208052bb00668080c0107800008219983c007a080dcd5000238804605133c009212707802200b5668000608858bf00003c82b25b12380174080564b00e1c080ba0802849000da480720c38880020028298001e07d354001c0800a31073734808c12710c00280802ba501e48c808c080235900c524802a08119990023208006080020908002830157ad0012140ad0003608187c900092c802a1cca3000c609d394000c0801915008bfc8036080184d012460801008010930108c08006080012508001e7067675003e02b748002808007b50e68c880420801d2109f2ac801e080122300730880140802755063700807e080048b44575480ea08c021b000070813004ce30003e,
  0x6bc5400360804021001cd0809a1b801c00088f771c001e0802c81005c30801208bd20f00009480401cdebc004808028f7002064810e08020691370a081d6112b5c0006080fc9b0003e8805408581410000808040080109d00210080860393bc00520e0a90019e2fe05c007a080009d080016708cd210162142034007c080035f286adc811c080065b008e64802e0800a130161d08038080139d00bb60803a2a71940002080204d06f00880060eea0c00540800455093664801859005c002e081ab9d0006d880420801079026e4480aa0225b000e80807e71000300804849d2b003c65b755c000c33e5a400aa080d0a3005ba8800c8f9e60001c086db07000108801a29dd04005e22c818000c0801345019020813407abd8001c08027a70bfb8080140800bcf187bf880702c65f8001e08009e305a114806e03c5600100434be000020806f8f000bcc801c,
  0x40c32800540800fad0a7d408036341924005a08029d70a44a0802a02be5c001c080268301a3348048080079d2c4dd480a802838c015241627000700803701036c3080320f149c00880802e1900a59c802c0eb88c002a091e14d000010804c0801bef0029b8818e053dbc002e080017f01ae80806808001f702311081720801f51000c9c80fe119030015408002950be7b8802612f46c0066844390003408010f3034608807e0528b4008008003b300415c80280803dc100039c809c0800bb90253bc805608101230050c8809a27693c0008080a76b003dfc803a080295d0120c081a408038e30137b8804430cef000d8080003b2354c0803a63024c004218c0a800c038713800e40810c81000600801a0a568c0054beea54002208003b308004a30109e1008c0801091108fe8801615656400443937dc005a08084f1000260804208004ff087664805a4c1d380006,
  0xc845b8007e0802149001134801a080010f08001fd0167390048780f58006a37239c002c4d933c001002489400240b1b040014080598900041c807e857e6000fa026fac003c37c74c00840801aab04d39480240801d23007df48006027f4800720800ffb00a70481a00800c2f1ca5948238028e5401d4080065321735c80bc07b2fc000c08ae24700008c803408f937d00002480240ab9fc0002096157300002880b408119cb000b908018319d800004080157d00d0c8802a08522950000b480186f67a400300800ddb0039cc802408000e5926a0c8036080358d01b7e08014080021d00cf388030080033500b1f8802a8d1c6c001208005570271a0802ab4085401060824499000480810e080210d00a07480ce3d9ca80046a2c5c4001e080059fb7b10081200800191009fc0808418af380104080bde300041082800800dd33ac5f0803609c69c001a08018e50421d08054,
  0x81c04900196c80220801343011c70800c7a04a800b0080008b03d5b8805e063b9400b00286f4003c0806fe90002e4806cd2c1b4002a0d9dc800b4082008d0004108072081600900040c80880800223ad532c8054041d3c00240800aa906516c805c2f79f400460801b3b149688800802d02800a0ce3358003c080050308005a7003de1006208008e144dd04807c048354008c0804db100032c808acc7f18001608007e100c624802a0857e75000228800699ad0400c208025730011d8802418fa60001613cc74006608002654a641880260e74f4001c080019103e5bc8080081dda1000214853e0805803014898806e4b9344021608011f5203720809c08021fb0418e88022080409100570c80060808cad00052880080800bcb007ef880420806fbb0015bc8012028060000c08005b307f3888010080075732d6d8800c08236e1000210800608023030447e48024081285d00180c800614d930006c,
  0x80246b006384801ea54db8005408012bf002460802c04e998002e511efc001e09079a5000030808609355c000c82d7940178080023b23ee0c801238fbc801b008006410f6d3885b40c53f0000c08051cb0008188030075b480036080026533c00480060802f75023780803408048310059b880440800df318f1f0807608006790056648006d093380008342728007657b19c002c0863ff50000bc8046080006708002f519918900060800fa100495c80120805399001ed8805608046c90032e4803c080009d080025704582d002204ce60000658a6040080d22b3c002a75ba40020208000d3080019118ad3500720801f4b0010088096a6c9ec015e08003a9004670803c0953c800608accc800280800727017d48801406f340002e08052150181ec81f8080848300249c82640812adf002b5c803008039ef002394801a0718780024080009d08001d31067b1001610779c000804e46c0030,
  0x1141e0001808a8f530000308024080094d0020b8806ec3c994002e08012790df47080300268b000320819b8f00022480ca0804eb502ed2880900354d8006008000130bd5e8804a0f719c041408002411f5c1483a8d5c07c0022a6e588001208009e3cfaa948032080008b3a0de0803452aef8001e0a5a2c000608005cb0c15f0800c21c25800360e28cc001201fff8000c027b1000180803db50085808036080017f080031d01f2e5003e38edd80082147114002408b59c00180810567002b14800e0811e3d000100806a145614001a0801069042158801808028ed006d58804008000ad07d1d880601ec408005072ae38003cd1ad90002408039950009888016d7253c000608007c900e4f0802c080285d040d188058080b8390019c880ea5b72bc0042080003b080041b07f71100a4436238001808076b7003878802e08318c500053480360431d00006,
  0x800ce50459a880e618000250ebbdc809a20d76801324e33cc001a08000832ad0a0801208969350000d4802a06498800460801d4b00461480c008001d300cda4826c8ac52c000ca9679c0088080000b9b715c80b408148d3000bf48054c18e0400087a40d4002404265c004c08008cb2b172480140805003019acc80103c495c0014b2262c0016093fc0003c08003f508623881d40800067032460810e0801c550104dc81c2080155f02fd00800e0804897001ae4802408000bf05ad348072080076100ef4880100800fe95ac918803008000590a03c8801406cc10001e086b2c3000214803c081b4510006dc801e66f6a002200edd2001e20809a57005dc4805a080827b0002988114080052f01c3408048100910009602126c005a04f09000160442a4001208112a9004980801401ae18000c09107e500004080420801b2307e16c8004080063d4d96dc801e276a0800cc,
  0x740e800ae0a0d4c00240815893000bac80a40862e630000d4807e0852b001bc0800a97ac06b8802a0b002c015c5ababc00160639c000480802e97017310800608001d33371ac803c062514000c081cfd300189c807a3660e000160809e2d002dfc80b40834cc003208d7a1f000068800a080007102d7a480a8202494000808ad1fd00008c80648918f400081264dc02400805117000b6c81b60febd0001c540fd800a21ab1f400380800dc92017f4805a080a60d00331080280809e5f000a808018080281f0532b0800801d740001c0bee480038081685b0012c880602947a802020809eb30003b480aa159680013208128cf000104809a0459d800060803be1000bf4800e08f8533000040801c025f6800420816411000ad48048080a723009e3481347f32dc01263031c0002e080006b080028d044e5d0014022e7c00b80197dc002a,
  0x8001853c7104800e2d7b8000040807e9b00c0488056080dcbd000a0c806a08000ef6799988086083d52b00065c8018032714002e08000b30184e0800602fd54001203a7d0001e12ab0c00264efbd8002208004e107161c803008006a135cea4804802f9c4001e0800fa10a13b88060084b03d0001688012023844002c083356500073c80de080346d007640820208026c900291c83d408bba330000948010081363300024c801e704c2800f8261fb8001208000bf080013725ba35003ac7ce300006440424003009684c000c0807b3b002e44808c11e3dc0010409944001208f66f7000030810408a973f0000388022080abc1001d64800808012b90054c48012055c100054b1f428009c080014b080022300b0f100fa43f2fc002c0807e550082c480423d85e000040801139066c78800c05ce8000560803c290004c481cc08009f502ee3c80021807a8006a08024c5009a8c8006,
  0x8553ab00007881385536980012100001721bde480022536000010a992600014076e2800220222e400aa0922d7d0000208028080485503ce70804e087aa1d0000b48078080059f1cf76480180802405005f7c80720800815002310808c08e538001839cfc800301ef4880030082bc21000c2881626e1fbc057019dc2c003c07ffac00420800a7f00219880348792a000241b24a8000617da5c0032082df59000128805e42954c000c0824f2900012c80140b9014006667aba00034080011b1aed888030023358006c08010f102d0008030bff3a0001e082c5d50000e48090119f4c00020804e2b00074080240805d6d000758802808004190118c880360800f1707647c804e0353a0002608008bf003a348030080045d68f4c480ca0ae06000de080107300105c80800807b71015694847408062ad00256c8246c949f0003a08001a33592ec8090,
  0x147894004e142338000608005d50064d4801e024d50002c08083650001d8804e08004631ba2c4801c08004815ccacc809208016cf012dc08064080075703f6a880d208008dd1c2edc80183c399c001a0800679002e70809a33c2c404ca4379f801d44b58000082b4f87c005001b514005808001cd021ffc801e1a22f00044080d823000158801608d8c40020080006d02af3480520801105005838804a0800821062c0c801826644c00a00979d1700000c80080800611006f2c803c0801d890138bc807808024af0bdfc48004156f3c00300824c3d00057c806c08030d1000a8c802a0803b7b0477188170080022d01277884d809eef800500839131000488803a0803e1d00171c803c08002dd398de4802c080b963000a84800a080efad0024c0800c311598005a0801597011a548026069b98006c082c72b0007d080185b1c2000300800a6f0227c08028080038f3684f080620807087000cbc800a,
  0xe1b1c001408135c50013b48012080003b080016f58bb010054080e4eb0034488004080008308000a7b19391002c24492801aa08da9c066a0801a2107c65080806522b0000a057eac003c5053a4001816a994003e080029507ef08804c0800ef904dd0080780800251008f70803e08027c103e7bc801c08006f1029f7c80147cc874001e57bdb8000c08007130186e08030084b0d1000280802a19b524000a080368f06298880302794f800480800871205158808a3229a40032020cb0008414de68001273396c00520801ecb0007e0801e254844003c063414003c08007cd41286c8074083fc970000c4828e083ec1d0001d084861cc49c004e080049d5b31a88022080742d000954803240aa200046080397d00135c801e89efc8004eb3586c005a07ec48000c08008690c2a908002080829300994c807808001af12e4c4802e0800013080004975de61002008041b70561a08016,
  0x333eac016201a1c0021c04f33800560805827019ec4805412cee40024080130d0011bc80160bd6c0009603f984003005562c004a0fbe60001c61bd9800200800ffb000ea880100803dc90073c88008136838001e08008cb006ebc800641bb10002408001a51324788004080006d08000e367bde1001a0841cd700008c80de08e4b000de61363c000a368e2000e0101020007c0811f59000558806c0800281043ad0800e0800e59182ddc808a0813997000c208028061b900056080790101a314805408013d5001f3c8048039be4004c08005db00576c83fe080467f000cc8824c0801867014780800c0d5428000c0c7cf0005808026810f13e08078050a30003e060524000a04dbe0001a080dbcb00445c80dc3b4804004e3e6cb80086080062b06aeac80107c98b400380804ccd000efc802e0827fcd00096080080800ed521d2108022,
  0x80074b02c598800e080038b16792c801e04bca00024700978005a08101a5000904801c01a184003e06a5d000180865000034080006708000970407b90152634a1400fa087c00007a386684000a0632b8000c0806ddb002ca08038080062309c7d080ba082b2250007dc83000260bc00be0801471000d80803e080044f07bd64809a0801499057a50800c5de9b80002080078b01867c802e080118002008012b30140c8801c0388e0000e057b4401c203a64000605cd080002208055270040bc80200b9430f000004808a032588007608045bb02d8ac804e029fa0007e095c64003208508ab000200803a0fb13c00561574e000109afbc0005019f0600028bc3670008a0461c400a20696a80168080417b000dc881b208189410001dc80460a67b8006807c838001c0805d5b000a5080500802c090041f08046,
  0x800aa90ba06c80ae08017b900d8c081820a18dc042c0407e4001008030d700180c800611737800240cce7000086664600064043818009c080374504392080e60a05ac00180804c33001b8c80160800ed516366880260810df50000ec800408023c901fd94801408021130039f480300800dc94bcf94804e08003e508003fd007841002e080199917715c803050deac000c092c64001a02393800466cbd6c015e89459000de29c4ac0082a1ea1000420800b93022d6480240a4f70300000c802608019b1001618804c0800f4d50ca0080ba080972b0005f480a8d1eb840096ac4b50027c77803801aa17e8fc00260800269017f088030166b8800220c1dac0008080eb5b005644800603cae800060800751004004801003357c008608000fb027280806434ac5801dc08008db00b9008016080703900224480b008045310004548052c2ca9000cc,
  0x82773f00005c80100851079000294812e4cd5d0004c24d7580014d9af9000d808004cd01d5a080cc08000c108001073ebb29002e28cc8c00144e94dc001c2235240008080031300e86c80040800aed94abd48024080478702ae04803034a40c000e0800581080076d0031f1001c080475101aec88026080018500997480640802419001314800e3f6568012a6c90e402f06c3a0c001c08000a30605f480fe944a2001ea080300d059b44802c080029303f6bc806008006170032bc80a60803e0900214880121d1354000608bbc0f000018803608741770001bc805c01d63c003408000e3597624800c6f3534000807e634000a08038470089708080080006d030f70809a0800acf0060e4806e080035f03b9608150935a80003c08012df001ce88004308100005421f5b8009c08004e10bd720807e0801297296db4806808273ef000e0c80be0800047080008b30cd6900061d7dec0002049da80016,
  0x810d2d002058800208012bf0011a48012019820002810f1d000025c05b4002e1913d00042c2a66c00c8080336b000f5c801808007bb52090c800c0a7b84005e0800281080067900739900080800f310029088016080d9eb00332480246eba040084080032904ac948002042218008208002a108003f10070d5001408024bb00c62c80040802351000c24801a383a20008a19081c001e0800089107b30802aa7378c005a080959f00102880b2080135d0367d480ce0a4a4dd000008801008013df003018801a052fe4005a0802f8109b000800c0805437035fd8803008001df7fe1a8806c08004939e7530801093a3b000540800e2f002d18802467de20003c080085f02e5788056089923300010480480806493000404804e048530001e43a7ec006c08002e705aacc806a583998005478aa40044c08004e100a5988018061748003a097cd400660800463004b4880600803ebf0496088056,
  0x800a63026968804c080021d080032b0068a10074080045500443880540fcbb0000a0a863db00000c810e1c6860001a08142870009bc802e383f10000c080064d695d788002028c640040b9ae3402fa46b90000c20802e2d03d4248010c0d8840104081e63d000514806408001a31e16bc8266080048b01124081320877c4b00017c802a0ce698002e14bac4001a080102102973880368afb3c007008012cd01d844804ebc44b00032be564c0004cc11340032080020908005cf00ed41002a0f70ac00460635a0004208006bb149b1480440804c79001274808e4d3898003204d5940018081bf2f0012dc800a05727001460800a81001504803a080dae7001a10802c04a398002893c618001e0803c5b050f1c8026080012501cca080ac066d38011408000470a12e0811c08004430d2a48800c08003fb00d670804608026270571bc80e40f6f0c052ec706e0000c,
  0x1f744c00349e0604024008046a9000924809e080109104dc1880880551e8004e13a30404520887cbb0000b880a00800cc70844f8803c08050e3019cb080180800c9101e9c080a8c9315000020800eb90085548030080095f00b374806c08011fb01282480160800b9b10dbc8800e0805b490014fc80061eef6000361e4da4005836d79400780800251414a2c8014080013926d86c801ec596900012023bf4001c451a7c002c08007cdbd64cc800c030a640018081c4fb0000d4802811c3dc0072080052701bfc0801a03f8fc00fa0abdf80078080303b01b3a883ae080033700882c80b60801b5500206082440801dd707c068800c40ee4000360800bcf2c70e480540800f29026c94802408052eb00069c80320801459008f0080786cf3700006041dbc00060848aff0001b88054081e8ff000b308004032148000e08026ef00a0ac8010080c2cf000f8480240800f252063c48026,
  0x8000c701a410804c089c84d000048805c080009708b6a0801e08002dd0126c480b808053ef01338c802c01eb24001046038c003c37155c00300dee9400ba08a0a35000030803e64468c007808015f700355c80229c12000030080d3fd000720800c3ceb98001e624354003808294970001cc805a01dc18001e2a5a440048024c8c0012086cf730000c8801c08001a508001b1017101002408034a502c988801208007cf10ad84800c0838d73000054818c0804e3d000474801e080099b063b2881fe080249b0468fc81a40801a51000a8c81f208000430ffc0082760800d55037c74805cbd7b440030246e7400041a0514002a080061f029b20803042d1400038080023b0caf70801e080417b00916c80240810e710002b480300806f1700023c805ab99af8003a080033d01629c8014080022379e8fc800c08150e90026b4800c0802a7301850c8018080083300246480220cd4b8003808002dd004d788036,
  0x814d730022248004081b4750018fc808001b04c00300d2e24005e0810a110002a08006080010704ecb48026a09ec800041922400014080011500dfd8802e08ad54f000024801a08002235fe378807609374400260800af359bc30800a24389400544f3cd40224062ec40300081393100010480520a9938000602235c003c0800065080020902b79500180b71a400aa080062b092920801e0801ec1002f8c8046bbd358006c100002badd90081580801b9d006e30801863f0a00042080094300378480240800581165314803a56c820005a0800bb90b90c48068080062f0964348034080025f0066cc80e60801d7d066ae880944d8e0000d80818c7d000090801e195b4c02de08086c30007d881c806f4d800100965b6300001880e008aa0ab000098800a026acc002a080023b007080800e081f109000d7c808a080051500b710801206eb5400760315c0000c201228005c,
  0x5fbc1800100800469027e58802008046e5006658800a03d824002608000717a32e8800c08121cd001720806c109058002406b8400018378fd0001808a242b000020802a080061f31210c8024080015d15c99480360801b6b03390880820a3169b00000c806e080161500ffb8809c0801db300ab4083ae0804459000724838e080c3e9005e6880060800d0f39bae480020800139110008801c12fd80001a1b011c001c081b6470015e4804e235de800180807d09001368801e09bf33d00000c80920800097080040903d92900343efe8000440805e270004d8801e08002f9106c4c800c0790fc004604f188004e041c94003608034810041d0800808038ff00080080240816c990001e8804c0804a390059a0801e080010f43d78480062a64f800ae08069b3006924805008007c31cf474803008ce87f000074806a333c7806320360bc008a080366b009b30811808008830e6400802a087384700018c8044080ff7f00016c8030,
  0x800c5b02ab0481c83b2d3401080b1b4c01b80804eaf0011cc80244281f40024028b64000608001cf08004d50082a100784718f000ca080955f00e694812c314de4005c080594b006f5c801e21c4900006c0e5f4004e39ce38002205b1c4001208008f9a40880805cc1ba18002a0800e7d03d55c806a080018d06e0a080080801ecb06e2f0800c080fe8f000ed880300800eb91a2aa8802e080055d06ffe480500800287080031302709501960800529341250802a0ab87c0002065168004c080002508001910d2f01003263a36c01a208000a308001150790f900c008b1f89000078858e0800cc708e23c80260805d170025d0800408075eb0001f8806e08bafc003608ddb7900002080040851bc90000a88038080220902af88801008036e300cdf880320474c4001c08004630b2f74800808235c700044c80722a7fe8005e082a119000aec80601d8af40014d7d4640006080032b2e2bd8801e02fd14002a,
  0x1dfb8031e082842f0000fc824e479170001c080010f052d28805054d82800361695ec0004080af8b0041f48020080146f2f42d4802203f060003001fbc0002a0806e450011f480600800c5f0770c4815e08031450157708036930ca4004e0338180066080735b00c6a48040080044f0775d480e6080032b064d5080f661b61c00060803ec3009b788048023a9800160301a400c20334b8004858dc98033408000c5021a20806e8957ec001608182150002e8805a080127d01aa9c8030080002b48c2f481b208fb677000020804202d49c001805524c0058080358102336480b40f0c3c00240801e0b006354801827a6ec0050087c43b000034801608004631518308092082140f00044c807c6fea0c004a082411b0009a080de0800a216ab29c80a8a7b1140064080226300318c803c08115250004a4801a0800ffd4a44a0802e080017f509664803608d95cd00004880c6,
  0x6a294003003d2bc00120813c7f00011880640800d0f015810822e080045d00449481b8080015d0a192c8018056c8c001e1b341800a03925080002356264005808007e1056f1c803888573c000a08003df7c38c08006080f8f90001ec8014080009708001cd069855002e1a53b0002a08029750a8f6c809e0802ce3002c608084a5990803be0883a530000b4811608ab011000070800c0806e330134988040243f7800b0080003d8ae91880300800dff0e2e58801608001d3548634802008e579b00005c8030ce0b6c000401b02400bcb0eedc01e62a9c800016080014b080049301386d003208001cd0306b0800a0800b57153eac806e082d5a7000500801c08006ad00a308801e0801105187adc8006080011b08003fb00df81001a080125306926c800a08036af01240880140804c15028af080525fb524004408036f7003d7c80160b46a800d808008bf007248800e0c496c001020238c0038081962d00176c800a,
  0x80152922d2c8803608002416e46e480b6ae5720001e080243d000cdc803a08005c900e4f080024d12e400d808005d5005744800c1c5f14005808095e9000b7c800e0b72980012139274000c1d1ac4003a022cf80060031db8002c2e12300034080157d0f04f8804a14f3cc002411be34002801a63400ba08015d700106880120803ec500204c8048080753d00047480502fee6400340800f1703150c802402f2bc0036080028d089298802a2909c400e6080007f08000b545bfd902089ffeb8002408011d1054060825201cadc00d80803cdf05b2fc800e3bc0b000be08000d3023cdc804a1b9b2000160625d4000e023158000a01c92c008c08262610000f4803640f0000010080166f004e60806208058d30004e4800c080169f000a2480d8080335f03019c801c060984003e08025cd0073a0801808013eb01c0f0803c081ca0b001808801e,
  0x403c600052080207700101480500812dd30002d48010080038b0092dc802008006110a099c801205ab380004083eb0007e0800595080065b0047ad000e529148008e08dccc000e08af4000480800aabd0025080b80e0ac0000e023c2c006a17a8700018080bf7b002820803c098a2fd000018801e08352510000848066080011b046aa0801e08001f302682c801808028d5001a9480260800335048d58803408002833b658080d20803ea1002a3c859c1a87a4001c080007f0243cc80381c61e4004c080038fa3efe4806cc86a84001a080199900b2b880185fc9c8004009097800061f455c00b65fc53000180800e270b0000805a08007e1017f6c805808003470226bc80a20803b9b007d88800808006850bed68804c06dcb0002a87cc24002a0a6b78003e0c0512b000004805453e0b4008803bcc40008024b8c04740807225000844819806a0f4003a,
  0x805deb0146cc80362274b8003c0800b5d0a1fc0803a089151d0000248042080159b106b18803c080db8f001170800e0a799c005809054c00120800053080063d03a1a10042cafa4c000e026e40000ad4dc3c000c0487ec00e6080086903b2b8800a08000a3080013307cbb500c20800c07022cf0824008009e3001f90804e9bcc0c00222ccd30001e25521c001a080f67900076080360800313019114802e080028103a128801e19e4ec00549b2f2c003c0e7dd4001e262680000c62d2880030085416100031880d40800fa710d36080b828a1300138561a8001706ead60004c0800c7705074880060801271008afc800e12dc6000460813f0d000534804a080011502a34080ea080016f080063d00bdad003ac56d18000c080067900d920800c080bf5d000f4880747a72e0003c106e68001c080280d01413081a00e9d10038e085911d00024c81b808008dd002bf48042,
  0x327570001a0fceec002412ac94002e080281f00e8f880c00802417035a1880b008031ed001948803408008bf0f8250803c02041800bc08018e5102d00816e5228fc0126af6538009c081ac1d0000e08010080003b219a80806e081a30f00008c801c080a6b500024c806608004250497a0804802f250000808009ebd80400817208031f70023dc81ac08070c700055c802e0234180032080993b0008cc803c0800cb56bfd9480043565440032080283d000b60800a082283b0013d480480800bb700146480360812d6f001710829c08007e100fbf88058be0938000e08072a301a7f480a00801e490007ec800808011fb11ce1c8010960a7400140805c6f0026a4802873b69c006e084a185000188812c0800f5305801081560234c400520904e0003e9b840c00ea8a70d0000402a048003c1dac30005a0383f4000c836d24003c2a3c0c01aa08000b3cee848828a,
  0x52218001e0814227000da4809c08002e3020034807e08000ad08c7a88036086962f0001bc80ae080b4b5000420804868ca900306096405100000c8314080a59700036480120a07a80040033c18007408548c5000050801206364400220862221000048800887b518001c0800cb500156080c06a4460002c0801d7500c9c88036a16fec00540801345003f6480100614ac005a9cb9a0002a180000b080007f38492500c60800a2101a4c080320f81a4005a0b685f7000008806606b5e4003a080c6a900628880420808dc5003f5482cc1889a4001cd0fe24007a6f50e00084080094d02c52880420801f9901fa8480420800241080045d008091001808020b9026f6080060814a4f0000bc801c0bff340140083f1df000434809c01a65c02080d1874003c08007e100c0cc80783b6724000c0811a73000dd48026024728004208004a30800641006c7d0024060694000a209388000c,
  0x800ed5006498805c05449000a6080003d03e9f4800802924c00040cbb5c0062c26398002a080485b00b26c806a080017f037860808401dda8003c13e2a000080800641002450805a0803c7100b614805a2e49c80036080121d000eb4801c0803847001e3c800808014cb0036d4801017922c004405e364001c0801d210206ac80440d7b9c003608001cf6bab60801008000e9080026510e181006008013f900c240801e061b3c009e08015430047a883302036c80372ab3a4c008403517c00820337c800143910f0001626d15c002408005933b3f94810e09c54000020e404c002a0802777015e18802804cc38001a080011b04f18c800a0e2950000e1833340010081125d00120c802a36f0c0008c4eaac800280800191080035b00955900120804297001a048018080013d07d43c80140809d5b0002b4800a8bfd2800145566600004,
  0x8012bf0281e0801c08a38ad000018804203feac0008080cea5000364801c0805a0d01ea8c817c0800295009efc85042612240012081c987000338800a080570100d4048008080018d089a9480ac0800a850023f480120807b550016f8800c080d4e1000240801216bffc00022f6e180024080247903731080722f83b40046cbc1600074149918027c0804ac3003080800a080195b008bd48006080008902a8a080aa080467f01e9748034080251300711c803008169cf000384803c1c63bc002a081978300091880f608098a700f66c80d208000430924d880660807fcd0014dc803e0802e03000520806a03287400182e8a8c00440803f0d02a8b480580827d4b000d14801ac2e4f000e440be18001c0b35b0001808007270ad40081080800907001ad080200247700096109e7400520800cf770092081e203fd9403460801faf000e708006080004f08001f3380eed000e080ac4f0018588058082e9210007f88048,
  0x8029e3003f7c808a0800f2500c76081920803dcf003bd4800a01b5e80056c1d88403a20619d8016801e1e80004083617f0000608042087b35f000054804a0802ba3000ef880841ed900002e447d5c003c0801d6901368c80025eb3c8001c080009d080011b017d91002a08013d904811480601147a40078140574002408007d30037bc8024080b3ed00120c81101c7d1400520ca6c80026083bf390001dc802e0801c33014a30802a3864cc001e024360006e08000bf08004c701bd3d005a333b50027001fc90022008001a30800259027c31006610000174ea9bc8036080823f00d2d8801e080892700fccc800806152c00060800359083420802208000a308000ef02e80d00840d8354005408081401100811fab0008848016075de00002084d90f00005c800abb92a80008c87e780042080493d00f1e4802e483af8001408005db037d3080580800209008100802ab5794c0146,
  0x701f400444f397c00120807bc7001570800a0802881082fa4803c3d62e4002a08029d50013b08012096f8400481c9ddc004403eb3c022c0805345004c7480a8080082300a46480620840561000118805253edac0008080e9a100080c80160803b53001ae8807408ad5a50000208034080001141f208808a13023c002006ea64004e4d0c1801f80800337080034700a1f900c648b804005403f3440010080023902880c80de0800d037ffc68803008165bf00214880f008273c700052880a81814b800660800a610106bc8072081c703000558803c080b1dd000450802c074f78004616797c0042cf0df8007464e740001601fc14010a080007f08000df1c180100468eac0400200802fc301df24815403573c00a204f488003ccc9bd0009605f4cc00440800dd32c2694801c080098f003d448084080018d080026b01fcd500864ec59000360805209003c748018,
  0x5614380018aad49800ba080247903411c80542134bc015008001c9080085300b815009c48d6a402e4026624002224d7e8000808004690814b8805a080acbd00025c802a080247d07b5b0805ebc69dc0020241f940036794e5800180807de9000ea8805a081059d000814802801d2bc001a081a2510002c08024080618b0147f880a289409401ce29f5280094080011904b5d08002080033709dcb4805e08000c7080013d018d51003c452508000284bb2400640800fad0cc81c801e08038530004b0801202775c000201f47802ac8de3b0004c0801867001338805c1ae12001980800287006a908040383310010e0800b112f67cc80120d5db0001426c6c800280915d8007e0810fb500054c805c032924001c0801613008c3480060800f6701578080920800377207b8c80be5bc7a0002c08065fb0080188058081202b000d08801265f7fc000c,
  0x2a14400024080a6c90014e88024165d500080081816d0000d080060231bc004c16865400cc0374340032ae9170023408101c90002488084080529300a820800408009c71e0e2880e408061c700279081fa080653f0014fc802214c65800060804dd7038f6480200800265006bbc80760804261002d6080060c699c002408021b506de0c805a08000b301cae88098047708004208ea63500004c80d60813a1700286881220804cfd00a4a4804c5e9a0400922089e802ca168d3c00ae080307d0161a880120800e9b006cd4800ccb19f4001608033f1001620800608000673b174480aa0517c0000a08004ff527c04802ac010f80008080003b23aa78800c08208310006108058933780000c07b768003e08207fd00007480406b07b4008639eda000522b34ac006c08011272d0324809e08030cb00327880d60de72c006008ab69500003c8048080011506a74c802a,
  0x4553800fa2a4dc40012356b20006e0805cc9002a64817808645130000548050096260100002c804c185934006e080016108002d700e381009a080a5c100602483bc0800577002b8480d0082b4690002dc802a080091d0023a0800e08017f303d0b4803c560a1c002e022bf0001808268b50000c080060800751006b94805c043b0400c00800cb30cd24c809a112818008608000670236bc806a0802159008da8811408085a3006e40806803dbb00016080040f458094800e1c3ad80088080074524c228803c040ce0006e0bb364001610000bf32d2588044d0ccd0044206d59c0108075b1c000e1dd0a0002a08c009b00008c80360804e8502f66080100804d0501d8808084080004308002830bd139005a081a26f00233480320588200066072694005408164a100087480c02bb75401a208fc3a7000018806008001f7220d28800e0807fc3004444800c08001d301214c800a08004eb0126608030,
  0x93cf0f00003080320800fbb12feec801e0a0d7a5000010804e85dfa4021a175da001a0080151f152ea08054084f85b00005880f408280d3000570802427b59800780801e17000798805408000890d2810800803fb60002a080023bcd5124808208005d514848881280818bcb000ae88054cb5d5000e40a5488005e0883a40006080000d080006d5eec01008c080093533d1c88016080008b0198cc802a3b03b8000609009c002a057c480008083cb51000208800c0923ecb000020803ad2756c00863c3a60001c08018a708e728822437d3e000ac54c9180050321778047a09031b100001c80840db9d4000404eb94001ebab5c8001a9d7f9c002208002bd4ca910805408008f9002118801e7b9d2c000608012b3000e4080069adf1c002613bf08008e080c9df000ec4800c080089f0969cc801a1f208000242f7878000a06588c0056,
  0x80027704e51480226dd778006008023ef004a58811a08016e10ee1c4802aadd9c00038080081540eeb0800a465dbc00021099d800c60802831064bd480281ec474006e293180004c1bbb9800128767ec0078433bfc0080081a9c00d21a79d0008a083fdff0004ac802208120a900112880ce08011a500ad6c800a0a4a780098080130d29ce588018081690f000308800aba9084004a080293f000fe0801008000c1964e008054080017b1cb5e8804808002410800443019399003008031db003858801423fe400052085491700030c808401f6d4001e080614b0008588002080b76d000d6480408a6e7c006002550c01800568d40006db121802a80800277008a588046080038b1229ac80e601d2a0002202a57c007208866801203a6a8800080375980006084dc89000074808a0800a6f34a5e8803a701a840068049984003a,
  0x800b5d5359f0801808004ff160880802a080251900202480c63378a0001e0631fc006608009ef3f5ff881320278e401a40800829c3fb2c8172080e84b00043880300f95e8001808142db002718803e08268ab000a94813c081f12d0000b48110cbce6c01360807cdb00b59880ba4f655400187406f4004e0800035075eb8800e10427c009001c3dc004c8c11a4004a08008e1110f90800a313b3c0002af66a8006408003550390308002080343701bdac80ac080755f00321c80620812079003490802a08e234007c08012310495cc81280940c4017a080637d01c3c081f20800a750019b481921e79e8006c08002dd70b7a080d608225770006b4801408071d1001bc4803608000a7080037301b2e100106904800024b5add8001e0cd17c00440824b9f0005a4807004347c00660819d9b0000a8807e95d3840002a1eca8004ed0a8fc001608003f113380080da,
  0x8001c91979fc803c16f64c008a0800607002eb8800c0d18a000241568180040026418004e2271e40002080077949c1d8800a0800bf500ab0c80200804a45029254800606f8d8019c2c1360003208035ef07fcdc807011a6e4011608001256a7dd081243822d800260809f73000d6c804e442280000a2cd1d4001e0bbe90005a08001c90a779c801e0bf040002002810000169b583c002c10abcc023e130e000288a203f0004408086cf002a38805e08014a1028f7480089384c4002a080dee300696880420801f97069fa4802801dc3400e0a65ee4017e093394b00001880381770c8008e081b5510004d4807e01f8f0001403b188002a08001ebd4533c801808240550000bc80181d0e1c00347d5d3400080717ac0016080008902ffd080180800b2d0dd88080260822387000c8c802e080119b0c08888014,
  0x58b3c00ba08140350016f8806e08008e100643c8016236790000c080ce990030d8805423fd900002080071f06b56c809608115d900014080520dc9a4000602a51000ccbd40f8001e0804f81000d2c80ce0ffca000ae08004632f5a748462080280d001a808028a84230004e164d5400a808000e508001014d5b85003008117ef000114802a080c8db0002d0804822d700005008006a101b320801e230a4c008a08002b30405108036088abb100001c805e4a05c8002a08001fd015e64802a086f7370000c08012072894000c082ce4500032480300882fc005c0af84400300800061080033702e66d001c0800fa3194f3480482f952c00ea080c6dd002070800808050a1011e6080fc080041b12ae38803a02a8c400020c48500006aec7fc000c659684004e0809b2f0014f081de07104c03900800035080019904e96d0072080094d00d530804e08004550b07b480b6080ddcb000a588012,
  0x807051001280802802e170001e8f89ec0054081474f00348c801e08001a346f1708014028e08001e0800925003314804605772000a808000ad08000d302139101e84800002b86192c048080008302c6f080d02f9910003608a8c40020080057700461c800a080a98b001cb08018024060000c6476e8002c109f70005e0373ec002c080024b2258b48010156c3c005408310df0007d4800808070ff002a1c805a084cb4d00005080be2d1284001e08002ab17f68880020bad43b00000480280800d4f0179f4807e01c4e8000c0800095030cf0802c644648005807de6800620805e13002a94804e042988013007e9a8011008008ef69a238819805c67800c6178234030a694f68000c09c720003c13ce7800080800a75037478806628cef40030475cb4005a08013430045e8804008257f500019880300800d1f07d5c880320350fc0004,
  0x8007eb051c548012084e93b0000f08018080634101e180804408000d302c48880520803e1101e264800e106a9800363465c4002a09a5f80058080080f01f758802604856c012c080002f08001e705bb95015c080139f02f764801806dfe4001004d64c0002080051701b8c880701f9998000c08001af06db60804e025e3c0272daaaa003a808006d3195b30805808254cf000060800c0c28c8001e3d874400540807b5f00036c800608000b51526588032081714d0000ac800a080139307842080440806d2b000b4880161505c400900802d7100123c800e12e8300070134c1000301eb3d00008080024b10c8e0817208003732cd7ec8002023f68006461a8b0001208003fd02612480a80800445220ee481220a0e4ab000008822c082c3cf00012080560808c9f00e02480180803f8b05734c8012080052900cd60802808003c7051150808c0808153000e08800c080013d09fbe08030784f400060,
  0x80bb97000210803e0801d5301a054801803a22c01b4034cec01b20659f8001c0802327001500800655956c001810aab4007e181a580020029d8800120800257008fec8024294cdc008a083670f0003c8805204cb8403a23d6860010e3125340026084ca350000588012080900d00058c8012023bd0002802e9e001da08018710110c481920223c800081312b8000c076a60002208008dd0053dc803261fe880078019978002403cec00012080f44b0001fc8078029fbc000c0c30c27000004800a0800059030f00804208003f10800443005335006e18baa0007008145c7000fc080560801b3700707c801620bbd800505f27d802447281c000c6080010d564ef484fa0800b7b01b740800a0800347437f948048035454000608083e90004b0801e080070900d944803e08864df00006880060822cc1000f448040162d5c003c,
  0x800a632c67a080300800199429c80803c50e448002257324c005a08d7b0002c080a6f10012688028080098fca5858800c0819ff70004b0804e08211490009fc800e0804bdd0035f88030159c58003c72f740000a5bae14002608010c1102260802409e668005e0800ffb14322c8078092833900000c812e0802b55046cd0801c0546a8000c080005906edc0802a0800a3d001ac4809c1a40240086081ab804200800c950510288106080012596ca44801208008ef001c6880020b5e640046b54208002a9d11fc001a0800a61075020800c0883125000028802a245aac000c08e89400c6687a10008872fa80000c0809319002148807a019b64007e7cf258009a09783c00ba75ec10000e0803cf100049480761c1ad800120803feb01ab2c80d8081328f0000e484380808acd000a2c800e080015d0106488046099aa4001a596b78007c,
  0x806d5d00fb28805408059bd000b70800870f580003408146f50004c8803c0800dab00fa2080bc0971a8005208035d502408480300807aa1001e3c800c37590c002a080028308008270088f9002c0801951037a60803608010030af1b4800608dbff7000058808408002ef00fe6080160800a930362c481b61dd37803d23f99fc00fc08000a30a28dc8002080125f01a1988006031094000c1f430c00480800a49016f4c80160803995020ef880a81540f8000c1a6be00068376af000360807c070014bc800a080032908005ab0051f100020800335004c3c8006080286105870080840805f09001c18800c084f753000260800603c514002a07258000c6080836500508c80ae08018a70822888018028da8002e1bb67c009c08078dd000d5c80a2080068314f01080260805ced00035c803c08015c1176164817e0800527441f90810408012fd005fa8803402dc60013e08001997e1824824e639f58008e0800cbb0d49ac8026,
  0x8010fd01b46c80168c9100003208025d90ab9dc800a0800fd9017ef8801808006234c73e8802631ac9c0046080085f017580802608009ef009394801e26a2c800580804297000468800c315ab0001e05c274002c08023270007cc817208cfc61000048800e0801b6500649c80a2080058f39816880120a26140064080032b01ee34808c0800e75004fdc82169e8aa802106c9d2800e419aec001800800a13cc124080fc08015833277b880401a6568003608005cb053acc800608014b7006ed080180801d351b6360801208002cf080074b00a1f500b4080543b000e4c800e2efad8007e033374001635a27000080801ec700dfc080180a30d000103d077000a20800e950ae6fc802a0bfa48003c21b9a001160a90dc04f80801c55005abc800604b758001e97223c001608053f3001710804e0800335371784804e080022d01201880480800e2f02aeb880900344580018,
  0x80040f01b698800c891aa0012a080036d0140dc8018080024b29b8e48008055234000c0801b5900194c807e0843beb0000c8801c408d80002a193764000c1c5ef4001a0bfe600004054468000603cc8400c0080410901a07c801409f7d9d000014809a251790000e080c8e3001384803608002a1016e08804e0802f51001d74804601fa400200080630d000ec085b204eebc00820a8e580032080040904ce1480160800ce5002f28800c0ae870001a09327400124dbac800220800a21138aa48024120a14000e0801fff0117d0801608003a1a97514802c080189d02d734807c0800071c98dfc801a080564d00b480800c08022b70828e8807019fc3800920c5866f00000480480cefa400220634b001e6080166d13347c804a08007cf002dd080400800841d45bf0802ccd9cd802267a6e14038a0933d5d0000188038080085d001b288028080004908002a51620790086,
  0x41f8c0016037c5000380831c91000740800c53dc98002208010af077a0c80260622b80048432ec8001c1e65d000267db39c00340804c930032f481641017dc005204f470000803cca0000c080242903ad1880402b4fe80008876db8000c080092500cb60810c13b37800060800745006cb48458314fd4000ccbf90c004c0800bcf0094bc80361541700326300c7c0060080475d00272c80220860b7d000060800c08000a728fa2880260f47b400100849141000204800608000b508001bb0773d10054080ca370015d8801a08020ab0032b48016952a2800140800ac1068ea080ac12e2080024080001d08002ab0954c100200801b310f1c0080a6080010701cf2c80381a045c009a080042d00b970805c080160f0d275880480802e970a4b58808208013af031a04825a09094d500001081502054900322080947b00048c8006093a20003c0800c31013bd88098,
  0x13299800460802f750005f480080800a675eb8fc8028080480b0123cc801e096f00000c0804393000eb8801e0494640014089f55300002c807608008ad0091c880c26cf874001008000c108280c8068191ecc02fe2f48880102189fcc012e0810283000578839a07ce6c001a0a82e0000408008516129d8801a0804d1b0056ec802808010694da5ac80240ba27c0032048ef80046082258b000264801a1cb9e8003408000fb0eeb00806c0801813003048805c01c8d00070080aa47006d5080260800dff026914804e2d57f8000c092b185000010801604664400b4080045d03f84c802605725002fa1f4e34006a080002914d408c03e080affd0029148012790bf800ee0803139069e64815604e0c0026a0804c55023dcc807a080002508000430a881900900816ba90000b88024080179500a1908028080025f00e4c08012080064119c6ec80021e5ac8001c033d200002,
  0x8088d3012c0480c0081731b0001e48010b8716c002c0813f25000d0480220803afd003e28801480ef400004080008b124038801e216a14004413bf6400180927bc002e2f07d80020,
]

theorem S0 : RSFrame.seg 52065050000000 52065050997782 0x410400000110500114000114100000414410014410104104410441150114511554515515555515555455555555545555454555555555555555555555555555554555554555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065049991808 0x0 D0 8587 = true := by decide +kernel

theorem F : RSFrame.finOK 52065050000000 52065051000000 52065050997782 0x410400000110500114000114100000414410014410104104410441150114511554515515555515555455555555545555454555555555555555555555555555554555554555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065050 * 1000000 ≤ n → n < 52065051 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065050000000 52065049991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065050 <= b) (hhi : b < 52065051) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065050 52065051 RSData.cov b hb hlo hhi
