-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065253
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:44:08.770714+00:00
-- url     : https://prove2.me/submissions/b6b581f4-23fd-4359-8b46-7823cbc573fa

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065253. Every even n in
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
  0x853400012081fe3b0001fc80180be26f30000048046080033504bea0803e07175c00b40805551000494809c6bbf840028c759fc0012078ab0000c19d958000e0806f6100275c80283c40a400321a8d780018ac26e8003c06c4400070080003bb77320802608c915b00001c800a03ae00003c0800ed5097b78801a868f0c004008002330800445020005028208000a703453084820d141c0256080016f4511a08024117af800740802e0d000670800a084e2b30002f4806208004a3097408808a080012502074c801c080e0050027548036058e6000420800df306fef48024076644002c0804b59001c9c80104251fc0026081fc1f000850807e080594b02ed548004080136d018b4c8002084fbb50000b880300801d6300b8288030081520b00327880300615e800fc08014b700361080300800d8106cdf0806010000891a485080180817c03002a208022080130d00c3248044080002b5b86dc960e,
  0x15c63800a00d8d38002c08046b1004a9085581b7fc0018c0807ba1004a48800c3c1bd0002208021b304e48c804e08006833238b0803e0800fd910c1fc80401a59d400022a00d00058cceb800042832074001404109c00100801c8b005d84800e21c5a8004608021fb018ffc80262011c0012a9795b400b408001d30cf15c819e08a0be300001883f0081a6d7000378807a1b5dd4009a080028701a3408098080015100c2b0801c08001cd1b6fd88036080337900a04480b67547800024080b6ed003cc8800a08018eb0209f4802c081a3cb0000bc805e022b30000e0814f1500067480844df14c0042026f4801380830e830003f88124080611b000f90800e080135d00592c8084082b6db000244807210000493435588004303d20002a0801bd90008ac800c08107510002f480060802bfd001968804a083421d0000d4804e35abd80520080018d00a8a880a80811aaf0009d88014,
  0xa2cfbb00000c80c00801e0700210c80b408004bd00d23c801e0800d850054d8802a080b7ef00072c800804f54c007c080fb930006fc80785d6534000603750000148b8f0800a802058800c00254180336206bac00060827db10003508010083958d00021080180ec940000c08632fb00007880309434e800246a818000560cdeec001c0837655000054816a067318043c679b30006e0800df3088c1c8036080341300f53880727adb3c007e08060cd01b8f88004c889e0004203279c00a20800133080016f112d59004a080048100326c801008009e31313348012627d80003e0e1a3c001608005275e885880e4080986f000c30803c1a7138008c080032b0abb8080042b6578006e0d98c400040836bab00006c80380801ca50011fc80420ee660003c039ff8002a080599f0002ec807e0822e31000358803c2061200010080089b0108c081dc,
  0x80016f021fe08012081daa3001474806008003375d007c803609289cb000010801e01e31400c615b558002208002a101ad0c819a5aed70024408022f701336881d6082df7100020c804002958c002c2118ec007808005cf0076e480289618cc001a85067000163f834c002c0835b250006dc801c101a0c005c0d2efc0060080591701381c803a080030100b0888006387dec00420803215043b4880260f493c001e080dd170065f08046081d7010000fc80e090ff9401e00e9a44032a08096fd006a70802a0805c2f00313c806a0a2198002c08013f32843b080120809a4b0002fc800a117fa8000c07a2200072080101f002acc80241b4ddc003209ffd001fe080046901792c801c08011f50279cc80120803d2102c8f8806c0800f470f5520801a04939c019e080160900617080700829da30000f08032086fcb90001cc800a0801b91164928802c0c42400022,
  0x1ac534001ed676f8014201ce5400260804db3001108800494df1001c205aad4000823999c003c080358f01671480ba078350009aae1fec000808002d70b884480fccacfe400280803173002b8c816401d854002e1968000012199b2400c80817401001cc4800c229ed400580a1a6c0050080006d08000e30820ad00be0475f8003c08008e1008cd08008081eb150006e0807c0808617002b08803208006170106048004543eac015e022e4001781e1a7001d6080ce7d0002cc80d80d4ef4004e0801ab9000a588066080098f001b94800a0741a8003208000590a4d948082246b7000189b7ae000560801bbf01a4dc81ea135f60015c3792d800ae080096b002244802a79fb480008080076d0118a8801e0f9d7c008208006170191e8804e0563c400a80800f29002afc80020211880004198d5000c8,
  0x8001f3067cbc806608279f5000ca880e60fe95c000c098f5c004ea932880036080570102412480421054280004a671c000260d04a40070080e18900609c80720800959002610803e0800bcfa1935c803c5d686c00160817cad000db0805c0b387802625bbe64031e0382f8000608104ad00327c83840801e2b12ca5c8002148840006c0800c0b099cb8800c080211300dbb080480801543005cc0802e0a85dc0014084441f000184800a2a2748002408026b301f0208014080386f008f788030080a1ed00648880246f4a900034080033d20b8188008174f98002a3fd70c00460800af11f2b888020039d1800580800067032898806208026dd006b5c80186dbdf40082262590005c08001fd98b6b880820ac59c002604e028004c08016a92ed430806826d02000b20805e69000c6c8120034e3c006802c444001c8b0ac401b8,
  0x8014e700223480182c8f0c0046081133b000540803c5ce7b8000e080563301193c8034080028139eeec8014172edc00420800a6f01dd58801665535c00b608000b30eea0084200961400366080047f003a0c80340800b0300e9f4801408022f70297f48076492708000e24295c003008000d301706c8016080020907e5d08006080cc2b00297c80f0080007f05715c800e080959f0022b8808808001fd077ad8804e0801f3918d074800e1265000058027c900068514b80001c08000e5027c7880141e9320003a0822c210001a480180800a1f6f6ffc801405dacc00180807fc3000c8c812605a68800640252900038036da00172082d8d50004bc846a0e1548016e7c573c001008008593d23cc80780801c3301881c815e080645d0008c080481a3570006a2a38f400547e2b8c000208003730b6c90804c081def3000258800808018f5092f4880400800aed09fb588042,
  0x80052f011250811c080d82f0001a88114080040732d730809a0800f6b4994ac80660378300006080013901a9dc802a08009258660108024080060dc057a8805ca721f0001c0812eed0002e8800c08023ef03cd20806208014cb0040048010148464005408008155e8a8c803809702400b40816403001a3c822c080037101020c806c08079f300f09c800e080597b026bd0801c121a88009e4b331c00ca09da58001231de44001e0803a270221e8801a08083410001c48028080e6150029ac802c5728dc004018dc2c0050c19c94048008003f5d07ef480100843ae10000b4801e080f7430006908098120c80004608000d30a674c8024080541100110480201be57c001c080472300363c802008b2e4d00008c804616cd5800fc04233001160324ec0022080001308002a116b00100541a8ea8015008005db067248801a081b9f700033480520800071049fe0804808006170074108060019d70004a,
  0x60f7400ca08001cfcbe5308090080002508001858622f1004404958800600fca88000a0acd63700000c805c080059300c56c8048081a6050008ec806c01abe4000408c43c00080800f4d05bd1480640800d03002bbc80f00803bd70275ac806ca5173401220800f7f01ec0881ea08002bd0e8224800c69a614001e080067f0030f080140800bcf005158804e0801c130cb7dc81b623daa000a2cf286c0280080e9a10025bc80621753a80004119fd0002408004fd017da88006081341d003d148060081f90900047480a8082a3a900096c8036b20c800048137850001a27ea5c00280564b4001e08009ad034170807a092de83000034801e080509f035300805a082536100046c800c080b48b0001fc803a080b10700084081ec036d3800bc25dcf0021c0349a8004c080bbf7000660806e07e91c034e0aacc800127179d4001201a360003408018550066788024,
  0x1785b4002496c924001eb4b0d000208b1b90002a0800503008e348042494b880034080006708000957e1ad100e01000059062ef081662f679c003c080722500381c82e20803a2b0606a88084081d0ff001b6083a4019bf8002408027e30c2290800a45e64c00140800af30e6c6c801608000df37cf38806e5b4f740066080378d00be4080040800829113538804aca2464003a09795000664103f40038080a4570018f4807e1a9698002e0803b110047f484a608045f70007d0800487de78000801c7f8001608dd2c003265244800041269600078080064d2a717080380801613064940800a39d5fc00d80800d3d02d65480500800047080011b0fa7e500b208017ff00265883562eea1c001603d1a0002612894400580800d690034bc818e0806c190098188022080e33b003aa48056080035f00965880420bbaa4007e080008b08000c726c93900521e38340218,
  0x803c1703f9c080ba080064d070b0c804808028f70006b4803248be88001208005512806cc80300800f5b07864c80520800d010aacd0800e08049ab000304801c0668ac005a080019900bcb880080845f59000208806c08006797e52408064185298004a033d84002a081a5f7001b508012080c28f000b9c802e080158f0081f08036081169f00057c80080805a670042f480300836a5d0007648004080033d0c891c8002080c7630047a8807e083b4010000dc802a084ae801c2080800b00e0bc80120800a97005870800a021d2c000c10000251b5a24804225fb0000549cfac800c8040e2801b008000610530a8855e0800bc300176c801608000e508001e70421810014c06458009a0261b4005a0802e250006f080240802f270006188036080071f2068d4800803fdc4002e0801e070035d080480800089466a40801e0a035c00b603866801020801b7307376c800a080009d08001c903ed0100121e8b1400480583a4000c,
  0x8014e7039b908022a8f57c002a289188001203ab0c0006057d68005002322802dc086dd000340d6db8000c080acf1000210803c01a358001a080a553004dbc80ca0800185021f908002080132d001f4c800a0633d8001843b1f80036080c7bd0064a4802a02e0080018080b62f000138803c080191b0015c080321ce734005a08296770000988070080012500e17882e202667c02b441010400ae08002e707acc080540a558a700000880240809509008ef0801e08084f1009f94809009fd2400a60800f25006c188018080007f05dee8808c0802a5f001160806a08000c57e669c817a2b6548004408066610007d080181edc600004080f38f000d68801e09833e300000c80360803091002430802a08011a5000f84801e080008908000a701f621002609cf1c0012085c5ab00005080180801471094580801e0859d11000044805e028a5800b60804d8d0076ac807c0762840672,
  0x800551003048801208026050f582c801a06ce90001e100004f107434800a080170f086160800e080094901513c800408000a765c7fc803c0b29d4001a080363b001d90802808075b90006c080200800b6f05ff00800c080062f176e2880a2080933b000944801c308664003ec28a900042081af650002bc803008008dd23687c80840265340046080a4ef000708804a080042509ffbc806cafc23401ce17f45000e4234dd80106080099b0c9b348518080091db9860480ca08017f3057378801205f10c0006024af8004e0801387123f3c801e08b4809000090800808016a9000dc080820898ebb00003c800208705b9000058801086629800420278340038080b3030006a48018c5bbac00120804ed7000650800608023dd021524800a0804c33001fb080f6083aa83000174808c0cd3b402101a1fec00122089d801da248324040e0833d13000478801608005fb23a0e480060800101043da08008,
  0x800db7003cf080360800a93049314839808005570093a4804034d964004811c5ec008a029490010477691803cc051d1000220800df3054fb4800e080023b1da85080660806b23003b9c8028080013903b7cc802a07e120002a0802b8d0007d48006427980001808004eb198450802c049858000c187d6000340b7ac8002a08328310000cc80240425f4000c11649c00200806ae10083ec802408002e700701c801c080346302856c801a0800137022ff0802e080024b29886c802a0811179002fa0800c080111509aff8806008011d11c76b8800c15099000120800425006414805008006bb013d6c801608000e309f0c0806c08001cd1cb948807a080425b04852c8024c38434005e08082fd0003f0821014d57001fe03492c05820800191366a50800c064cc800560548fc0006a78d8000245264a80082080bd5900021c804a0bdd600042080036d0062d4800a,
  0x2d31b4003008006830119d4804e037b4000a80c8e30002a080ce21000794802a56acc80010046f680032080004709217480ca08017a5001950808c0800bcb004b28808a2dbd34002a10a9f0001e95da6c006608002b3008198802a487604004e9d79d80010080116900361880680826b670001e880ba0c75c3d000004818c0801c090010e4809014ba5c008e080075702c880801e08095810001a4800c0c8e8c000c01c374005a01e8a00054080220300490880a42ab63000840811f4b003928815a0800985002c4c83b6208ca8011a08021c1003e74801e080044f0480c88016c0969c005617e300003a10d004002a354eb8001e0803be103dfa480260a35100024210bf80040080033b0487988036119ed40012453828000e081e8650006948018076fcc0082472038001e0802c410298bc80aa49b5180034,
  0x8000df089400803801d5d00022080045d08005bf00504d002a080028115f498c038045718001e6e14b4007801c444017a994108023e0868ea300005482362a568000182b3e7000160b652c000604dc88002c0809ef9000f40815c0816ae300030883183289e8000a0800233460f44800e0801e950037e8800608000df080011901099d001008000a718b7e480ae08000e508001610125a100427daec40018080364d031944804e0801cf300eeb080060800f4f2a04bc807405a8a400b46ac6ac01080800dab608e548046080300d016908802c0809ba7000380800a080667d0005f4807a0800115020d6880400801669184f38808c080015d0637a080180af13000581800007080000dbdd801030c03982801ce0804115058e24800205d8c800c4d82ac0003008060bb02406080240277c8007e057864003c08000a32c9b7482940800a970b8074807a01dd88002a39c94c000a0809caf0065a08032,
  0x9cacd400320801b2303f638806602b7d4002a0802c93000568809aab078c001ad9b67000a0d799100006080004f08000ad1c677d004e0803173043368803813f6880078082692f000508801c08010af0e90d0808c0802b3f008848811e08001af018d14802413f494005008356210007cc805e08286d5000198831ac6a03c000a0800a8500bb50849808012b5006480809c0800bcf0baa98806c08002dd878e50809c080016101b4f8800c01c020000852bd100052117984000209fddaf000008800c030f10003a0354b4000208008150229b8800608002f91510948078633d6400520800a7f00f4f880060802c570018848048154adc004a33f93800243014c0004008014e30c03c08018049e90002c0807079002138806408bb900002080015b01415c8018080763f00c22c800c021764001202d580000c080544900f028801603804c00020800509013228801c,
  0x805345000408803c0d28d0001a07839400100e3ebc003c0800a99001efc8012080387103a0e080020c928c003a0804f6d03ca9880487e1758004ea02e94005a12ae78002008004eb003c0880a018cf7800240802ea3007080823008000f1014aa0823e080686301edbc80180818841000114800e08029a10410188016146fc4004e08028ed00057080fc08002ef0425e8800685a55c00681250bc005401ca44006605dc28006c09052030000108010080291100e4f080560800b510064b481c0080e3ff000aa48020027d9400c6080607900d9e880780800b571962088004a67220003e0366940042080013908002e701efa1004e0522d40006080024b059708806a24d86c000c0ccf6c00020803bd10031488036080332b0041e4803402b2b4006e08001f3024bf885aa02450400120822f49000420806883425000100800d3f02edd08024844ea80006,
  0xe3ce804e608003d10f0c2480a4098ec7b00001c80100a7f34002a0844e000620ee30c000c080183b0020448072bfa3e0002e08004ff6ae6cc802a055ef00030024db00014080044f007a08801e080064100242c81727ab45800320c6ebc000a0800151152bb0806c0800e570013f8806608002e709e73c800c0805fd500039c80140483f400062ed5a0002401c4c800b22cc7240020076004003c029a44003c01da5c0028aa30f4008a0860019000120801452a728002a1193d40312136b4000780d7ff001360800011112164803e08000c11a0f7882b81b8998009abe6d1c000807a224004e08fb78007003f228007a0800d6902887c8006046088001608165b500189c801808005d52a5ab4802c5edc140082080005304458080560802d4d003fdc804c08000fb1d642480e455b5640036,
  0x80152900263081ec0802a970015b8807c0807f3100a4a0800608013ff024c84804e0804937000f48801e548d2400840e61cc00440c080c00160b0f40007a0800755003d9480700685d4000608157490001e0800e05f234025608f5ccf000018811a8391e400260857f91000038800c080031d007900803c082e5010000b88040957bb8001e08c2740060080044500bcdc802c7e139c000c080f8cb0005b480e88cbfec004208004b11ad6488042051e0405b20803e1d059460803c080042d004ae8801a096f35d00001c80040800d4f0256bc8032062df8002408004191861008034083457700016880260ed4640006080365303a64080100824a3d000960801208034910042fc804a02f128001c24aef000f2081c17b00100c809c075b2c007e08038cf00a178800608001eb080035b02fe05001e08006653c55f080b808071150008a080082ce2d0006491357801100800dab11fe5880a0,
  0x805539033570813a08070bb000f94818c0850755000124819e082702f000d5880d20a514c013812cb2c00d208001cf041870802a080114500280480160873abd00009080302e2d50001414b708002e083db5900024c80ae6f97b0002615fe3c00160803c6500832880060800949002acc8020189c64007c2f7bac00060803635009768802c080ba530044f0803a080049d02a2f480480986a3300000c807e0690f0037e08002770b823c810a0800251080026b00f50101ae080cb5300236480f008144770000b4803e02a2c802380800371020c88803608001eb041814800e0682d0005408064010012f88058080be25000348800208060850035bc8066230018002208001e700a89c8056562cb80036cbd1cc00540811ddd00064c802a0802fdb004b10807c1a65380024097410031a080153d001ebc8090080083300275c806c9aa81c001c08007c90569ac80423ae61800720801525003294828a,
  0x8002a508002e70087350378022834006a02c1a800a29902640036080227504051882cc0e7220009608018a70009ec8124082d2a700024c8006030420003605a8f40014acfedc0058044cdc00b408016a9014eec802a080758900156080060800a610015b480380800853013a8c807e080309506f60880341f5b4000120802e5b01a61c80020f2b18000c080134300718080640801645003cd8804a26e76c00be08002d713fc08811a083e81f0000b480e002d94401f202e750008408006cd009518803c08005f3038e9082e00800f7f09e43081523e981c000608001851d8960807e058804007008091f10001d480120eb3200054bc4d080062080075719916c8012048e90001698000400120800139aeab0080840800907077d1880844d2cb0001208029bf0036b480087141ac0048d9df240016080800b00ae00803c054c78018e08011a100e824817e,
  0x76c8000c81fb1d006ae08009430c4184813c0800a990725f4801a08727800ae7c2b240006078680002e0800565080067f0049d5000c24ccfc003c07dde4007e9ca3c800563559ac0006080038f024d60800408000492a6c4880120301bc000808001b7d1f3e480a02da35c000e0801d890029a8804e0b7245b00000480a67be5200018080009d08004cf021ab100140800cf706003880285266f8006c08001370104a081089af5f004dc08004eb0112488040080c029003eb88002790cf4001e08001df10223880040801c45002d908050991a500054314b7803167e8fdc00120800043080026b2586190002080b9a70002248006019df8008e08003d1005154806608001754fbe40805c0828e19000238801e024fc40076775fe0003816465000040801039005868800808008cb0086d88012311e84001e05f67800160802ecd00594c810408000b5445a0c80cc,
  0x2adc0007209674c001c080009d080017f02a1d5005a0c747002a60915fc00740302bc010008001b7080036d00a80d03500214dc011a4f4318001808001eb00cf3880420a2b23b000014801631414800600801fa5000a9880b4694f2000381e6dd00004087a2a9000138804a254a74004224d930005e080282100329480e4054894013a0816c030015c88022055374005c0801ab904c0f48022080914f009fa8807e7a781c0252bfe1e8004e080398b00045c8026080107b2bedf0826a0801369002534831872b21c009a16b37800260aa254000a03c498005c4c66400024090d9cb0000288016082e6cf00006c800c08dbf4000602dca8002a0802bf901cf8c80480819c5b000a5c801e0800709004b18804408002231d4f808046080189b009aa4803e070d380024080194909bf5080eaacb5a4000a080017f667788806808009eb0097d8807c,
  0x1f67400b042accc00e2a00fb000a4130f78014e4a97e4012804681c00460809deb002af080d47a5af800e807cff8002404ad9000060a0704002c080aea700040c800a080ae710013c8800e66c994003401995c00140948c400c60804219001c0080103fa320002a0800095080010f6b385d00020806e89000a88800c0801fe1004af0800aa6116c002c0803f91023ad48064361e5400ba08005d503bb6881341ad46005760800c5b00f17c813e49b2f8024008001fd08002c500a1c900100801d75002c88803608001c90800779008c050038061f6c00520804723002178804408000bf08007090223310028080051760ae008014080986b00b5b880180800989d36858804006dcf80038698038001c051a8000602610c000420862a190000548030cb5e3c002407a934000c080006d12b7cc800c08004e100a1648030085cfc500003c802a27cd500038,
  0x875af7000024834808000e501445480ec08001a502df3480060800a570e3a08c0168d9d14005009cfb9d00001c800c086aea30001948010080e357006aa4808c080a0210003d480284f62e4006e01c75000160800f2937d88c800203c04000289a9d70005a080690100026480149b50040024949774005a08000ef08001613475d9003c08000c72ed060806c530a280040021fa800bc08015432b903080dc080028301a2988072080001f073b9c80b4901fa4047008000fb021cdc814e0801ab10ad1f080060fd58400141983f400dc080f93700317480540813edd00018c806e08019a3046360801008015c501fa40800eaaa7dc007808d58d700001c80a60218b8001437ab40000a03da0400262e83a0002211df24001a0804283033d48800c716470004808003f5481cc0802801fa100024182ef8005008010030086c880421065ac008aa97cb0038e,
  0x65f428002801c098000e40d1f4001e08000b305e720803c0a3f92d00000880180c9208007c033e400008025c1000960800a7f002fbc80a808085f900235c80c008227b900044c808a08118a300052080647f3638001a082ebdd00023c8504127814002e08002cf08004d50066c100060808edb00477c806e08083ed0012988198080092b00668881326d288c000411406c002a082c3cf00016880180803367007d588012028854001401ce7c00e201ff080032080815901189480240806a0700047c8082080074f00418880422e0554005408038e3002eec804a0a262a7000008802208005ab006b6480060801993000cd8804808000d305da98800c02acc0002a0f0c0c003608004c701ae80800c0809b27001c98806eb54f14012a0801b25003d0881ec08003050050a0801209e226100000c80321ebca8002205d6fc000802092c000cb20dd400940800119129954824c,
  0x373a60008216e89404be081d1e3000ce0801c086a933000078802c0801517006df080780668e0004e953054000a0d3230000808003a100abe0802802b6b000da6fd1a4002e0800175036780800674c12400120800d8723c97080060a5400500000c801206132000203c412000107bb4c0000e080262701c6348022462360000c09319800480820eb50002288030080db4300016880183b6868008a1e282c001a0411a004c00fb8200006081436900030c802a080114513fe00803c080004308000a312c409001208014b11f34348062080f89f001960816008001c9014be083660800ae50d3eb480020800cf107bcb0804c08019490010c8807403ded000242d5438002a080c119001cf4804e08037f1003b3880160803b450605ac800c0800acf0251c48014084d4a100010c807205a1d8003603a4cc000cb3b09c0022080094d39c84080180814500044,
  0x8000a708002950ea49500240c65bc002e0801ad500408080e615c11c005808263e10000fc818c087a1f100006c847608113db005000808e99e8ec0020080464500a6c480183b7104001e08009a9347f0880e8080062f07c8a880a80b40a8015808001a5075488801c34bed0000e743f4400782da844002e080003d185f88803c0a3c500014080030562f368801e1800007c22c3480340839bbd00014480089a665400284afa2400de01a358003c653190006e33996401b6d3f97801d8d3396800b40800e3b026a308426080092300408c8090080642b00060c806e08026050029c8800c08017e900ded0801e08000650bdbb4803402c994001208082330003488036080dc270027fc8032080bd59001b28804008016b5006318802c32d140001c0800329058098802c587710002858a3a00074064bb8003053b988003c080481d039320810808000e902617082b8,
  0x61eb5800501709f802580800287321bf8805a0800e21006c34800a0800061080011ba5d981003c0350e8001208001750269dc801e38d828004208005090917dc826608092e700774880dc02da2000060804e3d001e24802c0805bb100055c80900816c7b0008cc802a63ea58004602697c001446051c007603da2800124dd12c008a049ad002904ab030005e0b2ddc00140800e4b00331c800a08003f5006d98804a28235c005248ba6000800802be7003820808408000ad0800125028679003a08001a31288d4812e5fa7b804240800d3f0b508080a40b138800cc08014e30013a0801208444370001cc808e028b6000120832f630007bc80120800161058ff880660804ded03c21c8066080041900c7808012022d1c006804210c002e0800185bd0150816a0800dbd04e98c80e21d7cd800368d0e04005c188a14002e0801357013c68804e0801e7116a6dc802c,
  0x2eaf4002a0d5ea00002080151f00c4ac804c080ade7001fa4804408016330078d4805a08013eb0023988024080013708006a1014d810024083108001608001cf1ac75480a80808ef700bc3480362c6610003c0817ffb0000a88014080040708006650066b100ee02aa7402d80d262c00520837261000480807e08055a900114c8048080026b08640c804e0800841003bb88060062418001a6c019c0090080025f015604805e02cef800680804633004138807808013430d661883a00813d51002418803c0801acf0e4390800e08019db018c4c80400800cfb0fd22480141fdffc001008005ad00482480440800dd518f25c80a0085bfb50000e480081285cc009428e06c001406e5f4004c08001a300bf94802c13f2c4001e6f77480010085aa310001c880320c38ec008808009718275bc806c08021dd138bdc805008000a31adf1c800cd4191c003c6ceb8400ea8939080216080059318b6e48052,
  0x6ab6400240436e4002808002f931af64807e15e820026408012531ab18880bc1d2ea00004080058f011208803202401c002808001f30a2d748062080205f00fee0800a08001f70719c4801e0815e350016508030b586f002fc08007c32ab0f8800608055e700ee84800408005990065ac80683e987c00a2080003d06be9080460810da700056480140801b5908ffd4817e08002c500a9e0812e38d644015c080962f000fac81a408002e700c60481600b56ec000e6a49a800540801e7100b440802e02421c000c086cf1300012c800c080402b004a7c802a0b5f2000802551a0003c081f80d000218802e0868e9f000084802c0ce954001e01cf18008208325c700006c803e01d79800d216ab6c004291285000ac5ddfc8015222441c00400801d75000cb4808a08001bb050f40823c2ad5f801a201e00c0260086196f00017c8012020e600016,
  0x1cf8f800a83e972800465fb23c001a080010fd3bbd88034125bb0001208000f13f9a8c80500803be1000544811a0806fbf00020882080800829037fc88012831ccc0006080037100427880080801c810167c880de086fa6700004c800a08000470b7af88012aada44014608001cd06e738819629904c009208201790000c8807202d69401cc6348840006101a30008408019a90420a8806c0802c35013dd0808608033070004b4802211a90000cc0806a930085388014895b400006082dd49000094832e081131700184880300842afd0001688068484b68002813f2a8003805c698003c0d0390001c08000c108002770364390002080ca5b007f94801206aaf0000a081304b000c9c80b608a890000a080755f000474815608016db115a70820408003015d655880180819c1f0006d8803008006d301a478832c0833e5d00016080340801229055c38802c08ce6b1000020800c418b38008a,
  0x81258d000d20808c080001308001bb121809093a1166ac000808009e308d98c800c7e3fbc0012080144d0059d8805e65646c00088282fc0024080146b30a90480240e6e1c000610aea000221a3f94000617d45000180800281059b20803608045a301bc6c804a08312410009a080300807027000500800a080a91b000c6c800e1d4a10007c08028d9002808806808012370027e8800a08076c3000a5c8060080297500579c800c88da240002080139d074a28801208002230e6a8c805208005cf002bb0808a0800c770ae6b48068c0131c01125a6a98013a0a2764005a080ae4f009020802a0d5a1c004c0800611105144802c08063e90019c4804077759401148b8cb4005408000a70ca1f481740806521000294840a1b023000120800ce3001ea4801208049b5003188800405ed400044d65518002e08061b50006b4807e6796e0000e1e94e4004008000ef1124c4803e,
  0x8da9bf0000748052080007108000e90566b9008c082195f0001c0807c080018d02a3d8801e8692d4004a084cd5300035880a60234e40066036060003c0803b7b00e80880967a8794004e0800f6709bb2080182d5a9002f40800ae700d7b881ee0878fd300016c800a08004eb226128800822fb28004e080052f3c7e94801e080013308004cf029cf1003602b16c0012081977500032080720848d15000034808a080165500c8f881b608db019000014817208000610800161038ec9001408027770061d0800c0821ca10005f8803c030460004c080cd9f0009a8801a08017951bb6a4805808001b174193c800c0800b23005d6c80067fb4800018d3ca1000680807b17001480800a5dc7740066223da000c8a750d000180800a7f0909e0805a080116f02e484801e087d34b000070807c1f2a68001e0800c2f018abc802c0802443000e6c801e069098003408003a905f7c080560800b8d003a0c800a08005cb08e80080cc6dfa280024,
  0x269a8001c058fe0005008004fd00484081360a8054041003552402aa1f6da0000c0d0608002a036f84000808004cf52e79c80120800db7017fc080700800f7f01fe608006175a94000c0800e2700120c801e0804283002d00808aa7dd8c002008024bb00418c8028080022d06b544803c059b14006e272b58001c020eb000a40fd53800a002de28000808059bd000c0880720804fa500101c8024080021d01005480ea0805a1701ddb8859a0310ac004c026f9400180e5bfc00425e3ed8007e0808f83001a7c80e00663f400ea081be1b001718805e51a3d400320a57ca7000008803a113d84006208081b30140308078a358200060080e3ff0036a0800608259ff000064800a080eb85000f00805a16b5ac005c542f6c001c08519770000b4802a3efad8005a08003d79f6c2482000b5c3c0046348b880026,
  0x28b8000640800427135d3880500803c4f00a838800ccea400003c080cbd70002f880405df468001208003c706ff3c80660807fb500b80880440805b6700043081f6084a8d30000fc803c54db24001a03fd18024c080093500aee0800a080112d00b58c8110030854001801e07c000a0e44980074092900008a08002c5b857ac80226aae3800240803307000a20805693f0140006036f88001676d4cc001e0800fe9001d4080980800137033df08022080175d0098c480b66000e0029203d2e4009027c12c00240803a1f00609c8018080014b012ce480385844c4016007641c03c21a659000060806c59002b5480060800ddb001e5880228b9adc001808017c90042e4801a0aaf900004080002f11b6088026080fe4d00229c80fc080098f00ae7c80f0080ba61000cdc8060080031d04ca14801683b5a800b40618f000549063a80038,
  0x8001a308002090294fd00180806571000e1c8042718ea8001e08207fd00072c801408043a90009048022080e4a900036080740800de50326f8809623a64c006408002b301488c807801c80c000e0b25aa7000008804008001f3668bf88080b55d88000458c6500030086a0e7000210807408004cd024c08833a024fb40224081f6ab000a6c808a08001f73b2478803605afac00220803847003078802a01b1d404280ca57400580806f9b000534803803ea5c000a1f96b00036271a94000c080038f13e3248038232454000c08026d501ea5480060801f75000ba8807edb7dbc007608000bf19f71080480803fe900ad40802c1dc07800240973ff500002080d60803bc300de24801e083248500004880200801bbf0060b8806c08027a70006a0806408001012812f880a208001fd080021d06b79d04b288baf000340418c8000808024fb00cf2880640800c5b008c108008081c8df0000a080160804a0f0083dc801a,
  0x20f600018080a4ef000c108040628c50007a69979c000404d1cc001e0817ed90002b880480804d6500b47880260800acf07780c800a08585c70002888020080468103e37880940808483009c6081940801741003ba8801c08005e700f780801208095cf008b14800c0801d8900ae24808c1282fc00840a3e3401ea031e300224433258000425f20000600800049080014b049d410036080025112498c8044089b03b00002c8058a869fc003c08000fb080062b01647d002a09262050000308116c2764401180800f670abedc80448fbabc0022807f48000602949c00380820f0b0005d4806403ae0c005013f4b4007802b0dc006a080005904920081440205c8006e2f7124006a04af880050088eaa7000028801e08549bf00010480f008006fb00d78c8264042c64018c08096fb0005e4809a091b757000048805a020e5c000805134c005a222b800022,
  0x859c680054080023301c0e0802c0816b1d00033881d2ab03fc00863959d80034091b0210000308006080091d1b768c801808125ad0001ec807e08000355cbf98801412223000460807f4b000a148002080006b069040800608022f7007cfc801e081707b000508802e0804ce7022914809c0800d81009eac804a067f30003a080a18700219c806208554b9000208802a080029301f2c480a6081424b000af880ae08000df08005ab01796500742eb32c035e08003ad7eb328820c080a05b000e208018089e7010000b080460804b0d0037ec801a1b889000820938f400ea0800b2d08edb8814008361d500008880ca080172704509c80480811327001c4480083678c400180800ce30c9b9c8006081e007000b18805e080020b32acfc80120fb2f8000c0806db1000bd08062080540d000e5480340504b400a801e14401b60444a8011a0800af1070584816a0802ddf0182c08006080031d08159c82820c0f5000240f9ed80024,
  0x8030b9004cc880121f6ac400320329c0002811cdf0002a06f96c00389b2cc40016080005904ae80800608001fd00b8a480067fccc800aa55aa4c004c086a30d00021c8012065448001a0800fd3000f94807615bad800262fc5c400b4080151f13abb480040992e6900000c802c083f3cb00004c804801f25c00660801145002f98803a02d12c008408012af00177c80f8085930f0002bc816c0800e0900ae3c8042100e00004e080881900033c81b8080526100034c82b608c248f00004880f8080067f0195c8809a08134290029ac809c080378d03e9f480322da078000a08026290006cc802608061c70003f880d6044fdc008a65fb0800263c758c002e08002f5006000800843ba30004e32515400160805f6501f758809608003e504d6c48002080060d24e01880300802b7b00801880c0089aa7b00003883e48a3130039a08000ad08000bf1e08f5001e0496e0000c,
  0x802af1085020803203370c003a080033500b26880322194b4004208000ef02ba60801888a4d00010a00d10001a0805c390172dc812a080007f080010105ff5901040e47c0001e0b669c004208f000045608202ff00097c8328080dd390002dc80a80804429005604801e38c4a8002a21467400440807fed0002448046146310008a080028d040b2480020afe88000c08003350a07608016080008b08002ef1128fd00261a3bd8002808004fd250b1880140a61ca1000010801c7810680030038c5800baae1f74001826714400ae0800be1001e18800c0cb1c0000e03aeec002e080158f00f85880141871e0004e0800de7012a64803a08030c7003390804a1035d40082080004908001c1095fe9009c080097102634080c808006d9189bb080280801813001c20807a08016db041ac480340840b40054081ad59001f7486e01c0c6c004008004251d40cc802608030850898f08004,
  0x800977a368a881fe08037f30008ac81c415c4ac01ae970038003808e4d80024080624b0006208058121f50000808001990c85a080480a115000ac08003a9358e4880fe59adc4025e080003d0a9fc080400801709147840801a0804bf1017bb4801c080135701667480260449f800581bf228005c0805347003520801e08000bfa6bdb4803a0821b9b0003f0800204a72c000a080305b00c28880ae1e4d7c001aa3f3180070024ee80044081fc490004608022080eb810061148062080469d004f28802e038a3c0096080065b0044108024b22a0800360807027000da4802c8d6fd400420452c0004679479c004a2b05a001ea107ab4041a080064d13a38882ba0347240054751924000408003e508003f1005f4d0002022d3000469af52400d208001b705c1c0804808031ed03bbb0801447d1a8002e0322a4005608057e50062808010,
  0x80011b08003fb01451500480808b5d00ce34801408004eb051dac81a20808eeb0032a0800c080269f00ff488006080013d015d2c80140345d40060c1f7a400101e34bc000e08018d10065c88040538398037a08001990444c4803c18788c00d8080222500880c80461a70300006104154004808230d50000e48026237968022008054370003a8810408002c5021b8080820db56400ce028d200082089e2c00bc080c103006cbc80100800a8507b72c8050582a4c00c4080892d0004ec80980bc6c95000004805a4fbba8010c08005770c17a0802a02cf34000c08009ef02bbfc810208057890072908240080faab001530809208015d700736c800608011fb069a00801c08062d5001a5880f20801307043b5c80d608000fba86888803808021c7005528825c0801b9d01e030801806de6000500b69c0003608028f70024d480c00802ea309ea8c811ecbd888004a772184009a0800b1b0017d0800c,
  0x8098c900196c807c0802239000bac8024b9b6ec0074080047f00c8ec800402f94c00541ed6bc002a0803127001140803603291c000c2cb01400020831e8f0000588070080019108003c70177d9000808016d90b36f8801008083a7002ef88078080088310990881c40801169011990805a080248500328c812018391c007e08002ab0286c080460d2d140012039ff0005a20e92c0006080040f01a79080660811f3900279c806c0595d400aa030a880082c4f9d40006082d60d0006a88012941dcc001e08134ef0005888056080050b00a634803608056b10010108016080268f00302484b00c8cdc000e080a6d50075288024080033702c5a08010040740002c37f9e8009a0238bc003609799330000188024197700005401b7f800060804bdf002b8c80380df5bc004009822c00420836d9d00004880ea0803341011574805617a02800d80803ec3006fb88046,
  0x23c9a80028114d98004208421e500003c8018985e9c001a08003d70815608048085abb700017086e808002dd1fb6c0803008000e5080022310c1a1001e080f8b300525c803804d44400603d7264003c08005812b4ddc801613197000200369b00046043344004a02f45000ca08000b508c58c8062052ec8008e23df840014080166d0a92a4800cca2d9c000a0800b03002b68800208009ad1bcdcc801c0803761000ccc808008005775ee3f480700802fed09b57481f20857971000168801405ed8000d00730200038080052703751080641bc8b8010408008db087020810c2b83a8001a080386f00560c83529f4590003c08004cd058f388006080008b11a984801e0803e33004110805008000df080017f018f710030080e72f007190804e8dc8a4000c53e4740102080080501d8a880522b95b4000c027a44008002b744008a08001c1139b38805a08470dd00006484a4,
  0x77e20008608022090f02a4812604377805e208770402400c628c0004081778900054c803008019310027fc80662fb7d00054223fc800060802c81001fec801a08001f71267b8801c2f3d300018080a2310001808030080002f80dea0803e03e2e400061124a80016081883b0007bc80180816b1f0019ec8012553878000c02e200003601df64002a01f2c00062401ee4002e083e083000060804e0838bf700020480600913d01000024802a080258100177080200802fc30005b0800a1be6dc002608004e10d18308040080728f007f50802c01b3e80232a6a61c02600390a4015054ffac013e080f3af00015880f6081bd51000bb4819608089db002ca080140ad7e8005e0259d4000c0801db300120c8030087fa3b000024800c08000b30dcadc803203978800d0085fe13000048803c3caad00048080c1790001e080320804291008e6c8072,
  0x241538001204810c0082ca57b000120896c4005a02cc8800e0023be803a808229c90000f8832a0269b400880ac0d4003001d2bc0002050a8000460664bc0050080296f078b9c801c08000591eb6c4806602d39000300802c9f0032d081500869431000090808408285c1000078800802a8680006080082703af64801c0835821000084806e200cf8009408009d9002fd0800203b744001205f2a800180a8d28001008001670237a8813a08f93a700004483880800ae505829c831a0800841004ac081200800089050c80802a5e8e0c0052080010f0145f8803608466330000fc800608005fb12a9b08044617528006a0800acf030114800203a1b000222e10f4001808029d700249c801a1a609800280807b4f000318803cbdef400024052f0800782ceae800080801f510a38888004440fd0003807ef800070,
  0x800493003f108004081d7fd000678811404476000140805a9d011b288046080767300c1748006028aa0014c04d76800dc080017f08004bd027db1011a08033d300057c83800800853052d8c80dc08005090149c4801808005033c42e4808008178d500203c803a0801c4506aa40802c0800869002618806c08176710001f0806603dc4c0054082444002436dec4002208004c7003a50800e0b9988900000480967c0dc8000c06ffb000ba0b1274000c08008e9016d84802a08018490014308028431580000e080b0e900ae5c80cc06a0c400dc3f5f7c009e2a5b48009408002dd008e5080360809fa3002e8c80d2d9a460002002b960001e2d119c015cc54f7400660f002000d2082a5f9000bd4819008000bf02f46c8054025944005c080006708000a70274350036881590004608015bb008bd4800819c61c00be7de7e8003c02a7800012947ba40002,
  0x238af40056080015b0a4678805a1ad75400285e770c0098065c3c01ea0808a35000cf08026080a26b0073dc801e081f04b0001188096031fc4002a0804ccd020c48811802f71802b401cb70030a0800d87019194800608002773a2d50801a080141b001e4c804606ed300050c55bb000040812adb003528800608033a10610d48006080005906a77080140800905005078807206ec540006080a29100a89880404787e8006c08000a30269a08008080018d0dcff0803a0800dff003bdc80b60806b390005f0803008007db020a70808e0801aab0804e4803282d4d0002208028f70031a4801a08041e7001ec8804608004eb0321cc807208001c10646f880180800bcf14d3a8808c54da60000a081390d000fcc865608001c1080042701fea100ca1f9dc4001a08001c904b1288042080618b01153480c60809f6d002848808a0c074c001c0800d13001c4480142042440016177ac80002080508300244c802a,
  0x80136700d53c8002083dd3f000320804e21bfbc00221a910004340804115011228803c0800e9b0023e08010080136d000c00804a03232c000408a131b000024802602a5f8009008023b10009b8801c080143300edc0803213aedc00060800fbb008510801008006f7019a70801201e41400660805eaf017940800808020b9000770803a080028108002ab02c6dd004859c4840050081b48700052480ee080121f0020d080de080464500953480020800a970082d0805a066c6400240802bf904fcf480480810f7900169c802a1d75b000120c5d27d000004805aac6378011a4723b401b61091f8045408000b310c110803608025d900528c8018082580700078c8042364650000e22a584001008009890065dc807203a530000e08013450acb948100080ecad0013d48068ba4274001c1c53cc004808019cf00302480020802e07002db8807e3c3e6c00663d07f00006080036d080039700694d0010,
  0x273708003e134fcc007208001e7080023303ce19005217a5ac000e01b538004c080006713fdd0803209afc401d41f74d400062961580006080178d136ce4801201ebd8002e0801ad70008f4806c08008330028748012151cb0006c257fb80090080b91b0049c8806c03dc200026099dc4024aa3ac40009c0810651000438808615e4bc022c08035510218f4800803584c014e8aaf68000c096420003808014e7048cb08004080017504bd68806c0801faf141d508012080033b67a28c805408581a50000fc80740803fbf03361c8022b9ea28000808005cb7d1f0880a6080004f14c21480ba0746e800b01d526800120be144000a080068504287080360835c9300015c80c808489f100005c801c13a22c000210edd8006a031e24005c0801d7d0245a48370d734e4000c080181d11490c807e08008c30c9c7880ea03dd040060,
  0x80228501039480460808e7f0009c08008029c900012081e2e3001144801608000fb080015d2d3ba100960808be100063c80e609bec7d0000088196b6940c00240805e27000e1c80740804193001a54805a08138c70004888034080033d004890803c08003cb004fc880063622a40018086e4f7000024806e08116ab0039e0806408244bd000768805a080023b080064900bf950380242efc025c08001250800577016dc500660800035077220803008025ab003000800c08001cfbef60880140800287005a40803c161738000601c9e4003c0804a7d00033480160809b9f002808800202606c001c55f68c0032080358d001268804e2a2aec002231e19800d808000e3074748808c15bd5000b43645e801300802063008f5881040805873027580801e3818740028080028d1a94b480062acb28000875173800520804d5900998480d408002c5013f84802407678401d2080035b013c20839e5b591400160676c80078,
  0x808d4100262880180800a7501de68805a080d51f0008948030053ebc00024ae1f000fc0802eb101ef08813208011830043948028080124701458c802c05a6c4003a304b18000c08010931814a08074b2a458001652782c0030062304000e08000950fa3d0801008003f500ba90808a0882ea3000024803c0822cc100062480420800265080037701f92100361673c401be58f298019e080193300727c805e415f80002408004c10464b8802aae036c018e02295801360800773056724809801cda400041472dc005a0800259080031d0140d100600802ddf07dcd08020080051176ed30801c7065480066080006d048b4c80027f68f800cc04ceb0017e08190cf0003fc800249baf00046081a9f9000e64802424800400924cd07801c808001cd08003a100abb90130080356f002658804a029b84011408002770077bc80121e6218003a0801231008f348066118878003e,
  0x800a8b732360801e08306e90000cc800828c58c001c8fa00c00660800acfac6410801408030a302ecb8801008027c50437b8801e080018d02dabc804208026f5001db8802408000b5057a8080ea0bc3dc01dc08005bf244bf480f4081b14f0000e4803c0800cfb13a1248056b9d1d802924b1f740032049ba000160800f4d0104dc801413d65c005294d0e8000c044490004408a34b300003881541ca82000560803ebf00363480fa087b9970001808156425e8c005c0800a3901ff6c80c0187a6c009c08c5c6b0000148118465474003c0b3de4016a0360f80034080002b5545808014099de800360810e7f0003dc800cbc52640012080036d258ad0800408041f90042a8801404598002f408dff8000c08092bf001180802a08e756900001c800a0803e110162788048a0b0a80024080055d0cbac080840818b57000948817c08009353ca0c0822210b4ac0082,
  0x80e14f006bc08010407ca000180800de738607080500c4f300034082d34f00016880660802b9701869c805a081a23d0001088098265828000a082d9670002dc800e08005579b5ef8804c211cb000380809d0100370080400800d2b13698080180802ba5018e108002199a24003a0800f95080a788006080d8250008c4800e0800713084fb0800c080013378a3e8805a080d1ff00053c807c0800059668f94801a028528000c5304a000460800e57008e8c8006231408000e081bc7100118480420acf34d0000088040091cea50000488026b94a9c0018080019108002f9035a4d00a8082e64b00046c80120800fa3011be8812602c62400e40804aef02798c819211ec40021c1b0568001c8ff3700014122d68003c1d37700070080551b014a90803c0800a9908b7888018081189d0000d8800c0852f0003008017b31d59b0801808000e90103808042a112ac0056022130004c081548b00160880cc,
  0x80004708000495f881900c6080004366513c803e080673f010360800c115e08000c0806983013b10801e0bddcbf000004801008058bd0088a4808c16662400cc538094001018cfcc00200802e0300ac84801c2500bc002a0806c9b0022088012c3920400cc0804d2f001044804e0800233033c6080920c0f2cb00000481c808018a7027c1c83780826cbd000074805a081073f0004a880340826c2900006080ae08d01630000248090c4b714000808004c14b78dc80a80c688400348fb8e400840800db7007e24809e0d635801ce09691c003a0a0de80036bac27c0036382290003e0ed7c400b2031ad0002408000a701ce18803203745c004c08000250b589c801806792c0024080004f311244802a080291100b280801a57a414002429d694001c21b43c0008090574070208001992f17d88028368868006008002a108002f500e62900d208000e318aefc8062,
  0x404a0004ac866b40048088b4f500004c801e05504000060800233049f3480520e16f000e40807825001d8880d40807ea70012a0809c026068006a5a8ae4003c1c425c00320803ba7004468801806476800280800ab5003888808c3494e001cc0801a51002088837a025bbc00fc08001c901f144816208070c700225880580800139029118806c01aa9000180800e090116a08006080184d02b1c4801e0803b390148988008080094f01103880f60830d4300014c804e08509f90001c0802808011a5001d70802a06f6cc00320803d1f01325880820803c11000f8480182e9374001a0804fcf0030b0809c32e85800b2028cec009808004cd005e9c85bc080383300069c8036083fa0002685a674000c08b654000a080250703ac6880122677bc00302f2d04002a080c8ef007170802ac398ac00c8080028d182474806c080079d01b1848048080014b080036d011e9d00ee,
  0x47f7c0001e0b4bf40078080187703636c803003051c007208027d1003090801e027cfc001e4cfc080006d2278400d4081d9f5000f148118080031d0610bc805c0806c2b00034480065b2650003c080061f01ec98806010b928010e0800805315964812c10ec340510080035900b20c800c0421040078a010b400060800b4700143080400801f39000b108006347544006006c0e4008a080832d006030806e0801ee30031348016b0d79800360863ffd0001ec802408077b9002b1480180805da901850480cc0824b690000fc8038080485504100c800a0801e8f0176288018132f780006080021d3b6ebc801e08017e9001b9080980808fd5002e4082b601a91c000808005ad020e34806408007c3006bdc80020c29a8000a9e8a1c00121e9fc000060800f25115764804808022090050dc802a01ad90010a03a424007c1c90a4020a08004c7082ad08108,
  0x80040f03829480d20476b0004e0805107013c54800a08000710dbd80806208043250018d4803408246770000b4800e080e327001718802e7449240012115998003ed7a62c005808101ff00338480064b5b80005008000ef04de60801c0803a4b00094880080acb98000a0801c19009024801247cb2000325dcf7400060800b15218e1082400802405001db0805a01fb9403349303b4012c16191c00f81407d402bc6c97bc0056043b580010083372b000078800e081467b0004cc80060800ffb253fa08076075444001806d3a4003c32ca0c004808282050001d4801452c774002208001750a3dd0801e080ddcf00312c807808f85c003222a780005e0354fc002608210a10001b880660802e5700754c803c6e99a4004eb1bf4805dc2b2460005808000a70260108042b153ac001897d4e4003808039ef00398c80a6,
  0x96ab40036080762100081880040ce580002a08005650aec54800248506800b40801583029ec0803a0800a3d00666c8062080089b002078805a080817f00f0ec81ba6679200186080007f0d89b4804e290f58000208002a508002dd042465005408003fb05e23480040802593006f24809208533ad0002e080400d1760001408077cf00be48800a5540f4009801ff7c00d22c3210032808003770ed90080cea28e6c0040c18c6c0060080003b03c9e480086352e400420802cb707f69080060b1854005a0388700078086d2000300890a93000080803a081598f0007bc80180808dc50107c480080801e0b001bdc803a080008308002570f8a49008620d92c0018c3b99c006a080015d080035b01cb7900c805d41802da081b13d0003e4806c115944001e08004550b6d90801e080363b0008c4801a08010a30321808046080690d019a7c80200460b400e80800d69145a348462080b6a50037208026,
  0x810601000b788058030bb8009e080481301f054810c0803701000fe4801e080109301d1488098269b480048080166d016298801217e2c4000c0356bc006c08006df0066bc807208bdeb7000070864e08012af001fac80166d819800545a7140005a1faa3c000879faec004c080033d0130148024065724000812a9c4006c0800ae5009a24806c080044304714c800408150fd00033c802a081c0010003008026085e42d000124803a0800c832817c0801e08006c521cc6c805c08032e90058dc81e601a380002808016af012a50800c0800d03003b88800c0800115c59d008062081abff00008c802201dd78000e0800493014084800408017271f66ec804e080017f033d3880da080729b000494804c453d5c00060810d2d0014a08012080421900fa5c802a01e8e8000c08089ef003150801208004190800805003e1d00b4080040f1014548276080166f0016f8837208000a7030f3c801e080134301d5f88032080151f00128c8030,
  0xa072d40032c43990004c0802f7d00331880485a12a800b40800b9300d560801222f95c002a08009430684a8807a08880010000bc809a08091030003008066080d033000384809e080a52b000688807c4b360000f80800185a44f7080ee24bb14000c070404023408001f7042a448242032cf0011e0aa5aa100000c81408a5384000408001b1083454806008006fd004d7c800208028bd03ab88803699a20400727bf80800420800833128b04802e08082cf00034880180800b65044658805608002690351c4802a06ee1800061c8de400109af38c00360804ccd00045080f008efbb500003080c8081635b0004c0802a03fee4001e0af4b0018a080083f00231c84880800e8f00329c803a0810c790007388002082df0b00019c806c0838557000554801e08000130c16008058095f1000480800b47009fc080080800acf00181080704a3910001231392c00b488f194000e,
  0x28cc0c000c08001996e4ca4802a08006f156800080b45018f800a61153d40216080002f15a020800601c11c00249b532c004407627c000601d7f80006080021d02d84480781546ac001808108b3001b04809608030cb01336080a0054de0005c0955acb00002880ae08002831faffc808808024b501b42c80d20800713007788806808002bd08004bd013a1903a87265c8000403e8b0038010f090002207c47c004e080009d080015102a271002a0876edd00009c80600800257006b1c801e080014b0f7f80804a08016af1d0b24805408010f30e803c80160808eaf000258803276186c001c08005fb00444c8006082cce3000750801802cf4000420822a270002ac80563e5fd000280800c91011940801209729c001ea964a0001a08099e5000c5c8018920f8c008215ea48006e08027530039c48024252bd4000608001e712284880040801c550048c080180802e33001ad0807e,
  0x80d46900892880500802089006ef8802ea2b13c008c4989bc00060800e59024cf8804c080017f43b840800c08000fb01c60880480840e91000378801e0802947010044801e5b9ce000562199a4020208023a70124b08428374e60016801d89001e620c39c00ba028190000a0801003000e4c8014080a24d0006a480167ba6c800120800e5d003174804e27a60800e0207008004c098190003825a4a00006080016f080024b035535001608da03b000018800238a13c00580769140042081c637000ab08032023eac004c04a10c003808017400d021b28c00d814528400240804fbb005c9480d4080238f004a1482e008002810097d48270d85dcc001e0b85180096080025f3a350c8062080061700a028803c033a40000a08054e900074481c40808675003b3c8016080221b0097f88024b833500032143cb4001c080a69900c1a48014,
  0x9688ec00247bbb440026080fe9f0004f080d208002e701a59c8696080004f0800611043901007e033d94003a9f8bb00012cbff34000e2f2430004c08001a30e2d88801208047e103a62c802a08000a303cb40805a08b693500003c800e01ccd0005a0800409060f8c80100801e8f02ac248012080013900dba8807808000b50a38a880cc0805cbd020f1080080800df3001ea0800c1a48a800e40800107611c00808e087684000c549dec012608013ed123780804aa482d4007827f70c01ae12fba000622e81dc0016081ac4700099080500803acd02b81084e408021e901ad7881220890fc0078026e7c005a95caa000460801b8300e07c80180800eb900359480140556c4001e01f1c00024091259d0000388022080be250016d48014080adf300b3e4802a0800685284a38808a2273d4002e04f8780036045144000603eb50004e0880ea9000024801e,
  0x9345400340806e7500207c804827fdec000808029a10024ec80840803d7b00e1c4800408002ef01095c805025997c0088080093502d0248102393d500440080001711e27080a82aea8002e879567000341bc198002c43e6500010084af57000030803c080064d004968806c080030509dc8080ba3c1674000608058ab012f0080442c3ed8002e08002ab0e93c4802a081ee95001068802a0856cbf000054801a30a7c0002e44f784007ed7011800180801feb100188802403ca500068274ee0001c0801069001548801a08001df00d3e4803c0bfd6400100800e9b2a1cbc800e9f4780000a0801051007704801a0800d2b09093880be04e57c00180801b23041f948042030a08001428cde00010080064705c9408014080062355caa8800a0803653000924804ed6618800b407f9800002741c4c001817c594003a0edac800ba,
  0x3f8a000da31fb44010ec97f30002a04195c005430281c002805cb740006dc0ba8004a26bdec0034d2f3fc000e02c62000120801e711627948046041d900020080a28b0083b08012032b1c003008bc4a1000014800408000f101c71c806c01af3400564402600232081736b0001a4823036734c001c361a7c00182f8c2c00200800827009b6c8064080c0110001d4808c01b25c006a01dc40007209a89c001a609b180016080306700162c8006081673f002d9080c81812a0005e0800d1f0055d4803e0f5c38001208d62c0066080025f0129288646080127d04a754800802edfc003c0b72a4011e1e5c8800da08012710032fc8030029a2c005416c9c4004e0801391066550801c0370c800c6cf91ec0018257874000c0d9efc000e0800025771e68c066,
  0x801f0f015a5c802a0800e7d0013388048256d8800380286e800340801d4b060cc08012080023300a824800e08005e7021880806402b0f800120812c4900030c87ee08010b110f8888078078cf80022080a4590001d4804e08016970c9a08800c081e0490001b0806e237754004203dc7000040805297002d48801218201c00300801d990043bc800808002ab03663480240803eb903287c80a0081240900455480a4082115700158c8010080062f23b0d480740670ac002a080041b02c618804c0800a212ca21080560800fef0517dc803a09f4b0000c080823100f8b8809e01f13c013e091be001fe0814e870010cc801603e4d805c409205a50000308050080ef1b0001708048080010f0571c0802874abd0009008019330016b0806808320f30002008052b4cc240030475854001a0319d800040800065080011b193bc100b45332380032080b5ff00041c800401b9fc000212ca480064,
  0x16c02400220807cdb0006a880560800335346bc480280801f75000a1482a008038050005ac82fa080d82b001cf8801a08035bf0130c480180804577000eb4801292f840001c031f38002603b60c001e080006d2ae00080601e8e4000220801da700fb1c805601e97000580800049032220800802cbf0012c08075eb010d3880300a92f801140201d000941488a8010e080635f000aec80b63e8400001c084ff2700004880120800277032c1c801208004ff2c8680800c0800883001ba880620800e2f11e714804002d8640170179fe401b6036fb804b6372b2c001879619c0010084de49000084801e08004490049e08078080b443003330804430b9f800d208199f300030480240b61bc00060807295000250809a08211b700066c800c01c2b4004e08b90800561e2ca4004034b384006808008db007f04804c5be804002a080015d08002ef056d610012,
  0x8004c1325944801a08001a5080022301152900d208002950ad294803a08001d3012ba080420886c1b0000248038034054000608007b501b760800a08000f10800593012265003e02ef10002e04d0dc0002276cd0005408304870001a88076034f5c002602e9f000820800727b8842c80a20813643000228802a11eac4007e095538003c080152b005dc08036589a4c006c0802363070e3c8012658038007208004ff026724816201e3f0010802676000b0080024b021ec0835e0f549c0096080e7e9000708800801e81800240800527008b00804005fe80000e5f2e94006408013d53d5a5c80e60801d630712908042774d9400720846f6f000088801c0593d0000802e2a000a00800f6b00b2e0808c3819380046080109d03a37480de08000fb061080800e1e3cbc0012573d40001608016f900381c805a080068314dc6081e8080cdc10050b080700814c1100027081fa,
  0x80affd00ad48828c08004bd015000800c080098f776d7880a81c56180006080669b000a44801e0802db504d8b0801a0800f951d37ac801008001f301c14c80f80801655004d0c825c0800dab1cdfc4800208006a30ceb9080060800be900de44803a39a1d000d20800a7500b76c8038080b1bf0080bc807c080d0ab0033fc8074080800b00edd4808277755800625c185c004e09008800120850cc00540757ac04d809b2d40020344f6c00120229880034bcd570001a08003f500411480044c328400140804f25001e1c8022080771d000558800c08002d70933f080360805a170109d4807e0807aa100ddb8800206c1fc002e04fc3800d4beeb00004008007370a8a80801a3e950400361e4de0001c3322f8001208001d30128f481560263880050080217d000a18810c33e0a002060ac9c4043e08005d501d108804e0a0f84002a094ee8005e,
  0x803bb903bf1c80420805e2d0177f0803e0804283038264806c08001d3008854801201a078013808004bd47100880e4091fd6500002080340801ec7010ab8803208030d106c3f480520805d410282f0800c01d89800124bde0c00802c8864000408002810177e48014094204001208d020003c08032b3002c788016080887b0005948006b66250006c1e913800480cd0c80014080031d011da0800a08146a5000e4c808408028030035dc803c0386dc002608001155f0f00806408094010009d880189a7f28009007e34802400800a499b2ba881340800c3100440080c60a634c008a0803c0100e4a0804008002a10064e08038080059906e6b0800a08307990001ec801416d7ac0066092518002808003770072d8800e080ba2b00021480360801ddb054a70801e081c2010000c4804608010af0059e8809883f3380052080658d00042c806213a8d000644df058001e0328d4028a,
  0x26f1a0052069a7a0015e0c30740010080015d00d50c8084087edc007e0243000002080010100f62c800c01c06c007608000ad0270d8806ed25fb40018865e2c000408016930054fc801a10c730004c0800071d89168800c081eea7000600800c0801d7b027168800e0684bc00520815d93001158804a104fcc00640927a3500000c808a08011a70049f8817c08001f3080029300fac1012c49e27802682bf5a801040801b3b00503081ce08030790297ac80160800dff316ea88002097a68500001c80c4085610b0001a48036777ff001d6085b50d00003480240debfc0054087e1a500001c805e0dd988001808d558000c92ca9000300836bfb00063080f20801c8d0667dc80100ecf040044033a1c000c01ac0c000c369dfc00460801843001038804808005f3019c688134383590041a25c06c0276319bd00010080085f00e310807e,
  0x8007577bd3a081300800b1b10f08081fa080fef5000eb481f64d92200014374218001c7b414000500831e000460a1465500000c802a080128f095c408002123b8400100801085002a0c808480f91c000803c0f4007808002590142c4802a08008a533eb4080d0082c8c3000060802408002dd02bf3880303872580002026234006c0a5db4002e25cbc0013804c77004684f638001ce49785c0108081e9a90002ac800e081814f0010e8806625e3ec0036085549f0000808012038404002a0803b59002c4881180348d8003c08011a50107a0801208000b503246c80200805b2b0009f4805e0237c000860286fc0064084e3e300011480120803f4100e628801408000c1047c208012080d08500144480240821b4500028480120804d9b001c908042d0bd3c0018094d14004874d56c003a08071ef00ab48800c089d7570000c0824208000f108003d1013905010e,
  0x82a2b10002348032bf2900000a08042dd0142ec801808e014007e08005f304aac0800c08012470160088018b365080056080037103cc1c801608000a70ca020802a1dfea400241000089045e3480180f72e400b408008411cfd64817c0d228400640cb544000e926390007c4ce9780074080585d00469082520800df3001b8c80640337a4009e080049d069668833c09c937b000010800a0803173001404807208ce06900001880de73059c0036082f0ed00051080024d6d7c00340801b31000c3c804e0f403800540803095013d40804408011c526f84880161a85840014088b34002e3126a800360318540054035fc4005008001d30460fc805a06152000241b1078000470d07000a2080007106ad4c803603daa000300804de1000cc08048080011b0813f080aa5c8994017208041210103c880321b5f0c00060801cf302fcd881d4,
  0x80013702e6008030080215f0011e080a008002ab00b8e080b40f40f80398080205100e0f8800c0674b00022080069d44388c800e0800059033170803a068ed4015808004c101f8dc81300800b230aad248212080033701c508808408029a10130608046326004001208017cb15e790806608002e30b4c6c80fe08006b908006df003359007c08008db0c3cf0800208021971523a4804608062fb001860803c0812b3f000f788078081e977000348803c2a684000020ae8ec010227b9d8023408010b11fcfd0803a081ff390003cc80c6080050b080098f002fd10054080d4b100013880384f4908003c08060bb029540800a0800cb520a15c8086859ca0004c0814db30002588066087a440056b4f25000040802605002b08805001d9c8001c080010f2271308284169fa8007e02acec000408218b10009fc80ba1905f000f8080b8c1000ac081c80e01d0031e0497a400301789b400460802a6d02e0688012,
  0x6dca40050042a7c003c0451b400fc085b7e10000d482685cf91c02a8b8c904002e0801c99000b8880a808017ff002e0880d41ec2c0000a0800455016074804202f6e80012bc02a4001e0a47a800320299cc00540807c7300eaa4801c2606c4008c01a4140016080023320b8c0806619a8a40038087f9df0000dc800408002bd009c848026d72cf00046080031308006f10063fd001e09d908002a23394c003c080f69b0001ec822a089e5800ca0802f75003f848080080091d01c5dc804208238450000708028031f20006e0806c3500121480cc08031c7022c6c8024086a32500002c80b80aad9c011a08005931a4f00840e08000470e92d4800e2907f800340552600012077f6400020306080022288024001a04f940002403b9480030084928002e1bb514002c08000fb0265cc804808004eb0b8b1480ea,
  0x802db5005a8880240833ae1000050803602dbfc0042080011b0125c0802808005091f4eb080780805e8b01248080300d4520008c0cfe98006008177610000b880580810a2d001788835c069f2000fc16b3580006080006b08000890a94fd001c080161b12a47c80962660b8009c3c9cc000a808001255c3f1080566009ec007eb97bc802443dee40000608000a3480e7c80180477e4000608038c50008e8800c8000a0005c08046c901b4888082080023b38eb0c81340801e3d00556c802a086e3030000388022bca984007a0b81f0001e063e0c00840ed7640006bf70e004f6080b6870002dc80360800af109952880800809a9d001c488012030ca400160800b47181398801e080131903053480020802b1304dab88030080fed7003728802a0800db700126480280800137080067f00d5e5000c0800dab00f96c8026a1b390006408003b306cd088066081244b0009fc8092050ed8000a,
  0x80033d048edc800608037a3000a38801e0801241132dbc80480803c7100047482300800ffd0077ec82163a5560006a0803ec50462e480cc082dae700011480f805d98c01f66a26a8007224f21c0002083904f000050808484b37800060fb5dc000a08f1477000018800e0833eab00004c80760803fd3000b4080a208008f5005a2480380801b310062cc800404ad9c000c3636b40038080005912a264801c10404c0036080013708004cf01414900d214e44c00780225fc04e80801835003ddc809cac4a140036056a50002e084d04b0001d48012312d50002a0f153c00385779340016080cef5000720804eb487b40008064394003c9a54e400241c5de4006a19b720004e08006f7019ac48146080103d1011388102b0798c01c0a33a7c000208014b7002ef0801608030a900780c807e080260f0007f8800c20c67000320812d6f001d3c802a,
  0x57050400180813bb30008f480120801e3d0037508002080e08f0069ac802808662cf0000248026734510002808a0c0002ab98344000608000c1080033d082fe10048080230301ca70803e02c65c000a5ab640004232bddc002a1135c8003606867c000614faf0000c080010f0e6808803e0800853005d7c80a008001cf55950c80720a3308001e11f1e4005c080224b06d45c801210c9a0016c080152b00289882460800511030744814408019b500f90c821e083681b0002f88054085b500040080044f197cd0800636ae54002606b978007001b0d800320b3bcc003c32e5d4003608004cf003d1080a60800a9703411c8030650dcc00921ad400006008020650079c0805a08078fb0003c4807e029ef0007c0d4d48008c029c80006012a840007084e8e0016a01a86400dc0804c8d001df480864f33480022,
  0x522d6c02080ba2340378052be4007a1ec0d00004080229106d2a880180ffd08001408001f7021ad080a2083cd2700008c80360817527000100800608058c1021c8c800a0e9ca000b46030d8000808913e500005880360809a91002aa4802a58f2b80006866e9c001c04b4d4003e1d8f58000430de600030209280016e0802b6900063c80ce1226c800ae080711500e7dc82f4048f4c03c6177d4800780811f630013d8804610c854003c07c95c000c08058270162e48012080100f205e1880361198d400300800335221c4c808c02299c00a02532fc00780340d40030085730b00012c80020803a790323b0802a080014b011af480102946540008080092b013744804c080ca4b0010d4801e14aa98004e08000b501412480024b3e7800ee088611300005480120343c800180201d80042080036d6c7e9c8030,
  0x801dd7002d3c81ec0a2edc0012091de8008cc2c9f00016262fec006c06606c00021989980060080c6410003b880280808ee7001f98803c09c9c0002c08007730034e880be08079250006b4812e0800511032950824c0829bc90000888028091b28500001880420275040050228e8c00100800f672776d4801a7faad00046080050301665c8002080efe90036e0806a1c7cdc00900a1d65500000c81fa0a785cd00000880c40807b010004508182080276d02461c81e4024da4001a08d770001c7f0ed8000e019ebc001e08028ed0025a0803ab49eac008a051fd8001e02337c0018080052700f9cc804408094a50006f4801c08034c900f9fc8032040048004008003e51f0c68801a0f71bc000402ba9400d4277204002e07b22800f8080045d19947880c07c355801fc080052f939f6080cc086666500004880482cdf18001a,
  0x49854001e08000b50334c88026080744100fb6c806a0800653002f288006080013301d7cc8012080017b08001cf04fff900202380e8002a082261b0010c4802e080b0e1007b18802c0800083080052901b8c100126c479c005802291401d608002952631408316ced75c000c05240400780800acf00ad3481880217cc00be08101f900030080de3df4ac00c272dfc0020e1309ec000801f55c001c08018710524f48002028298004c081ca7b000cc08002080152500350c800a08671d1000168800e032abc0010080007f08000e9097fa5005c0800c1100d9dc80280d6764001ac02f5000f608005a7005ef4801208008f52411e0801c0815a5b001068809052a028019408009890051a085043bad88000c11cf8000100b9fa0008a83b434000e07fcd0001008259ff000ed0801e0800e2734e21c801408026290030dc804608005d5123ba0804208021f500299480740800d3d1e42f48028,
  0x80244d016dac802a08000ad080039701de2100024ad884003008002ab080030100bb1d005e080988300048080420898bff00003c80c0082a94d000114812e09ece0003054584000c60800fbb0bacac802a081bb2d0000e0803008021b30be280809608008f9005104810e080024102ef18862e080dfa3000144801208011630136c8802c020d20008208018eb2263bc80547bd434001a0800709123980804c272bf8000c075150000845574000120362fc002e080035b0095408012165744007e7bb520000604605c003656d528002003bee800be0805b19000474800e0800617013db080941fffc800202cfe5800120801a93010cf480520800aab022020800803251000be055be402421bd690005e080003d0ae0cc86720819cff00057080bc082bef5000098800c2d5120001208020690009dc802408076f1000914800c8add74001611a510003c080004908001b722b2290012,
  0x80b4dd0001e88082083f767000084802a080c7c10006c080aa0801247089d5c800a08006072fdb8880e4198db0000605511c00320801c3d014060804608011ab0014c4802c03078400840805d55000f2c809004758400d618835801a00801d5d0048b882e008e77270000188042092a54004e0466c800380800c0b01ad6881e608000c50139ac81fe0284b0002a0816e070000a4803408b6b2b00006c803c035b2c009608009d90f9b108164443f68000c0811e1b000c5080640949c80026080004f080020b09905d000408015b505d8ac800608002831b57d880082cc1c80016080d5b9005244800282497800b43800002ab1910c0a608108730006fc82161a9e6801aa31fa0402d61d8e78008c2e30f0006a0800a3141328c801e0dbf60000208007cd09d8c480840800b3f00232480540809bb10034fc80429089f800103ddbc80068067d98000a13b0e40018,
  0x8001c10827a8802a08001fd01973c801602a2280014050b700072091abc0006080817d006080802401ab580022085563900009c801808005ad0046bc807e08061910013f8810a08001190135c4816c0801e710038ac8450085561500008480b009ac34010006525c00020b12e71000008806408007bb9bfd9080240763f801920800fa3000e4c802051ff5c006408005d14be97c808a0e23380020983f48000608014e70010fc80100819f030005f480629854f800103efb680066028f8c002a145818001a03ab1c002a08368f9000050801e080061f002bac801608003fd00c10880140804897002c0080840307d8001247666c0228548bc4018c0800c830047cc85320803373000618801408ad8c10000a080180500b0001205e76c00c60801a05065900800a11c574008414403c000c08003b308003fb00f4a500300402fc001e08f4cdf000030808c,
  0x7ee958021007eb280146081b72d0012dc81303fbab400c6086ed910000f080b6080b345004da4801cb27c1c0002045b1800061e1f1c00060816e5b000290806a1d24dc0054080279d017e8c800e409bf800101971d800b00800ceb8f8d3880cc080187d000ee0804201bcc400120808329000508807c081458d000d8081881f835002bc046518030608004d50046ec803c080ff2f0022bc80780720b4002c752c74001c08004270048e4805008083ff00715c802208015c5022230802c057548001604ccd400f208003df037838806a086132700006c8006042dc800183ae7f8000608029d704f0a4801a02c858002a08109b70013648084080177704f3cc801e6f344000600800823013100802a5028ac0010084e2350000e4805a7af598005c080109d00fe608226080123728745480120801949016f508092080014bbe225c804c08002519f324c806e,
  0x1fc300012080074501756480700810fa30000e48012080015d00cbb8803e2e9cfc00a6080043f2003a0801208000c12fc4e48098080e14300413c80900655e400040801247055b6c802a1a2890006c0800ffd00cc78807245bdb40038081d84b0011148096045d280082080063d526c5c800c08001850b18dc808a08001eb07225880060801d8700113480420882ea900007880180a2bb8004ea6649400120802ff901d448804e0804fa9002f04812e0802cdb018470835e65b9ec01a051f07400040804d2700b1cc803c08d482500008480304621d40098080024b1345cc80c03665e4004e080cbd5000328802a049c34002808164e90001748060080762d01953c801e2d9b28009e02d20c00427fd138026808007e11bbc28802086e29800060800a31061994802225d9e8009cc83850000c238f98001e0800d0100c86480a203b6e800480808441003fd880f0,
  0x3e6c8070e058f9c00de163910000a0803e33057bac800c08003d71cebdc8012080027708004c7005be100a8080026b01fe908048080266903ed00805c43c138011408013670c8f20800c02f288001e09a56cf00001480760800fef015960807e0800fbb00adf4801a0842517000050801e03aebc001e0806d0d0007a8801e4a428c000a08000ad090c18804e1f94dc00360b7ae000140e3768037c441fc0000608004ff0033cc80f00812701002904804869ba9c00f60800e6b49393880c808004631835d8800c08034550005f080220885a1d00002480300800107041724809e2b3a90005808000d308004a90172e100020d7ce4001808091c100b7648040083df430000e480780d69ec00180e9a540026080093509ec0080962f74fc01f208285bf000a108004805308000c08057070120308050183310003001a4d00192a5c6ec010c3be3d4038c08000ef0f6f2c8036,
  0xcd81d8000c02f860001c08005090c3d98806808009f51b76b880544e08f0000a080051513244480500800623002aec80780801ab1003b5c805e11b6500048080c07f000240806e444464006c08040870189bc80a2027bd8012c703ab00216080076d00499c80d208003f101a32082d01b8380025e0811cff00028c802e7acda8001825ebb8000626bac4005409cbf4003c0800ce3018c6c803c0800eef017934801208006490d5090800c0800925001bd8801a28a6a400640800107080010d025225001408036d100292c8030085eec00220867b8900003080500800119080028d0362f1001e080364f04c484806c393604000a047bf8006c081125d0010b080863a29ac001c080089b0b3a9c801e0824ac3000870804ea3ed4400063b1d08008a080254f0015e48030080002508004fd15cb4d007a08060f500baa0806a03c5c4006e08084770029f0802808000f111b4a080020807d8f0016e4802a,
  0x8005ad64d08080241b0658000608020fb01159c800a042ac8000613239c000802d9d400480285dc0036080169f13280080549b786800160847939000294808c04a984007008011470a7a84848008083530001ec82a603f258003c5eec3000140803659013b6880120803d9d00080c8126080188500285880a6071ebc001235dbe8001414da40001808014e7004630801c379128000808004c10046a8800c6d2770001c2b6b48001e03ec64003e0800b150053c0809008003ad7b87a0801e08000f137db648022082f245000660808613dc3c002e14cda8002c08005ab046ea0803a05b5540026c82f60007211603c013c080042717715c883a144210001a0800fef00125c804008de04000610c2f0000c01e108001a08010c902995c80160801f0f03667880143b9cf0002208009490267cc800e0872319000130800c,
  0x2d61c8004e02070c00a808013490744b4803c1c596c0026122128008e080016f9108fc800c0d7004007408000f11735e4801608019b105cd008018080158f006690804a080daf500031c800a033348015e0812ac7003cc4813c080077301341c80120805f9900b37080080391c0039c25f34800a80767180006a7279c00180800233023ad4801e080ae9b000740801c9d0b48007839b3b8003c1788600066080008304f3d4800608944800c8c7e2a801b408390c500021082f6080068354391c801006186c000c583374002c352dec00a090300c00067e952800180ef14800600831a8002c08001758cbb40804c080df37000168810214ecec003c2fae34007207f488001e0809d55004c8c8012080007f08000839ac9c9007808019ed014e388032297f5c014e08018df0024788042083fa2b00003c806c34944c000e,
  0x1f4e800780655c800540b91c0003c442f98001a080b80f005f848028207fe4034e08002e39c9bb8837a080006b080026503f03500fc08083350002b4803414a2c400260801e1700d7a88012215674002810eec400440bff9f7000004800c04bd84001c08011c50026648048080018d09a344805010ecbc002208003f546c8d881a008045ef04f3a880700800fbb0059e88006080a8c70005c4800ea91f8000600800cb507c640804208001d305d07c800601bfd000760812deb001b9c802a020df0003c08002a138c1d8802c1137e0061e05e40c00c042ced40052040d400014283348002808001f702f0b88012163cd4004208021d7017220803608000a308000ad049a95002408003b30111cc8068703124004e0801f990d4a80802808015430a52d0805a6e8764003c08007570c4fa4803c08000a708000b30e86d50026084e9d10001c081aa022b7400b469695c0046,
  0x8020e7000d0880b008231710010a880480808cc50019288004206c700008080042d00c6e0802415dc78000a0e9f64005664d3f8035208003350cfaec8132365b50008605791c0022080c487004d40802002da000064082238b00016880440802d1f001850807ec7dbdc00360805873005a5881441493c000ee08012b300b07c808a0801a11043830805a08067bd00eebc800e0763000006032dec006a080009708001a33253e10008466a50002e0801ec70010ec81a0075e9c0646215c2800080800301004e28801e5e70840006080e0e30001f0801208017d5000af480100803bd7000624800c0800bcb02d0b480360800013136f088096054f3c0012cd3d5800a80807c0700034880366769440032341828006a08002e707775480ae0800655034f6880440803835013760801cd8ed48003208012290d640c808408009d9009fac802a0f47f8001801f6e80010,
  0x80019108001cd01d2150050170af4005808a432d00003c80a208025b1014610801e1f0ddc0074075644008457667404bc080850900212c816808021d701de1c8024080586d00086c80607283ec003a08008bf040f8080020800da30060648004081da4001a080356f00094080100802cb300f5a0801226a23400200993a4005408003a100437c800a3a9e000030084e077000060803c08024fb0e08c88030082ba45000078804e0ab5ac006608003f12644e080c065fe2001c408086d700b678805418049001140800607046688821a351e04020a023040024802fed0000c19a9d8004805b1c8003a0800095570c9c805a4ddd20000c08000b575e80880269d759c002a71a35800340405c0001e08000e508002a50d05cd001e08003a91d8f3881403a8db8001e01ca9c0010080010f08005ad01cc8d0078080116f001284818002a00c01a45e574400c6,
  0x93df4d00000c807e088db870000608032021f7c000a1ed2d80024087d20000e14983c004e0800c0b080348809408018fd000b40816808000e3080060d02463100e0080121f437690801010000498e0cb080020800b1b079dcc801c080009d08000ad18ecdd000e01f23800420800823004eac80489ae434001e1b6fc8003c347e90009401d358008c1c09d00030080bbed0006108016083bb9900012c80fc35b19400b4851a84036c6ebfd4014c08c9d6300001480120e49700034a493b8004a080144d06448c803a080085f006b4080080801d230505f0801c1bf948006008002e30799f881f408007bb03c2f080a80800e1d01df80801c0451c800b60800097080022d05cf9d000c08068710091348306080037764ece88010080ac1b0005b88014054ef0004208558ad0001048096096dc0003468674801b803db6801421735ec001e08020c30007c8800644a624000c,
  0x3fb45000060c7e5c0070748e3c0038037f1c00ca080375d027f6080020808495004b4480160872c17000150800e07166c0010080011901ed14806008005d500a5b4801e08003d70162d880021295fc006408026ad002a0c8008080023900759483820800a57607d8881620801b4703b5a480240a56fc002a0d16280054196cb0000e08000b501d9b4800425ad9c009608000e3033d8080023e792c0018083a1d50000bc804c0806d730033e480aa109b2003fa080326f0853bc804202d858002a9016a4003eb50e8800340816b1d000150802c3e0d980048080127106fba8800c492710001008010b10284d080020800fd1178d9c803608016750855a081980807967003e5081f21e00dc00ac01d7b4006c080685d000b7c819403308c003a0342c000300800043afe060801808003ad08003d10054f1001844ce80006e9cedec031608031c70107b8810e,
  0x1fb48001808203800201ee2b8001e08004c700498480460483f001e86ce3c00018055d300160763cb000240af848000c0862f4b000030801e07e5dc002a4ab4a000060801ad50138e48090080038b004ee481fa080035539bd40830c080416500fa7880d089de5801282e91a80006080002f080003d05bc0d000c75001400780f73cc00a208002a10279e08028296eb0006c081b5150000a880020804a8f002cb4806413b33c000e01a57000240802ea3000bd880b4204560001c0567a80006094524024e0802b1302efc08022c49bfc0024082d3650000cc806008039eb000e048116080042527e7688058024a68000808003f500a0e881f812b708000c080016104ea00802e080157f0015548096421f0800a88bc27800f0080a9b1000a0881fa08000e3080010f04897500541955d400340814f3b001914812259ce0001f8,
  0x801aad007730800a08008690096e4801a02dc980022499ee4001a051d9000340800a1f068cb880f250068c006c0800935041974805e092f1000c61a615400d408006fd00d9c480d80bd7f400de5857d0019c0aea080068103fa8000c0812d2d00023080220802d3b0007a4802608007b518d2a080100803f5f00b94080e0893a800312080c3250002cc80ca0807877000f7880aa0805a170133e4808a0329e000a0284fa00036080161b062ba4801e986b9800140800407003910800a08029a1072fb4802408024bb000a2c8002080048b00523080181566400024505b680040080224b001308805447efb0000617bbcc00780a0254007e88c6380030080138b113f88836202516c021c080028300d7e481f2082b295000128802808011a5001278800608099530001d4800605571000262076c4003c06406c002e0804c7f0108908024,
  0x1af78000a08010690193ec80b6083966d000118805808006a100490880783020b8000c08001991d655080c601f6ec00020800989008c00803a08009e300957c80480800b9908ceec82a60803b7101af10820c08e988001604fb0c000e0936100034080076104b70880303325c8002a085acd700003c801408016cf10b184800a65ae2800a49ea970001008000ad0485d080a20810b790001ec809e8de41000340e2368000c080238f01065080180800053080008b7cdca1000208005b32acf4c80181e997c0024320bf400b25c38800072080b7910002048044080143b000c4480520800151251d30808c0800b290b6ea880a8080a91b004088805a08000a3044444825805ac44035208002dd080089b006901029c0d613800100800295007cc8800e0805f950003dc801e081216d0004d08052084202b00003c802c553d84002e1511e8000c07b9600062089ef4001c98ca54004a,
  0x1abac004808043ed00058c805801b5dc009808000ad019ce4805a080833f00aaf080120575a40004081180d0000fc8006cafcf8003e08003c70308cc8138080017508003b9036f8d004e080f8f9003bb081d8064e00035cc17908024a0807d750001d48006080002f058f38800e097cf400180853dc009c0800c2f0059cc801e01dc98002e0462240006040380001408006fd018c688016036da4003016f47c0018080201b0045e480ae080107918a5c0800c0802ccf003d68801808030670355c880387c7a68005e539eec00a4207df4000a080522700045080de310bb4002608007ed164e5880d8609878007e08001c164579484a40801b2500832480340801b911d23748176036f200060656c60001e080391d00b14480ac3149f4003e08002f501f2d0800a09eb27900000c80440231ec003a080016f01284080840803541004c0880066c98940032,
  0xf5d0c001408053450009c4810e113f50004608002330070bc80540af554005a068fe800240800e7d4455c080120805dc101662c806802b6b4003a080006524a2488030082e97b000108803270d76400fc08129d30002e484b027fcf401381ac4c400340801d7d00900c80421c52a0001446cb980070080cc4d000f48805c080075701bc20801e019864009a080111501b0f08024117eb800500519f8005e01e36c00fe15a2500058080041b0ba720809608000a347700c801853d18c005408070ab001a3480183e2944002407c76400aa83da90001e0622c4009a4abfe001e608e338100005484b68e9e1800600803b8101f6088002054a7c003c0662bc004602be60002a08003355ace1c80068bca400014081b7ed000cf8800c37c18000420800cfb0131d480360806f4d00257080160811ccb002e748068,
  0x7cc8800280800065080009d039e29002c0803ee70027d080309128f0000c8372080010080006d08002bd03cd09003c0914400074080004f13e2f8802e44b4ac01da080232905c08884b8080015d00fe18802ea84adc00f02f1594005a08005510548b8802c411df0001c08050290156a8800c080008b04d7c0805608003e5004924800608037f70159388022c3492c0042080100f005940809e27d534002a471830009ad90f5c000e51e020000c080287500fd28801833e968006a02831400960809787009d68801a8d142c001c7de0d40020080991f00530c80408af8ac00ec080068503aa84809a0832e0012603d50c03de0c5178002023bec800042d3990001a2aa06c009a0529f8001a0800419a7c20480ae080279d00f628810801e41801da584ad4006004ef440034080082300459c802a080254300c8588012,
  0x8004a93da9b4803c2607dc00120ba890002e036edc00900846cc300005480f0212f1c0042088ef2d000030801e08019492384ac8026091bc80010080a97f0030188006053eec001e081018900024080061da81c003cd11d5c000e0800d55020960803671cfa4008208012b5072690801e080087103c41480a4d01d7c0184080380b003bc48030081551b00036c80d208050c9004e6081ce080d3fd0007bc81bc5e005c02726652d8012a08004c105a9fc802c02473c00240571e4002aa227e00030872600000c82c468000a741c24005c080d0ab00340480ca080089b452bc8800e080009d0e984c801e0803029001870803c08238c1000cb88036080026b00a18c804c0e3a540032084c8a3000070802808000e3080015101290100841dfda80050090da80072bd5e1c01981592cc003435ef2c0134090356d00001c803a0800035972c008044,
  0x5eb9f00054368e38002408152b70002a080d80800107080014b07305100140807a57001388805808000651f5768803808011e7401ea880b408065e30038008682079eb4000208023330009c8800a2201f4000803c6f40066080050b02aa1880845c6b0000ee080010d2457cc807e0803f0b01ad488042080166900375c80080801b91000db480b4026644001e1e51d0003008000fba360108016080030501833c8060070014003ec918c800040800581db1860805608156a700079480040a9585f00000c806001980c007ab7c188012c119f6000281dba70004e080035500a2e48048150ec400c807a144012c0802ae3030f6482460802185001af082042a0c38018608031db000604801c0800469006c9c800c1f9e24002a08002cf0800509006499000c9488a0004e080855d0003248042c2b380000607a3040024080036d080040900a8fd005a08665590000788098080b2810001e8804e,
  0x2081403ae238158046808000c10208c880620755cc001e75d2c8003696296c002404232c000a081f819000090804208004c101425c8006080048b3931e08078080029308006ad00b3110048080013900ba608002059f84003a0754c800320800bcf00398c8066282f680010209388000801bae80006523d54000a0803209041bf880440804409006be080168f68a4000886e274006008029bf000b2480064d5838001c073920004e61d3ac005c01bd8400309ad74c003a0e3988008c173620011a0802c0f000ab480cc0f550c016208001b15de05082b81d8ba00270080247907f400800c0801fd302091880a80a9598003408052a500933080b408001b1384bb8801208010a30422dc800609fd98001201d994007802186400a8080003b080050b07d85d000e082575d000158800a0800025514aac80560427e80004,
  0x80029306b504809404d22c019a0810b89000778803c0804a810241f0803408005cf07c5a8803c080078d004050800608009c70061bc804e0801d7500b5c88074c1dd40025603c7a400741b9244011e08092c300891080740822a71000118805a086b64009a08831c50000608038080eb3900109080280805f95023fa080d4080952100086880e80b0a780044082089f000860811e080283d0018e4804808002e701ea14800c23f16c002a080389900a518801a080109123ee5c804008178430003cc800ed910f8005e08002596d77e483da1c4de8018c0800bf50024708216082527d00009480a601eb2800863e09ec0018080028704e8ec801c19cc74001829703c001208001f3105b108032021224002a0847839000038804cba7d40003008020ed09c7e0802005cc60004e0800fd904b4ac804c08064db00b31c8026341c200070080003b068340803008016130b2e6080620803d2d001a2c80dc,
  0x813e97000188802e081c7c90002dc80320804c5702def8802415cb50000408092ad000e28803c08002cf018b10803c08000b508002f503d039002a92877c0062067ae0004208115010001dc804c704d9c00440dda6400e20803ffd00268880a80365b8005a08012bf001d94824e08010af0b54d881feaf5d7c012a080080504c06880bcab749000d63d4094009e088c6b10000288034067ec0002604888c003606cad8002808b159f000018800eb0ed6c002a080095516785880781653c800122a88cc009c08009591e5be4802e0801aad004ce0805053c78000b8191df00036c80dcc001e4d4a980066081095b00030c800c08042b50003cc8300080002908001c13b66f5042e729458001c080a7930002108024180af8006e3bdcf40022022488002c1825d00058055c800050164c2000040202980032080094f2dddec8078,
  0x800c0b0041d080060800b51a0b2f480063332b8003e0805e39002dc48052080189d01c42880680807b5500095880ba0801b65147cac80d6080146f0046388060082a24b0000d88186083b35900042c80aa124c5800580e70780024033b7001b20c08840058220ca400963a9e90017a080854f00669c81d00800c9134237c8016080015b00e8b0800608016af03adf480080805e690002a4802208013190123f0809222759c004606030000cc0804b1301063880080af2580018080158f000d28801211d61c003c8b96cc003a0800101066cd8801404691000460ba414012608000674736e884283daf78005e080010105e5b4801408005d19a7eac802a744e30001c080049307f038804e14cf1c00a408004810046e4803002c50402dc94156c0150062c14000c080787700160c800a0be3b0001e080028108004b10079d50042024c30002a01eec40002,
  0x3bb48007e080f0ad000674805e080e045002100802a08011ab022ca48018128b5c00ec0984dcb0000148070092f1cd00000c80020868257000040801c0811b810000d88012080034714d0fc806c081ea6300041480b4088b103000024809808028bd01d0ec8414146f44005808bbebb00005480120f3c78001484157001363bb9ec000217ff60002e08021dd01d604801e77efc8001808006fd00544880420811e3d00080480b008064f1001564807e4e7c58021c0ca580000401d3b8001808012470055f8800ebd2ac4001006cbac001e08033730117f08036080141b0d8c24800c0881c4002608001f37e1f00800a6495b4001208033f102cbc8802602a574002a081827b0000c8800a0fb0f4002007a1ec0078080063d002894803a08005a70044708020080009508000ef037c71005808003f56a518080180803f0d0490b080e4080979300a96880062abe14004804a13c004e,
  0x4ede0002c0800e1700222880540800b4704af208024080ae6b004558805a0ae7e4002e08036d101fe78801408000a30597e0801608055a900075c803c1d87ac000c09f86400320800b2d123d40805402462800a60926c5b000024802c0800ddb0096a480880800af102bcbc804208041b700672080de8ac20402760806193004e7881c202dc84042c93b0ac000c02148c002008119cb001d5c8006080055728ade880120803d91000c5c80480800ae7003f5c80341e9f6c006e080cc1d002c8080120ceaf400183f5b3c002e080002b0cff30803c0b6c88000c08008f5056c40803208d55c0012080327b00264880488494b8001c1486b0008cc28cd8007859580801360807169000d5c82d208390f100009880a001a9880014080e6570007108030080006d128810804015ea30004408004690d511880b4324d600102087fa0500017c80dc080565d0005648116,
  0x814c6f000f3c802a0805117006a9880f60804e170092c4802a08000c5077718800205a25c00827cccb0001e65bac4004e0800827010e7880200811213001a4880ba08038cf000434802a081909f00055080beb2bb64008c081d6990003d4807c0800df346098c80a80805c090002dc80204c3fe4002407c2a4012c08034f1001d74810c0813633000f24802a052e1800021357fc047a0808eff002b908028080092300e340803c08000c708001cd03a999008608009f7010514814208004b1007ea880a408000a3b22350802208014a1001b0c80241b05f4005608000830833788064080006715555080e01cb59000880800fa3244920802443276800a2134784008c08fe540060082e5c00461000833010a10803e0f346c00280853b910001a4805a08008cb001d1080303b3d30002c0801c550029c8842a647eec006e0800e6b0024f88066058084027657a7b000a223b73c0076,
  0x266640024d931dc00200b5dec0076c53ce800b40811dad000de0806808026590091d0811ab363ec01e01894f4046e08048070125808046080042508005ad003e65001a185b4000360800b510bf774800408005f300941480486c536400065ee1b000203cd1500042080eaeb00019c8054122cfc001c02565c003005880c006e039e30002e1ab2e4002624dd18002808012df00169880300801dc5015d38800207611400a802d9c400ca0802c3902b7d08030080018d0924f0801409a1c8005e01d6f4008a029c58002a47c70c044601a8a8021c084ed990000e081ae01f53c020c08742bd00002c8028b40b6400028bae1800280801223002e988026082af910002fc801208007570dc9888004080152928ad3080621a18fc002a634d480022080116302d75c800608002cf5eee28803c2d97500042,
  0x83bc9900013880060800d2b01613480024794e8004814184800420806ae10038a4802a48286000fc095d980004adf760001e080a0b50003e4805a080030508003c700fbd100060800a5700acd4806008001330863948026094268000a0800fd10a11cc802008027c500be3c805a080029308f1b08052080c989007c5c80e60412a000120804bf1043094806c085e60900003480cc08022a30314ec81180801d2100b03480020803ee1000808820e080006708006ad03d46500500800b039471a4841a0801ddb19403880e404d1a0005e0972bf10000248030049d7c001ec8f02800020813c7900025c80de08002570217b8803a080481901f08c808c08008f901c79c800a08028ed000fa8803280aa540028080122b000d8c8006023ef80006080385f053a54807e080101f4309e0802601e02c0010080156b00381c80440f58c4005a40013800ca080285d0011048126d0b138002c080142110a6008070083f45b0003608012,
  0x800b2d04c26c808a08004eb009d50808408028d503c0d880900800ceb868c08826c0801105004db080ea4916cc01fc080142f17af8481a6149488006457ba3000260805449008cb4801808002a5072b24c036080385300dfa88016055bcc0048080095f004bcc805a08196e1000828805c0548c000d20803029044924810c49caf40020080c3e900268c80040532a4002001eba400702f106c0030080059f01c5fc80200227bc0016080833300399080d208009f700215484b0080094f04f1948210021b940084080021d080022301b2050044080c6cb0001348060080102b000ed480360994a37000010802a0802273117854801c082075300162c8006788238006e081178b0002148018271ef4007006bb7400264c1860003c08003a10636b8806a09318c000e02c4b8004e19ef7400040800257016f74802c08011c3002554800c08001cd025184801e082629f0001b881900800f0b02f32885b8,
  0x87cde7000188803008000ad1527c8802a08007e1061c0482e2080c4a5000d70807c07ac2800900800713002f2883660800101080040f02c8d5000e0801e950cc370801201ae3c001208016cf0023a880360801a1100220c800c0a9dcc001012000c00a808003f100633c801401a78c00520232f8000c655830003097329000260d967c0052080002b1419008020080003d0800779049541009c58d8b80124080061700bf408324bf3c88012257dcac00904e276401aa62f740017808009a3658a1081b213fea400120801499002ab8803008008f906e488800a080065b0043bc804e08008cb072108801e5a2c34002a080011b5793d880180800b6506ade8801208102f500036c8002080015100d490802229487c000208306e90000c8809a080635f0062dc800e08d4e8000c0800c5f0127a080580800089078030c0f20803b59001aa4805408000bf08d83c811408003cb08006cd0079f5005a084d15b0002a88022,
  0x6276c005427816c004818c7d40014080827b00229c83040806c2900c2f48066080012508bab880263f40c4005a080089f008168800c342a90001c080b5af00211880840800d2b042d50819a080cf370001b481e408003fb0640ec807a0800d1f4c16208034080af2b000d0880922831b400ac080025f078b7c80360842ecb0003f080060778bc00d2081181b00492080323be4bc000c084f4090001b48066088ac85000128802803b98800740312e003346cc348006608005510f036c800c02895c004408105bb00091c8010100001f902fc4802c08090c100248c802e028ae80038080083f8727b880180803bd701950880721eeb7c000c0bdbe402f21f31e800ba0801105054aa480780809e9500042c8012082e10f000b10801276beac006e0800611759d1080ee04b8f4010401fe94001606fea0000e4ec68c003c0800265210b84800608000df034300800c,
  0x8043330069f8800c029d500040080327b03d8f0802c0211e80030080452b002fa88052080e9a1006aec8026037d48005a0800a810331e4800a20dd20001e0802f7d000a8c8050080127112d75c80a8093c7c001608001850314e8805c4c5e900102080063d0196cc81da0dd4380010084a0b300007880200800cf11da0e881fc080062b041a0080b40800b0370c038828a08001b12e384480ae8aabc80024080119b01f5e0807608009a30548f4803e080041b003818800a0801fd310098c801208001fd08002ef009fc10020080009d0e6000802208050b7004a94804ab42068002e0800f0b005c04804e08001cf02bb90802608011e700646480ea13405000461a13cc00121cf560002415ca68001e08003f50cf324816408023f300787c8108125a8c01aa141e3001da08a41df00001c82b2b44b680016127a64001208045f50009a880c2d7dcf40012080005308000651e1721001c08005a720fce88006,
  0xead84000a03f73800380854587000118803c0800c1105f9b0802a08009771b87ec804c08039790018fc80cc627b1c002608008ad294140807c16585800800800a670b51c8835a50800c003008008510055c4805a0800107039980802808000c1029eb080060442d400149968d400820a08d800e0088952d0000b88016082150f0003848096080021d41a960803cae283800182c0958001208003050467f480020800257996430801c0803daf02cec88008089606700002880160807b55010a1c807a596c9800224af5440078080152508454c8048080025905c1fc80a80801c2b00daf48110026d7c003608001df05fc78821608036310054d4818a04c4b804da021d7400781b324c000608001b7014f28801e08005f303ca8c8002080109112a378806a0800fbb0054548050024c0400720817333001a80803a0800a930ee9bc802608018df007040804c08002e77713a8802c0802ec3000c708054,
  0x8000b508000e525d791002c01bfe8018a095bb8500000c810208022b7008ca0813a08003714d048c80820800e35002b688012081710d0002348096080079f00bc2880a8080110b255af8804a0804087007514809606054800ae08155c00e2080006b08003350440b902f408001191c4d00802008031ed002cc0803a08019c70e7cfc803c080389900c51c80200804e67000524806024df1c000609ed7db0000088018080031d00ae58800c93008000360b431400b808006bb0b8a648098a4531c03420800a6f0076f080460800593080062300302500360800b4710f398801e0ec40c00500694b4001873ccf4003a0800e1d1abd2880a206a26c050098dc6400160803f67000648807e081bea700056480500828b430005b48004cd44cc0032d1b30000b208660a7000024800208038350109188022080187d005d3c800c080d71500029480260aa8f000483bf7e0003a080017b0545dc819a0a3599900000882620910d40074,
  0x6e3ea8006608011a700160c800a08c3dcd0000188060045f180014080089f002050801e27e98c001e0806109003d48800643e2cc0072a6bf88001023bd58003c08003974d81d0800808002935c570080060d09b400044ef1d400a80634d4001208012cd023f88803c08005cb0099008038082100500089081a4336358038204c53c00a80800371d6fca484820534700010080044900be508002080010702e86480280803b1100d98c80300803e29000ce480660826b00032083a4830004e4805257fe88001a49393c000403534c0026183f40007625e23400140209a40052080076d00838880300801d210034f880a41493e0003608030850004f480180804d8d00b7c48034080ef4d000714804224871800120dce84005056fd6400060693580030080a82b0037e8803a02aef4002c0800407003d9480124c89580034,
  0x804b25000be4800408000e908b8cc8008080385f0061e48030080f8dd000374804c49c614003620a630005608002dd080030100a87d005802103c0026041ed8003c274250002810000110800025155401000c021b28001e083816b00024c800208111b30002788036090cac000c1ebfa4026202256000a414da8800a8285db8022e0800595018a4c8102080b6e300392880060827b45000074802208006d300370880480837e4100025880181f6488002c5eb40000e20801a8900dc74804408032cf006ee48028080615700321c802408184130007ec802a0525a801202a985800320800dfd2bc31c804008001af00b3f4801233b580001208005513d884c805408001e70e9d9c803c7845e403b45961cc01e02bdcac000e080059900374880240800b2d014e10802ac9a444002a6517b8001217e9ac011a0975a8f00001083165b2324002c5c2cc4002a,
  0x8031990008a080260c04ac005a0801951003ee08048ad8750001e0f4fb400be08003d12748a880380800871003548809608003a919747c801c08067e50062dc8024cd179c0056080013703fbb0800a023dfc000e9f7160005808ad94b00009080780800cbb00330080660801f5102e5e4801807a4fc001808000470800301080dfd0012556590005408234c700076880ba08000e908002dd05d35502f008483a7000044821406b3f4012229ea6800e40801ead11ae80808203d41c001a08175490000b880be0a2fa8900000c800c050d0c002a08fbf7100006080d803267000320801849001b7c801808003f5005df4801c08000a39171fc80023a0d20001c08002415935088050088d08300002880760801c2d00152480aa08001af085468802a080156700625c8034083d9850000848056080094f00ce208246080010100eaec80700821a6300075c85a6080028315b26880483d3308002a0a9f2db00000c80980800c89048d0c8054,
  0x8020ff001b2c803405178c009e08034f10004c08066088cf770000c4801008014b1025cec800e02372800a6080690100396c802608000b502c02080040804f6302ee188092080877f008efc803c064c3c00d608005c9023d90807e4d3dcc00980800d81002d8c80489aab9c00420807af50172d080240802d7104d6a88046489a1400180ce73c003e080003b8e9db08004080abdd000a08805a080139d0dac7c807843aa9c009e0802a250064d880c60802e3305d9bc83420427280244080010d080062b00fbd1001a3fcd8400340391bc0026ab6f58004608637e100003c80660853839000030804e05094c005c02ab8c008439129400f00801159005344819e08006ad9a3598800401d0d00008110bc0003a08006a196bfc4802a0801931239e98801e03384c004e08041cb000ae0804a0301ac00280801499037df480620eb6b8012a63b39403c20854aa90000a08220,
  0x80010d42cf48800808009550cfda8802a063b3c005803d9ec0018551e740002080027700f790807e080136d00134c86120800283092fb08288080017b015ec080766ea4740002b25ad0005208bdcaf00002480140800727006ca48064080032b8c9d8480120805071000468802a047f940018080838f00066c804208039a7003690801e221a84006844dd0400ba08004d5010c308010b89e3000180815fa10006c08006080038b0da7b4801e73e3a8003208000b5080018509784d003c0800d6900ace4801e08005cb0a1c208070134880003c080161b007e788030175458001e0f3a5c00140809ce900080c801c1ee3f400180804e0501f224800c081263b0002dc801e1d5b48002408000fb05d84080667be7e400783dacc400084188f401a2082a4a300009084626a9f8c008608080ab0014208012081ad5f0016b4802866f57c00d208009f5020ce8802a0806e15001f148008,
  0x9924c000c3005040024085cd2f0000b4800e08158ed0000b88010080001d08000650cd48900306a0ed80018080c2d5001038803c08001cf0bb2c0807e08005992f8b84804a08003770ec93081980800e87020f8084500800f951ac1a0800a0b65a4000e080be09001210800a17ad1400de0800089376c2080d20800029080003576a4e5011c080398300187c804e8292580052080489b0050ac80060800407034a58802631d86c00460831fcf000120801e01aae4001e080085901a8c8800e0806a0700dd5c801cd1ce1400e408008cb01ab2c811c08139bd00082c800a2aba00002a080047f02237480362ebb40005608008c30038e480ee0807c73001ea882420981a6f000014822807c3cc019219724000301f442000d0080055100a14080e4080050b0062b8813a08060530014a4805854fbdc001e0804735000438800c6cf18000080802f0b01f270800a080019102d12c804a08005b37bfe6880640bee000024,
  0x80bdd10004f88060b432580024080dc7b000b40802c083778700017880120360dc00120800e090233208058080029507ec3080780800355230400805a040df4012e322b70007810400000cc04728801ea281d6c00b40801543000c8480260804fb700fce0801e0801d351b1a14801c080058f01089c800808339470006ec8046080014b1c2d5080e60bb4bc008e080247d0e3f58805a080015b00d41c802c0358e401c22e7ed800181b4f2800acb52930001208043cf00438c803e080a2c5002e90808408011c302273880645b66e0005a087a9f3000024802408004a9003114805c358dec00b8155b8c01bc08009f5002f6480e60817fdd000548800a080010708008e9011fad004808054c500120c80aa081a11d000a00806c04e62800f45955c001100802c3902a2e080ea0802a550381ac81d8080becf003c3c80e07ff4bc01b60802a8300d450800a083b1f10002648020080dff1006dcc801c,
  0x196810000a03e544003e0940c630000208084059f68005a0307ac0148025a64058802ccac005a08005d12080b08066080303707d334800e4fe248004201dc2c00342359bc001a25a67800426192f40054080012502391480964a5390009cacd4b8003cac46c00012080137b03672480240948d4000c08077050076848028080f55100012c804a0838280004080759d011eb080720800641005cf4808412129c007808010790b98bc80260804705000fb8804ed12fcc00460bce800054aaf478001408002090111d0801295698c00a8080615b0079cc8040080425b02bbe4826c08031db026914832a08016090a5b5080280800f5b0039c0806210000a30228ac800a78abd8000828a16800220800f0704c2cc8072080049d0060f080d40801db3017728807c08033c1001830814408001f305aaf880fc080012517c37080c6080004f080008905d595001e,
  0x8098b1000228804e08006bb00a3d4806e08007570c2ba081ae2ebfe40300035a9c00020800035641900800496b3e8002c0288e00060080726701a5a08024080007f080016118e819003c0807eb900046080040bb728006c1b5640020a1a622c00920808fb7002468809008d458003c4786700198087c84f00004080be08011e701c5cc8080080132d08866c803608040df020f6880425ee7dc001c0842da30001bc801e019860000e08012b503d954800c0800f7f00289c804c088722900003c8020c936f40046080026515c1f880ec03a4f0018a0801e2f000a5c829a080026b2f4348803829faf8001c080006d080018d0ad401008464d748037e08151db00060c80de08000ad1bf6c08020161e0000160366840038afce2c001c080024108c16c80b60800cc77fbac08018090a49d000010801809c8200054087137d000148808802ad68000c080037708bdd0800209d82c004e,
  0x81056b000194814208034ff000de08038045bf00108080009d0854e081201e07a0011ea108bc008408003b32fbee4801202812800de04158c004e080db43001f20800604698c003021cd74001a08016ed001d008096166e8c00cc0c0dc4026e10000617438e082340801c4b001f08803208022a301fa3c801608001258c3b3880620910185000034807232abc000840800883b41768805a08610430000ec80b40801ead003a3cc12608002a104ae9081c8409540001c08034d30783188006080f3190001d48060109254002608021730b4830802a080cb650001ac803c0805b0f00f4ac8006566ff80028080d4f500499880180a150800a82819b80042080051b3ff09c80680863f7700007480f03cd4fc01141ead7401da08009250162f88172080032913998c809c07c49400ae0808f59000840806e080120d3b7fbc801608024fb095148800e4a59cc00160800151122eb0800c,
  0x8029a7007ddc800208001d303c248802e080020908003b9018415005035575c0064080514701d33480ce0800b5102fb78803c08acd0008a0385240034080321701608c80061a8038001e080013909278480081fe61c00600b108c001008009f510296c80480800b1500a704801408003cb194e54806a08005ab0067b080ce106b7c02e81e9694006a080195104e2108012093f5d900000c8012ab6eb80014080003d73438080828b48a40396080116f00bf1081aa080086911b7f4806c09a0a4003008006fd188a6c801e50f7a8000ecdde0400060fc260000c0c3d18002a069ed40054080782b01466c801e086b6a50000b080360ec1c4002804d76c008c08002235be70c80960802263001850835e76f38c0008083e3350001348006080020909b278803c080009508004250895410048add4f000700e0190001e02d81c00bc779ffc00f40817acd0000cc8008,
  0xad562c001a0ef858000a0c69e4006608007d301e5e880024909dc00f40821029000e34809008009fd0aad54810e080011900f9c0803808062dd0045d0800c08054110075f880960800c2518eb4c805a08005fb0ec6a8801208021350892fc801008001e7007644805608009d900192880d60800c07505e5481589120dc002a08003c70590d880702e2b5800840c1fb000600804f91000e10801e13520400a410c54c00221c7838003808053f5009de8820408019b10162b081da38d8a400eec2bd4000b4080016f0800209044c8900620805273002044801e0800599004448800417f1300060082f27b0000f0801808042d30007e0809c0813c390002588090217bd80068ca75780036080185506dbec801ca1769c00020800509010490801e251fb400b255f05005540bf828025608113950002dc8008567c140040083d499000054801e02b53000080801a3f003140803a,
  0x809c0100cf6c802c080f08f00287c801c08000890800445023acd008008006850362cc80580ba564000c080166d046adc804a3499e8000408006d90343e080fc0c226800840800425a48320801227ae84000e08076b70008e08058080032920b050806c080024108005770082c90018546108006208b1f050000448136080254f00e2f8804808b8eef000048803230f09400f0081276d00031c8040083d7f500042c803c08000ad15429c807a0b8718000a01c3a4003c08038e30021fc806608002698f27a080200b58e0001e08006c5009c44804c273abc00120800e1d00e418806e02034403600eb6ac049e09cbce9000010802e03ff840008080c0f100021480220800b7b096ba0800808c690003008063d9009f70800c042478007c0800e5703ee20806008010a3009060802a08000c108001cf021c6d007e0800bcf007230809c0fdb780074080002f08000490992f1400a5f8674002a08003ad003eb8804808233710008b8801e,
  0x6f6298001e080364d04402480d8083643d0000bc821c0804f07003c5c81361d06b8006208006b900fe148058099da4003603c7c80062080113906f12480127e680000940800c2f007d5881400808243006a48833a1cfe2400548eb99c00200afd0c007202f9a800100807bef0007088066082fd4001e12b0d0004e081bd0d00030c805a2c33a0002008001bb070ea0800c08271c90001888060bb5788007c080111501a7308072052c2c00c2c5982800760802e1f001b6c804408002930634e480ea08057a900a06081d8086b18f00009080301cac70002008004a9091210802801fd40001208063c5000d2c808a080151107f3c8806e74a0a4000c08093b30030dc8048082e74b00021481d45974fc022e080085d002f80823a0800c11012d54800408000a302c3348044030bcc0016173a300030080155f2f46f08024080990d00397880020805d950101e48028,
  0x80eb09000fcc819a0801c990009a0808a08052e500472c802a08054fd00fe98801c080047f050dc080480802afb0023708020084acd5000110804e084309f00007c803a0807f3d00df2080140cdbb8005a0800a492785948028080c07f00209480cc163a1c004e080006168ee00801a0805897001d44802e533f10003808000c704c900c01c1c1fb8009608000bf080033709ba850002123388004608001b108001f70e552501164eb32000ca100af4040e080264b007b90805c0801499000cf883d60816739001944801e080269f003d50800208097150017a4801012c74400e6042220001234586c0042028fe800100800761002aa880120800dc91f559480060ab46800680857c550000588018035258003a2b3374006265cad00018218fc0001e08045e30369bc803c026fa4004e0800137080043f00dbb1001e0801a3508fd2c805a0bdb00011208790cd000024805a08010871492f88062083d3bd0000448006,
  0x800841004898800a471f9c0054080079f3fd704806608018e517ade0807a08071870028fc80700802905085ecc806c13cd94009e08073bd0087c8801619c14c003c08035bf01149c80c00800407006e4c80540804bbb0160a481280802b990197d4832e0800011181e008230030820000608125d10008cc807803bf54005a41a4900054080009d023fa88016080085100227480480800c8900725480080803469002ecc805449eaf401180800053080015b7f68e5010a69aa5000c6027274000407b1a4001e08004b10800577003e41009c08010b10016c88036080210d021d44805a05cd48004e964f74002a7271e80026080009508004cd056b6d000a0800b89005d48803008013190043c880b01986e800a83af858003a0fcabc01ec08000a73a4f64834a080049d00c9c880120809fc7000994800a08176ad001170804408001010728088028080015dcc67f88098026f08003a08000e51ea5b480205426740190,
  0x5678400360292e001fe08083a7009c3c803208004c10331408054042448004890fad8000a0d54440030101c7c003608001910fca988128307e68012408006bb6f9a50807a0b5eac001c8fdc84000e080e329000808802e0800617003d2c80de027f30044003241000585d8e80028a071d14006608024af000be0801c0dedf8001408009d9001ac0806a0801727014c4c8096080050304104080440808dd90004488010085ff950000d8804a08008a506cf44806a0e8d7000ea08013370108cc800c080085f165dec802c0800b57003bd4802a6807b8005208051790024b48030080100f007cec808c100003b80fa348022080099b00bc888068033f58003c1f89d000360456c402a608007e105af288348098af8005a1ce29c01b61d07080066045ca4006605b690001014d030000c08007b506a6f8800273e4940066,
  0x13ba2c01229bd2a800f6080af1300015480d208003e5006ec8803408003d701a2b0803c15f70800080800fe9068d58809455e2a0009608005cf7c85dc804a083ad4700016080ba0802b55000ecc81600833b0b0000b4816a335918013e0817b85000ab480dc08afcb50000b480fe0c52780010080074b048288800c0809c2f0045f080d4759598007c0542700290082fe4b0002f080100800d13029e508068080386f02f540801801ad50002e01e3b400180f62dc007e0d32780008084e8d700003880420c1874002499f56c004c08000950454d4810e080035f187e78801208005f31b8e2c80a40800577003d24811808015f7003eac811608002812d90b0813808223ed000d40801008013d9002d6080426d15bc000e080a64b0003808022193974006c07cd1c00c20800b9b02ce6080d8298c9001a808013bb02c160806251c70400f628d7b0000a08074e1003f548048,
  0xf7b5800460800d850645cc807a54b8b8021a080493700312c83c8080043f03910c82bc0b5d4c01bc081325b0001d4804e080132727b59880300c037800080abece90000088018082a1910000f8801c08006df003ed080080801acf115b408048711010000424502800307eff78002401d7000006080006b09246c801e02c418004a1737140006cb45380012080074500200c806c02b304014a08079390015b8806c08052c90177d080fc0a60b801b0080a937005ff88060080363500b288812c0857c00060080387d002d8081da080219700ad8c806404c2540014150ea40004d12b9c0062080299b0523f0809a890514005a080008b2448d880961556ac009c0c52ec00500800043038af4801c080106918e274803c08850c000c0802c41016cec804e080359b042b4080420644ac00120852edf0000d8807833f048005a09d52c100000c8174,
  0x478e0c00a2080553902c2088032463ea400060801b59006ad88054283420002401d758002a0800e950062d4808208001190800133013741013e080a7d700032483860800d69018a88801c0cf900002408006f100cd98803c0803bff005ac0802c3084b800060806857000df4801008006c502727c80681ac83c0006080c1db0022608070dac400007a08210b30007fc8046080014b00dc80804202d2940020080028d022804804201b1d8001809f5d49000008803c0446500064080c8290006a881b8405d48029408021350cfdd08238080023b084e40806827de50001802a5c00354080004973d9088004130e300032088dd2500010c801004815c00365871600030058bc00014080006708001fd037e29008e08005a74ed26c80124743d80044080033d005e1080540202b8005e083b2c007408020ed0b0fd4800a02e530001804ee4000200800fb53b65008084,
  0xc2ed780034b07fc0000e080767301519c801c374f34005a0800923233f28801a962a5c001e03f668000a080184900ad4c801a080a075002780810e080100300a54482440800d69019254801834280400540800685002f6480f0080052908dec4805c85ddd40010080006b11d5dc803c08085a30071ac80cc080edf700018c8266080a715008bf0802208b732f00002481700807e71001cac81b008258d90001ac800605fae000223737ac003808080bd007bf480403b8944005a08093dd0009a8817c080753d00bf0080760817c59000384802a081598f001ec0801408003b30b6cc88064080518f000cf0804808004250096c08024080092501cea8801e030da40126a4dbd0001e092ee8500000c8026080a5e3005978800a08021c7005e8c8084411ec4000e0800b1100de108042080509f001684803002fda402560961e002300bedc0005e0a563c000608072e30018d88012080019102d39c800c,
  0x294c6c00141ab15c000416bd5c00080801f51002aac801e019bc800521a9724000e01cda8007e080bae300ad4480305acbbc001e06424001a208027d10c0bac8176061a90049c0800053080017f1edf6901bc0811b550028e080140519e8004207238c002e080555b005b68800808046cf0019a8802a1b3d0c001c080cdd90012e4800202d2f800663e728c001c08002f50065048054d01b44000808216310002cc80a2080120d001af8800408003a1820dd0802c0368d800280fa0f80006080061f5f334c801e08008f9002340800e08a18c100004c804cd08e4c003c0804f870006e4803e04d19800ee028d9401aa0800b1b0024a8800808001b7b3a5f880520a8bac0350080b56f000c0481c2d544f002100b897000400802d4d001350801e13c6ec000618f0d8005a08017d5043404800e08024410077488010080285d03fb888008,
  0x8431150000e0802a30aacc0036080f40d0010608064024a08000e08002596286dc802a08025970245a880120c12f3900000480b408005a7007d548060381244002ea25ac0001e04a9f4006208038ff0088c0804e6c6ed4001808002bd01391c800408029ab01d43c803c035604002c080051b01bdfc8058b16f0c003c08007f70d4f9480a808004d501bbf4800e0800aa90fcc0880641251c0002a17b2e40116080349d011d40803c091918010c080018506045080086c51a005c2080019103e9dc800608014e7009cf0810aae55dc000a0804b1f01c2188032080f7430004b4801808116b3002c6c800408066950017f4800c0802065018ec4803808007eb01d2cc800c15d5340010080060d00570c80aa0e1e68015a106674004e0804919002688806ca9ba5000480e34000074080ecad000298800c19eb00000c0882edf0000f8804e10abe400760818efb000ae08066,
  0x2379801980800eef004a9886a203e4a4000a25044000eab5a6f40012080233501438880440800647090c40801604614c0066094c9800120665ac002608002a517bb28801c08018d71abfe08050026000002205de64000c0800565088b24801e243e88000608013d5001734801e01e1e000320802e2d001cfc803c0800445018d1c808a09d7f0000c080c881004948802208031f70009b4800e1cce9800280212b8000c0871f630000f080aa703fdc000c08058df00567481a2080003b1cc32084048059b80394cbde700056080cf9b0002bc80180a208c0006094bf2d00002880360800199ae8794801c080e2bb003234803c080120d0081b4807e036c30001808026d50e2bc08048080bbf9000390805008013670070f080a0080102b009750801822032000021e1964000c080043f04cb4c800a5a4110009c06a908000c08001250216608020,
  0x800c610016a48056025c88006c08001b1b7440080100df9e0001205ea34000818ea5c005a26da18006c0e5be0002a0800c9521b86c810208004d5067118800408016b5001d40800284c2bc002808075d900066c8006049b6000b613b3a400e42f6d7c00a0b316cc000e080130d0826308012080023902c65480160de48000240892df50000788098838cd8000ad683240038081dabb000c3481e00801ee3003a2484f8080062311b0ac801c0a32e40018bc07240048080031300d65c807208006a3049f38816e056ae400b047fa7c00482c3294002a0806ebf00326880100800035080014b092a19005408000a369f570805a080008b080020b1b6c6d0044c7da8c00101de68c001a08c07810000808054082d7010004e88052083a2e90005dc801e0800fa100886880485541480014080acab0023c08010080138b2f7720802a14df84003e04a4100084,
  0x153634004007fb6c0020082148700008c800c080065b032fe480120801a05067ef8801602d3e40030a1b4f40044c8dfdc000c50b66c001e080055d59033080340800a3919e198818c0819f430001508006083010700087c800e8433f800420e98c4006c0802333000dc481660800acf122be0800c1a82a8006c0800e57006f9080f2080138b000f5c85581629d40048273d4c001e08023c5000650804208000c1080015b01fffd00c0026b4c004608001a3080035900bf410018093270005a09fda8500000c8014080462700173c806408001e7043d7c8018039e1c001e080008b11d300805a080c1e10025d480902c23a4002608012d100316080540801db71595a8801003e5f8000c08048ef008a008066080664d0002f480420801bbf004290802c99a208002e0c0ef40018080ebdf0067a4800e0801cc9000b308064080194900f76881b2083c5db00067483462b53180282080310902b3ec8138,
  0x57384005608004d500d940801e32db2c00f003fc74006a03c4b0000c08001b704d868800608031ed07ceb4805c2e07fc00280807e0500f5dc805c347ffc015c0800e3b00139c801c081013b0004bc805c286b4400d26d47a004620937040094080dcc003608002230329588072418cec0042080259f02e9208026088c4c100002c8030080017504630c8052080028300c9f0802a0deaec003210a0980046080042700dfbc803c08000e902c70c8042bed2500030071310003c08357df00055880380800dab045328800a080d29d0059ac80da0801df9010c408024209b180088054f1800260dfc0401000c06cc011a083e7e3000618802c0800d69001390807808005953ac7208024080045d003ea8801803cbc8000a08003c723d27c803c0803bcb000abc80aa0800c730011d8803666c364017818fb7c03063b5fe0034808004450d4e5081be,
  0x800301010e24802c757c0c000c7a5dec00120806d3f00cf10800a03adac001a08be78d00009880420f5ddc01da09dc6e300001082440800653766d8882780803dcf033ce8807c06f000001208014bd1cdd0c801e8c8860004408001f7014938801e02022400700917ac002a2fdc18003c0959d00042081dd77000384800c080065519c98c80120a0b9000020486a403400870b5500002480aa08a12800ae08dfec00608d73b4001c08000df095f348008050b54000c02f11c0042080068302d568800a08417b30002c4800c080022d0084e4801806329400f6080043f0386d08026366c140010290c7c0032253580001e0761d400580800b2900306c8098276b0c00120801349088fc0802a0811f6300050c807608455d5000300813e0803f410047f4832417b734015c0800503003e7c814602b0d80022c760740024,
  0x801b55066be880260822481000094800608001df4b2b40801e09eabc001c0389040032080dbcd002f1881fc020490021008021dd00075085100800a7f00759080540800eef011898800e0b222c0046080094d00f7e0803c036a9800020800cb300cc2c80100f111c000e1d3668002e4673dc00a408024cd000914806c08015b50211fc804e0c93b0004e0800737050fd4802a0721a0008e080589703108c8020dab064000a080004908002ab036b71002c0c62d8006408058ab00e7f080c0b6cd30001483763800180801ec70017a880cc0598a000420802ba9000ecc805465c294000645690800300a97a80076109f8c059a08028d905f748804a1d6684005a08201350007a08268080c857002cd08024080135d002f58800e01ed7c00040800e2702c8a4803e08000a7080028702a4b9004608001df034404800cc5421c00260278f800183dbb180022,
  0x805beb0003b480204c48ac0070a91db40024048114015876981c00168df6c0000610c4940048080521b02c4e482100ce07c058a0803b53035e1080060800c9100cd0c801008001af080032b00b965005a08040a30011d0812001f6b00014287cf80004080022367242080140810f190001e8806410f650000c08006a10047288008021418000611d4cc001e08024c50443c0801808006474356d0803474eb4800269395e4006c089d640004107c4c001a08004930097188064080003511670080ea094c5a500002483660800d1f002a6080440b4818042c080026901b0808046053f34006605ee78003008008710034f8807a8f47dc00580803481000744801208045550138008024080032900cc18801a081f80d0000dc804608308030000788068080055100f1d88006081afe70001f48016aed470003840a480001611088c00082ddef40016,
  0x8161a5002f948030c192cc00540affbc002608009f7001e50804808003e54dd4008076080078b03195c81ca08060d900e0808342080636d00086c802a0805c4d015188800408000970800269089e2100062376cc004a08059f30038008042428dd4002208000c5027138809c080150b070200801402d088041408015d70073d0800a0801c990413c4807212d668002a8983a40072b6ec80000604ec84000601fe78000e32278400600800089497adc805422a084001c08004a90add84802a5c67d800a808053150011b880920804e0b005c548022080030503f36080060599c4003e0802149000c58800408069970003f0803002ceb0007808000c518ffc08030081e2290005a08078398cd00266080253d034d9c806a02a9900044080438d000ad880180803a4b00042880100cd698000294799c005e01d298000e12e35c0034080028100909c80d4082f19b00076480c4,
  0x80079d044b98809e0835fe70003d4801e08119a5001310803c126ad80094080052900387082f4080125301a9e880121209cc00620d2820000c374638000caed1300028047fa0007e3ba7a400020800185978e60801c08000e322f3f8814c0805227033b90802a023da4014a0c2098012608058b50043f4828208000bf03fcc8800c08018e5000e00801c083c827000348809608c702d00003c801e0800133c7ea20800203584c000c391dd4001c94886400d23d477800aa080453104c9fc80520d3c5002ae03f91c001c30a98c0024080f2b300045c80600d66140140081754005e022de8001e0812f970000fc805008015f706192480240801bc50538f4814e0807a7d00e4a881222b89ec002e097d88005c0809509004b80802a08006f700380c80240800647002c248022a268a0007e1e279c00120800083319680802c0aeb31f00000881a2,
  0x5cf1c001e08005f3a253a0803008017c9008640802c08007b50180c88028027648000210e7dc001247af10000a0808f4b000d74803c08c28c0048080066503ffe48062080035f68b93081fc08089110013388032063c04003a310140000e08054c5001e048006085a4fd0000588016080004716632c80300439bc00360827d790000608084080078b03037881e808004a3012f6880b208041590061bc801208000b5080013d0ae3c1000208029230c04f4809008b2440082085cc5d0002b8828e2c2f44005c0809a7f0003d480de9756e8011e7bacbc0014c79c0c00220801b411f0e60802a21abfc0018080008b01a814801a4a3ea8004e08039fb000a8481560408a000ee0a98a0500000c836c0801ad7004fa48018080025f0e3c7c801a0808015003b18802a0809cbf0001f48022080d5490009f08038081d3cf000140801e0809743006a04808239dc80005c080202d01988880280800b1b30ed188078,
  0x80164f000dfc802a0806a870089488028026b08006c08023c9002490800206431c00100802eeb0007748048,
]

theorem S0 : RSFrame.seg 52065253000000 52065253997834 0x410400000110510114005555104500455514454410554505551455154555551554515555555555555455555551555554410551555555455455555551555555555555555555555555554555555555555555551555555455554555555555455555555555515455555555555555555555555455555555555551555555555555551555555555555555555555555555555555555455555555551555554555551555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065252991808 0x0 D0 7553 = true := by decide +kernel

theorem F : RSFrame.finOK 52065253000000 52065254000000 52065253997834 0x410400000110510114005555104500455514454410554505551455154555551554515555555555555455555551555554410551555555455455555551555555555555555555555555554555555555555555551555555455554555555555455555555555515455555555555555555555555455555555555551555555555555551555555555555555555555555555555555555455555555551555554555551555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065253 * 1000000 ≤ n → n < 52065254 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065253000000 52065252991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065253 <= b) (hhi : b < 52065254) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065253 52065254 RSData.cov b hb hlo hhi
