-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065354
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:59:34.221645+00:00
-- url     : https://prove2.me/submissions/fb17cdb7-25aa-4db8-88ee-8f4ff198873d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065354. Every even n in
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
  0x4e5d800dc0802ccf00c630817004e610007208001b1743ef480281d958c00f6bed2500030080166d001530801a1b15a400280800d2100843c80380613dc0052093b58002a04c7f40056080033bc51368803408c08ef0000908062753cbc006c02c2940682080b7c100051080144849e8004e020eb40012080003b32ecb8804602196c0054080092b019d0480680804bd901eacc8010465d74004208001250b9640800e0808aa300067480420800f29008b60801e0a18c4001e0f53480004080004f177a2080080804f8100b5f0803a7342a4003e080109d37c0a080960595cc0016080035f11b8488006978a74000208001d3080028d037d690028030df80002061f24002202916000660594fc004a08044ad0016408078080107b002390802e01d2a40018085f3c300006c80300859d5500009c805008009ad2ae78c80460a54081620,
  0xac798015408000610800065325a1101f4080062b1f17e8806aa364340192080056507b9f080260839e93000154803c08002950131b4801e08082810007d0800408004550148f880c20804c8d009b9c803608041f900303880e44dcbf0002808005771a72a0805c4bc9380010086a78004809d2d800205dc9b800426bba2c0010081294300036c809c08085a5000b04830c08000c724183c80200c3acc001221c6e0005e0803cf7003d8c811c39f034000603d120007e0490fc00e408063770002b4800a397758002c028070005208422b30001d4803208004c10248a883940820c4b0003c08098874730000a921d5c00324f0778006a0801f9d000cb4802a30cc3000360c99e400140801d09000e448042020fa8001608003f5012eac802a2b2fa8003010c2d800020801f7b05272c80040800aab00180c8048b280cc008639c31000e4,
  0x592b4002208001c198040080020bf684004e080026500c16080480804ac5010510806c02ae7800240813c0f00133080160813f6d001be4802c08012df1cde5481b40800955002cc4806806118c00240bb51c00dc08004690160bc812609eb08001a080118d033cd48534085364001c9eda2c0012080015d08002570c51910002080512300ed1c806c0800a9901799c800408001b70147848044086027d00015480401ad78c00620802795000d008010c72420000608003370384fc803608015bb14dca8805442ec40003808013ed004690804808018df16d14080a2080582b00caac80661f9f3000460ab99fd00000c8006080026b016d2880260f33bc005a080031d00866881603648180012080024b037fbc801821aadc003008001df0506f480660800e21022f68802602182c007808009f701142c8052080016700c2288320080004908000e5048569002a08006fb007fdc80040807dad00027c800e02c6c00084,
  0x80940100b4d4802e14c7d8004e080033701aed480027d1fb8000a08281c3000384801408162ef00017c80780800407015eb480580343ec0212028dd803cc080040f009a6082580800ffb0457908028100001d08000351748a1002c080009577e258801e90cfec0028a389e4001403d83400100800527010a7c803e08091510001a8802808c748003c08008e90184b080243000003080001f808909007401abc000240800313448c4880360802309001994803a087039d00019880660801b2f031a7c80320daf1800060d262c0018050bc40094080169f00516c805a08010a5040cb080306e6e5000180e94c000d80800c7723e47081fe0eb2e402820808ba9003d50840208000df080011b18a8cd00420803749010f3880140808b21002020805e08000ef08000fb0b0a6d00b008090370001fc8054b012bc00360285b000160800ae79b969480680800f5b01ae0480360866a80024083010f000080800a08765770000248014,
  0x4a73640246081098b0003e880161d63f4004e0a7940014a080003d08000430d52dd002a08002f50c3ee880384400c800a09567d8005c10e910002208000df08001cf0127ed00380800ae7495f5c80521bc4080260080064107064880c60801537001534800608007790a24c0801808009d9026e90800c0800427b93ea8803a01de140054c521f4000c080179f0010d480780803455004bfc805a01a2e0007208013f30068ac80560821d49000130801cbe420800660800c0b03a26c80080800a9f134e54806402f7fc00664dbf0800180801471012cd8802a080374f00102c80260806c77001348814409b650010008077f900081082900817edb000e9080c6083091d00005c800a0808c8900093080e4080101f16654880180804d9503d3c880120802b99001b548008096334001608018b900514880061e14f40086082bc2100092080a0080083301146080a8080125301059081b007a73000200964f0001e,
  0x65e510003008001010165d08012081bbf9001bdc802202b6c800b408001c91623608038082808b000070800c08039b3049e08806408003ad152610813a08119e100218c80a60816d3f002670806c0800b030026b880ea20f8d40002081adeb000760801e1e991c001205f8000088324f90002c0d22780034082d8170005d0813403ad98013208304cd0000ac80041bb3c4007a0ae905b000008800601d20400c6080024100d6308060a87e500094a3ffc8007802bff80002273434004e08009230635a8824412981000de09903db000024800808003970104e4812a08000f1080011904029100f808001cd240d408172a83e4c000208007370085e8800408002cf0ab930800e88180c006a08024190671a080961eb58c0044bf3ffc00240801ab1006904802477d254003a08001390349988060571ff801e0084ced90002288056138fdc012003fde40114,
  0xd05dc001e08d7280010080909b000bb88008073f58001e431e0c00220801e710934c8808c082973d000740804e0226b4003c2343bc0030091757700003480223bac48004206cec4006e0800aed00f6c8805e18e49c01d6c81bc002f8081d8f900027080380aaa200124233fe800360800bcf9ea65480260801f4908ae60838e0802e2d0053c480a208003771f818080060800397275f4c80020819b0b0000b0802408026830010e880520804f1900279c8084080a14100411c800605c31000180800e7500234080600800dff1c1280800202173c003601da50000a9dc974006808027a700217c802a080008301b78880b4032050001203b62400660805b87002a80800a080001708004431cbe35022427e71c00be0757080050083c3f100005881622a3d6402ec06695401ec08007610065ac808c0801ea100e0bc8016080637f0174f080600810e7f0000f08020,
  0x222eb00030042b30005408022910007888004080006108000ad06b64100601ccb00001808007130c7e3080060844f090000848026080102b001ef8807e70593401420801b3b19b79880da08014e700c7e4805a067910005a8c48d4000c0be6cc001c087410b00018c805c45fc7c005808000975d792c802c0b2b0400520287b8018e08004cf01ad2c8124086ae3b00009c81da081f8490009f0829009a310007c15cc48000c1e10e000500adfc000c008007cf0097c080d0d6aa60000c08b826700004880020800337008474807c08010af00984c8048080001d712f14800e080ab010092208060080082301b2608030128ec0004c08007d31b6c488006083401f0003fc82060800e6b0085908064108fa800680230d800760800355004f74800213c438018408005ab1f950083b008000bf08000df06c261014e0ba80400600814a29001df4800808407e9000094808e7a99b800aa,
  0x81aa4100009080e40801f67093d688008301358008a08023c9001594803408017f3010cd48030060bac000e27dae00046bf715c001408018c10052548012080048b02d98880340ae4e000020808e250034dc80540cb344002e4e6438006c080091d5d5580802a3b14d400e4080474b0076ec800c08001a374efd481d0080283f004d2c81261e7d6000a608097430095f482480eb0f400e80800d5500c05481fa0b39c00046080217d007cec80322e7e3000280801d75000780801e08045af009bdc8012cd76a0002a0800f0703627c8018080032b030aa48014171ddc003c083a68b00005c80f0090404d00002c80cc081962d0003dc800408004a90253bc800608022730007b0807e139a64001201e750004e01b60c007a0812e410039408024080360700047880340800c6d305250808c08285d30001188064080125f0cf3f0804e08005f300bbec8390080010f14678481fe080771b00e71880d4,
  0x80008b080035904ed6900c608112250000fc817656be700406080093501422c800808002c502240c802807e8c4008c385a540070245e74007402fa7400a608016930101288060081d8730014288026080dae90002ec8028096cced000024800208dbf8000c32c360001c08004b100ebc8807a080052724badc80ee190ed8017008011a5000da8802808003fb1974d880240800ae500156080ea0391a4043e08010bb0588308288b48f40008a080001f0cd71c800270b748002407eca00072080585d0004b4801ec54bc0001608000710b33f4804a0dba00008408000bf09e4f880180801b59038bb8807c100001f47b0b0802a0805d5b0008348018212814005009083ef00002c80460801f85000ea080243eb72800c81accc800640800959018d8080140800d0f0084f882160242ec00fa080063d02971883260abe8c01ea7d7be800080302a800220729cc002a,
  0xc63fcc00263b0008000416e66000de09cbd9f00000c82060800329086078841803103801b00806079004a58808a08003290150cc800e080189b046bf8801c0491a00030080001d286e00800c214d580020080762d001af8805404d50000240964580010080069d0430f880365ece540006080112703e7608068154b1000040800083054738800208a4a2b00006480960818343000a288012312b9c00c002086400a2a18b100594cfb1880142080245f01f32c803c032ea40020080ffc700119c803601bb6000600815589000520807e25d35c00c608004071063a880640847599000150811c08000e508003e50350c900160802e2500b28c80060802263005460802a0801a2116a00480560800dc9001820803c6b48c8001009578f7000018801e0806c9700a074804a080264b026488801037ebe800361b273c000c080204d0c42fc801208004cf005310805a0800c0706b754802a,
  0x80ae9b0002d0805acbe04401160831397000110803608007ed00200c808a080732b0086b08004080cce50004f88044080016100d9008084081f37b000128829ed67ba40120b3ea4c043808005572d04bc806e08006230aaf90801ed7e57c0034080022308f274803c03e67c0030080094914021480320b8370002a0860fa70002148042028988012a08029e9003384801e04d2c80032080017f0b110480040800cb909c7ec802608002d7036290801855090000280807967001dd0802c12b55801540801df910a670832c08065b90231688474186cd000cc08009c702a77880100eaee800120e80a400660d3ab80020080a63d001718800a0379bc00a8080006d27cf5480622da2a0002408003b904c07880100261d8002a0824e8300033c80423d6fe0004aa44fa4002408003130939ac801e0288380004080004308000f103c90100960802ba9001dac802a08003f504b4808006,
  0x8092c3003bf0801ebfacdc001c083682d0007448002083f6710000e8801c080015bc599a080b40252d800181000043497b0880c825fd4802c40335f0013ea2dfdc027008001cd7ad8448126282208004c755e500018080001108000b521ef410050080e3ff0006a0806a79af9400d8080009703d5cc803e08325810007a0801c18a6c80018033a38009608005d101b96c801e08595000440800515141488803a080022325cca4800e0801d39002d0880100800eb100a0c8805a084afdb00003c80e60803e65002918808450bf300232173634001a0804a4103dfb8803a08026d50519e480c8066acc041208059e302391082781440a000160801c3d002a24806e0806a91019598801e08016690030c4801c7949dc00740eb8c4000a51b838000c08122e70000f0803c080004f167e98803c0358e0002a08003290093b4800208021e5001da88022080e6570003e48002080016750c4408028,
  0x69c7800140800e350061c0804e0813799002f5c801c08000df39fabc80020808465000418802a08022bd00c33480a80800b2d002a34813c0801ac90f2874862618e3000016080bd0d000b9480380bf11c002a08005d54df8d0800a02e86c00300c885c0048813dd4006c193a34004a083da000d87228100022a0e8dc009c04c2fc00620802777030c10802a9f734c00280836677000294800208054190030c8801264369c001808001b701c594803671dbd8004c080042d021ab080180804ded007380808408001252feab8803c080002f080013d04b00100f80801387012c7082220801b050065fc82ec8dca440128080194902e4cc802e1ffb780092080055d2e543c800a080b48b003ed0809005a5d000080815ee90016a0806a080241901e6b4802a08267c500007880080801f1b04b24880460270b4000e739700005208028bb07ef0c80180800f2901062c800208018710077d8800c,
  0x80ac7f008e44800c03b184004252b9d8004a08001fdcef69c8010080452b0004a48020094ce55000014800a866eb001f4722f1800d606b7fc01f2080bd4100073880f80809161000f2881e40240c000600811069003c00800c0800fa700f4c8801a3402dc0022080013d08003f502e53100020808357000d9480240a7954000c089a9e500007c802a18fb3800e40802717058eb0801e04c30c000c392644002e08001af1a70c0800e080e84b00083c801c473a54002a082c23f0000d881fe08559c0290080087115e5dc831608000470800329045ab1000c08007d301cd5880b602e1840036080614b00b5a0809a040cd4002408011a7008604803e7969b80036084fd5f0000bc80a003eb8c016e1e45600002081437b002ad4800c02684c00060804ce703f2c88084080d603002690800c080061f3fd3188022080013908001df0c5665005a08000e50c07e0802408200dd000108801408006d300f1d08064,
  0x81f9d3000b04804e0c7710007acc9afc00400f97bc012216d9c8000a08002411194fc800808005db006ca480301aa20c00340289440008022ccc004e0810c5b0001c0801808050c900407080ba01abfc03c6080028d0090d0800406e418005c0800e9b00d1b080662974dc000a091d10001e080009d08003cb01992d001a0807d1b000800804608000b3049164807208013f90336f0803e080132d0e8a8c80f608001a503b67880b8080316d000978804e3ec03402960800043152fb08028080022d173fa0801a08067bd011224800a08035a10030488090163d8800060800db7003e94805c080358d002e8480c603365800221d71ec00420800b931a81a0801e221dfc00360801051006af8800608000d301dc7c800e0a05ef5000010808808000c102ae4080186a5b1000c608000650800097040be5001e01f7b8004e05894400f0026124020008b1493000094800c6ce0fc0010,
  0x63c6d00004080f94f00010880080816a2d0001a8809408004c701f77080140801a17127168801e020c2400120d9528008e0801cb504f9d4802c04e394001005b734000c08028070038c48012081ed31000078807804bca8007202c12400504239ec008801a34c00120800347503c70803c08011ef0873a8811c0800095063c8080de0837a95000044825801b98c01aa1c2640001c08127a9001e48800c080008b08002ef0da0710018226ec0007e080014b0800199020b5d004a08087cb00a3d0803a3eeb9c00089bdc8c007608000c71de8c0800c06e3e80030641688002c08010f100551082f8080015d08001910dba8100b0b01fa0001002dc00004a0855e130002cc80040800397005dcc80306b1da40036080c82700211881b6680c3400c801b16c0084084d509000034800a01ea800006059394006e08001af01538880640801e8f002fd08062bc6f440070,
  0xd37ac015224a67800de0552bc0052080000b473898801e08022a3007344800805e75400223d5e580132958f44003c03195c008404c1c401c458234c006c083565f00004c81980800293080062b00a475010c22dab4011c080043f05c494808a4d9db000ac080807700e328806034f938001403dd90002e24ea540042080a3af005730800e08002e7184ce4802e08000350800089234fd9006661f6a400020dc2e8004e0800dd501150c80ee226d70001e08000d312267c8048080138b116c1c8002080122303cac0802801a07001da038154006e591520041a0807c1b0009148004304284014a0805f090021308020080413f002d70805e06b0640014081afe900149c8006080064d006ee08096080298f0834d4806a6b1a20005008006ad0427c080ca080c43300020480120802a55065fb880320804fdb0003d480340800e9b0eb194801e06f4800008,
  0x81eafd001524800e08060cd01cdf88048d1ffd8000c7904e000120801ca50155cc803ccf89240018080387d0278148004205af40014096de4005e08009ef1f60988020159e48004e080059f012fec801e0805cf9000670822c0cf708000e0809af700031480480801e8f0738dc80060801d41005500802a021ac400120801f3901a518800408001013b5080801a01aeb401300801af3007b54805a0c310800244d60700054b3da6801e80805b970179788006a62c5c0040c43734002408079cd00f9cc801413e1b400240842e150001b480420e28b000540842935000038807e08022b7034e048054080138700b30c804c0808b93004ca4820608972b5000040814e03509401d613478800d8c5c7f800f4c31620000608008bf10b654805441c49c00260870ecd0000a0800c0805c2901dac880120f292c00120805da3014a8080160800ddb00bbbc803c,
  0x80109d032b9c809c03a15c00520800e5d080f7080322445dc00522a895800140871d05000160802412fc5801b40bcd3001c8080004308003370619e1005a080014b00fd5c800e141250001c0801e250020b88014019a30000c0324f800060809bdd00f064808a080025f25eb788064160050001801e54000240801583012df8805c080002f103c4080b443b548004e155354037e08166a30002c080f6087528700007c8070080092fa6ea8c80ae08008530f7ba880a808002dd014ce8801a09881c005e906fa80020080346300045880240800df30208f080be081f00d000294815c0814ad3001e248114089371b00002481320801c3d001950803c080010101d53880360267540032080005902b718807c08025b10e62b0803228b2b40036080012500ca00806a0c879c000208617210001b88084142de00060083d5410004a080c4449ef8039c0464a00002044714007c,
  0x5f50800020aa44c0106aab3c8001a0c3a6c008e040e48029c065120007085908000a209a7dc00b608033a30038f0801208024790019ac805a02c0c8001694f91400546a2d740074080240501bb1481f04ae05c025808000530808a480362bb0c00056151e040036080075500b438801808001a501e608802808005d5036348800e08a274003008040bd004de4800420775c000e08b925b00006880a008007ed0084488048080366b01a0b880360323c4009207dac8003608015b5003d8482264673d001b8821480004e05af5c00460f0738002408000fb015690805008030df002770801e17222c003c1277ec0054030acc00125e10f00012080064705e9e4800a0baee80006080018500960c801208633f10000d881380b8ea800d801cdb803cc080fb4d001ad0801e45642c0014,
  0x7a1780008080a2a9000b08804c0800971006f3082841eca180094125ca0009e1f7d5c028c637554020c08004090089a480425ab270000c1fff58006c027ec0000a0800fe903869480121968180042084f87300018c800808030e5002c3c80060fb528000a03984c00f6080135d16d928802c0bd1100024084f680004080015d05844080600843f4b000480804e088fb61000084800808031190182a4803a76f6e002be139fd400860623f800400804bbf010b7880b0080eb390008f881d4081313900025081b608005f300b2fc80225077e0009608004ff3e067c801e02bed80006080631d003e1c80328b2ce8000c08016c311e690805208030550041c48096080029308002b3007321019a0cfafc0054067bf4003c43694c007039b91c000e070bd001a201fac4000808044bf032f3c8004080bdcd00015c809c080031d2288648102,
  0x801ba7018090819a080493700f14c8052028c0803d20847b310002f4802a5128e0000e265dfc00d6121fc8002a0802b4f0330cc8026086e4c7000038804c0818b270004e080300800529002dc080140a1f0fb0000088016080b01b0089dc802408004cd0534e4809608034c900043880ea03aca4003802743400583442ec016a08000e53e6750801239ec8c000c080457d000eec802a4c4de0001c080032b00d3688008063ba800420801a7b00ca5480a008045410003b48024a80f0c004408085a500040486d60801c8100103880360816c87000174803830d8dc00e2086151d0001c880542e9fb0001a080143b047adc80a608003cb00cb70800c0803983006be8803e081fbd300019480108e812c001404af74001e5acd78005202199c00122546d000200810d2700017080949b89f8001208af8d1000024803e0f5e88005408009070038c0804e2a3fac0016,
  0x800043080004f26c78100300809fe50017e080780803ec9007a90801808005cf00da008078087d46b00007080281a33400008139f70005a0800259080028d00ddcd0016254bb0003c080139f007ae880920803a51049f3c80160c046800022343a4002e0bf9e8004205e644005a30f690001a080043f9ed52c800408049ab001bcc80680801bd900455c80063bde9800b40802bf3005170823808002cf027a80815e05a4540402080083f049640806003fa0001b624fdac003a363c60000c08008333458b880501cf4d8001208027770012d4800a669f90003c08002870083b88054080031d006ff080420803eb901cb9c800c0804fa90359dc801e071658001a18000400780241fc001003ef4c0018080077302219480542d0c84006c0936fc003c04acf4004e08005ab010830805c03cf28004809abe80060081afe70003f8802808021e501f66880b4,
  0x80020b08002ef040261015e21df240018080051100826c801e080384b05d1b8801c556680003024276000022a63f400ca03058800bc080006708002770781910078080181d001d6081f2b7b05403c40803d9d008b2c80260815ed1002cd8801c08000679656708002080025703109c800a08003a10085988036080014b198d7480120e9e9800300833a330007f88020081544f001be8803c465c50000c080a2d1004438802e32de94006e080005908000a70fe92101923669f401c80c318c10000048160080274d00cc24803609e640000606758400300800977001c748036080015b3ded08801a16ea3c002a082d20000c0806139000ef880c0120808000650891c0040372c54001808000c1015024802404fa9400f00804bb300b304819a09bb3002f201ab8c00360803e2303f8a0836c125dd80020080363500101880400246d800ea72768c00740815e350008e48006,
  0x8092d5001d508006b6f6ec018c081832500053c8034093545b00000c8012080002f08000e3051ae101d008001f32e75408060a24180011a06ca9c011e045f30012e08000e5b1470c8046080028300d1888048080e5210001f88002079c64001c083c24d00009c81ac5f36ec023808046df0019748036080011b025f38804808000e3011e088068cfd6880078206f3800a0ad7f18009c4c6ce00006033aa4007a08005930800683003fe1003a0474b4003c236d2400361fd7a8000e0a24240024082187b0009dc804e0ed95800fc08004cd0291b08132084d18300015480cc02a26c000447b764002a063a380020080fd6f000388803c02150001740801d1b000c3880be08039eb004aac8224753b14002eb15cb8005604b9bc0120091d1fd00001c805a08025b100fe08807008000350d2138802418fe70002a0b06dc00300deabc004e,
  0x9001f0006c0801039001348805a1d431c0090165584000608d874f000068800408000df06ec70805c0803bd1055658816e02559400fa08016d902ec9880120803b2d02837480183ee92c0026080071307eba88018dbdbc8001c5f7d8000420cf39c003e9d5580004602fbd40246d5fbe8003241bf6c0028080016f08002a5025fed005008002bd03c5748010614634005008000a301beb4804802a9f4003a1c3a7000561eb524001e13c73801122077bc00181d295c042c080bd8b0001a481080800ad900bd6c801404ceec00c40800335216984806e0800a3d0029e0808a04747400820803e8700a998807a080050300a154803a3161a000f2c7072c0076080f42b0001b080d80586200026039a24001e0ab3c8004608297b90000cc8080080067902993c803a087aaa90000d88092b65de4003a08000830800293074d010038,
  0x2294002340800101014af8800c0eaac0006a2a501c000c080b7a9000a7480300a82dc0012080008b08002770e8111006608030fd003714802c08007db00829c816c14b9d40084080026bc835d4803203ccf8000a0800107080015b03726d006608044f9026538801408000b3403d608024080099b0017c8800c037a00001629190c00d2080040f0051f083a808a382500006081224465940106020df000a401a5d8002208003730130bc80020800407010900803031b7600126034afc005a6648a000f602705c00223b2a100026080033b045f7480280785dc000208aef000640800c4100ca98804408002f5440480800465faa80072080108700d1f4805a2724600066c324cc00022cc89000420800a99008ddc802e08000ef1f1b5080ea120bac018c0800455031d7c85960b302bd000008800408010af0be59080025d34dc00160468600008,
  0x1a580002c021e6800520800eb900aac4809e0800355013b38804208262c10002ec802e080048b00a21880440803235085420806a08055e700b91c802a080135720dbb8807a4fd08c004e080026b2438a880400803631001278803034dce8001208000df0ebf148012125100005a080236b0036b4801e2bfd10007e3197ac00300800971019674804e031e4800c886364802aa3f2b5c01c45fe37c001008019150b1bac80020dae480012080da770003ac80040800821066ce480c22ba4b80010080191b00bc588096024d14000e0292900202080021d07f3ec80380800d8b001f1c808408003d70226dc81f2080358d0013d08034081b60100052880020815871001bec8034b6ea64003c080800f002c64807208000957291e080ba08002cf009b7c80180800aedb095ec8006082f42900009080320808a0b005a7c800a0810aff000588807804a7a800500802e6f003d888094031e0001a0,
  0x27f3300008080047f0407608036029da400600633ec01ba08003d70800419008ac1015808001c10a2eb080b2080006b08002a1035cad004467ddec001cbf2f44001408317a500031c80460806ebf00028880364255bc00fc08006f1552a5c806c080283d01586483da0805bfd0014f8813c081dfcb0005d080440801c730565a880060805d55001124804008007bb27348c80080803b39000b2c801e080240b001bd0801605372400a80802bf9056d9c801408016a9275074803008021a10108f4803c080062b52d3ec80640808bfd0003b480680803b1100103c802e080001f0800061122101004808006a104ba5080080802abb002720800a072924002a080001d0a3bd8803208005ad1caffc804608374800020800a9f6366648010081c60f000114800c0800083243eac801ec6183000320802225011a1c80721066780718080009703df688020b82628000c8a754000240816e070001b880460dbccc00bc09ba7c00e2080002f06b6108018,
  0xd9db9400060801297005930802e93993c0020081d81f0015ec804e0310880028083fb4d000528804808010910cd128808c0802fa5003a4080160d4a84003c0801369007f2c80060d97100002412d5c001c08005f3026d54810408036bb001c0c8004bf53bc001a0800907008e3080ae3b21cc01260ec6980034080009d08002ef0f9d8100206a53400052080089b15fd14808c080c5c00ea0803d0d0004d0801e0c03ac0036080025127faa8803a3eeb6c006c0801df51af94c81940801d7b00187c841a080fa510002e0801013e5400048080003d08000e303f9310012358d7c006011c64c003c0803f5f03b28c804a0425c000040807b1d006318814c080007171dca0800408001c108d618803608029050024b480061bee20002c080d5c1003038801c080032b11fdf080840616080006080070902a5f4800c0831541000294804a08bcd000540dcfb800e8080877f00034880b4,
  0x4ee000070080013718e520808a0800f170195e4800c08377a100056480c267df5001120800161080047f01e7a5036035bd4c00261be54000180813589000bf0804608007cd68051480120356a000140807991009e38808a35942c002a1838b0001208009e3005f148102041d6803300866eb7000038802e5dbfc4005002c204000a0800959039be880840948f91000030800c080074f002568804a080006108000e90d732d007e08b79800100d63080012080952d001224807a70585001800303b000761807d4003206bb00020401afc8004863e9f80070126b58003008002e7008e088026413b7c002809ca6a500000c80a20800f0d38407880365133cc004208002ab395508801e1000cfb00111c8036a14750001e025164001e08079250035b88030080443b006408820a082e7c30000548420081345d002ea4800e0802513057e98802408005990211608012,
  0xacb6400286e7dec013a0f6be0002a08018e500154485fa0b02d1d000008805808001b70130088066464cac005408065fb0038c4800e0627380010cf74b8003c0a3e00002a2181e40018095fa03000024800e081b97f0006a0805e6ecfdc0080080205100d91c805208004e103b700807808004630a713080240806f9b002808804a0804a6b01f15c814205001000726fe55c00688229640016080b69b008b5080080800233022e40804c08028970022688014080253103e000812c28d0f8005401b1000606080094d2bec648018080092b70241c800aa9a310000c029928000e08003f10800419008bcd0096080e447003050800a1cd4e40012aacdd80006044eec0048080277300b61c8084080a033000aa4803e080064d024d4880f602b87c0094080052f01d8d481d01f7bfc00a808f9355000014803608007d300b7888010b734c8012608021e900a4f4800e,
  0x2725c0040081d1fd000da48074095824002a63d6c0013845a93000c6080096b5ed65c848a08048a103d650802a1bd0d400360800c8938d3f080380805f3b001d808040031200012e1dc11c00280800551026994805c0800b99004dcc8016080041900b2508014088378001c0811f8d002f70802002c030006a080005908000c563ea8502b40804771000934801c080094d1d9e4480180800df30052a4801e190110005008054eb000970806c08021590e2828803c0800329339d0081180809257000d5081700250d0009a172254013e0864da10000c0835008000df08000f149ba61000c080058fa28e18802a020534005808006c5017964803e08002e3027f28801c0853e1b00003080660ee7940024080177b02630480aa08043e1052be880f4080a2bb000d80820c0a8a567000008806a080a43b000e34800e08003c7025cb880644a59b000381ddd40001c1ebfe8004e080003508001c12592fd0012080ec6f0001988032,
  0x3c610003a19ac94047c3a6bac004c08237650000e48012080089f10f668800c08000290e55f080ae4e15fc00368dde180024080083376c7a080020b9b7c005408006fb004c4c80060800dab12680880d208000970b791c82160603e8004c4ae5c0006608021a1058b6c80200800a7f1ca6b480540830d7f0000a4802e031ef0003c0800a2188afe8801a85ac8c0082080002f080035507698100083b33300100364f50008c9f48f8016e081a0e10000dc8082c31338003605331c01fa08018851124488034080bb6d000ed0806642618c005a3efd30000e71c504001003561c001e081732100013880120837b7f000084803e3871b8023808a34800ce080006b05768c808e08004ff280230800c080013301d11880240801021140f708042081092b0002ac802608002c500cc40801205ca1c01ae08005bf03bc40800e91b4e4001e0801f850350d88036,
  0x80016f11136880407aa31800320801e6d004d2c80544de454004c028e8400aab03e90000a0800043080047f066ec5000e08002d701fc0080820805ced00c894804a0804fdb000538801c080039719dbb080200805e3100157080300ada7000e8080014b08001c1019ec10006080137b01dbbc800e080022d013ef880340b99d000420920f403e60a16e0002808028d90307b08014895bf800360806409000274813608049e700c51083cc0800ae5017cb880b0080b6570025a8800c0804cfd01fd8080280800727860fd0803c080266900a1e8806e08081b30002ec80c4080607301c7f480060802c0f000a38800e218f0c0004080045500b0dc801e080316100cdf880620250940012624200002e03f5f40014080022d061424802e0800f174228e0800eb9c39c009604dfc800b2080024100f444801409161c004879cc0c0082080834d001f0881041af9b0009402b42800560813b25001da48216,
  0x8bef8400b40808c89006054801414da8400c60816baf0003f8807c022c50009660060c01ca0813c1500037081de2d81b400140ef17405020800b0308752880020800257c3b87c800a094d2b7000030800c047bc800500837409000718800a082cc2100006c80320802b3303b720800612230c0028087142300003c800e08006552a74f880180b1958004c0bb4a00060080002508002f53283e100080800133051010802408026150007e881c0082422d000768806e5bdaac002404a6ec00a2084bd870000a0800c0806f0d0063b8804208030c7000de4801e0b2fd80036308bf400100808b0d001674807eb9d000007eacef54006c39315c005602338000900801ab10021e0806403fd98000c05c58000840800617014868853408daf6f000030805461174801ce029004007808000bf4febc480e6080398b00799080780800a8b11bca0801808004a31888708024,
  0x5bea4000a08015c10270c08066080079d009b6480800806d0d0018f4814a0800517014120811a0800199150874803a0803eb900a27880c008039fb001d888036080124701dc4c803008000a317f07c80060801357284d6080140ce18800040800241084e10808a0800043088734805c08111e90004ac8222080071f0351e080400806f790068a0804e080008b08001cf0211ed005a080079f058890800e0800e6b2d802c8022059f70002c0800cbb0018b8807e081ad4f0000c4806408000f1080022d032a6d00ea836e8000060e5fd4007a08002cf0057808046080127d002c4c80180967aa900000c81d6080017f327ad880dc02e6e00036085d65500027c80f25a70d0015c082c9810002d8818c1964c001aa02a814010e08001d3121b50817e1aef5c000623bb4800141400e0006a04245c000e08064c10011b080100802ddf0009f0801202f9ac00447995640048080079f06cc2c803a0800fa7002b20800c021f180012,
  0x80076d1cf664807673f050006608003a109cb048026081ded30001b8812408001752430f0811a080f2db000174800e08001cd168880800c07e428000c26f5f000240198f80034028aa000d20800841580584809003adac000808002811e7dfc8034080166f004194800e7638280010bcb2d800800808b130108088198600ce80184060cf000c808072fd0139a081381e4b5000b4080043f4e4a0880e8041ef80032c96344021a08005a700636080780c5a30005c08000fb01f2888006083dae100007c80160dd7c0006e570fbc003a089e5000180803aeb0081c0803e2633bc007c0239f40060080073734b72c801244bc38021e081b13300016481000803bcb05f58c80daa636e802dc08004fd04aec0802ad23af4000c08bba650000ac802208002e30e26b0804208001fd61320c808008094630001948034097fd40012080006b03cc008056,
  0xd439c00d808000d3a4e034810e080123100622080160800df3026d2480300801a4d227f04804e080014b019b78803c08008f90259808050081dd970000e080180801ae30055d080ee071304004e0805eaf000eb8802a0800119150aa4800c3283ec004e08001a3137a908048080004704ed208006081559300333c801e080298f00fc48801a02af2c00dc08021c7031d048030080b7130014348050036c9400b20801583137fb8835c081ab790001908160080085d0053d0804e080ce930077c480309abb1c00320e94500004212e0801520807c070192448004080201b0144b4802c68c7a400480802ccb04bd84802a08005e709274080ba081c4dd00020c806a0800a49053178804a080033b101cfc806a080048b7269f0804e01e17401820e4df00006081ad430000ec801c8002ec001a082c68f000998806426b71000ec0814855000388845aaa1c24003c080007f0265448006080040f080061700462101e82554d0005a,
  0x32f9dc03a201d2c8020413d19002520ae0b4007408000b30800269028c35002a01cd9000b408467ff0000c8801e080042d08007c300373d0004080102501056c80320807c93002fe080360800ed104415c8018ae9c1c00fc0cea34006a08049ab0009d8802a20e4ac003e080ea110033288028080279d0554e8801ebaa044001405323400040808a7900bcdc80020398c8002808001cd011148810830000037ffde8801a1eed94004e080424300cfe8834e55054402ee08002a1256300820408000c51ea52880160800a99178adc80780ebc8c0012cdbf180018080003d0c45a8808a080015d080038f02fe8d002a082fd590007208024081ed3f000078801203999c002c05270c000a08049d3010f0880800303b800c6aec2e400708738040002080074f0aab28801c085f4430001e08030459e4000740800509006278807e2b127c014a59f1c8026416f600020a,
  0x8047c303a4a080382210f000a248dd3c001cc65034005a071ac0002a08043690071c4809207ed18000c26aa70002213c62c00860800acf4ae0a080040800c31004ae880e60f443c001e101590003a08020630b4924806e0bc48000be052cec0008bab72c00660800c5f0018388016091f0d7000024801e2d8c4000380800757007d90801e0800e1d03c0448034080002907ac4c804e05c9700188707600010e0583f4039603bb1800220d7484002a18fa200072086832f00002482121ce218005e29784c001408008c303da148076432c1800020809145000afc803c2ab2c4003a0804c6700b568804808015f718b1a880020841ab30003a4801e080152b00c808801808022e1004b08807c705ae000127167540044083be9f000214807c04f7c4002402b4f4001a0803a670410c0804eb30bfc0064,
  0x8002f503903485740840f7f00003c800c234a2c00961003680012080015d0189fc804a080025f464440801008004eb28afa080cc0c3768001244fb5c004408013670f1c84801c080aced003b34800e08342550000b8801608000fb016dc48038589184014e080c091000390826008008f911f2708084085ee550001788046081dc4100051c804a08055b7008c9880060800c61002bc480b8080022d00e7fc8018213a74003202f498002a080026503debc80d20802b310314e08024348a280076080a26b004aac80320800943d5a0188070080017f1f9758807208083d5006fe4804203de00005030a8e0008a0808f150002b4800a082e5250000a880200817a1d0000c88112098372d00000c8198081312900024c8452080011b025a00800c7347b8007001c3c800b00805c87010d9880a208000e303839c802201c86000420800edb003bc4805c0290fc002e0cfe88003e08101bf0001f4805208039bb058ba88084,
  0x79ba0801441229d000b4a33968006e03735400ba1523180046080009506005480440800c1104433c80b8392a6c000c2ad83c003008064f1017d6c80de846d2000a408005c903ebd88048c4619802c40803fe9000680802a0805917029d748012081b35300137880460801af3002eec801860da3400a80805e2700119480689aa8ac003c080d5fb00262480a075699c008c0800f7f0101ec849204785800180800ceb00f9f8802e086d77b00015c8006080753d0005a0804e4a89bc0020080047f07489c8034080d9b5000f548014080025f080062f007a7500940206ac01040816d59002e7c80220800b4702574080060801f0100918c80080fcc140040080069d002a54801e0989580060644688002a2b36bc00fc080061732552480500afb1c0208080121f00390c80481deeb4006043400400bc0800a210151f480480623a4000408216af000a5c8014,
  0xc870f000060801f0f150e3480ce0bd5d8003a08034a50010bc8060080017f08001850ad9650116771188001608888ad0000248024428c040008245bcc00700814ffb000c6c803c08002bd0427d480140822440018293abc001e080be8d0086f8800a7e399c005602ffa8004008003a11ea7b880060553d4004ab2ddf80036081f1f900040c81a8085691500033c8156083aa2d000090845608004ff0276548006083775f0001688012051d5c013869bcac000c0800d134f5f54801e087c1d5000150802009a988d0000108006086024006c1627c4003c0802a890037fc8136678ac8001a9fcc44004e1b04d800240801d4b000e308066080221b00224c802a04a0f0000c08002f90299a88046bffe2c000e0800449005b7081c25deaf4002a01dee8001e080081500995c80160905d3f000030802a052adc0030080018501158c814c7959ac0196,
  0x80207d0043e0800e0835a8b00016480100873a110000fc807e01da7801a00dad6800c602941c01b012113c0388080033d179cac806c02688c009c080004908331c802c0c78ec00780815eb30002d480161c97e8008a0800a750066cc80d2187a70004410c8b8005444e4c0003606f334001e0826eaf0009f8802e03bdfc016401f0cc0064830004003008060ad001b548042080018d55b7f8803604166400560319d0012608505a300004480cc0800e2700433480f60876f09000020804208000b52c51cc8028080020b1ea434806008001fd08002dd00d14d0018080181d0022a4801a13b6b800160815e21002d0c807e086ac002ea0ca74402e8088f3400101b68340006080015b03b010804e289a64005a03a1a0002006e1e0005221d77c00ba0e9538001e08040eb00435c80849744240044082d1910003748046,
  0x73cd64001e081a497001e00801802e110004a080c02f00488c80de14258002820801505001364825e080028d007240817e08d127500003c819a081a5a5000f5080d2352a1400344686fc001e08000b3217f68805a02a384000c0802a55003e7c805408025310534b480360803cbf0277f8800608159cb0001ec807402b70c0018080696b005a44807c02c0f400480561b4001289d04800303446580018436c98000e02726c00ac0800c5f002a6c800e0805c7d0015088184080215f033d508008081ffff000aa0802807cdd0007a01a87c00520801421002d18801408219eb0002f0830c04b4a8028e0871edb00002c803438f004003e08006d9015778801608121db000b6480a8235344006c08047dd0005dc80b6080025f08006c5006ae900fc0853df70000808028080022d012210803610d09400060800833001bd88030239e0800563935440010a1e47c0036,
  0x35238006e1b5d4c001008001c9019f8c802a0801d95005bc8803c080013910c950804e0800883010914800201b29000240832e39000268801e080fb47000544804017220c0030080346302f3dc816841213400f008015c5006aa48072080042504ea68807409c4f0001808004cd0037c0804203cd340030ae7bdc00060807685013bb080180801de11694e0802e08002ab00ca14801208041f304956080664768bc01b20800d6900119085224026ec00340801b730008f480320800a49124a60804c02b1880012080de9d0002348032045f40002a04c7d4001e080085f45e6b0803c0803d79001d388046295374006204aae800460800c4101095c80720801387009378803008002571f29a880500802773000b18804608000e5080013701a43d005c087eb4012a08084610032a08014bcdba80066080039700502c800c8d2eac0004045d5c00020309f80016082dcef000b648030,
  0xcc4f400065fb6d000122a7804002408004bd02d3bc800a0802af10033f0802408001190a75f880a40800e271fe4a08010045d8000a40798b8004e0801d8701ceec80580800e35008d54803c0802a5f0008348036505608001a080a8550013c48040160bcc0078044874001e080159b2206688134083ebc70001c0808a0801da70496c48016080155f0e3e808006c6e43c00920326b0002808000fb6b460080361e0e34000c0805a9500c42c802c03699400c4080044f22f25481a40800f0d0407f4817a0800175047b2080f09ceb8002c6080441700394c8006080457f00162880600800c2500b42880160802f810024e4806c08b716700003c800e2d1c280030689288002a08010f32877bc80121144d0000a03db240002081e9d7000658801008007f7cbf0e88032081f163000104800a080002f13c680800e0c842c00420213e00414120f08003c01bac00244,
  0x2d00c006e080014b08004c70265d1002808066890079808048081157f0003f0808a884724001a080051701f948804270c3dc0042080068304d26080040800565003d38803808003977b6ad880940800593003f00800e0806943000e54801e06dd18001e3d7a1c00169fe9400012080a3d5000b3484020809463000378825e5890d40072080008b080051502c5c90002080243d00166c80720800ddb00b89080820fd8e4006e08052c3001930801e0817113000bbc80223ca1700020086a10003a21b85c00068fb9b0006c0804f9100a3f8803e08001bb291b9c802210d928002c0e3680002a0803109004e448012d94008004e084469b00010480786a69f4010c156bf400de083bb3100007880485901a800440801d530700d080367c8064011203c900002c05d538002808036590068e881042ae8f0003c082b931000478801e08011ef002a4c80d20800fa1006f28849e,
  0x4118c00165d75f0004408019b1026a28804c71cc700086081aa4d00010c80480fc634006608095ad010538801208073bd00125c801c0ccc3c005c080027776645c80463bd19800d4080019106f2608060080038f02a0e08010bea100001a080006704c52c80ea1a3b88003c0800f470ad080800a08098050009b4805004b8bc00ee0828a09000b708188080179f00bce080cc0800371143ed881180824d3f0000a88060620bf8001e08000654c88ac801a7eb28801803140d8004008227a5000228804a1d2634002ebfea58010a1382a40012083c1cf0000408076182f7c009e6b1fb8007c3091e0025a5c0624031c082e37f00021c80324bcad0001c0b1f48005c166520003005f180006a06ec4c001a3d13c800665913dc00060800fbb095fe0802202ed940078080017f02811c80da084be530002a88106,
  0x9fa40001c080074f018198802408030cb0018c080240800bc301eb588006080a4ed000474804808004c7130ecc818e0809cd9001040800c0801843004ac8803a080199701c23c802a0828ced000060808408014b1000d38801808108a7001848801e02a90c002a0800137027678803c0965a0004e02283c004208003d105ac00805008015c1027820808808003b301fb30808c044b88008e080526d015654813e2b3860017c08092f300138880dc01d790002c08008adbc9c78804c080001708002e724900100320800cb5323f0c8018080160f0220348082080033701b07880380a467800040825097000b108006080a223004ca48014046f3c0012080fccd0029a8809608011fb003adc807e09a588b000010801808001b108004ff00c7c1002808029e300f27080f60807e6b0015b48222080044300d5c085ac08000d308000e50e60e9006c081afe90000f0800284140c0060082fd4300007c80040800977809b14803008000ad052a94801208001bb08003df00a441001404fac8001e,
  0x1cef38001e080848b00112c806408a801f00008480da08040db02d820803c080002f990908801e080035b785294801e0800fe9008c50807c07666802e405ea30003003dcd0000c4884b8009408012cd088710804401b1e8005a080017f0208b480c0080154913ef7c8010090653100005480660800599018858804449e520029419f688032a080008b041c9c80040800f591c3c14802a1533480006080156b00c3b4804e081d4a3001020803e0802a250009748028081b5c30006cc807808009051e32dc806c0804d410372fc801a130f78002422a830018008005090045d0804c40c248005408032b3019cb08018083544f0007e0801802d2700080056b30001c08166370009488006080021d02c43c80a40801e7101a0d4802208012bf26d420814c27e55803d805d6e800220803c71025dc4800c085c2c004208010c100601880960804f87007404800e0802507007870802e0800527138e04804a,
  0x800edb00ce54801617a528001208005b3105c0c83481f3d1c026a080004908003c7077221000608003f10800407011f4d00620270d0005808001cd0320a0800e0e4bcc006c0f76540048aac3e4006a08001eb029ec8803208017cb01bb84803c1209bc001e81943000700801fe7000ab080620918a35000014800c071e04002a1ec5e000542f5798001e0801525001ccc81e00803865008edc8016080549d007530801822bae000aa0836703000814803a08023b1009a0883660d331404881db31c000c06428c000a0800abd7f0f5080740e5df80028080007f08001f30b2369000e178dbc0022031458003e0801d4101e064801e2bc000003c0801421004e98803408109f70002a080060816f9f0014c480f60fbf580006086af7300003c804e08000b5101e8080024ebbdc00dc090476b00003c800208008290e4ec080060b7ba400520813045003ed080268b415c0036,
  0x8005db003034800a299370002608003711e5a4c80100381cc004402ff9c004e01a68000ae084f13f0000f4803c0802897077adc80061580600028080013d0110d08002c5f78c000608034ff0059c0800608caf87000044801e25a218014e066ffc000e080cf0700614080060db0f4007801ee2c007210016000480800dff19a590807e080016f080017b099fad010c08004d5b7939c817c0807673000cc48174080026b07d974837007d514002c08118e50001fc80460804531000ee8800805aff8006c0815db70005f0803c08001fd08003a900a7a900220a2fae100000c803208f9b0004609aa1c000e08004697af218800a01c17c000c0801645086394805a080085f007f08800c0800053080009d04983100480806fa30137a0818602f52c021008006df002e448026080081507e478803c0800151080033b01e3710022080071f002a3c80260241a0002a080094d00230c801027ee44006c04296c0020,
  0x6ecf400500c459401fe0801db70024e8806008e508002208003550a470c800e08052c90017c880160976bc001e06eeb0006c0801d7b003e28802a080009d0575948036080011b0c39a8803c08005bf07b180801a080cf61007ae480582ab3c40042047fe800ba0800e3b0034bc802001e5ec00ee0f2d78002c032990038e0872223000024801a08000650510e08016080011b04005c8002080156721bb9081f20817c9500013481ec294c2c024c4216cc000c02eb5c001008017c9000d5c8036080317f00d2a8800e17c0ec000404f5b4000631ff98005c3c2030001c080006108000df02ce09002a20d294011a0e8c500050080352d019d90801c08098bf008b3880540800647919890800808001af08001df05d381004e08ca3df00001483702d2b5c0138082404003e08017330133e8825c041ca000fc0800c910bad38800c0809a9d000330810e3465b40008,
  0x80005308000e9031c81000608058d3000294805008ad540004080009708000fb05543500ba019fc8000e0dfcfc00a008142b1001bb4809e5f0cc000c6096399d00001482940822b970001048156098f90b00002080b48c8ad8001008002950c2e08806609d47c002c06f7f4000a027de0001a0800c5f04a204801c35ea7c002c095a34f00001c80829b3da8005a0804b2500da7c80080802c930016e481a213599000480fa1400048085934100003080420263940056b4248002b831849000469c921c00183d9a7c000608000c50b740880120803cd100c744807e0800061d25d7880140800c0b25d2008046085008f00018c801e081e835000b2880740801ea1038f9080520801609003fcc821208000ef685288808a02344c02a08c6e6c002e08018130f8e688066080079d65c3f480080816fd90008a4808e080023b009f60801e10be7c0044086cb0f0001b481b001f0040004,
  0x80010f04a2a480141070fc00540809b2f0052b4800a15123000440800bf5001e38800a08000d38d03fc800201f03000042f167800b408000a305f2e0802c0207c801aa022fcc020434ea1c01f208083330012f882ee08005db038ecc807808080bd00971c806a2e753800b65cdf64000a065478009008008c30459a8803606227400240e910c001a258460001604449c00080800985087c4480340988a4006ca752240012095640002a08130190015cc8018041574001203835800200d42a8001c080157f00f360802006d160003a034a64001e1a14b0009e07c7cc007296cd100004085b087000108802408019cf001140808a080074b2045ac814a65aee803c202b45c0022387450005c085c13100002880220830e8300006c80ae0846e7d00019881b8080b165001dc880ba081fb650000c4800a,
  0x805b7900bcb4808a0719080048081980b001c8883dc0801499000d2084386b98b0004a080721700295c8018080966500221c804203d318001c218b50005616cd74000a08019810008d080180800ffb24fe408024080020b2e49e8802c01ca60002a993dac002e064f50003608041f9001b0c802608083530028e88082a6e3cc050601d348002a328444000c08005990619c4803a2a2cb800080811d83000338804c08008ad013e60801a0803d37000fdc80900cac7c0036645d60002a0836b950003ac8018460d2c0004080d98100051c80360806e75000888801221c1a40018080213502210480260800233020d68815430492000aa08006f700730481060fe04000e0958d8000e2027d8c00f00800065215424801a0e4cc800fc037cf0026808210eb00126080020800287140c44800a59fad8002a0800eb100117c80081135b40028,
  0x803f0b008e3883080805afb0012f881ae08048970007d4804a08001c908003fb00f8c900640809bf9000a2080144f4948005208075910088a4807204e5d0003208043af0128ec800608011c3000c808034080010d01de68801a0800565092c44807008f448100003c8012080b25b0043e080200809deb002620808408051230250e88028059fb80074085460000a0290dc005c0800eef5d201480540ad38c005e01e450005001feb003c606990405a40a9a0c100000c801e47bc800002093195300001480480802c2f0023cc80c4083a7ed0001d4801a2eb250003a080069d1d7834800608005ad00e61080140800551256d4880240804087001c4080063c9434000a080004314b86080020800595080e0c802a0bd18800280800f6b00358880080800d850021c8804c0d2390000c9e8c980018c505c8000608002dd361b54805cb7af9400703265ec0032080121f017d80809a0237540068,
  0x1993ac002e0aa64000320818ad900161c800408009050234b4801e0804207026b988024080122b20229080540748c80042112254001220be00003e1422c4000c0a6844005204249800381069b80048080030100db6880960371bc0094083bab30005dc800e3ea57800240f91f0003c080157f0f039882200800f0b60e05881b2080096b00b30c80d80ab4c403b279c3e0000c023058006208178bb0001cc801601b798006c080001f080004735ca010036160584001a08001330d85e0804e080c59f000404802e0816b7d001b18805408003010dfbc080ae039a2c001a93ef5000720805d170004fc805208006cd7b25988050083df7b000068805e906c0c000c081700b000dd4800201a350002801c86000b4080c473005fb88056038d2c003608ad6000120801fbb00427c8082085b8c5000078806201dc74007040a04c0396,
  0x83b80001201e144002a08031a90008e8801e080049d004a4c80a22baa180044080003d186a00800a1ab4f400180804609022404803802e39c001ed40e90010c07108801b8cabb780618080281f005468808807432800180802429001de8804272336c0026055d780058176bc80014083cf07000550805a0b6ef4001c0fd02c001a08197bf0009d0803a6933b4000808001cd0a53ac802ac66328002a0824d9100065c801c09f4b8500000c803e9944f0004209ade400d208dfb8003008082cf009c98801608003a9053fac80309e9dfc0066024270001e43676400da0800827006e60800a071a3c002c080169301ad8c80de060548016c080002f05346080b0d0c0c0018c0800bb706d0888526094ad7900000c80ba376f980006819f84000808005ab017104802808004c70ae39c804203a488006e,
  0x8000292101e0803608141070001d48024080151102e2b4801a08006fb53ab3880161016dc000663d380002c08019330d8668807808684f10000388028080006b093a98806210de0c00482db384015608006d300e7f8804c1ef870000c080a937001818801451c910000c3d7f38000a0800b9b2d14f480060800827002f588020081f141000448801206791c004811c8cc00120802a13004240801c0800d0f008f88806e0803eb90007fc80b8080033525f824800c0e484c009c080340f00198c802a0801b05125118806c0a4c40001e08001677d006481e80808785003374810807adec008223436000120800d8b0c330c804808595b100011481d60d484002f40802b99001688823a0803d790004648018082abbf00007c802a16ece000b219df7c00200851a5700004480220800a630d97288024081c4fb0007b0806c0800955001a8880320205dc001602a16800146bd4a00010,
  0x17295c00441d6b7c007608005bf01d478800e2555b4003aa3a688002c08292c30004d0804c176f88002a08000650b103c806202d3200034267648001208001df09b2bc8036080005306f37880ea08006ad6eda8c80380802b3d00febc8030080189d0095fc80b208008ef0587a0800c02eb78007e080038b0e0c94805408006f700771c80300b57ac002a359130005ac9a0d4005620000078961d0807001ec30048202f0b400780325c4010c08011271a29a480260800dfd05ba1880300803599002858821c08066c5003b008048080052fc0c8308004189e28001408001f701b8c080221d339400203041fc003c0801885000f64803a080015b01eb1080d82a25e000540800a750016988002b26204007008004a9b29af4803c643f2c00022c2a78011e96a8fc000e08019b102bf4080a8095f21700001080b2080150b02952c814008130990000dc8676,
  0xda4b20008a3be8ec004202454800400801529000f18805a0a8c54005a0802fe7033a2080020840940018080016701173480420805dc100a5c8800a0813b610000b4804a08203630011c080060802975003b748148080015b0d72748092084072f00010080e4086509900003887260d5a940024080031d080052f00ef55001e08003770319a880040800cb5001320804208000d301209c801808005ab09b61c808a080141b018d0880180fc8b8003c0819a4d000150803608062a50091a4809844357c003c0800481b540b4800408009490094bc803803d1bc00a00689ac001e0810cd30055c88054080011501ca4080141b2908005e1beb8c001a389978006a08032ed0472d480a20800611008490803c08000c50e33888006b174c4003870738c002e0ede40004408000490ae028801008383530000a8830208018b90780f4824c080042700365c825e4e02c000600801f510008008120080368f0500c0800a,
  0x804025000f54805409791d300000c800e028ee000300801367001b80802a1bd39c00304734ac0022080815900055885cca062d000045119f8002a220c5c001a08423fd0000a0809408040210277988014080033dcd031080161e5d0c001208037d5002640803808049b5011b3080360228ac010608008bd02c718801803efb800da95a9f400344c94640032045578000608b1815000014801e5cf2600078082087900041080583639c001380821475000690800e080bf9300667c8028067be40024195dd4002a1e5598060c0800053080019120fdf1002c08092c5000e1880400800a9f04171880420801b4100da04802608000e5b297788012082663f000064805e3ed7c8003808000ad809c3880960974b4009a0e7468003808f408005a080005908001bb0e9085008a2d5660001603a7dc0020080102b0b7014801208007d30895d080360804679036e6c8042,
  0x8147b80048080769f005598806e65c4a4004c08005fb80dfcc803c0801541002274803e080490300f8e0800631910c001e70814800523f177c0012080a300086b98eac005a08098830002908034080376102c8c8802c7375f0002a08001190620fc808a080142f03dcb8881cab1cd0012a06a41c003e08020c30e33e08028080654b0010b080380de260001c185c28003e020b34000c0573bc000a080f13d001740801208006fd00468c8026080064100b690800a054ef4004a0811a4f000bc88016c70c440024080195b00a9ec800c1d65ec000608010730013508048131a00002602bacc003609f0f8001c8d76b0004412ad0800e8054fd8005a080062b05346c806c0803995000a44801808016e51225a480500801763207eec804611a750008a6080c401760b05f00238084b55d0002a080ce080ecf30001248010,
  0x80043f00562880aa80ea8c00e808004cd1c80548260080327b006cdc800a080007fc737d08074053878004e3df4e400a0082550b000144802a08082c700ec58800e0801a2100972480240807f6300020c801e022f58008a06254c001c08002a50f3264803c065e14002608006b912dcb88048080154905d728800a0816c2d00102c804e080102500acc8800608003cb022944809c1aa2ac00860a89e800540800029080038f0aaa11058668d5dc003e080002908000c510f80900be8310fc01be082c7c1000370802808007371723208002080caed0027ac802a253948001e08160f10000bc8006080686b00ba408012080d4a50029d4808e080427d01428080780800293290e508078080006b021de08068080058f003310802e080169f115b0c80360667f8005a18396c000808002770753048010022a9400600c9c6c02c608023d500189883e2080024b007bcc80b03d5d9400d00802a010007d48012085d3dd0000f0800c,
  0x803925002eb880700537180002036b24004003b2ec00321c5be0000a726b3400540813ccd002e5c802a08020ff010e90801412a7980004743ee0005c2aa918006c08456430000b08082080006548e37c80740802a83003d1c8010383de4012608000610733f88018080125f003df88086a363dc0082082b7510000a8810e08039bf002c3486e60ad8f0000c080038b312f68800c077320004602e32c00380800fb54eab2c80180cfe3c002a08097930005e0802e08296b1000384800e0807597003538801208002690f923c802e1c03f80038051b680076036414002608003fd024f40801c08005e70099188060080028303d30880720804f9101ec24800c08001e7080022300a97500ae080b7ef000c90801a043a440022081541f001bd8804408002ab08002ef0087d1000c08031b10004b8803c5d8de001ea08004d5005cf480120800d5564bee880964d078400b008222c02da,
  0x6b59c00a203610000280804a8f0004b0800e0902e4001e03e6780006080114700251c805a32c008001e0953bc003a08006c59cc108800613b1ec0024080191b0a7724808008000c10800151417e85002a2524c004680237500022143d3c004e080564d000a508002849e6c001008027c5000e1c80a4a80cac00ac080854f003abc80ce081325b000b908264036638004c080130d01ed50802008001c17db4f0801c493d5800780800683028e78800658fcec0012029508000626e9ec007e033f300030081ba250008d08026080009502c434800c24ad6c000653e8e000223c849c003008001610146f4803608001d301fbf0802621ba9400580800199d71edc80bc01bbb4002808001cf14ccdc802a080159b007788803e61fe4c007608000a3018150805c08036bb0157b8812a0332ac008c0828c6d000a6484c80812b1100020c80ba,
  0x8024dd114c8480180a581c001a17caa00012069b0c0106080015b0cb610805008003e592a77080b4d83178005ad856e4003a0a380000a208007ed00477c801807622400240981840096071e08000808018350a7fc8803c11395000220805453004314829c0802f29000a3c81ae080274d0223088230024518006608133810005d4802a9b445800a608038d5000564802c67aeb40022080810d0073b0804a811cf400162f2e900008080010d0800265052d81001c081f2ef00016880022c6f44003c080087110414c809c01b76c007016a4cc00200b5c9400e224ae9001920b17ec01024b490800b4082ff4d00006080244aa4c8001a345314006608077b90006c8802e022014000e02faa000c02c8a200058284910009cb8a058003807ad6801c601bf2402a00815295000fb480bc,
  0x21c364000c0608ec003c080199701589c808e08016ed001a1080060807ea700321c802a08000e351063080860238b4002207de8004bc0803dc9001158810e6b15ac004a080017b08002a102ec59001c08009a30080a080267b3acc005a019d2000ac080121d00e028812008003d11aa5b880360800fd1001df4801408005bf1b19cc805e080676f012e888038cd69180018140308009608a86c002a46d9f8006c0805179000440803c08345650000f880340203a0008a080059500d44c801a4eaa08007228589c000a08c16000380a1e300030297a30006438b938005008000e9080014b021899065a0800b11012a9c8178080004308000531fe0cd0026027008008208028bb00cbc4801208051a101fd108014087cc87000028800a0800745002094801846b51c00362000007220f98c07e3a0734000e080021d5534e080520807f8d00a17c80120803b9f00ded880020800043080033d06becd0028,
  0x2e3498009a0c648c00120800e7102469081403e4fb00034080006b08000f103bd1901bc0a2f9000ce2ca96400a60801f9702b458805a080303b02a2c4812e752518003c08001df021aa080243bd068003c080e8bd0018e08072080201106de4c806007337c0048080112d001f0480840824de10005ec801c2def4c00020800115080038f0162590214316bc0025208b7a99000024803603771000020800133030f94802424271400720800ab5b23300800a081e547000534807e01d01001340801d630022b8800414778000380d46f000420d38ac003c0c87dc0012085b73b0000d08046080ac3700186c828a2a32b000dc080175d055878810a26470c00f60800833003d78804c0803c1f001e0080a4080061f0039e880c40804c570004b081e801bd60000a080b9a7000fe4801e8f6bb0006008006530760508068080a7b1001d80802408006c568bf58806c0ae0200042,
  0x5636000180802b970153d0808a4a7014001c08008e10029048018080008bd63a6480a4133244004c09cc9c02ae1a0f180028041b68003008017d503226880540831a2f00006080b0c9f700012608010b100198481f00800cfb77de4c82ea08040df001700801cd8f40800120800ed10240cc802c0c03940046095040006208dffc300007480060803c5b005950800c907748001603ffb400120801b9d01dbc880721ecc0c0018a32f0c0048080008b3346a48066080836f0025388038080042d0061e8802a08128d700017c800a1ea8c00048080011502697080f004f1100044080006b0e0a888300080cb63001228807c080013d73dcd08002208d9c0096db3ca000300803aa5006d4081b4052338044c0ff74000100800397053d60803c8a16980008024f5800303aeaa8002204014c004e080142f008718800608130e10000e48002,
  0xb581b001740800f0b2938f8804808112250051a8803e01f814003c0b641c000408030c702f5ec801a080010f08003fb02880900102a13680008819c38002a08003f100580c8022025b600014080f679002758801e08000c704b56c803c121f64004202cd80001805b1b0006a02fea401b25f0e28003008004e1003538802e64f95c004abb0b680034081bbb70002a08068035a10000a083f6e50001d4800c0cf3b4023c14a3bc057036730c00640800b1b00162c80060245b8001e08013bb0363e48002080156b004b388010082af790003788054080041baf9b90802608003cb006644800a08008f5229c50804808000830264c080560805a290020ec803408082b5000ce480720929245000018800608007790201fc80540350c4001e0800f4d0077e8800826c0f8008404a14000067358d4009a01b0000012b1a95c0024080035908003d700768d007a,
  0x8002b3018e8880025fe484001e0815d730006b8800a080121d020c4c804e089a86d000018800e0a072c0030080080f03604c80487320340010080928d000414800612045000300802a13002130803006ad100078206ca0008a11814c00b4245d3c00180800ce3046dc4810a080fabd000260805a080fc79000944828e660950047ac6ccc4002e0545400036082542f000edc802408000fb2633ac800602fd0000b40a4cb8001442c4d00034080c18d008a18800620c79c000601bdb000aa049604001e84da6000121cf4a4003a080107b04b7f8800c08002810092108024359f2800d82c2038001a08002c500571c802ac8f9f002922000003aa312480801f9774001608006b91397a0801e081b4150004ec80360844d01000048803208111df0001948036080d1d7008018800a22bd2c000c0801343005c1c80480800935044d84852e,
  0x806661017bc4803a19beb8008c508540003c0f045800b40802795005920800c08000b32217088022036c8400120800cb30370e0803e0bc68400600800b23030fac8054080094f0c1184803608048cd00407080240800b8900cea8807c17b6b0000c08035ef058278800c080aed1001ce0803e17233c0060080020b3434ec80d2080228706eb4080b801f2900008080082700284084ce080179504274c82b0cac3bc014c0836359000044803a51b058004808086870001f8800c0843e230004508092027ac4000a08001c11915688084082298b0008d0800808002bd51dc40800a080a6cd0008ac800e2c5e5000046e2f98000208066f501f874810602e3c80008873098005208b9b510000848008080388f00f6f4802210c770002c08001e700b8a880520800119080017f0134350002080f21d005bd0815608004ff069a5482ee0c0b0802ac081075300059081141bd018001c3a73d0009c,
  0x145a6c0012080036d70c330801e080011508004d50145dd00c60800e4b002098809a906a2c0048080c277000f548060d8d68c000c0800f7f00d3ec82a801c6b402a608029e302cab0801e08001af08002e704aaed000409a529b00000c8018058fbc000e080017f08002390388c100de5362e4013208019fd1f20208046613dac001208000b308000e505cf1100740800989002fd88022080017f89d02480d80800065054e048024080121f01172480860235c00028080fd51000b10809c027df800300207780078061a2800cc08001f708002ef00f391003051ced0001455052800fc098bbed000010817e08009250eb92c8252080189d060c9080181d6100004408007cf002648800c2d54e00016086340300006c8038080004718004c803608005d50dba78809c080146f03a66080822e73f402a038405401e20801349002948805411791000ac1ff248006c0801319001ec080185439f00060080012508003d1013a710002,
  0x8010f105b1dc80126be278001a08007f71c149483d00802027132714813420bd2400b4080138b08bd3c802401b26c002408012c10013e48054080036d005944808408011450237bc8016080269b000ee8800c0df9200038080065b0cc0b080220468240036da730002ac080b647009d9880bc08019ab02a5308018080238f020600801008002a16db96080020811e73002e1c803095149c00720a4302f000008801e080085101498c80220801ebb000828800c080001f1af400800e2e1e64005408009f50185d480520620e8001208067ab005e8c80b60800e1d01416880700c1d5800f2080cf4d000cc480a8080030100ff7c83e8080ae4f00015c8048158a8402901a57d400360801a050b9c9880a8168ad8002e0801b4f0a5d4480242e641c0006080017503bda8805a08668c50000b480120800665002370801406a6e800165d64d4000c080092b00624c808c0802507023624814807388400d4,
  0x85e87d00012c806630675000260800377255b8480225dcf600062088ebd700005c81c80805171001294813c01d79c00541f82ac004208000e37a380880260c18f3100000480161b89d0029c0812dd3001538808a080265901c5ac803a0ddbb0000c0861b77000078806ecd48e4000a117a3800260804fff0120bc808e2c9e80025a7afd3401920801ac90181a8801e3835ac00048a819c006e833cd8002a17d5a4000a08000c10389a0806c02ba5800720801eef003564805c082dcb50000bc800608003f1029fe0801c0809e87009eb8805c08031190005f0800c0667a80034080267b001b9080380801ec1010f40804637e3e4002a0816a890002a0801208037df00fd5c807a053d980412080007f0b1a74808a08003fb2fdc90806e0d08c4001017edac00140297f4006acaeee8001e08066b900c1bc80120806427000d6880301c48c80036,
  0x8009a9008ba0838e2a1c2c003c08000350d0e2480de080022300f2d082640800edb023448804e08000c501d22c8032080010f080035f01551900120f23bc0028313ee4004808008230187a48026080074b03099880160806efb0017ac804e0801db30035d0803807e7000010219c60006e080090547188c80120804253003ce08022080a4e10007d4807a92a5c8001c080309108d39081b801a30000120802beb010144801208087cb0013288016284de40030081b1c90007ec80980822df9000eec819e70504003243c242800180800871012248808e124d1c00420800bdd00142880300800755010c08801808012c100d158800603f3b40014092b64002ec1afb8002c3fd750016e6e8a6c01da088b47b0000208040080012508004eb0211e100de080068309f96c804a3d12f0007c1a7cd8004e6ddcc400080801d7500af54800a08005d1038fe880a427575000a2034b2c0088,
  0x86ee800180804133001088805e0800119026a9c801a080335b0026688022baf0fc001e080006d08002bd0ddf59005a0802683001bb4805aa408e00038031db0003c02ecd800360821a0f00156480160800cf70f4920800208b793100001c802e380940000615d7c40030581acc004e0800017080091d0a1dd94008083c4310005f88016080443f006b1c80c837e0ec008e2ef47002ae02ad5400063ca95800043000003c710e0c07a083ebbd0001548076025380004208002b308003f100764502a6048270044a080fd0d000ce48012642d98005644b07c0004080c2b30071648042085cda70000c08018085ef0000e0814cd100020c8012081077d000410800c097be8008ea2fc6c001a0fb158005a2a3dac017a08d84d3000040807e1569dc00d6081f9a9000138803c66f0600038080b68700adb0801810208000100341a000380800a81006a9080a8,
  0x4c435000243086f80064080030103c3c08020084e4f7000100801208059bd0062fc800c06b6b4009c1db9fc001808023450011cc800a0480180074c6aba0002401b1d8005a5f212c005a024230007e252614005808033eb00090c83f802e37c01020810c19001c1081ba03a0440170085c3f300005c802479e31c0006022ac8001008003f102b098803e18eb3c00d0080009708000ef02ec5d0032080380b0089f8801e080022d33377c805a080d91b000fc8801c0802c3901296080200800257008b60809a08f724001208006a1457968800c08067cd00207080181559400018582570004820ac000086080df130006648070541e9c00ae080018d02584880e00801b2f003928804808005c90095d882e29980e404a208008bf2dc060801805a1500090242790003e75c1e400580809b8d00309c804e080026b10c548804e11c9f40002,
  0x1cfb0006c029d78005016de58012a080058100558c80a208056230002a0806c08001e708003c70354a902c606df240054491eb4035a0801b0502d7a081980807aa100041080e40a9f28d0000088016d9c86c00200806f170035b4802a2c21c8000408006f100c060801ebd9aec005a08cfd0000608003590048b4802409aa4c004804107c0038113b34004208026ef0028b880123e9ccc0010080013908001a3026515000e1fd558009c7b6a40010608000bf04ccd480ea1453e0004e08001b10163a4800608022db010cf8887c1890c00014604bb8002a08026b3002aac803443d4b400623d5bc80006682f1c002e080580d018570802ccdd698000c08002f50148c0800a08043270005dc803e080a0fd0054d0803a080001f0800265309595001e08017b90dc500800e0219ac001043245c000808007b5005054804c0800305005bd480ce08000530494808018,
  0x8002f507e56c807c0ea444057258052803640f78f000360802c6900831c8030b9ffc4000c01a304004408a3d4000c607d740010080074b02cf4c800e08023c90071f080603121d0000a08091c003c081a459000924803008003b91213a480020800e9b019460802208a67b900008480743e8d0c002a0800cf100196080c408031c700f8b8800e08ca5d900001c807e0803775034b808060088431d000040809a082780f000b1c81e0040c1401b017f30400180a5c5403e6082cea30000708064080d2e3001ea880b4080000d151a408006080072700b364815e08031ed002a888034080485b000a508036080033d12051c801a0f52d000700800dab0148b080080800b29006b80801808003fb0040d0802e090e4a500003c802ad7b2600032844c4c0012038518001608001393058d4802002823400366e1ec00018080143b23d410803008032b304f010800c080019108001b10183690034,
  0x8014cb016290801401cbe8003c021a90000a080f2ed003924802a8ce21800120807dbf000ad480020800af304790080160b98ec003008084110003848018782e44004a0800097080009d147d710004080151f00f5b8803008000a3056478806614eb24001a0802bf3004b08801014a1380012241d3400f81f8fec00520800d8d00ed90812c2ba508009e08024f70ad05c866a081c4470000a88044100002f1a88808078080080f01013080220699b400061a0f40000802e970002e033e1c00260837729000448801202220400dc128b44001e08001f300fff0802c0800083080052f0306090024049390007208004c10135bc8024080118d2d9704802208000e505052080080498500006022dd40010080161b0093fc800e163828000444dc0000320ef294002404308400240803f4100502c801808004eb00872c80cc08b7473000094803a2a7650000e,
  0x14e54c00340800493106d4c804e080009d4cf518802604c3e400be080011541d1e0804201a57400b0b66c3c0034028a04003808018d10063dc80100800977033c548038080549d016c9c81c097335c00ea08006498bb24084a4258d98001808036bb000ee8800e080152b09f82c800a0800e6b026268805c080263502f120801e404f0c001e084bc01000118801c8a5f1000a4051ae80034416e80003008002690073e08008080076d0025d0803c18ea98001633af4400140a21cc002411618c0046026010001a05db140042080f6eb000398801e8107cc003c027b8c00780801ca50018c480a8080417b001b2c816205c600012003ebc000164faea4021e0800599005e4884f2080b9c000a4547a0008a083511100044480020bcf48001808009070018c88040055c98002422f350005a07ab140036,
  0x1a45800facccce400a40801835021a4c809425eedc00360800161011a188062026bcc001c08d48c003208106450016a88034034e60003c021738014c2a7b10029a11a3dc010205a928023a09989c00b8c3e64c00480a359c0018062d0c006036a17c0056180000bcafcd881f2090ae400180800a7b0058c480640a0224100000c802a08011a5031f9880180a2768001a1b97b4001c01bcb4002a08005110ad1a8803c051ab0001275744c0032025808000c64c0f00028412a40009c0802d65008c28803c08006d319bf90805c40f318040208001c90800779009515045c04442c004005d684000e226a80006408021e500d6f8806c0800371050460800c081888d0000a880a8080015b02104880140800a6100ebf08016080042705e8fc805a20ff10003e02343400061837d8001e,
  0x4b3da00004080299b007f6880c8080cdd90004a8801608162370001a4806214ad18001810e81800481e42f80010cc86e8002a08009e300de24800c6d32b40068938194003629de9001980362e000ca074ed401046d34d400780800727008024847ec5692800ce295dd4019208a0980016080280d07091480025acc68001c080264b00621080240310c800200832149000118800a080003b08000530c67150030080267b00332480661b898800a8080086904d5988024174ab0000e080021d0500748066080103d0013888064080002508000c7090ba1000841e4b000a605430c0090080c34f000a4480c801b22c01aa13b08001120e189401461c90f001840903dbf000018801214c4cc006608005f36ca9c8806c08001df0294008014212ed8003c081f42f0000a0803608568a500009480423ab6500046074ff40116,
  0x22668c00480808f6900adc4802601eb7800e2080060d6e85e4805a08000c5073f20810408a508b00003880fa08000c108001c10d69bd00600633fc0012080008908001a5135c010012028f8c01220800751030548802a0474ac00521c80600006080f3fb000d5c8062080095500277080280800175012a80805001eee001600800cc7108f60802c0807a5f0042c881f2cfa87c011aa5fa90009401cc3800e69e9dc400580590c4001e482010007804f560000e0bf2b37000004811808000b50f36548006284448002c080a7ed001eb08054080063d016e88800a081b2f3000e7c802075c1dc02e608087b3000e58818c0800e9b004e3080140805c3300eae88004080006d0d0260800c9264d80008029a28002a04cb2c00b408178510009dc810c080244d000e048282080155f001020817008013930086c0802ecee854001406ff1c008408009a3244fdc80dc080194901c854800e,
  0x221d300018026100003c08062dd019ae88164915d400078021850003a1c2684000c08008ef01dd54801e2316d80006080181d000f3c804408045f5004d5c806a10632001320ca47c039235aa8800a6080006110e38480260800bcf0dd980800a080122b00d53c806608008f920f76080200803f8b019160808808025310067b08042d14474008c0801b73013e8c82ce080056500781880120843b400180801d2100c14480560801c0900174880542a5b900012080e4e9003ed4802e08105f1000210803e22db34027409ac5c002c080fca70007248078082959100013c81aa0a12bc1000010802e0800a3904e3fc80680ef5340066095f01700002880460800e4b1d0d6c80120cfac80084193d40000208001cd012c74816e537020036c08484c10000988024080fc00022080023911330480240821497000294801e73d958004e08013df038d3c801801ac7c003c,
  0x80c811000594803e0808c8900041080b2080653900048c80e008f284010e04c73000b208001f304dbd482240800ddb00133481741193740004080006d08001df088d05002c085131700005c801e7bc68000060802173047134818a24b820000c0800dff007b4880e40800eb700e58080200bb6c0004e0896c7300001c80c00801c8d01e53c80be0801dd7009d088084065460007437c7c8012c05eca000ba12fc440022080b8c7000318807812cdc8001e0804dd700036c80ae0803d430458a080080800269008b108052046a3400501d2f1c00343175d403ec77485c018a08099410001f8808c65b7200082020874001e2e63e00044080edd9001ec8804829ceb800be08018b900207c8006837a80002008001eb1b544080040801619024f4880180800b890026288074558560005a0844ca100004c802e0b6c100014106558021c032c300040,
  0x5eae8023c080017f2f4e50830a56b914007e0801ebb022da080060db2f400200c6d64000c084f8f500020c801e16ab00001008023ef00366080c0521be0003e81e47c00782a95e4005802e044007e080bc330001988020080448300138881ae10476c0026080080f26a1a0801e080bc8f008b3c8046080038b00ac9880200282f800181c607801a4043a6000584d8590001e6cb6c40092a06af001421d25cc01020e9988018803e96802200eff5800ce08440210004c4806408017f526e4f4803609acf8002c4ef1700054d5f26800483139a80054083a8a70005308042324c94002408002650416548076080046302a85880d8080010d0800115012dc9000e0801db30185cc80360800283011b0080280800869a49f10801208083a701604480e6080243d0017c080be30f78c000c99102c00200800821009b5c8040,
  0x21954003808002e70800463004c6d01000807bf100135c804a0e15200040420960008c40eb6800702544d8005608004491ba97c80540801f0f0bf6d480100800b8919f08c804410603c002210000130800097a10a790012ce62ec003c0800d130a323c80500f68ec003a08003ad01cd88804a08099ad000434800a0a1bb0000208000970484348028082e6190002ac817c080018d011464859436145c001c080134900c9cc80120800679011280802c0dd9d80028080012508003f100f79900781ae96800440802b8d0055a0803a09e2beb00000c80140804f3f000344802a1a2cf0008e0805551000a74800608083510005588024080013705d600807808003b3008730805a0316ec001a08000d30800293027359003a5720dc00c008000b5080025101550500c2100002f08000fb09c7d100420800a810387ac8016080a37b00180080f6d89c9c000c036e3400020806da500963880300264080054080045d00575080be082c93b00033c8126,
  0x801edd004148802e08000c508008ef0156e5002a66d03800d20801bef0138b480bc08001f3015a54800a080100300f52880200804e8b0013a880a0080217d00e83880f612f36c0222080002f07c36880f8a5f548003c080f8f90001f0800a13e6b400c0080973300521482ac170e1402a008000490388ec80e40b640c005008016b501429c8004080002908d084801a08003b34943c0806008001cfa04f80801c060be8005608097b10097ac803c080cc41000304804608069bb0010f8800208030230008fc801c1a1204002c0816009001034800a08038d700ae308012080050b1c814481da088ee43000108802c2215c00018cd3870001c03f048001e046adc00440802573000a848114113aa400600272a4004e6113f0002a2007c4003008001eb01033c802208017c901fed880b40800d4f03591084b808000a30800133077741001c080175d04804880ae53d42c006208135e50002a8804603413400fc,
  0x804091009448837039c1c801560ca32c0096080d577000630806e0806f6100023c801e0802e7900605880a208013c303a16c8018081357d00059c80640800517003f9c8048080293f0005dc800c08002810208a4805608020ef0019b880240803853000620800a577a9400aa080320903b22880300acee800162ba2d40056c86540003008002cf0800503007d61000c0824d61000b18808a3c164c007c0800be10454bc801a200d3800b4a097200084090448039608825f7000044802e175d10001a0b485c00120810675000128804605fae400c0080095f00972c805a0800f670047b8820c0852e001620d7f4400340d131c0026080238f016388806a0a617c008a077e80001442291800161a14440006080002908001390a6fe1000c0807eeb002ec88096080009d0b4c3c803e3b8520003a081dfd700009c80140b5b8c00822136c0002a08027e300309c8032,
  0x2b67003f0080440b00eb90804e0801ae3055f648130080051b3707f480e408001e702ce448006080011508001cf0138c1000e20c4c400580803a51012e1c80089db01400365ee0f8002ebfc7e400240800dbd0015fc801e08003370278b88072969ce4001a0358000088080737f010950803c09256800080804f2d00d798800a0805507000f0c808625b848004c08128d7001e90804a0800f5b00308c800a0ce95800440802a9d057580810808052810004f081a804992000680a1f2ef000010803cc72c58003c15d5a000ac0800b3f03d578809008003df016d88823c0800d870163f080f00800b9923cb7080460800aab02ccf48080a20e14011a03d09000847da9b800121a64a4001c08001d3042ffc801809b172700000c80020816b1f001508801c08005959a320080060a49f4002a0800db7002b208054023bf8006e84be3c001c080033b38742c81f2100001d0bb800817c,
  0x8150e30011f480121456f800260801efd000974805878be2c0020408bd4001e08322c300041080463926dc00083139ac001608000ad063b28801808173c90000a88006080000d364ee4802a1970b8008a025ecc0018080223902f25c800608019db0135d8803609b2ecd00000c80302342ac01021b9018000e08001150944548058080075700afbc802a08018710c54d8803860b3c8010e080001d5f5a8c81381088ec023208002815df0a881a008468550002a8819c08002ab008a00815c08000c70129a8805c0800aa9028c9080a208003cb00c07c80100ef2a4003e06b87000c40b6d48008408001e7022560802c0b2534500000880581a950800020808a7700a8dc803a08018350017a0802a0800e57025434801208001b1043c0880021b26bc0036082fd1d00015880465ef50c000207b728008a07faec00420fc4d0025e080782b0019648046ab4a28002c,
  0x284b98001a0810f5b000d0c80220800d0300d08080360871b390000cc80aa080074fb3944080e207025400bc080808f00796c80e40800209080023b00bc85001c1a2254000c05dd2c0014a2c4fc00120804fa500986080ba0800b6f03acf48004080077913f6ec80601a21f401440a3344030208006fd2649988114080b53f0046708006085479d0001f4807816234400180800c310717c4802e0800f312342b8802c08146f5000d308004080103d04a9288018080b48b00aab88050083de07000548804808196750002688004080222b00af2080d40862d7100002880460868bc003c08017e100344480300800061080037707140d00860f2c0802b88c7b38009a080051701b9b4843a095b4bb000010800a0bd42c00500804dc902999c8018080626501f6648010120cfc0030080314506936c8062080017b0257388124080020b4302c0804e0800340072082625d00054080060555b4003601e2b8000808001bb17c2188016,
  0x86128000408003710e0ee0803608009710ae47480663d8ee800260801c13045fa480100801529001164801808011a501b45c807e080010d080017f02c9d100cc08005a7891ac880b6080691700114482f208003e5009378806008004550037c8802608019ed001c6480cc080282100b42c8024156734007e081909f0001008082089ab350000e4800e8430e0001e019b74007e82d878000a0802ab90005948006134b3800900800647004bd8803224e5ac001e84f338004c02ed10008a08013190051fc8068080067f0056b4800c221f740022aa76900092080050301b0ec81481c15a401f408003cb017824801208028f7096eb08018080003508000e534f0010060589e400054199868002421f25000461fea14001208003f1009de0803e11b26401120801ae303e100818c04e8b800a80800283008148802047a47800a86f048800460800a21003a44800e08034f10005608034,
  0x8033fd001bdc833463632400269a502002f87f9ad0004208013d90b27f480062cd360001e064a4c001828527c00180800233016df48014081c60f00059c80420ffe98000408995dd000030801e83288400020811069000ef080420802e2d0525bc8016083b627000060802608000890af064800414aa44000eb64190003c0c878800040802fab0026d0805c22f3b8007605e8cc00aa080032923b43880e40852d7b00005084ae051084006e23f78800161119e400540807195017784802c06475c0028080f6df002304804a080b37d0003b8807e080004909f3048046080013d04e4208068ba7b7000ac080ac4500af68803c08005d50429c080b41b2a18003c0800dc700dfe0801e0800b65006a4480240800dd504b12c803c841b9c0008080d459000a0c8034080137b3adc348086023b60001e09e43401c808033b9010b44820a17a380006c,
  0x800fef04531c80b20abde0008c0809d27002228821489ac6003f648e244010a0801115006c2080760813b8b00276c803213bad000340800251b1c3a8801208001b708002690811a5000c088287900003c80180fbc7c003c8b42bc00a878cc54000208071e100641080ea095b6c000a4d97a80020297b3800c003b848002408136c70013008018080085908d1f0807e3f013400ac22f68c014406942c01f45faeb4037641f46002340800a6300a09880900d0cf8000c06a68000360a061400060b6058001297602c001a08287f5000250801e080083304bd948042087b0770000508012164ec40028080093501017c8096082515d000150803e08003f5442564800c0bb3fc009c0fd2c4003c01ef34003c0800425149b7c816808005ab0089148100080019908002cf075f0d00740800c6d0c31cc80160889171000030804408002650cee2880ea,
  0x4d5ce0002a0801d7d0053f48080080008b08002ab03124d00120825d03000398801e0260fc000404818c0030222aec0032086de00010081c6f7000180802404b10801ac0805afb017920801c0800f6b002418801238dfcc0002080161500a780804e080d4690002148028391524005608018d9135688804c08000f1184110808a08df88300002481a41254b402be334de80384c6ec100014329a88000c07c2b000b408005ab01b44880ca038fc4000e08030e500965880c47d1330000e03379c0028080033703ef4c80185fe0a40062080c7ff000b90803a0b15f4000e08001e70606a0801e083362300005c802a0800089080010104abd1001805eee0000c280000558a068802a0801091056084806602510800360809f7d001814800608003fd046c1081860c8a36d000004803a7b18f0001a099a3c00c00804c5700f974802208012d104f428800668cacc0014,
  0x81d65d00087c80240800989003fcc8056197af8000c0bfb7000280800de5010ce0801a0803481005e64805e08018df000c90808408004e114749880b0080a3e7001e28811a0be41400be09a3680032087b03100016c802e52bac803e009f5d8007008042e301f54880a80804b3101f068800e0800c9d00eef4805e04a6d000360811a5f000bac80d40732c4009c397bdc00a07bee2c006685a0b8001208006c5002274800c0fb12400025909f800360804d050052348004080002f0ed114801a08000c509c610801008006fb00a0b080441fd8280064080406103e8e080ec084e4af0000388006086f6c00120802209046978802a9d951400460fef2800c60801e07009b9484702998dc025208010af002158802a10ba3c00760801b6b003108804e08011ab0173048014b9cf6c000408000f11bcedc805401bf84003c080d50d000b64807808a72c0036,
  0x8000ef023c2080120800853001fe4801008005b308006d3003c9d000630e610001406e88800ba064924000a201de0013e0800b8900852c803e081ede10001b880ee5025cc03ce212ad000460b4b340024d1f0ac03ce09cbc000d80801ce1068b708004082c56700055880020803a0300157480460273780006090735f00003c80260467e00022c3cd740084080161501f29c806e1a4998000a210744007e0dbb280062026b8400d80803f3b01760c80300809b950013648052049cb00074080189d0017488078080080f00264880660807d1b00c59c811e0af3b005e808003b301af408012cd6b9c028e0349800024d7bf08000e080058100448c800c08394f70000d4801c080c7670044c480480800bf50097bc8008080064902927c809c0802db50006ac80363d928800124feb9c00180bc28400361a89180024081c4150000808022,
  0x44756400c8080121f00571c8004bc09ac0294080038f038a0c82ca0802867051618843e080016f10f65c80180804ded0006fc80200514dc002a0436b8001208004cd01c1748016049698001a0268340042211270009008017a5016db080247fd588003c08008c3010b508006080018d00b2fc8028082d56f0007448044080667d002ec4804608010af0025e081320800251055e84806e0800b3f05de20802e026cdc000808d0457000044802a08024fb01c660801804165001fe08574f30001e4801008026150025bc8002085b7e10000d0801e06e67400525dd9b001ac2fc1e8016e05395c017408013ff0242d4810208016bd0020b0805208037f30418d480c008154b5001fec800810340c000a07f2d80138082218f0000a8801408010a30b8cf0805263eea400d20c40f8005a049b840042056c70001208cf4c0024080878500036c80240b061c000e,
  0x80023b080058f00c21d003c071db4001a177ef800c404623000802a36100036025d9c01020800373448180801608cb2d900005480963988c8000854cec800180802659002b8880c4080dc390041a0800e08004b12a52cc81540800b15147ccc802408006cd459e94807208000c50943b080360ea75c000e199f480058080a22900061880622a383c00e208000b3080044f02e891002608024790775cc8418afcecc00680800a3906464c822e080007107e48880240805cf901a8408004080006d08001cf35a2b90030080a97f000ac880123473ac000e5b51e80012bad0c4001e0806b050003e880940576f0016202133c006008013571de6a480b40274bc0072062f400044080052900c05880e80253f80008059fd8001e025f94000435f97c00e0080009501f64c801048b874001a08002775bcc00801e08009a900175c802205838000120800ce3892dac80a8,
  0x80a765001818804810ccc8003ecf663400a6080024102df6080d2349ca4009609055bf000030801a08d9d4002452c7cc0058080259d006b3480420800ffd078f60801a080197900114480540802d4d007ff48072081738700026080040806a9300916882420800cb30a24f4844e1a476800780727c80008073d480048080022d018b18802a1d0d140018080324001008009e300e6c4805052bfdc00420800641003f20803a51a0d400d80bf9940026080034736b930801e08004fd02a844806a02e32000485fca3000320808acd00f26c80900804e6702c30c811461ac2400de38b9e800160817bc003208188950014388042080cd5700710c800c087d9c0006081b6cb0000b080160801acf00c68480960801f7b0018d881ca0801543015dcc809a0800fa3001350805a080119b2cc1848032080ec6f00047882284ceae8033a080f0010009248036046c980072,
  0x80047f01b8a0804414904803180800071044a98821c14fd7000de08003fd0453ec801606dea800300804ce1000468801e09ec7c0020082f815000a54808835055c004466963400840972a1d0000148138244e5c00b20801c9900c918801e08c703700003c80141cc8ac000a092040003c0ba2e800960800ed105abf48020022d3c001608005ab00f27080a8080007f08000ad442921002475df6800241e4e30001e0800269342a2c802408003df007f44801e0653100158080922f002c20814a03e254002208003550747d88006080092b0050ac800615ecd000480800647091260807408080e1012c8880ac0805245000d20834a509624014a08000f1b34268804eb46374005403ccf4003a0801e01103bc0812c1ca538003e1fca3c000a08022850933488012443dcc000c0a6c6e900000c801a0800337023c08801c14dc90000c0800277056ec88030,
  0x80c7cf00071480261c3a680052081449500011480c80ece6c034811e79c02402898dc002808006c51bb94c80600267e4001a0805d79001a90802208001010cf3cc804403e0a4008208006851d6d0080060800a390b73b480680801cc9065fb4800a0871977000150800c095e8990000188030080009501d8c880080a4a88001c3e2410002a08002bd00549c806e01b26000dc08029690046c8806207d20400e83b1ec40030080c433004914800c080218504fd1c80e608058ff0005f083cc080074f0423f881e606b23400f425ce9c007a0801b05061270801c08075d10001f8804208018ad028ddc802a12ad400020081800019c08021af0006a880507ff6580010080184d252c18802a08005f303867c805a080009d080026915ab01004e0808da70005dc805c080100300de0480120802c93023618806c0979d790000108010113b50008a0801a3f000d8c802a04054800060800059080031d03da7d001e,
  0x80326f01f380801404ab88001085e4380072080127300b8bc80200801da5002fb4811808009fd00aa1c8050080c01100a1fc807c080077304e5f48056080086905f8a08280080804b0004e080140803775078a48807256573c00469caa58022a2b245402da080092b22f20080746d29b8007004675800021dd25c01ae0a11780008028a78000a0800e711b948c80122711100002082ebe300017c803c0814ce700053c800a07f800003c0cfdc80012080160f003aa4805c08003f572a63c8004080f1d50002c4803801be54003a0806b750015c080140310e800d801e62802d055d5b804682d4d38004e19f334002208956cb00001880362c2d1c000e08005034f61b080160801525016cbc804e08023ef011a18800615411c007a0800257453878800408493d90000c08006363bac0018080121d074a84801208016af002520801208112cf002544800c,
  0x802d3b03eb08805a01ef9c007208008599e1870851008002f5069150801e0bc664004a08003dfd26260804208265af00007480a8368524005843452c00de08003a1793da0817c083fd8011e080064d002d24802408031ed024b6480260198b80024a2acd00024080a83b00a828803608002f500b5fc80720802a650059a8801008007eb0060a88032062ccc00040a2354003811ae8400422d8ab800a04717f80008081fc63000818803a080139f0f0bf4808c5ddfcc00700800c9500be74802414d8340020082961100094c813e4d76b8009604f0540084080895100062c80900c813400461eee380096086d4c300002480e00800f5b002d4480ca343848028a080229d001e8c82ee080018d00d13880a208006a1004154806a57b97000660800577005ab4800e0844b2500012880300805b2b015a58800a085e5230001d4801208000b535ccd08012080510b0004a48036,
  0x43a070000259aefc0030632c9c00280806940042080062f02e6c88026080028303a3e4800a0800aed03c67880120800b511de7648026080300105c90880c408010a5040f20817008001eb009700802a0c54d4001e0800581275ed083f0080009505e7b08148080000d080035918600100d208002930120fc80e09a4234017208057c50091f8809c0801c090214808072405084000819c5d4002e035af00018139b0000a8080014b417f308018080006d291480802404f03800500ea448002202328c00180aa492100000c8032081027d000d40805a080233305b6cc80720bb408004208003fd2302f485e80800a5768699c80ac96b6040014080fc970003bc805a08e1e6b000020802e098ef8700000c803808007cf03f34c801208008bf001f30800a165234002a2c6da800500802a5f02e9188018087b480082080236b00903c80480800bcf001a7c8008089cf3500004c8160081ea570008348036,
  0x457ec002a64dbf8003809544f9000028808410000a7015bc0801608178030011dc80ba08012fd00186080fe0800d21738074805a0811e2b00293080a810076001603c9960004ec822cc003208021dd0ac360803c0670d8000a080195b03522c806204853000520879fcd0000e4808008096a70003d4852607cb60016208002e7012b348008081fff700008c800c136e5c00660813d8d0013a8801c022b90004221df7400480800f670277a480807c53dc0016080010d042810816208005cf00f27c804408013eb010f0c801206f68000040804bbb0140b8806006c228008c01efa000a01a05e0003c08001fd075eb8811002c2e8000c0800d13013030803a080067960ca74801a082aa510000b880cc06ab50000c130898004e0356b401ce08362330005e081e40800241008a1880780801f85005b088236080082725202c80760801723004ef0802a081a8c300045c8126,
  0x8007eb5dbb20805a083f26300026480060820b910001e0800e08004eb01ecc480360ae5f8003c0800f310c932080487ab7f000520d1fac005a085db7d000048814c0809fc70003e081fc0801ddb0014e8855813d238000207168c014a108620001e08069b50006ac8012053840001808000a701729080d60941f400020800f6b0253a0800408009eb0082f8801e082254300096c801e080aabf0002a0803605e6d400020801625009b50806c0801d750016d880180806ceb0003288016057234001807554c00140c04ee70000048036030e78001e0f3394004e08000b3080018511c92102141a413801d64efa7c000c14419c00461746d8004a08132410003c4803609974800340800bb9090b40801a0811269003aac81200829321000094825821f98c01ae08032cb01b3c0803e2726e4003406af8c00443c107c00220801c73002730805a080023b3c8f6480a8,
  0x8000f108005c9013b150034d833fc0006021a80003e084773500049c80720800665007420802e0800071080049d04644d004e081027100013880060800883161e14807e0807c8b003a20803c04cba8000808b13df00003880180805e73010288805a08358eb0002ec806c534f44016c060d8c02c408190a300123c80200feadc0006080949f001270805844d7800074080346901430882fe0800e35001644800c26445c001a447fd00018062720001e122cb4005a58c3d000060cb0440024081ead30015ec800ac53478009e72f314003477d2f4001897a5bc0002080007f0bb2b0800a760e6c0120080f56b000144800e29668002d6080121d385e1c81180801ab9000e0481d608268c10001488352019fd40192080015d03e85080480d93e0000808b1983000050801e080008b08000970b0555003c0834b37000884801e01d06000120359b4000403ee5c002a,
  0x811bc900305080180a22c0001e080025f407a8c80a0061be4001aa59b3000101d50b0006e22b3ac010801ccc4001c0807e910002dc807808008c300dc44803ed27ae00004080034700b7a8801808001af00d9c8803c08001390506108012081393f003c3c803c18522c001408058f1020cec80220610c80036816804002c29ba0c01780801885024b4c816408bacc014e041610034a0820d2b00152c803a5a2478002a1437b40014095d49500001480220800089027ac8802c08002dd0800443017051000a08003710108cc80060801d9f029af0809608019b500789c807818e7fc003053e4ac002a0802417036f00801a086b9ff00008c804803e2f400b4c4b3ec013e08000a308006bb01f2e904240806241000a508020168110001e0800d13304c6c804c2c7ec400140398fc048a0801349002940802c0226580028043ab8005615ee24003c,
  0x80043f02e10880a208ffec00e2080187d148ec0801ad3ed54009a080061100766880180805455005dd8809608008f5bf940c8276080028d0800821005a31013eb6cfc40156042168001a75a69c00ac0b949c004a0801fa500a928800a080017503147c801802604c00920800259080057701096100427814b40004080163907431c801a0fabe000ac03cee801f2080004f03b484806274452000b4080103f00a0488048080044f01ad38806608053410006dc84680cd99c001e08011592f2510807c08033250008588012081c9f70005948132081f62700033080069fe13c000608000710247988018083295d000108804a05c3ec001e0cec38005a0688c400a60803067006c18800808051cb000808802e056e44000e0b64d0000c08001af048ae8804c0807aed002d00805099eda00034039588007a08021d7018d34805e071448081808006f10076e880281ffab8002c,
  0x3acbc0013e083121f00053480080801f7b0034e4804608003f113a4488014033e00000a1e0a14007a08001a500a628802e040b0c0560080a22900a7b4809a080c42d001a5880140892cdd000080808208003d703cad48042bdaed80086080038b10e70c8024475e2c006cacd1dc001e0800b510039708058080009708002bd0d5de1002008062270246e08066080229f0f36f48036480de800c4d733a0015c09d4e80066270b04005a0800251271d888006080007f08000e502f8150048518ba4001e080c3950056d0814c026a08043608066950032c4802a120978000630ad04005a08044ad00e088805008054130213b8804e080006b043ff481500800a67007444802e080034713a880800e0803e7702f54c8042080f5fb0015e0807286844400360802195000a10806608003d71ccbf4800a08000ef0da9d0806808008150ce12080040800cb3005628803c08003130103e0805608009eb19ee6c8094080098502ec448062,
  0xca8a80002b48464004e08061c7006e4880280803c010081a88008080015d19a0c883487591a8027401e720003608000c10800239021e6500620800f07075fd080520805e9f01cb6c804824b5d4000e0800edb032ea0809603501400107f0f8c00080805387000944801c3edb04005a13cab8001408001a51a6e90802a09a2940238774804000c0800a7b00186c803c08000ef02109c80300803481036aec803032343c002402007c0044064d540052cab85802c4c211200002043d84001208008710f63b88024080a5e900359080160800a6f10451480c01be994009c0808e8d00597c83806fdbac000a0801dd7000798800e0800eed200a04800c0805a9502ebbc8030080047f144b4480340801039004b3c81b608004e10eded080381197e000b405fcc800ae027d0c00525468e800a2080020b19a78480620801feb0016d0808408284e10001288034,
  0x5259800100800d6937cf68801e13c704005008001193cfb84803608002d708004250062010010080291102ef20805608a2e2d00004c8042083ce27000230809a08ae3050000548018081d78500096c802c02cf14002e08002abd22b68800208002ef0fc74c80460800119022b7880140877e810000a080300804b250062808018080696b015290801c08038d701e70880085d9e38000c080017f172870800c0aa16d900000880be0cc2dc001e080015126292080120f998402966f6e30006a036684002c08077cf000d7c802808003fd01c7c480504949e4006a080bf5d0026a0801808007ed0f77d0856010b8900114026218000a030c0c000608001f7007b48802a0803ab7000bdc80200b39e400060800c110021988004080017f00ab0080120835b21000144801accce18001008b75800600800115080035502c26900aa08002f9010f5480a00802ce9011e2c82d8080fbf300109c807208005f3003560802e080010f281d3c8036,
  0x215b800080800aa907a528801c0800503006f9080fc080e98006208005d50729ac803a080008b1e0ea08020080017b1da2e084900803ec9037b008006076ac4001408018b9026ac4800a083668f0003a8801a080006d16f36480d0850f74033e52aba8011e0801ddb0042848006590a600008081562500017080722d5b2400060800241011660800408028c10007c8802a1619c400144705e4004e080025794cc00808e56d6e400320800b57021b80801232d1b4005808001e701a25c803e08002b3691690802e080099b002c94800e03ef78003408000a30257708012558f6c003808041150087748004080040702e53c805a081b70d000900802a2393ac018c0802209005424806808000ad0c4b6480be02f808039e080013901ec94839a254628002a30e8bc0062092a481000040803a3a32fc0002022af8002e1cd304007a928ee8001cbb02c0002c,
  0x20079800220800a1f00ba3c802a02f490000e08090df0048dc801e379618000408044bf000450803c05f1d8018c1a466001207a05e00576083db9700030c80301bea0c00489576e400981bec9c0042081c279001e1080100b7ab0006c1f4b0800060803a790018fc804a080edbb00029880240803cdd052e10804808009770703a0803a0800053960444806e28bf700042287d4400100800d871f098c800e37d210001203a4b400420801bd10178e88054081de87001340803a1b1c8c00620474b8013c080007f08001190ad49100aa05c1c4002e8f5f200008b4f2b00024080068500489880ea0812dbb0000c4830c080240b001fc4819283394800e40822e650008f0800608062ad00da8c8058305604007801aae400487511ac0054082913d0004d4801e08000c502feb0802a2aee1400028e00d8005248771c001e,
  0x53e1ac014401b714007ea4c0b803b0083882700029880224a7ce4000e049da80006080163d0200248040080155f000a74801e0800cb50291f0802436322800060803865007b6c809c19bb1c00a80800ce33699cc80060e9358009e0800dcd770234805a0813625000278803a080076d01f82480080801d890517f4807e5af2780072098541300001c801e01cb080064080b52d001290809202aee4002208009eb0099d881046a20a000543770380016080210d005cc482601360cc001608001a5009de0857e153ca4004e0800c2f0018c88034080017f18a92080a81345b0003c63efb800d84c6f38002c250f10000405ffe8002602f7c4001c08011d12d399c80720801d7d0007e080020beb3400720801697018e08807044ad68004808070750002e880080803c0d0067e8807c0800095082800801a0801e89006dc48034082a3c1000084803e,
  0x800d79002154809657ae300026d12cac001c0800757275acc804a080782b0016d880480805d0b0072b8809c08005fb00ccb0800c08043b5004228800a08005811375ec82b2080021d084d8080448057c801c20803d4303d07c802217b950005008030e5002bd080308262d000480e1260001e0802ac504ffdc80b4080062b0042d4800a57220800b008025cf000de8838e0206ac0008d1aecc0016080004f03d3b0803e080550d00d5bc804c09744c0042cce4180018080003508002c50dec49004a080d8fb002194803417403c00d80b6db401881a923400be0815f3d000d5080240b92c8003e0806d6100e54c800a0205080036022c4400a80810a030000e4807a09bdf80172be7b440050080033b00868c80960838ba500009881084300b800c408076db000ae080869fb5c40018080002f080014b17fb1d0096055558002e01d78400b408000a3080016701e27d000c,
  0x500000278f338c0c4080c56b000948804208001e7297624801e77f538001801bb2800ce0401b400e808002f500b22c81e20807fcf000f3881967036a400860802615026720800a1b0714001e080088303af50804e08002a50066fc801406c9c4004e0801039015d1080525f93ac0084267e3400140800409018064819008002870069e4802608006c500a8d0804276c27c002a0800a6700854880340801b050039f0800c019968001208068c5007c5c81a00e5ad4008e082789b0000788014059bf0001603978c009c083091d000444800c4c7dcc000c1dc064005008001c103833c822c08006cd00d0bc84b608025f7002628806e048c1c00044d0ff40042080018513f7d080180801f0f002460801a0800f6b0032cc80060800b890181a0801e03af84001808001a3164c9c809039a964009c0825d11000b7480580803d750591cc81382a246c001407b604001c,
  0x8002c500952880620831e9500080c81f808035e7014b3c814e093d58100001883a8080a87d00073880260bd90c9000004800a10c128001208004a31a0874802c14dbfc004c03fda4003e05b40800309d28f80066080f58d00010c800c8ff60c0022a941c00020080001f08001e748bc01001e081f0f10000dc803c10adec001608044d70157e0808c0801f4b0ba39880101a7ee8002a080046906714c8032023050019cb5c2d800a2020cf4002605a448008408016db1e472080580804549000b708020089ab0002e080a3d50006cc801201c77001f40802d43042148800404c200000c1886b80170081ce9d0008c8818c080061f0046908052084d92d00003c81f4d31abc0106080040700385880020800c7327311c8046084d0dd000108800e2b978c0022080033500f1f8807a080afb700171482880805c2900027480d0080015d08002810221dd000808000bf02b4d48010ad5974004a,
  0x766440194084c2590000ac80ae080a2d70018e08028034b90001e0801e89026f7c806c0800b99a8e01c80302d82ec00200801acf0ac5948166088a8ed00003080063d93a4007e0804325013f3880300551e8003601acdc0098080a85500205480600d49cc039608003f51469e0806a0a70ee900000c800608044fb030c00802a08014e31bee5c8042087108001a08003051ef81480d83bfc5402c408005170050448006081f34b001610807e81c16c00160494880006026ea4001a079628001c0801a89035730803cb9e9c8004e90de54000e080026b3d9a2080040800d1312e5c880480806da5000438800c048a50000c080c697005a18804e68b7f40030031fec00180805e0d0008c4802408000594b1194804e080ea4300607880e696cc5c01aa03aee8004c06d650003003627000240800a574ff608801804cbd800606ed7080030,
  0x801f7b00a86c800c0800c2502504480020815dd9000248800a08020ef0054848014074a8c0228025ffc00f6080bc45003d908052080074f1fd7e48146080385f0059208016082ad790001a4803e34f20800160801b410400bc801a081b67d0003e88004036810009e0804735011adc8028c62bec018608004b100a54883140800517065d108004da07d800bc3df1f0003a02630400681588240010080017f024fcc80aa0800107080023901128901a81248a800b40803923072de0800806ddf000100800ed501e5708060034ef00056140474001c08673e100009c8054080b7cb009954803e089384d0000b880880a1658000c55674000b0080023b0090e081000810e8900036081d0489bc0014a083753d0004e482340801b3100199c80300800137080022d01994d0052084251500054080300800029253aa0805003afc000160597fc00060800623017448807408015bb0e27e0806a01b2c40054,
  0x47c0b400f40803037065de48276081399f000588800e08043e70024bc80b408002e30caa2c8006084e839000338800a0812323000b1c800c080008908000f1395bd5005c080157d12f80c804608107150001c88132adc27400362b3908001208029e90021fc808c0806e290063ec809a02d04800680802bbd005c38803c0801c090010a0802a08007b505c1d480b8a351d4010408ff77f000034807208038e3071a5082e854d2e0003a35a4bc0134134b1c0004083898d00008480b64e4b100042cbf32c000aafd2c800ae0806b9f01739480300a265401ca08018b30e5808809008014d50027e8800a3cc84c000608146870008e8801e08006ad00dd7c80c67ea9e0003608002872a1404806208007f700cfd0801c01a358000c03c960002c08060d901836881b4a5e6a0018808000a708003e502743100421d911c00104605cc00180800313025df4801e0a5d80005608070ab00067480b8,
  0xd4226c00740803c43003094804e06aad8004c13adc000d896b0d00026080179b17898480120800dab046fa080040817065000468804408352850000b080420697fc00420829c0f000058803c3e7c50001e01ac9c00a603d51800a4080006d065840806c0804807023998803c5a9c50001e1b718400580203dc000e08031ed000908813205440c02ce0804a8900ee68800266cd1c001cbfcd0c00c02f8f8c00320808c7b00282883cc080871d005990802e080655f00600c8038080006b0351ac804c055dac008478534c000c08009e300615c80b4022b84004a390f5000cc3c81f8002adbdc04006a080222b0629d0800e082677700007c802e080011b08006cd017e09002c0b9da000c608192470005248006031018005238b74c007ab3f99000649f41b800603ff37801620802bf3001adc800c082bc5100075c80c8,
  0x80028108fa84808a04e9d801444028a0000c082c327000108808c099988b00001081aa080be25000e7480360d805000360802add0008a4805a080017b08001cd011b3100ae080a83700146c803a0800089064140803c08001fd080040900c919002c06af30006c080e80f000db8801e08068bd000d9c80243f3f64001019a4cc001a08002d7074cc082260800985009024825803af5c000e043b08002272bd540098080083343826c80ae0822fe1000ad880a0403ab8000e0802a1305500c801e757f40007e0699a4001c0289d400260cbfc0001e080108500607c80040800b2d9e2df480320800b2301aa58801e08022e1041f84801e05722000d01e8280010a1795b400e23716b801440e2320066c0804c0f0031f880145f93e0005a0831ff7000824800a206ec800080802e7f015ab8800a080037101458c80320884500016080026b093f248012080010f0421808012,
  0x49e6c000816382c03b808009ef005dfc805008006cd3fa37c8016088bb1300003081ac413458000a08000c5080016f04c645000204f660002e0800cb5002b44802008000891151d4801c512d0c00560693e0002201e68400a40392b4000601d6a800665adafc00a25d5588000a138b94001a080013d039890802e08079cd01547480180807d45001884803c080023b00a524803629c10000fc08001eb00b5c8825e0468fc00bc08074fb00383c802a080023b01ec808016080745d0174b480060b167800501e0b4800422ed96c00ba046a50046c08000e9013b4880e604a0e4004e081631500235080183b1c4000720bc6a4000a082f62d0001c880480810e1f0003488026086924006a0803cdd0020b880060800355080055700738d000e32963000180800281080065b0077c1002233b5d402880801d1b00369c80c82b3784017e01dbe00012,
  0x474ec000608086a50006b8803a26a984005a080011b080055d01ad9100181cb9000024080a8a90005e8800208004191148ec805ecc430800ec0803cdf0006e0801e08001cf261b14802208000a7080045501b7e1001e080094d1b8ae480120267c0003c080568001ec65cc4007e08afb6b00003080320802065001dcc82fa0364e800e4080135d3b8090809a01b45c0006036c3000062af92401020809413004fe0802608012af004844802808000fb03366c80444a12fc001608005ad008bb0805008003550241d0819c08064930007688066081f75d000b4c81bc080007f0229a4805c65d31c002a02ce780052081d7ad000e7c802608022251062f8803403a9b000500800a75001e10805a08002e701829c80042b092c001e080882100e958800c0e42a000aa08011a7001dec806c1e979401000a14fc006808002570254ec80ac2e9f8c00e6111e80010205306c0070,
  0x800b9b002714800408047bf0082bc812c080229100197480b00800fa3002d5c80cc0b3bfc00285695a4000c08023ef03b5ec80020df420001c0803b53052f0880080821905000418801e08006f158d1f4802208006651b1d5880f808145f900011881fe080059f0044fc828e08000b3081ef08018080060d0031a080100800017261fc0809c01ed980026080cd0900019481a8d91f1c006e0808cb10027d0806c4a166800dc5dc780005c080020b305218803a0a9d1c0012080279b0222f0804a0435d40034080dc7500108c815802404c002e1406e8002408028130032a0804e0805f3302636480a40875c6700004480a60800a215fe8f080140812bd100080882d0080970d00044883ba106b64004c0b8ee400180f993c000803cc44003c01c214000a08005291a9cd080120801d39000f6c8020905a74001e080007f080042d01f271001814ef40005808000c71317f081d6c8778400c0,
  0xcfc24001e0800355023988805498bfb000320e1e3c00d2a64108006a0c97d4002a080007f07ae2080d4082e253000788810808ed480070b41248000c08010e708b23080600f789000140803eb90012b880403b3268004806cf1800bc140480024031cf0001c608056ff03218482300cd6dc000601a9f8000a080319f0548dc800c47ac0c00360801a7d001a7080740807721001298800a21492c0026080512301bd5880220800c8313dc0480062a67980002081eb3900062c80ca0822f910000c0808a080d46900846c818e08004a9002f5081607152f0009610000299de0cc8026384ff8004c08252a70000c08008d6ea1001380be34003ee083f11900003c81620800859aa6a608018080570b0059d0802408001a508001b1025ae9001408004cf018e808064080dd8700391880261e76e400302bb9ac00360800d01002ae0812aa2432c00d4,
  0x8003d70b9d54803e08163f90005f08064080150b0022388176020734003a08000c10157c88024080021d00c1e0805a4d2cec0032195748004c0800095080015b2abdf10032080049d4fb544804e0310f0001e080109d0010ac80245973bc00660807243003f20803a080158f23331c807e08594cd0001b080ba0802851025fbc8014081c8350000dc80700800b8d47c4fc80c00800611002dcc807208000c5b093d080f211042c00f03c32140016080009708001370bade10030127c80002a08006a100351c80320245a8002a2be62c017a3651800192bab504009c0215fc02eec25858002a6a3c0c0100080130d0137c480840e72ac0018028eb40054060864000e19f0d800520fad7c001e08001990f4db8800688dc7c000c08024cd0d03bc804802091c001e5d2da80030080dd57006ca8801e081e9f500039c8056189fa0000408c0bf50000188012,
  0x6595dc00162d81f00048080012508fdc0801a0331e4002208001072ccb388068080007142b24880520800599006dec806e045ad8005410db7000c60801a8902102c82040cbb75f000004808210b9d8001e487f44000c08799c00c02f663400c61501f8009e51742c01e608020b110fe1081b40615a801b0b642b8005008016db002678804e388e3400184d120c001e0351e0003a080202d0f83dc80240ab8f4002408a062b00009c80a81d18040006080af57000480802a0801d9f031ac4801e080993d0089d0802c081b98006a086312700003c802c72d3c4004e3053b00012080ab0b0010cc80460c80a0005a0ee7dc003208000a3036da8800a080319904b0b484580802cef00610c808e01ab3800c208044ab0004348004085d83500006c80b00802bf30249bc8034080096b21e3648008b80f8400c00800035080007f2d1c0d001c,
  0x750264001e0bb9b00060105f300012080571f000c84800c0832e310000548030c7664400261a76880048b79f28005208008f900c39c80240800bb92259fc801808011ef01d55c804204c068002a1d669400320925e69000020804612cc0c024c0807fc90013ec80fe0f134000400e37c001800809a8b0036c0802aa0c8cc0056080074b030ac0810e8b270c036408003f500c0cc80ce0800ffb05f0c0801808006c519a8f0806408597af0002b8800e081f72d000c7c801608005650504008008062bd0001c4dd708002681bd1c001046e03c000e0801edd005330804c08023e3056c588104080de6d0033d0801008000bf03aa70805a99cbf400081e36ac04420819eb3001188803c239eb00078080205f030b40802447854800080458780154a57d40019a080c96b004ec4805a0812f490003f880e208086a700bb5c81280801ec70070ac8024,
  0xfa72402a608001190219588016080886100237c8050175564001603e70000680801c8b00461080420ba995d00000480e20a1ce800720bed4c0042052f8000aa0bda9c010c0827c9d000084802c9ed65c004c082c94b00006c804808092c3000d5c8048082e115000ad4803c07671c00aa6c6c9802d60800da34b7e1481122cac48003e0900e7900005c801e7efd700004026928007e0801fb5000ffc803208198910008a8804c0803dc1041cd080480802263002d60801e0800fad0f479480140800fd30d6e94800a0801319184248809c166410001e0541d40122080083f0037108048080160f01bda0819e080240b02377482160800f0d0365f8801e08010c902e36c802a11ad78001637719c009601a3d0006002fb50002a9ea354003208004eb2491b8808203ebd4002c02938c02c43ade9400122a0c1000340913485000048807e,
  0x44a4e00008080038f016fd0808e080d4f50007a480b0030514011e01d5c8003012271800080802dc50723088052080bd6b000414803c080107b002ba4807a08011d74033b8804c148d4000123ad844004218da28004212d0a4004401f9f4002a0811bc300381880d61065b40054035dfc02e8081d6f90000cc821205ce3000b2083f2030000b48014080052700501480b482846c005a01b2d8000a08099cb0004748012ae4050001408041bf001988800607325c0046080006b022110801e1210a4008a084088300030080382e0cd0005402f60800240d31600004290d4800500b1d8800840814e130008b082ac080a7e3000cc8821606d51c0124c045fc0042022560002a0e77ec005a09ee3800021bc3a4000a080098f001c80800e222f44000c08006c5004f4c802208000e90188e88062,
  0x352740000603402c0002080a76b00d7f0803a080064100579c80d248bfb801e645cf6c002608015430de980807621834c005c080bde3001ec4828004adb4015e08001d301406080240800277019738803c0d5fe0001e08002a508003f5011d0500e80809bdd0006cc81c4193d8c003a080055d07ae68803ca4d120002a022cec002a080089b09598880140800a63004370805a2abfcc001e4ec3a001da59c9a400340803feb01881c802a08003e5030f90806c0c65e800480c1a88003207dc0c00460846151000138800677cebc0068312c8c00960809f050005b0805a0801d1b04b16c8046023670002008297df00011080100801c45000c30856c903da800c008001b100bab8800454309000120948bb300000c800880d194003087758c00720800e17236b4880160703d4001e080074b08ad50801e03c1d40044080035b6a9b1c8046,
  0x8015f700275c8208048264003e10fbd000640803d33000f78802cb77ed0002e0800d3d003bc4801e5ec7e800080826a80018238c58003405eef00068080813100b840802832e6b000180456c0000c0594d8004208001df0435e48090080474b002ff4808a0801c81015ab08024082e1ef000138808401d2e00012083637300041480ce0918c27000020803a0aa0c4001e083d5d900033080320b44fc000c0800d2d0515ec801e082da09000818807e0b719c033c431a04010e02f5d80018084fb31000058836c8ec160008408212ab000938800a080003508001f3173005001e080019103f5e880200805683003b18803408036d10031e08006080008b17b074800c0800c313a908c805038c4c400a6096630000e22788400100800d1f00a074800e08001071cabb8804c232fe000601058a001040800af3093758827c0800509705620803a08000df015cb48036,
  0x2800005542388c02c02966000580800b3f0851d0809c0fc3a8003828f1f8000608497c00220802da103d7288014080b1b90001f08078450020000a0862f7d0000548018069f84005c486f5c004608035bd000438836e08001bb03ea34805e080045d0c3c00802408003b30b17c8800208151130000dc8054080468100133480460808777001080823a0807033003a8c802c0fcb2c001892d53c0048557aa401de08008db030ca880c005cbc8010a08032b3000a648028080b0cf0033cc8002080026b007070803008015110207b0805a0802063002d8c8054080df8700373480c40580d4000c6f7f8c0014080645d009a34812a083313100016880624aa3d4002e08008ef0122888026081315300199c80be08007d30e34f080f8080393d00122082d008003fd0e0b008166365f04024814b6f40034a4214c001a0804133015ce8802a46bab4003401a5ec00240800bf500369c8044,
  0x800ffd006228802672122c0042080e53f0002c8811a0803091005e9c82560800da30019f880323770fc00220800f5333936080560800133022d2c802e18e1a803f808004cd003fe880d66cdaac00360945300032062d8c007008001150d6efc802614b700003408004e10117d8800c08378f1000180801e080134500c80480200828e0500013c80102e44240008242d74000c0801e2511f4a480e438323400ba08000b3037a8082020848e69000054803e08006fb0028008094048a3801a00815ba5001fa882ca08055c9023954823408065fb000fa4800a0800dff034ae8803006f10800200801915001cb8802e080087105871c80420c6d9800300800745003ca88038044de8005202879400120ae7b000380436000030080199901532080520809f910002c4801a021818002a2cb3f4003c0800a9700377c8228037cf4027408010790044c4806c0800061080007111fcc5005a,
  0x17857000700b1d50002c080380501ebf88012025e34005a0802ecd03ec2080dc09100801f46c6040010c08012df02131881802bca580260bd80980012080009d01912c805e080011908006df00d219007239045c000c1267a4001e3c4bf0008604069c00a863a73c001208036e3000730803a0efa3c00b40e904c002c02250400060800269124730801e1ab57400822148900098080d9ff0038e0801c690888001408007d34a5dc0810608016150087b480960800c9d062ef8809e02161c007201e42801f2080009703820c80de024d28022c080667d0081908042d99764012009dd3401aa07702800660861d5100003c80140a08b23000014801c0801ca300906c802c4fab7c0006415048009003b06800780801c4f00bae880340820237000150800e080264b00acb480de080009d08001c9096b690028b9d3180018,
  0x20b2c0024080109d00296480622fd4d0006008008830d1b708174598f580186091d53500001481a408028f700067c80ac08a7740012186f78008408000b308002dd0e217100262af38c00220800a7b00990080d21e2214004409c9c4015c0800239b750fc81480800649020124800c0920f6d00003c80300801feb0189b480060800f7f013398800e022ebc009a3164b8007408026ad001d30807e08145cf0002d4801c080222505052c81be02fae000480800ceb1ac890806608019c70ffcac806408042dd00516c805a024af80030080163321f7c8802c080096b031c1080a0081e51500009083983c59e0000a0802fc3017694800e08004190484f0838473299800460800eb90030e4801e1fb96000383139d000420274fc004608000fb010c2080020824c3d0001dc802e0842e630000c0800c080262909df0880320803aa9048e2c80ae08024190c7a0880580804dd7013158804e84d8840116,
  0x8024df001d0880241ff2a0000c09107bb0000288004080062300b880805001a9e003583886500134080283104665880281b48a80024081fb31000390800e0840bf700011c802e059058005660609400365cace00076914b74005002188400be398b08008a0805a9d0019148002554480002a080dbc70004ac801205bb38001208014750c95a48288477f74019c08017a50138e48030410784002008005cf01d95c8040080006b8faf248056080044500aeb0800c9fdd4802681081980248083fdf30005d880700800e57031518802c0800c9500dfa08024080098f0265d8804c0806cf50102c080300803dbb0049e0805408000c108000e529da09011408041090045908020080048b043df0828e080003d1d19348046020b08003c080269f0015f0803208002f500ecbc802e07a0d0006e08000835e66f4802808159c100029480a208007bb016680807a0986e4005e080d9f1000270805a,
  0x84a903000034808e08009ef06be08806c08000c10836108246080026b00dac480240801639006d74808002eb8c012c08005cb822b14802a080015d080017f00ccb1003a84b31c001a08009c7022a6880060800107022204801c08007bb0501848072080572300c5a0802a36a08c0018161814008608faa6500001081d208036370004448164080481d0184cc819e080560f003988804808005990c24e880a803521800100806a370007c88006080599f00029480120cb5080018a18fc8002a080bedb00036c80327601f0007652490400660800aab002028802c0800259080049d00a9010048084504f00019080160801ca510182c804e74f0b802de08069b300146c817808019fd014154804832709c0012080007108000fb0433c90020c16958003008780fd000028807c0a527000ea081fedf00017480740819dab001b7c80420875371000050819c042e88015c0223800084080017b00e2f88050cfd628005a2d1394001e,
  0x59be3000120802fdb01361480207b9a9c003008049d3013ccc804876ae0c00760800871068f10800ec2b7a4004208015972e63f08004830d180026080076103e41480ba08599ab000068804656bfec003602865000202143d00004b1bf280048082a31d000ca880085977b800180814fe7000a5880f655dc84007e0800869cd6610829a080094d005014858c02ad1400120800265010920802c081034f0009e8801e0815ea70023ec800ac4c668001e0a9c94b00000c802406cef400063f886800320800269290b3c804c0365c4002005d28400d81d6e6400040803871001bfc80802a169c00160801c550db708804419d0c0002a0801ea1001aec801c08051a300648c803c08003970356c4800cae80c40038080188f001f6c80e208008f9694d70801208006d30056dc800c08006a30027fc806e8d828801484d12b801b03200e80062,
  0x802b4b00a4d883f631060c021c0a43cc019e082865d000638800a804f9c004a06d7b0005208018d90a857c8012200ec8002408042550063c0803e080130700a92480580878b17000024809c097eb1900000c80f008025270008dc80180800233016c44807208004b1052b78800808006fda3f4f8800408038e1001530802402b9f8002a65e0d400960b5fc80062499864000409a3ec0024085854000c09971fb00000c8002080089f001aa882701bb858007008001c9087348803e080059f2490d48010019dc4006899ff1c014208003f501e6a882fc08027d101eb5080b82cb5c0000c1f65180018afee88000608140330000e4806e081919b0003108006080074529a25c8066145c48003a0976bc0020153d34000c16cbec0012c52988002a0f2024002205b7d000900802c4103e190840808036cd000c00806c080d03d000198803c,
  0x8005150760e080bc166c78004e4aeea400e808156f50005dc801e0805aa9000f0080440801b6500594880241781b00046194ba400ae080f9e90006d8805abf4ffc00020801f51000cd08036082ba0300012480300bbad93000004806c45c4dc00640800061080006b092bbd00120804705017100801a08074b9000904801c0800419004f2c80203d18c4004012d9bc004a0802c77014a4080520804db300b27485ae2cb3400448080067f2411d080180217800002094e757000014801622c830001408010c1045a2880282933e80044080229d00a190803a0d5774004808003d71abc7480260800509995600801608034450012fc80360804577001008800811c618000608077ad00145c80160801a21226e608014088dd25000028803a0805209000f24800c0831ee500038480620640180054088b89500010080283f6630001e0800e21003aa48014081f4400424bfec800040801f4b0053408134,
  0x4e304006c0a5df400a20801a7b0ac828803608001f701495c80240f36c4001677629800b40800313007aa080425ada7c00ae0597c0000c8064d80006080bef90005dc8020080226306986c8058080131900102c815208002a1038f4880f6080289f01a80c800a08004070075d88024080016740d1c0800c080222100aba880420801b3701146c809c059c3400120aeeb8004402594000540801d3f01fa3881c0129d6800e4083aa4b0002d081b608085d30002048182737c200076781cbc005c01ad340024080051501a0cc80ac082c0930001d4803808002d7008054803c31f65400240801b4702e8f480580800b7b04aa3c80921612a8008e09f27c00726478680044108c1000120800097080010d25de25000a083a60f000438800c0e7b400104080076d07fe0880b208001159fa25481ca086a3030000408310,
]

theorem S0 : RSFrame.seg 52065354000000 52065354997574 0x410400000110500114000114100410414410114510114104114100110414410014514514504004414514514014514505155514514555404554510554514515155554155154415551514104555514555550554515555555554551550515555551555555515555551555555555555555555555555555555555555555555555555555555555551555455555554554555555555555555555555555554555555455555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065353991808 0x0 D0 7494 = true := by decide +kernel

theorem F : RSFrame.finOK 52065354000000 52065355000000 52065354997574 0x410400000110500114000114100410414410114510114104114100110414410014514514504004414514514014514505155514514555404554510554514515155554155154415551514104555514555550554515555555554551550515555551555555515555551555555555555555555555555555555555555555555555555555555555551555455555554554555555555555555555555555554555555455555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065354 * 1000000 ≤ n → n < 52065355 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065354000000 52065353991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065354 <= b) (hhi : b < 52065355) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065354 52065355 RSData.cov b hb hlo hhi
