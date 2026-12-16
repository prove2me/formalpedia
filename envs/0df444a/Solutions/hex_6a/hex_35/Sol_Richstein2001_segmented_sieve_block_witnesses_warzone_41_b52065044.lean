-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065044
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:17:19.698539+00:00
-- url     : https://prove2.me/submissions/04bbd7c6-d0dd-49b0-a3c9-f690100abd72

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065044. Every even n in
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
  0x806f2f003d30804629fdcc00420800de777670080240804ecd000618806e55e3bc001e0280a0000c2e6208008a08000a71ed55c801c0802861000d8c80023d08880022081540900321c8012082242d00015080267e115c008e0803eef01036880aa0b5a6c0486080215b0013d882ca030ff4003a02be00004e081ab5500030c80845363f400481f3cbc0006080002f08007b5065f410020027580005802cb5000e408002cf0107b8804216a4fc00125c5e6000a8c17cd000480800e570010808008080c92f0002308018080011503e2c0805e094d41300000c802a0ea8d00008080ac4f0009a0802a080004303974c8102080315d0009c88004080009d1478408002079c6c002869e7b40008370954000c0a199c001c3daab4000203962800d068d3d80020080150b0381288082094a9f700000c803008001997df8bc806e6c70e815f8,
  0x2acb980126b559f401f208002c50429c8800a347934006c080161b000c84800cb9274c000e080083f081c98800a080010d03549c800e69942800d60bef2c001e080002b084e10867408053db0008c88058080001d5db4a8802408094a50003f0801a08062a5000484801c6233ac005a0805e2d00bd90802665633c004619570800020a2d04000c08005db005ca4807c0296ac004a08004551bf010802e1de52400f6080696b006078802c159a10000c080013765de488004080cb65000210805401def8008c021a1000d8080022d008140804c4797a800120902ac003e20078800040803299003780805404e528024e04867c000c0815c0d0003ac85c8b0679c005a080026b0df3e080440800061080018d0c46b9005e08079f30002648006066cf0005c0800ffb0a52088030151d98004207fe140022080c88f0006f08042099b7c000e,
  0x1ea3402a6564520017402bee800460800727045e04802408066c500290480128b6b00000e080064d056f9c800a347c10006208a204f00008c80b89ca6a4001817c9dc00600800f43001fec823a01b01801760806485020fd4808e080121f2a7290806e0804ffd00355c80660801723000e488012a65a0400700800f670106748056238be800a0212ce8002c0800fef001ac08246080169700346480b8080e33900018c8230019b6400344fae5c003008066010009cc801e02cb20001841da500026081958300080c801609ffa8003210987400280bb0ec035a0810e890004b0800e0800fbb000f948036080bf8900081880ac080a4ed0002d080320805e210002e480840805c3300079c804808011e700196c80400802b1300078c800e0801a2d001d18803008013ff0a71e8800c08001190f7960808867c110001a1add0c004e297e0000e40301880030,
  0xaa5180036085ec150002a48034282b34003e020978003c02b090009c0864f03000098807808014710097a8803c36e270003601a72c000c05e69c004608001150211e08030080925700030080060804409006e1c8050ad2eac001608005176a10588018091096b000048800802cac8002a17863c00540293e40034080031d009204802c080f02b00610c805e080201b05727081e0080047f74c790806e2e1c140048080efe100017c807008092830001d480084eb1140094080006109f504805608007d300368080b4080071f177ea88006087ca69000064809008003c72b2964802e0801c4503b5b0800808000e902d8808006080963b00b86c80a804e22400b2080142f150540803cc01098001408015bb0083e0816c08004c70056e881a01f6738022e080387d05f89c801803d454000a080312d000828802a08001b1080064100867d0012080009d08000e904fd11014008019b502ad7080280b26e0007a,
  0x8007ed77f0e4805e7a27e800660801bf70031748066080052f0036c0800c0802429100f98801a52097c017a08a3aab000080800a4ea83c005c080132700157c81680801c8b03067480780847c400ca08000a7821520820a54332400420e3238001e0609b400260d13c0005e29de1c002a080038f00441080cc192708005a08023ef00cbf4808c0809505010c64803c080fbb10011d4801003237c00620802a5f0cae7080280827b3f0007e0808c0805dc70004288124080074f2e0bc083ce0955cc00340804be30112ec804a20a728009073e668005e4c29fc00086f12c4001e08001370cf800800c080410900cf28803c06f530015a082307b0004448096296cd0003e09358dd0000148064ab59dc01ec60e5bc008a01f4a0001e0801741000dd4808c09a61e9000014804608000ef114180816201fe9c035a080080f02a888806e2129e4002a,
  0x5e480008208004bd03129c805a1c4a48003804374800160800ddb0c3a14803608002a1032ac0801a0809f7d0026d48030083637300004c805a2b94380004133050007e0801aad00450c80d46aaeb4047e5275b000260800aa900230c806608039010003e8804e0956d4001808001155a262c800608005d508c42080100800eb918c84080a80b8950001e15678c006c080033b00ae2480b608094130001f0802408179db00017880049dcc200048bcf2b0001a08000adc2e0ac808a080568900e4b88010080017500ac98806c02a2d000240bf5c8005a04f74c010a0ac4c0009001e760046c0846d59000078801408482a70003208094080051b286d588024080351d073890803c080296f00f97880120801d3f00207c80201095ec00b808474d90003cc801833885c00da080673f01bd008040080035517b6808026080013913968482220848f070003108156080f1a50001548018,
  0x7ca31000c603f714000208009eb135500805a246b6c001608000a304e42080380800b89031e7080180802dc5006880806a025fbc00de08009250065708008080051509eb60807208004b11505fc81b4080f8e7000b7c809848f9640012080011b0c83c081f28fa1f4012608002bd00ea708034080146b14efc88026194a8c000c0809a1b0009bc802242fc00000608018b90222e4802408166c1000a8c806808060f5000454804e05b3c001b6080113913bd3481ae042f18008a08004e1057fcc8018027c3c00120821ab5000a508048080139d16cf80801408016af000fe88016112194006814aa8400d6236910018608001677005cc83fe141778001e4f457c00180814be10001648064080074f018a14800c0800859d674b4803603e1f000e020261000244d9a980060080004309e72880720801529039f04818a08000c1045ed0806801a1a000be0825fc0032,
  0x800bfb5bad2480121bd0800054546f48000808002bd0106a881a24f8d7400724c236000060814ca7002d0c8002083b89f000190807003cdb0003c080001318b8c8802008052ff01c49880042fb950001e03d014003e080045d00e998814808010f326f1a883260804cfd00cd9480600736f4006408136250008ac800803188c00283901ec00ec66eb6401b403ad04002a087c0bb000060804e080d6a500210c803201e0a0001608000830e628c80b40800a3d00a02c80322c8fd8002808004cd1d0a488014c2a710001c0d37e800262ae45c000a08021b30ed048800e0800175058b2c8028096ffc01c40802629002bcc80100803143003534803c08013eb001dc4805c0800d8d004a6c801602e99800325ac20c016c13a8d402d60850b3d0001808060029f40000e23060c002e52c128005c080017f080082300e77100602589d00220,
  0x856cf3000220807205920c0040163254002008907d30000348064086b3e9000024800618b208008001e71800480804e1901286880280800035304e18811c01fc1001e480d2580176080012503dfe4802e08028070009c080140d362800880812083000138806e080800f000b74804c0802303006b1c802008b5cc100004c80245ec0dc0046081140b000a808138080141b015270801807e7e001160b8aa4022842d95400223b1120003c0233b8000c08000efada39080368f022c002c0f7f840028381bc4000e083933500056080100a83c0003808005db0337108036080e34d001b5c80ea0823cf90000b0820a0e7c0400420801237002fa880221533b4001a03ae8001922df61401b6087af4500019080045ddb48009627303c007e07a940000e08cbdd900002c8012027280008a01fe8c003015a78c0034,
  0xb5c494006c0843e5f000054800208004eb01bee0801c3d0d58001e064404000c0385a4000c0802e850006e4801e0800223b95bc080120221640036027090000e2e554400060806c3100bf48801001f428011a0805f2700231c806230eb70001208091f100b68480540810817000ac4806008002570c5744800408062ff000da4806c0801b91000924803c08002d702e7ac801808008f5003dd480120802ac5008f58805a02613c00d24a81a00102080057700b87481024b8cb8002c133f00004609d640500000c801208008e90069f08054088fc8d0000488008080275f000f6880820a695c00380800c2f0160f482940ba9f7900000480047285d40026029888001c0800ddb00147080b0046b5000ba0809bb100ab2c817e08023d50f3420825401ac38004c0825d9300036080140197380010045b28000c04950000e68faacc001608005990040c88014,
  0xdc6f80042333204001208003df0685508074080947b0009f88060026548002202dc84003218e1a000d206e3a4004c087176b00003c805a080016102fdf08050090f10004e080075704a624802202cfd0008c0d98380058080877100f348836e4e333400e80806e7500128481101000043551b04811808099bf0008f4802a062cb80062186904001e080042d9d9a088028080035f019ae880fc089250003856d920001e027574004802b84c001e55c74800a20878f1d000094801c380484001a0f53180078020f1800ca3294840030c25b84000c080160905c2ec803009a8e9500000c80320800f0b0018b881da1408f4001047996400060393a8001808502ed00004880860247cc00c608001f734468080b4299e8802ee081dcc300058c83f608003a124eb30800a08000b539a3ec80320801349021f28802e,
  0x8b1a9f0000a0802264c734004208005ad00ade880d4080094f006010806c08001c10113c88054080065500f2f082a608010a305a07c80280744540530080025900aa148004080016f0b71a48018080022d010c14801e09fc00000c08005810179588020232cb80028080b6870053b8803c08029a7007ce0806008068c501f7a0800208017f322548480040800d1f005d54805a3cc2a0005498d2e8003c3aecc000b4164358000c080045d00c6c0800c2d850800380452a80006adb29400900230ec00ba08022a3001df880ae07ed6c00520803d6f02fb98804e19cfa4000299ea58002808bb7800120ba21c00208f221c001c0800c0702aa74802a0841a2b000078803608012790233f480300800dd300126c8042402a0800f6080035f03c6fc837811a1bc00320800e950e1998802e0800d69003114841c03d39c00303a6a8c002423ec0c000a,
  0x3b650031008005510f2550801a08005e708006470026fd0048024bec000c356cbc00420800191d49b30800a080505300164480540801f91025fa480c816000c037008153fd001f5c810a08031c7030070803abfa63c001a0804133005c488004080dae70001808024021528001408003d10158908054080033504424880647c8720002a03069c002a08064210007688024153990001402cd8800961ad2740004080015164b87c80300809161000384805a060540005c087b98004206a2640106080052f00bec88044080028d0678d0802a081381d000604808e080032908005e700ba010032029074001c0800269080050b0069b502c40802d6502e41c80c2080013309863882260800425aa1e34822818b3c40024080f88100021c804420bde4001e07b0d0005e08001a508003fb0098f500560800551190ad8801818906800c4080109d145e908002688ea4007c0805a7f008394800e0e1928000c,
  0x800053080038f0c972d003e236bd00028080a585000960809608002c501e3fc80bc2124f403160804d1b02f5b080a204b47402660803b3903404080645924b80008080031303b608806c087230003a0861ad70000e480060801e4f000810803604128c000c08003df01b2c48014080159702595480661e0e78004c0800f674f5f00800c080642b00a758803e02f57c004e964330005e60aac400aa322f40000408089b9001188801acb1d3401620802a830101c081e40d3e4800aa08043370231dc803a08005fb08007610042910012034fec03185aad3400b6080052f00bf3080703842100074080004908000d3061c89014e3b4684001ad86328001e034094004e0800095019400800a31ebac00180976153000024808c08055ed000b14803c03432400ac08008ad240d8c80e008001cf04dffc8016080020b0589f8801e090f9c003615e4c000240499080104,
  0x7f980c0020253ce40012360ca000702d3fc000089ea050007c08009eb008c8880b052c82804ba08019cf0fa7dc804815cbc4001e08001a500ba18804e080042d13f194801407249c002e08d941700001880b008057a900287880ac0809d61001740800213e364012006b9e401a208001150c3bb8804e032f4c0060c35454006e63f6800072749324001859b8a4000a0800bdd071ad8804e080025704bf3c806252d548005e0864e110000fc803e0801d95001e408270080649f01aa20826808001c900e3108012051594002a0805cdd0007c88018080305904de38800208014bd00ea4c80720800871028b808040080137b011700804a08082250083848046080017b00b2e0815e0c7d8c0048057b8c001c782a2400060800de705b6b0805a0800551029c948002350638001c7aa7e0002a0fd23c008c0804c010180ec815c0f8b1c0028,
  0x80013d050c7c806e080051114405080160807e91014eec80445bf4cc00544f64bc000ab3b860001e074a3c001208005771b774081081b97b000e008002cf08007270054d1008e0803daf00a3d480120800097080015d05a75100380801537003040803a716544003cd564ec007404c04c014e3b68b0007a08000890c3bbc82a601aab000a824874002527623ec0186196d30004608000a7183ec4800e08ec05f00005880720803ad50006c48064080701f0069fc801e0801bbf02a18080127cb8ac00b4022ca40030092ae4005441b0d40012080130d067908801e084c8df0003fc80362506e000a405abf8003c6698e0002a080dbad000dac8046100001308000352f5f81012601c91400f0a0073401ca077bc0012c02052801cc0836193000330812e99fed4001c08041f90068dc80620800cb52a5fa880040812f79000150801ed43d240018,
  0x80a2230003c88018083e67d00008880640805a0d0063c08276080033d3c885c80c0077454042e0228e8010808015490034b880840800419020620806608008db006afc80760a1fb8004408004bd012c2080044d2e1800440214d0003c9d8b18003608002f5016b7c80400e4d44001a209e48000a310f2c0018b7d68c002c01f6fc003a156cd8000c071910001e08000b5080011502d8dd007e08007c3002718844497d01001bc080690d0019f881bc03f5a001e208002e3909ebc80be080023b48f120801e2134140012080028d04698080185d26d000020803571001c048018071d1400600803dc9001eec8006080021d014f50800a26d6e4000208000e308004ff00f929003c080007f085e4080d8037310000692f83400600c7c7c01440807e9d00915480f008ad3e900003480a03e56a4004a05139800820800f0b079c2c82e40c42aef0000048028,
  0x8005c9226848803c0334500084080233502d55884da1452b4006e9a5cf8028e05492c003c082808b0007c48046080189d002028800c4d21a0000c0800ae50b52d880c6795cfc005a0800407010f68806c08053ff002b5080020822cc100026c803c59f54c000a081ca510010e080201109600030080037702b840800c080017f03a298801e03d9340064080430700dcd48006621978004a08008f900454480880800e4b041694800c03f3cc0068080051b2e5044804e08025cd000bb08046080374f02de7c826408023d50fc6e4809c092352d00003c83fc0801d8900290481ec0acaf4f00000c8008080024103ce9c80401093440044092d340066080991f000970802e1fc32c0008064994000c08411b5000064800a042798008c0800b23332c008004033378000e1e272c00240815aed0001ac800608017951e9268801c0803d73000cf0800208021490f37dc807607c0e00014,
  0x8059e301a4b4804e080010d08fb80800c04bf7800302ae6b80018080160f0453188038168ec8000c0805d0b00203080360831f270007b4803c088930300001c804c080079d60831c805408001a538720480420e4318002c08020fb012350800acd0494000603e2b000b43b94a8000c08004cd20c55080260830bd50002e4801e0811905000118802808003fd027588809809e30800e203272403660800949873b288188080dd89000118823214ae04007a080035b01f6f0803a0222fc019a1c42e800dc392130002608015c500256c800a080ff5b000ff0801408ca57d000028801608019a900bde4801a085dde7000088801e1a95e400042b1d84002a08282610007b080a40801e4f0344a88036b273cc00100802af100da94804208005d10708d88012077a54001a0800aa9007820804c080692f004098805606c23c003c3a20dc004e082b9a900005880486521d80028,
  0xa442000640803ad50019c880860801fd3001664800640ccc0003a0279b4005a05a738001408004e1004af080340813373000348802c080135d004d908094080dea70003d880380801159049f1880ac080a331004ec083ba0802beb00197486000800bc301f0a4801204c128001a08005930523ac803a0813711000480801201c14c000ed919c00046917f0400428236b000180800287782400801a0252c4002208d6dab000048800e08096d1000be48036081b817000700800608037d5014d64801846547c002e0800dfd00f738804a0816381002e1c804808002a1007a5c802809578fd00000c803809c767500001480300804511001564803601bb68002e08017e116c73480a4029ecc003a0803e090005a0805408007bb00d128831a080092500b65c80460802203046d88806e08e21c007208023bf020278840208017230683b4801e2b790800429928dc001808369d1000494801008006170045fc8024,
  0x20280002c03dbe8007e080006b09ef7481ea081a9750000d8802408010fd5334308018c08ca0000e0802f290013e4802e01c338003c1670d0001e845d54009870993c004838eb94009414aa8c019e0865aa300003080260882f5700001c819c08001f3d25b44812047ffc4013408bff4100008c8070031914006608000b5093a98802c08001b101d4e080a208003f563ab8c8018053294003042cd6c003c8ee5ec000a080023b1ff200802001d14000580803571001d708042820cd4003e080007f4b4c90814e081c7d10003cc830208133f7000fb0804208009a9b5db3c803003ef0c004c16091400062f032800800802f5700236880ca08002a1cd3e6c81a6080028140d3a880e86f62b8010a080065b0d82fc80f48a92ac001a080040f004628800c08003050746f08034080085d0c4f0880242126400014019a78001ca2cae00020,
  0x2522ac00067d2788006eaa053c00c00c260c004e080028d00efb0800a0800c7716038c81b608011f51794f0802c21f308004c0d6bc0002a080458f0167c4802a08012d106e6e8809c2290e00002773fbc001228dab8000405a570001206c624003c0800b937fa5bc812e0a49d80132119bdc020a0800c0705b5408018082872300083080220815ae1001d64802a08009ef48e1a8800c08001cf00e46080840803509046e188074080183500edd080400229b0041a138534010a4561180072080026b0090bc8036080013d080051b01cb69001e0800e9502f36c800408046df00dd648012333e70000c080044f08cb3880440885fdb0000508316080356f0007bc8032080c21100884080ca080096b0043a4807402e04c0024108ae4000a08001e7080035b031729000ea62c74001608013371f7160804e08014b7000ffc80c84941a4004604cdb800728376e40042,
  0x80153d050a648064080084102e4dc80180800eed6a52f4801e0800ae55d9000814a08031ed0325a4818c0804dfb0049d480140821a67000f64805808001cf010b0c807408b2c40006043058003008029a101afc8805208017e908e56c804a08021fb00aa30801e2ffaac001e054b080316092720100000c82700817c9500134480244df9dc0024080036d0079a4800e01c9c000420249dc000c08021d70455d4805a08000e308001a308d7f100844dd788009c080011b069f508012080051706e14c80340800503003ffc80200800397015dcc8010848c7c003c0a9d04004811ebe400845a7af400f008013570362348050092594500002c80fc0416b4028e080021d023ba0848c080c18b006e08801c08000354e5070801808004eb3df5608006080011b080016106cb4d000e0804b3b0004a880120b85a8d00000480c41221e4000e0801ebb0089f080c40801697007b18800601b57c009016938c000c080018539984c8018,
  0x8f243500002880280805ae5001428803e08000f13df51480b2114f18001202dbac00960910ef3000018803e0b525c000a08032f90010688048080050300e23880020807c1b00064c8024080044f00a1cc802234b9480050080083301bcb88054709df00034080079f0173b88030080151f004de88086080030503985c8070099744009e58210001ce08045610046fc81a408009eb92ddc4801c08002e70069548080080038fa042f4804608001c9d5bbc88018080143300cee8807433c5c0004e0809deb004694811a2003f00082080017f1804d4842208217030000f8802413c52000460800581080068500302500068688780012080011b01245c80180812bad000114801e9867d800320950fc00c0080fdb7005a44801208b7f0003008001b70bb670802808008e134cb008014080286100de5880400fc048000e080143b01bd6c80069c8b10003a080020b080027704c0bd000c39792c0036080a9930001f88002,
  0x8000ef08002e3087a99002c0800b65152e408096080194900a62480060b76e8001c082118700045080120209f40048027534004e080033b724980801408011f52d2ff8803c08007b501aae0801c08000e504f608801a0e25bc00100af62c00540276cc00360800455099e40809c420b88015068a3a80036081e04001a08008ad00854880281911a8001801cf38004a6c148c002e08025b1031ea881a00801723019d98801608000e501c89c80440800059080032904aca500661643c800d00800a970063d881ca080551b01a33c8088080033506e934816208001f72bd73080200aea100022083040900048c801e0524d0012c08002a5044328801a0f9de40090080025107516c801c0251640014080d82b00011c81c00800305c87a44803001f494000c0801b25015aa4803208004a300719880120d809400180801e1300679c83960895cad000028835e0801a690ce06480141f69fc004e,
  0x80130d001c5480820801609000b70805003c830000c08001d308002f9048c59001008001f3013e48800e08005270b48ec80220801f1b042a088018080045d0051a88050510238002408016f70024a0803c0398d80006028d74005e4e5be001d006f200000c080492b04169886822606c4001e08011590e23388002082fa7900018480c60807aa50002f8813e1ad6d400ae01f0c0001c08002bd0056b8804a088b9c7000094801c080a243000354803008019ab001194800e0806c7d0004c080040800059183708803c081e1490015c0800210000c106980c803613f490001c02bf6800668542d40054034854002a080001f15b670801e0807d030003fc8018082a040158080653900257c80600299d400882f405400d2080014b8a5340800c044da8009c080139d00eaf08074083f6230002388022d3412404be0a549d1000008805835a8b8001208005e70f2ff480ea1c2ba00084,
  0x2746800a20801a930059c4805008302f9000064800408019cf03c1748038047a04003a0800d690c88f88038528058003008024af007f28800608016390177a48006080429d001280805808035ef0009f0803277ab2c018643f66004ae01ad2400c2080102b368180820402f73800e808013870d2f48803073bb5800a80318d80024086fc6d000090801e223f5c00081f72240006080027702ba1880040811a4d001f50800c0805975001ed8805003065800540802947001b70802e2fd2ac0014a200d4002e08012bf0022b080326ca91c0028081672f0003fc8002029c6800340800c1147ab7080126ddcac0026080084124fb80801206eee4007005f7e403600803085000ad48290c3323c03100803a510493d480ec080392500418c8018c96f8c00880800fd31f467c8012080022308002a10072c1003c0800427d929a8801e080032b01133480240802c2300a5848008,
  0x80045d01a28080ba03894c001208001c10aac2880140619c003280800d8d68bd70803202e964003a080002908002f91d8e490104031df001741b3668000a080164f203dfc801486ad9400700802fb301e24c806e01fd30002413a0c800240801fa500e9e0800608020ef009c7c807608006c5052458801e0800115021054801440edb400064a7818007c0818c350000c0806622b564003208010bb05fd70803a08000a708000e901c6a5006603d950024608009e3022e248042080cbb9000e408138080016708004bd01275106b6638054007008da3e900003c803e08029d506a058802a0582940012368dd0000653525c0010083f31f00024c80060800773003c78800c6f0b40007a0802813022bf4800401da8400480805215000dd4804a032f6000060800bfb00995c803a2cc160000c29e5780012035e74003e8ec358002a12e46400060404680028,
  0x8009552b36808104080059f00b248807008006fd011598802637a384001e028a5000480805cdd001880804c5cef3804fa03061c03400816411001074802c08003c701666c800c070ea4002a080010f00f01080160803f65000684800e08053f30040488052080d5370063248018080041b08f0048012084dcdb00003080420f78240048080235101442480180802659000bdc8078080144d0132b4803208007b50080688046517554000608012230378c0807808003ad062d90803608005937cc8e4801e080006b093348801208025ab0037ec804408036cd001004805269d698006e08030df003ff481502d595c01c20dd2b800460a4e74004a08001a50800313031379006a08023e3003d8c806801b6f401066fe4a8039208014710023d480487bf94400180801da5024eec80420456a0001e08119a50002bc8004a4b86c001e4694a0001808135af002cd08038080143b000d00800a2d3ce40036,
  0xc35b00066082254900029c805424625c007008002f9355aac802a080181306f5e88024080009708000c501b60100aa086134005a0d80380298080059392d5e8813408000710272e0c018080295d068f90801e0803383048f048054080c9b500185c804208001f701a87880360808a6d000304801e08cda0011e885c5400540801529004c8c809c6f7164004a0802f450012b08066080013903c4248058c8bc74000207e8b0000a0806c35003804800c081053d00039c801e958db80120080015d5fa9d881e2080181d000c6485aa09528c300003080d409f82dd000008804eb35744001608000e302ba408006080299b002db4809851b21c009c081d20f0007b4804001ab8c007e0d047000020800815001c84800a4def680008080201b084b088046024e94000e0807c73001300801202e7d4000a087bab700016880320804b31010fcc80523bdfc000560923a4000a07290000c0,
  0x81a0290000b4803077e8fc007e08002e70219008216080e9a10010ec80b008ad2750000c48028080d8250077dc800e1a1538009c15f49000102d20d0007858c14003c808011470b771081360f0c840060090bc40008080317f006d04806a080002f08005ad09d02100140804e950117f88006080ecd70041748012080085d0060988016086a11d00008480960800779014d9080f8080029510ef80831c5db148004aaa45440006082ef07000358800a100b8400200801127000f8c8004080018d08001eb045b4d00620adac80028080166d12eb38801a1e792401421f33800012080015d0a863c80d8080451100219c8032080052f00aad880b80800ef9181db8833e02342c0024026f8c00067b3158001206ed2c0016080279d0ba1f8801e4194fc0552080036d172d888042452a24002a07bc0000e40839e230002e8800208003fd10142c802a0941025000020804e1b2f24002a,
  0x801b9d00e5c0800608002a12e706c804608003d7320298801a01c00c0040150264002c0803f5f0014a480540801c8b1b1f9c80120801619002f30801c08005e7005d18802cd54840018408012712ff3288276080006504e71480b4080006108000ef08073d002c0806b89004504801808039af0011a480660801ee3000af080120809c4d0004f4800a048b88002003090800180800bc30013e8800408ed4ff000060807ec8c34c01a00800757004e348432501bc00030037c60001608000e908002b305bbfd000608007090034f8802603bf3c0004080037302c97c800208001cf00bc50803014b030001c0801bc504f8a88008080a2310002c8801e01beec0082095238001e11febc00200617740012022028006001f86800540800c95002fe0814408009ad00a498825e065f84002a0800ab500cf08800a07dc9400300836c0500018c802408023c5001f5c80a803728400240863f77000054800c,
  0x805689003d08800608006119c2d54806c3c53f400020e44d0000c0802fd100f12880701ebf8800500802e01001da880040801241003f90804208b3d40302080046900fa1883a00805ea5002838801e080044506576c80060800a130222c0800604c524001e037ea8002c98cc6000b409d815f000008806a08006bb0025ec803808029690af1548030058d3c004609d4e8001a060974003c0807e9b0044bc80220801dd7000a38800603c36c011420fc4c01260806887009648802c0810675001840800c08066d101c3b880127cb824004226720000d01e8e20011a41543400302bbad4067e08006490024f0805001bfb0001c08027ef004ff880086d7f68003008021e500087880062da97c0088080124002660faa00048b11f70001e08277cf00008c8028063d4400020808bbb000700800a08009f50024848008040c04004e,
  0x80017f097e7c807808079c90064048016021c9000cc08011d7001ed8803c01a460021c507d68005a0800fa300105c802a080006711a4e080501000035764300807c0803be1006678821c08002650199508014d788f800400803e5701e01880a2080019900a26c80200800407015e2c800a080042d016b908006080107b0acf2c801a08004d51ddcd08036592114002404385c0006080a943003bb0801e0214e400b40800623002d1480fa08002f900a758800c0801e6d000de08002112784001809ce9c00061bf0e000780406d00012080131900186480420aeec83000008801e03bf44020408001a5bf9bb484d407a42c005a08023c9002788803408018fd259800804222abbc001e0800b99012b40802a080015101e3fc8026080650b0005e0802208012fd2d8b2c801a0896380006274b7c001c470f340026b8c4780064037410008408023450268988128080f827000fe88010,
  0x81276d0013dc8028044a3c00060800709b16780800608005ad00744c8012720270010e336fb400ec08086d70001e4807001bd8c000c0e712c000c5c9d54006228e9f8010e07e8cc008e0802b5500855080380800c6d1b3be08016b65e9c001240f830006e025f6c00364c37d8009a08003ad02c5bc805604fd68005e0fdadc0090dbfda4016816c3ec03fc080350900b94c80081f1d8c00540234dc00301c7fec00160800be9026280801a080909d000b54804008007550d2d8c80326af558006c083c50011a0802db30087c4806022da44022e05e3c0002e027a1400361b0438004208024bb0029948042023910000e360224002408032b30048bc800a245fb800502d2eb8001613011c000c2b31340080083919700016c8084b1a75c00c40800ef901be04823c,
  0x2b4b8003c0800049080007105b1a1018c082ebb5000258806e08020c5001e8c805e08006072f7db080500813b610001f080760f69fc013e0800d0f00e4488140085c525000028818008e1c8016c0be47000240804a7d0064388008332c0800100921c3f000048804a03524c003a08007510a25d0804464017800101fedf8001408001f30dc7c08028080023b037bf080380801b3704f10081ce0a10ec00ee08098c3000618800808004ff003358802a1ca23c0040080016f0c101481dc22ebec021a4db3f8000206c64c002a080ea710005e0801624ab9c0024047e140026041c60001e04d17c0022084e71f0000608014255778006c041320001c083b09f000048802a080c2cf009a74809008127210017048026029cc8003c0bc410004c080045500eec8802c04ad40004c019bd800420800a1304af94801a0829c27000730841a60863c01b0,
  0x82a1fd00009c800c0800551010194801e0810b5f0001688054080c829008df0806e3277b40006096a651000028803c080049d06991080720802d1f068bfc8012080060703d5c880340800043080017516fa4100065448cc005a09ee8000021bf0140006c330b000c008006fd029f90803caa64c801bc08003ad72680087540801b4f003e58800c0800da30555c08030080166f189de0801e3e5ecc0044161f44002408551930001fc80120806a37000ef08058080001f08001c90e3d01000e0803aeb01ab4c802808008c30313a4804ed1e5d8004e01cb9c000e01f940002205298c006803afdc00c6085f5630000a0806c0800be901f5588004080064704fd40804e0801f7501ea8c808c020fbc00700812701001014806c0800b3f09b67c80840e2adc00f008006530159548030aa59ec003003a8e4004a02e7c80102107d04001e080121d01844880361a0024017808063c5002bd48072,
  0x8015d702951480a208007bb1eada08008080176304ab908016075564002c0cc01400280801e4d00ad7c800e0696a0000c0801ca50ff158803a0802b8d027d2c80027685f00018080207d01a1e0805e08008ad00233481340801cc9004394803c0804c730009ec8054019ffc073e080118d00392080cc04e4d800240810a7b002cc080700800c0b755ee0808a0801a2d00ee1480a403984400282678dc00122c6cd00002080048b026c54802e08be0a9000090800e0808717004aa4804e0800065b2e8c8800a019794001e0800ffd0432d8803002ac48004208037d50021cc800608002b303d4288018080206906f4f8802408100150003c0805014bd6001da0415fc019008003a1006384803c08016af0010d4801a080017f0343a0805408005ad1621d8812a0801aa70d413c84202efe54002a0805e1b022830802a0706a4003861ed64001e080065b2d0070801011be9000380802c0f08f480803a,
  0x5a8dd80050bd6ce800540804bf702a200815048a7200024043558000408004b104e3f0802c0801dc501d698802a0995ea50000148036468208005408003f500daf080180800b2300826080300800167064640808202e284002a2526d8002a08014e707ed148032201650008a1d116c002a0ec48800120c8ac400662bd6c8003c08023dd02ce608030080003508a880801224c0ac000a080aa57000708804e08002f903315c806e0b263000f602fe0c000602f5a800040a95f000540803275056ef8805c0808f9f001310801207ea64007c080125f002cac8056084552d000188803408000a709e34086ae080048b00486c800808001bb00bcec801608000e32983f88014080acd900028080700804b43006d20803e08001b10143cc81da09780d5000010802413c208001008003fd0208c880cc24beb00018106ec0002c1d3a88005251b2a40030,
  0x8079ab00f39880fc03eae000de041ac4006c080d12f00013c8084cb0f540100080020b44daa480da0527f00018792260000a080021d09e31c80980805f99000a4c80d00f85a4000c0803bb700318c803c08006490058bc80321fb6c80058070938001e044d0c002a152a7800260800b9901310c81aa080a00100357885ec955e9000120800a7b025824802a3bbb4800381b8938005208049450006248062080240502288081b003d2a0000a4061c4003e0273b00006363ae4000c26e70c004611bda000080800469008ed0805e0800f430020dc804e0800a67023508803c3ec400006c0801ac900e8f8800c25c3b0003e0801c2b006a3c8010080014b080062b01c7650054082c79700006c804407508c01240800083031824818c6b286c009608070bb00025880d21fcd7c02820801ae300459081e60ab78c005c0804d33001d9c8022,
  0x4e4fc020a9b820800dc50a18001dc0980a8007204610c0046081191b003cd88176080254f01d40480de080a9c1003bb0805808008bf004e00802a080011b050ba4808c0802b3100134c804e080215f0914f8804007135800241d1e70001e080055d0c837c817601adb8001608008cb057c3c800e089fc0005e7302540014080c00500052c8028082fa3b0005048056081826f0001a08082080006508000972e72bd004a08002d708003f500876900580334c8005a597cfc0198080463d0134948056086329b00003883460812c2500042c801e199d4000fc0804f3f001ae880d202cd9c008a08039b3005790800808008db659780800a08009553cbe8c80020816e170011d88024080107b0063e0802208029110008c4800808006bb007864805a083e0a70003e880361546ac00f6080016f0620c0811808002d7427e3081e008010790c61b0806e081a16500017c80300d1c6c00420ba830006408012d10012d88038,
  0x80052f00439883aa08000714e578c817208002cf0f01e0804a1870c4002e0808cb100e5b0800208000e9080015b01ba8500160802fc3012d80802408004ff045588800201a47c00160813b1d001308808001ecc800100808c17000468809208498b9000074808203d5c000140816efd00054880cc0efc00007208128e10020148066080026b00c29080969ca7ec00240404fc009a08017630030a8811c0802ae30129108054b28188000a0800067080006b024ccd009c0801e8f00ea8480ae3c2be0000808053db01243080ae89056401de080747b00136880c04688e8001208023dd00071480260800b11005848802a0ece84029e071bc8020408559000ba13fa9400241aba9400480848ad30000e4802406fabc0066349d10002c0a0112d000008801e080368f00ea6480220847939000048800e0804831010154803072e23c0012afba78000c0c5f8000300803ec503cfe080ea,
  0x807897000804800e0808015008e108034080058100784880860805ddd00bf1480040808771003d8c804801f41c000809970b300001c81d2136ef00068080177b026e6080480bfcb000d008008f9b62d70807a0802a0100460480060800d03004010802259922c0018ce9e14000608009a3011190806c0faea800320ca7953000004803a408a80008c08013f901fd3882080800d8701105883b008003f10097788280adedb800360800065204a748014080068300e3ec80340800dcd05139c802c35d3f4002402df14002a443dc8002808494c500010880ce082742d000224805e01f6e0004e080287500317480ae082aca3000a68807e07bcb40002865988000a11a3fc0062092f90001252db0c0018080c66500032c800c08154ab000c4c80360800ae5004f28800408447e5000150806008000491d4b70806e0802f4d001eec806a4aacc000302533e00380081609f0001608004,
  0x31238006a06036c0032080015d1dbc0080060800be11f3b9480a60801549000ac8801e08009250346d483f035784c04140802e3300e1fc8032c6b20000840802e9d009dd8804e0807ded003284802408002f501d714800c080eb5b00017c801c4ca5740060080094f004e54810402a8ec004c04446c000e2908a800180487a800422d0dcc00280807c8b00024c801a034b70002208027d100b58c801e08002a1006d508050080047f04b5b08010786630003e0809931000acc80124e7c300052022d4c02960800a7f00dfa0801264459400ca213ca8012c344d9000c20bda9ad0000048066087500009001fb20007e084de9900024483ae52713800ac082737f0005108014356ca8001e101a34005889d5ac0012080156b036a38802a081196b001854801208000890acf80802019ff4000100808c7b000ba080d40800bc301a6f88076,
  0x80010108001a3035b15000c080002f19cb8480663e8cc80014035f000016080666100a83c82600800b8d04c3cc83cc083e2f900059c8216080c9cb0008b0807e08016551e5efc819e0428980010080008b074c588018080c0bb002e0880140bdf200004820e780042019aac000c31a934003ccadba400300c93540048065784002c01f5440004080009708000a7186e7d003e08005db02c4e88070080040f004ed880666e646c007e0802d650013b0801206efac002c085fb03000074806c01f61c00580800fbb4b5754810e0805d1300783080c00354300608080101f09ee6080ba13395400840860e4001608000a70800161016ae9004a29ebec00a208028810123e080701cb900000808015b50ab6d080a0346110000808f660b000020806a080080f36654c80180819bdd000144802a080219502b098809e091636500001c800a08002ef005cb8802a02457c0018081993700009c809e,
  0x8058b50007d8841e6c4aac001a08062090023a88022080588d021c9c80060c3888004e0800283484a1c80060805e75000840800e080eaf5001b2c80fa0636300048080b99300036080120a85f4008008053950015a4806c839534000a17e470011c1adfe8001c08005cb002760800e080122b112cc480226c75c0004a53344c00580591b4002a01e648005a0807cc000802a134002208062fb0136e0808a086b8f90000248290067f94029e080ecad0018f080b6080043f004114803c0800e7d0069dc800c0801115000f4c80ba0817d890005c0809a081d2010015b4803e080641500a99080f6081312900024480e8080001f08000675a5c7d006008016db00b3dc802a1980c000da08775400060af100003c02327800180808867010408802801e22800ce080594500de1480460b5320003c0800a8b030a088006131154000c08935a5000054800c080c3c70030cc8090,
  0x80218502e71080380492a0006c0827fa9000068800c9f5ab000460802441000834813a080a6e7000b5084020cd03c035a0463b8003408013bb080070805408040a900a698802408048310036608014021fe8002a08119750007f48024020cb4002208003f50874088074062bd0000c080444b00f66880a846e9b8004608051d300060c803e611480008e0a4f96d00000c8032080389904d000802e080276b048a148060080254f02c9f480a808011d74355348074081f73f000f1c81420800bcb004308814a080006d55a6f4805a01d2e0004a08008db003434801008015bb0c9c0c806e0804e5f0124d0821008000e302015081926abcec00ea32a6f8001c080a0f3000c00805a09eff4700000c8008081b3c0046080001d9206d0802c08096fb000268800a080149f0037ec8024c515ac00080802209004aa480840822fb100010480a0080038f026afc8018080295d0016d480322225b00022043d940092,
  0x8003b9031c38807ea8654c00480801f0d041db4803e080753d00fef080467d190c00860815e99002f18803408001150220b080c80803ebf008f20801c0838d77000198812808027950011688094081061f0003f0800c030f180194077f30008408001e7053278809a1cd4fc0036080048b54145880a40800463097fc0802e08008291621bc803808017ff02c00c805424826c003c01ed24005e58cd2804940800de50661908010071610001208002810ad58c80aabc7008001e59a6f40016080118320a21080120800c5f145e6c8048080058f002a6c803e080002f08005db0997c102a4080064d204cd8800c08010af0162608030c5c280000e3dba84001c0be53c0050080ebd500044c809404a2ec01fa0800773008450802e01a70c00320802ccb00145080480a736000760893a3900003c80140806f0d003f3480040804505003e04800e03a02800100809fc10022f8801208005cb00b604802a,
  0x27440021a807f3c020078b6b4003408a4b570000248068080c27b00012480881aada40326955d0801481ba4e80038080dcbd00149880040800c0b0095708074080ca930005f8802e080260b02baac80cc08002d736435c801e16d4480038080e23d000208801208b37e900002c8082080001f08001010969c10054080017f00e3b880380807d3900a448804208227fb0000bc800a0615900008024500002e197a9c01820792e00058080003d080007f315691000c2a0f180012087f97f00002480aa08151c30001a0801608006c50066b4801a080001f81fb00805808068bd021a50808c08002d7048c988082080b37d002154816209873006500d4ab0002a0802ccf00175c8052067a580062080030505026c80542f7f8c00820802fd100154880180800d0f2081e8802c080041908007d30057e100580d8db0006e362cfc000a080178d022740800e222134000ab95e9000620804a0f02943480ca,
  0x804ee9003a34802a0810cd5000680804c77d8e80006d8d3a4002c0809cc100028c801e08011fb003608813208003977064a4813c12f3cc000e080358f0004908042081154f000514807c08007b54206b4800e01be080048080067f030cc8801e24f7fc001e080fbb700217080289ff42000140800c9d00a118806c0801f9907862080c4080dc930002b8801808022870163f880020800f4700274c803608135fd00017880547837d00052080152905a21c8050b600bc04c808006490094e4803a080ecd70019688014080254f001ee080160803ee1009534802608075890003b8803008053ab018cb8801809bb50900000880a60803fcd001be480aa08008c37d4f88812a4c9ddc01e60801e7100991880861f933c00660800d8d28ac808066523754002a0b2ba000060800515009d6c800a08001e729ff40801208030fd00f6e4803c0260040054080f529001fd4801e910bc000a80810a410000f0807a147bbc001e,
  0xe341400120800ad9002aa0801208007134782a4806c2657740016080149f1ba2d8808602555c00ae3701f0008408010c1001bf880160280a4030025e75c0288080215b00159c8132cb58780108080664700031881260805a9500b12480260800577382c00803a08001510297248002351268000c08000290e52b08052080101f013194800808207df001204800c01cabc0040080007f01be64803e179b48005e083789100039c8062027ef8000a128db4000208005ad1f4a10802e2a7b3c00da080001d08000e3258e01009c0f12b800e4080c8dd008b00837008000bf0ef0a083e41b19680050077e2800780800fe902f4e8804608010bb1c953c801a1a4478000603d61c003408006cd019c8c80300806ff100173480c2b1bd10000a21ab3c00360801db3001f50805c080dcdf0023c88036db02bc001208bd85f000038801c080010f080062f014eb1000e094938900001c8060,
  0x8004bd005474804008002dd00d79480422169c0001e1da024001e08000431b7e4880546359a000180b67f0005a82c0d4003c080110b4da2048020183e54001c574f74004201ada8003605538c00f60810ba90026d0817a1560fc001a08027af00dcd8800608002652cbbd48018031e7c0066080123722a740806408056d5000528803001a2c80156919ac404fe0801ee30713d080900fc750001e21a55400142e8a0400284e76bc004803aa64005608000bf0407e0801c08038a700e0e88032024b3c0054081ab09000134803008002c50808f4808a0804a5d0008a8807808002390091d880360802e930054dc8012075a58008e0804789004e3c802608080a5000640802208000a70292bc802608020ef05c2d080060810505000224805a0528b000480811731001ea0800c08006f10800805002ee90030080015d4710f88034059e80003808008330328f08006,
  0x803be30026dc801a0abea8003c0f187000a80834e0011e434f6400243a887c002c08333950000bc8040080268f0037a48024100005373b9fc80240801df50e0e14808008689c00d80df7a40016376f68000c021900001a0806d61000acc800408043c70300cc801ac054d0003c080038b055798805e083c2770001d480323ffab8006c104e600058080057797e5d0800e08000fb00f38c801608005ab0161b88044d207a000766994d400e00f47ec020408006110204a481627cde88004e0af39c007e08000fb0846d0811e080336700077481700835fe700016483121727f00078056560000a092a2400020284d800361bd31c002808025e10150fc8012053358001e27c0fc000c08011f500311480680b99fb9000004802e950b08000e08040a9002354802e080cc59008eb080140aef93900000880101bc5880032,
  0x803e11005c0c80481c2fdc000c2aa75c00240425bc00720800b29005440807e08014bd02ab8c80360adaf8001ed4f2fc002a0809dc3000358810c08169e70016508074034b8800280802a550082f880540334b0000808016d30024408082899d2400d40466dc02b20af7b0004e074b94000483955c002407d6f4001e080005308001610f08e9002c0802f4d02f950802e080187d00864c80260807c1b007948838808004cd00b8088002060a9c001c081aadf000e34806008002dd0800959004d05004208000c708001fd01a989018c080011508001b7014be100f845c7300040080556302b650801a083096d0007ac800608001f7080022d01b7d1002430d8880058080064971a678803c0803055029940803cae9d3800920385c40054080891b00272c800a08008710489d8805a08002f501535480d40803dab000ab480047d034c015208002ef03e2a0800c08011a50062d882d0081b54d0000f881eac5670c01bc,
  0x80020b0174c080601417800086080013d08003df00e50d00340bcae4021c0429fc01b25320100018080142f0e234080a0080001113800080320f1e1c004c0de384004a08052c901a0b0808e080065501437c80260800e3501cb9880a808000676d81e8800a0803e33002634805c03527c02e208000e504fe9880debbd714004c06ce6400188dc63c003c942594000204c5f8003608744bb00011c801802fdbc002a0801073017e288010080164f005988804a01d5b4000a080020909c87080c8080a1410003a0804008086410007e0814008abfcd000020824a085b2710000cc81c20806a69001818847a5d159c002008d1fd500001c800a0d4280006c525738000e08121e1000314804e08006850a4870802808f2d8b000060802004b9a0005822b3f0002010747000061b0db4000a10e2d0002a633ccc00060806f6100f3f0805c9eb1780012,
  0xdcf8c00c6080aea700019880020228bc00b208001c167b0008006251cf4003608021dd02a6d880180fc5e8003013a718004e08004250cd0ec800608007611e18f080148710a8006a080092f004fec808c081e7010009ec805a17f8b80040080138b00415880540809f610008a080b4077b380032b6be5c00167476d800320686b4003c080a80b00085c80760800d3f04b06081a607f6ac02b60a2e58003008016930150788008080332f044cc88034080fe4b0001b080480803ffd000480806c08002f50050b880ba0800bb708ec8c802c080197900096480960801093093a90806608053230002fc8126088674d0000f8829a0fb804003c29c8ac007c08002770243b480186d07dc001e31e88800620855cb500008c800a32ded0002a33a3140012080016f014b688030080152902152880240800a630094508026079a14005a081101d001850801c08001335e4fe8800c,
  0x80009501c3a4801e0802ce10009d8809003f3a80024083aea90005a080481384b0006e05fb1c008a0321e0003ac3e61c063012d08c001e08011f5205470c038080dbcb000920800c066e180028080b8bd005d48804495f9f00018080094f78d00080780801241036a90802a2756440054095744003608027c101caf8800c080157d01e9d080060815593000e74802a09c5b0003a08001f33068948002dbfdb800660803a270030a480060800fad02bca0804e3437d4000a0266d000202abcf00018084a50900034080184cbdd00028485f40004a0e640400ee080295d03a2f08008029d40001008030cb04d9a08014080993d006f38804608568130000cc8132080008301b64884b24fd534003c111634001c06f39c0044080e95f00663482947143f4001808082c700208c802e091ee67000018806e08021c1000ebc802208069b50009788012,
  0x973968018802109800722a2ffc004002ca5400601e345c001455c1ec000a080264b001848808a080044f00c66c804405a8fc00d20ef03800120800c5f60afac809a08191cb0003f080065dd9d4003c679be400ce0553f0014e09743400cc08003e50f34ec80240807c49001344806803085c003c68d52c001e0800b110b0c30801e081f29b0001fc800a080222b11a180809e175ebc00342c295c00c61000017b7b790802a0cf96c001e08008e104ecc080bc08035510601a8808e08014bd0480b480ce0801fe10135d083ba02200c00304338ac010c596214000e080665b02321880060812e7700148480102dbb2c004233e11800aa080b9b7007454812c0c263c004811540c00165aa3b00014058b58001256cdbc00461d60e8002608444d7000064812a08005d501273880f608033c102310c8024,
  0x800e7503b49c8062080032902fda0800440a508007e0800097080050303b75501f465bbd4010e03752802ee0d3a5400d6038790007402e388000418f720004e08010bb04116c800626fa18001408012470097f080b40879253000038800a080022d00a0d48074ab194c011e036e7000b4085368004e03ab84001e13e87000aa0c00d40060080078d00783480900806b11003104805a08001670273e880900857785000038805208004bd15027c801a26fe30001c0802dc5008ce8801401d630001e0806ffd00b32c800a080220f0031e080a408018d700099880ac08002cf16068080ba08000df02ed4c82d80bb18c005208017bf01c548802001b518002a080808d000c2c804208003ad0915a080720278cc001008001f7011904804a20c4b800220815b410000e48036080001d080010d09f6d9004409277000120844c890000448052080285d0a02a880203c3bf80268,
  0x82ce3f00006c80063b14f8002c02e78000340a5dc8013e087d6cb00009c8020082244b00007480540800b89008114807031ecb4003c08030a90116348062037eb8003c080112701f8a0809647a40c0024270944005808032cf021b6480620b9ed800fc1eca40019208039cd000b0c803c6e8334001c08006df002a0c802408018c11a274c80d8b7c90c0024080521b006fcc80660b8f2000ce01fc1c01c830404c0300080023b0e0d8c80348004cc005a080d77b00100880ba53bf74002cc4315c002408013af00a7bc802208006fb2e59c0801204ded400081e4e5c009a2b17a800180c1218005c03115000340801159003d9880080810ff70006b880340803029000e7080f298666c00a856e4bc003a08000a702aaf88050080115f2f1188800408029d705a6c080061316f4000c080031d00612c801e080475d004860801e,
  0xa7a068000a080026903f66c80020d23b0003c2db73804b6228c74000c374f140024127904000a080016f01801880060a0674000e03f01000b81a526000422d65c4003e16cba0002a05c5ac003a080305906de4880443fe6f000720811c5d00022c803008000591fd9fc8064059c0400f008002ef02360480f8035834015408002f5007bb481fa0486f800be0800089093bf4816208006c50d67888042ab1bcc02b822cb6c005c0aea34000a08000b508000e50c547900240804de1000750802408000a702a6a88008a56328003c080240b023c00802426e1680054482990000c080028d00c398803c58298000420800abd002c24800a72742800800841ed500026881380800e75004268823a082709b00008c80fa029310004e087392100018c82040800bfb0b17bc81a008084f1003a84805408001af235144803a0800a750082b08096,
  0x800bdd059200801c0800067051e2880120830c83000114802c12ab64001601e720008008005c900ae208042574064001e1b8720002e08008cb006a7480260800295a9e3f8803a08000fb080013d121ac5002c080202d00433c80100a6be401e2080164f0011d880300ccc6807382e7fa8001602d4ec00aa1974b80070080051502d6a8803c0463e0004e080006b08004cf0466a50062080b17f0011008010080016f1064a0801a605c0c005808002d70a0254801e080b07b0009c08020031880007c0a9f08000608005db00d41c801808090e900126c80300800f4300a524805a08006a100487880325a269c00a80a11879000014807808002572c9b24805a08002b300ffa08120082308f0011e080ba082d323000694810c0248ac00ba2e81e00024292cf800080e318800107eec2800060204b4004e08ce8000c8080492b0021d08064a3d89800a20805c3300054c827e,
  0x800095d7878c805820cbbc000e081ea0d0000e0800a0800c89001d048002080191b1455f880220a5dc2300000c8032133a6000665be9ec00de08058df030388801e0807efb0003748058085fc9f00003c80e6080087102a9e08124065a4802d8525c880234097b40000495f508000c0801ab1026ca0809e0801b05000cd4803608014710058788046323dfc006e080762d0001f0803a080099b14d4bc8134c2f44c008408003ad10679c800a080083f002d78800e0927fc900002c8088080006b02bc14801808008f907d0f4802c519af4002208091c1001b6080300800071092f4080020800257067e2c802e34bba00054080321502c68880482640180026a8529c00580800185080023308c0650194057d4c023a080786d0026f083e2020c0400b6080b7cb000460800c08160a90013a8800c1d7710002e33e76c001867ff44002c402ebc006a01a26800120bdfcc00aa,
  0x80009d0dc2cc815e0806a6700c80880420396bc01240801faf04eda4804a3dcf8801120809185003a2c835c8d784c00104778c4000e08073930002e0805208004254a478c80300822ce70000cc802a08002c50214088020c13408001c0800133014eb0808c08058ff001b58803c046780004001bf0000080805f47003eb080a604b9540272aff34000f0080267b001060800a08092ad00840c803608004ff0061e0803c0800125019cc8800c0802113000e10800e0808c89000c3480405d68ac003279951000c00803821001bd080720808209000994812a08020b9002268802403fa500020080002f094570801e08010f300256c803a08019a30091e0800e0841ab300014c80345ac62400ec03b114007c0287dc03e4080067f00279c81620800c5b1e210080421770b4017a21f348001e0801271010044800e0809031003a308006120b0c011208008db03db0080260800dbd007cc481a4,
  0x2d2b680032080774b00073c807e08012c1001c88801c080262700f84080420199d40068080362301f45481248bc0140024080018d0e39f4801e1000007080023345fba1009e0816d77000184800a0821e8d0001508090080074502a33080089d4ea000d20801c81000d0c816602ea10027208012cd09a654806a08003df0ba1088348080016704a358802c0f3fb0005a0800bf568611c80060807f39001450803a0ab2c4000c023dfc003c080007f03951c810807983c0038027de40072081c28003a6c73740008080060700f44c801208000f1013940801804b110000a0a3a88700000c802008011390237ac807802765c00061bc74000ac02a9d80026080011948f814804e8e510000a604a214017008292090002ec803001c624003a0801cf9044400802a080008308003b307f0bd000e68d2f0003a08133bb00018c80de080120d172f20808c08001c96c5948806026388801ba,
  0x800a85002154801e08001eb0800469007381001217406c002a082089d00067880080800419047158802a080f04f001d0c8006034798001e02c75c0070024144055a08002a5254ba8807205606c043c0804a87000354801e08000bf08000e50815d1007270ee940002081e0490002788018080061104fcd8800c0800133080016713ab01002a73f79c001e08000fb23c630801c71fc28008c6999200058083b5af00009080060800aed078b94803c0801e2b01452c80361f2d8000384ade50004c4daaf8001e08001e708002cf03492d00d208000b51105088026bff59400b40d71ec017e0a354802b4021c80038408a4bbd000038801202fabc001608002a100a308807e0805471001c2c807208480d90000a8809c08006cdb66af0802a4fa93400620e7ed800160801087004bb4804e0895375000030802c9b9a080034080cf07000750803817c5000064080059f78a938800c1a3ee00024,
  0x80098502b3d8809a0807a1100e874800e02b08800765a9bdc00080310e401ec080013329b27485700800ffd23f29c80a0099558900000c803e080bc99009b38809a08098bf0007d48054082d01100014480420800665006ee8803c059b8000484e7410002a08002d718e6dc800c080576d0002ac806c0800047080010d2fc8d500b608be4000120b915c00706a79dc004408031030079c480484cdfcc000a080002f40f950801a0800517071854807008001cd01a3648002801f980010080259f00601880180802e5700604880560800c3100c56c801c080011902d57c80480dffd4024c76f974023c0800047080010108035502da0800089173c7081bc0e8fc80068460e2800161a403c000c0803f0b007c8c803826723c00d8080c3250012bc8012080111504dce0801c0818c7100070880320802e2500445c80121659200022081127f000cfc803c0801639036b1c803e1b9e68006c080b69f000590800a,
  0xcb73c02c6bde278004806c578001e080f269001954802806639c014c08008db0c501480040801d75007df4801e1b87f000362c50d4006208010691173808030083775f000760800a01d6f400b011cf84000a3c0c1800140803a79003310802808000674188608036c6b004004808199550001a4802601ca0801548f23b0003824f64000283b325004202e3a10006c08002cf6c8b98823408030bf0011708002083109d0000d4804202b95801900800355bddc38809008059b301fde8801282af1c00080b145400482366b4000672b678004215b2f4009c08006d9aeaccc806c0800779078e8480220803be3000480806e08030a904c544807008000bf120b7c807e08077f3001ba8804405f8400024356c9800040f3b70001a97ff6400120bb22800480af50af000008801808003f56b3818803c08005ad069d608024,
  0x8aed8b0000788014080017b021f2080760800a3928203c806e06134800100321d800180801471081bb8800c0800115b2ef308072080092f0062c4801a1f4668005208001990e9c9481380800b111cdc64802c08001fd37e9ec80280800c07184f8c80c208004c708004cd009c29004608ff20b000024802a3085380056083418700008c80d608002a542cf60818e045b2c0154080539900b03483a20800e593715f8803e9e4914002e08080e1003c008002079a3c00243cbfe400280398f400020800a9300e420800c080036d0040b88076080cd31000a14804e080062302f4c0800208000ef0169f48012240c580048080026b00a4d8801c167eb0002c3b8ef80058080083302d078800e2fd79c004008228e300114c809208005090043d8805a029e04002e081c139000528804408002dd07417080160d6a4c005a853ef00104080039701ce5880a802232801f008004690032e8820602bea4010c,
  0x1a2b38001208001a3080031d009a85000a080116f4081e08074c5394800d20832b670002d4809a93a1a0010415f39800b80815af10000a8801a083490d0000a481ea0800107022aa080143ef4580046228b7c00b6080975b002a8080f008502390000a08016063cfc008408001cf0328bc80140245ec002203450000540802e2d0012a88332cf9c5c008e0800c952d0558801208017a50c6da4801e080078d01dad880800801bf70035088024292e7000e21717a4002c0807a590159a481b40801d4b00a53c81e208008cb001aa880ca0804fa500072c8014048fd400300805a01008954800a1636380012020c4c0120269bbc001407e0dc000c08022a30ecb1c809608045800160801c7300087c800c0801d5d0138848080073cfc053a0805777003070814a40bcbc00820800e87001428805a080006707af94806c0807c81005034803208011a1005858803402f1c0003c,
  0x8005a718ddbc802a0af9d8002a080177b00190c8136b6395800480800359080051500c229003808001cda7ba48801617f964003c0801a2f0024b4802a0805aa30033f0805008011d715983080061d4c8c0022080003d9691e0806208024af010474803a045948000c5d3b1001e2b01f4c00e403185c002408318a900067482be081cc5b00014082f83275d000f20802f8105647c801608215d10009c0801408003a117ae68809c642620002808112910004b0802c08000a308002d70272090022306f0c001821042c001208000b50800241014461003008031030006c0801808016f900cff080141a0258004c07a010000c080003b1ccb1880360801f85001b3c806c160d7c000208005bf3c77f0804e824ad4006608016a9001268806c095a5004de15c8dc009008001c9080038f00c895000202b630000608004a900bbe4800a0803bad0096f080120808a410002048018080021dc0cd8c805a080011b080016f1546f90008,
  0x802c2f003ccc80080f60a400546555dc00180800b6f09083c80185b343c002a080589700365080e211c4fc00300800137023ebc82c00803a1302631481500808411000214838a080f20f000808803c08005cb0f04c080120811cbd00214480c408069010006fc807a074360004608001a565c37c806caaef8c00180843cc002608000a706a040807c0806caf003a68801e11fd54009c0810cd50037148014080771d000c4480221338d800b008c5ea3000028803408000c755da6080a2443724007e08005ab48a6208002578864009c080045d00787c801e0800907044038802808005cf8a76c8802a08001370800223011db5007a08008f90044b08010080001f2a8070802a0468fc008c06359c00fa27c270008a04f11c006802dc5c009c04b43c01142cbd8c00880800fb500102c8228080066503507c813e0800eef0141908014080033d8dfbf8804e080636d018ee480e204b4680266,
  0x403500008081c835001880801217a91c002208008f904c1e880c60832bfd000084804808e9459000054812c23f4b4003c08073930027fc80380801b3b007d8c803a03fee800243df200001219b51c00140801d7b0a8bd4801001d274001e0338b8004244637c004e242d78001e037e0c003879c06c000c119d74003401e624004e08000a702e590803e02278c00fc01e7dc0190d6349400f813218404c67348e0012c080043f00343880125616240008040e34001e3373180028106c380048049a5800d22a452400266cf9080054080042d053fe080240801cc90020f8804005431800380257380034080032b2a1f8080120f846c00149c0a5400660800b0336338880061632f4002808006a102ffac801808009d928f34480020802f75023f488090662878005e,
  0x8543d700007080340807bef00ab1880860800c7300121480b23b173802f4080095f003db080debb199402ba0802e7f09950082021a3dfc00320a73f8003003e5a8005803340800021a04dc001e4bf5c80028080485b011e68803e048164008e35c6a0000608005bf00c06c804a08002698ae840803a027b1c000804874c0046b6b110002c306e18006c3c5a80003a0802f8300a62c8152080205f0034488034384f0000f00801f39001fe0803e2e57f4001c08133cd0017ac8032b7fbd8004004ccc8000e080059f260b6c80b4218ad400420800e57008f80802808003d1013410801e0800469b9d684802605ee3801920830c670000f483a208156f10004408288081740100125080fc0806475004688804e081849f00092c804c08369df000264802a0802c09004dd08048076da0000808000b30bf1d0801c01eb2800063b7a44001e,
  0x8028f7007ec082b419619804fc080007108001850ca26100362f95ec000e092c18002a080ca7f000154803042cc5c004c12c59400964825e0001e08001fd9b639480300a803c0008080337f00d174808e446b68000c17aa80001a09e3a400220801645010398808a080137b3fcf9c80261af608008e0811b15001014806e2f257000120800071103e5c802808000b508000e9062215008c0800043059a74800a0846ae70000f0801408aef7f000028803a0ac2e4002c06644c006c08827390000648004203f0401a02718ac01b60802f4100b33086a8080010f08002810416c10010608ee0001a0831a6300009480280259740038204f7c001222787800160920cb500003c800e01d2c0000403a30800900899913000018803010e438001e0cf6fc00ae080490d016aa0804208008c302b1c4802c08004d512176c801e080c34900047880780800d690190888054,
  0x3497000340800d55012228824e82cb5c01060800e87000fc0802003cb00000a0805083013764802c08029470128ec802a080025108005bf009741003652e1fc00280800067080013d7062cd019808002334090a4803808c45f100001c8052080002b080004f0b5a4100860807735002144801808001df017114802408049730029b48040080475d00060c808601dcf000ac01f7b8002408000df2b8f908002082cea5000b6c801e0800191780610809608c6af90000348034080011b080035f047a3d061e08000ef015180800260c194002e2eef600038080c1790001708006080044f161d2c807008089d10007a480200822a400040dab4400e60800185157a30803c0801733005698800c08c281b0000a080a8bc88500064126e88002008ca8fd000028801808da88005e083b6e9000114801a08940800060321a4009408015110015fc8050082cd9d00046480ba0801f97000b608064049b180038496718000a0801bbf149c7c802a,
  0xcba84c003008128a10002948096080dac9000ca8803e080044901f85c803008004551e0974807c111474001e08e0ca70000188072080696b00c78c803608018c100bc28802a08002f9080038f019225006e1759e8002e83f874000e2c8ea000400802089001ce0800201e4c4000c01e46c00300621c4002a0800a3d002b9080820804be300348c8066080033d00dc8080500806ae7000d6081d20805d6701395c80440800871013a0c8190080115f0017dc808c867314038491f664018c080067f17fd14801e02f0200004080635f005778807808004a90bbba880360801a110277ec8032080044f00af48804e08004d501421c802208005cb44c38880620807d8d00211c800a08008cb003ae080c602277c00182958fc003608000c108002ab0bab29003e089116b000064803a14a648007a0803c35009bb4814e3c880800420800dff02207480843e499c032a08013af0767e880fc0801c730007e0803808025010292708030,
  0x2e6f000b408000fb015ed8800c080001d17c7d0805a09cd4c003c08000df01471c804008051a300d29c801810e114005601f5e8001c0801c9905c6d08026080e4a90011bc805806ae24002a01c3e000aacea5cc0070083e81500026480f6021180000608004b11414d4804208006cd01905080200803469003050807e080011b08003fb02479500a201b170000cb1597800760800ae501962c808c08001bb08006f70097f5064008007d3005c948036034d88004e49665c001459a2d4002a08008ef00c3b0802845960000384c1e9000120910c75000034805e08006a3172c5081a408cfe5d000048803208001a50417dc8120080458f0018c48022ce5c80000e0230cc001e03290800241431e0002e45d134001e08002e307a5088008080008b080014b07f679000a2b7ebc001851db2400ba08001c9080023301fc810002080036d00e45c807686c0d0039e080a0d900386c8490,
  0x38cc4001a06dce8002402cbf0000c0b429800420802c2f01706c8036403538004c08c24e500003081d622426c000c081012d000e9c80a20a9b313000008804e17c12c00480e519c002808047ed001e6c8026080098902f4e0805a09c2d4001812ac840190080138b0073ec80300800af305ab1c801a0807aa1005518803408001f7050460807a080a24d0069d480840b7ddeb000004800608001c1080038f03c2a9000a035a0c005aac9770003008020b901839080f2080006d03037c83ba0803f91008dc8822008a1a43000018805c08178190000a08004081159d0001f8801208012fd0090fc802608002d7494b488028080022d024888804e0801231000eac803c10f2b40006169f9800440802ce3004910803a08006a13182c481ac01d7ec002e08045f7007ab880301fa2f80020029b78001c08011c50043508038080033b12d34080f0081e99b00026083b8101df000a208016db04bb3481be,
  0x802c57058b5c80100803ae5020bd480780800b9900279c80540800cbb0088bc801408000a308000d320c9bd000479f9d4005c110b8400760800a9701f7d081948f1458027c0800b3f27e71081b40811b6f000138815e08007c9005074802408009ad0539e48004080846500057c801e08000d3245e208006599a0c005a340da0006c080017b0162a8807829b9c80056259c240024082a68b0008d480840f4684002a0877ec100006880040802ea300c900803c0809d5b000fa88018a8baa80078198f780030bbf3c802b408f360010c4175580144080035fb64f0081fa0806e1701895c806c080be5d000b4480180806253005be480a8080c4330001f4801e080b9a100480880300804d95018d4880968b236400040f73440002080444b0009e0800a0800611003594804a110098001608007ed4a7cfc801208001e70084d88168d8cbb80048080107900598881923c9ec4035a328e300012,
  0x8026dd0006b8801c082830d000180800208004a9286144809a08001d30ed768807e0646a400209b6b9c010e08000891477f081ea0800e9b0d002c814608032d10025f080a60800d01004d04801e0b2ff800060f68c400080801fd300d1fc80160800edb003840803608000d308005d102a90d00120803b530003f0803e0cab8c001c081354003008aef9500003c80360858dff00003080322c3ffc00428ba998008407bc40001cc8a8e800ea08030e500110480543f785400563312a0001c080080f1e01c880d403f880012c0800fe90046b8819e08011390020cc83c4175d3400ce1decd800100800e170013988036729aa400689ae6bc00cabd5aa80044118bb000c4080084107bdf8802c0800095035150803c0802fdb011798801e0801c13001114800a0b5bd80012080011b06345c80260809cd900db68800c0800029059ce0801603ccfc00300800665009aec802c,
  0x807ced003c6c809008001bb01e00c802c0809509008d1c80e42442bc013008090c500095480620800337226cf0807e080043f69271c800a0839f01000180800c0800061b72028804e03e0dc008c080556f01213c801e080a3a500785881fe0804fa500488c836608002837d437080de0801343007c4c804608014b1000e8880780802b6d00e718806c08000e3012d20803608085db00135c800613870800062bfbb4003608007f700a830802a08016c3022bb480862105b0006c08002570bf098800a096f9c0002071fe000060926b4d00001480220803f0d0044d0804e08008231158cc80300800223887b74806805575c00c408035d501494c8012080f7bd00013880ae0494ac0060621bf4007408011a7002354800408009d93d5d1480240803aa9022b9c807e4d299801d60800047080006b15f07d03c00800277023b7c80c6086c8390000b080880800b5706e880800631446c00c214f9300004080092521d0f8809008002b3042d688008,
  0xf4ee400240878f65000054806e0806713001168807849c958013808045bb018628825024c1f8014c741d70003a7b7a1c00120801fa500610880200808c0b0082a8800c9f658000460809af3002064809640d9280132080013747868c803c32ad5c003c03cfb400140805eaf0072c48036040ca000060802e3f00526c805e195e5802425aab3401c80b9845900000480b8aad93c008408001a308002f500daf5005008006f111c92c800a080564d00112880b00871c8d00002881421249bc025a0a7d4000061e4de400042581ec0050111f7c0088090d44003e0802ae3000800802a6f3fa4000408852400b608074a7008278804608013f9012cb4802c03efec007608111470004688050080e1802560800737028c44804808006d900b4e4815e080ac630022d0803a08001070754a4813e0829467000060805008009ad011fc080848f10880022,
  0xada280078825008007e08003553729f480c608063ef000d30803408164a700052880e60815c730011bc806408086c300fa1480c808005f3006c5c829808001fd008664803c08095f9001104801808012c100a0a4802a1244b800a80d6668001a0b2a14004c081ba090014dc805c0800de50507ac802803e4e4005c0802e390010fc80f6080122900fb90808e541e6c008008e543500001480d008003a10056dc80548952b401460804325000f2080160308040044080010d08001d30587cd0064080068303855c817c080ac61001b3481ae0851647000030812882ef8000e4082d81d00024880de05e15c00100816b40048081959d000264802a6fe44800360ea29400860800d87006980831c38a4680024080018502e20080261709d4000c25de7c00280831a9900006c806c080336b02d534804e35ec380050080011501c868805a414efc008208001010800295050281001208008710107f48018,
  0x802ff90a40b08058080de5b0016e08294287e380014094df3d0000108034caf2d8001208003a900561c801e0857bf9000048802c080015108001a301d8f1000c0800859028688801e08036ad00277c8018080024108002dd04936d002a0801e89008f98805a0806f850002e48012449d400036054a0c00340800d2d02451c80d83694bc0126080060d09471084820224b4001e889c70001008de01f00003080380a26200012080085307d2ac80660a22b00022197424002618b0e0002a08095b1004c4c8012036878005208006558c0214818073455c00f60920e80044080127d00cd70801008003df0351308002081c0790000dc80160804ac50141c0802a04917c004aa8aa680028080154900a6f8803e6875cc004689a300004455df0800668afa34001201bf8800340f6360008608205c30004b480ee08003f506d24882dc0803095001c80815819eef00024,
  0x82223d0000b481f408000c750878c82ec2bfdc4003208040870017d8802a080028738ba44802808590710002948020b513d4000c28dac40060081188d00026c805a080179f005d98801c080f0e3000a208032080d9eb00065c8010080011b0596f48006080340f05325080ae8cef1400da0801ac901fe40804c9aaaa8003c08001eb00b7908042083b73d00018c80ba08000df080017f01d269006607c1340024080a9310045e480c008005d5004bb48062a8f6e00018080099b57af9084e4080f0cb0064f881d40624c000240806d4f016218801e080092308b6ec808408002a509da1c8044c257d400242a4c2400781cf67c0006080084102528880160807991000da48006207090005a37ce6c004256e0f800a4080e851000110801e08000f105e16c800c0801c8d01246c806c509a7c00462a6e88002a085b00300003c819e080377f0004988018080a4ff008d78804a0801723007ccc804867e9940042,
  0x1ccdd00048061ce0005008055390190c0804c274cc8002608003fb381b6c818a3a486800142b62a0002e080031304e7bc807e080001d436ab8805410d3a0002c2b917800660803145083d9480e40e6f2c029a080011b013c00800a08027550195e4800e08105cd001ff080460800281013a0480b6227668004c0800d8b014dc0804e08005092bef2480420293a0004a2b1ee4007c0801c4f00546c805608082c70003b8802a20a92c0028085010500012c80c2080094d001940802e08012533377dc805a0267f00086080012501379c80e2080f01d0005a082fc0800b99002ba880120806571004b5c80124da260000c08003e5016f88810c0df6b0001408000b5025c88808e080690b001854808a08011d11af83880c00802bbd004908812c9857400066bbef6c010a0807f6d003160804e1550e4001e3033980010080766f00184880620800a1300c0648082961aa0017a,
  0x2604400ba08045ef000c4080041aaeb80030080098f001f6880a407c9d0002e08000b308f30480140802011000f8c80400812227000d14803c080094fd9664480363613c800020f0cbc002a080154900f9d0802a429ebc0022081b7c7001c68801a089329b00002c804008004a301a724806e0a4a08004c0800bf5016c50805408044170272e8800c08015c10096f0801e08146b900263480960802f51067bd8800219aa4400129d45400030080074b0032e0802405799800067edf9c00120cf4e800a04552c801329e05a405be08e025700001880261fd48c001c0735b4002a02c6100044033ec80016080e4eb00066c80440809319003d5480160803fdd013ed8c00219c75c001cd0682400923a8ea8001608035b700434480145d657400de05268800160801e0b001b248072080033d051a9880920800ddb0152248096080049d0038c88364,
  0x8001a50410a08062080856f0003948066348230003a08658ff000084805c08003fb00b98c80c6231d2800220801271006ffc80f00802cb700dcbc80a808046df0031ec800e0a674db00000880b4623a2000300801f49002e00802a3eb5c4003c080092b0b7554807e08003df02ca38810208cd48900004c82f80800b5102202c81b82362cc009086660c007603e148001e08190630025bc8108080b98d000264805a0b40d8002c09f1b310000108052080038f0199ec80086fe32c003c0ee1e4004008001f700750c800208057b5001ac0806008012b922010080580baf3000380800cfb007d20807e01cad4000408003550255cc801a0800d21604d48809a08074e10005c4809e35a7b8004c0836e0300012085540809ef900374880300ce6f8010e08017a500143c80280802531075c9c80a202a4c8004e081abcf000ec48018081cd29000084809c0806b9500038480302895e4002a08000bf08001f701ae51003e,
  0x92194500003c80687d3d14000a0800a97001500800608000f1d56984811608000d301ead88042080443b0004b48310d1358c0140080dd690046f480480805c330002bc80300801565334844800c0817153000244800a0800dbd043e188084080028102b380807408001fd04c26882d0042cc801ec08199610000a080729018140004421bcc000208033ad00c350803608057770002a480100800b11001a04801e08010a31b5d78807a46187c003a0801085003c0080120aab9c900000c8054082d5e900015c802406914400140802540034080015100acbc80308fddd400869edeb0004e080068501bf448034ac0f14000c0cf11400420564f00018066a200006080170f011c4c801e08010b1010338802a080050300a314801208004431973a080300800e7541d600827c080064d0e3a1881320804e0500468c845001e7d4000e08002d701aca88066080359b0008d480180801ad511ea84809408038e100057c8012,
  0x2f217c00a804686c00260800359500758801c07bff00054027078002a884e8c003c042eac0012a10898002408000e55ccbb08002080037180bd6c80a053262c0026080dbb9000bc082460802527025e04812008013df0048dc809c0800f6b10ca1480180403ac0046074a000018226dd00012080019901ba44802c04a8c4023a080574701b2e0802e0808c6f01352480180800175806154801e2ed5c8001e3a392c004208038ff02f5f8803049369800249d8e7000360803d73004b6c800c08008290ee584803012b9c400b413566c00d808030ef002cdc8026335738000a019b6c004e08009710017e88030080012508001eb0217990054080158f01fa1080fc081a66b0004f8801a080319900125c8022080ade700b4c0817c09db3802740802ba90119a08026062c3c000417d1a4007201fa280014080040737250080486851f00046,
  0x2423002be05620c01f80513dc00222ee2400036d0dc1c0012251bb000080358a00082392c6400ce0800db7396880823a080118d022324809046e55c0022024c1800260c358c000a0800043048fa8800c16953000da27752c005e0800a7b2bd340803c1da8e8005408453d90000608024149e68001204722c0062027d3000180253c004e001ca800198080bab50025d08052a9c524005a08009071bb328807a080013d0ff6bc80640802149001794805a03f1980024080161b205bc08044baf398000a6724440002080019903b5608064080177b00b0b88036021fb40018080490d000e04802a0800e9b05df48805a08094e10015cc80320800313012890803a080814300d4c480601f5924003c440544006e08216f70000b882e863ea38023a05b1d4006405ab94000e0800527037520808e,
  0x8004630048d8803c08003fd0ed420801e081700b0023948012080d32b0070808008033cb0001836a3c0016e081f3b10000ac802a0351b0005e08046c7000e04805603b6780066100001d731fb480100742a4002a080023901f6f880ea08004810095ac80440820b91000d3c80a0043d34012e05e250009a0801c4b01077c80600b47a401520803afd003de880487f8bc80054081fc090003a081d80aa91000200801951000df0802e08017230c21e4802a48c60000b40802a9d002b9880aa059f9c017e0804c0700493880d809abb85000018801a08024bb025124809c0801b2f07b3f4838e2d11d0000c08006110040f880260801ac90015a4801c080f46300131480660801795001068801202a45c006001bd74005010e4f400225063a00018081dcb100015080440a7f080070786d68001a08e65400660802f8303ca28803408069a3000f60801408038d500dca88024,
  0x8008a525e4f4802a0800a1f26f7c88030082b14b0003c88054080135d001790800a0800a211057ec800c0805a9500126c80300384cc010a080082702f87080346d4b38000e0f0a1c002e271b90006c0804121000c7882e443f510010808003d7007840802e080194500969c802c08008e90c95b4800c080031d02603c802e0800191080060d0126d900680800a572416b8801c0804135009f30800810000e9017c00800a16b4bc005408001c100915c80440813c1b00185c80940a8e94003008021f10191dc80060256f8002c08441000660508340288081d34b001084800a08000ad2735a0866808e43eb0000108004080d0ff0028f8801e054da400440835d3700010480460800cf1055de8800c08003730128a08042080041b00cb94801e08015670019e0803e0809c01000974802808002c5078dd4800816f00c00100dd31c005a08028970c97b0800608013810014dc80142ee17c00160800977024b7080062f08740036,
  0x118d50001601ad240002080406d02cae0802e0800d0f01bf5480060800cc7004ab8805008048ef00b0d880040801279104d30838a0801ca5001c148186194430001a0800f59001aa4802a08087a10013b8801ed1b7140084085c98d000074807e949918005a58da7c00400801ab9001524800e0a1c277000008803c080013708001c101cd2100286ce790000e5a0c74001e08001bb17efd8803c190cc0015c024ec8004e5b58fc00240803c0d0015ac805e08028f703268880180804555004fc8801e05480400120c2e9800127c8bf4005a08099f100df80802008013eb00514080a818025000660843aab00053c826208000a70d61a0815e080028303e2c480480a8f1400c0080ef270002fc805839f92400ce75e6c8007295e84c0012283fc000288a543000120813a03000264802a14ad980044083c9eb000130819605b94402ca0558300032,
  0x56dc400a216bb0000a0120b40001e08118a900116480200800685003a24801008000c50124448036182208005615f64400520815f9100022880c608ccd5100003c801401aedc003a08006a1043ec080060800133080059901a04d00260802e7f0094b8803c057830004c0802abb03a218800618aa6400620800c5f0019e88028356aa8009e083cf47000334815601c870021a080185507e8c4805a035958000e080224b1255dc8064080089f07dd9c803c0a22aab00000c803c24b9dc0018080135d135744800ec06bc80364080006502a300808c746468001e08005ad005884807c0800e8f13506c802603f44801240800b23075de0801201b8ac009e0800095080024b01edc10078080013900f7d080460800529004f748054bfa3cc0014075a3400180802e79027dc480b808004a91d064c813213c65001280234a00028391410007e0e0de401f8d5ce34004a,
  0x800313018a08816407c570004821b600001605bb24000c167dcc001a10d76800cc080df3d00025080120803e6500151c8012466dd8003a03fce400840dc4c4004e54f690000c5fea88000808002f56da828802e8cd47400360da0a000ec08004eb0652788022096f8a30000248018080154300492c80b40800b6502265c80449dd53c0018080103d003dfc80300802d3b0043fc80841095f4001075e61c000e080109d0015b0802e08034e1002a6c80680b6eac01144fd684001641f5b0003c08112f90002e88066371334004a6f378801c808d2f35000088845a0803a2b039294800632a408000608051a7000654804431213c0136268f0800540861c0001e02118c0012d2f1e000620582bc000a08001cd919b188006080033d2e11e480300f25ec000201caa800a89bf0680102,
  0x806b0f01e8bc802a080ab010001b88016080071f19b804800815613401083c7924020e080015d0102c0803c08001af026598822e0800e6b020c3480b60819fc9000280801203e9b40054b3e3b40046080121f001cf8800c361590000e08002e3010bdc80223b44b00044095ff07000028804e0801cb500cc648004234d5c001a08006c50352108006137ad400122c2e20010208126a700044c801842cf7c000408000c7094d94818205326002ca08428ed00016481f00860ac00361e840000ba6b7dd400f89fd2ac01861309d000240818b3f00173880ac082655b0000f0813808017e90049808084080253103ded8802408000671012b0808a154a040002080015b09f358800a036eac004a04d230003a02e4c4006e091a20001202392400641cfb24001466f404004e08005fb0069b08034080285b0019c883c808010c90668088310,
  0x1b7f001e60803983006d7c80ea088b5c50000d080d237bc4400640804ed100368480300800d3d00a8848018080009708000b304cecd001e0809715000eb880241b1c5000208deed0002806dfe001b01b81c000384e2b9001c652c8cc00120801837001da0806c08018ad044958800e04c894014a1b8f6800ae57f0f4004808182510012d480180800a75002744801e6c4840001e08116f50021ec81de58efd800780802bfd00088881c20815f4000c080042714099480920800259009b78800c08002f908004bd00530100280833107000090808a663654000208000a301a30880166f96240006af9ce0000e08d4d8f00004480540b954c000c050f8c001208ff42d00002080640806809001a288086080020908e5148006080003d081980804c02e5a8043e7a772c00440817a4f00263c8018080067f04675480301386ac001608024a103e388802009ea5fb0000088036,
  0x608f80006c080052f02fc188012081c040034080141b0b2d94805008003770320d480305be154002801f464003c08058030106bc801e0d45f800182efa580054081161700174081bc30f9480066069264000808021970151f480060579a00028a739d000140805047001078802a068ca4001808005cf016fb4805e095ec270000188066080098f0088a48072cc3c78009246eb8c0250088eea70000548296080ed5b00023882ec3da070000208920c002e080028703e850802001d2f00066c5535400100242ac001ea6a388000e080006105b594801208008dd003248801c4f173000d20745a4000c080041b0046a4800895c3ec003c0824d6900008c804829b924001c9098f400265b4498003605fd7c004608001b7286560801e153aa400029c0fa0003a0cf83401a0080f7790003f480ae,
  0xd49a400340800c418f9b74803e239cb0002802e0200026100001d9859b480e4a993cc005e01a010001808000290f1f20800ebd4ae40084080eb6f000b5c805e08002cf014b808060080195120e740822a080025f08002e7014bb501360809631008100805476db6800380390e8000c08a62e90000508022590814000608000a708000b3019c81001208060df008b8c800c06dfec006818b914017a28f480058842349000240635f8000408001cd05f5e0801e08020fb0031d4802abe52d0002a604bfc00020802861006698806408006d93141f0802408044ad01dda8801208035650152f4808c080071f007ccc801008131c500036c8018082899f0000cc804aa69a68001620fc1c009e08001255be62080063857a401060e21580072080402b032754802c01fdbc00f4089c2fb00002480320804b6d002f00825687d23c051808025cf0046cc805a5a4f900078,
  0x821125000084809c0588b400480802a8b09ac2c81160804511000f208310080b26d00060080b601c67c000a0800043080021d050b8100062e683c00183cde0c001e0852a2900013880c67d37fc00bc01dc2c003a080085f00237080180226e000141803b80060c6ef68038e08013f9003d5c804a08023c9002f3880640801b5500090080080a5910001e0fcc740012415250004c3f45480006157a3400321d8148003a0856d0700005480020800a61005230801c0800655119b38804237647c00360800c2f3f3648802008007ed045cb8802243e9fc003c0806aa30009fc801e31695000086a4da000e4080374f016af8819005d6d801e20805b3d0058e480760df36801e801d3780018028768000a3de59400c004c04401ca67a36001fe08013c311820480343870540054087455b000054801e6672480002,
  0x11e19c000a08002f90c8e5082f60a23dc00c008021c704772c826208007c9012f60801408002590b9008803a08044ab000b7c803608003e500505881e80b464c900000880460cdbb400080812ee7000cbc80460800029060ae0800e227a1c004c0800be100c42c801808043b50399fc80180808ff90004bc80383e774c006a080068529ec0880480802bf3001db88002080010f0a91d4800a080043f0297608068062e10001808bd0c1000020808e069ad400421e6900017c375b180082082ca6d00099c81b2080a6510051a0807e0801f9d00f3ac837e0800a81022708816808004ff05f338802296af440048080002f09a77c8018080061f02fc3480920846700094025db800681833b800123398d40072042430002e0805bb10005dc806608004bd12acf8800c156e7000bc0801741005cd8800a0201e400084b440c003c0807ced002fe4803408000a701a10c8056080283f04bc68809a,
  0x6798d0004c080007f080008b1c4b99004e3fdc2c000c082bc210003848078170dcc00140818f55000f6480220ac428002408037f700dd4080620801a3f000f2c807e080673101c3008060084495100014080221b8f1c00fe08005cf03ec00802208414d7000084811a032808002408003b309f9c0803c080a41d000e88802c080100f006850801008109d5005550803c080023900a1b881ce01dd8400f8080022d39ad1480641aa66c015801caa4004e0824a730000e8800a08000b301ae2c80020cb32000100801a05010e0080da15a8d400fc0803f79001cac819002f904024208026830053f0805a080134f03740c803408041ab00d41c80026bd1700010080013d0164d0801a08049370014e4802e0802e7f033ea0805008004430166c0803003c26001080823e0900013080240d29e800220801f91017b8c800c033ad400121c8168001a0515bc002208927eb00009081a48b4f280032,
  0x802e3f011bf4804cd7334c006808103e100034480480800c072fa524809a08017e1029670802a080110501e5dc802a0801dc5048498807e2e9bfc015e01ec50003c019f18002408005ad0301708072169484006a08002cf758718804408016970c8650824041713000280801d63067c20800c081b72d000438801e0802c81002634806e0804c010094708172177fb401ec082bf4b00087c82f6080011b02f87881c0139a2800060808dd3006e1c801408861650000a4803a08010a53d66e08014080f1af0005188006175d8c0010a16f34000608000890ef1008030080028106ab608002080501d0030d480400800c2f00a7ac802c08a93450000ac813c08038ff03122480bc2d7ba400d208295ff0006b0800a0c488400b01c9eac003c080011b08005fb00d31d006402a69c027808130eb0002bc831e082bcb7000070805e081282d00036c806608005cb0087d880060800175380ff48032080280d059e4880520258840002,
  0x2da38005c080f7bb0001c0808812b5b0003008000b58c84108096082e1c5000b1c81f8080844f0001d4801e082bed30000a880442f7970001c811068000c0802a1d0014a08062081cc8b0001b480660806cc7001c70801e08003050419ec801e080bc77006748808a6ec654006a01acd0001808002f909dc80808c08006070048b8810605ec2c00fe0803f370003e081b409d78801c4191390024c14e8f8004808074e7002bb880243e5a000028621e10001808016b5135180802a080521f000594803610d1c0014608045490018dc8114026b4c001608000b505f8e08060028f2000061df25c003c0804e35027504801a08005d10220d880d628299c022a0801a35000b0880f4080092300b580804208234b9000084800e08007ed001be080fc39c02800b80800bf501bc488248080033718eba8801c081dd6b0000f0803c0801bf706a06880020800355080036d00524d0010080042502a0cc802c,
  0x8564bf000244800a1fa8b000200800b29001bb0806408006cd3e64d88020036c58004c0bbad000c0080c1db000db0817408031730056e880a818c4f80026240dc400162146e0003805387000180802e930082c0808a080047f00490c81a208027c1006618839039514800cc082924b000090810e8b1a9c007409463c5000014800c60f0d4002a08006ad289640801c080d16b00031880083aee68000c03dd200006080092b07b83c802a06d100001208030cb0107a4800608032e9053cb08072081b5bd001b04802e1203f0001e08076330010ec8038024b440066080023901b17880b2d6e4bc000e08018ad012ba8801c08273ef00042080120800acf00495c800e0804561008c60809020000071fab00808202b07404460800ce3023110810e0802fe7001274802a080368f001300802e08003a921e1fc802c080943f000194800408004491134cc80d2080392f005ca0803e0198d40016,
  0x18ece40046080025101ad0080a4080021d3a0ec8813c08043e1007d40804a0ca67c000c099494002208005e73d6ef080500802221025b50802203600c002a08011a100d818812e09817c02a64de9f00082082767f000b04802021e5b4007e058210004208ebf1300002c803a29ab88001208011d102970c804e080473503ef88802c0300a001868fc67401d8082914004e0800049080025711ed2900f02a697800780801f01062f288032080202d01d38c8006151fe8006a0806f4d00060c80780801d9f000f2480060801e71013c6880440c905000100805227002f7082fc06458801544d2b90005c080009d08000a722f8090090080793f000818801c7f5d2000b608eff3900001c80d002b974000c02a5640006080759100f0f0801e01a3c4006e100000da21fe8801e027e5c002a4e0308043607830c00261000035638870801e3f53840048,
  0x9f515000160406740008085d5400040805db9001b248026080036d582ac0806422402801342615b0000a080018d46ec5480200801c4508e07c804c02a03c009208052c700098080227940c4001e09bd000018080254f000c90807e089329500009c801e08003b30d2408807a06451402920800301004980800e08a378900001c8046080490d0005e88056080023bd0a46480c00801f6700c65c8066080092500256083f008008e9056e0081080800dc701cbd080042cbd5800980822d8d0000c8800408003050bd4b08006435ef40048080058f105e7c80560800fad05e508805e2115b4000611496000500524000034080031306e988807a501d5402560803d9100061880fc08003e5932400804e03726c01bc0f79ec0018080293f03c6848020223ae400362428d000400801a7d0406b0800c0801181323ef880320839e7500053c80fa08000e951e820800e0800185ad5c94803c,
  0x7eed4002808000c708a8c480b011f86400580800841b7b82c802408023dd0018e4802608000fb141688800a0801d751b7974804256343000cc0802e390034c88024080003b08006f10521d1003e20ee6400700943ac100000c8006853968000c08002c501ee10805a3f9c9c0078080043f036f9c80c0080009505e224802a0802d650392588012151a64001e081683b0007688012080475d0033cc802c4fa50c001001af0400180a47240060080510d021bc4803e080ad45008870802e08033b900a47c807e02e2a8001e08000f1080010d076cbd00562c7590000a080d2fb001374802c5601c400c43d29e401340805a4d01e2a484aa0800af3005ea081f6180aa40042114270002a0e56d4002008000efce927c800a080187f000cd8804a06cf1c00040725640008080006d02240c800c0249ac0016082c75b000378804208000d308bf7480f00c5a6c000208058f90096708030,
  0x409ba80008027c68001801d4c8005a0b53ac0046081a2f30001988074232a30005808004ff4eca80807a080387d034ea4807001bcfc00801054b400360803217048ac080a808041b70074508190315f3000420804bad0002f4800202a6980018049888003a080dcd50019ec816a99a4b0001c07a56804b2080010706b1dc800a56f76000061445c4003c080002f080025f09458500e423745c0168246fcc000e0801de10007888012b5735400c008011c303842c801e1e8888008a08005032f407cc03a0800b8d01128080480800565004bf0806208030590009ac804c0800b9307a7b4800808062e9000934801c080350903168c804abac6f8002e371bbc0062070f880066136e7402a608115f900098081504296a00010022ec0000208003fb018854813e03df40011a3c106c01024f7888005e080015b08002ab06d1f501b8,
  0x80044502140080a6287db400020455f000d2a72bec000a08fdc9d00001880140331f0004202bb440024081678900142c8006066f08001c08016d30ff240800208001eb42610c8028022434003062ca84001a13ae1800040835b31000510804a080157f001a8c8006066bf0000c199d0800040800821016ef080380801105003f20802a1d940400a232e47800ee080064900d6bc8024080170f0055ec8714080477d01ae14802c08006d30032a48030080230b000a7c801608087cb0015a88080068618004e83a37400ae0fb1e0003a081b6a30011c4800c08032c9000bac800e0e4d7800727d5c8400281992fc0002080016f673a008030062320003401bc1800a4080014b08005f3011bd1001608004fd00aa648012080080510ce60807409d268003ac2949c001408002651ffe4c807608000350c3690835002e2b00052088dc5500003c802a,
  0x807efb012468808401b4b00026080138b00b14c800c5c0e6c009a1961b8002c203440000a08003e5004c5c804808001eb032c648126183f9000f20802fd1000794800c3e650401020267500322811734005c080015dd22e348028245d6c002c08007cd02cdac8028080468d009864807e0e4ae0010e081907b0000cc81cad5dcf000706fe8b0002c08025431097988042080330702030c800605511800b4148700005208002ab0f3f9c809824196c000a06490800cc08000830937808032472b04008e080061f09d80080683706d000369b0e9400460856591000198819e080382101eb1c800208091db000268803ac102240008080d7db005bf4803a080066521720080cc36bef8004208002e77f0e84835408002813c14dc802c080078d01e67480780809e5300163c809c08015370d91fc804e080081508a0e081e4084c4802940802d490119708098,
  0x1fc3c4003a08043a9001128804e4b1be4002609d272700001080dc0805aa30006a880d404e9d0038e0800301135c54806204a210002208015650054b48014480d24001c04aa9c003608000e301200080140af03dd00000881440800dab319730803408094c3001d888090080022d006a9880180801537000c78800c40c680003c0800397153498800e0854d7900005c80b2b0e698003e0807cdb009f6480880800d0f07dd0c806208009f5001bc880360d42dc00d008000e90112ec801e0bef500078030c0000660c69fc001408016d302140c807012b514002608105050001608070080c8ef0003008186084328f00027c82300805afd00806c827c080c0190029cc806607ff900034081ec7f0004688024080015108001b10169e1003008005952031c080662ca90c00620800709004e10804616a934019a03c6b0002208002510572648026074ae0008208008050800985001e3d01581732b4003a,
  0x8026ad003868805a081ce8900058c81b613b608029a08050ef00366480e26c2eb000a801f74000021b71b4002865adec004e7ca2b0000604df040030080135700cd2c80560a3bc09000008800c078820000aa7a1d400120801e4f05e06880964b26f4000606273001f23fbab402760800851001ce08044024838003c080085d0037a0801e0803a2b0026848084a4feb400ba170168001e07432c00461954e0000c5d3f180014080f48500136080120ad6a4008408060ad00042480280687cc02de07e4b800b20800aab00ae6c801a0805c2f00ca90802a0800373005b5480a0080de29000384801408000e908001c10ac775001e05ead8002a08011ab4b902c800a08ec29f000030802a17e98c002c0802f5100074c80ca0811fe30000f0800c13504800260803b03002f6c80640800287a6b594803c08000ef02e11cc17c0364ac0234,
  0x808861000394806c08001b70163ac813c27885c002c02beac000a080092500d3c8806e0800d010422448058080024100ac44804838a00c00120800db7007d28803c47199000f2080080f00c1b480120803c2900da9880ea1517bc000a3fd50000784eb6700144454f3801dc080069d003eb0818608022b70537ec804208008f5010f40801e08289d5000244804801a0bc00a606994802b27862640098080019108001f7024b6d005e08005db01f4b8802674404400100b7c2400cc08016e10175a4801208002dd080045d005191002605d7fc000c08003e5076a5c8052ba7cf800380807a110001d8803608002a5080041b01f0ad00520802add0062288056080009d25e0a480224a96b800060800125080040f01604500140807a0500222480700f0c5400960800071040848841c0801eef008740804e2bd104000a0803229000990802a080010106c27c800e08000df0139a0802e08693830000cc807e36fc180050,
  0x6b91c00360804bdd03049880780802419006dc880020809a9d0005cc801c08001a305ac9c800c04014c00d80800e09121bb481260800abd05b7b880da080068301c5bc806408003fd03cd8c802a0801343002e98805a0de8ac007e08002bd47e2a8800805bf88006608000890957a4800a080fb7d0009d880304b0df8000e0801b6502ebec818408015430a0b5485dc084f22f00003c806c08000e363372c8014082ceab00011c800408107e700390c80060838f8d000558800e7c25ec00120800f6b025d78801c08080f5003420802a226e9c00320800049174c3880700a39c800207f1af80018084f7c300003880185d7fa80010867678001e08006c5d82fdc80ae08002a54150b0802008002bd3ca7b080f6080843b00058c80a85e22e4000a0802c41014d60805a15ec6400c8311aa4008808028610160ec81084e4f1402e40843e2300007c81543ba33c0032081123f001e68802208018130091ec8020,
  0x8018d90311f88096047ce400060835af10005f0800ac1cd34001e080035f256d40801e0800125022164802a081b8a700021081e60499d403a808008290022a482d004742400240811c17000ce4812c088b98700012c804858da0c003202afa0001c08004810064c880080800f4d21e2a880a20800f5b138b5c803008002770173d4802a5ad8e000540243280018023098001008013f310bbb8801e6f8c1c00082d6cdc003a0426a8000e0801aa705b3b4801e0759d0009a26bd340002109e38000c08002b300c7c0800c2e67c8003608030bf0025848048080a7230097cc800a08002a105b06883ce0806e770032bc81da08006654fe4888132372cac01c8084315f0005148022299d30001a080026bc6a0fc809008018850021a4804008bcfff000024800c08016d3009aec81380802e01000ad48020080067908792c805e3ecec800140800d8b01dcb0800c115c88003a,
  0x11b964001208005d10334a08040080006b078ea085ea7e23240130098185b00000c801208018b30a075880082d20380054080033d0495b0803c080017b0a66d880a808002b31d5f88803a0582fc001a066a60001208147d10004e48064080180700bd0c80380800ec300e4dc801609a6c800900808eaf005da880082f5948001c022a10000803fa6000fc080065b00f89880307bee280022080b951000d148006c05f8800425f8e240114080317300326480500928c51000014812608079d5004c6080a8080c91700017085700d7770008808001cf0196e081520800cc7031edc801608000f12baf70801808016af011fa08012076cec0006098e50005408014e3002ce8804408016d903368080041408680062080052f00a78480d0087fb4003208089450034308030080045d21a990804015ce7000a2081c6930009e4801e0804d05019a708042080016f087d5c801828d4fc00aa,
  0x81155500050880642ad560010481f688011808077d50031c8802c13ad700150080004304f73080700800e350179d0801408006fd05ba1880340805fe30130808150381420007a080250100187480e815833400c008aee7b000054810201c068009808109630000f8804e084e3d70000448058080061100263480decebaa0006201b4f400361f8a7000a65a4efc00260800359005068804c3b1c0000448cee6800f608016070050ec83e408005810084c4804202954000480277f000280800683887ee0801e0801d7b0519fc800808d8809000014812417c4e400200800b932b2184800608155f5000c80801c081447300010880060800137080062f016585012808018f5252b14803c139ebc0040087b29f000024805676004800760a2c0f300000c805c080049d4add3c805a08028c10370f08058590dc0009008306710002a080d80808a230008d0800e080078d03499c80b208009fd8d83d080b6,
  0x139a54001097326c001e0800b03054c78803808004fd0800653003599003408082610014d0805a0801b4f07449c80260aa050003c0638080034091650003015207000260808c990039dc8042080add1000260801c60310800c60800b7b013f74806eb9ca8000a208078a1000aac804c11d8dc000e0800ef9004ac8806608352ab00032c800a1af5f800122b341c0006080017502173880320863bb100016c80c0028564000a0801e07025f808078080010f481c50807a0801d8900301480ca0803eef002ec88210030e28000808002c5007a08801241cf14010027f93c01800806f8500e2448318080007125e504801802d36c001403324400960803991049d0080ae08032b704762480b8aaaa7400ce048908000c4ddc80000a0805c4d006144801410f1bc000a080e83100195080320813c0f0000dc803c37d00c006c1183f40036081177d0001708114,
  0x824f2b0007a0814808000b511349081560801ac9001cbc80ea0cb910020c3429f800300d1768006c082a6d3000380801072fea0007e08b362700003c801e080026b0e7108805008005930063888084d89f8000880803413030f30801e0805a170077f48024080017508002510aac7d003608001b7097080802408032990026888014067670003a3756840402080591b002b38801a08088030007fc800a0800c5b00f210802c0804de10033c880360f205c0006080042701b9808010142f20003609945c0002080284900217080360800089080017f023b650054080032b010f0c808e2b7dc00198080090707fbf08084269238006e080013d1137bc8004081afe70000fc80c60ce3e8017c08053db00166081607c00e0000602754c000808c09c005a022c700006049f4c0042080130d00230080300887d99000020804208025430026b4803662deb00064080158f004d288690080157d1369988032,
  0x815daf000134808a027a78012a0cf68400da40d930002e2c538c015e025798008a1228b402a608005cf00d4f881a441d7f000d09dd4f0009608016550033fc80024f6640001e080026b0f8aac801c232adc006008001c109cb3480127d4a98002a26e014008608005992f1ed88006080163300824c801c1fd72400aa020410002808013af021720807e0800b4702085c8084080b1410007448206673cd0004011e47000a808016cf0cbac080ea08016f71e956481862fe9e00150080f69b0012c080620803d19009f04804002517c003208000a31d1c988052080ebfd0004a4800e82da2800f40641100042080107927fe7c800e0609b0000c08026b3002f68805a0805147007f04802408002d7062d7c80167b0f30005003a2d0000c08006ad07c0b8800608005770d86948054084d5b500010c8096a6430800240803145013e7082e8,
  0x806d3101001880dc156e4002880804f85018d50800c0800503544098800e080017508001cf06f9ad00045d39fc000e51264800a87305c80148019968027c080040f3319808026082b3d5000214801208006dfa02170802a080006111519c802aca679800600d7d9800c00801d9f0015988078036488001208001335850d48016103608002621a4bc00b802175c003608000e30b42408042024114002608e96b3000010803408016bd002e3881460541b40016087990000202ec4c0096c7b6a0002e080db6700567c806c08032a70004a480a2080004708001bb04c3390014767f0000d0182be00318080189d000ff0844408005f3002fb8801e1a44d4001a08035c3004708800c08205570000a0800a031d94001408006b904f45c800a0805917000690803e04a4a4002811fe7400420800bc3020280801a08000e908001330f8b55005a080955f0011c8805e0955bc0038,
  0x3a07f8003c32d820001e080013302b1a48034080071f0c08f480085699b400126aaba800041000067059a00801a081aa53000244803c45d4a400580d3584001408006fd0046cc8042481d78007e0800f31099fd4803a080baa1001c3880420840f6d00006c800e081ff800be01b2dc001808019b1069594804208002dd06a48880140800e7d0107f080600800f4d002290807c080e31100046880d2080025700696c802a0800ab5022560803c54be380018d5d0c800860800251080028d00b56501da049168019245be0c00760803701006cd881ca0a6b940300044c6c000608046d300e3c880043ae3c0003c080086916e8e880140801c09001de0800c087867100002880b8d300080024034e90000e0800ef9007754801c1cc2cc0006080002905be90803c08004c1c10c688006047c4c0054c35c4c011c08007c900a33c80162ef920001e2853e40056,
  0x120564000608000dfa36e60801408034af051c0880340800e9b62e53080a808470bf000240802021e300005808065e3000930800c75c8580008080da23004bf88024cd8da0000a616cbc0008043b8c001c03654c003008000891aafb48074069d04005e529380009008000a30a09e080120801aa700f5dc80e00b669c006a1debd8021c08201350002d080a48399a800c4080010f145e60821e0219c401c2080262903226080dc08017bf01921880b0082fd7f00006880065af9dc00106f507c001e08007e19df620800c030bb80006080102b014034808c0800b290127048028d7abc4009c087588100017480080800b5d003ddc804c24ba24009808001df08008e10081c5003c0841e9d000104805a080166f004858800c0800a3d02638080581a9550002c1693b800640804c8d01323082d604158c00441c3b2c05ca039878001697512c0032,
  0x80366d00570c800e9adbd0000a082b8e30007d4801a08000df08000e301d7890036769c84002808002a508003a10147cd001a1597b8007c080002f084000802008004e100fdc0800c165dd8002a3c740c006a136c8000a4057ab8018608010c100104c83ee02cf10002c0800347027ef88042091a89f00001480a2179650000608006bb0026e48034080a5df00945c80080bcaa4000408270e9000174808a0806aa3000ff0803c08e0080036c0d50c0126080062300d2608060090d200054458da800a408052ff012d10800601e1ac00280a6864b00000c801e2f9868001e08230d5000b64800614043000d20e4e4c000e0800d2b0086f0802a24cb7401d40800a8b05d26c80160801d7b0b9d4886d81e3498002a08008f90c0624801a080029303ab10801e0808a8500373c803c14db9c000a0801ecb01588880480800029086a18803208052e5000cac8016136698004e,
  0x9bbc570000148016080c92f0005708030080159b005730800c4e5f28009c133aa0002c08007450038388226338d5401d60eac50001c080c5a10004388014080075700f410818a0801b911f254c8044036794008e0806f8f000918804a01f04c001e519ce8002e0800dab6b53bc800802494c003a0a9f38003c4069b00078063ba000d47319f80012026f84000a0800167057e40801ed807d4005a08052c3024450802a080051500b54480080801f97001784803c086977900017c807008004cd43dcac82c6021748000c109e700058081cc4f000240822e0a8e1c02e20515a000200805b19000460802808004a9024630800208000e387c77c800a08026ad0007c8801e118ddc00020800c31019da8801289eec400487237340018080060716e134802409f01c003075e8b400ac080166f0a72d48344034c4c001c08004430288248024,
  0x812dd30016d880c0423e980288a28db80072086b76b0000bc8028080010f018d2c802ad08a500030080013d08001f30105f1001e05e494002a080098f8ebd80801408021e509009880065e76bc0034080032966395481380bd234008c0386cc00c408011a100ea2482a6080dd570001c88042080040f012f2480080ca1ec0012080972b0005508030029ed0000c080016708004b100e49900960813fb70009ec8064492d5c009855997c046204c2100094080076d02fc288006021864000c0aa06400080800a61002d4c80240807f3d000c04813608004c70128a0808a0800757074754815c07335c01ca0804dfb001d00803608003e501099c80280800d13006774801e01ef48000608009d9004974802c33599c00d2300e0000103640e00014076f78000c080025f017020801c04d0e800480803d1f000528805c0814669000ee08240717fe0018608015d700197c800c,
  0x80013709b76080060813997000cb4803c135bac00ba25fcc80008081125d0009e880280330d800300b6c8800367488cc000e27742000180837c010000b080100800f59211e3080240809cd900529880120800c4102b86c802607c62800049c5fd00042080ea5f00030c800c08028d5001854803008000e3017ebc802a029100004e911d24001e06529802584dfb9801f40804b3b0059b08160088ea45000030814008002412eceb08028c89400001e0a1364005608002696b14d8802808019b50dd088800e084975900040c80ca0c1518004e08021c700900c802a080006d023ce8802608009e3006a84802e0800a395530808050080014b00f220801899019000dc08016250066d880b6083771500031c801205dd28002a082aab500050c80040800a930174fc805605d6a0003c0800443006b3880c408000df0230a08206080e4530019e481a8db366c00241053fc019a,
  0x80007103a3e481fe01b818000a08006fd040a7c805408003a136bc64802408709b7000054802a0801d21001a40800e9dba4c018010890400ba327a90000a0248ac003c100002f523b6cc006080f35b0013388002550ad4001e89c578003c0803cbf000b20801c080264b00b568803c03f930003c080089f0034f8804e080ac1500339c800e0810bd7003b0080100800119080016702736100480800313007ad0808a08001c9012504805a0806c8f000918800cdad090001e080041b02cfc480203e60740012081c7030002308004019a8800440626c000480806817001510808a0801f3900db2c801060975c0072080009d19ff98c00c0592800072080e41900027c800608016150021f08032084dc75000034800a1f7bc8009008005fb08007eb003fd9004a080062f0089a4806a02edd0005484ed18004e5818bc005408000c7a8d9a4807e0800455827f58803608111d300075c8012081c739000b28803c,
  0x8005ad08a860818615ec840076415608007e0800f29007a4c803887fbbc00427d27380058080167509b868826627ce74006007d8e4001008343d500008480180801da7007cbc804808001cd188364802608060e90091308016b5854c004813155c0092080083f013e50803612cacc001c0805fa100102c80ae08000a303c450804a0806df700065c80040660cc00e60800d01004828802eccba9c00240865cc300005480ce06e0c803c00800a3903cf28816808031c7000578826a08377e3000194803608000c5080013706c989000a02217c002ad6125000180801669000de0801408062830062f88036020c5c005808005170056f4802aaa4a08002a0800287128e448042080102100a05080bc02b5c8018cc432a0003c090ab80010080224b0531d8800c0806c9b000330801e084f8af00006c8006080010703c4c8805a199dac00b60803c8503b948831808002bd00c7188222,
  0x800a6f00226880564992ec003603a810002408017c90591c880400800ce3866bc88060080023300f9d8822e080c7a50004bc801401cc04000c08992c007c0817ab900041481aa08004b1012c0083f2081d1fb00015480221d0e08005a080094f028254805a08046d50009f08050080671301dcf0808208001e708001f3055f5d00960806ff7003ae0800e294fd400040323dc00320801e0100d028803408013ff05c730801a08006d900768480400804ecd002dcc800801fa14003003c9ec014a024fb80028080224f006f1880140800061080006741a281000a080030504329c802c0814707000cac8004097b92d00000c801a05b598000a0803a4b06ceac801208020ab019fe0807a10000135a0a048222080368f0363588036a7cadc001ebcbf40007607259400600800e6b5f8374808c4d71fc041408002d70750348016080038f4574e8803608025130039848018080071f008f64802a048108004208032cf008304804a,
  0x30b58002608003b901552c8046080013708002e700b6d10012080032981c00c8002080009d08001b703347900220827563000f0c8096a60968003008578800ba9015e4006639e1a800863ff7840006d17a400028040830000208002590b59e480060800cc7310fa080ba0824be1000614803a02ad6800440800161a75f30808208002f5cd8e9481620808a3500415886a80805e85000cd880680800a5700405881780802f510855d880381ba5e800880800047080018d07f96900262b02f40016134520001288eaa4001e0978c0000202551c00460800c41004a10802602959c00060b4961b00000880040802cdb0021f0802c25cc58000614938c0006035ce0001c08025bd0b0a4880920446cc003408001b7012534806808016bd001e94800a080043f236cb88050049948003008015c1108878804208315c70003ec80a220143000ae2b5a4c00062d8f980040,
  0x5ca990000e0804ea100d604805406dbac0072080a31f000fb88030578a280034080026b007380809216163c00180802329003eb480102a4974002a0801c3d074388800e08006531f7f2c801c09e809f00000c800810840c001c7ceb3400fc135eac000c02da74006c3f92c4017a072fc000ea07122c043801d694013e0801327231180800c080078d0768488060025ea8001e081732d00009c80380814c1d001cb48006123c70002a08068d702306c809625fe1000340809b93000df8810217d084001a0c8ad00046080d141002ba4802010fa540048199d8401149571fc00f60a0ea000180450d00034222798002608061130008cc805208000f10ca3c880081e3ec804740a6fa002d408343270003a8806c08006a1018f60800c0820bcd0000a8800c0c7350006008003ad080058f00d111004aac6a9c003a,
  0xde97800bc08062410011308034070098000808103390036888030029f480042451eac00224250d0000c083e6bf000528800e032e7c000a088cc110000d8801412c44001a20802a6500417c802604835006c00800ed101c030800a10000137340ac800e0ec080001208002bd0297d4805e08000f13ef8208036080204d10182c809c04a37c000e080b2d30025a080060806d5d000b24804c130254003ea6dcc00042082fdc700016c802211ab5800b40c7cb00044026228003608003a107223c8042086b0ab00002880040800b57005fd0801a652ad40016082211b000b1080c815e9e0001e107104007e03584800400804ad50041b8806e02bcf400e822f9ec00da6c3da800fa0800c7700485480780803703046df4812e080f6dd0017f8854a080365901772480504d3a7c00220800125035eb0800c08f800f000018800e26d9f40016,
  0x40a1f0009e0805e210125bc808e080061700ee98800c080006b0413a081047dd2080034080049375b6708012863ff400260800f17001cc0803c080162529141880542c97e0006408008bf042af8801e15ce640252081157f0012d880380801ead001b98800a85392c004e080031d006df880080801a4d074ab881202173a800700245b8000c08019a300b850803808004e1b565a080d20955ac024608000256ea0508126080a67300077c8010080152b0014dc8012075ba0000e080346d026a7c806408023b100590480980801ff30082fc81a4591eb4031010d1240006acced8004e189abc002a080648d020bc88054080321d02a9c080920805d670002cc80282e3dc4001a0800355006dd8809a080e7cd004fa4801e08001f70ec5f8801e08154b50005ac801e08029c3029af08018b3ef80000e09d3b0100001c802eb29d58009c09427e300003080ea0805aa9017bbc80a20850cbf0002588138,
  0x80440b0024cc80300869b23000024802c547894002a05f4e0009a080010f019e0c80241aa9fc00962851f800f60800ab587279c81da08002a10ebd2880180818737000798805608021af0103fc812c54eddc00227dbce0058808005d523ab1080385cd0a0001e0bd59c001e08001c1009218805a08cc56b00001480041fedec00380a3e440028137f7c004e1652d00068080083307d0c080c44bda58008cc651a00028080001f0d8f308042b5563c0044080159704ab84816e71f798002a08044a504c7fc801c0815ce5000c5480540809c49009bc48032080183704a4b0802e48c144002a080135d25f260803698adbc001204f6b0003c0807e710045188008075148001c01ffb0005a04d424002c0804be3003b8480600802065004444825012663c015e080035f014fc880d0080ce65001cf880060859b8d0000cc808a312be8006c,
  0xaa41c001e7dfe70004c080260500961880ce0803923007124805e08001af0e8b00802c2352c800480801f750af418801c08406000080802359000af0805251b13c003008008bf001cd4807208c7dff00001882a6092a0c05c6976f30009008033b907ed70802e0800815143b748012080aa3b00a89080244b3438003674628c000601e7b00074037258006645574400ac08014e7043884801401edb4001803f0a40060429a24000a081cab30000d8801e02e7640024080028372c75c80441043bc00604f914400641e0d44005608000e301d6c8801c083a901000300807e08190c10008f4808601f28800900801a23000d28815c080496d037d2083184f17b0018c25517800644072b0000e085db17000254806066b6bc001e090c88000405de700032081bddf0000c4801c08125a10008348066a8f888004e,
  0x800139061f80801e3787140012823fe0000e080312d0008548006b09bd80010040b480006080bc410094d480080801c8d00446c811201b3a800ba080080502b5e4802a09a470001e47afcc03a40ff5fc00d001fa7c01ee1fb79000ee1e474c008a080098901356080d40802f11076cb8819608000ad0c34bc8006082388b00060080323613b4001e081468d001a2080180243d0001608000e508271c8050080060d092e3c803c08080ff00148c802208009f7020298802406bb20003008000ef080010d060301001a08ddcc900002c80060801a2d1f75c081120d87bc0006042630008a1c269c007e0800373170280813a4108c404740800acf0019cc826212b5e00066034a94002c81533c00f008033c1002f5c80280800a5707c26c800608107b7000f00801e0c7434006c081b9730002048018046a04009e0800b5705e880801c080006527d938800e,
  0x8365b70007dc802408056230007fc800408124b1002b44802c0802e9700347c80420c96200046081b21700051c801a08003a901af6082b2081eebd000dcc8060080015d031aec8034080116f037fbc8006080e8e10007988006080006bb92d4c802c0325ac001002726400387d017c00de24fc58002a0803b71000afc801c08002956019ec80ba0803541002fb88018080010f300dc8807e081acb7000174801411789c02522d2c2004b0080068310bec0807e08019790133b480060801471087f68800408015910b5b9080500ce8d00010080162506d590800643623c00080d978c0010080023904c9d4804e08003a9ba874880120820429000b7c802c080522700195480280805d5b000ccc8030473b5c0078957ce4001e08242b7000240812808027ef0e3f508114080821f0008f8804603021c0096080b2fd00201080125e45ec00600adba400aa13c8b8003c0801e070057a080480801e6d0091f08028,
  0x8062950027ac8006cd30e8003abe086c0020024e8c006c080b599000ac481e40bad8c02d80802a2500fc1c800a79af40001208058030190a4803e1f7b60004e14144c00540e12b4000a0f1d2800260803533000adc801c0ae53400182913cc003201c670045402a648003608013f300113480180e882400541314b4006c04fa4c002c0808ad7000544804208001c904d3f080760806e7b016e9c803208001e708003fd007541006408048ef0033a880507cb05800a21168540018080327b0015148018080b3cb0004fc802808043f9002ab48222080014b080041b00ac21002c181c280048055a78006cb0ce60000a16b03c004201f1b8003808007c90f6ec880360802b4f00119c807c08021d70bb434804810000c1044304813e07291800380802c9f02cea88150026318009a02d90c038a08000c504fa108018033c60004a,
  0x3a83d4005e080089f0bae70802008056ff0118f0800424e598002608020630060ec80160e2290006012e0d0000c08008a548e268803c08001bbd6662080022ad39c004008018d107275c808c080043f796034803c0a840c011a082e8cb0002a88154080024b0800293010ef1008408c8077000048839603267c031e0807e6700030080cc08018b90a5a98803c03b0700008084a6530000a0803c0800a81005938803a08000b508006a3015e05000c08017c902ac9c800e082fa310002c0801208003fd080060d0090bd0088115914001a1df6080006a6697c00120ebf18003c0800edb0e74d0800a08001195dc9fc80382708fc015472ac5c003608023c50006d880866ddf84003401ee04000804915c0030080003507123c800c4826ec0100021abc015e05a260009604e74c01d208003290499b081b841b4600006626fec000a1ca70000084d67700006,
  0x4e264005a0c6b10003c08019ed00f618807208015f71fe1d480f63a76b801800801c7300817880540821ed700036081943734c8007002047800540801a6900ddd080ba3171fc010a079c48000c0935ffd00001080480800a7f008380803004b920000a08025010007a480920ac46d70000088070080353b082ed880b608008ef008344800633c6500070083d6e50000f0802c02e2f80346081f0390002dc80240800a8b006744801466fa640060080a17500025c804e49040001ae08001373bc6ac8038080b4dd002bcc81cc08012d1002cac801e02eaa0002a08196610006cc805c080099b0071a480880804283003294800208271cf00014080360803457001354805a019c60002e39cbdc005a08057a10002d0807233638402ea080067f003e08806c08064ab001880800658cb6400240815c7d0006048018296d040064bc5a7c0024080003d369ad4807808030fd0659dc8068,
  0x8015bb004a5881be4ddc2c00b208011ef0025c88164297df000780802a6b00efe08010022800001486fe8802b0087f60f0000d8800c0816ff900162080864b856c0024257314001281e4880016381c0c0038080038b00e9fc800a0801f1b013128802a02913c008a6b5e9000b40dd38800e018e25800720584d400a6526218019a080425300151c825c080465d00032480600805d79014b14801201d418002608007b5011abc803c08f3cc000a23a8700026078c040082039180012202e6ac00ea081a6630001d8804608746f9000024804408003fd499abc80220800f0d0ead50814a08021b30a96d4801a080069d0e1cf880524f352400f80abf0400c034954c001c080188f061f44803e080052900b780820e19a52c0014023bc4000c069eec00a01730040050b22794004e0af8b80052,
  0x807d0900444880400800d8700193880ce1c3bbc01180800d4f166ee4832c4512640024080c641002914805a09c398007008001190136c8800c24b040005a0dacac000c15b78400140802bbd010c24807e08000b508007cf01eb91001c0249d8002c0800223010e40801237ea2400520215880056080115f43a83480a2081538003008008a500e248800c08513eb00023080180889c63000020807605c8ec001208032d10310b0800c23de2800420866559000054805a08002dd05cb80823c070558001c080049d0c17d0802c03bca8002a0f2054014e083f46f0000d883ce8884c40148080285b08c76c814009ca3d5000014801c88544400380804a57001c2480280e89ec000608045f7006d38802008020e3119eb8804c08018df00e40080244e9ca8001e08006bb369024802c2412dc007e08204bf00018880120803c5b00c37c800a080402100333080020801fe7023624809a,
  0x8001991075b08060080247f001e3080200800c83007b7080840809127000db880420803f3d033e8480f624d61800040800de70438908092080080f04ea6c8022080cc430062b8801e08559c0032084afb9000058802811548800020800a9700cea48084176d64000c56bc6c003a080038b104b808044080050b01ba5880120801c2b00212c805472df04002ac04a7800a80803235012f58844808039cd033228800610ef6c000808001fd08002ab01068500b2082d0590000788008149968021408000710819c081a608044a1000c1480123110f0000a478c2c00360803dab00a6b08026673f34000608007db00443880a20800d8b0282bc806c01d0b4000c6bb99400160801d5d06a4b8805a054624001a083959b0002f080340800d3d001ba8804414044000040801a7d001ae8800669930c00840e94e4002a080f3af00189080560800be1008bac831c080061f1d8fa4804e6e83b000bc,
  0x214a8000a032424006608063eb000f18802a08000d308002f9012ce50030080141b00c054800608022250f88f88066369174005c080565f00029c82265c13d8028a0a255c004c0800bdd00867c801e08000c51a940080600800e8f04a940803211c8ac002808007cd026d9c8062080307d020458807e026dbc000c05ea24000c0df2c4001008074a7001974803c0801b6500294c8066080002b0800071052e190002c164e4001c046c44001e08007c920b5c080aa0800b5d0037b4809a03f91800740801e2f05627080180804d290003a08088080016f080025f0b17b1002c0801e0b002b8880d039aea800021c7d74006c08016450034f48030080044f00c92c800408002410081fc80060f6e28005a12a9bc003044dc3c002c6eef040052028008012005a40804ec08002f508d2a080506000002982ee2c06c0f16a8006408314770001e080485ca630002a080046905cb7480c6,
  0x1a34c800d608077c500513c805008023530187b48052081f901000078802a080166f0029dc801a08020e70025f0801808004cd3c2840808a0609dc002a080035501a0a8810c08000bf536c4082c40805a130003d88126080033d00bc9480420818dcf0009188042152d0c002c0801d5d04b79c804604f68000745458e8001829de1800d802b5f800a82eccd802e216f6ac0070080510d0003cc8056a2b518000c1a3b000018027eb0001008156d7000690809e03c2a4004008002e700e70c801208022bd0224708018080b4e50067e08038080364f0087508058080002f07728080f20806ff501426c81f208028ed0023a8800a01b72c0110096a1a9000014818a4b1f50000603906c00800245bc00107547c4008a0821d0f00075080321a105c00ca08e36d100004882663d2e5400ea12cb48002408011ef0075b08054663e18002803e1180080,
  0x80044501b3c0806008001d303b400801a14a934004686f04000ea0800aa9c9ac148018086d35b0000cc8020d5959c0006080009d07c1f080760825bd300080480320803e77004160800466ca0800c8080022d147038804c08010c101dcd082000800b290318d0858003f3f0006e0871a0b00004480042d5724008008303dd00062c801e0800e21003430800c0800edb003e78801c08002c50a140080180804061040110801a08091f300049c8030080671901840480168470b0001499cc58007005623800a205a3e4004a080141b0017b08064405b580084080004f08000fb089b210018081de4b00039080360800cb9004374803204ee2000248561d800120820309000e3c80060232880024adc0e0002403e6480040205d880216080055700342c80f2080bd5f002e1882bc08016450087f082a20800eb701da04805808018491381448012246378003608040f70076ec80140324f4001e,
  0x8003a9006138800204c0cc001c7f3a04007e080011b020bb0800e0803379001f9c804c08000c74a9904805a0200b800bc08010a30b023081740b0b7170000088064087060001202e01400260803aa5000af0801eb41b1c0016738588007808008bd01efa8800208028bd00257c80c408098e3004614800c37101c006208004e1005230801c1e4c0800600808957002358803c0879b770000c08008059630008e0800fd9004824808a02610004d0c5c0e0004214b14400044010ac0116080015b00b5d88016080004308007e1046cd5003c67b624005a08016f700add08018080018d0091e0801e0804b49001a948018080187f002754804e1e55c80084452f70003008006472dc5d08242080103f01874c80160800a9929d600805008218570006e0807208a97c001008033eb00083480680801a2f06e504801808007cd2e48548034147d8c00aa1800007813620806c386b880004,
  0x80213500288c8054080076d0b5b54801a0800923063880803abffb2c01ee08001c908002f501643100160803a2b0097ec800e0801b250010d880281963080006080645d0005c4814a111c18024c0808e7f0020a0818c0801ab10cb2f882e4654b80002a0486d4000a1978c800080aa3d9f000008801008005d5003dc8804e1b11ac0012080103f4693f880140c8f000046080800f0014dc800e0804f25000478801e08002a101334c80122df09800780e60680006086237b00025c801e91b5c0007208fff4700004c828208c144b000088804c0800137080079f012fc100d408003374cc5f880ba0803ae1001424802805c43c04887455ac00484a4764002a0c3d60004801f910000a88518c00aa080004f08000c116095900180819d590017c8804608000b5049c5c802008002dd21436480121066d800422c00a4005e35ff2800aed1655c00128618e8000c080a900024,
  0x8d88740012080036d054cc0800228eb24004c082a84d00012c81b608001a34cdef884c8080020908002390364f9010208002cf006fcc801e080283100b4788066176ba400260800fb50311508012080368b002bc4806a0800aa90104e880140800d3f017830800628b98c003a080014b74bf5080b04009f0005408008270b3c788022080271700444c80440832d9700033480300800de702b1b4802a08011ab015248800c13e4f000524e381c001e0800035080028707f3b1016408149b7000fc8834208920b100001c802e307c08006e080857b00150480360807faf0001c0845c12c11800be080179f004ac4803609d7a0003c080090700b4a8800e6c03440016072060002001dde0002a080949f008b3480461d70c0001e080a37300e81480300800313007a7c80080833240046080283d000618800808003597656e8800a08032f30004d480140800a8bd926ec800a08000c11099f8803c0bdc3000180802b9901a8808012,
  0xd6224400660213280028081779d0000a8800e05c944000604ca200022128c94000208006fd13d878805ab737ac00302d67e40004152d6c002458796400021fcf700058080581501080080a4122008008a08073c100d12480040819cc3000a2c80c2729b18001008039a100088880ba080d979003da480300800233080037300c4d5004a080025f33c8b0800659c50c002208042f101b9c0802a08039dd0017c482060d9060003c081199b0000f885160803f5f003f74824a0801da700bb08801e05de1c000803bcd4004c0823c6b0000e4806c06b034003e103db0003a0800e3b0022bc80300800337070f4480080800e75020a5c800c131d5c001e08034690471f880940800139014c10803c080033b2663b8802ab35164005c1792e401000804de1012834807208158e10004c88050080015d05171880100f4db80020062408000a6a002c0018,
  0x1986c00021537b8000a04e0fc011608000431af2b880040801d7d001d40800608033a3002604802408001af013a6480240801d230f7bfc804a02105000820870a5f00008481ee0213500016078564000e141898001c080060d0051f08062027394000a500b68001e05085c007208019b5007b18801a08002b3029324801c423084002a020c880020080c17b001858804e080075701976c8106080884300027082c4080037300c0a880d409aced30000208178080071f0756f080e6080357d00641c802203fae000500259c000a61f5294003c0800907007a64801a08002cf0068a88006088095900010480160827dab000c908014034f48009408013f92c4fc0805a080121f14b2fc8086080009d07a9008012024fc40012080134f009718800c0b31e0000c0f117800a6080099b27c4148068080358d0016cc80ee02cfd007261c62e4002001eff40030,
  0x80056500704483ce08004c7316778802801a5c8007408e7b0000cb6b6a800066fa67c0022080025f006d68806e07aeb401545c3844011a32f6d00104058f2800d6059a3c00fe081196b000b00801c100003b17266880080a25ee100000880060809257004a84803c0800d2b76292c8094080026b200ebc8066080008b01f740802408034bb001e7880122874fc00aa081032b000880801806d91000a808006a1002300807008003d7a00da0805a026394018250ea18012c18d87003ae080586d001f7c80644e708c0030,
]

theorem S0 : RSFrame.seg 52065044000000 52065044997334 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010514100010454550045114455044514105504115514555545554555555155545455555505545545105555555555555555545555155545455545545545151555555144155515445155555555545554555155155554555155155505555145515545555555555555555505115455551555545515155545155555515554555555555554555555555555555555555554515545555555555545155555555555555555555555555155555555555545545545555555555555555555555555545555555555554555555515555555545555555555155545555554555555555555555545554555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065043991808 0x0 D0 7626 = true := by decide +kernel

theorem F : RSFrame.finOK 52065044000000 52065045000000 52065044997334 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010514100010454550045114455044514105504115514555545554555555155545455555505545545105555555555555555545555155545455545545545151555555144155515445155555555545554555155155554555155155505555145515545555555555555555505115455551555545515155545155555515554555555555554555555555555555555555554515545555555555545155555555555555555555555555155555555555545545545555555555555555555555555545555555555554555555515555555545555555555155545555554555555555555555545554555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065044 * 1000000 ≤ n → n < 52065045 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065044000000 52065043991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065044 <= b) (hhi : b < 52065045) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065044 52065045 RSData.cov b hb hlo hhi
