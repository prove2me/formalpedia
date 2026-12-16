-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065036
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:16:34.012575+00:00
-- url     : https://prove2.me/submissions/77a7b2be-1d33-43bf-b96b-a40cc89858d2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065036. Every even n in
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
  0x800f0d001458801e8e2e64001a1212580066080008b13004c800a66316800620c8734001e0801d9500158880782d9ab8006a080021d16dff4801a089ec1d00005080281e744000260800161080036d02d0bd00040a6bfc0006023b20000e081063100379480300804fb7000974803089a25c000c0df73c001808004551d1fec80f609bc3000a008062dd000ff0873a08061c90010f4801e0cf260003a0808ba300072c8086249b6000ac1bc5b8006cd4df9000120800b03174b348018080050305fcdc80320801981006818800a083c1e10003e4803808002a100d304800c089006d00001c804c0804f49000324800601c488004e0b6124000c0359ac006208026c90164c0801008a7e0003608066470202bc8024082da430005ac802a08004e11fcbd880200800eb9003578805208003d10045e4806e58f388004e06599c004e080002b53c1e08036042d84161e,
  0x9ed0000fc05ef38009e0be09c001016431c000e0801529075c70802e17448c00380803f910107fc8070035d3c04a60816a330023d8830c019d8000ba04ad04002e02e830005a09e94c001a0801247069f2880945342a000380800509008870801c080a105006558806e0805f33000cc4801003cf9c003c08006cd078f54800e4fc61800420800a1f012be480060802a6d002ba880108fc20800180a5588003808000710a43088070080119b002a78800c08101ab001ce08036bd2cc4004808002cf080091d00641500480815c13000bdc80f8080351700a12c800c14bc3c002e08001a304ed50805a0831f87000084802416d0f4001293dbf0008a0801c130078b4805c162b0c007608000bf080032b014d4903de080232706075c833e06bda000180800ae50050b0804008007731d0730806008010390b6cd080180801727000a80800c0800c770019c8801e08003fd003ffc802a,
  0x1e826c006014a80c00180800dd506d5d480b2080048b00efe880b4080006d044a9081c401f588016e019b7c028c4b543c00424a4ff0001e08affe500006c80480802d710004ec804a0823e2d0002f0801801b200000a0800a8b01140c803227d01800420803bd700aa84802e08004a9d075c880bc080575f022f70804808011d71bbde080284e5610001e70f47c0072080046316347080ae08018c10087e480141f3c1c00720891e37000038803a08000534b8fac82d20800bdd011e10806408006b90051a880a8145cf800f0080010f02a0a884800802947068478807a0800a67009ba4803a0800199010710801a080a41d003544801843b85c000622a620001e081534d0000d48024080189d1df014803a65f268000c08015c1057930801408018d1005308806c080e35f0004d0802a0807de90017bc807e100001308000494f3a81003408083210140b880142a5ff000c60461cc0018080015b33fe2c809a,
  0x80cbe90003a08196080017b8e9a04815e29e02800343bd63000603fa29000d808002f900a9e0807e48eb4400f80802a5f00484c813805e1b4020808003a176956c80200763b40048500aac003a0800827b1c1b0800608007f700eb2c8024083c6df000054804208009fd002058803c080074b0ab72080c60802b27039c84800e09b1e8008e0305040014080006b02732c80760801acf02d6a8807e0801b2f004224811c08010a500a8f48012080060d2012f080dc08064930008e8803608015bb00c21c8056080259302152087004d7660000803da90003408011a7000f4880083aae58002a0803367006b5c800c081aebd000124807c0d581c00063c2e9800146746800010080007108001e7169c2100200892a001841522c8011c080cb170005208036332b3c000a0824c3b000ba080381f7c90004002bd1000066112a40008080ec29005bdc800a17cc40007a,
  0x18cb34004852e4440134080059505bdcc82ee08010870077788028080917b001578801a080f3190060bc80040838c33000114804402687c022805cd5c004201b680000a080009501c6a48018d5612c001208011a1027df88086455804009a7d4a68000e94d5ac001601d4f000180801d7b001ce080ba08060370027cc8050033274011e02fdf000c0701a300384bfacd8018201d554005aadced0002a04f45c000406597c0012080026b00723080120800511004b3c805c0870b230000f48012080741b00c350802840650000540800b65a951f8806214105c0010c0831c038a08d7689000060801a0904563000014809a100002fbda2788078080207d02d10880140892c77000020800608002e7b64b44800c080f7bd000d04802842ba540002080c38300050880909d5db8007208016190ffbb480240802c4101c2bc8192080040f017f4880cc,
  0x28371400160dd7d80038033a8800240803dc90180808012080006d89dddc80100b25540066082b4a70002d081080801f990c21608012162cb4000c080010d03bf648054099887b000024800c10809c000e277768007c3b27d000201cb97000c01271b001d408d859300002880a20816033001e44846218226000a8083686b00007080e208a83b5000024802a080030108003fd006e29004e16e8ac0006080110b00a4d080860802b3103ad5c8024080085f010b04801e080963100e44080040800aab0051a880720800b030033fc803287f5b0001608021f50287648030bd4194009e064a780172080733d00684c800c028f440258019e840002080675b00597880a0081e84b0001088014092ec2100001080061ff34c00640804bb5006f5480ae08324a700006080740800a3d2a4108804e0801c3d140504807e0800425006fa0815408000c708000df34e31900e607d0a4004e083fe6b000070800a,
  0x801e3d0027dc8030080148d0aaa2c804e08223bd0001b8801c0800e2735ac30803c08017cb01744880245c59b0000e0f0074000a45318000380b34b00022bfe134000e08093430081d0802a113cd400240804c67009664801c083332b00005480680219740078080ae13000214804208001197aacb880540809931004bd080ca0800071080010107b3e502300801ff3002cd48748080662901527c804808043e100ba5480140c3604002a0801951002720805a29905c000a7b0618002a14f91c006c080063d032de480020804f490006f8801c08001bb08003b9032bb1004876d5200006027ccc00080801069001714805e3751c8008c800e10005a0800199015fac803a0800067035b388018080044901183880126b8c5c002408032cb02dbdc80560859f890001c0801808001a30180d080900801df5000850800c0800dab0d65e881c0098e9802280800bcb0dc548820c1492d001a808019a90070e0809e,
  0x9179800280800e876f0eb8805639aa4400660800373009ac080709664200042081e69700198c8080463f64001e0800c0b03a8a08018189970002a080d7cb00013c8132d7331800fc04cac000120802ccf019bf4803a08002f900754880de04b3fc02a60800d2b04d8e08218080da05004bb0809a519cb401bc0800a1f005cac803c3a7034009c080006502e26c805008014d5003644808e08051c1038ce8800c080003d158ac080020800595546b8480361f15f0000c08594130000c880a2076154003a178e0000b6678544004e032ca8001e080626501a55480460802c57008f70801e0800a8b39e43c8008085dbe100002c802a0f8390000c1639a8007808001a5080031d0189b903ac2156d000a2080062b0ab38480060804297000960801415641800123edfec00343c5244055e01e990006cb1f10800060867fab00018c802a083c34f000078804a,
  0x8915010000d080520931dbf00003c800217948801183344b800302b7a78000c080021d0172e0803008000e3080014b018d8100080cb0b0007008003e5004bf0805a0201fc0066080028303597080f80802f410056e0804802b550001e0802d1f0038e480120ec590016608007cd069b4c822a098a48d00001082f40b0b96500000880f60584ec0100022b3c00080b97bb50000048034080326b0004ec8018089c1c0086065c68000c080793900073080ee08041e704083c8042080615b008cd0803c080121f0029288012176d0c001408013d9201c048048179024012a08017bf004b4881340800abd037000807c210378005408000bf02ee60832a0801d870a19f4805609676000820c974400ae21e700002401e5e800084ae768008e0803a1502d69c80080f48f4004e1e9a6000c02124e0008a3ba7cc013603be20002a080048b0150fc8002,
  0xf1b28003c0803445011b90809a0dd58c001a98fcc8007623e3ec0092080038b0ca0b8811a08008f902829484621af62000960658040024084096f0000ec802e03e0100012042abc000c08016c3000b648044171b0c004c080205103c44480360800251253ea8800c080081500633080aa0801a870a3cf4809a40b46800660829ec001e08008ef001c20804408170ff0022a8807808025ab000958819603c51c00300825c13000204806202b598005409881000b203ec64006608147bf000180803008091ed00eb208030080001708001611f20c100b410000136ebab88140080009d080070901b969008a0805ca7001ab48024080159701a24c83b408c3d7300001c8070080549d00b814801a0c53000028080001f0800377185f11001e08152470029f480487e3cb4006608033cb004578804e08012370044dc80140800dd5002114807810af14000c0821c6d00007c813608003f1050a6080ae08002b303bb5c80aa,
  0x8001c1080051b008b8d00740808bd50001ac801062cb2c018608005db039dc8802c0440b0004008aa2c9000030802c08008ef06db08800608004e100dcf4800c08158ed0028b4801608004ff01861880bc0800a75bd3490813608401dd00003c800c080065300483c816e7d7c900126cdc44c03da080e40b007550805a0806695006fdc8018080eb0900040c8006080250700068080400800f43081f00806c080010108002c50b84e9003e0806bdb0014ec80fa267af8013208008bd027fe4801a5958a0009052be0000060804969000554807601fdb80014080013d0435a0804c0800259a0f098802c080064702183080e804c7a000141b74c800a6b5db8c00bc0803ec5000f5c82a4080be8b00761480060800047099a20814ac484d401bc33c92400600803d03000834800e080038f08005bf00ae590006a2fea4000c1fc2bc00be06d1880002115ff40058b6825400f808000832fbf348030080049d0079fc8006,
  0x5a5ac000c7f1a840044043c9401e004e6d4036c080110b00347c803a08023e311d9a8803c080135d002340804e0815a91000384801208001fd08003d701f80100b403e47800aa3011740006080033b00f698801c080642700b70080060968e2d00000c803c0806fd701aebc805429d414001e080064900c6a880080580e80028080024b01b2888086080373f0185cc801e3608f0005e080360703e3ac80184c1f4c001e2229d8002a08034c9078bac803c45c06c00ec230e4c0034023f04012e080020b080038b00f02101180800e17004ef080320800dff2444bc8010080081522e96c80c60800065080008b0382e100b008025010bdac08108ac5ef003d6c54cfc00200809413000454801c25740c0012080625101a448804a080323500c87481420f7050003082d4f00032019774004282617800ac08002410a50f08066080696b00024c810a08004cf5e3c30808403d3d80076,
  0x80292107e8a4802e01ace8019e94416c005608000072bc000803c08000ef08001df028e3900e807e8b8001a0861ad700004480041ac6dc001a08cfdbb0000688024021100001212962c004c08010c12ebbdc800c08000a717d23480440800e210433c4813208002f9007cc0806438959800620816ab10003ec80600818fdf00029c81440466fc00c608045d90030208046080574d02fae4801208000c509d65081581adf8002e6896334003c08000ad0f82bc808a080011917c2c8807e08b5037000054801408004494f483480061c9d3800284484b80024082d57b0005a0804409f2f80028c520f8001e01ab740018c18bac001a37350801360820a55000a74801e080010f00e1c080206982000052085ee410000cc80b001f9cc013c07bc6c0030053f9400324d464000e8088d3430000308170080472902c8f0815c142dc8001c08027190b44e0801e,
  0x80574700d128800e0800ab53e011c802e9fb3a0001e0800ffb00a284804e0801b310127988012097d4c00800531f40178080002f08002f9139885004208005651216508048080075184c720801222158c003014b4f4000208038c505dbd8803608036bb00c13c804c0801f1b007224801e26a13800260800be9002f5c80c00216c402ee08019a90117b081367abdf40008080d9a900021480462b4b68005a196f8c0018080292305dcfc8062080052f5c0a80840808020ed03f550802e080075501698c80a415bc0c007e4871b0001e02da4c005a07dce0005208003e5aa9c7c803e08000610434c0800a7756d4005a080455501ed68809c10000df355740805a2d7b9c0024080024b08ecbc802c080012508002e7014a2d0018080122906e11c80940afd34017a080094f2d95a080e60d3d44011e08002c51cebb8814408003b9137eb0820a0525e400321d9908006c0807e2b0001c0807e,
  0x8002d7131e3882be02550c01200f6cfc0018080a00d00509481641cefbc00180e0f8c006a0806817017340803e01c41400240801ab9065a34800c08015cd00bfa48018081636100182c803c15f17c0030081437b001afc8066080094300961080b27beb2c018c08036f70008dc82e408012cd000ebc8016080154301f0e08018080064903d2f080087df7a0000ab7705c005c04b764008803d3ec00020806c55001580801e99cee4004804eeb400780805a110017a480580262a400f227dbb00184080073709feb880623b3b34001ecaccb80018158278004c08110690001e0803008075b9006300805c081f2f5000488813e080092b001c548048080305901205c8078d5bf740642865e2800280808bdb005dd8801491f270000a028134008a080009d059358805a08002ab01a3c4800c3ebfa40044051d24000a0802735000b408054,
  0x80594d0009208052081cf9f00018c80560800f67025210806408018b9025c38800e12034400a6080038b00b5e0800e5150d400100800b9b011e2c800e39359800040801c270057c0817c08000893960f880a2c91fe404500896b4d0000748078080128f045f94804608000c756c8c880244cd6a0000cc50f280038cc2768006a0a5887d00000c8056040df8022ec01ea4002e080033501f92080180803c430192908066100013d3a587c809e401d58002e01f80c0006024cc0002004f1800042080136900dedc8052080011b080074f0151f9005408000b3021e108036256ecc004808059e900a5b4800e08077050003b88022086064002408080ad000ad4806e087f2a30000b0801e0704b4001c080033d00acec800c01b65400c66e3238006c0801df5000b4081bc0819dc9000228816808024050258d880087bc05800dc0805a9d01335080de91e06c000e080062b021ed88070,
  0xa9bfd00096080155f00308c80600800347004c04800a38a630000e08001b728f8a48022080051b051ab080b004d1d0005808001251c6f20801a3edd4c00a0080daf500504c80060800fa11e34e0809608001fd080033d00af2d000e0800fbb0016b883b2082743d0000fc80500800aa9001b5c80a0080c85300627c80240804b13000fb4813a3bb9e80072081816d0000ec80a24570900102052f24001047871c001410742c004608003fb00cb28805401dfd001e20801a1102ffbc800c0801e25012b44804e0801fa5001e28802208002e710e5f48012089d95b000030803c081880b0003a8803c08085e1011e208030080001f306d8080fc153c4800a208002c50400bc806210cd8001d4327c880336080a5dd007cb4802e08067bd0132308084080220f00acf88080080008b025b88800408012cd09de0080024362ac004c08001eb010af4803c059c7c00de0800b5121009080960578f400025d6e000030,
  0x8003df8ca7bc8062035d0803c4764b5000669c504c00721bbe20003e63f2cc001e08035d50007a8801e1709e40016080001f08000590ecac10050021e200190080118d261a808168080ae4d0004508056080e2af0001ac80060818b1d00108880ea24689c004608014bd0233b8802c03f94000120803ebf01a5f4803601a5f0007e08001d300968c800c087b3c003407608c001408060df0004fc8088080028d02c6648020229694009401f0a400140800053080041b08229500280800a7f4f4c64804403680c002881ef7c004a0802573002390811808010870e058081ce2de5a400ce080991f0104c88054080c917001ee0800408e6287000018827807875801420316ec001a0800ddb004990806604ff4c000402700c0030080011576bb948024097fb7f00000c807a2a6980002203098400360817015000f308096c63d5c00ce224c38003c,
  0x45ed9c011608008050900108162456d54001008001a303843c80660808f710004808008080102b0043d08048080015d0b6de0802808014e70026108066c6198c00180802fa507aa84801802e4f4004806b49c00360801e2507b3d88164080329f00cd6085d60996bc006008004eb01af7480d83743e4000a7fe27000207be9b0002e01a334002a080008903a980800c09235d70000488042080c55f00116480b6029158009a08005d10c3e9480bc08a08050000448028022b0c00241000065287d0c801e08036ad0094f880608b642800300809739009ac880260800083034abc80c003851c003a08015bb01beb8803c79d6a0005008004fd002f80802a05e59400b40933dab0000348082080040f080049d00ccc10002306674004668af30003c08293c3000228806e14d4dc018602ccf000040e500800c0080d4e7000438814c08006f100b5f0803a08008db26091c80f0,
  0xd86198001808003b3080065500436900120800287227604805c09169c00580800dcd5de8bc803c08002ef04c1c480f0080285b0014f48038100001f24dfac800c08006fd02948c80704957d401e21f43380012317a64001208001eb628f9080780319c0016008000173f1f80811055736002260d4b7401d6048d8800645bbf60001408028c1006f88803c08000a3053600802806e010000e0811ea300016c8070a70454003c165c9c00b6095a4390000108024212f180036818374006408054e900239480060800761023808800c7d2ad0001e08a12f900003c804e080018d0e746880d2080083f014844802a0800b23008ca0820006f32002040823e2700117880180802abb033958822e03058402be8e95100010033f30001e0800823015ce4802a080b1f5000960800c080023308003710257e9000c3805b000140803a030004e8802e6d52f4000e08003131b0650803a,
  0x727920001208697810000fc806008021f5007f5c80020801e2f05d0988054028fd000460800251238a94805602735801f608003b3005cdc80020930c800900fa6e802b6080016fc1334480d4db8c8c0012158ef000421f673c006acb73a80012088f7fb000054801205a4b000020814a47000764803c0801d4b04cd54802a08012733e4fa0801087f00001c41ba35800b408004a3340cf080d817eca000ca0f918c002a0801a171a6e0880060b718c000c0801541006e64802008071e100020c802e0800eb70020888006087f8400600800059a7b58480181f47b40014118aec00dc460be4002c02b6340126080041b003b488070afe888002c080001f48400080fa0803e33036b1c8588080661d006d2c8038080f1af000244801831c834006a080003b080004307d3e900080bf2580054084c97f000070801c0800641412698804408011ab0858b080ac,
  0x81b65500184880de080018d3f75e480c608012970b7ff0805096e410003068d0d0000c15f538000c08008214d9a208006b01d64003608014d500aaa881080800751004e8880ca03c4740162080092300cf0080c6081b4ff000264804408010f1001144801808001190158148054203f24010008008830334d48182080059532b450802a080010f16d314806c0800c9500e1dc81180691a4001403730c00ac08002bd21eed4807e050ce8008c0808687003260815408000ad080011502ac790048073b18000e08000fb08002e300e2fd0078ba45040012080a22300662880100808047000678803608000e9080011905aded002608039af000e60806608030cb0052cc8064089017f0000848024046e0c004a2486b001fe080c82900340c82c2134010021208101ab004f04803c08fe3c0034070224005c0e80240006080059f056618804c08001eb068f708008084d045000080801c0b0478002a080204d0b0ae4802a,
  0x8024dd002cb0805808016130025208024080f7810024d8801a080685d000ba4801c199bcc004827324c002c268bac002e081967b002328800e3107ec00100807e2b00a44c800213a00800600801e7104e6e8800c0800233016a30805a02de2400fc080188f003a7c80fc6706fc01e4080b04b0063e482ae7603d80012080019109e45c803421c7a40072025248003e0c8a8c0040a9401c003050dbac002a083c41b00004880d258f914000e6ceae8002a078a3c00180800bf5009f9480420800f5b0024e0804e08006a104c2ec807ec11d28005e026fc4001a0800f31013958807c0a4ca00126080010d19491c8014080179b20a674802e02cc70012c6077880036080078b004ecc802008aa0400605242fc003c70cd6c0052080003504305084560c633c00440445fc00042150c4000e08061e100aaf88040,
  0x5b0a4001201bbb800144e6230002a08030e50080fc80040817a0b0002ac801a080135d147da08012081e1bb00014c8018080108707d6ec802808007d3ca69ec800c01fb540078096312300000c805070d414002e0812a5b0002588026080082115a42c832a087f9806cc0801bc50f788080160800b2d0141cc800208007ed001eb0801008048070030908056113fd4001c2bdae4001223a708000c08000f10db630804e0800aa90950c4800208008bd002c30800c080277f000b488012273bbc005808017cb0474b480120217e0001e091ceeb000024805a8a4d700018080014b030e40800609581400140802e8500212c80520805ddd003d68805008003710417f880284b83b8011641433405020800a630045d88360302bc8001208009350033248074023ad4002808151c002408468470001ec80180800d2b19c14c801e08024bb0a4868803808033b9002de88078083c3530000888024,
  0x80014b06c39c8030080199906596480200393d4003401eaa401f408da6c031008394ed0000e480d402ab0c0022080006d3b2e1880080cacb8001c08000b30375f0804808000e9011700801e08000ef02424c801e080152900c7c88012080214f026bec803e080254b0034d8805808019b10632b880780623b8001808027550031688032748f7c0028020a840144088d0410000e480360804291001410806e08042cb030ecc8006041788003409d260001e01ef3c00de081001b0037f88012080006708000bf05e43500a451c56c001e08029e3006280801e080249b000e5c80420801f9d1570c080a80800133a4eff0800c08006830219088034080175d00099080b004c3300052180000dc20c048032058b38001e09081df000014801203f178007845ff98000ad039bc028a1b9a300160080383504065081980a6aa002c01527e0006a081e33500024c800208043690015688046,
  0x809a4b0002008016587664002408216050004ec80e40983fe300000c800c1de32c01700803517088d848174029aa40322080a4c5004260806c06baa80110080a729005ae88094100001f080002b8ef0814048080ddbf001890800808001cf08ba60801e7a024c00d00a280400740801b6500f78480880800277006a2c808c08023030011e4805801e9e4001ec5854800320801997073bdc807801aa64002408125a10009948010049ee4000c080150b12ba6c80322f1fb00006080050b008054804005ae3400921aaaa00036ccc26c002408007ed0028ac80160cfe4000480816439000150806eba3764017e022cf8019a080201d0024ec801808035bf00342480b40cc2ec000c1f09b4009a243840001e08003cb006bf480ae080109d0020b880789afc38016a14cf6c02160803ffd004328803608039a102284c801e0801ef71382f08052082c8c70000b4800c,
  0x3a78800300804dcf0006788020080038f009928803c2683d000400ad1f0000205af8c002a0805117000e18807808009ad019328804c01a0d0002029db50005e080230b016ee4807e08001cd2ae298807abfc13403580805d4100036c8024080146f00237c800e08175eb0002908028080003d03b760807408001f308006ad00fae900120802f09002f9c8094080298f06ec94804a173ac800460800a750087248054325c74002c157d24008a02d6b800125a560c0142080c55100285080f2b68144012a080006d08001c1044b39005408004a904fd10806e74521400d20803d3f0020f080460809e2d000e34806e09ccb5f00000880220ca944000c08004ff020b5c802a195af8018e3832cc0162080577d0006e8803c08000a708000c7586001001208029830030f4804e0d64c00172080202712e1fc8048080007f16fcbc80140cd5d40030082b0490007e4802a0cf290003408000e903fdc88044,
  0x806869000f3480120c5d7000060801091000e44803408016f7001e3c8096080102500b4f080d20808621001b6c80781708a400021874380052064c5c0006080521b022218801208001bb02a57c80500804fa9002f8481120804ded000300800208000df22e62c803a080121d00c97880e408111e50003c080aa0800167020d1482ce04fef000202750b000720618440024068b3c0072080019106868082380800f5b0f5f70801a080585b0010c48016080006d022830802c08008cb004d388064080023902c6d0802c08070cf000ae8805a2b77a4002a3e4130001c1743d80048488a78000256030c004c08261df000a448018ae44c4006c06acd4007208000e308002d70239a10164081a7af00020880a2133aa40030080088300aa8c8030081c9ab00019480464bd128006e196b0400d608021410fd50080de17060400300bce1403f201af00008a2e700c0022,
  0x8000ad01518080900804135011a6080126b688c007e0800d2d745740801401e51800180883e390000b880240805ed9018b20803c66c00800b808024dd021bb88122080e8e500014c809ccf120404602d3f2400180800aa90014c480500800a61002114800c08040a300449c8010080783d0005648008080139f05b754801e0805c510009e880641381e0002c17cf68005808016eb0191b8806626cd5400a80804e0501f46480360876bb300003080ae0800347080035500aa0500381408f401f208046cf00112080fa08008710462cc80141682d400a20803341000a408004c81cd800140808ac1000b30807c6b1b58000608097b100b1cc80560800a57009b60807c08001df0881b8807408006c52ec9008010387660001e0800a6f001734808a0aeff000205eec5001f805c06002c40946e6300003882a641f3fc000a08009050063d8801e080023902e4dc802c080107b106b4c80400801df9000a2c8038,
  0xcc2b80080234d78019c08001511cdc7081340800f5b0276f8862863d42800621565a4002e1bfe58000e709ed40010081178b0000e4801808026cb00078c802a0800bfb0bca188006162a74000e09489f70000108042080cb8700017c800c080319f031b7c808e09dba3f000018800e0800251266854800a02f6b800067c1e5c0042081759100241881b808005db01dc18800a0323340008a49b640082a8dc8000c005190000680eedf00054bb4468002eb39ae40014161fcc001008001f70304bc800e036b380058180918001e36ba84003806d4ec000c546f14001e08743b7000028804e60cb3c02a0266fec017e6b04c001fa0801fff009f1c802210aa7800f6435984003608c7e8b000030800222bd0400300800455081aac80480800e7510b7f4805e08000e3043e00809c080002f2c8c688024,
  0xfafdc00580800bdd0028bc801e084690700048080aea588d400800800a990ad3cc80a00c5db402b40adec4003028d494003a08010c9024438815604eb4c01040800c83001aa4803030d1240082080092300459080aa111c2c002e0337e000184e13b0002c08011a7005d2880341a68b001080812c490019208038365c30001202078c007e4c2970000a7087a4003e080149f0080c082b6080478904427480120801c81003150802abad4dc001e07c260009602a9840054084b87b00039c8020402b6c0274080095f0b0d3c80980801e710147948046130218011641d784006004f5dc000408005170593ac80568e07680054051620002408004a9003b18801c084d9510000608006080119b00243c800208017630da6b0806408004070073c8803608378830002348060080034700b43c8018080099b1d1174806e05303000c4,
  0x86062300003480342c13cc001a080107b0277b8801c0800ce50b5ad08084069f78001e080014b01a9dc802c08038ff03290c804616e6480036080a58500113480600842ceb00045c81a00800493004c5481fc081819700009c801e08116f5001008800c080025f00b8b0801440c568000c145330003a08031610040ec8036080bd1d000150806e80f7c4004c08016cf000d5c802c0c1d8400600d9e04000c08621c002e1dfc7000cc0839c890000a8804214a75c01ee16c50802d60805347000a4c80160b45a0006e1bcb8c007c080158f3079bc8038081714d000adc8046917850009009291002301a1c7001000800bb72a34b080c60a4e14900000c800c082405f0000b4801e0801cb70fc030803e055204000c08128bf0015ac8018051d3c000468afb400f645b3580024080004f080006b096ed10128080095f102520802808010fd0011d0802652db6c000c,
  0x580300010080038b005550800208030790005d48024084fe2b0001948040080051b322cbc80605bc31400420895cb7000060801e50b704000e0800eef079d488028675468007e496b84001a080062b0b2318801c1001bef002c7080020803d7302f7c480a84e3b2402be08006cd114b80804808017f500f950801e019b8c00a052458c0006080048b0352f880a4c31a2000600d16e0040c0808821001c08802408002e7031b00800808012fd005950802208022091305848024080847700a20c802a080015d02b6b0805a01971c00620801f49009a7880ca080138100279c80e6029d380028080894d0052088002082791f0000ec801049c1ac000e5bb158001648b9f4001e080012508001c10858c1001e08038d700069c80180cbacc003808002a104fe94801c0820def000a4480d4099b4d500001c824c0802a730005cc83540b783c00100af71c001285ec00017c08038a70010588162,
  0x8012b300af24803c0e8ccc00580802bf302e1f4812208005e708008510027a1002e080501d000ad4801a13b110002808002b3be7dc08008116a50005a7227ec001c08001610337d4808c081cf15000adc82320927d8028241655c016212948000e627724c00060334e80072453f2c002208002a5358080800804b550000a08001d308002c501a00501c2080024b2e42f8802c1cb2800028b7cdb000120825a4500006c80a808004eb01011c802009159400060800da300473080e8c16920000e143d94008a080044f0e2f10801e0f828400300800517683b848046080017b13c5188012100015d0235bc806608003a10046c8803e08200f900050c80240c10a71000004804c1db94400740801c8d0a774c81840800a6f001bcc8474080065b008ff483205df3d4005208148af00294080023692ec00060716f0000601c9ac00a60802abb0018d88032080003d080006704b7950072,
  0x2dbdc00080810be50008d4801220e3f0008e048bac0186030d680012080357d055194803643edc80006080247900a89c800e080006536553080c002e7b0002e08011810023dc80260802d9d002d9880540805c1d00554080822125740014080a42300b2c481960801319002ec88078055e18014c3cffa0004608000ad0553d480324e2050006c0803a4b001138800a63a10401be08011c3003d2882108e5c6800c619ee5c000a5afca8000c08000a302e9b0801292a9b4000c025c8c007e080055700472880fc08000ef025f80800e36f8a400720800cc70c4a80801809eefe900001080945aac0800d208000df017cdc82f002a28400d881f304004c7b8e2c0074080110500231480160ef65800240800a75777f00807e080451304bffc80560850c470002088046027eac00123822d80006a6f9ec001e0de2a000aa,
  0x35e38002a0c3b040018325374003808845f5000064801c053d6c0072703c6800240a64d000b6027cf4004608909d100007880621ee014009008097c300043480420817e430016f0804008001eb17ebf080304fbe10000c98d498002a080a5e30002348294080de770001ec824209c2f8012408013690b295080120803e81001d04802419989c008408021b30716c4802c02345c0018022fcc0096a49c48000401a0a0008a08074390004ec803c08005fb4d367c80440801381004444803c080260505d6a48034080095500369c805c0802737014344804e080260b00fcf88054cba370001e157d6c00060fea8800700801073001818802a0333b4004e06325800ce08147bf000f7c801808b956d00009480f03b0b4c0076152e8001b808a4801000050857c446368001c08017d5020460800808003fb06c9d080040800139370ba88012,
  0xe15bc006c12314c00420651b000180728c0003001e460001e0257ec003a0a99b001220bcd4c0036081d8cf00020081980800c953830b080be54eebc001808005d5548964802c080061f052a8c80f4080549101496480a871cd8400b608195800a8080034708005c9005c09001c17d66002000800191080037701036101241795c8001edbc564000818a09c00a20809f910088e88046dbf954000c1afe74000e080b31d0047788096081ba390001dc80040b676c0038030d94000a080428301ad30804814f64000200802dd3007480802a1bd18c0088bd7734002c08223cd00007c800a04f5300042080008303492c808c01afa4005a0daa2006d8080d235000170801c0802beb0017e8806e080b1dd0001cc8034904f740014080fe1d0001e4805208de743000018801e0802d07004c8c8006083a8070001e080680b03500004,
  0x812983000198801808006a11406588030087c171000078800c1af34000ec08042050004288010096687f00001880740800a13007b2080044bf3180012984834003c0813a81000114804e0801b7f009f60806205614c009a21d4b8009e02d3ac0034080314b006f248078a9c764002a080091d5a5040815814c090000c9b22880012080179f04c9ac802a080009508000ad184701003408002ef0349988020080580f000868809623ed0c02b20800e5d2293e8804012ac98009c031e30001a9b030c004805ef04017208001a308001fd011a1901c283001c000624f3a8001408002d7337e70800c5fbbf8001203f10c013c08000351d604c80ba08002598ee1f88002966d6400ca2e575000140801a3f01e598803627382c007c03278400ba0a6cb002ca080020b026ab4800c080ce2f000414813208000830800281069d2100140800f59004ee880120bc13910000048024,
  0x8176f3000438802a0ace9c00202cbe8c00400a5421f00000c8014204e0c001808002f908003a90060bd00160800ed1134af080d208007618dea5480c20818ffd0006288064080817f00150081ee085a24024a0803571027cf0809c0803c6b01108880180800a7b002bf8804a0227fc000a080001f0800493219781007408013690264e880be84875400546bd8f402e46521bc00646bf0c4003c08005f30031448056080222b00b3c0800c08001b1080030102109900540dab0000ba586eac00225421d8001e0800ac10027b48012081de210005b8801a080152b0190fc80668b0858003408001cf0800443026281000808adb8b000050803c081553f0001188052021f3c013208012b90088b0821807e8c0003c147d8800e24653fc0032165620003c089ae7d0000c8809a08000bf2b66d4805a08acf330000c080240697f8005008003df373f488264081a54300029081de080065300a794804a28fcc0016c,
  0x1321e40022083988d0002e8803206b054007201ba90006008004438522b0803a029bd40048080bac1003c0c802c08bfd4300007c800c0801d1b03695c8036664730003c081ba870018e881263af66c009608f0fbb00002080ae080122b235c7c801e083f455000328801c0ae8d0001208071ad00651c80c00805633008c64801202edb8001e0fecc400540a5d740032aabd000034079ea80024803c70002c1854c8000401b45000ba0c6d4400302ee2dc015e2970a0031e38999c02d00802e0300d0848258088ff400122db530006a080917b0071dc800e0800101080035f0277c1000408097d30007c8803e080153d000f44801024b9040036080007f080058f035eb1001e041cc4001208310c70007b0800c08000bf1367288036080366b00717c80060d20c00018081d4e9001110800c030a98004417ee10002e0800359019fbc8006,
  0x81c4930016c082860804bb5000bac80b459b86c023a080a11100448880c008013af037578800808005db0029c880a61b516c000808a5da5000044806a08009f703b988801412b7b000220801e2b0026048110912d0c00181e2b4c001e089660001e091754004215062000460221040080027b74004809fcc4005a5e5f50002e89ff94000e029bd8002e035fac0014080114700a564808e08d964900001881be1361ec029808063c5000cb480120800e35041e38804a086265d0001e480040804531000444801408a921900007c810608018d90080e8804803a1b801a608000d337532c8006af1450002208056e7002b74810a0f3cc800fc266f200046310af400020346d0007e52ae0400220806191002a90801e823c74006836f8fc054a0804061008a30803c08009590060d8804e08000e90666fc804475686c000c,
  0x8429ad0003f0801e0808a0b0031bc8096080019908002dd045e8900c2083a2b500018483be080046305fb6880d408a920000a080028302aec4801a080d7a1003d58800427b4f000320800ce3800f24800a0213a800060248f4002408011c300356480ec262604002a2a0178002a081576d00190480288a2b1400a435992400ba021b780012080733d00880c809408013bb002f9480540800cc70dd8bc801a08000c50159508058205560020a080179f1571c48032080438b00abb882f8020058028a0566bc00f40813b490001d480120800683039018803c01b1e0002604b88400580a9872900000c800e0800097055508800a0803ad5000684808a160da0000867a21000280800125013440803e080673100024480c61e2038001e0802bf3003a24801808002410ddd34802e080016716f230805a08000a3357804800e08004816d0ca0801e36ef8c004c0800107080011544cd55003221f3980054,
  0x99e340012892ce0002603151c000c457cfc00540530140006080683f0119688076080df3d00678c8042064e18003802348804725dba0c00200809f4300080c802a133e700096072244022e08051e301191882e20800aed0c1904800a080375d005310801453df5800220800095027b0480020811b81000160807c0267d8001a08001fd2c9edc8040028eb400420800d793cc0908006081825f001c5c8014626bb4000a037fc800f008000b510beb8800e080dd2300022c803608005930f9440807e088556500001c805e080187f01eaf88042080115f009da4806c080006b080011b090145003c049e54004269d710006e08011ef16627c80280802eb700d38c801aa5f2b00058c8e2600020080df690018208094c881b800020801583123c04805a08050000280800b6f007c50804e0806317020de4803c0e124c00480800e210041c4806c08b39a50000548222,
  0x8004e10046e080500805b2b001240802a024e3c0012024148008257e664004883e35c0008081773500075482e80808b0d000b6c80e808009f50260f4805a2189d000120ac5fc00060800977021d20801a07fad40198080094f00329c808a080279500228882d0080023b159fc8806c0950d13000010802403827800400802d1d04f0988054c1fbc000300800859019320801222f0a4002409d6a4000608001e70082c8802a080a8290009cc80f62495e8000c080004308001c907f531006c0804fbb0023888002332b4c00904bc4dc043e5614b80078147d28009008033f101b928802e0800f5900b964837205a1c800c60803517031ac480020faa380028080191b00103880022f7cc400a00277740030081183d002b14800808064930009c4802208001a503879080965852ac001402491c005e5cc9a0003802fc50006401d8c80012,
  0x303b5000d6080045d00597c804e08014e30d99688062080033b09d03c80ba7c091004960801feb00228c83ce100003d93179880be02f8740044080067f02cd94800a0814741000ff0803e064a84000a080032b01d340801e0800f4d02303480246281c4002007024c002a0800ac103e9388006087d8e50000ac80220285a8004e08057d1000d5c8098087a7e300004c80065800002bbe5cec01008115090011a0803808010850212f0801c0808a790021a880029cd4d400b838e4940008080013d080015100d54d004c09b004300000c802008026b3015694800a080204d039558800e9482ec06640800b3f001be4818e08003f50196d8802208391c1000084800811312c005a51f7c0001e3a523c002a082cbcf00007080520800bfb01ce9c800608010a500258080300802b4b0057608002c02254005808002ef016974806e07ea10004c0803e05003b2880060800fa70df5fc803202e4c8007c08000ad030e108018,
  0x8001af465dac8064080010f08001b107982500e008181f700013483300800f530440fc83ea0802ff9000a90805201b72c0012023508004403cc8000160817ae90019bc80240daf6400d808338cf0001d480ba08069e500a5788018080368b0009a8803054f7f8006e1adee400660816121000770801e080e39f000124800408007b50ae5dc803e188ad0002a67fb8c00120818f8000a083f3b9000564802009401c087aa7d030001a0804e670011d480183c1804002404de6400283d2024001a2f47000006080392300baf4801c03f7bc005a081eb15000ee88002080092b105a548066081aa53000688806a16df1c00020800035086ce080460491c4000e08009c70053c8801c938880000602cc1c00200507940034094794000c3e5adc001808001d3031284801e08041ab015618800c0815f79000690800e918c740030297f2c0042,
  0x4263c001806b9640230063a84019e0250100052080032b005fac810408f6b4006008f6265000014802208003b3118ec0807e7a646c000c029e5c005a08ace410000488024c912f00018042000008408003d7006408806c08057c5000ae0810408003e534cdd882c2080ade700075c801a02e7e00004080025f0111a8803e08002e3007ae480180d93fc001c0800ab50028d480388f718400423c6580002e08004459c20ac81860facf802f00803401002128801609159c00f0080e35100027c801a02690800183a2a18001c08127bd0003f080c00ea4b0003208013d907090c804017ced4007e51f5d0001208010030135848002a803280064190740000e080298300899c81d2080009d08001a3028f81003008025cf000ea0802603a19c002208009fd005df080060239c4009e335878001809a598003c53e160008a,
  0x2f50000040804dc90002e8801208011a50e577c80301859dc0002407bd0001c080050b027138800c080116f007260801808aa1d9000090802c05acb8004c08018d7002700804e29a3cc008c080a6ff005fec802e080015105f5b0801e081519700069c805a080002b1cb0008020080fc6d005140801c080260b00ae788024080505301c74080060615e400540942fa500000c806e0803d730154d0804c0800b6f0f45d880320805bc900071c828002063400e6080038f5b371880ea05e21c029807afac006801bca400164e98b8000808015830167c8801615918c000608003c7358fe08066080580d00b454804408011c52801548028b197d400120803a63024078801a459c5c00100f981c00c6080033d656a4880780800e3b0079f8800e08005b3026ca480f6080035b213b0080063e839401da081ce8b0002c081740499a800461d3b5c002608055fd00038080822e42ec0060,
  0xd100d4000c08057890045c4804e3063100042081be7b0000ac805e0bbd700006097f7d300000c809208005cf043760800408000ad08001b1026ec900309473b8000608006797052ac800e046d3000280e430000140801475027cf8805208a9e4700005480380800eb1036614812a08003b906f21080ce0803071001394824c6b9804061e198d000016031614004e977fb800180f4ab80006066204008c2a16cc0034080363b040bb4800e080bfa1000b20802e08007eb0075e4800c1867d4001e08030d700057080240814ccf000108802008013df0e7ce880582446f8000c0802cdb00b9a080540d9e480018080060d02fef8801a080014b080019118fdc5001c0802287002d24800808004e100b66c802a0800377032ea88076d71f5400e602c600013e080160700a5f480a20841765000140815c080279b002818869608008ad2b0414804008003df0f8d9c80240f3e4c000821a24c0042,
  0x137140003c5824b8000c080044f02dd9080300800aa9106e10806a0800449004ddc802c0806db701292c8010ae13140176661748015002fb78012c08178af000260824a08773e100009c826c79d9cc00cc080794b0036948052080cabb0088688072081be150009848006075be8000c238f50006c3f4788003e150064000acc5e0800b608357d30001b480544e1cdc0004080549d006894805a0802d9d01d11880c6080410b007e548002abfb38011a08143210008ec804c081fbfb0013ec805a0800db71e0618800c080001d08a0f0803c07b0d800420800bf54ff80c801a08000ad080026b0295a10004361728001e0803c4f001c74800e3bdc80000c0800cf700dbe88054080429702e24080ac4421b801940800b653598c082c410000950626f8803a1f96a400c008053450021b480d80801855001524809808036ad000dac80ca01fc5002f01c5a30002e0801c7314d9e48008,
  0x1cd04004802b59c001208017c90048a880180c8418005604539400ae08007d3065f8080d242cc94001e6b1260001c26ecf8063e0809f2f005fb48004020cf4001802d624000c08003e50e6d84804e098a00000e20706400240714ac00420800199033788806c08002a13ebc40800a445a7c00440333c4005808291a10005c480024cb2b000461c5e940018089fc400247e363c008c120fac0004080013d3220a48060035b7400300838813000114800c036024003c080014b0800151285a15006e0a564000be0b1c2403320753e004a88a8a9000440814f15000148807008008bd1baf0880146c5480001612d0d4000248bd7000460440dc0012019ce0000808031910014f0800c08424450000b880102591e800cc040bc00098350170002e619914007a,
  0x1ac710001008011a5001050803801baa0001208139f1002d94801078f2640014375a0c00720810bbf00161080e224b7cc028a64c088007e05d7f4002208007bb0bdaf8800e449fd4017ebecc2000da0800bfb008c44801e845c5000ca080033b0e2df480420805111000348804a0bb2ac004c08000b5080025f0546b500020800a1f004648802408259150001608016080151f05015480aa46726000460313440020c04894006ab24100001808040b1006750803e173cb4003c080ba7d000434806a08008c301b468803e0813969000a6c800608057d101808086280e7cf00024080050311e7e880202a60c8000c08005bf1439908082029a3c0006080028dbbc38080369d472402361336e800180800c5f015d7880460847adf0000cc800608002cf009ba0805c082274b0000e880e808001cd007fc8800e0276bc009a07bbb800300803bc30029b8801e,
  0x70cc4004e112450000a1b2004000c08000533d1ea48036036d380062080683b00226480840803af300d8d48396080b9f90010c081d42a9ba803960804faf000a34801001c86c001e0800abd01d8b0803c0800281038da88024080013d010d10801e080018d295be480b4080003d080006707cfed004a6dffa8001008001e701024880260802e1f006704802a0800d0f01da388034080e37700033080061c64c4001e033f48004a021e1400829174f0003c0800d3f1637e880140800a6f0023308106052fa400546749c4009818d59401c2080d5b90004d8810e080145900cfbc80300e7cf400040818fb90011048060080011b010ecc8048034224007808000f1018eac807208f38b10000608140080009708a8608148080366b008130805a8a1a0401ce5c0e800014080008b034958803008053ef004388802a01d31400040800527da44bc802a094ae801023a8384004a,
  0x800acf01cfa4815e04efb801bc06709000840800dd3002a5880fc080143b123af083fc080009d095798807e0805387001f64802e080227f03e64080260800be92532f4801c080170900120c802c080083f001f1c8132070a80001e0eb3ac002805607c005a0802417114cc080543a1388005078f5f80136165f840006080092509fd808012079cbc001e0800e5d71ce20801a08024cd007fdc80360801d41015c808016083440500030c8018615c3c001208004eb18270080060301d400f20807c81001130801c080183b08131882640800043080041903cc31010808030bf009000809cccc5b80396a4be0c01aa0812565000228800808155f30000f8806001aca800100800241006d6880420c99b400780813559000b04804eb96718000205c47c00180b77ac001009888c003e045c58003c38000028245c0c00c0806697008c08801e4f60ac003c0800577008aec8024,
  0x803fdd0006f48028080af7f00065480861baf900094c8c56802580802a6d0750d88048080295d005418803608043bd0046bc80380800fef0033ac80600800fa30745048084080048b00ec3c800c0814a350000d4807e279bb0005a080056500e114805804cadc000c02cb14004e2e03c8002082d9f800180805b0f001168802208004eb003bac817c05bd3c0004081313b0000cc80140807d03007aec803a0815661000168801e0801e4900155480020320f800420c52d1300000480ca061530006833f4c000f008129d90006a080780358d005da0bf55c0074a3a9240046a0cdb800500a4c0f100000880880801d3f003d98806c024b4000a21ee4e40008048f5c002a09f908005e0e5554001e48b220004a08019cf00e4c480280800fd95434d4801a0727d80028080d397000198803201c25c001617d1f80044037760002e,
  0x8048010003648006768928004003046801761223e400f608013c30fef80831e080043f006df4800a0464d0001e0779dc00440807dbd008084805e149eb0019a0818d570005cc80fa0800607021468808a080059f01734c82400813b25001884800208002e70be2d08030134c9000168d309c000208dbe8f00002080100800445006240802c01af4800960800ce537178c800a031c3800380e56e8008e275b14000e029200005e0808bd50055ec807e0804679000a6880fe5332c4023257af0800c01a81b8000208dfadb00002c85e6080245f0032e88032d59cac000a0802273002ca0808c080026b00d2388004148b00001e08004cfc46df480240b99dc0026080281301fd30800a080127d00696c802408025cf025cbc80560c53680036080048100541c8006120e500006080018d080025901d68d0054080b52d002dc480301200dc006a080aabf002a18803e,
  0xa2e7b80012080026b0a5eb48064a4abac003002010c000203fe980012084bae500026c8012094fad90000208018080254305cfb08012080266900526c80540df4d400ba08008595708508016440de4001e0803c71001a88803e08334b10000ec801208016e10012c880e2c9423c00360800acf002a18812808069650065a885a4080d021000de080381839d000189a2740003a08021f1031ca4801e363f30001411c7b80012af6ffc00340b5a7c0032080ffd90004d880342d6b10000808021f501a6808046026214000208338950003b0807e08dcbdd000044800408005d500980480080800a9907bcdc801819a32c00121e0ea8012a0801b65038b4482780bdb54001208174eb0006e0802812ae3000180800dd302ad20805604612c003a75b880001a0805e07000614801008017b30096b48026080006108001fd0ab0210042032194001c082f5d30001148020,
  0x8001cd36d45880061e2dfc00249a86fc0072432a20007e4ca52c005488ccec0032072fe8008208011d1001ca4802408001b707c77c802c04d0fc001e16d2180064029cd001520805abb000a0c86823145f800f2063614003c0329ec003c01a55400221271d0002c351ea80004080472f007110801e034a04006e89fab80016080002f080042d169add40725d1008000208015d7000fdc801208001d303c4c0806a08085510003248006082e11d0001e080021d228c001208214ed000938801e056324007208f9db100003880125b690c0034080026901ec8480180804fa501fd7c8042080acf90010c8805a08361b700008480e0027cec021c9add5c00a01a37e4013a085bb9d0001e883400946c801f8032b9800240814ee50000c0805408000d3023058800634f3bc00140d4114002808235f3000ccc806e,
  0x1c5f6c008001c91c000c0cbfe401ec0ad9ec024401f6d40030019be400d2498948001a27712c001e080030102574880ba01fc54005e0802b3f001278804208000534c5d8c80740a102c0028080006d08000e37ac8bd015c080018d4b61d4800608083b90010f880082cf1b8000608001fd06eef4800a08bfc80038b1437800ba2af29c005208f26e9000030802641c864003608004a3073538804e081a6b30001b4802a03a65803c006959801440809167003e208010080090503d14081460800653065b1c80580baf0c001e03a6c8006055d5080014092232d0000208150080cf3700064081c00627c00048080eec10000f0800208181ab00038c801204f538003c1db190005e6063e4002416d7e4002c09028d500004c8040081f9f70000fc802c087b1f70000f4800c080ba07008ddc80580981823000024801e080ed5b005ce88060,
  0x4e3f400b21d1e58000e02497c0046081c4630017a0802a35f70c0050051404008208000ef0440b882ba080ab1100043c802408e93400820c3198002408004fd005d6080080c85d0003a0810693001554818e080108700290084600818e29000240802424661800ba033d740036640e7800740800abd002030802a0804c010045a4800a19bf48000808a2c950000c8807208145430028c4801c1055c400200817591000d1c8010a93e5400080805a7f01288c800608018b90124a0812c08246a100111882fe5d9d14009004302c007408003d17e87f4803a01bc30000e0a8574002804800c0050153ddc00ba02b8100034084ea3f000168800e67e23c000a0806f850034c88032080036d1d992c80fa0800727296d6081fa08044ad000604800a0af0c801e05ebbb8009608054c50116ac800e0800f310013d0806c12cae8000a,
  0x801bd10008c4802408002f50932ac800e08000c5212350800c067af8002403ad900076095d54300000c80026b396000304a0fc0000408450e30000a88020642ea80072080306700ade48016080052703adb880020800377b4859480242b1944005a080031d010a98800c080017b495bb08036080156b028d9c809c93be6c0076080088300b4c0800c080277303847880141be680001e08729fd0000dc802a1aabb0008e3b4eac0036d14bb8007204d6040026080328d000488801c08000657f7d0081580800b1b0343d0819208010730a7a3480420800f4d0066f882520803d7900124c8090022abc00d804d48c01c808010252447448102157420009c0808ba9001bc88028080014b037c68801219dba4008a0ff1e0000201d57c001c080d757002a6c801e393618002c03f170004608006d900dfa48012039a20003c08061550008888012080095943f7c4808c,
  0x852957000138800cac1700001e08290bf000564801408011a5003b74801672b790002442da58005a1511f400180800eed1818b4800208180130007c08054390088001804c1c8002e74b50c00360800dc9001320803c1a56c8004e08021dd00a5b4802c1ea7ec00100800ef9095fc4801e0213180018025ab8007e1749cc000c080197902b6a480aa1b4e40008802c130032a0962c40024095673100000c857e08001eb3431188070027258001e097787700000c800c303024004208000ef2a2a60804a38455c000a1f75f8001408142c9001010805a8962fc0040d2f4bc006e18f800005408041cb0145e88012100000b08000b55fd67540360198f80028080159b1096c8800802d748002403466000040549a801140817a1d00021080320804e1d0004ac80520800c5b0197588186d2a53c050a0a633802fa,
  0xd75e6000c290c4840036081e5570018d080400801b65005e50800c080136d08e4e8806008056710224e88050112da8016c20b260024e08033eb006f74843c081fd3b00008480a281a5d8001408000e3080013d0ca3a100340807a0f0086e8808c08002230148a0806047c7e0000603200c00467263a800060806fe9007c748012080dbf70004c88098d25cf8003008024cd094dd880465366f4005a0800971028a888014080015108002a506506100361d8cfc000a08653b300006080300a2e400030080cb350001208020080004f316820803659aab400cc08016ed00164c84bc080028708992c846215a060001c35464800662ac0fc003005f6f400020805db90012288048030e9800040800acf0ad760803c08048010003d8805a02ac8400240825505000e048008080009d080011905095500460800593007290803e08021f1007acc80100801d89005244800c080021d019f2c800608017b302d510803c,
  0x4a02f40016080026904107080422b689c000608069e3003ae080240ec0b8000208018f500421c802808976c001a080109333113081e44c9998001208019c704e87c8008080221b09b7348034024cfc001e071610000c3b7d98000c0804337000600803602957401680801669000f8480321659a000060801e0b00298480060c983800280800b9900a488802c0eac200010386580000e0804a7d00032c8150828e44023e6421c8027c080003508005030af9b100ae02ab1c00240804b4900abcc80540801a4d01ffd4801a0801df50d57f0800c080071f1b8b58804608519ef0000e4819808029f3085494811001b194002408132cd00153480720803995005a70803c7a45f8006a0579240056022e28003c080030104004080242c4f9800340800cc70ec2b080300800d0f3b54708018080187d00300080b00d4120003a0803b11019e0c80063f01200060,
  0x8005ad0049fc800a08230a70002588084d01ac0001e08000c550a9e480140801ddb00cac4803c040ffc000a373530014c352ef8006c360c200010080006120424080a43a1c48001008009eb00b2f880020805f3500071c8058080277f001e248078869094008c3f267400a20d2668001c19c0e00050083ac570001008024081781900186880825552f40068189c94002e022848000619a67c005c03af3c004c08027ef000dbc82c61b5de0023e0800d8d12401480140c7c4c0336049a30001008011390086108018176ac000300349200026080285d001e14801c031c5c0002080038b006ab88016080110509d884805a081b15500046880600805f3b00439880180fe688008008009ad003a4880de080605f01267c800a0800095080020b02d3a9001208000c503591c8026081192f000928802a08003f502eaa4808a080e0b90001608570047e0000d2,
  0x809f8900037c802a080ba2b0092e0803a080078b35d1a4801408003fd011734804c70785c001233352800960404f404ee0802b3f0182c0800a17907c000608000130d4b20809618ce64003608057d100c3d88012a265c400600369e4000c0891fc0032042fb8000c2a3d10000a074cdc00980801229159e6c8012080023900be18808838b72801a601ee7400f00800ffd18c734817a5edcf8003608005116d9aec80521d0298002c063a7000b87651e0027208067450004848072026888001c0802d1d0010e080080a14700022133c5c001a08006ad0081988018080024b027ea88094080006508001fd077c41003eb6a8cc002408018430b2934800a08017a513435880b60803d970070948012081077d000188800a080022d06d974801e0805047006c78800c0801087005af0806c1d2128000c080040f77178080b401a47800482b876804d6,
  0x9e3664002a080038b080045d00e1f10480932c7000020e945c007c02712c0084081003300012c80c002c094006008004cf05ff04802a44734800140801a8700feb0805e080007108db7c804481146c0024080032901765c802a0866f0000c0801951005038806008018a7026678800404ebd000080800b3f0ef380801208001a3030e8c802e08001a504bc00803818f0100036602f74007c8a165c0086090a05d00002080e408008ad26ca28800c4882c0001e0805eb701bd7c82e602ff28009e080015d04a21c80061536d0001630a05c00a40bb1ec001e087df6f00004081da080008b080080f0200a502f808064f70107f481a0497954001e0dd4e0001c08d364b000018802427396000060a5ae3900000c803c0804a8f00057c804e08020ed008880804470dde8005a08019990036748022200000308000c7db8a0100c608021850017c4806e08013af089048830a0780b40008,
  0x4d033400240800f4f03b7e480f008004bd04e1a4866e08030790005f08048080120006a08004a902be0c801a1181480022080038b3f66848048080085f01d664803cd4e1940032080112d023bb88018080041b069e08804e0800f6b012ff48010080068369eacc802c663ecc006a080393d005610806006f6f00092080338305a94c80ee3cc930004a0587fc000c15a95400460800427003b288018081f111001458806e0308140016080195b030de080fc0800b2301471883fc0800b1101fcb082105ed2b0002008296b90005908006739c4c0034080698900443480a8033ce4000e08008f5017dd0800c0800dd30180f88024087603d000050802a7cb88c001210aba8001c2a0960004a08003d70087ac8028080115f018a2c80fc080ac8b000264801408056330004dc818008003a9015394800a1950d800142ee2e000b80801867013770804208005fb23f25c80ba080191b000cd882ca,
  0x324434003a0800b2d04743080f0080c5c300147080ec319478023802b6680212080110b022264800a080003b1af430801a0bee34005e080020b080040900bfa1002a080010101b21c8006845580003c080008b03e41880480804729000fa880b008005db0305a880520800f9500335480e02a6c4400880826ad3000ec4810e08164ad000438800c180000b8653b08044564ed8000c0d2a90002408036e30018f880fa08027c10b6c0480c208050c9000470801623ff04001ec00c180056086875300008c83f6be41b00114091c5bb000028807c0800da3023310801408014750ab3c8811208001610dbdd48050080059f926c0c803c04193c002a8aae080066041a94002408030cb00057480d69407e8003c4c980000780800137080037301b511000c08000c501750880cc2bdca00036084ec3500006c80c6080110501696880ae080352d06dfd4800e0c30d000720809faf0001dc800a0826a550006488042,
  0x82d57b00057480ea18cde8016e080043f05eebc8022070518004210a7e40008080bc45000134808a13ebb0029208558fb00015c800c080028128530c801e0800a3d0598f88030025068002408a467b000030806e080115f002e64801c46db8c0024bd40140098501554007c032d6c002c2892ac005208003d10096f0802a080013907a7e480d88f1a1400920800649006028837601bb34016a02f6d80012080118d0236548076098e0804100341380070080068503f5e880140800557050f50803008029230134308036080067f00356c801209b500003aba693c00020802d610309f8800a0800119088af480960800fa1568038803c0800265080032900e5b1000c0857e33000048809c346080003c08003f506a548806808268c1000d888048080015104bd78800608098c900292c82bc08038990060548008a95d6400485edf4400ca08002090463b0801408000e9080023b02eaf90012,
  0x8001999b89608046080293f00351c8002080222b001bd0805e080022db85c248018081e92f00066c80cc4236e4004e08002830089d080a4af064800a0081dfed00031880e4036de00060024a200240080009747dd20813e08030a90010d4803208011ab394c408030ad0a2000e808009771157d080c806bd80003c081506500012880421d79ac002a08003e503c050806408036ad025e1880fe080694300129480ea0f8f38010e15c91401ba1d47c8008408005ad009000803ea1314c001009b76c002004b3c4000c8b7c6c00461a4a80003c0a8618000808001cd026858807615c174004e0806073010dd08140080013303715081960800397029de4806c01e6e400501602a4000a366a6800320800f5b000f04807e929a080046190d94000c0d4094000217eb1000829a010400428f59c801d6080228700086c80d8,
  0x699c2c01240801b5505dc548198aac814000201f288005208045e30022d48012080170f004b308038087ae0700002080280800cf7003090809208001614a762c8004080051b0183fc80740870ec00fab2a8c8003c0800745047eb0840a080c25d0004b4802e083de4300006080147073d800120800a930f01248012036dd0000a08001df02880c801e080005908003fd05bc2100020802a6d00a984800a06bfe8001a08019c702b31c802e08013c3003108800808029d50090f88058080017f01cea880720b7c2400f647ab5800d4084db69000040830008004cd009c40812c08005ad02c9488004080335f0004e0801888a3d0003c08006d90fb8f880140b5d900004083075b0002e880020341bc003a0800fd30030308146a34264006403bdfc00e0c5bc0400660802b8d002890816e080064900634c80a208fa50001e051814005208000fb1756508012342c24003c469be4001a,
  0x28e9c00020800a3d019ee8809c0800713a13ff0802a37fd84039008010fd001844811e0265e00006081e87d00096c808c037934005408022250111a4804c08000e9080078b00ffe5000e114ce00010080be2700138080920871040052217c3802180316d8004c0800dff006390806087ba9000720801ce1000cb480ae3e13f0000206881c004e21d1b0005a085de410001ac80063af4900022080618b016c14801808038c5004494808a080016f02d9d8802c082663f0010308018080b48b00068080780801039048230810622d18400e44d340c00f002e1dc01923f5c28000e0bb214004e0a3f00002a759dfc008208013430054a88014080026b329680802863ed3000861329bc002209ee200378080006723e47080143a7438002a02ab24001e33bb8800060494a4002409cf4c002407be4401a4,
  0x1347cc01d007dcb4000c065d74002a01a2f0002e0806439016adc801808006b90050f480c80ec21c0076080a3210041288030090bb7100004880020801edd01a93c80040abf2400c80214fc001c080103911760c81460343b800de0802359005c4480280802a5500120c81520a96b8000a4254e400360800f6b0bdca8801e23bb0c004e08000471004a0805c080319101a27880660aeea40036080438b02b6d0800c08016f70a32c881b032b34800940804a1d0011d0803e72cb1402085b55dc00840945b401ee0801dc500f0e0813608037df005ea4800608008f916a3e88026091f0c002a0856431000038810024781800020800ceb0023ec801c1877ac003c08000fb043314810e0c3078017004e3980016080030100cbac80547a922c0008297274001c0800bb70051cc80120800a3100211880021e72c4005a0801b05005aa0800a,
  0x1ac2401c833b0bc00180801b2300407c806a08011472c6370805a080011b0d8cfc80329160180018439d08001c1e075000060801bd9018dec80361c0b18006c0800209a6ef00801e0595ec004408028db012c04803c04ba4c00160802605002d7880860809f950001fc8058080404300354c80f60805d9501eb70804807116000bc08000a308001910714b9001e06edf4004608030e50022208006080033ba78c74805a0ae2a0003c0ccd3800864f984c002e080217303fa80809c08004eb0082c8840e080018500afbc803206b708001e71abfc00b80800f1701412480a2036f48003008244f30000d880ce03dd6c001e0823de50000e0801808013930023b080240801607001d988040080244d01eb58814033c8c8021a08250090003fc800c0803167004f148056081e007000130800c084129d00011880ac083fde10000c08024020a180002082e45300008c805ad2f1400202,
  0x5f6a000304c128000480fd590002c741ad8000c080187701dd808022080099b11f5d480140972f400fa080002f08004c109daa1002608008db001f1c80129613100004080017f130ed880261ed2a4001003738c000e08004630bdc20805208030cb00078c81642783b4005e08002ab043758800e0811da7002a7c800c0775240054080ba5f000bb4802e080011903354080620804d2f00078486ea082f54f000088802a080032901cafc8040080146f0ea39c80080802d4900790c801e91fa98003a074694001e080052908e0f8802a08015bb00d74c8026055a78002a080a7bf00625480a608046450009a8803608052a500108c800608b0200060080014b1af520800e40999c0004080d20d00075c8030080043f285564809e62126000520800b1b7886c480540800b23518fdc806201c190006a08003add46b5c803c7a83a400ce174bf8014e0800125061c4483a4022eac0270,
  0x800097080082901aa910192080147100480c80140800dd30097ac80420d2f40007e03a1fc00b80497040050080eec10001fc80160564780002083333700005c802e030eb8000e080035f0173848070080adf5000da4809008007cf00285c8522081dcc3000318802a080e4550012e4804a08013df01ca60802a08179e100161c806c0807a0500bd5c807e17511800120dbf1c001208fc673000050801c080760f001b78804a66db7400c40899b690000848032043ad8003408000e52ed5b0803614163c003208198fd00178080187e22d00004798528003e368efc00100804b250025bc800e0e9d10003008020330eef3080700809caf000270813233695407807435ec005c2d9a94000604b718002a0845a07000104801c1300440038080fff100138480ee0882f93000030804411195800180804adb000428805408004271fc4b0802a964b6400520835393000378800c,
  0x80159b00e450801008007d300a7d0802010873006e864b180000c06cdf8000c0d9dd00008080665b00094080340802d71036ac8801e1ab2cc0060080615b004344800e080f1af000c40801e3284140082080c51b007980800e080042d00a91c81ba05f91001a6080003d0544048010080035b69cce4805658b148001c0800d870451e080122583fc002a08026ad000df8803c080019982b390809801af8000301b8020000a080041b05a17480e6b7874001aa1e6484018608016550009e0804811a2b00120080094d7129d080d207148c007c080007144937c800609bbe79000018807e080055d4d4f3c801211bb4800b6b925c400884e044403862699c0002e10b03c0020080084100265c80049f06240044cdafec00c60a881800040800067072000807e2e181400500804451003854805ad5c9b00016080465d000e1c817a,
  0x2258400560800da3002bd88036a43ad4000a525a9800180800a75142e488066080035f01f8cc81a4080044513ab5c815c02e404000808015bb02f0e4801ebbc420001e080a6c10018ec8012080085f004f4080a20800be103b18c800c0805b4901f0fc804e14d3b80030033358000c083d06f000370800403a5d80006096c6c006245ed9800de4f3d8c01cc0aeb64002c45ccbc001c0825ae3000174803e0804c2d000aa880400a2fd8011a08002572eba4483fe159ec80006080142f0a4ec4807e025e20005408056d50007e8801008024b50132788018080003d10ada880382f25e8007e03b0ec00840a667c0042080363b0069b080060903ac001c081040b003aec804e08011a70215708054056d1800300800d03544a88800214bf0c0042081690f000280803408004093b3ad8806208001f319bbbc822e0faee8001e0a7e4c0006,
  0x81a7d70001b880ac0e748000ce0801871000cd48040270654002408006072c1f0c810a087e7e100003880600800c2f065f68806401d88000c008031f70330008024946ea8000e6afb74004e081e2a100190080401f4880003c0814155000138803208020e700271c8054197d9401321c4548012a0a845c01c4080011b2523f4803a08000f101714880240800f6713d40080c20804177003184803408006a306a74c810e028f680086080b5e7002d5c82329321780162038664006839c7240010d9c6d4001201d61000200804243001330802208079ff0010d480142ab704000a081548d0003f08110081112b000730806608004cd025cb4804e0609c800b2080013d1109c48002080280701bd0082aa080033b2165dc80d8a665b4001e0c99c0005005cf6000420803dc9040ad4801c08016f903f5f480120800a970585c0804e1872e4033e0805a110062a8800a,
  0x88aa4800120818e830014dc801e08000ef08007c301ace9001e5de814001208000833a204880b00808ad100074880408aa57800180802bfd000fa8818208a676900002c855608022bd001e488024080296f05c940800808006ad0b23d080700803701001b3080185a462000da05c374000a03d758000622eb7c005a0800d81001de8800e12186401507a819c0036080310302ddf0802a0815c0d0003dc801004572c0030281ae4000e584f000100080064908006fd003f010006080011b02e7f48042378390002ca03c58004c080026505118080020b78eed000004801608016cf001710801213863c005608002a100aa80807014f0a00014023fc8015c0802abb000f408108080018d0c21d0823a0c8d3e5000004817a08084a900093881980832def000158806a7af19c003605c8f800180800971340548800c193ef000ae0828927000b64804226d3900090080ab710075f0805c,
  0x8006fb0265b4800a08017e1002118806212192400160815bab0002b8800608000ef026afc80a4048dcc0042068560004042eee003e40806731009fd882f605dd640042080ecc90005188004139da0001a6a4c54003608000491016008100080010d2370008018080efe1000210812202504c000a080003d08002c508e39900aa02057c000c068a7400520800fd1022fc880621d9c3c00660801b4700992880465cf874006208013270033b8804001c60800aa080071f046c24803a07f7400138081a7f10017d0806003e0d000142c12f80076080889100051c801e12e64000389c96500006d0735c05401509ac01f20f30e00060087f5dd000020805e0877f4d00008480080801115000e24800c36cafc00340c9534003c080011901cb6c802c162d340082080594b01e900802a0801a210da3048050080d45f003494810e080013700e2908034,
  0x80609d003b688048089d580114080ff8f002bc08168083342700005086603a2bf0004809b660000a22d91c00e408029f303ac44807a5dd7b000c608177c70025cc802854a914002a080002f1b9120802408000e543bc78802008023d501779880280464b8002a08038e102274c80127275f0001201dde4000c2cd48c0006080061718c58880240801169006240801e08002871e204c806208082b50034c0804e03b4d400360a2ec8002e0844fe700012c8012080247f003078802a080082718c0cc802a0835515000510805008022850eeeb08024080143b074ed88022080a7b1003b0480960807225006ca8810202808c04da0800025080006b0ea4814380081ea63000380806608011e70037dc801c09187a7000024803813ccf400060800b57005500801603005400140804d29014c3c8016080e3fb003180803001b72000262b50d400520800a610029d0800615d47c004a0800e71001730802a,
  0x578a7800a820c328006e07571c0016080026905b8608014027f8800cc0800eed016820807e080d77b00015481b60800dab0012f881b408001f3080022d053af1002c080975b002c18803c0800d2100290080a0080a3db0002408050098c407000020800408005ad058cf8800cc3cf00000e080fc59000de483ac04e18c00de080036d025530802c08005b30416c8801e03a12c0022080059f1159088074110b3000760248340030083c8bf00030c806205bc0000060800853001eac801c0253a40006080050b003c308074b99d88007608043af0003cc801244e9680384080451301275080720aa82c0036100002986aa2080680800a21124c70800ad35474004408024d701769c803c0805f110053d480220806467022188800e2fca440024081345d00013c80760811de50041888012080913d0004ec804a0801dd7094f3080363c2a2c002408027c0006081580500019080640763680098,
  0x2fbbc03f60432300186080139300570c8180080101f25e5c480c0080c8290001d480300800053257454801a08106d9000170800c068858005a080151f005e24802a0f45d0005a1fcbbc0048080016108001850a091d000608000e904420080160803bb700b574801a0801a6b009fa0800607774400220800a67019cb08002021d0400160801f75001b60833e0acdd4006a5f45d001820806c5b00655c81620819e7d0007188016080009708004cd02a95500080786bc0034083e9390001a48036080029500f798801e08000a307d91c8014080c2e30029bc805e0717a800a407e2f0007008ebf0009c0800065072a3880300800a8100f2b8804ab45cd4001c080017b02cfc4800e5cd13000224348d400c03505d400b608016f7001a0080a20801951000e5c8060029d7401d80b135402220ebe1800540800107098be080920806b27017bcc80ea080850d002308801c0800b3f1b5fd0803c,
  0x1a2cd4000809df540028526c74001e126348000c0436b0009c14ee480012080004f080006b03c985000206ea50005834de200018d20ab00488080bf5d0001a0801e080a76f0095e4800c0816d770006d4805e080025f14ec508054080364f003fa8807417128000a60ac07402fc08095f900038c805e685680000c0e08c8001abab774000c08005f30bfd64802e080025103c5408048080061703ae3080263a25ec0004080010f042e34807a0801697007a18805e080334701baec810a969f98017a06229c01b0064ebc0006080742d000a7880120800665027854800a080005915d08080240800d8503b4a8803c08000b3080016f019ec1001e1aca6c0036080085f098748805a080017f0794c4802a080044f008250804a081127f001dbc8082080397d002808804408009257ed75080104897b0007403b25800400800821091ae880200800277379c1880360f1b2c00a0,
  0x8064c9010aec802404e4fc00be0800c737639b0849e0805723025ddc844c45f9ac001e154280003431ea08007e088c8c00200df1740012084d3510003f8800aaf2c84000208009c7060c20803a0808f4500104480321013a800409dcf98000c1514d000060801981007f44800808d7b4005a08a7651000020805a1b9b74001e0800259010d9080067c7a7400ea2189b0000c0800fd14b0488803408003c702a150801e754854013208007370057f0801408001f70155388004080008308003e5023941003008000c518006080620bf3abb000004806603a430001608001850092ac81ca08013810013108486081f127000f7480160530e80036080179f00cffc803808000c5080033b019475000430a07400624900d002040486b8016e0814cd10000d480820807a0500163880080229a8001c080003d06c48080540816d330020288044080006d0536f0801202678c0004,
  0x8004bd0189fc815e0814a1d0001b8801608030bf0700d4800208016550122a8801801bec8000a3814440020150e3c001e1051a800c0438098004c080003d080009d415801003208a2d0900001c80224ec67800f60801ab10d095c8018082c7e300006c80c00839ed70000e4803612c0900018071b20003c5e2c18021e4bf6c4003c247f04001e081645d000e4880b403b4d004e00a2dc9f00001081840800e1d0813a8804a086d64009a03dbc000060802f75011484804a0ebba000b80833f6b0003908008044b60002208c1927000024802602d6b00028039fc000120802ff900cfe4800e37b380004008030cb000600800281874c004e080760300266080180942700088044220007e080025155571480744c1314002808007450032dc80180802fc3001a4c804208006f70afa2880965af3fc000803b6d400220775980032,
  0x39f54003c0806317000c8480142aa214005208007c906a3b0809e0802d9d00291480780802ff50084d4802808967c003c13305c032c0833d0300008c802a080100f01cbd0802a3efb4c000a021c4800302dad2800388db66804e6d55d9400d22a4e68001608035bd01aea4801e080006d08002690ec1c1000605a744002a92efe00062080191b01a0548064020b5c002c08018b90d3de480b8080fd970007ec802c048f4c002a080c1c30005e080766fc5c400380803b1b0019cc80100804771018a14806c08008e978144c80780802a4f00066c8030c8742c0020081058f0048f4800c6cb7bc0054353f6c00e80815601000654807808000b52dfb7c80960800b1b03ca50807205db0400f00804b6d02c2748650080465d001b4480181fbcac0042022fd8005a2ef004000c08050ed000844803a034878000208008e100f304802e4bcd68002a,
  0x8001f708002dd010c5d001208b9f710000a880420800ce5027474801e04f968003c0800035080036d2037f1001ebb0d1c001411d184001008010850b976c8072223ae8003c08028bb003b7080600800b2d0e925083ae01a214016808001f30f6bc483ae100007f0c2c2880080800fa70030c88012080f69b00085c801c036444000c09872400d208225770001e0804a26ce940012080016f01d488800a05b70400500800ad900aedc800c142c94005e08001b10094e0803c5e0008000e0800c250015c4802a08003df0077a8802808001eb008d48803c0804531002f10804a080017b019e9480700846cf900021c80a408000c521a6fc801c1a3ebc001208013910081d8803008b4913000018803e0808c7b0006f480d208121c10024b881cc080e98f000b408188080149f02557080a809a0600154080003b05c8c882760802d43004f7481341940e4003635f42800460800c9d0aec0c802608000590c7e20807008022870767408006,
  0x80108703c460803a9108e4000c084d8c00806cfa5400b808025cf065364807a080080f057b90801e2ea804000a111d2000060801345009eac803c08001e704374c80142d21ac003c039c7400544fd2fc006a080015d22c2c0804a0801981000934801830f13c00040c48fc0038af7924008e323e0800544dd5400038080019965b490803608001390800287014405009c08002c566c93480460803c89006ae0826008121cd0002608450083c8d50002c0806c080b28b0007588004a403a0000803d6f0006a0824f4002a05f898001208002693a72ec80a20800af3003840806c080022300715880ae09525c0092080076d4a3fc8804608058c10006b480021ad8a80004039450003808016af11eae080be08007550021fc800e0895e800180a66d800040620d0004208032d1000594807e3b77b0000e0802cef01054c802e2385180006,
  0x3c4b20006ad075ec003c034b3c001e5cee18001208011150823a480305a111c006227b810000c0497c80054080003d080006508371100420adc14009a053988002c580000270b77ec0ca026994000c08004a9004cec80420ea570005ad90c8c000cdbd22400500801e0b0043e4802a5c89f001ec099b68009a203c0404b69606a8002c01fb4000060805455000db4801c0803277001b9c807a0802b4f0042e88046088832500006c800e08036350662e0802808002a508003a9007471000c0800b0300e628806e080006d08001d303f675008e0bd30000b00808fc90006a080c4095cec3000018801e08235cf0002ac80062a9bd0000c0800a21009438806c01f4a0001208012b505d42c804a080077300dc5880300801afb04ac6880cc2e259000400800257117a50815e1cdf3c016c0887305000054822808007d32c77bc81804ea434027808205ed00008c801e,
  0x80188f000f3481ccbada34000c03f3cc002c0800a7500268c804c08006b9057e7c803001cbe4001408128cb000fac8016124f8000f004056000b60c5b9c0012080026b077830803c8c0f7800c008be471000088801008009070d9758801a0800b23683aa4809c4d77f4004810807c000a0803aeb008388806c2b5b10003e21f464009608a39c300003882f424ed800138c445f0005e08002e3008acc80425f2350006c082ce4500022880c202835400244e796c00220804c99000a388096080046900530480a8180d4400301b8c4c00600806c190002ac80bc082c22500011c826e080c0110003188032061324003c02068c00100801d87080cdc803c879f24004a02ccb00078080019901820080220801087003aec805a0801c33008628800c1ae410002c0809f8f0022e8806a080266f046cbc81ce080080f0761e881ca080043f07ca24817a,
  0x8003d7026d488018080736100535880c8136298000a08000c71f92b4802a0801b250c8a60801a0800259443234805473ae3400d20800527016be0813c055cf8008408004c1047160801ec9168c001e26e27800601548d8004a6e149c002808001c901088480120800a751469a0801208030a9001974803272bb7800220210cc001201aa900020080033d007390801e8250ac0034062f04004e0802cef0378f08312642ccc027c03c39c00d8080359903ce4c804a08284110000708042854a1c0012210448000408058ab012ae08014033088001c0800737007bc0803e02dcf401e008003770a35c4801c3a7c94004a0804b0b006268801e0827e530008b4800608014bd063dd0807201fc04001c0800f29093f8480f208fc0d7000010801c0824173000a08806219de6c00049dc0a4003092dbf401140800935113c3483306db4d40158,
  0xb064c029a0362e80060080a8d7005118800e08001d353b8ac80120809b9f000388807e050b4c0066080218504871080be36ccfc0450080266504046480900800ac18b713c800e2d6b48001e08112a50002ec8046140e50003808044a1000340801e294e8c00040824cef0002c4801e08002e3005c40803274d25c000a080393d00097880020801795018e6c807608190610010088008097805100002880780b5108000401b8d000080800515106b40806653e5a4003a08013eb02b380801a0803f0b027ab48142080098540f218800c135870001e0800a1300bb5c81f4082ca6d000074803008012af0035d48072081806700036880280dc878004a0809d9f00d43c800c08018ad0a7864803a08000b3014868807a080bbf70001cc804e080451300b728811e0a61e8700000c81ac02da6c03ae626bd800dc0810811002d608018080fae7000cf0801ab70104000a4ba698007408002d7149240801c,
  0x8108d9000180800c0805c6f000288801e081ac1d000084802408005d120727c800c2061e4005a080243d0209e8802a22e15c003009faa4004e9ec02800b408026ad101760802c080082301f8c8808a0808f8d0024c4803a0e808000540f376800ce08004eb9298348028080058f006edc827808005c947abfc800c190bd40076080b0530019f881680805539000738801a08631c70000ec810802d6c4004c08006d901608c803608015431fe660818608167890000e4834a08025f70047c0800601be5400820800949075990803c08001cd0bfbf88002cfe5940058083db2900003c80440801085001ba480966faf10000a084df2f0001448032080298300e6f882440891ec100009081e6501ce400b0080a5dd0047a4800a0800fb50c5850800e2e856c0030b2da64000c153a8400820a021800320845e9f00022c8004083406900066c800208000a3080024104deb90064080f87700294080080800e9b001ab08172,
  0x80cd670004f881386ce8c80030080dcbd000138801402588000060efc6c027c0808c5d00742c81c002f19c01dc08004a302cb9c800a0828fd300009080ea0803acd002ff480481c0a340036080017502e32080240214f800ea08003d700c78c829a0806c290013b0800c1372c8001a9d5c9400240804021002d1c805408006f7174674800c24043c00541ebd4400180800779031ab4804c080191b004c44800608003cb0065408048080753d0009908002080ea43000134800a0801613200718811c08321730000e0804857b57002ee11716401c20814ea5000d70801c0818cb900058880843ba510001e0800c3100c8dc800c0800ce51441ec80600800c89007d7c802c081afa50003948042083f0b90001c0801020316000381c219000ee02c9f40374080074f2334f480060a53e0004008006df0020a0803008000c16c570080260fe17c005a0800b5d639e008010080083f3cfae08030,
  0x805fd5000694802e05cd78015e03f23c01200801d3f0010fc80ae6b5690004203d7bc009a0a50a8003008752800360800a57553a7c81262c6a6000187d4f3001746fcfa8022211d92400020ee6c0003c8610e800703762a801e8081924700032880060801afb000c04802208002510f95e8803c080871d00621080080ce2c00018080496900abb08054028e28000412a1a00014081f4770001e880120805e4900085c801e0829c470000c880587e0e58009c02c25003ec080258d0010d881ea99f8ac00ec9a24f400581b6e4c002406e13c00241ba23c0096054a800080080227f014380804633c45c007a08005cb05530080b4080fc43000958816202c8240042080b6b100137080069070040028080004f12ae6c805a080005308004070e13c1000e029b34007606b1180044552490001c,
  0x8017e1040c2c80a83f411c0038895444003a08c3953000018813ebdf90c003e52f06003ca0d1cc400420800a3d048678805a08001c90168fc80060822d77000468800808dc295000058803c08bf400034038e68005608079b7000604801216b848009604f70c001e08034a5000f208036081a22d0009f48012090e335000050806c04eed8003c39284000180d2d90012c080260505d4b8805a08015d70b421480c408004fd8e692c80240820cdb0001d4801a0801a2f05f7808096080003d3b88dc80280800071095484802a08011ab002730808408005652f7f78803203d1540064080073700752480ae2a38a001641997f8004c080076d9162c08008080169f00f3d0803680a964001208000951e442082b208000ef148f0c81440841b7b00004481300a0ff9300000c808c058e8c00520802fdd02adc8800e0848d8100036480b208dfbe3000018802a08a0540042430bc0000e,
  0x3de1c006a04038000260805c33000674800408024cd00315c80140803daf0036d48034094704700002480bc4523b400521027800006118e9c0054080134507842c801e0800a7f3d73108032496b34007c0802ccf048edc806895e9b4001e080730300077880e20800565048e94803e081ffcf000938804615912c030e165dc00048096fddb000010804c08000e506fa68800c0802947087900802a0801fe100156c80126fb358000609f6bad00000c805cac9324000a080023301149080f008013c301b03085f008000f108001fd113f510078080015d02030080122ec12c002a13e4a80004080348b000a808026065aec00780801039120ecc804208099e50052408018056f300024080173300275880227d23a4005c85feac0022bde0b8003e1b77a4003608059030010a0800a02cbec0012080062b0b500880260bd2cc008e337c8002123fc2a40148,
  0x809319000370802a0a9e7c000c07eadc007205c2a0003408003b30fa66880c22c119c00460811f5900010880120e601c0042081b3a10009c08020187b80007832eab0004e086f6d30000748010080a44d00960c80b00810999002a1c80c6089962b0000588406080098f00dfbc80060853a13000030802c080569b0141e8806a0806b2d00195c80541cb4bc005c22f54c00ae08012b3006758805a9f4c34017a2a374000882db79000840800c6d06af68807828b1f801260811f8d0000fc801e0975f0002c271f48001608000c108000e30958450020031dfc00525a712800361d65a400027069a80012080e0170001e4804807f2c4000408000176ce51480380800c11001fcc80160800a5700d6808098080c4d3000170820e080026501bd1480621c3ed0002a19396c00820801c8b0aba68832004dc380300068c48003c08486cb0003a08006,
  0x87a5c300002480da08000e9028640801e08013870033f480660801025000ec881ce180dc400280889fb30000cc805008035bf0006d4801c083d50d0003548008080d8670004c480460d261800200800d0f00e0f8802e4b15e40002547018001ca7ce800020d9a440005e0802da900054c8504080161301319480025cf4b8008aa278a401601e378c007a03b7d0003079699000660801a230b0344800a0805aa30041d0801a081a59700016c800a080152505d3788048082f515000438804848f588010e08a95130000248014080094d01972481ea0807f31000450802608443d700026c801808055070088dc801e08006fd004a08804c1c0020000eab238c00400c90840050089d24100001c8022053a6000060824811000b948072080003b53df30809e080064700321484d2080398304953080300800281009f3080560800c41004ab4810004baa400540806cfd00ba84804808002bd38106c806e,
  0x80219507c8ec805a04cc58005803e9b8000e1ae354004c080042d0074f4803c080060701593c80660ae81000243acea80038045ed8004c080107900bf40805a08000170b546480260800b2909914080460800293a47ffc800608001f700fa388018080227f000f18804a0c3fc4001eacf408000a23d12c004801d15400240800a6f05e164801e080004929a180801808001078f121080240b821800d201ec6c00180800191016d3480060800871079f68803c080004f03c0f0801e19844400120805cc3002f10801884ff60006208035dd00c044812a0800fb500265880c80e8c4802680800e9511fb3881d65a8954001e08007db00acc080d008001c109fa20800652bce40042083900500027080180820ce3000420802475c0480042080a1a50024cc819e04c398003842047800303816680130031b18001a080431f0556ac800601e428003a,
  0x83c413000048807a27625c00060963e800160808f9f00db54801a08009f70027c8802408000ad01abf0801806166000101000065379bc080565e39f4001c08009a928bfe4800607eff0006208078e5001214808208006fdb185f8800c085f79b000090805408010fd366018800c0805fb30011d080300e5e30001a0800f430e9a1c8046080017500ed90873e02499c00780802c3500e55c8042080137b0151208038bf7250000a0800b2d0e048480202a845c00484d73ec006008067cd00c314800a0803929000ca8803208002bd3527e4804808014b70fc31c802a12083000280508e0003c1a4918001a08164a10001cc800408001cf16c0bc8008081b875001d6c80300802ba5000eec8076056190000e0835ae90003bc801e08222d7000f88803a08010a504ead4803c04e444009e98b99000340f44e8013408014cb06be00804210158402ee081a80d000520811408072170022d88246,
  0x800bcf1ff5188086080313900098c80a81a81fc000c081851b0024d4800a0800137080019904a0d100300800de504ca70801a08f55a300005c80340802a8900549c8018081ad110004148038d041ac00400a82ac00500801da7159a6c80ba0d796000b809a53002120817b930018ac811e3cf6900488a384000118080006d046230805a06f93c002a23ac480024b31d80000e0d4354002808512810002dc80324144100078080122b06fac080640802b31028ff88002080b1d30038b4801c08086c30154bc804801c80c0014116ec4004e24c7b8000a83253c0012080078d00951080320803ae5000fdc803a080109d0059b88054080201d1578f080a81615200174080269b0e48288014b82b900016021b0400500850c270000ac801c469fbc005027b92c00e41089ac057c080fe4b0011b4802402766400221fb2a0015e214a240076,
  0x800647002830805402f888002e20a7bc007e08003d1045c90804a02f4dc004e02d440000a1e0aec000c2fa5340078080083f00216c811c02653c0022080e339006b28807a0800167084e8480fa080289f001140820c086c3fd00008880ba19028c0238081de1f001404834808095ad0019ec800629aeb8000e08197e1002174801c0e71bc00300801c4501607480200335a4000c08023c9002354800c260c5c00225279400038955e50001008000bf25c0b080201d7d90001051e250004a0e731400480814ac1001354805e8e7e50001e0806a7b01a73c80aa080358d0007a08064d47648001408025cd009e90802e080a70f000d1480260802a4f00212880100800cc75ee46880387b8c6800e408004814507d080b2cd887c01a608001fd023ec0811a3d3054010c0800089080048b03af15007e04df28008c5f27e000be080024b00d1ac8066,
  0x837327000764804008531fd00024c80386dd444001c6c59640006040428004a58b20c004c080157d00a9bc801a08000e901017880540800c3107196080280401d00006082ee1d0001ec8236112b280078042a18004001c2a80072a10bec004801d75401b2081845100125081d208010c9010f2c80680ccbcc00640bc13c008a03ae0001a67bda9c00180ec59c010e074fd8003408001bb66300080620800e1d001ed4802e080051708fe20806c0800185043818800808016d9024ab8804e01c4fc002a047338001e1ec04400045f47bc007209b160007413cbb80058080755f008bc8804408020ab00244080282422500246080260f062c0481829885e004bc234bc800180800d4f0087b88004394ad0000e0800119cd3c4c8042080410b0008f0804813ab0000be0829a37000474803c12ce4c000e,
  0x88788001446b70000220800e8700573c80320817c630006f8805a18b6b4001001f5fc00080803401049b14801c403b8400da0a1a0802c203b46c01d00800cf7002d2c800a14a270002008000bf05087080041754e8001a09b2e4005e559c08009e271e6402563a179000a80800ae70688e0803c4a0f2800f6080d1d5001224800e01ade000220689640044335eb4008408030fb0007f48058080de3d0010a4811c0800223013e648114080061100670c803c065af4000c0800e570077b4806402f5a400bc0801e3d083aa4805aa24978003ab369f4003c049ca40002080480104292880160fdbe40020245aec003a6e3208003e08008296eec6c80f6052e40009609464c00ea088261f00004082d60804c0701ef6480f401b144004e080004708000df1dfbb1006c408af800080800e6b5233188006,
  0x8023030ca9cc803c41f12c00185344e4001c14cfac001402516c0028a4b0d401680a1c46700000c803e080d4dd00362880240836d9d00005080520812d910000e4800808001d300b89c8030042d3c0006021170003608181f1000e548042075f20001e41317c002801ba74001201afd000140803865011f98800a08198fd000954803c0805a1f0005f48174080247f00e8a481e608003d7005a7882164615ec0014080d5c10030a4801e081418006c21316000781216d0001e041444003c0800bfb156ca48106082d301000090827012be50009810000ad23cc60801608003cb00d1dc801e6a6d880020359858004008013930ce4a8800263563c002a02dfe00030157840000c3c23980064125a60002042d8e0005e9cd89c0270080e43b000d748170096a3d5000014818a782eb0000808005b300818080ac,
  0xc1e8000be0b31b4013e7465c8005008062dd000718800c08007db00311080340803e81005cb88110081d41f0008d8815016091802b270b5d4005e08000950800167186859005aaa3d9c00ae080004303cc78802c08009e300a66080e2080038b012edc803e0801a110a8ca080be08004ff05ed94803c0812b230033cc803e96cef0002e025434009640e0a8000e163c9c0048068aac006a02ee78003e0812ff50028f480243a5154002a080016700d9308018305ea000120804451000614807e0807af9004300807e02fb24006a08000ad080020b026f71013a080019915d054802208003a10692b8802a080035f14562c801208000b35ac000801a080d531000f34803a2ebee800740816e73001430801808c6281000040802a080067f0252f480820316f800f608000171bc81c85f408013490f7b248032087f5550000d080240d11c8004813d4980010080c8ef0004f88108b165b80026,
  0xbf24c004c08000950223d4807a0800359017cf0804e0713fc000a08418db0000c08036080223902b0bc822e0803acd00322881a410bf30002a0828af300053480020803cf700b55880220804c990093cc8038080417700175480120801091584c80805a1659ac000a084b6d7000408805a081b67d0010d484a6080b53f00a4c8800c09876b1000020803c063208000608030ef036a4c80a00813d2f0000b480620800b938de6d8800a0ea57c003c01d3c4002c080125341809480060806d4f001e58800c0801edd073ff0803405bb78005003609804060800fef007d1c8006080665b0003908002090f6cd00001480be080033d2715f080140804d0f018d58801c122fd00072cfab54003008015c1018a748068590a2c00180837c5b00016c80645ffff400022e6d000102080187f00124c814408049df0002fc8012080002f0b5090808a08069d300c1b4802808018ad01f794802a080090701c54880720801a2306780c801a,
  0x45244000a81da9700028080006b08000710ffd21001479b8c800160801ddb0019bc804e080062f1275f08008080928d00026080fabd312c0002081d285000d48807609f93c00d2080061700b688801a080526d00cf2c80408c33dc01e6080006b47389881dc08006fd00bc20800a080011b7ee2448026a5160000361abf64004608000c108001cf0586f9005008501650003b8800a7e4aac002409933c00140800dbd0031b48004080081500900c80380c5fd40034080011503447c80ea080128f0391b08006080064715cffc80440803ff10016c48336071ed00346a71e040048acba5c008c0802e3f000d0c80662cf230006a056fc4000c022434003621028800142e43b0006a080881b00468c80440803e11003664816008000ef0104dc802c2ddedc00580204b4000c96630c004e08000f1091218801e0d58c4002ac1bd68001a409da4000c,
  0x2cf38c001e08008a502f8d0804c0800833058698800e0800eb700101c807e6484a000060802e39014d94803a0816c430007e0803008117f70003c0803e080207700316c80480e6aa400360801aad0172a88004080c325000840802008155dd001300805e02b4f4007208021f100342083d208001af08002390ac7c502e265bdb80038559918009a03804c00543fce34007e1279500036081381d00090c8014082239100066480967710b0000cbc6978001e0805deb00aed4802e08346c30003c080da0808a8500043480240804c7300578c800a0800515007f50803008003b90cf2d0802008002f500b6b0801810baa00018082356f0000b0802808011150b742080143a24480060080d7b1000338804208004eb08007ed0035ed01480800df3040adc80440800c890770ec809608005d10401f0802224d08c00c2026c38013c15a7d000c6349fd400020ea620023a03e5cc032e2190f00068,
  0x21a37c0052080429d01b2b8814c080006b03e4a080f4080038f0529f8808408002e310eff080680815daf00076080280ef370004a7f95c400180d9b2c004801ac3c01d408058bd00cd0481480805aa10008ac80da77c2d0015608009070044fc8054602914004e0800bb9002de0810008034bb0229e080540800347080058100e3b9003c08001b700c540801408e589700006880102bb9d80024c7acd000083b552000d8082de4500095080a6080ef95000b9480540802b1309e70c812808000c50ebcfc810008001c900936c806c01bc54001a044620012c0800a8b1db67881127224e400ae0dd3e801d68c9ffc002a087d84b0000888054624560001e21deac004608162df001db8800c225240000833b3900084596a280034080023b761ac080020800e7102de84819e08007092a9b008162228104000a08174c50003a880c008006077e0648816808ccb80026,
  0x80013302fdf480180ab8cc0024025a14001c0bb074003808a1dc003608045770128f8800a0a386c0006080793f000b58802c08004b12732c080160802221025ac4800e0801343000d5880f4080040f0e6e508098080833f00ad6080b40383a800a608072fd000b7c83fc2d632401e2080015b08001fd01f071004e041f3c00360800c950042f8803c0800b57002450806004a29000161bd2840024080110b0010bc807eab7740004a0801505004954800caca684005802febc0006ba4368003c0397e0010a01bf1c000445bb44022a080083f016c7080360800a6f00289c802e08017d5083ef880fc088668d0000f085b412b218001c022170001a080025906c3ec80300801b47001a84801e080048b0034c0801c08000c50156a8800c2b4d90002408952c3000018800e08092bf00566c800a038a4800380800293007b28804ca7fa90001808008bf045cc080f2,
  0x354bb8002a080015110089c800c08004d535625c804202dfa8000e049694000c083d9c7000184801022205400027b7b8000420823bf70000a4804c65685c005615fa18053e08e1dc017a08008ef0b6f5880181179a800440801f9901e59080100800eef02cdf080a4037138026402fce0002408006ad01916880460800c0b069ec480140a8c1400160800551109008800c03c2a00014020ab800b44e3230005e08007730a1274800c08000670625d48018cb7c540008165c5c00a80806b39000dac81cc2e6a1c00203f5654002a0800139d18400802808021d700ddd080d208005d108006f70055a5004a0808b57002318807e3eff540006080017f6752f0806413684801082e624803ba0800bcb01394480360804253018f788032219a9c01d8080006b026c7c81b8080e7550006dc80040857caf0000848002080038f04224880700800a7f0208388002,
  0x81ef1f0014f082340827f910004a88004d17600003608018d90009b4803e721738011e08000f1034b848054080ac9d000dec804205c2b000080225200082158124014608001bb0d25b0826a495a64002e08028d9068160808408005d10218b880300800c730093d88038046bf800e211097c0036080151f02eb488014277df000a80805dd701d9e0807601ad9c000808000c57e6b8c80dc090474003c1c0a7c00860801f0100f9f8803008001510378988018080103f1633d8804008026c90015a88018478398005a08125b90035c4806e08002b302e718812413b7b000720801c2711198487d6079480001e069a34004e080011b08001df035249000c0829c0f0001d0802413d96800040759c000080800265443a10801008b565700003080140800ddb001468800c08120790039d0803a1b533400560800a81614c30807c449ec8000c0718e0006608007c30a4e748006,
  0x800871053cd4801e60f9e8004e0a613c001e08004fd6bf110805acc92bc0030086bdf10001cc8040080892300050480680800dff0025b4808823b1ac00c219b6b8016e088e24f000124839c080e053000f9480343e0364000c08001d30086dc801a40cc300022080030501065c806c14c1fc000202f33001c80844d5b00004080a212dbbc000c0812d9d000d94819208000590310c080106cd86000180f9270002c9274d8002a085f6d50000dc8028080007103da7c807808007cf0cb19c801e08024df013b7880180919c8003c19752000240804c930344b8803c406e60002a08955fd0000cc80600801f1b0078cc80982bd32404180806f8300e9c480c206d468001c54e9d00048080020908002c5006f61001e08060e9000c24802a08037f701bcf08012056bd4005010a524001e080052f2586d080de0d47440036082cea50000b880ac0800c8905a2d08050,
  0x8064c900d434817c0810189001304802818cabc006e5384c0008a2fa98c003008006d30200e48022101a18016208097cd000ffc80423f21c000c2081387d001e7480f60802d3b01a15082c408798370000e8812a833574001e2180b8000c0837e41000060800c3e28180044123c80000cbc5828005a0802e25000e0c8060034abc002a08010390d04e0800c0803a2700a01880c40800025b9190080660805a5b000504804e08000593cac08809602961c001204f1b80042080035900737480f6028cf802a201ea6c00420801139000cd0800c8e98b800e408162c700023081f6080010f1a8b6c81aa08277cf0005d0803603f3fc015c1e830400f8058e74002a081410d0002f880300b68d8004214f56c0012083d80001e0802c6907b514801608256010009a8800e0860ed5000034802e0800de50112208044080003d0800223096d79000a080332b0040d48020,
  0x99b4e400e6043420002a08111bf000154806c08a772300001c8004768b340024087bc4003c02607c0042080156b1b2aa880140800a31776fc080422a254c00b21264c80020332318001808083330139a8801211705c00701161b4000e080dff1000508800a0a8b04006645823800200801a2d004708803a080059f045dbc823cab40fc02380bbddc0002080015d00daf8802a3a1144007e0800751006e788004080d4e70012308030d5a770001208000950628a4806c05727c001839ae84002a080019100ce70805a0836863000264801404ba7c0018081040b00127c802e2860c8006808080ff0010588340080eee10001688258084ae5d000348803c0803119005eb080300800209021ab0800602409c002c080058101d02c8036a7ef00000c52fb08000a0a1254f00000c8008748b74001608000c513cf3880060df2b40054,
  0x84dbb4019a080030580699080040802a5f009798800e339724001008003e505fbbc802c0802597007bdc806a16aac0002a296544002a08010b1010f3880240e3550001836a7a0001a021e2c000a056898001e08071950008f4800c0804c2d0166d4809e0800347165ea880520f26ac0020080959f00488c803a0e32b000b4080b713003228806e08000c71a95dc802a04482800340f50100006080005914e59c800e83bb380198082a8b700008881920802a55008e8481cc080358f01a19c80f02380bc001807c9440128b2c684004e0972e0002e65fc64001e020b38014608004bd00f7b4814e08079d501a16080020800bc3001b94801e7cc72000280800f0b02733080320544fc004e11f6f0000694432c001c08013af0ecb748012080161b001d888020080cd49000fb88166080061f2b274481380800be143571483c80954d410000148238,
  0x275ec0084080051b00e51c80d00484a4001421d324002a168388003003b948008e1568040012b4c918001e080016f41c1fc800c0800e6b36e6ac80302eb8dc005c080561701a38c806a03a6080006039b1c00086334ac006655385000fa08000ad019dc4868611b3f0020e08008270074f4806608599ad000048804472dc60000408016970013f8801a0801345006fa48066080c3e9002f18801c0800cb30122a0800832053000107cc350001e9f5afc0026080580f000ab8801c161f7000020ee4240028080025f767e2c80120a2468005c8d0940001c081e8b9000258802c5a70100012081748900013c80b4080048115e8e4800a08002a10d4d9080145a5b88001e08032f303c784801c09c8c4002608001eb08001f305ce49007e0800bb779d2c4825e080022322ac9084d8080019100b7c0805008009055984e0804e0285ec0010,
  0x829c7b00005c8108025504000a01de080006080010d080026b01b4ed000803c4b40016021e10003809c22000220a3f00900000c806e9f43c000c446e858015e0803b5900ed1c812c080602f006914846e08023f90545f8811408608b90000a0801c080d661007728806608005bf013704801208019b100e50880d203966c000208001cd008ed08028080001f08002c50aaa01001e088a4a50000b4802008000f10490cc802e96dd58001e100aac006808165bf00052c801006bb44003808168f100034c80cc1a1d54000c0807d7700033480280802ea503d6448018080130715dbcc80a808000ad22d7e4806c0800c25009a74804a2df5e0000a09ac4a100000c80260801087227b4081ba08005990036fc80e40806983000324852e042e88000c0800f0d0095108026080107b006254804808016cf0009ec811a0bf480007e08078830144ac806a08049e5002190800608092ab00021c800201efe0000a20d1d40008,
  0x12f2f4003c03570c009008520bb000234804808028ed0a860c805a08024c5001980801e080011500f06c804408002f9022fb4802802eb8400120800185165288808a9a55940002080264b03ff7080de7de03c0076032b6800bc5bc6d000163cc24c001e01f15800440807939000560800a2c0334008426f304003e05637800100804b650005b8801a080b2810033448040080c3e30004bc802c0519d400ca235f680068080214900086880668e3744007c03b544001a08004490dfc0080360202f4008808008db162204805402163c00d8080008b110ae486d408011c5033ab4804208015671f0a00802e080141b001c5c802c082ada30002ec8054080315d000d24804c0802c5700d3bc800814654c0010080008901f314800602e9b0001222308c004208f088002008001fd901ca880182837a800cc020360007c45f73800b6,
  0x803b39001880811e0887e8f00003c80c8099a9d7000014809008062e900d09480b8080059908511c8038089254b0000a482740807e7d017a54822403085400d05c103c000608005e70049f88012414e7c0012080760300d89080200803307006a70808808000a70e6ac0803e08016d300409c816c4165d4010408005fb0050d480543c58040018bf2e7c00060808dcb011e008040273180006c17a6d8001408158c5000280808a0c854c002e0ac2f000142db22801d201997401bc0ce4cc00247bdc5c00c20801b050aee0081985af0b000120801543007634817208006110f91c8801804a14800543dafd000680807183006fa08010080003d152a0080060a1cc6500000c80126c7bf000621ac9bc0016080025f040e60801a080335f00c0c48004080485b014c3480200806ffd00194c817a0801a170736708246080121d00209c83b4373acc000a5f78e80006,
  0x5aa8000869763ac00d21fb6d0001801ba6002220c1147b00000480540800ddb00934c802808027730a65e48014080fd550002fc8048ce696c024c0e0e2402140800641069f9c80449eeaa40034702edc0018021b34003c39ef34001a0803e110021e0819608845bd00003c80800b5ffc01142df22400b403ef74002e080172304b8e8800c080008b043ef08008080074f007b20801c08005110411a8802c4db150004e080023b00e4d4805e0807f4b002ec880540bce5000de080017513455c80ea0800c5b005ac0800609bd840072080156500105083b6177aac0178164bbc008c080183700445c8004080767300252c804e0837def0003a88038080512500090880a20800a9700526c80160b419800380908cc1000038803408066b5000f00807208016e5273a148030080092503b33480f618bc1000140800853044be880960802b6d0201f4807208680f5000068800c,
  0xd8630000c08544330001088078a19ce800300a87c80002080220f0048648016081dee5000c7880060800eb900218480200b0b24004e08002c50af19080188b6a60003c26228800460800377017d0c806c080097701173c80c008000bf02793c817a0800035a000b0808c0801147003b9884a8c61d88000e0801d530a699c80100800139092b14801402e10c00904d21e4006608019490dc2f8800a11c04c007a8cd290001608051890008dc80ce0cccb8004e080c457000a04801e30a9f000fa080118101599c806e081f2000520800083080020b022255002a412bd8006009f408004a0800e9b010ab480d00800419026a848044179bdc003c698d6400280e406c00541a42f4000608003a9056c108036080009d06495c802608041770091788030080029300c088804208002c500f9ac803676575800b4c2a080007c089e90f0000d88002080064d01ee8c8082,
  0x83cb2d0000cc800c0c7a4c001e0801aa7029f40807a05c41c000c080614b019c34801e0433d80006090fbc5000014801c080b8c003e080b70d008f9880300434c8006608008270417948094080e4eb0029ac82fa1a829000661176fc0002087e2cb00002080c4083e411000528800208012792009ec804220953000d218d324007808019cf00144480340830ddf0001a48062058c9000220802db3001f14825e01f11000720800a21022fd480f00800a7f10776c8030144e34004a18bd2800ee0234cc00080802479006dc480840b90749000004802a054e50001008004ff008d908020257c30001c08033a3006e28808002a21800ae086d5d90000a4801208001150346e8800c0abda0002a01cc0c001c08008f5033f3c816a0802351000d40840e0211f4001e080411101a6d88064080004f08000591b05a1002a0850f830002348198083ea400b6080024b0071908010,
  0x6e1f04008208031db08905881160800ce5006b84800a7965d8003809c6b1100000880300800059080047f0694a90060080fe2700026880040916b000620804e9500303480786b5bd4004e0812a0100256080600856e33000160807233d32403e212c3a80110080269b000bd880c41dc6d000900800509055b3080380805989001040800408075b50002888018672948010a52e19c00120809e870036708012810d94000410515c001408187f7001de480120810651003cf8801c0800071023820814403e3e800540804e9100c750805c0ef7b80052080671900032480e60c2a280106c9a80c000804f00c008a09f62800820b4a8c026602f2e8010c08005510169b083ea0801b730e3b8c804e0800d550fb4c08056021bd4006003031c004c13db5c007a0800c0b0028d88016abd02c003008012cd000c3c801a080079d01523880100800241007e7880ea,
  0x80009d08000e3057685402002366c001eb71b2000168eaf64002c01be5c008802af0c003805b144001e0c3be000ca0801021176acc8246080002f139e0081b212fbbc009a319218010401a060000c2982f80054474ee00016088d3e500003c8012023970001e01b1bc003e0816763002288803c080035503e120806639b0b4006a080253d03798081fe0808c9f00239480d408004191fd77c80360811ae50002b080760a51f2900000c80120c0c60000e087e55d00001c804c080263f01179c8096080279b008e80806e0804b0d002e7c84aa071db00130287790001a31fe9400720800a99020fd8801e7baf54001809754c001608017b30080408018080501d004cb080360871599000054808a0800329004bf08078080004308001370b2b61005401bb58010e0bc8bc001e08004cd01aee080cc2e3b18002a080033707ecfc800e1441a80006,
  0xe2208009a08064270006fc808c081276100023c8006037d00007e08002592f198c804219e38000784ed31000d001bdb0000208003e5009efc8016080019900ad40812c804858021c080490d00d3508014080016f02a98880120885a4001808003010059e4800a94c1a0003608010c9001fd48114318b6400ea08889990000d8803e08008db03b09c802aa1ef480006080915100022c800632a6100010080116f009e708002080bbed0030048048792d4c006c56932c00060806aa300b2a880180800377006698808a08026d50256fc80a8260b0c006008004c10400e4801e05e7d8006002384800300811a73001e3880100801b55002688800e2c1d9c0070081764b0000b4807a030a8800ca01ad540120080170900ae3c801a0810d21000c10804c0803ca70040c8802c19f900000c08010872cdf58804e081e22f000fac8160d70e7400963e562001c2,
  0x128ed0001e25dc24006c08034690055ac801291a9d8002807861800180807e6b0002b8800608008e100378c80480805125017f7c80060800ae5001d70801822e720007e08005111d28b480420800bf567c0e080266d7624001e0804b1f03ec48801008000ef0295c8802c0800b03001d2080340800133016ae880120aef54001a08007eb003fa0804608013df00333c805404935c003808063d90244348234d90fc401322ff9300244080065b002b08804a110e24002a080048b5c8480801236e0b4004202e948004c08003d10402c0808a08cdd8100002481b001a6040012080041b2efd58804e08000a3bb902c804875c2ac002001ec64008a0801b6b005e78815a2e3734019a080384700434080160419c4002a0800c073fcfc0803008000593cf96082e811073000060345e40014080075502f65c804e239540006408027b303c018800ecc214c0042,
  0x80013d080018d13b24d000e0912b000463fee8c00068f21e800ae0800b15426dd4801403365c0070109b54003215a13000360800f950d750c80c61e717800480800dd303093880582b4298001eb27a540012194e9800721f74cc02940537cc018c0803bd1000a8c81200802c590179dc80ba08001c100e280821c0c4a28014a09b27f700000c802408026270259a4802c08be940012084339d0003d080100800751bb8e7080200801871005d70806604226c000609d808000601a8cc00400804111001b84803c080013d090ad480844dbd7c006c8fbb24000cd8d164000e08f6e000120808f45000c5c8060b91ecc002a08024cd01ecf880f071dfb800541f89a0023a0819169001b4c815408563390000fc857e08b0a5f0000288022080122b00a7c480366abd68003c15d9e0000e08004ff06581c801c83be54000e,
  0x8049370029dc8044042c5c001608007f71bc31880620800509436624800a30bb50002c08003a9005068806408000ad900450804208001dfda9ea4802c080013d0800265063095005405d71c00a608016b500150080360be47c00f6902ef80008353be800640801e4900117082f0068930038203a77c008a01abf800b4112fb00026081e3a90013e4800468d0b400500809cfd0008cc80661054d000420803eb902d6f480a2632b78002a080013704f5bc803627d1c8001008031ed01b5b8803808003f17df2a8809610f39c0012080047f01064880107ce1f8005608010c90046b4801e080051506d240805a08001cd07cccc801c0802af100f1bc80240325ec00121fd5c8008417ca6000240819dd7000d98804807b49803d408119990002e081ec1f16c802880dc628000c0810da7003da080040811fff000288800cbbcec00078080096b016e908072,
  0x800239018db88004080074b00201080a4080eaeb000158800c687d9002161466b40004080631d00e064800c08023b10ab81c80060450d8002a2e2ccc0062060e00004e080010d0d62d4813216610000f40aba9804d008032d101e93880340810a710001508060296610000608014cb00e49c800e086d831000058804209952c00a0080d43b000d8c80140800cb302f024802806f15c009e4a10d0000608009490182248046080060d0b0ad8805408000fb03e070809808009f5003c408028080065b06c1508078d3530000420c04a40020c98d2c006a13aec8001eacd9340014081019f00570480281e9f0c0092080094f85b350803608066890040dc847408015830797e482bc8ce2e4002a0823d590002d080900835dc500009080540812f05001de8802008dfb8000c08143470000b0808408edef50000588078081bc430001488040080026b2bbbe880964bdefc0018,
  0x8000d3065e008180080207700170080540800c31006da880dc08000bf025e6080061f6c5c00121a0d30004e6842dc00269d40c8004208982c70000d4801c21aa7c003c0800bcf3151ec8042080164f1762b0803c8661480038080025f046f8880fa08026690025a4810a2b6ba001180298b00014bb34380144655000004008044c90478808042089b21f00006c80121a377801280800527002b78800a0800e6b030c0c80840800683008034800809456401f601fb3000c82c1be00184082e139000108819a45709c0034989a54004ab3d8f800280802239029118800e08048e5000454806a08013370012d8801889b8d80024080083f002190808c02a93800221603d401b23e52d000c408001df02c86880c2080a6cf001da4800c0362b4004e80eed002e008001c92b5150803808046d50040c0801c235f98002a080036d11f2bc806e,
  0xc0440001e140a64007c0801acf005034801a080014b08001a5014fc9002a098fa2d00001c8042037d8000701d59200020080008328d9208082080f76300027c801a08013bb002678806a08001d33e0dcc836009966c002a038f40008c4b50c8001208324df0002ec804278ce800006080016100d78c801e92c9f8000c08fc8f900002081000802f4d01d46080020d627c00b40c29d401eaa594200200080010100eea08010028ec000860907ac00060a3ee8004801bd280028031218005a0800137080015b031e0d0048045684001208007c300b9a0805408010c1009b58818c080134300df20814c065a58006a0cc29400060804729007068804a0f89a4001e080472f00bdf8800408013930019b080265c2e5c008a07fab000c002a350003c5a8318001e0b660c000c080c2ff007ccc80c6080365900f98881b60315440156,
  0x800067040e68806408001612735a0804e0800025104ed480067e2328002459c3d00038080017b080018d00adc1001e08021fb002c24807c07410c00420809a13009498801202d4bc017408009ef00ff3c80845e0b0c001208000a70da9d080d40800623002ab880e474ca2002b612981c006e25cb980024080e2c9000370800a080c461000d5c8020340d5c001c25416c0026397d9802fe08ac0c016e01cb60000e0802eeb09650c8010033cfc0048080d17d00018c800808002a1048bfc808202cc40002a5ed124002a0af788000806ac58001e0a32d400060800ffd0124c081080800b110592308042080109d0023d4802a372e68003a02b4ac013a084e3002bc080259d00b8c88008080ca39000118803c08004fd025f30803008006f141e7f080340800eef005d48808cb2c190007c0801a21141bb88042b255ac006c6f7164003e,
  0x34528001e082cda100005c8060080048b7ed75c8186080b0470022f08136c3606c003c08119530046bc80060800e8f0236a0802c01a4f80028030a380092080483d006664800a08004b1006fc080aa095ea0d00001c80300b9d273000004804e081692d000230801808032f903f94080e409b2280034080470500dbf0810a0802a89000d3480c0083aed300004c8250080280d000b4c807e080011508003e502616100660800043080015d8a64a50002080a97f000a90802463ada8000a082293d0013ec803c4512e4003208012d1005f7880461d946c00680801a2d05e95483a210d4280024080296905c17080160259440044097e9f3000014805e08000672a9600804e9a098c00068e07b8007e10cd9400380819f150006a481b60800905095180802a2c0bdc006c08024050df5dc809a2d2fa0000c064ea8007802e728002c080134916214080041d46a80200080038b029e8881440800175011e108024,
  0x8008f900f4a08066080b4b50022c4802a080033d013d00801e08075a100061c800a43c350004808a7bab000060803c0800dfd0010988026085f1cb00025c806418579c0050080011517cb6c804603da58006c0f6450004e3a1cc4043e080032905a6d8839c02ff400098080006d020b70813008001f316f5f080240826b9d000348800e080026507f27c80120800e95001a38802401eb60003c0d038800be08000c701be34800ed4ccf000121dd0bc000a083a213000258802098c458003a083f71b00003c805c08006c50332a4802408005a7011f5c800a08005ab0042f0803e081b27d000f148166030c4802660a0d6c0030655acc001e08027a705d0208030080187f02fd40801e08014590574648010081740700258c800808178af00235c807e0b03c800ac0800083113a0082fa080025108004d5005ff501320804ded0177d880a231bb04005a08331000fc07d1d800384e69c80018,
  0x807ba1004f1080a857c58000100310e0011408000c70800133061b490008082d30b00053880dc08003ad030a50803e080023303122c802808003fb008d5480022815a0004608010b104973480063c2f880078687b280014080742d000610800c274e5800220ed65400180832b9900018c80780989c4000c922d7c0014256354004e08150010034888130080445301048881320a37d7900000c81320887bf5000030801408008ad0df498805e156c3c03bc07bf8c029a080136936a6a0803a080ace700051c80480801ddb001be480200260ec001e080292100fee0800632f05400160814c630005288036080a1870002348026023bd0009c10df08000a01aafc000c055884000e0841aad000110801008084050002d0804e080b11f000d2c800c080d5770038f480021b5c18004c082f3ab000180801a0800bdd04961c810e080010d08002f9061191006c080026b2cf2d8801c0e1d200080,
  0x8000ad08000c101dc45019608000f108001070c6db100620800565324e4480ee250e9002665d6d540010080a10f000a8c80502499c40018585434001e07b71800060805fb300b20c800a08001a302140880186ed49800121d39dc00b4080ca9d00063c80843ec6c400b03d7ffc00b808093d700273c80320804801000560801c1ee688007806c4c800b0cc3458002e08232c043801d364003608032ed0331208020092ae0000a07ca4c000c08000c5080022d11982d00ec0804f3f005dc481f8081c42d0000948010cab2040038459a9c002e080062f04f740804e01f9ec00f007e78c000ed19348004c08006a3005e5080540802467000a38808a0a0cbc002c12f9f40078023ccc004c08007570198fc805c080069d042fc4800608075070077908034729408004e40eaec000e08003fb00d15080a208054f7004c6c805a08174ef00036883e4,
  0x80159702995c802e080006d080032902bed900480a49e8001807bd98001e086ab770000fc800608195170001e080080800db7015af0800406e058002a0800c31004fa480cc08029f300f504802a08016d901aa1880120197640036044c88000604395c00320801d230396f8800c659d7000be0800b6f2a15848086080323503e15880220809fe50001ec803208009c7010d80805a080d32b00057480166127e0025a08039cd006e24820808019ed0621cc800c6f12fc00ea0804bd90193b081a003b11001d2080003b074874c13407a0a40010082b9c000675f198006221a2d4002a0802a6d05c120801c0816dc500010880600800059165798804acf42c4005e0802ea3001bd88048080510b00e77880380801115001b0880de03ebcc008ec156c0001803fe70007e067bfc005a23e6e00014b24d38001c024300000802ec700022081087d0001148158,
  0x80142100f3b4802c081ab81000304801808008c3005534801061d3040024076a7c0018080022302c964800c05bbe400a203b0d00014053f08000a239afc0074080fe050004e480160801ee30357008234080d2fd002e38824c080aeb9001200826a080146f0445d48018710c4c006866c884004008007f7253bb48002080024b080031d006099007e05927c0048080010dc3520c811a080bef900524880122dac54001208370f7000460801e080078d0089e48018086d31f0000a480300db80c005208005cb0038d0800801e2600070aba74002221de2b400020803b530011d8804e08054df002c2480168883f0000c080026b0de5b8806208062db000394801609de78000808001d337a378800c02bd0001540800133080016700c4990158081889f00141882160716d40010126594000213ef98003608004bd3d04d4822e9c8050010e0803b5f061b7c800c1fc2d4006c,
  0x866b400a208003711d1b7880460803ca70028a481b00cb634005001bdf4000608015cd09dee0800c08051a3003bc8802a0b78b400060ce068000a084d7d700012c805c0f4534006a0832bc3000498801e08003fd00b9ac803c06108c002a2fd000024c03bf2802e408000ad01c360802a0800f67091a148096080004f395620803c08003a90365d880182d24c800280806e7b0045a88036306c6c00020b1788005404397000586986a0004203de840020080db67001a2c80a806a69c007206df78008e03a08c00320800175032ae880ae0c780400a20815e45000118803402ece000c03db420003c2432280012080019965775c80c6080098f0115f8812608118ed00365481a033b8dc010e2c119000a808016ed0622c0809608321a700018481ce25244800480331e8001c08000950982b0802a08007e1c3e8ec8048,
  0x7016c004c083639b00047480323a3f18003a334ee4001e0d0c9800680802bbd00e24881d808006d320bf6880923a57dc00d00802a6d01b53480020800ae501dfb0800c08001c1038708802e01b8ac000e0f0680000a1cc7f4002008011a1039f6480122e90880084080356f000d0080307ea4e0002808018b90a5c90808c858ae800587031b801ca049b2c00900808eff0093dc821a325e6000840800223149c8880aa0822dc300043c81cc0207e4005cc5ff5c000a173a6000361143e4014c080ff2f0010f48004282b4c01b808007e177c624800608058d5000b1880287dd40800140d10600022081154f000e04803809507cd0000148076080103f00c840807a08cbcc900008c809608001bb00dca0808e10b1bc02b22b60200002080121f001d3c801003ac8c00140800cf714b57c803a080365903fd2080d208355450000548020,
  0x81190b0000e4803c0807e9b00372c81740800f310994bc808c1687e40066081fd3f000ef0801608005a70fdadc80320801e4f00b9c0847a0df8a4000c53d35c002e0803a6d0072488032020264002a0801cc90064a0801c080006108a198801e52faac0048080013904ecb4800808046cf002da480100809f53004b24805608534001f6082df830000fc803802879c00600800b6f0022f48058080065300456c81b0080b1f5000594801e1dc868001a080022d0089448058063b7c014078b68400160905880020083201500050880100800067080016f053299000c08001a501d1f0801412f818006c08002f507f250808e08192a70003fc83c0beb57c02660801c3d03030880040800b9b016ce08054b67888002006a64800a80811a4d0000e8802403fa60004008006b90265e080200224600012080cdbb00334c8010107334000e08022a3037c408046080addb0002ac80240cc1bc0074,
  0x8470ab0000cc803e0bc7c8009a096a21900000c801a08bddd30000508048080160713804080d0085df970001e0824c080a6e70004f8800e10d134003c080dd23000124802a1e8ce0002804e150002641d88c00303ac8d40084338fe400640801247003774801208047dd02d69080500800c6110b8f080580802345006d2080025d35a40118080052f41feec803008009ef018a8c803805b034003a20ae88002602ed9c001e2a3be00388032a300068c00b80001e100002b6ec7f480520800097080028712eee1006e03dedc021604bef80024040c9000580b886000b00f524000b2080008301d19c8060268b24000608008dd001fb08026525164008e0bd6a800ea0851ce5000204800c080148d008dcc80120800dc90026b880060800283239acc8038cc0754000c7f5a0c00c0080236b01eac4803c11cd64000a080001308001990f4bd90072,
  0x4b58a4001a08008f900aff08048080296500be40801c1411f8005c0807a27000430806008000a73090108010080037102241080f008b89000380838600058081a1e3000090802a835644001e08035a10010e080780541500020721bd0015a0870b79000054807a0801e8f034af8828808008dd054a48829868ea28015c7160100002083bd5b0000948024080034708c444801808123190004cc802e080011b1cf5a88020312158009609068c00520800923184b7880561f96dc000c0e39540004080163d007b9c807808513df0001bc810a081293b004358801c08000897f39e080660801609008b74803c0801b05002544802a0803b45001e4880080800151121718804808000c708001a501a909003a56bd64002008027af000e1480d20800313008fb080584a0a6000840802527001ff881a006908804840802f83004770800689888400205df38c002a8f79d0001025adf0004e,
  0xd49e0007608029ab000cb481fa080b0510009808030bf7fe0003a0800e870024548030081053d0011ac80ce0800e75001030801ece158c002808004e1003abc801e1292b8009e08066c500316480061cb0200028130cb0005c0804e790075f88084264650013e0838f4d000064847408001fd080022300c36500700a0854000633ce40000e08489a10002fc801608bce5b0000188006459cb4002a080085f003438808ad35b9400260a790800c4080013d00fdb0810a0a42cc0270048dac002220ac780006040f44002608003ad7f0ae0800a03ee140012080025949fea880360800fa300420c800e0207a00010080026b0636c0803803a1b0000a4c118400189b916c0006080843b000780802c19a248000a080015d08005db01074d0072080060d00279080060915237000024832009c52402ec080082797a124800c0803b3901d0648008733f6c0070,
  0x29008c004261ec400004c29b9800120800097037e2480302e662c0054080121f32dec4803e080251900d8708036c8d424007ed43c3800100814b4b002b9880bc2cb0d0006004541000120800cfb002c4480968e7800021468983801d00801d9f00380880061fb874002e01df1000aa84e05400120211a800ac080001f087f00c20a0801e6d0009848134081a8e1001cfc811a08131ed000950802a082c54000a08318dd000048804a080006d4a3aac802802e4940018034674003008016b52141ac8012054750001a1ecc64013c0802197003da48014047644023846a6c400020800ed524cea8803008021af0008d88090080312d07ef3880781379d80064309b10013830bbe0002c08051d3008d28816c5f49f000d2a9f23c0012223f0800aa080dbc7000794800a080003d08000715aa501001e4228a40032,
  0xb51b400580ff4ec01ceb2099802241d5e2001d808119e90003f0800202356c0010086dfe10000b48018198fcc004a0812373000128804c08013eb001f508008daace0000c081e4f90005f8807e6ac2dc00540a483c007e0802e0d03b308803c082d96d00005080a046221000720fcec400ec76c47400fa0805beb02058081440800de505c9e880c20803023004a2c80065a993800b8a6b0d8016423d85001aa046f3c00940801b4f00114c807e055d58001e1710e4003008032cb058b8480560800f43002630804001a7f0007417ef48001e58179400a20800a3d19737880129bb984001e080568f004468807cc8031000386a9e400064093ac8001a83f9e403b20805a3b0005a080de28e1a40092080195100098080888a0c30009008010c93a4bb0802a080262906435c8026080038f10de308036,
  0x81b5ef000724804808001e7013934804e0812503000508802e08001610658bc802cb5ffb4011808722d50000cc82b8a922dc01e60801bef0055c8802c08005cb0593208036080dc2700087480063073780006080410b024f0480160338d000c00800923007a10801a08015f7000a3c801e08000650800481032501000a080d7db003da4800208029a101133880b4086a800046082169b0001bc80e6055798018408000e30800239048121001408005ad7d048880a229245400a808982d9000064801208ff36500004080d6d6d24400200809413000e0c800601bf080040080014b727de880300354d800aa378e8400d003096c034a080082900796080d804cbb00024080018d19c138801001e168003621cd2c00145e0e7c003a080112d0507c0800208012d1003c44802e023be00072084ba3f00008482120801051006878806008022f700f4d8800ac27fcc0012080025187be2080f204e3040084,
  0x86929000340800ac100208880320800de70174a48004141354000c08f380f00003c80480805e270231fc8026037d98061608000df09fcfc800e044f80008a0f08fc0016060840001208016a903b2a480140800095080040f0284250090640cdc00040802eb701149c803c0818629000204801412afcc000a021c480024081b6d1000bd08080080062b0068f08048080c4610014c082f215db9c004208fe38001e847224004214e3f800120280d4003e2d8ae80004052b30000e01ccc400160800907016a58801808000ef08003ad0148c9004a08b5ac001e07503800160bab9400d208000b30cdb18806201aaac00ca909c00012002afc00126080345700063c8038349394003401c8cc0026080422f006530808404db48001e050c44003c242fd4007c02ce740008c9e8f4001c5a07bc0008,
  0x80a5e900022480e40662fc004c0801619006b6480200811cf5000154800405730c00260db4a80030080092f0cb4588072080321d030b1480960801dd7015c888042038644004608003a10043f880320801b5500a6cc8028032d0c00480e7f6c011008004bd08005110043fd02201535dc003e032f7800b2080026b08003fd018b9501221c472000420800e21322fdc8186022af0007808204bf0002e0806c0802acd070f18801e084dc5d00005c80ee05433000480800c6d01aa60800615e1e4007e0230e800080801e130d7b88800abeb4bc001410daac006a08011a727c9a880180438a800840800bb73e3c40807e08002a502900480440804e53004a44801e08001f32e00008016081fff3000dd4804e080036d00d848800c04a6a00012081fd5f0000cc80420b5ff8003c08278db000600806c11764800f20806fbb001cf480880340bc017c1323ec0136083e6170002d08020,
  0x80244300281c83b80802b1300f30c8066080741501584080d208998150000e48020,
]

theorem S0 : RSFrame.seg 52065036000000 52065036997826 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000441050410111050411500011515451045455441545550410454404015151445051454414450400441444551551554455515515514410155541055455514554451114515105441555455411554555514554455155555555555551555555515545555555515455555515555515515515455515555551555554511555555515555555555551555555555555555555555555555555555555515555555555555555555555555555555555555555555551555555555555554555555555555515555555515555555555555555555555555555555555555555555555555555554555555555555555555555555554555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065035991808 0x0 D0 7600 = true := by decide +kernel

theorem F : RSFrame.finOK 52065036000000 52065037000000 52065036997826 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000441050410111050411500011515451045455441545550410454404015151445051454414450400441444551551554455515515514410155541055455514554451114515105441555455411554555514554455155555555555551555555515545555555515455555515555515515515455515555551555554511555555515555555555551555555555555555555555555555555555555515555555555555555555555555555555555555555555551555555555555554555555555555515555555515555555555555555555555555555555555555555555555555555554555555555555555555555555554555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065036 * 1000000 ≤ n → n < 52065037 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065036000000 52065035991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065036 <= b) (hhi : b < 52065037) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065036 52065037 RSData.cov b hb hlo hhi
