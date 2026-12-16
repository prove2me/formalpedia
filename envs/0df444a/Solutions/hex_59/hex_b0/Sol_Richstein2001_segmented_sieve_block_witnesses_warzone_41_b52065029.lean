-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065029
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:16:00.662539+00:00
-- url     : https://prove2.me/submissions/3faf10f9-610f-45d2-9023-cbb64297386f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065029. Every even n in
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
  0x87beac0046088930b000120802402203800661ce5f4006608005db1ce0008030a93f2000381114f0000408007e100ad28805c0a679000182463400004080004910000531d872900021c8b0c00d653620800180b7af80020080650b0148d8800ad221e400620384400070024ba0041008013450e9ec0811e08004bd01c8548078080009708000ad0ad125006c0804f6d002d0c818c0800abd062ea4805008001b71cca2c8012098ea0000a037ee4005c4ffc6c0046080020900f0d8802c050fb0004805c1200030080c25d0003408010080118d065ee0802c08000c702e7f88036080092f5183cc80280803a13009b048006089e8000741429a8000449eed00032080076d001ea4801e059ff0001608064f10004ec800e0804897016298807205488400240802f0500c94c80120a03180060080187f0e4de88016089bbd500003c808c02330c156e,
  0x80992900041880c4a19280002008001b715604080e48c133800300813edd0006988066100000d947cbc805408024a100219480b2080f455000e4080080384500046080064715ee74806e3492e8000c080a6ab0004d0800608016ed0146d480820800a7b02e020803e080011b039a1c8016080074f05c3b880060801f67011b8c805c4a0074000a080f60b00546080900802c17058e008080631d00001008009710056a0811c0ca958004e0800e2f672e74810e093e90001c0800d555d9d3880020201ac00160801297001878809e033b44003c08002a54025cc805e08046df007bd883c80312e802d6d9009c001808007cd569af4804c080260b0225b480360800713337c38800c9b0b50009238ed5c00040800ae57364f4801e125d78001408003b9019300801058aca0003008000e5118080805a028fd40048080038b039fe4800c02163c003002d834001e080098f0029b8800e,
  0x80539f006134806a0800871694b00803e44716c00a208c0c00064080011505a82880b408004a900dbf08006b3dbac0048daf09400800802a13052094803c0800347080062f00797d02d00800e1700fdac81420803215014bf880200802cb3001be8804c0802af10b2200803c0801cf91270c8801e080023b080049d00855d00b4709a7c006223af200060083a73f000620803a088d0402ea0a259800280804729000d088006082c7c100075c80e6080092b40ea1080b808003296cbe80812e07392400ac09682a5000024802408035bf038034802a043e9000324c48ac001c083cebd0000cc806808000c50f62748048086cbc00062e3a38000a080a57700083480c2080195b02e150804c042978006208021f5002fec80340328d40062080363b03d5f88004112200006c08001cf00c198802c313e70007206044c005e0800827031cb0817a0800dcd00e40c82763309f0009e08002690158148006,
  0x739668004a040b7c004236d550000608004eb01b93480cc80752c001802c96c0024106d9c001808022e100466c8012bf0ae0040008003f5ae10e0803808039cd00113080300a51e910000108010081c18700045080080837ca90000e0803a080007f0c3b0480089c01ac00ac08001df4dec5c811a0c5a900044080358f01bd2880ae0bce9cb000004804e083328d00007080760800025080009719754501165238f800b8080b1f500064880d22c0f0400381aea9c00ba08a3800010080003d08002650709e10012080325d0072b480421e12d80080080018500c898804201d58400060ce8780088021a98007208003e501134c80920805093004f1081bc06555800a608000e9084c9c82a063309c0152344248009062fd58001206ead4004208003e502dce08006080361100088c804c0827b0300099c80cc08000f10d467c80300a2d2c007808071c301df7c8020,
  0x196d88007808007454b0168804840333800560a2394007eb66c8000d0083fa0003808066b5005e3081b40ab13802ae08002e7077efc834c08004690074ac800e08009e30aa2d8800a08047830152f4800627bbf800080807897000428808408079cd0011c080120802659077cbc806a04b7c8006808af6800100825015000df880020801945005294805808058270018b48018051d8c0006080263f000c1880500801a05042e38809a087702700006c80500802485003d3c80ca7ac3a000c6081cc9d000174802a080025f19e900801a2bf5ac00c61635400042089a55300005c80421e3d18005a080285b00bc5c80220fc84000f008000a7080e2080620806157007e14801608c803500003081140824d0700016882dcbcf3d0023a080026506e8bc801ead3160000808006d901bfd0800c03c8380006083eef70000a4800c860f24001209ef37d000010800a080280d013764805a,
  0x39e9180034642120005a080d28300297c80080811e2b00055c800c019d0c008e0802fd100a368807e3e88e4003c32a9e40060070b24001e08009430099188038080a98006c0800139173f50804802ab20004846e9b0004c1f2708008681b9140078109fc40010039cfc000c0b223c003c07adb400d2080017b08001d30eca19000c35049000120803e6500102c80eaaa4618008c085a1af0001c0815c0289b8057616f33c001e08000e508001b705ef6100cc0566d8002e092a30700003c804e26b2f0000208003010181dc8028080095f05481c800e08031190102a0804652235400783c6c6c00120800a810015c0804209f32400320802c8700374880040351f0004808003ad54bc4080680800d3f0062908010112e90000e08cfacd000044802a0840e770000a0800408009a31f3f98801e0801b830368c480a84f95540012,
  0x82582900036480660804859005858803a131a84017a08006cd0110d080980801a89000ca0804e0de2ec005461be8c004608002e31b483080c60801d99001fd4805008959d70000948042082d3ef00022080960800265008edc804658666800f608028d905406c8038024e8c002209c70800a80c445801e008003a115ae488102080067f13c824803e5962d800247703b0008e08000e31a834480260c899800840800059080032918394100280406500410080058f01955080de08058730003ec803a0a6fe00008063130000402314800380803437002048803cd98f200022048804009e0240e000180a3e500046ad630400300800089080038f0c7e5500380cfd8400400801efd000fcc801e0803bcb0005e8801e080f9fd002acc801a7209b800220804c7900852c80e405094c0014056be4034c0a044ed00000c839257f44800480800e9b0047688030,
  0x8132650004bc807abe136801540802c090c078081b21ff89401360800c110117f081802020500020a8a3d0002414c968004609f27c001edbbbe0002c081b9d7000188800a080031d31937480740808aa3001e14803c080739f0005b4802a2cb240004c0961a79000018824008004090054788158095608002a0b8ccc000a0bf4f000960800449026e44801404746400340b376c00200810cd5000f44805a08016db00b560801e03dbd400b40800b6f00ae7c809408004c713b4d481e20aec50001e080908b0024d480540fcee4006008bed41000094806a08023bf003f48802a08000c50800277017f4d00246f9b4c00362ec9b00008087277b00014080220800611080064d002bed000e17ae6000062a1f3c00e4080031d03180480520800eb10064f8800e6799dc037008079d90009cc80b408043a9000d74806e020258002eab375c0038869ffc000c,
  0x80076d002ae480f80848b5300016c809c17b6cc000a06a3980024080004f047b80805a080043f4cedd48072b7dc38000e080062f00509c8082080074f5a2928802a03285c01ac080cbb9006dfc80840c810400160557b8003074f2980050080163919e308827abaa23c00140802e7900ba1c81e008015c1007ec4809a0800755167bf880203d2ea800a00803d75000618819a08007db0579a4801e14dd18007002671800506b3a9800a009f3ccd00001880140801c3d0029008064080746b002a78802a04e81c002408151970003fc803e0ea4a0004c1c4dd8006e080028726bd8c80042dd2e40030080008902ee3c8008917efc009a328e000026b45a8c01420801181006ed080080800e7d009a608034080044f2ccb3880bc52c4c000ee10a51401ee0801c810029f8808805c5680006080397d0093b48014104abc00880815dfd00021c800c,
  0x4b34d0002a465b5c005202047800e408018c7120e70806e08005cb080fa4803aa350c00032081241b000244801208001d3080071f008fc9000a08000c7014c4c800e0806ae700de8880300809a4f00e4e8801e4107bc001208004810429388066080122b0080848036059f3000f402fb680270080417b004338819810000292bd29880141d9ed0003c0800277008b88803c080055d1649008030080c8930017e08036025b2c003462c5a4003808007eb01bb8480282a80640068080024b03514480241bc77c001602af4800960803d1b000a5c8062080bd8008208005c900acbc80300963669000024800c02405401fe08007d317aa20800808024cd01f6f080220c81b4005c093b4db00002c80c60801855001448812c08000492ef9d0804e08008bd77eb4c802208063b3020010801408091f9000998800a0808b1300033c808c0c550a700000481a8080a83b00015c803208005cf00753880100800fef1cfb188132,
  0x180001f0aa4c0801e029ebc00265a9128002a21ce44005a08024a1000970801609b5ec00320c1b200018d126f00018080152b001940802e080199304b2f480c0080069d63b4248032180000d1d6f0080d00814f450004e0825a08021fb0b6a448036081642f00044080ba0801625002e54805815c36c00ce08000e506f88081aa6f403c010e08051df0109f0807c080024b02fdd880140800dbd06c370804e080009db7842c801c080010108002cf027aed00de08014e701bd20801a0800427010604801602a300006c313608006e1c66fc0022033fa8003008001bb014f28804a064b3400a80266cc02e601a5f8005a086fbab0000e480121051e0003e0806a4b00e5fc805e0395b8000c01b5d0002013da70004c3669a8007808003d7d2703880c008172f100016881680838be100016880a20800265074b5c801ab078c000f008013d50048a0803c0801079047948800c,
  0x80296903335c801608006550a3020805417ed58001a080045d0281a4803a2916900066466eb400a802e2e40014268b0401da0af5e8003a0279fc00546cba5400364275f000ec08009f50b666880c45fd57005b20803d6f0016a4802a038ce800440f26b0001e0808963003c4480180832f2100019c803a082382b0004b08048080004f080005322c801003e0800bcf016994800a4d28f000aa0808a85000fac8006107a70000a080094d2fc754807808000430a599c803614d06000441fb2680010289638003e0801efd003d54801e080038b00794080668c975c00062686b8003c080150b001610804c2aa578005a234a1400e00841ea30000d480284f06ec007a080005308001f31c1061000411869806e0080114543c5c880360654740010080bc1d004e9c8006066e400018144450001e0800b93009c6c804a08ab40d0000408040,
  0x3977c00240652fc00041007dc0012024cf0001408c648004c2c4e10000e5548240064137c940014080068574657c801e08032290073588064080003b048d808020061640004c0825127000168800853e718004209af34001c0d36a401340f413c00de08001391345b88282166e2c000a0d2360017a080092b0023f480300805d6500335480c2084758001c0801a7d000b7080060800313020e8c803c9ea924001a31d39800228cc7fc00a2080143301e4b0802603c49400220800a67002040800c08067190131b8803601da0c002406396c005619c6e80004278ac0007203756c000c034ddc00a8757bcc002009428c0078d2d28c000a1c8bd0003201d45c000a3f130800c03ff8880024add33000020800fad00986c802a08007610035d88006,
  0x21610800360800059427c7480840bbaf4003608026f5007cf8805c48a8a00058ae0b70000e08092b900158c82b80916c400060949e8005808029d705479880120471e4000e080062f7c15d8806a080022d080077900756d0036133d88002409d2600534056268001a08001fd00cc8c801608594b300007880b66a6f24000a01a4a800029589dc001e30a5f8006408714f70000308026099b8c001e0809c4d007e88802408316a90005c08036084cb050001c4818408000e3080033d030d2d004a0800407038378812ccc99e0001c04f2a8004208024fb0016ec8090080010d196d1c805c080085d00378480425877f80030080143b001be880701ad768004ab6561c00540801ad50967dc80043aa24400b6a1cdc8013250d6c401660800bc3321be8803c977010000c08008bd06655880aa08051170037b480280804a1d00f47483a20801079078c308176,
  0x2f0d001040e4db800a00841b0d00007880320804a7d008ffc809a0800f17002d90838c080082920462880de032f54004602df90006004d850003606f594002c01b3a400c0080035501cafc804606054000720800e9b003ccc805a080c6590001c8817c14171000be01f8fc00060800827007c38800c08031d50292b0802608072c70002bc800a0801d990077108012080042d00915c8054080099b294fcc803008007cf4e4d648032080214f00532080180819b910000b0801e6c200c0040080ac27000504805a08004d500408080a24c99ec002617abf0005408048b9003a58806608066eb01b524804e77cf60042009b0bc300002080340801feb00f528802a08118b50001d480a8080636d01ca3480200804429002ee4801c08003c708280c805c087664000c0378dc0058080f7e7003f3c802ad482d8003251edbc001208006f10108408030081c5df0006e080185e04f0007c,
  0x800a9946d37c800e176990001c08000bf077d78800808005091f58d880a0067db800982eeb48002a07f16c00724959a0002a540e5c0052119808010a08003fb06701c815a124320006e0841c8100018480e21f95000066055e0c00d423a83c001202a2f80024028de0000a0801a2f000c24803e0a75d000ca080335b0069e48098080085f108afc81001bbafc001e08610eb0000f0821008102fd001350822a0801b2500649480120800455239b788022082040700143480081926440024d699b400423d5688000a0296340114178b6c003e0800bdd00c6e08010080017505400080d80800a8500dcb0818c080011908002a102ccb9005001f748007c080298f0db2a0800e150314002a0810777000b90800a17ae1c008002491c001809655c004e08000bf0ea3d0801c082dc1100094880600783d8001408047bf03a5b08010,
  0x805567006bb8806c08373970002d0804e11cdfc00e0080148d015a9c80fa0802a4f000cc08164d16c4800dc5bd04004ac0796d80012033b2c0046080103d1785d8801202a24c00620800409006350800c080296f0355e88052a8041400200800277025eecc00a3ea3c00006143994002c08006d301669480100800595aeda94806c01a73c000c0800ab515c534801e08004252346f0803c902658007808003730058988098082654f0000f8800608008c306b1c4801008023bf005274806046710c00ae0800101080013304ec3100e009389000100800d816313b080ec0804fbb004628805a093042300001481c005b854011c08008a5c62c84805a0800e5d0062c8803a70119c0048082723500018c805002e4fc0064080042700e55c80fc080222b000ccc80383b71e40046080258d0044e8804429da9002bc0707e801ce06ce1c0044080346d00944c800a48d740002a,
  0xb5ca3800188717080058080015ba01ec880500802b27000ed880580800283028bd8808c05333003100ceb500026085f99b0001f4803a080050b0042f081be0801093000e4481a208000b508000c703f091003c080006d08000e30af6c9001408004c70b2a508046081cba9000114803e06ce38000608004098c9c548028080064706d524807a080975b002a688058570fa8006c08000df1344908048078960000c080014b0148f88012081898500012c802008006c500343480787caa340048080028108002a10293d500600860bd700008c81c208000c18ebb60822e0809497001b74812cb8390c00821749d8002008006fb03d97880ae0800c890637fc805e01a430000c0801169005f28802009f9f8007008001b725fbd8802c08003f100490080ac08006d30081d8805a080051173eeac80b60814a170000f880280802c570a5408801e045c3c006e080160f2de4a080488aec500058082aa4300006080240802441004638800cc3f780000c,
  0x8384c5000138802a0e8fbc00a80f087c0006aa7e280122080061f01c2a485b8082af2f0009148070166fd40012043020001e080574d00c96c804a08638ef0000b08030354ad00004a5abd800240802d0702d1e08084082e78014c0800d3f01624080640801a51103278806eb8bd24002808002e79f99cc805408173a700285c80200806ca900274c801808065e300d3dc803008038d700115c801c08004490d1b8c8026036f50000a3fa38c001eba94800006dad9240008080033500938c8046081ca530000a8805008013df005ff8801009d548004808004c700c198817a0802875005ed48578d43594002a08000df0a3ed080580800049080031d038fa1002405a4f8002408028490031b080d2087e08300012c800c0e70e4003e0806283006178802e0801c130f83f480302a3aa4000e01fd00000c080259d000a18802257195c00740a465c0036080074b021670803c,
  0x800d81007b6c808c0800da35af9448030345c4c00580805c4b00bdfc813a06cec00006081652900217c804808000bf0a240480220800029a724a0802668eb9400b2080c5a70069f0800c0802cff002b388020d08a28000416b630003e0819d9b00010480120800eed0c0410803c080020b011d98809690100c005208146690007088012080553d0011dc8002080002b080025105ce41000a297bc400620ba1d800220807685004944802a1f4e500054020ad8003e08013070db1dc80820808cad002d7882c635850402b204eb38026a0802e2500447480161dcfb80080080715100dd9880600802a1d084338803c0800935007400803a08002cf02472c803e9202900046080ca010005ac8030080a7d700bf64800c08003554a265c803601b720002a080092531d6348002080a22f00065880520e304c002c08014452eba3c8034080006b080006d042d750008045964000a081b937000fc08002086e3710001f4803a,
  0x80477d00033c800626c838001e08087a10008dc8018080335f004104802608001c10800371023411000c03878800160a02cc01701c455400be055fb00008022c40001e9711ac001c0800959b6dd1481620435d802600801931027a88802a06fbfc001008113590034a480b0a7207c0054087777900004c80720806b750004288066080009722b61c81320800c8901e898819209058c000608d11800244d89c0001c156978003836e038005213ddb4002c01b0d4002204c7580014080003d080095f044e910070986bb000180848629000120800e0800b1161b154801608008cb1043e88090155bc8003208018c1129ac4801008000c7080019106813d000c2460b400666e7c30008a5591f400c802170c01500d7cec052004f77c000c080008913b1d4801a084fe4f000080800a49d274005a080e1bf006d68805c4c9f000052,
  0x77525c0054814934000656ca5800362492a4002a403148005408218e3000520804ebad3ac008e08001a5013518804208000490615e480960800137087168805014ca5800720e436401980cbe7c000a080010700d9b0813870614000380e15f003362c3104001c16b264007808016f7028adc8008085a553000044800601fa20004c0805e2b002238801208001c909204c81380802f5700245480120823819000e70805416ef7800020801b050034f480b408087bb00040c801002e8240098323374000c080526d008134803013e04c0088080dfab00063c806608190250002588224080480b0445f08280080179b000b708002080f2b9003fd48040d59b4c000e09aec190000108040042750003e4e11bc001202c390003a46484400de04bea000aa162e74001c2be42c002617724802c208030b90009cc80a8,
  0x2be70800de08014a1022ca4803602af000032080027708002e300980d007e0802807008a208004081292f001c38801e08007510266648032152be8009c75b0c00012531dac00a208004090876688012295544007206b2d0009c16a2b8001e14a07c002a0806c05001a68801806f7a800600866a450001188048082aeed0002c880be08009a9034c14808ca16ac401020307f00274c08a4800c81dad180010b5b34800241167f0000c080565d00310880120801f9700c60c802c0c6e42d0000048028080a0db002304801a0801d690021e88072080f4550001b4803606d868002818ac08000214d7dc001802009c0006080057702b1d880401c0b1801d608003ad3a2bb4804608c6bf300006083de0801639004f14822e0803acd01ce488084566dc000420805413000834800c0801f7b0040d48056080cd63000f88800408a045f00009080080b16200072,
  0x801c09000c848080081907b00044c801e48c448005a03776c0016084fab30000488020080490d00fab8803c0801ec1000ee0801008009d9003840801e08012d1001824800c42342c00260800e57161a2080284ca3100032921f44005a05f61800224ab0bc001e3c2868001a0f0f14003a081b5ef00027080a408060650005088288080ae49001a188046080010d08003cb016135006c08087c700786c803c6e043c007214569800120815625001eb480322932900022080247d00327c80900800a5703ef0484020800551009a6880244266c0011a65eb8400300809ebf000e4c80200806695000ac48010095943f00002480140802c59001bdc800608001eb045de880240800b11004d3080340800101080033705c3e9001a0801c4f03e114802e0802e0100154880420c939c002c0800133080016102ed5500960803c6b001b1080220eb11c006e08020ff0b6150802a0d5a84008a08028d5000d288142084210100012c804e,
  0x8070c300dc58801808076c30021088042671ee4002e08027a70076c8806cacc98000060b127c008c340c7c002a037208001c080259d0007b0808c1d3fd8002e0800fd9001d048018080037300ebd4838a080062f003af880cc080055d1acb80802a0800191bcd5f4804408003f500d72c801855cd74002a0201a000220801127233e8c8038081c30d00076480241b4fcc0012555d00008e4bc6fc007803186c0012084599700009080320508f4000c1651fc00488336e4006a0304b0022a080085f276e8c806c2c2f54004e0800aed19e54880180800f4f01f598805ab6df44002a08dbf0007808000531975008010450ba000180800d13001a70800e3ae9340036080020900a56880061824a403060b285000241e18280010d60f9800b00807393001658800a06ec1c005c0508c400520805aa30007988012,
  0x4fd30005801fda000900800da3069c00809c0802dc70463f8812e08000b508000ef0912450288513a0400102d8424001e081f0000440809b17005d38801c08034690056408032c89ac400b20800d8d00337880a2080122b0028148084080c4370001ec807a08018d100abc881080808f650063c8800a1060a4002a080003d4c89c0801896bc10001e080032b0255b4814a0859881000240804a14424400ea4d7d18002841f77800023afdfc00a86eccb4005a080023b00fb00804608003b33597b4801e0803707004ed8801a08002bd24f32c8046080366b001ff883a403ddb001cc22d508004e0805ed901e80480420800d870011b8805602056c002a75b0c800580c8a78004a08002230b9df483a010029c001a0804e3d003a40800c3524d8001206239c0004057dd4001a08021b50007b8807e02fc44001c0847c650001448008021fac004e,
  0x80035b0504008098081c80b000190828e086536b00002c808abb00a00016070644001201e270001e141ef400060811905000858807e0311c400083b0b9c001c080092b022074805a0627f000260809275005c2c81ce08001a5577678807808008ef057058805e0800283019b0c80b0080078d001f7c80c601c9900070080013338e050806c3105a8000209c61c00160801073020fb8803c080890b002d3080240cba18003c1c3170009c88af88008c0802f750005608010080006d218400818008002ab04ef0080f80e10b00132080065b039e5c83ea7a14a800900800a990040a8801e08007eb93fbb480a6080033d00d2f0805008021f1048e908022333b4c003008000d3080019902850d0026080003b0675208016081825f00024c8042d1139000183a7340000c02980800500800de51226788012061ec4000a0800859541e308012c32184000c080263b01c29c8062,
  0x456708004a080002f058f4c806010741c023e2006b800381829c800cc0800aab018a00812a08032990021e48024080102b3eb74c80428a1c20000e080eec1005fec80660809401001838802a1abd2c004609bcd2d0000188014034ab000c4125dd800061728cc00180cabcc001a080aba70002c881d202a8dc03020800b8919bef0801c0800115056e98801e082194004208004a30aabc880ae080015103c1d4800608109f70001b0801208002f900f90c802a080011b08001df0a91b900300b4ee8003e211324001c15054c00022284a0004c9e6e980026cd6cf40078503b5400c408081a701133480d80804067047c34814c0536cc002463589c0036080fb1700041880600214b8007e08003fd0da074818608096a70001c080d009cde0000c02b2a800424c2714003003ce1c0006160e780030081ac8009c,
  0x80043f83e3a4808a0800fd33704a0806c0c64f800a8080001725c878804808002a1044778805c0805261010bb08058080009d0800493049d41001203231c003808002e7022d2480183e1e24002208092d7004818806c02d9600062b1b13400420813069000368802208006fd030fcc810814e5cc007a0802ce900ad508060080002508000650e4431409a7e08ac010e080658f0005408126080019993bab482ca08001510800335018c6100c008004cd22f6208026110a4c003012abc4003008164e9001ec480060228880024080c3ad00028080280835d370000f0805c0800ad904074880120829ebb00071c806408003a1047964806208018f5033fc880160850d4040e08000fb14658080140800a57442858802a080033700c274805e027408001208000a72ee93c80080993d1700001480300945bc005a2c4a00003c454e28001012ef28001a08007cf026cb4800c082f40500028c801e826d2000343123780150,
  0x8001910af1a48046111fc000b408304ab0005288002240e0c01385a739400423688a000f0080013908007f700cd0100360800f4d00293c800408012b30099cc8006080e5a3000180801201a10c0030082e151000a1480180800f250074ac803608369290002a0805a02289c006e080452b00313082fa084520300006480180800f670026a480761a4e4000200802beb000b8080640801d35007c6880300e1a68004832fd18001211211c004e0d58b80054080112d000ea080780855f001bc08002938b6cc882a203af3c0010092a19b00000c8006071388003007eeb8001a080f367000524802a100001f0800047177fa1005a0805b250005b480ae1000043157b50801c08076b5000be88002350ddc0028187314000e080cc9b000cc88036502b2c01b6235e1003820800ed50067a4803c8d3564005003670c00820838f6f000090802a080229d001644800e04c7800046,
  0x8232c001d00c0d600562080022d1fc23c802c08000c5080017b05cb3d000a0800971001dd08042060414008c19dda4005e08ea8b300001880500304180028080492b0015d88078080045d082068800608ef47100003c808c0807a1100157c803005bb8c00420800da3007ab0805408a9423000058800416a28000500938a6f000020800c025078003a080671f00d1dc800208376af000070805e080214103ede4800283bb7000940800eef023c28803c08037df05d810805408902800200804ed100c74880580802da10376388032081fff7000f5c810c0801f4901953c8252080122b43873880900901a83000018800608035ef00072c802c02bab400c40800db732721c80264bc0a0011a0800071080029503ee0d028608000fb08001010f23a1000c7486080060b9cef8001408196e10018208096083acab0000a480f608004452d7d488114080475d000aa0803008000353658008090080100f001de0802e08020b913371c80060d5df80056,
  0x80035b0227e88030042ee8003c08003d74eaec08048206a3002fc0cb798017e08000b5035fac800e080049300b7a0813008002579303c081461c8b240042080025101b17080160806b5f018abc8014052f3c0148080783500030c800c167694000808035c300044c8016da2338003e0800e17418f9c80720266f80066080c1e7000b548064088784500012c80201c8184008e0806f9b010de880260809d61000efc803408007270694bc845608005ad08006d3004cc901c20801df9001fec800e05c3f800c0080064700737880309704380064080058f00eb80819e1529ac006c080026503de3c804a0803d33034528805408016ed00f110800408038470047588024085fe000980831847000190802a08022390047fc80160805a130144f0800e08181f70000bc800c080ca9f000f64803c039fbc00180800c31014c0c805e08000c7038448806858c198000c5c69f0005815e400005c6d41280004,
  0x8043af00e63c80220800191010398803008110c90045a8801e0947f400c0080064900311480260804ab1002780804208006473646848036080275500bc9080280800c91001d4081107ccca000ea4f9094004608010a30ae3c0806808001df08002e303a0f1012022d21005d6073864000a08053630212d080082d632000dc08011f5176658800213b64400247cae84000a411b580018087f4b7000048800608001cd053afc801808050350015fc80300802e19000bdc800608002dd0d14f0803e08a336100006480340800101080013700fef500300804e1700c3b480200801d9900298c8082080e585004f68802a064f5c0018839a6c007e0808e8d000a38802408001af144f60800e02aa84000a080061f02bb90801a080f01d000d34806608068710038f0800c0310a800761e3b94003c444c84001e02f448000808acf6900002880d0081590100082880ae0265140048094223500000c8038025fe4018a,
  0x4ba148009c0801a7b10a540805e09b7cc0086080075565daa880400610c80048c1681800062d0b0400780800b2306abe4829608f1d8100004084920ba42e1000004801c0b0ff4001e057fa800480800241011b388002279bfc00060e300800700806cc7002088809c02e11000200863b15000190801e0fba7c005e08017bf0954188068a7d308004c0813b1f000510801e08005c9756b34801a0800dd50352a0800c0805f3b000388808e08004270838a4801209b73d300001880200800265087598802e0802ff900b1e4801208007272d0ee8805601d5cc00040800e270675e4803e0819945001018801c08000471e67e081321f034403bc405bb40148083226f000624819a081618f0004c0802a08cc44500006480040800283018234804208092a10014a08014ce9a28000c881b60004c080247d015078808603de2c00066f719000700809581006630800c0804c57000d388026,
  0x3d9dfc017e1b628800ded53a8c00c2023a38002225494c01ac099c2610000148040080065b01f164808c0800d0100e554803002201c00e443a1d4001e0803d8500767080160800d0f061f8c80140809d150006dc8076080089b02ba70801e08017c9024e64812c0800f6700102c81ca080144d012478814406a600022602426400140be904b000004803a080019103fc78802a0aedec001a08073810001f08016080296f005b2c804e0800dff248058805a084f8af0002dc81042e6ccc0070080051b2f2fec806c08012b900150c802008003a900ab2c80c03efa8c004e080062b05c4688052c58a3400620801a890f3610810e0781f403ea080446f0009a080c00800283040de08058080076d01e6f0806008000bf08001670165f1002a189f8400440800da30363dc806408005e70af854800c08000a708000e3027985000e0809fb3001678803a081d8bb000144801e080084101c968803e080013d080094d00b56500580fd0740002,
  0x8062e9002374801c08296c300020480020800b930086c0800602146c00400800101017c4c80260801c09001268800608079cd000224802408002f9007b4c801e1715a8000402cc10000e08031d500065c801e53df88000a05e8fc00300801777003b4c8078080c9df00290480680b419c001c08010bb03fe4c806c8c4d440012080052905bfb0802a08061ff000384803c084475b00003c805a60261000540844117000048813e562ca401e0080387d00b3f48200080175d001d44814417c644027cb92afc006a080061f0452b8800808034f1005db8800402c1c000140800b3f199048803a130524002a36d6b00002063cec002e0834f00012080743f00df74800e080006108000970868f10006081bad300010c800c08002a521c5148030080c4730012dc805e0473700008896b6000dc501a6801f4080008310144080cc08019930106488076021324004e603ba0006e,
  0x382534001208000df01b2e081420848c2f0001a4807a033b38004c089730000201d61400160800d1f4b1260803025b0c00014030ae8007608002bd026c34801e37881000cc0800295d5cd688032081c3430001fc800a1c22a00012080023b2e2b4c806e089882b0000a0802208006ad006654812202cae801e008728a10000f884e0082dfc7000088806001c078000404cdd000200828379000970804c080448f016ff88032080025908d3c480944f9d4c0020313c24004608000a7060ae0804408000e90a0ee880ac080118d007f80800c0826f350000d8800c0401100006082671100092480080df9fc00340296940012080062b14a0d880360801763028d648060080a00d00144c801e08004eb005ac0800ed23bfc003029d25401ae08000490a78c880501c914802380801ea1002e38807a0f157c04b408055ed00059480803491b40094080db43007314802c,
  0x53a2e4000c0800d1f047d3480360bbc9001da1b502402c2080059302440881ec08002ef014fa080081ea090003c080ae6700bf48800a08024dd000c8480200800089021f5c802a080234510bd3081a2080b1a900120c806217aff80004080392f0127e0804e08029ed0d3eb4800c082192f00045c803208000bf02ea48803408001b1bce320801424fa780082b9655c005008096fb00124c809a08013071e82e080980871d6b000050801e661ad4002805c7240048080f4db0059f48042080006b213ab0803c082e435000198803c08021f1029ee0803802f330003a0496a400d8080652100089480a40d5fc4056ed8ad28000808080c900020880a80801e4f007bf88024080289701b7c080580802ba3011550800208014a100df9c802e080035b0b8dd080087e646000426b7f7c00ae080386f003140801e0a2ebc000a962b5000680801e95000da0800c0802f27000968802208207ef00018c8020,
  0x32354004c3bc7cc003608016db063ea0802a080029511904c800e08067c101b0b080480800f0b5d48a0803603f71c0096c0b6480004059e80003617a7a40006081f99f000a688032580f9400221b0d20006e181c3c004608004fd0129788056080691700410c80700800373a7100c80c002076c006c08000b3080015117747501340801a17000b84802e08004270f06f080300800745d88850836c0801de100130882be08000bfaee1248072d2a3f80036080055100f3548002082132b000b18801e1c29c40012096628002209f624003807c36400ba0809a0f0007c080120bedbe70000048016a29870000e0800bc3070f0480540c6454000a07ca58006c080014b45a740809608000e90bb92c80440800b3f219be4810608005950069008054082dba70000a8800e21773c0060086e8a500007c802e0af6e0004a18325c003c080ebc1000db4801801ffac0018,
  0xc6ac0003a0802629074d6c800c0800ce30eb1048044080188500ab1c80d60800c8300c000826c39a88800241cbb600052080010d18810c80861270d000100800029080023b06a5910014af04d8000a080052902d03c8026a19408000408001a5150a8080260804b3b001054803c083bc1700008c80f4080004303ef4c81e6080226304ea988026083e9d700046c8004066b6400440802ec100215c8072080a3f1004208805e08007db00d26c816a080016700d40880401fa148001a0803b7b012dcc80187d9da40024098b8330000148016080efdb0002a080f8080221b03bab080a008000e9018150804e08000b531f47c804a54f500000608002a501a74480061ba3d8003a22f64400146b8864007808041f9010e7c80420e1d58001605157c0212183b48032e3316ec0006022ce0000ea35694003a049050001202f3dc00c0080008308001c92a0f9d00200810a8300445482c4,
  0x8035b7003d7082620840ba90000cc85a0080e3c900023480f6080b3e10005a080082220d00064080007f9cb2f88032080016f01379c801e08004190208b8800c08002f500d430801808008a514f3e0807e0804faf019294801e0801faf00ed088016da7d1400327d41e8000a08001a301958480120196e00012080078b0059ac801a081efc1000c3880b8080004f03cc78800e77ff1400e20bcec800740804165001010804008005ab1eeeb0803ebc1614009002c2ac02082c5a7c0018037ddc006e414518004235d1b4002463877401980ce834000c08131dd0003d48076019c98003e0a972c0084080035b0b547481140800f59013c3481da590f08015c080025f0157c0800a0961a40084080163d1ca85c80245783dc000c0802627005424805a08005cf238890801e08004fd0c47ac802a0800137184c8080064718940060080061f0fd224810e0820533000b8880ec,
  0x625d28008c0800fb5025880811a91d414031c08004093df824804e08012710375a880560801241001c1c800608000bf03ebc08028080038b103830800808014b101c42080100e6ac0002c0a21a2f00000880520800815004d1c800e080041b00455880d60800821003e64802c13035400121f450000120804adb003004800c37f49c003a080247f00165080ae080d70b0006fc80840800827003894807243ea0800b4080004908001f7238e61017c9db44806ba037bf400ca252ea0000c097128001e080b629002d5480061046400044021de800408abf58000608015cd0018fc802008033cb00143c800c15c8e4002a0802e9d034280803654407c0010080821f00057c8006cd4ad8002608587710000c4801034277400240876cc00200bd21400640e3d84001a080037729a7d88010080b0690002888050080f18d00041880240840d59000050802a02b21c0066,
  0x8004e106376880180801bd90320b8802616179400a608b7a0000616bd8c00240804bdd00d32c80440803e81026884806013279c02f40801db700a49c81ce080067901228081ae08003fd003f9c80120801d3f020d0080720331d4004e65d4800012080303b0053ac8018093ca0b00000c805a0241c800508eb5180054028570005401eff8006a073efc00200bbc9c0034080252703984c802a75a3680018080224f007e78803c080020b080055700f631011c08001f3027ce88048a92d48005a0f6d3c001c6d5ffc00307d08d4003239c998007c0c07e000421c77e400861ed2d0002e08552550000b4811a087dd170001808012bc361c000c0a1a9c000c080055d01ed748006b441a0003e03056c00124f1780001e08002e30097cc80280801105001f2c806604741800f00f65e802360802bfd09a67c8022,
  0x4fad30000208000fb0800251083b0500128ab12801fe083058f0000dc808a1292180022080052f12e91c80120e5830006808001bb01bb00803c08059ed0031b880d207390c019001baa400c2080be1500394080520800b7b2074d4801e08011a101f86080080805beb02cf9080180871549000020803c080540d000b38834e20ba2c00cc7db844001208001e7080043f01ccf1001608739c0024593934002a08005930b6148803c08019a9016ad080900802ccb00987080301211d00030a4aab0000202995c00b403211400109ccd7400203b0984002a0803a87000bb0806c0298880468117a18005e08008f5be860c800607a2e0007e7c2a8c003c01fbcc00425b9cf8000e063034002e08007f7006db080c204256c032e055d1000060800683498d1480301a517c001a0804045000a30802ad30e1400ac0a3ca4004e,
  0x1ea92800be08005931805f480021a51f8002220b0bc00bc03fa040006080046902fb6080900eea80000a08149ef0010ec800802e6e4008e1fdac000b008002b301076080420dd5b40064080035b0207cc80bc08122110046ac80940800065274c8c802c08047b104528c805e080157d0eb0e08020080004911242080ac6503b8001a08018e500181c86a808021e5000c148006080095f00371880840800269011990801c08011e7017d7880689c4238004e01b5bc000408008a517b0bc80140804a450189c480280806f5300a59c801808008db08fbd480b63222100058080273700c0c080560800d210598f480a00800cbb003a74804407224400103cc0b4003c0b1e34004208000957bc3f0800806d1e0011808013ed046c5081ce080130d00df448042080ae8f003390801e08008330350ac802605c068002808025190880388002080044f0247848018080023b0069948040082fdf7000084802a,
  0x4d484c002608000d3011a20804808065210005f08016080d55f0004d4808c17396c003438e044000eb7b52800460800fef000f9c815008020e700672c800808229cd0004048016027ea0004401c3a8004e080545300067c8030080050b323c9c84de0800b1ba7c820818c0812b800080821497000428801e01cf3c0028080076100b184803e029630005a0846ac5000064800cae5aac000630d898003c08021f50365e080ae08002b3016504801e52d648001e08247f900059c803a08007db013a8880488052a800080800e7d03d2e880580804ab10351a8801808037c9006af8802008239e90006f880300a18b8b000008806c08010af17f02080820807051019e24802c189d24002e180b28002a0a8ce1f00000c800c0f7e0c007e08029a107b0c0820c998f08014e08014cb00324c83e408124cf0001d4811408003fb0380f4800c0ee47c00920800463026620800c0825ca50008988030,
  0x8058ff0003d8800c080011b274470804408001df080020b0b43f900160800d3f606474802608001912a38308024797c9800103f3408003812ca78000c080352d0011608082080003d84abe48002080023b00951880600800551177a28823a43a24c011808003a9022ca481040972df9000014826426de2c003a0fd2f0004a0acb1c003c08044a50005a4800acb5590006008003ad004290804e0610a4011c08011ef0013dc801e068a80003a06e94c0026065840000401e5b800240800065734f708036021fcc0012080048b0259e0800c080201d03826880200807c73005e58803608005cf00d43c84b608009a33a17708022045ce4009c2cdf3c003808004d5006a04806608034af000478800a087757b0000cc80b404e234001e0800c251403408012080325903375c801e0801a93173220803e0ed4e40082080392506e6a0801e1b969c000c7c87a400c60807589009780808a,
  0x82419300026c8016080259f0c05a080ba08a9fbd00002480b008019ab0028f4800610f7c0002808001f301f950808c080e2c1002cd88018728f480010129be8002c05cff00010080079f00d11080020838f400f61b7ae000480801c4b000af0800a082df1d0000b4803e100002b73f40080523c10ec00b40800dc700161482343edc0c00aa080f38b002fc881f801d1e801de080015b08001e70748750096080085371c82080320801cb500125c801e078140001c080823f000408806e19413400ac0800373ac8a8c802a0801eef00a800805606f9f400340800d13001a7c80020800aa942a3a880a03687a80050088e92d0001288052068bbc00140800f530348a480121600780066080013900d67c8022080016f08003b90204a90018089a4800a201ae5c02a808099530009ac807608008c315a788817004d2d8029e02423401c20823ff90003488002080263f0090dc802a021e60001c,
  0x80033b009630803008001df00f6908012080492b002e748024b3bbb40012080788b0005408006080010f91fb84800e01de88006a1f12140144080ed8b0004d480604d3f1c028208000c5080016708e96903c8080128f00161880f4080008b1d6400801a023534005a5fdcf80022080133700363c800208038c50024d08042080fc73001784800c01eea4001c0801583004efc801e02c4c0000c09f7f8008c08005f30f095080660807fb500a90480467a47f8004a132ddc0016171588005408021730b55f0808a0471b4009e0ad48000d2080139d013114805e0800061080007f02682100c80800ce502b0f080100807525004dd080480804fa90010208024032fb800e008000c517556880dc080363700d6e085a808000830244f0803aa196c400a208004a90038b8800808000d308000df016ee900240254c00010080025f01f4a080021d74cc000cd7d98c001c080357703f15c801207eb58006e,
  0x80181d00343c80fc08026dd007bac830a1c0500004a7f3cfc02ec05bd4c01620781b0003208019a30176d48028080033d010ca4800e08133bd003b0080226392ac00fc08083b90002ac800808003730e67ec802408f71c000a08027af02b938800c11bd40004a088334001e13ee50005a08001f70107a4801008003b312bb8c802cd89094009608000b3646aa8804c08ef8000e608e06c005a0801b8303700080540f671800a808010fd0054f881146185e006247e51080034080006d2abcd08048080151f006ba0800608029a70065f4800e08037f3023158804c080358f079fe0803208001c9b762a4800c04efec001e04d9c80058021a98000e0bd45400040800c5f0147cc806e08c8d800041c113000200800679014630801c0801619007a288008be1c980046080594d002274801e0800cf1001fe08096080017b00cc9c80301000191077dcc8072,
  0x10f1dc000e081395100025080c4080f779000108805a01e45c009e086fbbd000128802408008bf13e410816c475d58016409047b300001080d8710c60001e08049690074448004081328f0008c480480800bf5a32e4c800c08040a900dbcc800c0800fb30f7014803608451000b4081f0d5000108802aad94cc003e08005cf037648808427289000420800ce3026804845608000711351008264083f85d0000588028028b4800148795c0001c0800035080065308a40900080803857001e38807c08048f703cd8080623c4e3400280843c1b0004ec80540c79a4001e08da2f10000188012080467f002bec80121b59400048050d9000120f2c4c002a2245f800c80807991000328800a08012290dc14c806609124800445c194000960bc8ac001c1dffc400c6027bd0002408075e50093d8800e080048108009230030ed00100e8074007208540c70000a8801ecb89740050,
  0x9448c002e08001c90924d8807e0204cc001e0803ec3003750800e0bddd0b000004803c042664001c0fb4cc00240842aeb000054801e0800ad9a19520805608001a505cee4801c0c5bbc001e0565800050098d7270000208184080094f04a9e8800c08002393f7a40803201cf1c004808003cb053edc808aab06e80076080020902961c813a08039b30089188064080015d08001a303acb1004e09876c002a3a8d200306080011b017ae4812208001339aacb0802808006c55736008032bec04c005e0801367002ca0802007af2000100800dab029b8080cc0800095020718804408033670020e0804e78bfcc02ec08002f50b6e7480380c318790000048012593728002a080af750014cc802808011fb017eec800e08011390096b8801001bf1800369062f40084082da7b0003848140094f8402461eb75800a64e2d3c005a27e7a800247ba1d0009022f3500042,
  0x8002690091e08044080580d00aee8813c3de7e00054080898007849a9e80030080025144f778804a1afe7c008a08027e3001dc08010080006d046260805408671570002288078085779d0000d8815208e51c014418c0dc021a080df1f0029888434080760300f5c08028088c5f300003080362c75ac0030080259702e374800805bccc000ab6ad8000200800025080078b0652c100a00843000018080dde7000390801a08224b900008c80120809073000358801001cb78001abf791c001e01e848003c08001fd03a5708054080072719bd788012080b827009124802885e9fc004801aa3c00540800251080028d0100450146080092301e9d0806408003b302c83881dc09e5700384091346b00002882b208003131ab6ac803c5f88f4001808337a900016c80a608053f3000e10800e1961b4002e0803c71002238800e0212ec00109d2114006c20f12400360800af1001e18801a,
  0x802ee70007f8800e08004c10147ec80c408018c11ee9ac80020800c9100281080660806157001cb4806a1a51d000ae0401c4000608006b90cf37880720800c7700620480380800fbb003b74806c0800871018f1c802e1cfe00003208031ed01db94801208004b105a2c88046a9f3ec001e080077900ce70803e027d9c000a0800b47034f2080060805a13013f74802008005ad037f2480663d86f801c808000ad080047f01844900b432b630003019e250002208376c002617156001ce4b7024036c0800527138dfc805e0365d0007e0803d0300054c802a080277f000960801408006bbade558803a080106900b6f4802408001a502402480084589bc00160800125063180804a0806ccb00976c810650da20001808023ad0058b080060805383000924800c03c50400300800035080011b072e3500080802f4b005dbc8034202254008408008830568bc800c15dcd40014080170900a46c801c14f0ac002a,
  0x8002330c31c8802a0687cc004408008e9829dec804008001f759010c80300ba0cc00c608001d3007f50803c08377290004c8806eb9e14400040837097000234805a0801ce1000cc0801e08002bd02109cc030036eac00782e889400141b72f4002a01cad8004e02650c0064afe114070a08029210267408028080015d0714f080127ef3240044080044305771c8072082dbe70000e0801209b076100001480280800295006d74800808006a100cbec80240201a40024080001d0c524c80280807d330076d4803e355300003c0803ae1005cd88042083ac8100004c800a13af7000243599e8001209483cd000024803c02841c0048080048b027dec80080805117000764803a0800f59068ad8813a0800277009c1c80220808bbb00aa40808c0dd6c8001608230950005dc80020801ec7000958803c08003fd1cbf80801c08005170083b883140800a57018fe0804603a8240366096e05b0000188048,
  0x1b4f4001c0fda94001e39b328001e035f7c005638d7f0001c08000c102b008803008000530688f8801e0801271000ec48012084c7f50003188018c86268006c048d5000d4065e1801ead73d9c00481404540036080015108005270258d9007203801c003008046df01476c80129df830001e081dd130001448048080015dd96d7c80f21c1de00010c649800018085c6b70000308026082c940004089a8b500002480860972500070081474f0004b08080080015d010550800c1178f8000408223af00015080180800209a2b64080420800c5f0327fc804a02f85800d803bdc8003c0800b23039280808805d390006c02a79800e020853804b608063f500254c80b8645714005608034910053b0803605000c000a0800595035a90800c03db4800560803c97003c64800409477af00000c801a080625100a87080120819c1f0017ec800a,
  0x803b45008a048004aa75ac008a080005903edf081740800b2d0123a880200802dc7014cd8802e08509930001a4800208016c3000ec88034ae40e000e60811c17000124804e08009ad00b45885bc0800a99008700802a08409970000848014080f48500592c801607ba38004e08048ef000f9c803005c79c000e276ac00010080023900e2e08044080c8030044f8801e08024cd00088c802401e13400226826b0005a080016f02946c80500800b930052cc80547bd01c024c08006df17500c801c084e6c50000fc839e0800755002138804e0803419002f0c801608001af0b0100802408008270814988072aea40400121582b0003e5b08ac008208004c1011790803602c0ac007e14fb08003608024cb00192c80420801021003ca8801a080069d0269e4807c08024d7004d7c80fe0a2449700001080220800d87001c4480061750e000f20802135000b2c8004080078d005004800e080023b00b858805e2e9a7c0008,
  0x800071080011b6b5001002a01d254001c0800ac1016974800202bf700022176d9c009208001fda279488052a7ddbc001e2b69f8005a080cc890001ec80080800a9f07b64c800a0800af1002df080140410c8003c2c7ef0005a08000a72160c480b408001610800191082ce5009a2089200176047cbc00482eacfc0016080016f017478804e081153900362482340720fc004ea9ed98008a27207c00140802fa501115c801e47a9a000220a245c00aa050cd80006024d9c0036243f50001008010c901c6b08050080022d00f730800c0800493024418808401ac30004c01a38802a204163c00722149300264080033500f2f8810c080c17b002eb0803e8b838c000a930a800050080430f000e6080160805f5700714c8078080828100312c800c037b6c0032065768001c08edd0002405e098000608001b101329c8068,
  0x863a85000078808a080009507c764807255d94000480fc8d0009c285bb80078080002531d23880a46bb240002e080015105ccc4806202ce60013808327d300005081022eb0ac01d80807b5f017b74806808079a300ad6c80763081c00098080215b00cf708046080028309249c800808820bd00007c8016129ca8001e040fbc0012080183b000d68808c08038b700067083dc080ba65002f5880503432580022080014b080045d01d3f50012078f3000b02a79f0000a0800137472dc480060804e670079b0800e07ac2c00280800815d00fbc801e035e98002402ad2000fe0800e3b00f7ac8018081ea1f0001b480129e9ad000040800f7f0147d88038757178001c52b1e00042080317f00dcec803c080ba250049ec8008080746b013c6c824a8f7600007208001b70800329016015007a030788009aa829f40002080142f26d4f080541a831800e408001c98e6a808240,
  0x805ba3000374800cb5f34c000c5d5e9c0024047224004003261c00080801bd10054ec803c46e934007008001330159e481140a032c007e0ab7e0000e04570c015608004550075f8803408004450909f0802006989000461648a40018080031300858c803e08003f10180888076089570b0000e480c20268580492080a3b700bc44802808001eb07b024801a02dfe000a601ac6400240a12d4002a0801ad712db78803008008296d7478804e02d15c000ec7c760007608000bf04cdc480300d206c00244a7dd4000e080503f000df08040082ac6b0001b080980813bc1000d0080b20896b7500005481dc080483d00496480fa3027f0002008003ad04df30802a08012d100911c80480cca64005a3cb5d80022a7127c007e0f3fa80024080033d359df0802a080038b025d1c802008003550549148036080026b044d50808208022b7000774802a,
  0x8022310007bc803c08002cf8c517c806808145f300013c801208ad879000020803a08006d3010cd48014080114700e09c801602899800246241b0000e0804451000e84801c080006ba0da84804a119498005e1bd464003e0805d190061d0821603b57c04022b1600027408016af00b80880200817ba30024b880520807ef1000c0c80300b3b8c001e080eb81000f788008844bb8002208003cb190c74802a272b500006080019100d67480cc0800d1f0057cc8044b226d40024777cf40054080188f00208c801e0800779004798802e0e8cbc0074080006108000952e0475005e21db78005602b06c0004346c2c026c080b31d0008e4822821a87c00be0817c170003c08228080004908000ef0a5e7100920818ac7000124805408006df0197b4806a08016eb00d8308060140f100024080394d005b68805a0801a7d004f7480081000233033c7480460470580032082129500019c8072082e500006,
  0x43479000b006185001f2099c31500001c8178080139d000f9c82d81fc544002a08416a5000218806a081dbfd00030c806e1f0568001c0802345034e30803808004c701d4e0801e0800c7352955c80584aeadc00120800125274c50802008012cd00115080a008053fb005b50807a305adc004008003b9241a4c803e21f7a000280801d8905d7508048080177b0042c080240d42c8001e0800a81005b74800e080009d179ea08258080c773002c30804c083e33f000138803801bc28001c08017b900b550806608007f703cfcc80080c13240046080227501bd68807e08089f50011ac8056080165500c1a0807803b950004209021c700001480461103a00008085fd0007069537000fc08002f56e4a6882d613df4c011c080385f0066ac808a08006490346c0808e0828c610000cc80b4050664007a08293c300096881080a118130000088112080c997001c14800c2fa63c005006a3cc0088,
  0xfee30002e0800067080028103fad500300804e53004d64807808254bf00024c800299c820003c04328800040800107010ce080300d680000081d2090003c0803afd05a2a880b20800ce501182c80860802627001598800a091d4c0002080433301945080120816d35001b2c801c080163d09b9c480cc8cbbcc00aa153b9802740802e25000540800608021c706e3dc800c080222500c8dc805008028d9075454805208007610072a8804808005e700c9788126123ce403680feccc00520800f6b0389e8801a1c036400420630700054080337f00ae28803403b4c0003e01a35400120803d3300e560804604d4cc002c080844f00039480283bf19c000801c6f400467e6150002008004d5584630801008016ed085e3080080486a0007e0346c400040801051294e7c800203a7780016aef86400a80800151080025102b765002a08013af0558a88134379f6000b8,
  0x8004b111292c805a1e1ed8000c0e28300038080f93b0019a0804e08041bd024a9c80fc091fdc009405765400420800d3f00126080140801da5003668800408005cb00a770800208001f76654a4809a2f8db8008c080115f1497a080040371880020080092f002be8804e080041b18d09c80ba0801b830a1d08801e080177702a254801c082d4c700018c80da0901a0067608025bd015a5c80600800139080043f00da350036081544f0001388006028e24002608016b50058d080100832ef7000390805092fbf0003c0823b0f000e18800408041350019b0801a080c3e30005bc80760800871427f50805c0800557044c3880ae081de150016c480341ac64c001260e9d000140b610d900000880100803c6502e6688008080092b0723b8808483681000100ac71000140800c83008b888022089319100006c8042080006108000e50468c1000c01a538005a0800287010e9c80301ce9cc02f031f55c00d008000ef9b30348482,
  0x804b6503c108805c19d210004e0800a7b148324800c0831b6100005c808a0817b310000b8808e04a91c002659978000306e88e000120801591007244805a080f755000698802e032dcc00600833e150005dc80140a5d34001202ea6000700800107168f00815e08022b7000dac81b6080087100420880180818ae1000b9881aa08ac21d0000bc82689d736401a05f97a4000a026bb000080227600016365a24003016866c0084d925c400321507e800340800b9b079d408002027dcc00d23ab2d80010081f2b5000078801208001f300d914805408006cd00350480060ba120000c08000c103937880e035f1e80030080002f08003010c6c0900160800e95031dac809c08096a9000924802c0ae70c013608000c506ec408068409e7000ac08000ef012b88804e08058d301df7c8068b51e34006a08db1ed00004884e2024ddc00720800a7f0015d0800a,
  0x800ae706c2708056200d8c02140884c400aa0987e80076080481d0233ac811a0800373004f68806e080052f02790480240dedc40006080f403001628804e080055d05569c8024ab59d4002208430b10000908042072594000208027190e8f588064080017501b8a0805408006d903d39880c801c378038404742001da0239a400280ac52400ae246b400074080214f007bb8803402751000080ca7200010080022d0153c0804a0800cb917e7d48064080017512c20480146bc53c00040ca3a40026191b58001c1b98d0002c01f4680012080a9b100247c80fa08015b5149c408080d8e6c0006608096c100017c801c02bdc40042080077905c9e8807809c341b000018802402f580006c08007e1743478803c6eecb0001808000e335d000801e019914031e3e8b1802c4080098518b40080180800599009e1080a208006532235fc8012,
  0x5f1d08005a1b9f3c000e4f6c48003a100001308000a7933ce5003c49389c01c4039554003a080006107a76080020801655002804801e04ca60001c01cf980030080019903fbb880600801e2f0a8fd8819e10d28c0048084615100003c806802806c00044009bc0002080b21f000fa080b80800eb704a6d080445e9ee8003008000a70800223108cb900d608db7a5000054800e080007103a4c082dc05ffc8002208060230007a4809602551800b008000a307f1488030081507f000158805a0a3e1400e8080bef90022ec81b00a1b4a300000c8038080dbb900023c802a080247f0016d080760d3d9400c8095fcc00367a6038000c08006a1003370803a0800e7100ba24809e08001370800277014781004602a954004e531b5803e408000e3080010d0759310068082635f0004c080060801aad1829d4804008005030b6ba48014084daaf0003f480660805cbf0008c08072042e540042081643f0002088004,
  0x9cf740006608016f9017c8c8072084a54b0000d0804c08008dd0a3f98800208062530052ac803ad9ff8000aa08005150136b4800c080115f017c8481608df45c003c08001eb00b88c80ec08006a3b15b0c85260800a6f050bc8805c06b300002844ab100072080276b005ae480363e1ae0002c0823cd7000658801c0805b25000690802a08001af08006d301206d0026021d9000340aa8680012080080f07388480180801db3001d048014107bb40012100648001c3ee590000808ee6b100002080340a0488004e0802ce10ba264800e080098f046fc080b40591e80030080091d00cd2881440a84100130080007108005d503a1d102000fbbd00160080042500a3b080120801d1b0007bc802c0801b9d09bc5c80a044c52c00502843fc00ae060ed8002403eed0001201e16400ac0804d650100ec80440803d7904b7fc80ba3934780234170e900028080014b0275a08024,
  0x55a3800b2431124002008005cb0164ec801604159800080bbef8001614859c0036809100003c0c5a48002a080030113428c815e085fc8d0000288336080b4130020d4803c0870ecd00005c8010085110700006c8006080854b003ca88024a96aa000440811d801f801a49800167fbb34000613ba5000180800185009fc0801e6f96e40050081052f001f34801c07e09c00060801da501ba20802a0402cc0002032138013e0acea400a8080166900235480523ab49800720802ac5004e6c8038069604003008000a701f60c807c03533401a608024af009c20804666edfc0060030ad40068a92e0c04060818d73000d08802c252da000460805f63000894800c0374c4000208019b502ed7880de0801ec506443c80760801073115dd0804e0804e8b00102c805a7cefc0002a0806d3901275c8020080020b00dd448036,
  0x81aa2900028880f2080033701213c8054080152b1e8054806017e8f400360641c000a0080001d3f8d00836c080042701066880780abe88011c03ad00000407597800e4080629b0022b0800e081c54f0001fc801c68d534004408001150210ac80180802b97010abc813c08004eb00380480780801327003ffc817673f39000184b6da0002a0c3b5400840800fbb0021ec802e837eb801ee0801ea103cc34814a080244d000ab880d004cf6801e008039a7001c9881d6081dcc3000104803405a4d4004403cb2c002208d3e67000048801e10ea2c002c080063d009a1c801025c0bc0036080279b015c78808c1283000004080174101def880380803b0300216880c408006cd2aa500800808002b32504308052788ae4002c09af0c008408019c7028e4c82100801d950185b480dc3ccb0400ae02e008014608860e900014c80ba08002e708002f5005b8900640493b000bc,
  0x8002cf087d2082dc0770580012036894005c08012b5096fc4800a080032b1c58588002089aa230000f48022081f3fd00189080d20289140002c14cd8002208006f1003144801425e77c00960800dd300173081260d3f9c00ba049d30016ea25c9c002a13274000160818b2700039c81620800c915c5ef0800e08028ed003374803a08006b90dc14080120c28740038080038f007534800608000890800377021f2100480822b2b0000d0806411503800b60805b87014c5484f603d5f0002c0caa38005e08174d3000444801e08001153ec46080260280b400120809c2b000790801808003b308007cd004401002e0800595418c5c811a08136c7000a5080a408dd9ef000038801008018df00ac088012cb2ca400060804fbb001128801208030b900a38c803206d430022c080015d2cb4b8800c080c9b5000960805a27b42400080556e4002284439800960800581017e1480500800d8b3d42c4800a,
  0x8009eb0fb954802a0800053080006504b9b1401208a0b2b00009480c4189ccc0072080dac3000c60802008c1efb0000a0823208002f501875c800201aac8004608083a7002e44803c913f4403b4080036d03fccc800607bf00000e08008693d4f7480241a81bc00520872cc1000078801235a20400381e4e0401000800f29105b1c8008363484005a0801d4b0079608088080013d0800277010a110050080010f010ab0803607cf840070038004012e0802ff5000f98824657769c000626cf500046080100f00adac800809c634006408006552d0804800208008ef012368815c08004190162d080d812776000a80804e910209308024080020b19dff88244aa2ec00014356e280004036ff00078080076d01a3a0801e0820d2500162c80aa01c690000a0485040012ccdc3800720807f310040d4804208011e719e8d080c82f72e000be04d97c012e08021fb03d1788094,
  0x80059503e8148032ba65a8017e0802bbd00cb04802008019b100205c80ae42a8200010057480000e08a206b00001c80960c3f8800648721f000360ab7440096cc8118000610175400060886aa30000c08024080015b05b8d880fc08024a100a9808078121710006e04b1e4020e080207d003a08807e126f0c02420804a2300a0b8802eb9e23c003e0821229000140801e1670ec00a8080465d0163cc80ca08029e90023a0800c4c0818003802e3a800a608037df02a21c8050035dbc0100083c6eb00047480aa667718002a08136ab000464803408003e513b0fc800608008a506ba3080840808cf3002628802011d658009008028d901c358802e080010d00dfbc80cc0800f43068ebc80020802327000cd0800c0d78d800960818e8f00032c8006083e3b30005e080460fa4ac006e0fd588006408028810186308060080015b01d310813408023b1002ae88042,
  0x801e17008fe080160800b3f0013bc801212dfb00030022a100012082507900006c8036050ca0001a08000e3c4a7c4800c0800209050a148036080ade70042988028080d5fb000408800e080431f01cc7c802408392d100011c80183256ac0036080152906e99880060802ae30021f48022492e28006226cd34002a6b10d0003c08003d7004c588006080d5b9000a34800c54c7ac008a0827a7300074081140800bf501b90882880802ba3004a6881b63b509c0022089f8090000d88038080160700a3e8802a07c424002408a5a3f00002c80163d78e0003008008e9006240802a0800b475266ec829c1d1ecc010808001a507223c801c080157f01f11c8018023304005608001bb0b3470807c080483100c01880060800373080050300a9ed000c0803b5901e15c804423666c003a09ca380054023850008c135068023a0e53fc000a080204d0d4c70803808118fd0002c0800a0826b3700027c8048,
  0x276f0002a7151640008097cfbf00001480120802fe70010d8801e1f02dc003c1a0c740018021884003ac65bb0000c5f353800262bdc84001e08026b302c290800a080114705b89c80265ff9f000280800c3100a74080480dabb000500801645000d70814a080085f07cc7c818027703405f4096904300001c801008011690021e4800e1cf6280054080035537a7b0801202281c005804083c001e20c5200036080289700261c802a08018eb0021608042080158f01728c802a5df528005c083c31d000070802208008dd004cbc8042080ae2b0002888024080bdb30092408054b7aab80012d7cb74003008003e500731480841847f400447b866c00125f51200028080210d0090f0805a0813f2b00054c800e1409c0006a08063ef00048c802c0e824401de080d15d0018d8824c08109990033c08540080017b080038f029dc1000c18cfd80044,
  0x8001e707402080cc08169b1000c888004080058f003f0080120512ac00181072d400140819ff700098c801c08052ab01095c8042a46418003c27d110007a02a4f4000408039b300b46c80122a82b000380639400004080010f04d3b8806e0807e910105d480160899ef900003080380800abd02594080b208b09090000848276d1b710010e080275506fa7480de080008b6b9dd880360801a3f0064448042027588003c0801583124ad0801805fb800056029414000c03f8b40076056c7000320802f0b008264804849588400300f00dc008a1bbc08026208017f500399c81320800dc917ae40800e080dd390008ec80ac0800a3d002904800e01c850002e0800a6f3ec1b4802c021dfc00423e366800a207ad1c0046020a4802b80bb48800920807bb3001f3c80040ebecc00540d4a0c012863e12c004041cfac0012,
  0x37396c006403744c041a6a16e8000208005d10182d4801c080b7d10005dc807a76b5a8005a14d404000aa54860005608003d708004fd0067e500d2080051509be70801e082355b00070c802421c52c0024a3e9040076080a321009d68818c8538c0004402882800a008007510356e880080801549097b08800c566110003008001150987b0804633faa400020800bb7001520804e03235c003003a244007c05c1e4000801c28c001e080f413000460801c2ae268002a080095fa004c480840803059002a84800808000fb02eff4801846fc9c0042049f4800041a91c00080022840004841b730005e0821973000174803e080060702eec8801244550400402ff6c40050037214001e523b5800a0080701f0014b8803047a88803ce0811cb300142c817a0813c7f00063882f4080285b016ca0801e0800c9102c66c8042,
  0x801733008e088018037338001e15915c003c8673b4027c10f554003e082b447000220802edaf8d4007403aed4007e047860005e02304c006c34de1400ce508010001608005bf004434803c038f04001e01a8b000364e137400c8080061704eb3c80a605e998019e08000d302ed048186080026900b640803808040bd000370803608041ab004994801e1116f8003603356c0018081fb7d0006d480580800599ce0e8c80200caba39000004802408115e7002dd4802a08000431d0d8080360808f9f000734805a2dbf2000100594c0000c080bf93000e28806c405150004408037df0177f8803c08700c300011080601c1ff0005408086ef000968827c08000e90152f081960fe754005402838c001211b2d800382b8a48006608039cd01893480722812280010080076100a848800c08038dd007aa0800c08010870294d8801a,
  0x802d4d002944800c081485b000d4c802408001d3080038b00bfa500042a8724000e0250d8005e08006a168b83c8060ae28d4008c08024bb000a8480240802d3b0043ac8114080091dac8cbc82ac08012fd02987c815020d80c0246022b40000a07e99c005c107aa4003a0801459043b00800608005810a9c74801808023d50f2dfc801208003a1009f60800c08183b90000d8800c2cb110000603fda4004a05c41000422a2c5400040800751020eec80260814d53000928805803289800bc6729d001b4034ba8003801c318004e684efc063a080024b021918802a2a936c001e3e9f5800064d24ac003e08b570001c080065b0d4c888020080083f0027988076080642b0008ac803e08056750018d0801e12862c001e3824980016023a0c0018061164006809b34400a20a6708003c1359500018080125f0151a08034,
  0x81097f000ce4808c059efc060608016d3003c20804608044a100d2cc802406396c0086880240000605d8140016b7a9f8000e09c79c009002017c00160800425151da0800c081548b0002b8800c08029c304b630803c09248f100001880600801b3b027a388054080265300423080c6080016700d37480a222c140000e1ec94c001e87843800180800335008a68800a08019fd021eac803208003a97b3ec080100d8f6000200240e0005e08043cf00fad48158080137b001fc4809a080075504cbc0842c0808ebd0016f88252080103f28fee48018019b9c0002c6fa70002a080efb300025c801e460580001237c10c0022080c18b001638806062bb7800140800dff39cb508030082170d0008b0802808249b3000180807403acd800580801a11017a78802601d7f4003603091000120801741004f94802a08000c10630c8806008005811e476881066a6b240050,
  0xada06c005688da10024c080b989000928801612ff84008c080035b2c12bc800408025ab00744c821c08013071da564800e021328000c08000950420e080122807140046050df0001808030a30008408098080025f08005270123d1006c0a67d80066080a379000efc800496bcc400a23850e000720840417000054833c03b034020408001c901cdac804aa048280006052c7c00420815151000e9880361f5314005a08033cb00c1b880243fb7b00018096800000608514e700028c80060802c7700084880580803401001f38805c08176450002808082080823f012f84800e08007ed772ca0801e08016b500110c801e739348009468d24000d20850f2100027c800c0800b111ea11c8042080007166cd8080300283e0001a081cc970007cc801c0800edb0cb1e48026080e125004a38800c0802501117850806c0561080108846538008a01c394009c08009051e1c7c80ac,
  0x29ee8800400801dc5003ac88092080035901087480700800a3900689480d404d164017827351c000c0e274c00800804289006194807608010af0079088056080c1150001ac807208019cf00582881260801f39000f34824a0586c800f60832c63000414801ad6cb58000c04aef0006601a21c00043fcd74007808012b9064c74802405ba3400440c31311000004801008006fd00dbb480aeac41c0000608532e500009c80140210dc001e08122350016108006082344300059c80be03925801223075a4008203168000d8080da3f0011d080c0431fd0001a85129400ca0812487000258802c08005954e4390809415127801a4862bc002e44ffaf800be17f7fc003e080b951003d0080240922435000028804015721800363a5fe40006045b40000e0811cf90017a4801e0b07261000008800c0f36b000780d7aa00022,
  0x8004fd006b0080d608010390440648092059770002e08838f700002480ba08005e704902080a808011fb02fa90800e08a59df00001c800c23cbcc002403c49c002810ef3c0188080643900092c81c80489dc033a03b6d0011608006fd0188cc80ba0d9310001e0800b890034548016080003d06c8b880a20821bff00153c8032080008308004eb047981001008005fb0031e08020112ba000640800a21002058806c09d380001a08009a3001b04801e0801fe70010f0803a592974003e86ae60003a08370670001d4807e0800329005610800c080055100598883ea080e28700066c801a0a49841000010805408000710e77d880d008003b313300880c01a329800920801639001c04807c0802a8b01a1b4809e30e5d000960800ae5030fac805a0801bbf0019f0806c778d98017e080010d3da9dc80860728b0001ccae198007e05106c001a08c228002802a4c8002c16d2a00084,
  0x8020ef00330480ea0262b800d008010910023b883c80800c89409048839a03030c0024080059f1bf054805a0801549234a088018129528007e0397bc0014080061702b30c804208005ad002b608028082590004a0801345061e748022756ac800145a82900024021008000a08001f30325a4803c08151610001bc800615c33000186036c0003e0814a0100035c80300410cc011801d7b4007a08000e900f8c080780800095080016f029b31003a08134350000e4802402250c004a0802cad02b1808084db9ea8023408002cf57fbb0801c08055d9009528801e09fe91100000c805608000650ea4f080b405f7680016080013d11a95480ae08000fb11dc00801a08011a7022de48156036c200124055d8801aa080a0790083f4800881124c008808d0d2300008480140917ec00120a8760300000880587746d8003008054710116b880ba09720c700000c800608031ed038bf88044,
  0x8002a58213948042080004f08001b73c3409003c08491810002d0806c1df05800500817383000568803c080e7e90009a0801812abd0002e08547c0018080091dcd91f4802428733400f0080d0ff000a5c80140e76d400161c2618005001ff18001808017410072c880820801997000e648012080044f00435080f6080163d13658481dc081f30300013480b82623bc004208208850002e8800665ec4405e81469340008080095f0084bc800c053a4c0034080011b01a724808c085e96900002c8006448ce8004e01b11c001808010a301024c802808004a90800509009e7d001a1f4b7800060b7dacd00000480102a89c4000808019a9000efc80220874b310000d880bc080080f76d68080b820ac90011c050008001009b3df30000188044082a63d0004708006366f44002a080010d10e410803a08000a709af1480021e9a88001c0a2420001a2298ec0046080aee5002520801a,
  0x80a97f00084c80aa082b59100007080421d671c00300815a5100048480600800de700127c801c08008690fa8b480300801e0b000c6c80261f8db8008e08018d11c4d3c80185bbedc008042c2cc00660817375000290802808023c90006608096080089f0445a4801220b830004e0c795c002a01dca0007e080147506969c83f2b15d80000652ba3c006a2dae6002d0080003b08000c539a80100903f816000a40800ddb15dfb880068b91e4003008002cfb8e154802a1e7f78009a0800eb1002bbc800e0800c91003aa88006080062b00929c809a080027700f6788096080236302c0ac804e08000170a0c80801408000f1032348805a080370703ae1c8054c98c14002208413d1000048807a08000a70ac4cc801208026050ebee0805a080463d04b68c80a008005cb1ae67481ce080082300f87080e0080298f000a908240080109d00433082280801fd3004580811a08131a1000b24803033869c00100804717019df48060,
  0x39c8e800020800d01004f4c80220bc0d00030b3865000380aae000048082b4b9000230801c080010108b54880ce095df4002e08002dd1bc9c0800c08017952a4ea880060800c9d001524804808111eb0006cc80a809be70100000c8096080051b030330805cc311080094086c3d30000308054080032b007398806c080283d003b10812c09b028004a080017f2a3cac827a080013d00c0f080ea080a5e9000b6480240bac6c0110080d18700017c8018080058f05b2a48046675f78028e0805c090069cc800c37a58c000e08038dd0045c880040800337039480800c08008db4213c880080800185080018d0714b9010e0810051002204800c080064700602c8030075fdc001e0800be100d29880be056124013a08002e7096568801c0800d871480208044081638b0003f8808830e0b8009c080069d03813082f0026830000608003b36b374c801008009a900516c8026080bff30026f8806c4a47a0007204f7b401cc,
  0x41748803580803cdd021af8801a08007db263cd4804e0806e7500a1788022080b5010001d4808c07aefc0016080086900ff60802c0829e3f000088803c08020fb0572f08096100c9c004016cd040030454fd400980802a1301ff948030080fe2f000b2c81360800c2f0046c8811c29597002621b4c7400080535b4006c080037303a46c802a080337f012830800a67a3ac0078080486d0003b483aa4083c8000c080044300b42080460d65fc0048080015115b04c80140ea6ac004c086a3cf00003c806608001df010ae880200c2578001c022800005c1df00800220844c2f00015c80427e28800026080085f05e0b4803c0800ae5002aa480a873891c005808004cd02b47c81624dc0b800d45a887001860800a7f0325c482bc3ccd440026050180003c080028702f7b8807e0803c4f003d9480360800d8b02f0e0802e080046300351c8056080746b004b988040,
  0xc54a4801e6080116900d9c4829e06d7a00062085bb0b0000ec802a0800935020d888030080005302c3c8808e06d9ec0026167b4000101aac60000c08004811e21488020085e5850000b8800608051a3001b64801665991000183952200008244c70000608008bdd175ec800a1d889000484d5da0008c080d94f000c08805e08003f508003fb00fe6500241ecd8c013402d22c00c005026c04f6086f30d0000f08018080026b051300801a08008050800823001b95000a08030590037c8803008072f500e478802a01b684001408001bb01e15480040841c750001d4801e080018d14e158800e162d3c005a0852ff700014880ac080002f080006d08d811000e02902400721b88f0027a03980400120801f9904e40880780800b11001518800208000e53e8d3c8024080402102049480040800a9303534c80f60801163007b78803e0806f4d00fd848016080394d001080801e34a9ac005a0800bcf004cb08074,
  0x2af5a40072080a26b00080080280807b8b0032d0800c0879e79000168804408000438eb73080220d8bc4005c080096b1deb348088080db1d00099c81d43f0bdc004a080031d015da8805803dab8003c0e682000024b182c00280800c616a062c804808bda6100002480320809283003bc880b81151580246080ac8b00191481b208061c9002cf8809033656800240801619002db08042636d34001c74246400360803b9f020cb8811a080023302ebcc8266080881b001aa8805a09bca4001608003fd03649881200805cc3004b48803c0808281000ab0802a6582540026076850000608149f3000124801e08008ef0062a880040801d9f0008a0800208c5f77000014800a08dfbbb0000788026b0ea740022080024b0800281015559003e091179d00004c800a08002650794b8801a08001c928102c8124091f9e7000024809808025cd0078a482c20800dcd00cfa8819a080064d178f04800a176970003e0b3a040006,
  0x8024a10445c8811402b17001e8052f60002e086f313000024801e0800089063e88808c0800cc70012b08022215eec03900800a6f0c023480260803a6305a7c080420915ff900004480184b40f4005808001c902a0e480360800cfb01425081be313d3c00480801fb5011e84800a087a447000150801a08b057b00007c8010080045d006e94800e08000a3080011b07a1e1001808005270317b0802a08001cd00ac64807e455f60005a0801669082fdc8058080048b004f2c800e0a3d20011408006cd17fbb8803408002817f305080a20805a1100a92c80140800515030c7480520803dbb003540806c0803e770004f8812c3b0c70004ea4309400a20800713167370808a9a54d4009884070c001c08002bd00846c804a08013490b5660801e02bf2400a804835c00a861d8ac01683b324c02ac08ce42f0000348072081f3eb000448808408019990091f080280800679a86f6080c09e50e0001208a913f00003c802c,
  0x16134c000608012530014108050039c500078028b2000040802d43001848800c08000839f0000801e0800a3913bad480380801183077bb48054080f6df00067480640a4f25f00000c8036080052f080055d0069a9009813cf180030080020b8c9428801e365c14000c093d423000014808a28a680000a08088370127bc805a0801bf70059b880a40802a6b000a108244080012508d52880060809fe5000234801e08527810002a080500800bf507eb0080d213504403180a1556300001481fe0803f7900b3b0800a08002a10a3ee4804402a934002a080060700adc081027e0994000408002d700d59c8030080062f002d3c805003a624004037761c0012087be0900015080480801d4b02d60080089856d0000603a4540016080f67f001e78801e080064102d474800e0870d21000020808a2bb6c4004c093aa4001833de6c000608bdbd50000188024cc11d00012080031d01adb4804e397830006c,
  0x806faf0087dc802a081b54d000440804c08022210038888006080050b0230048032074288003c063a4000a8080020b00ebd0801203c62c001c1af904003e0803037000f2880540808d000060801fd304a7f480180800ae5029dd48004c3ac1400548244cc000208028d900098080d0080025730f960801e08004c101b09c8042066de0011c0abe3803540800f471916c081183a79700024d0d9280020080c895006238801001ab9800d2080006b080010703042d001e0800a2100d1b88096183a8c00181dd2dc003008003a917712c806c265e840056257e880196080010d03af5c80a808003cb12ac74800c080059301557c803e338b5800244d75f0000c082f141000a788034080144d004c50801a080013d04af3c80421d5c780030080095919be1880521d50a4004e0824fe300028882960800463004154834602d7200014084742f0000b8808244565c003c,
  0xbd30c000240800c071803188018088c26d000048803c02abd0001401e0e8006c09367000fc080045503ed08804230a4ec007013f8e40066158dd8014608011f508d6d4803608004a90e96508078080137b0bda40800c1c2718003a025494000208017a5017fb080b8080f0ad0002408036081c1ef0000fc80de0800d3d0b4468816e176c7c02c648e09000dc0803d91002f588140c25e98009a22e7ec000e0398680010bf017800860803ea1000c5c800c04a4d40126038228001c3d56600002a1abd400586d1394002a51ade80024080024106045080f21fa32c006c4620940022080023b08002ab0119d1006808033350358c08064080085305632880ba0a077c011408005d111a9cc84ee05eb8000d008036bb001fe0802c08016f7019be88010080004708002b3109de9002a0815a5b0000cc802a08017bf0b0ac0801209452ef00000c8044,
  0x511548001e08bc6e100002480140800e1724d5a480240804c55004f548042081a93f000208805808004bd007e78800c0269d000f8551c600304151f0800c88162a80022080568f002c948036141cd80006080c88d0005f4802c05155c002208037d50029d0803e08434c90003f4801c08010c90085ec80021113e8004e080483d00952c8150041f5400ac0802ecd021084833808009fd0063348022ba1590007e4cf524003208008530b12908018a5a5e000820800ae5003d5c80ae08005e707470080061546bc0002080031d009fb080041362d8014a0831f0d0001d4815803f254001808007550034dc800c0809faf0004b48030080f1d5001e1c802815042c008c07ff3c001c080069d0027248174299964003802ec240054604dbc00a807d294003a85471801ce08004eb008ebc823c08003b90b928480e407678c012a083ffa30000488054,
  0x8821d500003c804e083358f00031880c0080004908000830a5169001408005cb0321e0804e080bb6d0020ec800a028cb0003e458c2400164c5a38013e08002410161ac830c08da14900003c81da0405000180080043f024000803c0800029554c588056091dffb00002c800408304cd00015c803220e0d0005e87fe34004409d277b000014803610214000121f5c94000604fa30000608073e7002d94804e08075eb0035188048083a423000188805e2f9c040158086208f0001ac80a80811fc900044c801c0817a5900009c800c080041901458c800c08000e50800373032d6d000208039ef03de70803a080163d0178bc80922c0f98005e082b6b10005ac80f80843d4500051483c4080052702427c808025f2dc00160800abd049a28806c080002b080006121a62100240815d730001f8801a0804997006eec803c08073e500056c801c0218ac00020800ed10030b080a619493402487c60c4010c270a5c003e08b6519000040807c,
  0x5119ec00ae08002e30634808036954234003c9aa814002a0974b09000018803208001e71cc1ec80ea0a57a8500001080f43a2c7804e008003a9004c688014080c07d0001408012080a309000bb4808e080018d044700800c028f980066115e9c000608006a1067e3080aac1492c002a0836b990000b88010186d680014752c20005a0658f40040080016708003d1009f3d0038080db910001b480700321cc006c08005990529d480c8a014ac00ea6717a00010113940000e4dd8bc001c08095cf00c594802c08013eb003394803c02e96c00a808017951c26ec826a08001250800377059fd902f251a8fc00180834667000324810a16b9b000360803023000f94801e033f88002e08032590017048014027a640058081ce89000084802a057420005a08004b100caa48024080015d047d9c809e080a079001118805a01d80400160800eb110a92880aa0801bd90008d48028,
  0x3487c000c043c0400040801f1b00b85c8038042a640006c2f6c8001c08018d714a0c080540dd50800080935d45000028801616a24400aa0922ca5000038801c3b583000d2080050bcdc6d4815248e4f805ac1ff6d00016517a4c000c0801e2b002a8480f608000715ca300800c7aef380030080074f003228806e042d2400288068bc00780854d9300003c801208ced2f0000188002431bc40012080230b0288e08004080075514dac88012a20ef4001e47c958001204848c004a050b00001608004c100d254806c09d903300000c803e0bb4800018080782b0004f0804608040f7000e94803608012c11b4128802a2672dc00140b80e4000408003df007eb480140802ff905be04801608002570e44808008059630002a062e1c005814d4140042d888c8008c46a5d0005e4bd3440084080144d0695648018,
  0x83a2b500065480a87234d400f004b7ec001a08104b3000338809063c1880084080452b0006e080360802f0b0010c480246a5554002209bfe8002696b42c002e0b19c0005c0801aab001888801e023b7c005e08000710800355098311001e02289c01d4293d0c034e0804121056010811008030b90005f08016080032b08006f1006f85004e080538f000618802c0803b03025690802808038350004808080080364d00328080b486471800060b5eec004805d0d400460801237007530802c0a0cb8005a0803995001b5c80941375ec006e080116f17b52081f608007e10ccfcc81460407680118038658006e08011c3004c7c81260800dc93d99d08040643d100018083ce2700012080420b8bfc005497838400560800e2f001df8808202462401260d0d58000608001f301b144803e080059f1c10b0803433fa080098ceb86800e40fd730001e,
  0x712fa4001e022cb0005a0806e93009ef4811c08088fd00d364824c029c5c00047bb42400180571ec001e0801c4b002358802a088ed9f00012c800c1da1d4006008003e50800565005845009c02121c004405cfd4000a0806113001278802627b03c00ca08010b1012828801a16249c005a0fd4b000040819859000768802a34d5bc00360800a390c8f8880fc080007f0392108018082ecc90002a0800603d5cc000c084521b000084801e082aec30006c080060265a4009c080977f002664801a080263b0a52a8805808306230002e880029b12d40048080450500b78c80880806ac900072c80320820357000350801008079d90094b080560800c8902ecac81ec08001a301e55482f808156910003cc803c080004f08000830fcc0d001e08008f50709f880081bd348007808009a3412468805e0800805003b04801e0800c5b102ff0804e9771fc000802e61c000c08018350025dc809c5724040034,
  0x8000df0496708066080018d06ebdc82c266de60008008012c107bc2080422b3fe400460800c77015c30803c54ef8800607e9528000c047a000056bd1504002e080008b0318788026b44294002406481400d808009c7001bd480220924a45000030813aa4b954002e025920001408010c1006c0880187edc28001c08000ad08004eb041af1001e080040700927c80360800dd507819880900f7ed800ce31c7bc01b6459dc004ce08019b5000fec800a0801ca5000bd0802a20aaec00360800a850024f0801e0825e40038c2e2a4004c0809e3b0003fc801804ee04002646ebb0004ccf4218008401fb30002a080264b027abc80061abd1000420810345000354805602c060003c0c5af800161092cc0008619f0400300756740004080044300fc9c80260448b80016361f2c00080800b6f4313548058,
  0x8012b90030208030080109d281fc080182da930000c020d380004065730006eba7184000a0522000020080017b08007cd00eec100120ac64c002a08128a5000208800451dbc000a40806db10029a8800a9e7d8c003608108eb002178800601a66400ae080016108001df0644d100ec080664d0009c880ae0800821017104822e039f800048129b90001c138648003608002d70803c4809608001e702cbe0828e080009d657984814a3232b0004808092470001e0801208023dd0726fc8014080184d0029248040098e74001405f284001c6ffa2c001408019a301b88c80223500b800ce2ac9ac00465aa32000a457be7800940800151011c70807e0800d2d0022a48032408650002a080017f1bcefc801808e01bf00001c80101d1ce4002602ba60006467282800021af7ac02da0800239006ae0803209941c004808093e500086c801e,
  0x8002832b67fc803008006ad012b9c8004134c4c000e0242b000540800b89001e08801c0748b00032080051b06a96480be29be90005028b77000640802ab90234d881b0153e5804c20800cb500ac4480c20d13600004cbf5c8004a080058116e454800a03bd90010a080adc00280800d01001944809208026cb0081288022167fac000e0351e8008a08000b5038af4801e0fe588004608521bd00003c803e23b2d0001008002bd00c33080320260e4000c911fa400400815f7f0008048018080048b0a4214814a080024b0060f0806608000e508002ab025045002c0ee694000408de241000024800eb7c74800420859f7b00007c808e0404e802fc08001070a47b082e008240fd0004b0800c8a73c8000608002ef015714803e1ae690001608002091ab44c801411d0c401200801ae306e654803408070f9004e2480ce0801dc50a7e88800408000c5149bb08008,
  0x80415901456c8066081790001e0400c400540802a55002aec807808002c5005c84802208b5e29000018802a0802e8503e634802a08d6f0001a080262900158c800a0814261001fc880aebcb7ac003208018eb00243883a00800c0b12cd9880c836819802ca080100300106480240800a573c74a4801e0801393032960805408051cb0024f88018135b9800660800829002044803a1647d80050496868001e08015172d9ebc80287b73bc002471bc740036133c9800320b8dec002e080496d0003a8802c081f9790013d08018080081503f0e0805808000e51d1690802a1095540026c067f0009a0808413002eec807e0801a6b021a2084260800f4300249c80de01d83802ee023b8c00fe0488c0000407de98003007ee2800080f07b8001e10000ef4964e48036080bd1d0004a08024064bc8002a0803cf10074a4800cc0b974001e0731f0001e,
  0x8000bf06a5fc803cb9525400140800119022124816e084a17100005081b676822400660818365002378802208033d305697c802c080013d05726c8004080011b0800239014cc5001408034bb004c6c810e4f0e5000c40803469001c38800202588c03f404aa6c004208021c7003c18800c08005c9d97c40800c0818efb0016988012080136d0f1a048008025c3c002e08006f731f458801e87f9fc0060080fbc50001a4806e0804d27018c4080cc081124f001678838e0f2b44013408001070b5cdc80244d0bb400880801cb7057c84802c03743c0022abcff0002608057130002bc805411f78c002e0800097030de0803005760000389d313000040800107011988804808082250028c8802602446c0178093a393000024804e08009430089a0820018e1e0014e0a555a100000c82f00801bc50a58d48004080da1d0015e4801208023c900088880200801499005a888036028bac00160800a1f1435208062,
  0x800e7100a500801e731f04001808044290004448062749950001208000e501156c800a08011c3004b78800c08006c539bb80801a915c1400160801613001c2080080812bed004250800c48159800a82b9838002a0805f27004a2480782663bc04080846abd000364803c080652f00793c8010080234500c54c8006080048b007a70808c0800dd3001f58801c10005150049e080a84955700072080c3bf002cf4801a08001e7014488801c0d4dc0003869f0700148080766f000cc08044953788000a88485c01b20808ba3007ac0800408023d5038d78801a080b3f900951480220800595125640803e06fd4c00040800557012fb48074944d6400040598d401aa0851eb3000078808062232800f408031db009d5080c69b9d6c02fc442324001246cf180012081bdc100071c805808010730051e4800608007554426c8801e13236c007e08242e70011d0801e0e2eb40054,
  0x8028750007f4801002baac002a137d4800060888e4000601f3500032c96fdc000608000c71333a0800a080074f026fac808c0ade6c00360a3e7a7000008803a080574d01ade4801a080031300f52080f00800c83015500801e040bac002e0843f3100004881ca246e84014809f2f4003e68adb8005a020e3c013c0e39ac000e08027730006808214084832f000048805418a2f0007208008db081ffc80200a15fc010c55659c00080805149006bbc8018a006ac002208002770061b0801a082418d0004b480180801fe7007e94800407cdf4007e08030fd0376988018081b1ff000138806c4a8080001809f4b0005479cff800f20804739000974805a080016701a3b08066026a1c017808001bbcd14fc832427f294002003793403a2081fe790000888018080399b012bf880040800853013b308048080006b05ff408024080007f2cfad8803c,
  0x8000ad023760802a0838f7d0002948036080135d28506080140800a130b34b8802808095810005e880180800aa90035888084080a0f1007ad080260ad32400101be3040068038084000a080dbeb00036080189f30f000140807ea700f508804e08009493fbd948058193b6c02c008017f3005c2c84cc082e5670000b4801246be400006a7487c00148d26440040ba201c00021120d80034041520003c08eb18005603aaa400180574c400a0080020b03434480c00832a310000fc800e0800923192bf0805e0802e9d03a35c805011b90c0006b4a048000697876c001c084384005a0a341000382fc660004808000c53e2d30803c02dc5800be0804f19000ce4874c043e64016008005092a894c803e0803bcb000958802a08004a303008c800a5f45a000ae08000c526c01c8014100009d078f44800a08054f7034f38805408000f101db208002,
  0x8002e78a79f4800a3a3fb0002456218800a808025f702e698800c025080005c08020ef00a868840c0800be901b090802004ef70004e0800509047fec80640e235c0032087a291000058803c12d67000220dcecc001a080062b003ec8804cbb392000420800c5b10b7ec802a18b71800420801c090b4a4480060805f950066788006b93dcc000ecaf1b000880800053133f8080262e3a5c0082243ff0000e07ec1c004c08003d10435848002080035f4dc7b880b2080215908a5f4801408001af00c524843809422c002a080009501a88883d2c0c634000c645cbc00546a1e3c002208016cf006480803e080060d1a58c4801608023290029e88032746b7c0012080220f008a7080780801da5016120803c6526d8001c0804dfb0100b0800c0b57e80036578afc000843571c0052082b4a70004c8803001c2a800620800c77041b7c803a,
  0x11fc5c006008018eb084b74801611e0e0000e080006b08001151a6bcd002e080007108000a312bda900320802b3100c6d48076080e575001e18805c08165290000a08346b02c2c0144032bec0048c2c364003c22e0b400260802e930217a8800608c5e5500004c8006258ca00018081095b0012d080d6080024b9d16f482000816763000ed481c030102c001445ac9c003a1ed638001215459c0024080030101d21480260829d89000070800a440c040080080496d00116c80120279380034080230b000ff080540801a2110531881ac203d50004e0234ec009608006a33a545881ae118014000e02777000040800419101838801e080004908001c109f3b5000214c91800b808008690df488801a080033500ad5c801e080159701e6688066080be79000194802e0800827005f40805067022000060800e270028e4804c043bfc017c023e4c01f8080b74700103c815a08003b9022ce0800e,
  0x8bb01300002c802e080041b0866a0802a0dbd14021e04c37001780800ddb3604208020a718200064080ab71005928809e03e4a400ac0806fbb000eac806c08008c302934c83c23690580010080017f0241988002b0b6ac0174090e0d100001c80100804df90383f48018080096b085224801208018d70018d8802c08005a700437080100802e0d00843080684977e0007c2ee31801100847c6f0002f88054080083300cfa080d0694440003e051014007c0807bc7011b44800c080025f038d24801e0800449010e788008d1072800f609178c0012036b48003c0800ed16af1e0826ace3164012005463401683d110400280804e2b00042c8024080393d01320c8006bd2dd8000c08006d303684080a815fbd000120800607005cac81ce0803761004fb08096080276d04aed4806c01b53400780807b350056ac803e080004707f94080a008003b34f1a00802c0892e8004e,
  0x2cc9ac00120d43a0000c6874080012ab237c002040a3fc001651cf180006080100f02493c800808002d7012ca4808e08000470800089146401004a0818b9f00160c802208003a91902188020081069f002b48801c074970007408011c3014a98800a076d94000608007b5003d68811a1dfbd4000208001a518e8108036080038f033584800a47a69000ce444e44011e080005908001a306808905480807c3700eb4881060218c40108024c54000e0808ac70007708010080326f01d3108018080004f12e40080bc08021f1005b18801602430c007808016bd15c4d4806608c0439000060801408008595717f8803c0fb800001c0803b450030788026080bb43004fc48046103dd0006e0b5f04002a4cfe40001e04da4c011a080001708007550ce8d100100eac90000c04a958000208017cb03b92c801802d8bc0078143374005a29b0c0002826ac30001a,
  0x960ba8009c1d90c000040801bd1048c1880240202b00098081b385000940800a081141f00057c8096acb300000c0800a2142b2f88116081d9dd0006ec80ee080109d05b4a0801e0861ad70001a48014042b6c001c0851ccb00006c803608263b10000d882b80803c7100c9788278080f30b0017988124080094d0a4a308044487d0800363d21e4003a020d1800f60b4b4c000c08083e900e13c8050156a6c003409183c00200800eb100d7cc802e06ca20000208a5ad30000448030080150b0173a4800c08bdfc000a04a3700074080014b01fef8804208121af000124810010000b30c3924802a699cf000083c3340003008001370133a0808e08008bd02897480206b64a405561837c8001808002a504b108801449d500004e7aa79c02ac080e0f30004ac80366949a0004608023351329fc802a080039704074080b6b7bda400240815ac30011848004,
  0x800335bc189c807208ab6f1000038807e080055d2ac3ac86c60db320003c0801b2f0f9db8803670a8fc0012080534b003ae880160805b1f0003cc80140837beb00004c800c0801849016e6480ea03c59800065c5534000a3e5758003c080cd67001d40801409e588008204035c00120818d6d0008d0801e08028130110f4800c08083530009cc807ea510e0000c5ab2f8001208012fd005fdc80540800dcd02811c806002583c00c0080008303ae0c80200805d0b0028348046058290004e08018430030cc801408010fd0017a480ee08000c708002cf07c83100e007e250001c09d5d6b000018800208055e7007124809a11682001040319d800d80b750801da0800d0100113c8096983af801180801349003bb8801408015c132345080040800c4103aa888012022254008a3b5b3000ba08937a500006c801a0800d03005438804608000530691a480124d7e28005a0c5cf40056,
  0x8050ef01a3c0807003ab60000204c60c01b408395e300009c81380800eb129b13481f40800281006d24826a08210f10006e881360800f950039cc80385ffad400040801231011e44803e02a14800a80238b80016185a24003208030df01551880e8080028d0086288006080166d07113c8006120ae00042080ceb7005b2c80840800ad90260dc8008080271900193c801608058bd01f75880122353d40014080080f00265c801e23c3f0008a08000ad080023b0257fd017e0c9cc0002c08029c300195880901a6318005247cdcc03501a278400b808012b315ba0c80120801bef0a14f080a4295678003a2b76dc00da08030550032008046194484001e0801c4500dea880a201c2e4007ad8050000424f2a0400160805245005bb0801a2ccd440010080380b042834800e0426a00046062e74000e10895800b2026f3400500801e4d00508c8054,
  0x80038f004d1c80b60800a9727ba2080de1bafb400060803f5f0276c8801e080915100076c807c34eb0400a40954dc00640801f0f001f74802001de3400d2039cb0023402f2280010b633e8003c0802173010950806c0800c0b00f0488014080ac63000a908010080008903fff080060800c9553910c8072080013708003fd017221004408003cb02f8a8800c05054000245b39e8001c0856cb3000240824e080360500083c80280800a8b0d37dc803e27aad8005804a4780282082270500038483cccf651c002a4e6f1800260800fef00104c800608000bf02eca0805e08001c9b653d4800c0800af1048d2c801813bfe40020150fa4001c08003c700858c801e5d79080024080003d14bce080080812db7000250802a080066501a1f4803001c924006c2de7a4003608300e50007b880302e6598001608005bf002de480080805381008abc801e36a58000520801e3d020e5c800e,
  0x80002bab8c20801e087598900013c8028080235904c2248050080305900561480820804109000db083f29fc1b4005a103238000c081b00b0011c0800a06aa640032080005922e668812c080183702579080040803c890005888074988d00004208473cf00017c801807baf400b2a3f2480050152c080012c98efc000c08000c104823c80105437d401264aa66000385a3bf0016c0806719000cd8806c08000c50e7180802a0caf14000208031ed00e1f880280801597001098800e08833b700007c8070080031301863c8002084342f000268801c19956000a4b073080118080035b0b1888819a01dfd400ae0800cf1002ba881d80804c93021228806c0805383000cf0800e08543b300002c801001a4fc00d4080527301192c812a0802069002ef881041cd89000040802c810971b88006320a840042046ba800420801a210017ac805002559400549febf40010,
  0x80036d11f8c0800a08004d501554c803c107ab4014008088ed0008748370029904004a811fc0002a287f54001c0825e5f0002f480124bf2d0005a05dbc400720c21a80128080fccd0001188046019f14015e2fcce000520811b3700035481280800c730029e4802875111c004a2f1c08008214250c000608004cd199968803856960800243e1340000a085d8f500003c80f8080030100b72c806a2961780038080aabf0002a880220812b6b0000cc804e90e08800509faa08000a19601400c808ad2400600801c19045a3480640806dcf007a04807a65a83802e61000049a4a38483d208018d107177880720800acf00573c80141ee804005a0252e800040800a6166fae0801402aef8003c4d8a8000340813a3f000f78801272477c007a10db0000d6026d3c003806ef3c00960bb7d8000c,
  0xc9b1840018080058f016c4480080ebc3c008808004c109c33c811a08028d502b63880d23ed56400e4080111500674480020813507000a28863619ec7c002a08013df02147880123009440018709ea4004e0802275000db88028523a58004e0804087000474801e08024bb0020d0806608030fd001074803e08009a3001af88018080402500e1b880521023cc004e0801fff023e6880600800c73903768809073849800ba717414004e08135fd003f1880080abab80034080015b0630908062081ae6700085c8048080059909abf4808a080015101e5788072080285d000cdc803a0801b23118b30877603710c00240c738d3000004804008001672a2afc809e0807a0001c057438002408002830c76e0804e039984000608032f3011f88806623baf400360801933003f00801210560c000224e4c80046a417ec003c35e5cc0026a89b3800166ff36c000e,
  0x5507400f244c180003a08243b3000264801e0d8570000802d140002a1916cc003a080223903fc7880443d1470003cd3aed800340808509002c1080900800a57016d70804a04aeb40034084f30900003c802c544aa40028080103f000e0480127ad7380066080538f019eb4803c3dbec4000e052f28000c2bc4b0000c0801849001cb880480abf13b000008800608f5305000014801c5f2e2400787debe400b0020fcc00a008007c900f5948062080164500335080b402315805b2083913100026c814e08035d50005b88012259ecc000c080035908004430065dd000e5269f0004044eef0009820ab80002861c710004a0803b21001fe4800c08028bb0056cc80a008006070800821002f1d002a0813ba30012f080120277a400200800eef002f8480be080b5df00a470803801fde000282bc4700006d2b664001a04d3f0000a,
  0x80042504c680800e08032b300172c800a75fe7000180e8860001a78007c001808033ad032314802e88e120000638e014003c08000df21384c80bc0b93b4b00000480a208001df0348a0803ad48d7c00e603da60022cd8c3d8011408036cd02f3a080cc2f79a8007e095a24008a08000e5080017b079309001a080010d01a924801e09e978008a080003d11a3c4800608001330112a8805e08122f90013d4802608024410006e080ae0843ed3000044806c5e00cc002847a6fc03c808406f70003d480d60416a000ae0804cc0002080007f1e4600801208002ab08002c503d42500be080943f0029a0801408341e90000888042255ca4001e0809bc50071f8806c08005bf012fe081a409f3e8001c362220001208d4ff900005480380800ae5151d6c8004b4de3c00480e6fdc002a08028d90164a08006080467b011e148036ca3788005c08a6c210000b080f0532db00616,
  0x55dd78003cbfb320001a0800e3b00b53c8004020f64000c03348c004a7771480078080025f0099c8807e0845d3900008c800c088661b00002c820a1d0c60012a08000c502e224838023d1b402440801ca5000894804a08026cb02df10800c08038cf0052e8800408000a3036090800c0802507009fd880180800f4f4d6ad8801e0805f27000c24801e0804ccd001350803645756c008c080050b0048f480640802a9d002e14800e08085d5000628808a118ec4010201e4d0004613557c003e4208d800040801f1b05b44080360800e3538efa4c02a08000a7220b00800e02b63400823d30e00428083ca9d00059080ae29546c010c08001390399cc80204eedc402ee1b2200001022b4e000780822acf0001b0802a08006c50239c4803209a49800280800cf70e3f5880140800df329f2c0801808001f700707080100802d9d0269d080360254dc00140ba1e91000004802e,
  0x800ac1003778816cae3b40011651ef6c00d20603d004200f8f300082086e09f000054800648a7a00012080358d001f1480480803c2903e49c801e081846f001650801408014d50047988022590604002a2600700020493690002e08003fb02c9dc801469955c0010020424001403643c00ae252118008208014990ab30c801e08f8f53000048809608000250b86d4805408001df007efc8168020d84009208008dd005f808004019ea8007a080029301415c801208714a100002080160810ed900098480440804531000724804c03e58c00782782bc04b208001fd009c40802a08218dd000074803a0812c490043f8800e079184007647859000320775e4003a08021410beed880120eaf8400aab6a520003408059170063d88002079924009c081460f0010c4804208ce18003608018f5019ff48070789e340018026ae40072,
  0x8002e70240e4803202cd88003a08078ad0077c4804812a62c001a07b3d0004808005c9217460800c16b7e8006010002c51f4ba880f408005a71a8620813e0800f0708532c80140802a6b000f6482ce081eb5f000ea080d208038d7000bdc83a2081d9450001988024080076d010710808008250790005908030080083f4c4050801e0800185020fe48012022850002a080147501219c802a08b98800340800755755be0800808001c10b0b90800c94634800360805615000664802e0800257006a50800e097209700001c802a07738000648e5a08000c0812a0f001260800c0800335009318801402d9e00030080267b013f008012045254001801ced4004e0800c410bb33080b48c5498007e01d1a400ac0810751000384800e401bd800181e5b78001008002cf08002f50094c9002c08140d1001790802408030b90098788030081473d001b98800c0803509001970800a118efc0050080055706dfdc8042,
  0x1b28a40056080011501b4e8801c0800ddb03b4308008080021d008de08064044e08016208003cb065c0480722f4210002a085974900003c803e087024f000020802a1bd46c013642642000540894ffd00010880480805f09000348802608019b1013324804804a86c00760829fa1000120828208053fb01d40c803283e0780030918428005208002a1056d9c80800847e970003748126814168006a99d2cc000208048b9000b90801e0a8bec004609e868000e179e94006c46aa1c002e19d8f802400802a5f000558800e08012c1001e74802a0801bd71ae7088018080279d00d6188024080061103e990806609839c009402cc040008082255300014c807c080a12f00027c804e08025cd0082c881b208a92e900007c80b83d6254001408011690038748024987c5c00d2b3b5d0006a0800e716c56c4803c08004a947d72c806c086f7a5000054803e8a54d00052,
  0x80078d11010080840800119080014b20c9e900b40800dff11dff080500800cb90eaf10802a14f2b4004e080de97004100804608062830134ac821209fa1002980205e0003c1ff6c802360800137011b348028bba01c0014080067902d424801608028970031088024030150006e04336c0016080003b080010d048829000808ab78000c55e2e000306c6a40008208278d700018c80ce08113ad001a608036c8296c001808383d500019c801e0829ad7000068801e29581c003a0804111002c888062081dc6f0000d4802e080c6cd0005b8801a08030a301bc4c80a0309d8c00020827c79000100812c05fab800fa8f0cf4003cd817f4008a0815e45002508803e0804133000f74802e08005db00d350803c081002b002628802c08003cb006880813e02957c03480800f59001a2c805208005031b4530801209a074002605de60000a08002ab2537ac801e4265700006a48f140018,
  0x8f1650017a08017bf2074f48052052f0800e408001991779f080180d5ea00024383e38014a08058c100447c805a08002a588f41080062ec31400149a783c001c040464006e1e5f0800dc080032b005310830c0800871004ab88074020270000408a07930000a8800c04fb30003208011fb003a1c8006080059f0224c0803c0800565013178803c0816ba9000910801202d6ec00ea080049d0bbe2880469a638c006e0800d2b004cd0801608c83a500006c806e0cf2a8028e0827a5700007480240213ac00048278a400249e01fc0006218658005408000a308000b3369f0100bc995cf8007e08089db00af2483600411d4006002647c0022080003d0bdbe8802a026f4c00da0802acd0023c0815a0801a1702bddc80560801537001f6080580a5990003e06ffd40028080e98f0018cc8024081c3cf000a14802a08c82c9000018801401ade00010,
  0x2a7f74003208002770426d0808ad814b4009c080134f0015948076853848003088c81800180800b6f03a158800e534fdc007c119ba401a40804e79008c04807a08294c7000058809a039b7c00ea08003ad08003f501a1f101f408007eb0787e8817e030aec009c0802c590289ec801e048a08000e080815f012524800a094a1af00001880ba0c51840030080065b0023ac80060d4268000e02d82c007848f1f4000c02ddfc002a0800049080004f98fab100426b22d40006080010d08001330280c101b408000b308000bf0551b901b808007374c22c880220800d03002f6480320800b9930004080301a9060002a4e1b7403006308a40066268fc0002202232c008408168f10005dc8032080fca7000190801856a0a0004208009eb025954803a0817a0b00145880062a309c0006080055d013290804808002bd080f408006085366300035480cc02a6e4003e039d6000d8,
  0x800067185df0819e080334007e06c648006e0dc90c01060801253046230806203116c0018086083b0000348016164730001a0e68fc006403e5bc012208001b107e77080660802beb000cec8178080062f3973748038080ae4d0014fc809408037df008184821e080103d001660800a080b2fd0011c48096080009d0d3920801e057ffc002c080555b001294806a08295190003a8802608067ab01c2d48034086c31900006c802c080bd4100027481180803d3300359480a258504800e00803a4b002e58804e0800287b5330481fc0801aad0146f4804a08001a5016ff0800402fec8007a05f884005e32e63800b0025a0802520800e091284ec825c092244010e082a3010000c0800e0801acf02c7bc8012cfda00001c062c58002a1223340008a2cd04001806bb1c000a08096a7000de080840800527015fd880741d9c5000525dac5c0038027fbc0034,
  0x80002f9a77c0803e0818e59001f3c81962dbe68002a03314400300871ebb00002480140806997000be4803cd4a16c0028d340f4000c0709a400260806e95008ef0804c080ad8004402593001f00800c110075908048080229108f700805c0f62f8001016e8e8007a080a32b00026c804019e9e4039827f8cc01ae08003b9005bc8803c626eb0002c11c5a8000c0701c0001eac581400280801c8d001554801e02302800a80811ce90042d88182080040f008954804608222e90000d880061bb64c00200922240034080163d075894802608029a7004ca880582c0cb8009608af49b00003c80440306ac005a6a118000362ef9ac001c74043c00fe0800b470035e0802408008c30fe858802a0806db1002a5c80640acae6300000c804e04326000300b6280011c080044908005030090b900b226c94c008c0801ac915142c80ee,
  0x87d2810000f0802a128d54004e7cdd000032019b04001c02e9ec00180801e4f019c748012080056503b970803008004bda8f3f0802c081c0e1000568810e068d040088088b5c500009c802008194f50021d4809404bcfc00140363a4001e080ed3d0058a08042038984007e08003a900992080280865b00036071b5c02940800cc7682bfc831e080020b009cc0818e080220300fb2c801c3a239c001808027ef001404806c0811d110006cc80da09fa43100001080ae12c61c00122d05f0003008049df00263080361df98c001e075ed8002e0d8f9c0002bd5ee8003608029750038bc803008068450002a4801c1424f40098080071f00e5cc80460800d4f002bf88020080067905bf2880ee02a8ac007a04a248010c01f62000561da49c013208006490273b080c40800bfb01204880a408000290ae4008136409f14009e1ab028010c,
  0x80010d0105548026080149f03adf8801ed7da540070087507d0001a48012030fa8001408038e3001cd080220801093003bac803c5e4fdc00062d37f80006035d6c0036034290003c04a2c8002a4253c4003c17997c002a080d195000858801208000e303af5c800c0a27ad700000c80d408010b122247c825209e51af00001082bc0478f8002a08009f517b434805a081f0930004b08020267a10002e08011454c6b3c80d2096f9001861845cc00e61ad0e8001e08007db0047b480060a449d500001080880800049080008b1b468100200801ec70208c0803a088163500003c80de08030b90005d080300800ae7b0be9080500801bd9001270802a08008c3004474802a0aafd80028023298001ea7ea940008080224f00d954801208001c100dd18805e0800a8b017eec80740801675002d8c80700800c9d00939c811001c99c04540797f4016a1ffca8003c08006172758908010,
  0x55bb000a809b6e89000020800a08008f5002dfc8042105618001e0824a2d00024c801a0800d2d14ac2880600453080034032bb00032cbf7f4000c080006b13fc34801c0d6a3400c6080005304137080a4080457f0055488094080201100234080bc080002f08000617a96a900ae1657640226080035f008a608170083a9e500004082620801e89002fdc807e0814add000180803808006a13547d080305dccb0000a1f58dc0012080d0990027d8802608016092c72cc800c080013924106c80220299d0003808002d70350208058082fd59000150806e048c64007c0811c0f0001148026080128f08101080120d6e64001e080ca73000d10802808008330043e080ccaa464800ec0e9ad0013801b800007808098bf002990820a47bb640030080035508005d1007545003409e7cc002a0331200060100001308001a317eda1003233a66c01b00b45bc01980806aa3000334814a25ffa8000a,
  0x3326d000d4255848007e08022390043948016a72140004e08002e78a078c800c0497f4004e08018e5005cd080120800d2d07c17c80bac6934801140800ceb0847b08494147e78026e3154a4009c0d89b4004e08069bb004518803e080004908000ef033dc5001e08006df00e92080120802f75004c2480062752d0003a052194007a4fd60800580800f5b0092e8806e8502ec001608088030001b0800e034444008208000711831b0806e08006c524c1fc801e08004cd048d488006088b19f00005c80220800ad90135a88054080577d01902080aa080150b0020ec801c08016131024bc804a0852547000100802221d4c40020c04f5401803e0dac03c41ce7a4000208007c3002030806c5faab800106e1eb8008a0800f4f0032c4806208010a504952081441abb68006a0455c4017c08007790dc15480223098b800240809d97008340801805f4900050,
  0x8001a300a558803c080cd9f005090802208037ab000da480386d99ac006c08044f9012b8481002a528c001e110c28030e0801159000d3480e4080a469004bbc80460800a13008c5880a4aff330002804cf2000140800977047b18801209b8ac00040801b0501ca64804a16ce58002498ef10018608032b70024bc81f008005cf02b494804e0800fa70231788006722b8c001a4fb848000408026cb00342080080800fad0010d080120801085004b8c801e04afb0000a08005e70349a4809602445000a8080020b0112208032488e7c005e03abc00042080307100930c804a695f9802e208268c10003ac82460807f790010e8810608001191980b480140801b2300121c801c01e0cc005a0802c9304630880f6052d7c00142d2174000c12b204006408004430e0844801424c03400a20802fdb021158802a9b581c00065e58f8002208052ff001b9c8012,
  0x1c27ec00920801bd10767608028081c0c30000908026080061f006094802e080b3270003d880180e86f8006008005cf37654882be0802beb03c30c813e080077301488084e8080444b000ef0801c01f998000c252c60000608004c101368c8080080158f009d84802a080d5df00370080162f012400080800a1300a6cc801ec1d018004e57e87c00040850939000054801208001e7008ac080621f3f7c000c08e7740028080025701f11c808408115eb00035480140800ce5002b7c801201edc00078080074b005d70803c0810e49000c08801803e3a8004008009550b54e8821601acc403a408046270401d48022080854b003270800e08003f1032984804c08064a3002f04802a5458f8006608017d500a914802a080280d002f888062080817f00a18480a8265ebc00a2153bb0001618044401080811a79000e64800c09566400360801e6d002e508068100011b01dc2080880803635001e308014,
  0xa2fd8000e08022ed00128c808208099170012a8809e0803a13035ffc80227e5868008a04cd7c005a08001a30deed0847c0807a270039088034bfefb000120aea74003e026230000c08007cd980b18804008adf2d000018800e0800fe902a6bc80300804bb500067c8064086beab00003c804829e374001408029d7006044800a35bcc8006602cd3c00442aa82c00065d5ac8002e08da63f0000548038080005917d9dc807208218890002788064080002f08001cd0e71b1006808000ef02908081260806f2f00025c83403622a4003608002bd0094f8810a0801cc9040ef4826811385c00300801fbb05e88480ba08031990272d08080033af0001e0800529267c6480300827f2b00085c80520496500042024a5c000208fd680018080099b331778803a2de67c004808a8ac0018c1a9040002080157f0015e0801c0805219001998802c08055a9007e50806c08003fd03c758803a,
  0x800a9f08d8588128097958014a06dedc002a08025b10008c0801c081c71b0000a8802a080017b7c4214804428acfc00165460000078080035b382a70802008006530bc47080c677e624007608052ab000558817c0800737405b6080425b8a1c000408007db035b5c817cab3014000a33db18004a01c474001c0800a5733f9b4806634c110018e08018d900a76c819808083b90041bc81aa08002772066f0800a0801ae300258c806c08035e7010884801e0800125080017f013ba90048186558001205451c00ce08105bb000128802a1336ac00b41894e40118080043f11dc6c801e08001610dfa70803c080006b168f7880300801c2d00763880140a3ed41000010803408004eb0116e880fc080007f14001080c805260000dc0800c2500256880200804a45000308829e080097151a1dc801e05b650009212e38c00fc022d8c001001b78c0078080016108003d100b1b5008c527d04000a,
  0x8020e302eba8811c0803463010ca0800608020e7008a348030362014007855a80401f608007370062e880fe08002e3038fd4815a080c103000438826a0807685001314801e08db280024080010f08001910f0ed1004401d88800122bfbec000c097fff500001c800a16894800060800d1f00426c8074044b040006080a5a3005708800c080a37b007d608010105f00009c6add1800e0118f8800acabb8500176039e8401e6080132d06fba880727dacf4001e332af8003608d292500007481080815ad900045480c60801bc5055e108016080038b080048b010efd003e0804963035218801008001b10772688062080085301020480480572ec001c32c8bc00f60e2050017608062ad000cc4804c06306c00540800959052be4805408001399322ec80b608053db00b1b080221a8c140042080008908000d30619390092329bb40082031ce0000272bf5c00c404d78400ae,
  0x17112800183831880078b3b5e80018080c27d0001888072040c6c002e080070900a998807a724e44006416a01c0078080128f00102c800e0c4ca000b808019ab000bd08014080044f1cb57880547c6ea0004c080681100ca38802c2807900250080124702f790807808000e52478608086087d94b0000948082169230000e4fb9ac001c1a07840008080421f0052648046080003d077220803602b38c004e08014450270d880d40f4db0000c0a3468003c01a4e0003c02967800100802ed303a278804a080246704d974805a08017090181c0826808016af0397b081ce08008a50089dc825e08000490358c8808c0800d2b07e28081bc790a38000a081546d001494801a8e0fc0002a05e90c0016081e107000e40800c2d0dc80024549de00002cbb0fc004c08049450003548014080e1bb000f0480e808008bf002cc480020807aa50096388058,
  0x822085000748801008000bf708ee880122cbee400aa0801c99025d3080e80800a9903ee8080360807b55001e2480141b307c0082080083f019ab8800c080008904eb1080fc0800fb31fefd8806c080008308000d3148201008a06bde4001408003051535cc802a08f750004002dbd000bc09ebb800100804c7900ee68816408165b50000d081de01debc01a008008ef011adc80ca080003b18c9008116081844500047c81006789e400260d43a8006c05c7b0000a19cd64003e12faa00006080577d0003ec80160801bd10027d8804a080326f003e5c8024024b6c00760805bd5009a2080385e6f7000a6080079d0191f4801808012730377ac80544e2994030c1e5ae4000c0cf5940054055c5c00860e7f58005420d400001c0817b7f00250881ec08143c30003f083a2080132d32c9ac802a080110500565880084942180006744cec009008022670056748012,
  0xa172b8002c08e568d000010802e081b97d0000848036a6b5e800c008d9b73000078811c03211001301c9c50002008006d9030430802803e94000540801073024ac8800e0803e09000854806008015d7004334803c0800f7f018154801e08020b9004a78801001b37800020b2f94003017d3c4003ad7d990001808012970382e0804803b61000081693400012080b4950001f48034052e0c02ae01bda800069b7de4015cc62aec002e3ef77803fe080b21300ab2c80dc0bd114002c0803367004054806a080157d0306d8800e048fac009a08e50f900001880b6092b37700001480120837c5b0000588070253ed800020802b7b060dac801008000df05ad44801e0800bcf190d28801e080064100c084801a0800851123ad8801cb5ff500012080019901b4a48090080402b017d3c807404c75c006401e47400b417efbc000c0809445000bdc801a,
  0x8001af00e70c801264d68800320813f550000dc804008092a100032480369c676800320800b9302429c804c094adc000e080131900e980809a080134300144c80b072ac9c000c0f8f5c00d60633180030080771b0002e8800c2162d000080800c6d0078e080160802e1f00219c804408005db04939c80100282b400020801b9d000c08802a080004f086cfc80121c01b00052080205f00cccc80b43558e4000608164ad0003a880781cce4802280801aa70029b881260f40a4032621d22001fe338a4c006608001012fb3a8804c080006d067500800c0801b41037938801e080ec7b001cd48090081771100126c809e116e7000060246640048064fb4002208118db000ab080680ce3e0009cb79338001008000c7080022d03b9e9005c15dc10000a0293ac002008000df021454803a080008b502de88050082b2a700015883fc0800cc7005d1081de080055107eb948036,
  0x80116900894c81d6031e280034080010f02d8a0800808000d30172108096080063d00d394802408008e9154f84800c0818d6900017c8012032720008e0813adb0003fc800820e2a40016080245f0008e8801208063e900123c802c0808b0d0115548006080015d08001670a4081000c1cb6c8009608003d10800515009fc5009a0b356803bc01dbf000be5a2a6c0278080015d4d267c8076080040f0190c880720742bc001a081dad10019a0801e0c9acc00460800b11006798802008006fd081ae8800a080186700ca8c80120807169000960800e081c50b000124805e080606b00559880c0148908007208003cb8caa2c801e08004a3331fc88012053454008008064270035d480126c6c20003c5523b8005e0801c8d1035b4801e1d51d000024193d40028080337f0004a4800608052810293108030717db00096080096b011514801a080038b00ef30801c08c47e1000018801e1d6a5400b60801fe1007cf08652,
  0x4caa800a20f37c400360800287174ce880340803f7d00c5d08062078b14006608004a90efec0801e3b26e4003c5c0ef4010e08003350aae1081d482e72802520801ecb0014cc805208001255e8780808a0855240048082c51300006c80a408cad4500004480fa6616e00050080010f010f0080a2062444001204d4380016086f56f00003c80aa08137e10001188028080e5a3000bb8802076f028001012b32800540800061080007f2c10c1004e08002c59991d4804408005fb6cdda481c808048cd0279ec804204d968001e025bac00400229a40012044c88000608021f50065dc800c0327e4001808045a300708c801a0800871004ba08028104af00050084e33d000190809a8b88940378340eb4008a080654b012318808c08001cdae46608048080762d000df0829202c04c000e47c710003a20019c00440455740004063954006c,
  0x649fc0030ca7f24001c08044bd01e8c480500f9ecc007022509c0012080790700204081d606e284015a0821e750002a0808a0802f290520a4805c0801cf9086bcc803602d2480108080015100f4b8803c0ac22000780804451004bb0800a0805437017db4810e080179500150081dc0802a01000ab8814e08008c31113fc80b6b4a4c0002e080179b0682a4801278ad40000c08000bf03289880080d4e88000c0804ffd015b80800a08002e31bbd5480140802f45009efc802a087b1f3000170802a08519970000d4806a06e3e8003251a9640072089513b000080803c080064906041880460932dc006e039520022c08048310137b880f20818e630010248292080009704524081020802ae3012bac8006022d10002c0801693003c3880240b37d000040803653001bd880782264b8002c081dcb9000ac08046640f440002101ef0002e43edec000e0802e2d0028a880a8,
  0xe1618001208004a30abc9c8068a35bb40034614bec003c04413c001e20cb98002c0800f9505ea30800c13ce2800840800eb9009c70804220a1f400540806e890084ac80100800ad91e86dc8086084e9800064fb01c001863df24003a0800851af2648801e0804d9b00f654804e080059f014130800eaae8ac008408084af00336480120822b8900036880e408130cf001900803a0804db302ec44801e08012b30035d080d408073bd00c0f8806608095cf000acc801c02b9bc0068080085378478485a0a898d400d60259c80060138ca8001a14a6f40016d6e648006c0810dc5000690800c08001f301066880060d4c94000c0800eef054f24806e0806901009178803c0824faf000820809a0699540050082a7c10009f4800408003fd24db6c816e088a16300004880260808f1500097c80480b0efc000a080009708002e703e4d900740cffd0000a080118d3856bc8020,
  0x807b71002ef4803049cc24007241cf48001e03790400160800b65003090801213c1ac000c080163304184480181274f40024028d04004e0a5600001408009a9001c7880de083e71300004c800a0833cc10001f8805053951800641148a0003814f05001ea08d25db00003c8030055b84000c08018d1079914801e314e08002c0807ce5000f1081a80800469008a00800e0ff01c015602027803c40801c8b01eed08018b0f5800030080092f05a1e080360801bd10d61f4801a08002ab3dc4808036331e34004e08093f700ef988052535a9400722eab50012291afe400880b3e2c005a082475500055880425631b4000e08033f10396288058080019117416880560c49bd50000048070c83cdc003290aee800220da61c00387e0eb4008e08000a3015d08812008002a1045858862008efe8005408198710004d0801c,
  0x2496fc004208004b14f768880060800b990196a48020048bec004e9282e00030354100000a02160c00b6080072704ee80802808016450575d082a0080003dd26a50849e02492400180800709039e1c8036080074b00b5c880b41c81b0001a0806faf00020c80460747f000a40800e75001c58807e0d0c0c003606a840001e0800be100262480246d957c004c080029500b6dc8008057dcc003008016390ddc8480040802cdb003dbc8080080043f088a3c800c0800d0300178c800414e2240140617dec0004080478300d3148002080080f016000801e071884005a08007c30ab23080d003a350017065b5d000e40800265005f38812608004275adc0c8426542cb000284481a000600806113017520802c4ad1880004029c4000325c818400280222e400cc08020c50022148042844290001e083c097000234801a08012d103ad808042,
  0x800935002c58812208061ff0002fc80be080015b00a8a8801e0800a6300327c80183c042c00200800d550028b4803608005ab87fa90814408472a30000b880700c109800f0080035941d4f881040800ae508e8a08108084106f0002f08306081827b0000c4806008089630097dc80040d0bcc003c08003010487148018080a135000414800c0803fe905520c80742c45d4003a080d5490047a0801a9162c4000a08a90310000a881b6049be40026080043f0694608124080075100d4e8800808001b1012818802208b6aef00009c801408022910027d4806008009fd080c8c804004032c00260802635076f30802e0800cc70025d4818c10371c051c06194400124e9a80002008000c108002d704424100422279ec001e35cf80007e0800049080017b26773d00120800b1b0015a080660bca1c001208364d3000170807e02677c000ac83ee0003c083a37f000138802a080002f58b11480540800e170151748038080047f0062848058,
  0xc2b6a500000481f80c1cd8f00000483ca038d480002beca44001603fb580024080045501929080060802d6100c7bc80120800851004680802a034c2c006e08015490590f08028080044969450080380801e8f0007d08022080003d0b745c802608148d5000e0080dc09067cb000018805c155a70004c080058f019668800e0800b7b0019f4801c03da1c004205e26000840841033000258805c583ca000061bda9c0016080281f0da0e8809e12e614014a09f7153000008846e084ee401504967b4004608025b10009f08014a44bf800340800edb13c2c0800c20a6d800bc8112d0003a0808bd5000bac800208c9d800ac08031a900ada0801e08029870018cc804208016970784e0803608010f100285c803e08003476a7eb8800467e0f000e61efdcc0046264ac800ec01f480001008051970063608026080060d00448c8016045a38003c08001190df6b08054,
  0x149f50013602a1bc006008195a3000f6c803608018850cd4e8803808063e900030880be0550d400cc0839ccd00005482dc16bd2c001e080392f00528080261ed594000408005c900fa2c8032b88358004804c988003603e05c00180800ceb19b12480ba194f98004c080b45b00039080e030721000c008088ed009f1082022b84440012abda28002408068590004e08038023dd0008208002a11bd68c804a0818f49000f0880160803f5900065482d205565802800800265025c0880500425d8005a0803c17042f44800c02906c000408018350036b4806603f4f8002c3bb8d0001c0804be3003f788006020c64009208053e90045f8803c070d9000101db9b0004e0802ddf0024e48048044b7400e070deb40072080843b001b20820a080377500f85c800a080074520a558806c080026b6f6a20801e13d43c0020085e9401bc,
  0x119c680040080015d08006a100d7e9002a65ed7c0018144da40042083c60d000060813403d8f8000a07c47c002007175c005e0803701020208803c07e570001a0f3f04001c91bfb4002608005650056688082756444007a080001f08000a379ed01003001cca000540436b80042099f5c000c0800371052f7c802e4cad00006808106eb000c10825633c534027e023d58024a2dc27c001e080155f2f8248803606a7c4004a082a8b100006880660805a9d002c8c801222818800e403020000b255fac4002403c4d40026080103d006cb88012080568f0011e48046b06c88002c0800035063700809a0cc5f4002a4dd4380018054468001e08030230076bc800e0819289001df082161a79740034080dd87000aec80b002c1640040278f6400d8a7f1fc000e625eb0006c080fa07000e688024,
  0x35ed801960806b0f0005dc804e02757000600f2a90002c0802fb30008d88054080010f024230814a08005a700598c805808189c10002948026080129701444080640802911022008802cd79d200204084dae5000038800a32b5840048080002507e57c804e08000830f4db8805c080364f07cf6082100cae800240082c3fb000100804c080003d08000711324c9000201d47c000a08078ad003990800216747c0010080892d000564804e080025100e850806608ecd9500003c813a596bd00010083f9730002d0802023afd0006c0800b8d0e6438802208076c3002a3c80680608fc002e085160b0001f88018080299b01fdb88042375f6c000608ca78002a0a6940500000c800c080edbb00023480121a38c8002a08432df0004448036202788001408091db001c3080180b06c000e2081529500051c80d4080018510456481120804d29004110857e08048e500229c802a0b25e00024080093500cf888078,
  0x174ba4003c0b66a4007c127d04000c08a844300003c801208008690028e080060323640030080348b0084248042443190002a080062b0e00c48036080038b0072f081983764400002080398b0154cc800a080183b00bd4880243000003ae362080620c9d1c015404c6a4016808008db001ee4805a0801997015cf0803803f5800004467b68000e080094d1a141c800a08005650090488048080169f04c2a880123c5814005a08017090044a0800860b71002e208260c900016c827a730a5801e2080020b00e6d48018080089b4de9cc800c0802b1300751c80222c1f18005a2c96dc00082d4564001008265f900009c805408022db0035c4806e14de20003c08002f548ae3881b6080cb870009c4801e3e9cc0001608001bb0cad7c800c4e5b140024021e9400780800115080016f00d6ed0012114de0001e07a1b400240805b9700a464807e08000350a9ce080a4,
  0xa2120001e08013490020948014080154913f18c805e05220000140a408db000008802866ef88003c0c4f50001a0818a87001c848036080015d070970802e0800e1701b2c4802a08005150b22c0810e3b27c400440805d6d00049c801c03abfc00ea080017f01071080f602136c001a0800a930084b086a0080033d0103b080326930ac001c0802a5f06b1cc80420800c4118eaf0804e361bb4001481f50c000608001e7080037300bfc10060080020900cb00802e11cd6c002c09382c00040bc6dc00020801fff01a2c0802a0c50b4001e2851f0001e1945ac007008003978ece24802460f0cc003e0805117000c70800a080228700612c803204e238002a14adcc004e0263d800ac1c371000b077911000900801073005e708450c3d3d001bc0805633000298807808007ed004e58805a20fca4001061b18c0056080b281006e08801e,
  0x801a5101277480621cae300036080d3970004dc8042080565f0005008036a6522400c4080086903c2948002146528003c083835f000170802e0801b83020f348276080c6eb002cb8830218715400ac062cdc0176080003d03c100802808f4d2300003080260812f79000284800a08079f3004530804803c9c00008080120d003850805a4bd09c002e02e9e001380808f71000c30800808013af04c66080d824d0d000360801709067f6c80720805623001820806c03fe080034080033509372080a8920c70002c0803eef005c18803a0b388c0012080058104e660802a0801dd700e3348116666160007608008a50241748048080201101a43c80360800551148878805608008f50088cc800c0810c4f00031c804228ccd0014a01cb44056a0800e59004d38801801eb38000403cf30003e09574c00543dee84003608029a10025c0809c09abf800229949440012,
  0x5dc258003e118234004608000a31799108044373ef8001e02e5f4004e23e310004c0803c1f0005b8801a3e4fa40030080026b08002a5006d85006a6eb050008a0800a3901d4cc82720801d99001eb8818c08005cf4d7dc084e008003ad0107808048080253100241080780806053000e008028085a28300003080122d59340012081debd00007880260806b2701e7f4801610000431ccd70800808019db007fa080100816097000240800e18fcbc0046080065302fad880540a6a700042082af7700006c800c084e0170001a4802a080001d08000a7bb278100300f4920003c08084af0047b8800e16c2d4003a069468001e0800c5b00270c80500805aa1000e0c80820cbf8800562b5c4c0178080ff650016a481460801e3d00983081900824c370000f0825a06cd640006080157f001870806a08009c70352ec802c910f1c00d667ace800060ab5b0300000c8018082624500041480600800443513ad48054,
  0x80349d0492d880561756c404fe08047bf0460d080960f812c006408016330158dc805a02332800180800ab501cc68801e0805815000504802408006850032ac806804c2bc0016081208b00064880061a9154000201fa98003408af000078036ed0001e06eea4002420bfd4006c09fe7c00420828ea900051080781d9640002610b98c011a06f64000400c66c00060080016700eb808006080044f00f30c800c080007f04ca34800208019cf02abf8803a1cdb5c0032080036d3a7f8080b40800bc306ebd8809408008a5013bf08014090adf70000288064080229d000f00809e080a5a7003cf4837008003cb4f54a4819208001250d8cc080180813d5100243080260801e8f02351c801c08210f1000744814408135f500051c8006025698005006f928000a080076d0b1fe4802c0b7ebbf00000480720801b25002078801608052ab00155480140800053030e44800a080b7f50001e080b4,
  0x8001c015211fcd80054a32fb0005e08046a900957c807809be7df00000c802008000c5a40254800c0b5fdc003a080ba5500034880500866faf0000c8803c08000ad08000e301a8610046083ce4d0004ec800e258358004608000b3034ee4800602706000080b1370003408080ad000ac8801204a37c0050080045500c05c800a08003350cc3f080b4080c2d500040880b0d19d9801200806ddb0074f8833608b811b000044810e08034e106e840802894c1d0005408001370109688024317d0000a886f3100030080df09004fb0801e04c464003e084b8e70000e88046c241bc000c082064700008480422233500020083e7ad00011080760802417000a1480cc080139d00522c80380723bc000405069400e6025d18003c080035901193080240561f800960800d87106f1c8034082fdc7000234801208018c70020d08030086c25100009080420804ea1009c248140080035b1b64cc800a,
  0x2f79800520800557065d9c805408287a7000534803c080094f1962548068080065502468c8010439a4c000e0809e27008068804611cb5c000e19f0d000b40a75e1f00000881b6269e04005404a00c023808016752a54b4802a08000a30234f0804a03901400341674fc004ea7db280002080032b12ed64804e94eb180028080050902c5c881286e5a080300080fe690004b88046c6ccb400149a05bc0010085425f0000e480660810a4b000168805a8a3054001e8a40f8001e05661c00546009e40044080143b003bfc8024080597b001c94802839b04c0020d1179400967acee800300d989800600801e7100d8588004080025703201080064c5804001808013d908b8fc80660801003048be880200804561000ea88096080172300098c803c08000c701937c808208000ad01da008002081acb70001c48574025ecc005c08003a10120148190,
  0xa7f9e000185f4df0003c08047050008f880760800977003ccc80200bee0400f0080060717fb94806008011fb0021ac8058112f2c000e08001f75b1ea0800a08001cd0800377007d1d008408058f9023dcc80422e6f80001224ff9c043e6b23e001040801d7d0090e880880800059080023902a0a9003e0809883006cf480589c1a1c00260240d00016078b040014743fec001602d330001201a1e40008039d7c0064080ace100078c807e02a49801708ec3480016080560b00051c8008b5597400160802615019590800608004cd02ed4c803c0809cf1000a1480122f23c8000c2b9cb00030080005908001cd125851000e19dd44009608046b100248880c61ea7e400bec33de0018e691bc401000b5584005002f80400a6080009508001253013f9017011270801c6082d8e9000aa480d80a30a4000208002e309d508807208029030007b48036,
  0x91a87500001480480800b1b002c84804608003710504488012080303b004fec80860800a3d5c9848803c085667d00008080400800107080028301f501006808015050a711080101401f0007e080013d08685c801a0801777001ae08028021390001ec31af4000223bd90003440c03800186840a800202774c800123ab064002a08000d308003a1063b010040080120d007680809e0800095080009701f17503b2080d5b900012082760800493011964810e454878001a289bbc003608390550000888004038070000208010e70040948018080402b002b248048080002508069c801e046910002808007f70475e08020100002f4dda60806408005f3008658801aa9949c00180ef01400060a18a801780330d8000e08005cfaa3a94809a032478005a099f20700000c8074031f6c0064c26b7400380867c930000a48010080568900ec0482ba08018d1034cc0807278d9fc0046080011501ecf080f8,
  0x5cad4000360be2135000004807ebd2ca800163c909c001e08001e7060bd0802a3b018400b608608a700017080cc08001070164c8809c17242001da08006a302bcc4803c0804393002a7480100807a0500087c80060800011080008959bb19001e1f935c003e0800ed50238d08084081c73500056880d00f085800783e97d80006080118d00663c8032082e60f0002c880a20800a9f00588481f20804be5001c6081aa0809397001894804c080b6330093e4801e080269f02d438805409e5b00024180ee8005a08018df015c84801804bffc00420800b030f32a081da08011c300393c80aa080102116f4c8803c0806b39017ea0800a0805deb0007a480120806c55000978802606728c0030080f94100250c800a080489b001c3880604c6db8003c08000e3043b30802602bcac003c17c8b400520800223d61aa880364de0bc000e0802ea3006e80810252a044000a08004ff21a548820c22bef00006,
  0x24de00018080093542f330801a280cfc001e,
]

theorem S0 : RSFrame.seg 52065029000000 52065029997556 0x410400410510504114504154140155515555554411155554145144155145111145154015515145555554555555515555555555555551555554555555514545515545555115155155555155555555545555555554545555555555155555555555555555545555555555555455555115555555555555555555155555155555555555555555555555554555155155555515555555145555555555555555555515555555555555515555555555555145555555545555555555555555555505555555555555555555555555555555555555155555555555545555555555555555555555555555555555555555555555555555555555554555155555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065028991808 0x0 D0 8040 = true := by decide +kernel

theorem F : RSFrame.finOK 52065029000000 52065030000000 52065029997556 0x410400410510504114504154140155515555554411155554145144155145111145154015515145555554555555515555555555555551555554555555514545515545555115155155555155555555545555555554545555555555155555555555555555545555555555555455555115555555555555555555155555155555555555555555555555554555155155555515555555145555555555555555555515555555555555515555555555555145555555545555555555555555555505555555555555555555555555555555555555155555555555545555555555555555555555555555555555555555555555555555555555554555155555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065029 * 1000000 ≤ n → n < 52065030 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065029000000 52065028991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065029 <= b) (hhi : b < 52065030) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065029 52065030 RSData.cov b hb hlo hhi
