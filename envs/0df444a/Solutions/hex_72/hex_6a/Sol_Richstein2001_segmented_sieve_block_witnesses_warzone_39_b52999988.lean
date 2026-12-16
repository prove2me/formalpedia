-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999988
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:23:34.177056+00:00
-- url     : https://prove2.me/submissions/4d5a3a68-eaf3-4ea2-ae12-c2763d66a91f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999988. Every even n in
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
  0x3d57800181e3df8007408088610017e0804e9e29ac007835f24c000a080001d0800049ccff01006008022ed0351c080068d6c6c00080803d1900085480660801367000f9880040405f0001413f9a8004040e198002a0811ec033e0801ab9003148823a080073700f584803009378e100002c80120832b2d00032080640b1fa8001803d90800ae080dccf005bd4805a4069f8001e0834540020085dddf00006480b809bf42100000c802402745c0014030304004e08780070000e0809c0b70b8013e083044f0000bc801608012531d2b0080360babc40002080036d0a3070807602c304005408081190080648056036fd00004080022d08002f901942900300d6a880062080bf0b0006d4800608c33eb00005880460357e4001a0c9dd8005408b36dd00007080540806e9f001a78802823bdb8000c463f200012080013308002570d58c5006608040a90004b095dc,
  0x802a4f000e88803e08028490013dc819254ab88004e080035901608482769ecf2005320bae34000c080be8d00036c800e08013eb04df98804c08001eb00ee50803008000ef080027702613100122dee5c000e277ab0002e08016e509af7480727e8a90000ecfb44c00180801c8b000e2c807002beb4004e0e7f780002034c640058052bcc003c0c2c4c001a09a8980060080440b00492880d003d668002a7027ec002c0806631006f9480be080080f0163e080020800cb300193c8004081a5a50001ec80180801145001bb480381c761400b8a655c400480800c0b00f30c80320800985002e90836008054a90024d084840800071119fb8808c080006d063f10801c0808b91004638802c080cb53000260801608021f50571ec810a9de5e0003a081056b00048c800607836000080bba50001e080109304ddac80286f2e5c002a080055d003630801a080035f088bbc8022,
  0x82a8b001ac080308500185881141395b001ba01f02c027e080012501e5c0800a03219c000608001af00f360801a1493bc005a080392f0085e88016a43a24002608002a50060408054360c98000a08024c50015e480500e1c7c003c0e2f4c0006c02ba00034080009d01fcf88062082322500017c808e08001c923d858801208000b5018a74801e0801fe104003880540919f510000308074174508041208e3ec03aa14465000480807a15007720803a08000ef08a6248036c5c34000421ad894003e03f040005a0800cfb00214c810c080061101d39480183274ec00680804e2b00384480045581a4000808cb7c0028080002b12d11c803e08001b700cf50801008006550ed81080c248fefc004e08006bb007f30802808000350800071073c8100305f80e00020080169301036080960800337032b5480727394b0000601ec1c001804263400a6,
  0x1a56000469ec22c00ea0800a75001f80801208016e11037f48032146e780324421010013658c314005a1cdf10000e10867400220800115063450800c080006d6cda88809e05cfec008208004c70049f8800601eeac005408000f1016e9c80260802a6b04e098800c229dc002d008003fdce156080f06b6a40002a0809fa30002fc80060636a000b8020970001e0802897005ae480600800565003354800c12a44c002a0800511038ef8804e035b44006c08000fb02153480c212de1002620800ce30058bc82122e3688000a0804c7302db64803c116d3c00540800f67000e7c80140800acf0c3bfc80c002b0ac0012d47dd8005e0807f4b002784800608d10ad0000608072090f82b000054811408033fd003c9c81f41239a4005e417450004218f95400360800061083dc080020287cc000608006790527b0801e132f040022,
  0x8001d311533c8036080975d00077881da08003b900fddc80b803ab840032080c457000130804c08006b900db1880541d04300048ca3200002608059f3000284802e08009a94f66f880242969d0001a0c218c001c08052430003e4805008028f7000854814a080f86f0056308036080029302561c814a153a70002808027c5024de080020fb7f400220808a23001b1880320811ff90000f4802808f94c000c0801bd716658480a808039790508a4800c139aac003e7f4f3802e008002ab0b5938800c08002950249f080a2022af4003e08003a100cbf0803a88d8ec01e20805281004ca8814808095e9002cb8806208bb1f9000014803a080bcd100651080060800259080042d020b8d000e222e98002209f9e2500000c802027730c002e01df88010e08007e10227f4806802774c005e080147113bc60800e080050300920c801e2a4328008405f08001da0810bf5000d7c824a0800455009fa8802c,
  0x21650000a0c0aa4000e08002c5078400805407d9c8003408851e9000030806e080003d08000c503a54d00ee82f87802220809de70006e480680e177c0006292238000c080025f018b00806c0801ecb0752a8802203396c00442b0084007008357d900015c804208040bd00961880360263c403320525580120080a057002a88813603cfcc00501edf3c000408025bd0daa6c800c0800397265eb4801e180000b1ccf80803c3e9358005011cb48003c080ac2700cd10802eb5a43c00360309d800c8080024101d0c881b60800d3d60160480d008de24b00003c800cbddd1c004e080895700ff78802a0800aed008184807a09df3bd000010808a0858c400420802a83082a98800a57f7bc009c3a24a4001e1fd2b000425a01a40008097bac00c00dd1bc006408108c10006cc806c03a524015876213c04728082480032,
  0x36668c0036080300100233880280801a110043c881022af0e4005037ad34008450291c001208006b90a0d4881366914640048cd7f4c00aa0802e030742d880a89d5008002a0801871122d6480340800edb003ec4801e0800fb30052b0801a06ee24012a08320570000d8856a0800685121adc800e0e9af8002e61419c00140800883002a748012024cb0000c08183d9000ea880104a9a4800aa0b7df4000c080118101f30c804ed57c30005808006830e09a0802a080ee4f0001a4802008006a3007fc480d84b279400240802615001b8c80220825f91000270801417e228002407f2e00040080008b076e60805c0802ed3000668809a20e41c01400803d210027648076080036d1158a8802408016d910d0408092313a74003c080019132c84c819e0710d80208145cc8003809c312700000881b408004eb004b00804808001f3290910801a0d0dd40006,
  0x80238f133a3c80a60817357001308853c8f91a0002e2db0ac005a26d6f00026192784008e08f7a630000188050afc35800a60813895000a148030027474001e08013c300c3608032080038f037b4c802208005cf00568880080802e2d000c0880128ec684008e099408005c0821eab0005b0800a4fec6c00480800e1d00a764801208001fd01933880b4023c40001208000c508000e501a43d005402028c001e873c48001a0649240052080268f005ca080241991b8005c0a1ae0005427e558004008032c9001cf8803c05a54002461d892c058a08000f11579a0802a07579c003008320710006348118645edc000608000a30630f0805a08047870060b4800808564fb00004480a60811b130001208024318f78002408004b1b9d5708002063f2c000c0801d890016c4803c080220302f30c803a63ce5800020801c4b00088c8006080295d0031d88012,
  0x1a0b0004e0886ae50000948034022e24007e080012500d8908002080034701431481982b550c004606f63000bc09ea775000008803445ed9000264a701c000a0801021001d70801e4de71c00023f43f0008a0804739000a9c804c0bf4cc003c081217300143480789cb91c00560800c41365330800a08004c17d3a0c803608017a50893d081d0329d100264080036d010a68835e0800ed50040148030139e6c000c255c6c0026583748000c08001c1029710800a100003b0f0bdc800c01ca7c00aa08002f9b23370807e080491f00977c803c0847da900006480220810ad70009a8801208018d10595a4807e080368b02c418802c08004091d2ee0801c08004c7881328801e2390c4001408004a9059f74807208007450eb9a0802808006d302aab0803c03d278006e272e54011e8a2a0000780802185061cb0803c080067900421880e0038b4800ea0803dc900121c8090,
  0x124a34001a0386a8000408001df02afc0800e748b34001873e01c0042080099b07a6308016080224b091b5481d4083307d0003b4802a5b76880050080074b035f48815c080047f0d4d10804c0957d8004a02113c0096b435680024080011b013b708004091e54700001880c208011a7181d1480b203c1e001e008005f3003a2080320802231016f6c82dc0806d25000674800a0839100024025e4800142bd000009c0412780028080036d00448880ae3e6484010a80f398006420f04000ea0ba11400f208606070000c8800c08013930131b08028080078d00d4a0807432aa88011e0800251014afc81b20c92d800f413f770003c080008908000c501ba39000808d29800460808ad100120c80443b5d7400240800409066d9480ae0802cff00485080161da54c0078680844021008006ad0035c4831a0801a0300ef0080c008184450014808078,
  0x80637d00471880540ec390007e0800b29002044801c08004cf01eb34801a0801b7f17b738801e56b58c00040801a5103539480685c941c004e5538b8004809fce7f00000880ac08000f1035c1080a80599a00012036a74011a0800727003d98844408002ef0051c082e20477e40132080b91b0001388014080187f016af0801e080033504a2ac80060804c79013a98800408004197ed4a0800c080880300025880120803cf701e1bc801e05d558001a101d2c007808060f500195480300805b0100041c801e080026501d488800601dcec002e071880004ab1aa8400ae0801d7503f010813e080125300e68c82ce0808a790037f880240802a6b005f108026302c5c000608008691fbf68800c08008db077ec0804e0cd219500000480220804333004e60808a08073c1000a8c81220817cf3001a1884c608000950800185394d050008028c94004e5bcf10001e08034af01ab4c802e080102b001368800e0800853001ec48010,
  0x801d090009b481fa080065508006c5005081002208006d9048bf4801a06140800240800a130093408024080152500552882ca3a2ff4029a092270004608000df08bf74802030de2c009408085a300021c804e08002950413a080420802e0d02c91c801a08004450c488880580254e80018083d3670000a8802a01ed2c006e10ea4800820837b1f00020480e04ef6a4000c0805afb0003d4801c080061f73155c800c01a874006e080a729000550804608018b900e93480b608007450357b88088080327500952880680802f0b061b08802e0800133062784800c05d69c000e05997800c4080031d269b2080ea080c59500080480060f4380000208001fd0544f4811801c02c017c08001f3ae54dc83a00918fc003e08004c1080058f0039e90042cc5eb4004860cb7400120839f130002e08034802fc8008c080060d0211608058080006d11bb9080ae0801acf002d24807408053230118fc801017bc14001a,
  0x801d23001d08803604bd04016806c49c00101c05b4000802660c000a1e19f8002608c2077000014830a080394104399881740ea2400036082a70f00072c800e252c5800460b037c000e080089b007e50800c563dc80064132570008008003fb0240d0803a4601f40012081b29f001c6880380828f800c401bc6001884ffe5000167c998c0032080010d0800119445d0100f408048b9012d08806806596800480801597001b8881d408005ab00431080e2020d240158080064d0024348012080220f003cc8803a0801867000f0c803808005e70fa804803c08003d7065d8c804208004d5128978807c184c200018082cecd000150802a038b4400548a3c9c00420801105001950800815902000240800d010241788006080004706e4ec805a646b08000408004a95b31708060069c30004a0ce1e9b0000048046080c46f00033080aa0ab2540094,
  0x8001191746fc803037c644000c0800d2117ebfc80303f378c00a406c1f4009c09a756f00001c85c4308b040022080a28300018080842d63d8005008002f5010bf8802228ba74001a08009f502e9a080460800f2500774c80369302b8001e08046a901ce248042080020b0830b8802a0800565007fa48026037168000a12ebd40078080098f6c84b480201a7cd40024080169f00457c809011642c0028053d0c01e24d9948005a093f2c03580813d57002c4c844440e2ac002a08001517a70788036080011501c734802405bdf40044080035b00662c8048080a22f001ce48006441010001c386598003e0805ba300427c80160639300008080089f00c440804e0801069004184805201d100002a075a8c00020894ab9000038805e08363c500032480a40802a8b044efc804c09d200100000c803808009fd002644804e0804ffd01eb0080a84f4a700054,
  0x8044d70005b0801e0d18240012151190002808007cf8d8760807808001cf0800287007c51003008003cb00d6b081f407e65800543ca7c000ba21d9640022089f7d3000018803c0847dfd00015080420824ac3000a1480202d5d1c00dc08151610001bc8012080003510545080620800e2f00334c8028090d3ff000024800221824800300a9fa800060c6b983000004804e0802441007010802aacdbac004208031c3000668801c08014e302c94080f22d8a5c004008050d500381c83000800175013b0c80b0155344043202af3801324b0bd4000a04e0600018083ddef000090801a08006ad3edf5c802aa3bf38001c065610004803dc20000c01cd88000808070c3000ed88070080258d03f6a8803201a13400ba0801a7d000940801033ae600056080046302d49c8096080445302eec88064080ac1500bb80809e1000161040514820408078530001dc802e0800977001860801e,
  0x14fe5c0006085aabb000090808c08001b101fef880300802b4b008788801202f65c001c0801e250142748002bba1e8003a0802149000b9482b80800f434f797c810408003fd065474848608037a90439c0802a65a67c001c0804207007464806c080113940ead480020a9c2610000088042080067f0102748060b82c04003c08032750004fc8024026c1400160800943927bb880300800c0b01fba8806c0800305120630802aab6e0400200804e8b001dcc80700805dad0006848042cd6ab8003607ae5c0026080037301f9c0800c192ed8004c0e2ef0006c0bd1f80002abf824002a08012d10084e080820819fc900015c8170083c3fd0005b48058080606b010cbc802c081c6c700095c8052080bf0b0042f0801a0800d812afdb4806408000c71a520c801e080016f010d88827e0c230c004208171310000f8800408003fb003d50802c059618023808014a100fe8882708a5a78001e08658cf0000e4806e,
  0x801c9900cf848078080fd0d00023480060800fd13a27988024080010103a230801e08007730030b4805412a80c003c13ce9c000c0e52cc000c080023b2d23ac808008391310003d48018906ca4000a08880cd00006080080d4fb0000a03ec1c002a212a1800240800161014be0800e4f747400780810439001214801e080b98300018880120854a7f00002c80160829c23000108803609aeb400ae08003970498c0800817741000223aa33400089443cc02bc209cdc05a8098a94006c0db82c008e5249a000260f63bc004208157d3000110805e081ba1500060c800205767000521b6b1c0012083828100025880141f28e00022080ddf50001ec804e080146b08f940800c7b88c8000e0800abd02f8ac804c12963c000815860c0070080664100027c80860617f8001693ec34001e0814dcb000690802c29d928014e,
  0xbe453800140800233172b4080220ad364000808000d3282b7480880805c0f000abc8020af198c0046338970009008017090a71908026780f04008208007db10ce608050be778001020801b7f056c0c80280830bd50001a4801808006fd00299480260803b9f04b9508078080023b1ae9c0807608598f900021c8078080141b002f94808c080279d0026d4848008000b302abe48016080004f08001b10b1a21005a081c8f5001d7c800608009253c1860803c0803b03002aa880126adb2c001808001c108003f1028d4d00420800f254fc0b080661521240012074820003e02c36c00180800c770b6b3c80780360d400040804d2f007b3c801e080006d066fc0803615f15c01040bedb33000004803a08000650e6b688026086f92900002c804c08014b1067be4808c67658c009c0800a850934cc82461fc4d805fa0bca5d1000004806a646f5000240804d4101a988802415c0c0000e311a1c003c6a29ec001c,
  0x4519c022cd2e5d4004e080060d307020801403698800300287f80030080a90700045880780a62ec1000008801053b63800240e196000b6080042d06b77c8060084ef91000044800c08011d1000e2480ca08010390aef488012081c4fb00021c813a080050b006e90824408002b30107b880a80f28f8004807fc680062825ebc006c08026f50674bc80f00801c55000974805e08020e30023708090124f5001042459f800240800161177fe083460807ca300077480240800fd3017e14802c080002908003e509aad500426552b0001008019fd1c8ed0801e0800cb500fbac805608086f50050c880280b8c68025acaada4002e115ea8001e2562e4003808065b900ecd480060423b000e8080008906bc40806208014cb0135c4801c02b224016a08000a7080010102657101f852ff00034808008270193f0804c080091d0025088062080f425000b8c800a132300000696c18c0006,
  0x1b030005c192c080028054ca800320804f9100702480160800c8309dc08803609694cb00000c80543eeee400240810c67001cbc800608057a9017670801808001fd00d80080e60800f17000fc48090087f9d30000a4800a08000a301a100809c080928d0005e880722d0b34007a0804b65000790801e14cf54003a04ee4000b6da5864007e0805a0d002af8818a02d02400060800cfb0035e8802a0808c7b00b2a4825a08030a3002110821604553c0186080129700a6d8800402cdf00006191d84004a08054fd002410801e080ad5f0003dc8016080f8b3005778805042dca800041e57c000540f2958002417289000b69d0c9c0012080103f001e408016080011901476c8020080305b07fdec80584506b40266688d48004008002d701810880d8080042d004848804408073e50020e08016080079d027c9c809e0828c8b0004288028329b3802400800cf100a36880aa,
  0x80ba65000334805803828c003657e7780006095e58100000c80e008002b35832ec8028149784001e04b06000a808002a108002ab01ce31004e047c1c00380368ec0088425f7c0026084ebe90000f880040800a67001da0805c07b208036cd0ff70007611f25c01bc081a65f000c24807472385c001608013d9090d0880e4080007f01e8d08066081390d0005dc8108031be4000e0801bef003488804603ae5400560871ab300002080d819dc50000c08025bd009f58805a0412cc00780835b370001ac8076086c1c700007880020800427013804801608000c11f02d8808c01bf4000942a5c2800141a5f30005208001cd025a64803008016f900f62480120800fef000e88807a04f75c00520baf30000606dbb4005a08005e701ae50808640f60c00b40800f6700169c80c4a3b7a4030208001d3450650840e89d57400060800b570018e8804c,
  0x424c8000e57a81c005408007d300845c801027411c000e08000a7080013725ee99002e06a05c00680c2ce15000004807008030cb000a8c805c119cec02220800d0f0ad7d0811803aa40009c08001751e268882ca0800239080038f02ef7500f6080425b000b8881f2bedc1c002a08052190003f0801a73e3940048b1f0d4003a08051cb0061f8806e5431fc00120801b830630c8805e08002a10b063480120800e8f0025f8801808055270007388044080122b001580802a9ac4cc0006080204d04f6a0801e022a7400ac08003555bff748174080230313c23c805608014bd00fcf8800a027f24000808040b7004ebc803c08a966300001c802e0800223065a008068080538700caf0801008028bb02b4708008080011b02bf00803c024d480082d0e03c02b40800a39002714818c080026ba419c482460800d3d039fe8809c0800107014fc0800a0e45dc00420e686800620802527008234803c0558a4006c,
  0x80a765000bdc8044080010f03dbbc80160803173001e90803008002938807708026080335b0438ec80100805e1b002afc801e0922ccf000048804a06a3640046080006bd4ba28805c08295f1000230801e08001c90c6f34807208251ff0000d0803a14eddc003e0800959005ce0803a08010f1085b0c80261163e0014a08121b70001048106080063d9a2d80801a0801b5500448c847a02a56800b20800133031ee482a8970c1c002e08026cb04f848800604e1140026216e30001c08003e57652288018130e180012326a840026080263f001ce8800a01f2fc000808004b102a57480040b352c00b0080dcdf00010c802208afb89000018801e0801c2d066cfc803c080576d001b54801e04ccf8000c0800c7720f34080600801afb003480802a0803f9100078c80b6d358c000460801e3d055c8c80061a35380062026d8c0054080011508001e7019a85006a0801c090040f8801411e4c000e80d7550003c,
  0x19ccac00340b0514006e083c58f00007080b408098f90013188058080057700a638802a080035f0399fc801a08004d5008e3080546150c80006135614002245c22800ba08004b10099fc80a2080006d0f87c08096081f59d00075c861e7622b8001852a0e8000208299950003f480280800295033dd4801232313000500800151217330807e15166c0066491768004608016451acafc801e091c800030080031d1c5d20800226da0400960db970001eafc1d4001e082577d000c08801237b13c005408000bf014bb48052080c707006fd880740800b1100172080221917cc0030080007f031b54806e0802ac5026e6081d81246b004140800ceb0073f882c0080085102f948801608076b5014a9c8050080e8e500235480302b1d7c008a080024b24d268800c7226900028081048d002ca0803c08018e50142988024080074f00b2e0805608035e700a73c8018080091d0122ec8040,
  0x80047f039538801e08162350002d4806011132c00120800dbd355538804208020ab0a609c80b8080045d3635dc827803190c000c0801c330201c4804208b3341000098809004be98008a080143b073b2c803003004c00160e57b800360806cc700026480b0915e740016080307104eff0801208005ad0d10c480963d78e000202ea6600046081533b00180c80d408010931736d480be0800cb30f7a70809e149eb400160801bd700c1f881020543cc014a0628b0002408000bf080024b0658c900380844bc300005880304374880016080012505f1fc807808091ed00a31481087a2f8c045001f224000808013ff000ba4805e08018b3009300801a1b2fec001208029a700b308802408006f7097420802408018370060b880340800125245d90803e341a4403000801ec101b344802a08001f30bee20804605729400083f05b40024042fec0034cd6d4c001e36f5880002,
  0x800bfb04804080040800a3d09d84880fc0800cfb1cd640806808000ef08001f300fdd1002e080069d1b879c80420805deb0002d080322c296400340813ddd0015b4802a0800841004410800e2c7fdc003c3c6a1c006008213af000ed481e4081736b00104480b67a69f803d2080793900031c801e0e0d3800220801843141534802a080024b019e30804e03b63400020591d0002e084a675000294802a806be0003208038dd008414805a036148008808098b10055f880140756b0002e050f0400d806a7ac00c8225a9c00280d6704003e02a63800240800509190ca0805470b748019c03c2400018080df67002af0802a0323ac01560800b5101e9f0827c0636d8005c080006508000d32088210040bb1d6000e40803d190021d8806c1287c001680802905004290806217a0dc00a208010690066f88040080137b00f9488026080f865001da4800c080d7bd0029fc801e,
  0x8004a9b87bbc801e08059b1000870804a0800e9b00577c800615757000180801fff010340802808002cf1977f0800e080cf9d005354802e0800761002e9880e401f8900008080063d145be0801e080003d0458e4802ac4a8700570081b155000170805e03d254002a390c600050022600001c5b16580002082f11f00008c80220800a85004680803608002a51781648024080025f01f8cc801a080009d15ede880040800f59336330802c082494300008880e20809ded0077f4806e569a580004080058f03a5f0805c0b3b7801420806ffd001164801a91e3e0001e08009850af2f480ac08008ad00b1e4809608077b3000d20808c0800af300eb28825008021c103493880441b12a00004200c58003c2bfce0000e66c62c001e0823a1d000c38802e082d01f000114807e080011b010950801e08037ab0006548018cc41ac00f0080296500d20c804408017c9000e8c8148080049d5e53e4800808030e5004cac801e,
  0x4ca530002a080e4d30013c482bc01a34c00a20697e0001a08002e73d33b4807c080001715437480062a0ee800667831740068327e3c002e08049e50200d0800201dbf40046081374700042080a20b31fc000e0d184000241929e8013e0863689000184832a080118100a058802e089829f000084802a3ac758001808000e308002650ffd09006c080107902c67080ba080013900d104800602037000740800cf10773088004022c8000140803a2b04ff18801c0809a0006697790400421f4eb0006c08006fb003438800e21d754002403c7cc001e080065541eaf8814a26028401a808007db0028748272084a2a50001f08130080cf9b000210802a02d5ac003c08439ab0002ac800608025e10056b8800c080025f1f5e4080a203ce6400083d30ac001208003a1080044f006fb9005e0805a0d001254801a4e969800342a94b000e60552f402ec,
  0x8092570004e88004080dd6f0007b08098088ae3b00002080180841d5300007080601016f00064081a8b70000a8805408000ad0207c080060800b8900507c80a401d53c00b804d0ac0254081178b0003c480d604dd480056020a4c00240872ec0010080269b042f54805408000950190a480501f95ec00ba0803acd0007a880642c781000c274b4fc00d80801cc902ab848102278f38012c02c98000106adca0001863def00020080f583000b908018080010f00d940804635a51c0024038d9c001808000fb0370d48036056d90008413873802a8336968030c2be760007225abcc004007f14c004808b53090000b4802a436e18003c02136000d40b0ad4d000008801c08010a50bd6c0801e1d193c0030ad0d5400300800ab5037bb4801808066b5000444802a08022a30024c080060800577008214803e022d780024,
  0x80025108002a100cb29003c08000bf0cb10080020802327002594800402d05400f008073570031d4819e667428044c086d8e5000040802a02bfac000ab23608000206afac000a080003b08000470ff9c1001208008a5001eb4806e01d740001c1a6bc800600255d8002605f59c003008427370000dc80360802185006890802804692000f0080d8cd000a8080180800d81001a708038411ee0023a0f2fcc00ea0800b2d00fe48800ab4d26c00142f59ac0024036314001034713c0066293b98006022c2d80086080c51b00550c802e08020e7016500800c08016ed07dc58809002eb480062023614000c08ee8ad00001c802808000c7080022301f53d03481bd94400620800f0d5a8788802808000ad080058f0347b90048080370700f138801a0be334012c0801a2d0063c481362b3b3002a0106230003e0805e2d0051bc805a08003731057008036028f7c001e,
  0x45eac009808007270a4504804e62ed0004240800287010608811c080016f04258080b808209cf000270803e0817deb00015480367fe2f8001e0800f250205dc80100d1b8c00200818ca1001994802e0803a630091b0801e07fca4007208009d9166d7082287c944000260ffc34002e0860593000228812e080399502aa6c8106080014b012c90800242056c004687cd2000445310e8001c080004f08000b50bd7e1016a08000b57a63ec806008008f52db02480a2080122b01ae7883c01e6ce800406e2188000608009a9006edc80022ee5380046080026b0d6b2480380805bd5014cd48042410f98000408000d308841080b40800a2106d06880660398dc00780299dc0054082204f00027c802c08045d9001834801008026c9001a9480c2c575c8001ecd0ff4003c9069d401140829d8b00016c80b208001eb637b78821e08009d9004c2480400806113001fd4805408000ad080025f14d7a50006,
  0x1a4570003c0802c0f075678800c0807ce5003c6080960833eab00045c804a03b020002a074edc001e08014d5005410805e080023b01143c800808005150145048042080050301a200801640f77c00200807a0f0001dc805827bd0c000c08026cb00e99480c6080010766f6c081220800e590090ec803a08000bf49c458801808008bd00cf7880987aa7b8001cb0eb30006c080a8c100052883320806f1f00434c814e080227f0a4fe88056080052f16f424801e080027700f110801804e400002a5eec44000a0804b6d00b778804e08850c00502060bc000a08004a32087e880f8086db070001b881a408000470789b080580800e35002460802a08007c3012da4804a080a2070009e8806a080094302100c80360800139cc3168802cb4d4e000060bfc2c004e08039410014688184593c10001e080152b00279c804e080008b0af1e8801e962e5c00360800a8101d07080060836bdd0000cc8048023ab401a4,
  0x2b7280032081d8f900026c801608a708004e0383c400780802fab021f0c803007e96c003c0801025001bcc803e0800cc7002468803a08000590b0124808c0800e09001e748084dc6f04012a080022da0cbf08066086405d00003c800c033f84002608b4e1d0000a080368c24ec005a843ac0001c0238c800660814fab000c0c801a7563b80316428b8c001805771400382b244c00907c657c001e0802bf901462080940888111000048821e6a9a74005e08021dd00204080243c469800a4d13ed000340800e7d0189488014080546d00faa080b4527ee801a20a6fec002008248f500053c8198084cd5f0000348022028ec000aa080068303fefc802808c2045000084802a040ab800440275c0001608002ab01bf0c80240e4ffc0048080076d3df92c80622316f800485b19f80012082ba0500067c80c008016f7280d6c800a,
  0x800713006e4080420800503004ecc8020080010108001072af635002abbdcd8002803e1180012080121f0624e4802031fb3400780afccc023a0801c2d06619082800806d2b00a8f080ba080008306e73c810e02370000d80819f0004208057d302448c802a080c9df005da88044089ad0000cb09bd8009c04b1600034080313902acd8800805bfe8009608015910b4c3480ac080e76700030c805a080ec2100159080b608038d501267c803408000bf080011b0d0cbd00240807f1500d6ec800c068ab4000208007090130b880360809d1500025c803c080082159053c801608000a7815cb8802a2c135400803914e4022808037f7002ffc81c2080f7e7001780802408522a700003884380803d7900d1f88028080857b0005e880680813b8b0007e8801cb7e2b00018080094d05e440808a264cb4001e080004308000b3046c51008c1190c800fc0800397014a20807208e424001806ed1400a00801e4f04f98c8012,
  0x575c900022080448f000f24801a0803bb901ef68806408005db7a52908032080122b3730f483be9315900372045edc004e08373a9000150801208003f1004efc80180804bf1001e84801a081f4c90001b880128bf0f40016079ab8006c08003fb0559e082aeb4f77c002eb73a6800080800449074678800c080008305b400800a165684006201cf780066165f1c001e08006bb0029e080220800c25004b0c809208035d50008988112080387d00d8fc800e0801d6300111880341000017a877d08008080006704de0080060801e710067b48040080018501bbf480360801df5000828804e1532f4055412755c005a0803a1500ab508030377cf00078085bb9d00004080100800053644fa0800606ba9c001e0800ae70d273880441875d00010080025f07173080480f01e0005c0a5cc4900000880100746b8006e080380b004954802e083b01b000150803c076e18003208005d103722c803a,
  0x93a34700003082ee92442c001a102aa000ba082c13b00021480e40836f6d00034481601846d4001808027b90073a48024083304300015c802414f94c0014086984003c4219f4003c025bac0018080099b004f8480120a53add000008803a2ce5fc006c177cfc00b06fe13400100e50ec0048b25ce40084080363b00045c804e0fa51802e448f6d001b408be5890000a881a6020c9c006412a05c002a222f6000020c925400420813e910002f8800a167394001409a0fa5000014800a08000c72207b880200800a49003c8880480800281080031d03af8900400800a63042e5881b2080abc1000284805a0801b8301516080660803f0d00c35c807809719c001eb527d800280800ce51c00f880500e199800100802e19000ca8804a080021d025c1c802e081070b0035e8800e08032f900218c80c60804f750316408006083a217000644801608001f7009ee8802c,
  0x8a0af0019808168bb001fc083700889e0002608168d10002bc80340860ceb00014481820f3c9800360817a8b000af4804208041ef00078880de0472fc000a0803e05003c7880260801c4f000a2480ac0807ef7001af4802a1c1f70000c0834f130003d880d8033888001808085a5001008803c0801d23002b808126080c22f000fcc80d8080040f0f231c803c0248dc000608001256d3800802c0800a130234288072b701b4002a0800dc902f210826a805abc02c20802353011e0880060ee85400960801675001fe08068080006d102d70801c2b1a48000808013f9004588800408032b7000840803208007dbbda594805a0807e71001598801e08002a1005f748010080486b014f64809008022670d590c805608004ff0ed080802846f5f00078034440009808019db004eb0815c0801c810876b880900f41f80088080341b0009d8805a080014b029f7c80ae0800fef2dfc1880302108880032080031d00d0e48172,
  0x80504500354c8032080004f080017f6905c1005208018370c426c80060e0b500018451ce000861fb9340066355408004008096d3000378800661209c011602c95002b808015b500f3e08022114684009c0a6683100000c801408161710005548006239c90005a119dec010e0800029090a6080340396d8008c1e3a60026e05220c001a096cd0002808094970016808048080023987369080bc089ceed00002880340dd430000801d6000012104da4002a047d88007208057e5005864802e080009d08001a30201490120080408700199881560800f95386ae480900807f3300504c83120cebf8006801b988006c08005b32d7cf08048081dd61000160804008071950029a0809026d2400038080c55f003e90801e080220f003874800c080d40f0002bc801e0800ce5023140813e080047f06635c80520801fa50023a0804e026e5c00420800a9700e70080560808a770097548072,
  0x7cf0340264567e5c040e08008cb004df081200331d00058080006103ada0801e08474400720d0b00002a08003290f0f2480560800dff374600801c58afb80050080127900cde8802e27891c00080811c0300235c8046203fd0007e42846c00060381d8002438df6000660801d1b00eb4480121472100048080005908007510355e100067cc08c0056177248001c08019970b049080aa0802627001eac80160809b350092108026080033508f68c806c064c1c0034080103935d0b48020080999500bd048046080380b0024d881dc0800a6f032aa0808e080ee19001ac4801e08017d5000d3882e203780c001808002a101bffc84e00837c01000054803808058f100740c80282d6ef4000e05f038002e0813ae3001aac801a037388003c04cb500006080025103bccc80160cb4d800261ea2bc00b415fd4c000c08002cf4aa4f4804e080e4010009b08016,
  0x80069d0faedc804086ee240032080038b1769f880069fb2c400340802f83000924800208018df01cb80803001dba002c40e8f18001e08004ff02e7ec802a1e21e800661644ec0016080090500cc308018080930b0002a08006080cdf10019d4801826ba7c00d208000a302310080960252b400e0150904006a3516c0009282612c04d4080088305c13480280594fc001e694f38004e08013bb32882480180800419018bac803808046f900787c8016080000b95808080b412c7f8003018b71800140804f910122b08040b7fe700092101bf4005e0498f000660803383018a5c801408001d3080025704ac9d0010080994900aa64808408090430007a480500808f2d0004fc80b2092130002c3753280042a4557400d6080319f0042a880084fa458004604eedc00324bcef8005808002e35728f8803e0862ff900004c807e08007bb0305608036,
  0x83911f0001f880480800241011aa8800e04f0dc00180536a400a60520b000e00802ecd009b9080660803ab70003d48052035ee00012084d0c50000b4802ca54c8400225cc52000a202961c00542820cc006e01c568016215257c02c8048f6c010246440002a8080e1bb0073708006c9d3040012d043800028112f50006e080062f00b4a480a2044690004e12e7a4001c080010101fc5c800c080a9370061ec80ba08423fd0003f0803608007ed006204801a249df0002e080035f22c1c4801a080745d000280800408003fb0800757004ae900a40846f430001d080100807bc70011108030080115f00ced080f6080fe9b0000fc80ce2b3a780006049c6400040801517000b1c805a042060002c08108cd00137880dc6078f0000208008e900634c814e0820af500021083f099bbb00032c950fc003408037010110ac8054af3f8c0140,
  0x8012310a7a308048081ada30008a0803e1a3d8c0012986bc0000a66333c003201f0d80148096ca803b40802d49000ab0804a0801b9d0047e481c0080099bbdb85c8020080150b003704800c0802cad001454803a01ca1000981bdac0005aa796fc00280800b290519cc80620ca808001208016b51a7f34801c2008a4038a3ad2c80050082c99900008880544cfdc00004023d780056080025708002a50276ad000a3ddd48000e0835e5500016c801e223de0001009210000428812bc0012080013391d118800208149b1002b9480b40800d79076eac8024080035f02c2cc802a1baf7000f06d5c1000dc0d0de801ce0264fc012815278c00220800fb52d74e884521261b4002a080cac30001708096080134f001ebc80523027c0002c105f08006403daa0002408107b7000e58806c15fd8000084eb510001c,
  0x7cca400140cb87c003008bac2900003481503d315c00c408ef44026c99b63c017408021e90c60a4801001b0fc000c04572c005a0814321000ac880900800dbd001a888006080135700aadc80cc026b5c001a406c3001684e82c00162520fdc00420804aef011fa880701651f8000610bec40024080de7700024c8012039d200006082490b00006c802024d394000a08000470800139086c4100800808609005840805ab50d0c0070080006702a33c80f80bf0b4004808013930022c4805e080d5910044d083809e3090004e08019db0ba15480046b073c002a02383800b0043c88007c0800301073620806e080033701a9cc800a0809e510013508018d51080003808011a51ed2d0807c065ef8000206a1e4008a196c000022050c4c021008000e59886a4803c67e15c0008080022300a274804203f3100010,
  0x219498002c0801655018be0804c08001151c6848803003ad28001440c340000c1fc5c8001c0802e03000bd0805a035b140156080089f00d650801a08001cf03109c802a080092bab21c88006080035901c42c802808029e3028d4c8056080017f0112008012c95614006c0801f7b001cac8004080c23f00150c806e080166f2db2a08022080006b080008902c10d00840c30b4002c03843400dc4c017c000e08000fb7c1018802a12ad5402be0ee97804a2080315d01bb0481be0808209004e0880120207dc00a04458fc004e31d2380020080fd9f000b08801008005bf101ec8802a0818659001644800e0802597000bc8802e08068030016bc8054cccf3c002608030a30349d8801601ca64001accdaa8007c051c6000182ed610000c366e8800e602155c0040081c6a30000e4800608013eb0186008030080012501c920800c16e10800b4493c20001e,
  0xaba957000008809c139840005e292f14003208036cd01ace0803c080349707ae588076080112d01f83c8084094a49d00002480860fb72801f07b0c48002c02ced00252080202701355c842602498000b8135630005c08395cf000118800a082bed30003fc8030b875bc002a08016eb0a695080a4085c18f000128801008006d3212208801e0805243010a7c802a035658001e08004b10205a480020800bcf002398807c12e8e0000c1126c8000c632670002604c66c0022080020b00af208038108b50022008000c10bc9708006082a983000924800ca836840008cc950c002808161e7000294818e22643000340802af10b830884e05d63d8000e0802fdb00f0f480a04aa0cc0032080a3e100018880821b7bcc004208031a900372080662b479c0014218b6c00040d93d40050080006d03feb480220816223002700801a08000490800199053cd5000a,
  0x8013bb001d74800c08003a90207d480061a2fb8000a0805e9f02070c801a0801609002230807e0c943c000c26ce0c0010081231f0001d480f036d7f4000e08011f53f2de0800c081832f000148806c0800805054af08076080a3550010a480260807b5f00069880242f77f00054080949f0005488006083ab3100040480120802fd1000f588006167b94002e092ce9900003080320803611010b5c803a0800727006a3880146a3db00034080029502f898828804096800060bc1b4066005bf2c0026080625f000620800c08180e5000a78802a08217bb0000948010080035b00ff9c804808eda6100003c8002080013d11dd00802a0f3964002201ab680032080739f00090480880813e9b0002f480ec13d5e4003a45a1b8001a080010f094fc4803c1d8964007e080cf5f0091008018709b700024080017b012d1880048f41800080080094d0077808010080f1750002a08042367adc0032,
  0x80036d0694bc80380801ff300170c8016080f731004f0880140806d3f003e60800c203a98004c080235902e3b080780800373041a00804428751800040800f2502d15080022230cc002409a601d00001480ae0805507000788829203a11c012e080cbb9000518807c080c047003bd080060810817002d6c80381b05e40568051654001a090dd000487207c000100d81e0001a08001b713279c80180c68b5d0000048006080068300293080a60800029728e2c8036054af800360978cdf00000c8006086b80002c6df468000a0854c1f0000fc80060967680012152e740030080024b009f9c80360859a550001f8815e08002cf0185b48042092ab8006403bb50005c0241d80060080518f00515880280800617aad5b886a80800cf700496880d84f66c8000608000e3054f848092096933f0000288012023bdc0028035b8c008608eda7f0000688046081610b00069c8008,
  0x803bd10193d481022841d8007a0800c910213a480e8694b8401340800301270754805e741cc0000808000974643f08058599e8000446de7a80064026cd00002076ad4004804230400d2163f5801ea38d6cc006e14a0e8000c43d4d000ea080416b00ebac802e0804eaf03f000801e080e33900042c806e1968f80076080043f0271d48078024da4000c0801e4f01059c80fe06fe0801180803b5f04d11881ce08002519d49dc800c2f58cc001a5393e0000408000b522c21880e4100d10006e024a04000c01e664000c080015b6c3b248006080091d352118804008001c9080050b01bc79002c54a1e0013636b30402b20896a4300003081aa08005990048248008080cb59001f34808a08002f900584880360b8a157000004806c080017f01f85c80e808006491edc7480ea080085309b130825408007d3057b7880d808037f7022a38806422cd100036,
  0x8004cf6a9f8480ca0803c5b002520800e08006bb352a2c805a13219000220296dc00300800fd300326481c4080010d4b48dc801e487f48002408036590095e08018413bf0001c08001df05395880140800493079db080900801069008e1085da919944007e080011b080019900f2410018085710009850cae0004208ab74900006480540805b4b000af480460809215000f48805408001150800463024481000c0dff9800361878cc003608000e30344108002234a9c0078817b94008e853f8000740801b9d00d7f8802804507801b2667acc003a0766b0001e0800af324d86c800202a470000a080069d002a24806c13c3ec012c9d52c400fe32137002ca0809da900f09481241b3ec40018080143303e28c812c07014c001a080009708001370a9679007c080051b9280e08008080161b0088d080c6047eb40036357d28004c0279c000f011b7a0005a,
  0x2974f0001e0804219005bfc80a62faa68024e080215b0028948640a19de4000c080309106bcc4800208015d7106970803a080673101629c8018080553901595480620800fb3001988800a04809c001e032298000c1f34a0001e3c2934004468c24c004e08005bf002f80805408006a3084f9880540801aa70032b08022080a59d001224801e0811ca7000930800608001c108002f90298bd001a085578d000250802408008830213b8800c80add0002e08006cd01ab8c80564c54d80058082da090001c8804e02f79c02e80808dc500555c85dc1ff50c000e11439800240326f00006d99e64002847ddbc002a082b60f000120802008023ef070a208100080018d08001f7083d61002a080253d0056dc80f802132c0030080a2d10013ac801e080065306c100800c4bbd380030a658a8000a082ecd3000984800e054658002a0b678c00040801ce10012e48036080af6d00c270806e,
  0x80882100b4d8805aaac5a400480801a171f872c802a039660004e0805b4900a35c8036080d93900022880360800abd002d0c807e0800eed206790808605ba8c000609af58000a41de3400720e38e000204958e000700801f4905f70080080800347285550815602df5c01de080258d0019c882420317e4001610000ef04387880300e4468003e0210ac00b4080006b08000c77bea95000a0809a1b00258080180800bb7006d5080063fddc4009008027a700411c805415f564001e080015b06594080480892d230000f08030072390002030881002da0800527011c4c805402d5c400082fb0f40024a5bd44002e0800c831e8d0080140e411800100e7c4800440803f0d0003b08060080039700c9b080ae08024790265c4819008000893cdbb48002080006d08002690549710016080279b00861c808408014e331569c8018086641500006c8002b99df8000a08009fd01d1b48002,
  0x800329034714805e080259d05844080140800655003e38803408009a30ae1b080500a6d90001e0813c5d000e5480549021c40046080026508007610085e1002a080019104743c8098a59b54001608bb35700009081ac080055100344881966a3e9c05b4080025101297c8016080224b0013388014061b70004e03f65c0016a5a1b80032047554000c0808153008774802e17f9100056080254b000f7c8024072344005208112690002288024bb5930000608005b31385f48006035688000c100002908000fb091b01006c0452b80050096e9ef000028806605e6f4003a081f25b0006188036080a7950098c4802ca5276400a62af52800060802cb700164480180801003005d5480ec080d2f10036c480ae042fe800d00800059080024b040d8900022ec45c00c68865280282080097102d4dc814a05ce00003a084449b0000848044080129701113480ac0808d37001164807e0800acf00b670803c,
  0x8001df42d44c801a03c2080018025868005a080090724f064805a4bc980004e0800b1100500c804c0802db3001c2c802a07ff08000e080065b21f704805a0567b8003c080002f08001b104e8f103764c32cc001e08012b902abe8805008002591fdb28801e080024100c3dc8244080060d00ba54823420d24c009008010510978b4801a0800fd1002908801208004cd0373c4808a08032b7018a10801c08005cf007308801408027b30054d0816271e9ac002806fdbc00b005870c000a0800301010968800c080007f4eac5080121bf3fc002c0804be500064c80a65df5280254567bc0001c0f5748005a080006d2c271c80300813b6b0007bc84044fc8bc018608142430020608064881298001806514800120800c2539b8a480120e7060004206b55c0026096bb5d000010801cd8a7e80098080130d0d94d8801c24a9500012463f8c00c0080084100ef4c8008,
  0x836a0d00054c800e08006651b0830803a080039707ce0c812c08000bf08000df52047d0008080660700023c804079ee94001a081e63d000100802205b2540008080036d0145b480cc082344d0000d480240a41dc003008f594002a081c3ed001d38801608005514670f48138080db1d0048fc81340332bc0208083f3401dc08017b3002d44801e0808d9b0006b0802808002d71a1540806808001f70213b08042baafdc00060803eef00e4e0806008070f900abe08084dcc44800580208c8000e24900400b20806d25007cf880440a942000460766ec001e0805e39011c88804a2dc1b400be0800abd05140880ea080438b005c4c855442a84402080814c2d0005c4801a08019ed044248800a080345700bc9480200800e09001f5480660ea9080016080079f4e33e4809608027d100075080b001f450001608057a100a38c805a05e2f00024080143301dd48802a17235c002a08056d5001b60802a,
  0x80944b000b7881e40800fd13a09508048081b3e90005a080080226d0001e1e12bc003c379e640078080064d03a744802a589fa80072401e64000a0b6fa0017008002cf10048081207b05c0003a05ff340072082e967000738803008000bf080044f041a7900500801e9503aef8801803a448002e444a440188081f421000074802a0273c8000a0802fdd02325c8012782c4001ce080183b00249c8120494964001e0805a7f00b2c8800808006c501af18803001de2800240801efd000970804202416c00ea080017f01ac3880640804879003870801e0eccf4004e080760300e1a8808c08011c3351160801e081513300037c803a0803db504a3d08140287b70010201acec047401b424019e0885fe1000058800a3c9d5c002a08512bd0002a080060b681400a80800a57001aac809609c0a77000018801a08006831204ac80300800445027b2c805225bf6001da,
  0x9e02800200899f4f000068802e080102500f4748026080316106c53080f417ba2800020c2cec0046030a380026080100f00243480b451b74400300802a970a693c80be0801ce1041b6880660803805000414800c027f84001e0812b87003af88024080034700a6e080a8110550001808009a901fb60838008018350557e082200782a0023604442c00240801607000f2c8030081bdf10003f480062107c0003605e624003408003d708b2b4801e08002e701b1b080080c65e0005808007d3212190801e660b34005c08019c7053054800a080cb050003d881320800c6d006e9480e62b1968000a1000013b22b4c80ce245fd800100840cf3000348802a0f612c00260b81c8002a0806caf0018f4802e376e1801b0260c280012228144004a080023900dd0083dc08004432ed268812608019ed14cc7c802c0810c690003748010034bcc00da08151270000d0800c,
  0xcc3788003a0801ff3002214803e080022301f5b8807208043af003c448012080b7550016a0803006e14000f085ade0005a09806f7000014800a180000733c5e88002095bcc001608000b30676f880f6088cd400c00800d69007a6480260800a63097db0801e053a5c0012251bd0001e0883cbf00002c803603f74800ee0803023023424809825dee4008408008c312179c802e080538301cdb88014082fe3f000050809a08000610800199241c5d00780800b8900180c80740f75bc004829c54c009408016e50d0674831a4580d804560c3434000a0800dcd113d18804e0818ce3001ddc8006080037108aff08018080323500c1808044080024b0dc98880124748cc00de0800853063e98800408002bd02f4f08078080006108000ad1045e1000e034a14002813410c0036026cb80002092b207000034807e0336080004574140001808055970115b08054080217301000880120800dfd0167c48066,
  0x8001a310654c8090080c8ef0008b480160803f670603d8801e06cd2c00200800239080032b01ab7d003a84ae1800b608004fd089c6c80100a3ddc003807e19c01aa1dde1800720800bcb0fbd4482ca0800125052be08028096766f0000308068080610f0079008016084d719000084803c01de44000e080810d006c40801608035e70323ac800e082dc8005808073e7000738801e08018eb0cbf4c806c08189d700030c803e0327280024039e5001c825a7a0013cbb9518015202d5e4001608b9d8b000078804e081ac5d00053480f62ac210010e33648c000e515b48000a02502c00840805a5b00a35c800e08209dd0002e080420c5ef400e4080136d0010dc80360ff7b8000a0801f9901848c8024a7b53c002008601070000648082080326f03e23880fc090f30058808005bf5046c0801a0800869003f1c80060807faf000500802a083d655000044802808013f939b1b48062,
  0x80686900032c80340801d8904949480c8080017f04962484080943fc00780809e5300079c81361a50500030080002f08002f5189cf1001208019cf0e3afc803808004ff02f1f480189ed9ec000c08005570062d4801605503800420324e4001ea3159800180804d5100a278800c4d32e000140800f430012b88054080394101de108016080004708000593f177d004e02a6d803fc08021350054f0807a02a10c001208000ad0557c880480800191198e0880640401a003980806d73002b7081860800be14dbf84803403123c0020153854000a0431580006080025101d13c80180800185012144803674e08000380308300030080871d011bd0800c08002f90a2ed88018080020b00bed8804207e6f400d0087c4dd000024802a03b91000da086d3db00004c816008337550000fc81221776e803280800035080015d87fdf900061d324400143a02f4002807c5cc001a08206470000708186,
  0x814237003ca880ae45f5f4001a57d358005401b740008802127000420800fe900542480085176dc001e091225300002080160808e630023dc804e09da28001e7b522c000e08075890020c0803c02e8f800e401c700001e08002e707a1d4804608006d90afcf880b40719d0001e0806d2b000d5c80980800c910061ac80340e6304001805ce740006080022d025d40801a2c6e9c003401c4340174080007f0ffffc81e60800977005cd0820c08006170117f8801808024cb0011788150034ef8009a0802ecd0005f4805abd8e2000147c4ba8000408099bf00d0b080920238640024080172700b5e48090082053900022480180801993189be480665fb64800b8280a88005a0a62b2900000c8038080c42d001d8480ae080159100f428808e08012df000d5c800c0802f11004c8c80249aed14002a36931800b60804ee900c5fc804608007095a0cf0839e,
  0x239e4001608002510f8ef8809608006470945848012085326700019880422beffc0038037eec001c0e47d4001e08016452467e0807a080189b035494811a08243bb0000b8808aa6cebc002a0c3890000a08046d5000d448032051848001c080055700ae60800c0807dcb0005b8807a0800053124ab4802201b4b00072c59afc00303576cc002c0e97ec002e070a58015609c759300000c813e0548d002704073700116081213f000cdc811e0800329007c98807a02cac400120be79000067d7e3c013608031ff0308e8802cbedf8000228474040062b8274800820e32ec017c08001751b416c8004172a1c00120346500026101fbc006c080089b1023ac803c60bc44000a1253a0002008193df00082081381a729004c20823f8d00017c805208090530003a8811a080059300c99c808cd9022c0082,
  0x100edc00e408683f900012480a27be46803d60800191032394806c0800061187b6c8002088a293000040801608004c700a19480061f25e800c208066d1009f048058080004308000d30cf265042608000c708003f1015fd90030080026900b7d880060800ffd015114803c49be04000e08014b7000ce88028839ef80002090565b00001c809c2137fc003cc089740066080521300a6a88010032bf80032dca02c01800801387001e0481ba08001d301d7c0809e0800b03006a3c81e608001b1044d388004082819b0008d080620d4ef4000406b46c001e5fc68800240801381005fa0806608035dd00059480440256fc001e0801b9d0171b080580800bb700f660800e838db40048080266500af0c80d8920e3c000408595c0060080283f00ede480a408008a5001bec80644beacc0074080090700b234804e08001a30094588022080006b06a1f480125c508002b46e366802d608002410232dc8294,
  0x8005cb02a9c080f0be4220006008001cd7e702080a408095570007b8804c314340007a096dcc00523a34b8009c1d745000c83864e0006cb38f7800220e5a64000c057804008c2454a402980802b69005214803208173e3000200804c0807a93004758802c08010bb001ed0802408052db000338804c3842d0003c082eb6b00007880440803d0d0004d080060805cf9010984804608725630001388062081a6930001b4803408083a7008544800e0800841003b9081ce09968fd000014813808002f500c69482c24614c000060b7b7c002608018c701ffa8801c35a750006c0809a130012a8804201a19c008a0814545001d40808008890dd0001408030081929b0003e08190080064702b74080f603fd7400f008baf4700006c804208471770000f0808c3813280030080302901f238806408000b329b590801a080091d0268348042080010f1445d880369c76b400100809c970001a4808c,
  0x80159701d680809a083271f00015c8056099f1ab000020809a04c2b40038080245f12685480065a7210000c088106b000148801c0804ffd006720809e04e9dc036c0242b400ea26159803de751e5c007013ebc4005a08000f108002a507c039001408008cb049340800a096a140026080094f5106208046080285d00075c805c04beec004008006a10021b4800608011814c6cb0802c0ff2c800040806bff0191d08024088398001a09350eb000014803608140090008f8801008028030656588210082e0d90000d881442d090000060a6b3ff00000c80742dd21c00e20f778800326845d4000c0800fd1002c2c801e080142f0119f080120b0edc00960801241370dc0800408009ad002dd880560aafb400e49b8504027002eed400420d7c2000180991f230000108070080028d0079b0807808655b7000120802408123dd000708805a080e70500021c8002080006d5dfd608250,
  0x127ddc0020080e0d50004c4801c08a880b00009c801408113650022dc807086c8ec004e08b530005c0800fd9025238802224ecac002c884cd4000a01fc380024080083301aca080240804c0700d188801e08898c0036080ddfb0002708030274f500006093829300000c802008001b700a9c480760b46780036081ccb1000144800608011690158a0801a036304001c61ab74000608014e3002ec88020087116d000028800407ed2000440802a1300b938809408007ed0492f083fc080b041000258848808003290a8f9880181f5728003a4b4284000c109dc4001e6f4d100036084e6d70000e4805405e41c001407d9a4004e5e0d0800708a6ca800329a117400464bee68002a08004b1090c84804a08042050005e080540800061080006d02c3c9000a173a3c00260854ea50000c880360800ae7004264802857819c000e0805347000ec08060,
  0xdf4e0000608004cd24cf44804c08055fd00cb348002081f58001c08006b90047408030080008306bd6080380809c9d0019708006020e7c0016083941f00004880b40668d0001208008bfcc7824801e08003fd011fd0802604c7440108080058100289c876c055dc4000c080517100075c800e086cdf700008880480802f4d0131c8803c0800e95002080813608005ad171ccc800e08001f70383788028036288001e244c74009c08009f5006dec800c08000b301527c800c0800b6f03e4b480080832b4002a08000fb0abbe0807808006070028308004020358001a7587a400043584f4001808007b5001d34803817d26c040c02129400540868f3f0000548014080549d0008ec803c080f47f0014d4807e0811557000a9080225d437403b6347e40009c01e248000a08003c700e6c4802408000e308003cb0112ed002a0b2fc8008c080010d09a340801c2d2c88000e1133b40040,
  0x5d8600028080bff3004c50803e080006102ca948012084af570000d0805a0f6a4c001e0541c0000c080070901bab8802e0a39bc004e071b50000e08343f90000ac803c7aacbc000a08086a500c13882360801bd7001654824008014b70843f4826808012b513a0c480089fcf3400101c2e7c0012080047f035fb8806c069d20002008c303d0000208070020e80004e08004c7990cfc80140800935b596c480b460c5e400108da4f400180808bff00101480060726180024084ef550003f080b4080f0e9000e5880440202400148080003b0791d08008cb9b600004798ac8001409a9d00078080017f1a4700804208005ad008464846608001a3080074500a2f1009603003c002408008c309fbdc80140803c6501354c82320fb190007e084e82900005480200819a6f00247c8120021ab4000c1c4224008408232c90002cc8058033054000e9de5d80054,
  0x82936300066480460a5fc0012c055e78005c1b7b5000b808460330000c0803004c92000320800139148c54807e08350000b41005280156081b5bd0001cc822e4faf5001aa0844c3300014c8040080179f116a3c802008022e100957481081a7754013c0846ecd0000b48066080082129203880120800185080020902dfb5004807d0c4001401e9dc008e08004cf03249080300b6730003e0805fb3004bec807e06f658001e08128a1002b3480a008114dd00012c80260814ced000530801609f894001427167c0004dd35d400b408000b308001370f7aad00a844934c004208006850074288188080962f000e38811803b4480054123210040e080421f01cbcc807408003f101809480248b332400220dde80005431bb2800ec0801b3708b000806a7c68b400e008b51c0004081bc5f00008480a2080067981c0608008555d10003a08001c10551f4803e,
  0xb7ee8000e3b14ac006a3ae0480084080047f036420802c046da800b40805a7f000520800405df78001a08036ad00121c800608152a1002738806c08001616b4880808e09a614003c0812e2f00218480862744e0001c080274d000b28802605a17c00120808ff9000818801863a6b8002a0fd13c003003af3c00580802527051e648014081a5a5001fcc80280837fc900021c801e08016af0a0410801408017d50028288028080010702e518808a0800b0328bad4804808534eb00030c81d60b51f800300384f8005208026c303710480aa080005908000670334f1046008013d90bcbb0803208008210c655c800402c07c002c2ec2d4000c08029d701b4f4806c06f21400100834b650000848072080085100646880200d7d980016084f3f100006c801e0353d0011a0376d400320800c25002ca8803c174ce0005e080087100252c801401a4ec005408067cd000bfc8024,
  0x8001b701bf90803008003df00543080061db82400d408000ad09761c804662df900072767f9400120801cf31822688008454fe80022080047f032364801414cc1400280443c4001802d36c00501b151c00040804b77005bbc8084080611b003294808006779c008a10d1c8008e0718d40014082cecd00005c80c00803f3d003cac807e26ebe803fc08531cd000230830008014e7036f50807c0801105006498803801f718004c498750001e08022a3000bdc8008925dbc00162a30d80042080e84f00288c80a20800f170635d080302b9350002a72533400ba0801b651bc0188024473e8000180800463088c50807408001bb3930b880109d3ed8000e063dac00b20800dcd00aff8801e08000257b59c4806008020c3004374804a083f16d000088804e29032400dc1f3704006e3d8f88004e249c8c017208065710002888618,
  0xda73000a803f2a0002001a5a000c608003590648ac805e102558006c8b4dc000840800f95164028802415045000540831180126564dbc001a0724a80010080485b0011588002080512502657c804c239a84007808899cf000054806801b5ec0016ce47200030081ec5f000240800808026650d2af08090038b90004e08001eb008d94800c20faec000408000e307ab2c80720802ecd0041d0801e3e679c012e04a3c800c6a9fabc00e2072468000e02cc9c002e0802f11024b10802a06de0c004a0800dfd02756880820247bc00060800cf700ac08803c08000ef18c720802a0800dc900350480e60800709096e0082220801073004f1c83d66cd9500068c472400042090c2c0054080310301361c802208009a30546308108241ec0003008003b3003de08018080008908004b104b5d1008619b5140054b5b5740016,
  0x8001b10c7fc8806021e92800180806ff700022880081eaf7800e808074b70054a88014080521b000ad08052080b495001ee48062080a28b0007888190061368010408000ef01be2080d008000890800821021fc10180081cd9b0009c08014a4c0c8007e0801343006acc804e67a78000400bdf00000208000c708001750336a5005e37f5c0002008006d30a28008022b38d34004e6fd62000d80800a81135c30812809a460001c8421180020080582700cb08802403f02003480cbe30038408af50d000028805208013690182dc801e076c98003c080283f02e5f08006087f6c005408000c50800137019ac5006e3bd2e0001e06e0fc00100d095c001e080047f003618800e08503ab0000a4800a4d26f8002a080421900768c80f6080078d002148800e08033070016ac8042080aa71001ce880460800397108aec8008421bdc0004080792500338480660b7cd800080851e930000e88064,
  0x80080505307c80aa0542c80064080006708001df038d9100b44241580062080045508005d100400500524e576000060802a5500137480505f3944001e04c388000c3b3420001008007550bc040807402211800300846d59000218812008405ad0002f883de08001fd00aa14839006092c000a0394f8003c080840500045080480878a0d0000c08024066288003e0868d97000074801cc012b4002a080027708002d7006931000208000f108001670169c5006c893e84001608001f3155058800606f144000caeb46c001208005ad007260800c08004c705f65880a8231d38000850184800403e06b8001e0800c5f00df2c812e080363101975080360f8fcc00cc8ba354017ab4e85801bc0800edb191a20820eca1b74003e0800c8342cde88010343218001a0800529002cd4806408125150013bc8072082a4850007c880e603acc40108080351700106481842df47400de,
  0x2bb904000a08096d1001b4880240800fef000ea080141cc6e8003a08001378aaecc80120807a4b00d3e081b00800185012f00806c080f115000528802c080260f01ac50800609ae24100001480901d7b0c009a25bdb00056080029308004d500640d01fe088965d0000b8812008033fd00068880240ab44001f009a860003607e9cc009612a698002034631800300dbb68001602a864009008004c7080069d00357d00420800cc700afc88020080037305d9c8801c08002e303be20802a080cd9700024c81347cf45c000a044250001e080281f0a503c8138080132d004f8c804208000f101c560804a106edc007e07b2b0017405fd98000a08006c50a3494827e038738000c080701f001540803a0802c2f0b0cc481860269400354080016107f788805008089110001b8806608035d5016f7c8012080146f38d3f8802209f2ac00080801bd900e8dc8010080a37b00045c800e30a5c80016,
  0xe8a900004d41fd80050080008908001850325b9024a08085d30014c48006080107b2c07a8808c025f70005e080cdbb005b4482d6128ef8008a081598f000894802008012fd006974807e02a5f80306080219503632c802e08000171005908048080059351ada08062080116912b7f480d2080003520fc3880044817d00062bfcfb400060802f27008fe080100800347314d00803c0803ad50378a880503e0ba8000a0810f33001ac4804e91b558008c080011b080044f03c621001c0307c8001e080013708001b70e4a5d001408000ef015f2c80c6083fb9300003880fa081f9510002ac8056027b0800360bd854d000004809001b3bc001208000e50800293013df9072a09e991d00000c800e08006830071c88046080055d00633c803208c615700003880a008016f700325880320800af101be5c802e1dd588001a7ff63400d0080585b0023c48072080175d013590803c058ed80062085c31700024480280800acf00909c802c09a64c0018,
  0x8c6a8b0000188042019e6c001a01d4700004080284900a4e8801808000e3080016f032809006608013f9017a8480087928b4001611355000080804429006d40805483675800e4d1e1b0014408003970083a8804c0800bfb011df08138083b603000540807e08084cd00078c800e080940900afa8803cd73b70001615f654003208018d90048e0802808029650140108006080a18d00030c80180a8a65d00000c806c04e4ec003203d5e801b40813e01000570810a0832f390002a4842c08003cb03d24c802408398b3000434805e080064d060c008030080373f004ce081e8685130001008001fd2f0910818e028e14004e253e88000c0efae0002a08001152b978c800a0225180024080475104cb3080180800139058500801208001d300c5dc801208070ed000708802a06cb940030030a5c00180443dc00545825ac00140802bbd005a3480b44222fc002e0ee8c00068,
  0x1cf40037c08004a90034f88018080157f003078803208095e3007eec80d6080008308001bb02008901b808b8d2f00005881ce1db49c00180800851001d84801c032bec006c08dbf4900003c80c208002934ef8d8811418e2f0000a086ad0f0000b4804a4444a800600800eed0089f880a808049e10105e880641ad2100084191dd8001208005c907a19c802446a40c000825d56c0264081d305000e8c808823f2bc00320804325004330801c08d3177000048802408003e514f490803608000b3022914820c082abc00f60828eef0003e0818c08012b90078f880900defc8013008012fd04d7a8802a080c4c006008023e3016f44804420291c000408001c1c68cdc80061f14a8003ed8b77400220fac98004409bf30003408071510089b880e00800c070062c8801608db1c0066080028100b5b0805c0800e8704e5c880940801cb7015ab080da0805b6700175c84e6080013300bad08004,
  0x107bb0008a0800fb308067c801a0805ad30039b880c6089730d000034802408009ad22a93c815a080019108001b700dda100120800eb902f03480e6045cd0019808268330008c0802257873c012c037d1c012808045af00ab2c80f01db76c00821dce50000c080041b006138801a32ddb4004003230400d20ec580000206376401b4080378d0291e48054114e0400e00e5d84000403dc74001e080279d000df8800802fa58005801b8b80006080a03900879c8042080443b000f78800e0ba2d370000048012081230b003cf883e40839ba10002f0839008001e708003c700f731008a0800b5d002c0c8052069e880048191ad8008008002b30088b880f40a8cc0001212ee44005051271c001c080246700ab548014080139d002d8c8058080030100f8048036080042d5cd18080060800e7d4aaf3c80248d000c00140801cb50030ec806c080061f002eac803a022d5800bc,
  0x803b2101c974802c02f9d4001e22f0d0006a36a6ec0060080006508002c5162a75006e3d72000040080007f0800257116281001e08080ff004b0c80860a49180066086b2a90000dc83a608002a1006ba0804a080b111002554804608002e334b900801a08007270cb8ac82760801e8f0067a080128ff51c003c08001cd4e4cb48016080684b01435880420800515063c54801e080023901b55880089cec380018cf85e8006c0800e6b00d84080460806997000f3c803602ecc800060805293011e2c80444bc02c017444aa8400a20a53097000008802e292a94006608119ed000d20800c09f5b80012080c7f9003444802a0803143000ed0804204f3d4009c08117310000fc8060080259d06ce94801e08011a50f57a881347f86b0018008005fb88439082bc08031c3049398806c0801aff03e7608054080020b0213d88018081267f00022880b00e561800420806b0f005564801e378c280096a9ec140046,
  0x80c827009900807e08baf4003c11fc94001e08000df13ee70802c0ae374b00000880249b7bf000cc0800c77255c5880240a04300028033780004a02cb04000a0813fb7000408801a05d96400a002bd940060196914000c038664008c04bdcc00760f53e800f8080285d005f98800c08007cf01bf8080160800a97015ce48038080047f2050648028080217301512c805656d50800040803ed70047a0802c080d187000278804e0800773604dfc804e08052bb003950801e01f1d4008e080010119e94880840912b6500003081042c5e88012006a10800cc0804f8101807084de08014bd02e914808c080e9e7000104807808011a10240f4808e08003b92038b0802435a58800149ddec000167cead40008104ffc00a60812a63000df8803c080358d0072c08014023b580010775128001404d210007601e72c0270080018500c3fc80c0,
  0x8035ef000994806003c40c0006082fb8d0000508022080831b0001bc80120810be5002748806002c05800180801c33001998802a08009a90d8c9c80300800df301ade4801214c940001e0800a21013ac48002033a0000a602031c00fc03942c002a0815ed10002e8802ada9acc003c0803e0500141c80a40801a93001aec81c60800e590cd00881344e9ee002ec080033722d1a8813a022814002e080089f10eaf88006b1405c005a0800125080038f060169001a4a045c000a080016f0d5cf0800c0802ab900e1d88020080044f0185988006327f1c0034080038b0077ac8024bb3eb4000e04bb80009c0a7588001e4076d40130084f1ab0001d480260f38e00066080a5d300091c803a035ca00548099a647000010802e36b124000608001bb00b208805403f780003808065a5021910800a080136900186c805a08006cd29752880441465c0008a0801edd001cfc8256,
  0x25a700018080144d0108008092080332b003344802808021f5001ddc802c0ece940066080015d805a988040080009503046880420800185100af481700805f9900ea2c825e05286800880800dbd00c828801e08781c900003c808a586ab8026c0800511015010800a0803d6f000ccc8002d8cae8009a0800b232628e48038841bec00be080003508001f709157900f06baaf800de08000c167362c8050c39ae40052084a37d00004880060800445112524800e0801607000b5080580800c9d60de6080140802e0d003748800c0805633003760800a080076d07ff2c800e1e42d00022080008b04737c80660800acf0035a0803c1b6e88001a080078b01ea3c807008026050046a4803c26472c00240946141000024809607399800ba08010b100240c806804340c018c0822df50008448090aaecfc03cc540f4c005e0804735002d188024042630003e08016af021ac4815c080016f35f0fc81f214aef8001e,
  0x80015dae0330800e1154d4001045f36c00300811b2d0000e4807e25fed8006808030bf000548807208028f701fa84808e080082100b4a8815c08017632161b0820a58b084047a0802cef013308802c0801d2302d7f0804e7656340046080166f02077880080803f3b0011f8806ca210a0004608011a5000f8480020800d13032050802a0800f31002e64800a08029e9030858802a0815d1b000594802c0d13540150080244302decc800a08123bf0002b88008080359b007b88800a8acd7400440ce464003608003776e2910801e0892dc500001c80b40686fc02e0021c3c04d60801e170011e080ae1ea48400061a5b880004c4c710002a199cec003808002817d5b2c801e08002f90159508046aa616c0062080321d0010608040085af9500006080300b43c0001808040f901b330801208001f72185bc800c0800511076644804a032bc0001e337784002a0800d210758508040,
  0x84c07b0000f0800c080035b00646880140800ec3002410804c080227501357880de48b3f400620803419029278847e08011d701238480383f22dc001008000bfc3db2480144a266c00180802e03000ea481b4476ea4008a080040f2b915880200802c3903be4881200812f71000188810e080181300721c809a080018d08001fd09adb9007e080013701323c805c03b3e4002a08008050126208048086570000a1127ac00180975b4005c080013d080023303f67500280800923040e0c801e2f55a8007208006b903459c81acd2601c03960db6a001ce08035c3001664803a080001f080010f353a910018076920001a0800185194dbc800a08000c71623a8804e0804ffd0007d4800c080033502dc6c804e0808a0b0001c8800e1f9114003a08001a504e1388084080035900963080021af2f4006008022b70193fc801810f99400040800d21013584800c080004f083a5480267ee8d000040801087242d48804408000830664408028,
  0x80065500b0c480a204b69000680808759001a00806405743807a40800305645c3080500dddb0003a080065b10335c807208188090001f880bc08001bb05348080120801763000a2480047baf14004203e7f0006813bd000042028ebc004008e3440014080123700172c806014adb40040080017f04eec4800806e7940016b8cf98003804ca08001608000df080015d0160bd0080080e183000ae4802e0800611046ce0805a080040f6473f4803868d79c0072d1051800420801271032dac8054080161b002ffc803c080477101aa74825808078950015ec84a40ba9bc000a08082090035b8801a0ca1431000004804808032c9000d0c808206e820006852f6f000dc08011630543d881be0805c4d00ccec80ac080070905202c80140813b4900034480161e0f30001e0800e5902a5ac801eafbca8001808001192ac43880ae109b0c00c00808f9f0006fc800e0842300070,
  0x918d4000a080031d078a5080361019ac0030080085103fc8480240a2d5c007408094c3002434801e0800b9b03638880a601fe3c002608005b3395780802e080a7590002f4806e01ead8007e0827eef0001048058080032b00a92c801a08026d50b19c88006080055d0067ac8016080074f0052b0807a19ab34002e0320a0001414b88800360801073033574800a080059500742880144ca39000940811225001ae883d2080475d00765c82d208002a100632080844988480006081434500049c8036a50e20005808030fb004350803c080059900790880800800755003ef88004037cb0006c09514800240800827010350800e0800a8100ff048082080232900171080200815c41002a70803a080091d72288c8044080103f09c3c4803c080023b0475048030404c8400180813ab700094480de080ae4900517080403800003959e708048080044f078960801808008a50055b0806808041f30063e0802818e190001e,
  0x802d9d000834802a0800aa9c13ec080600802ea3001080803c0972a800360800dd30b3034803e080031d163de0803634998400c408001fd018b04804e6578100152081ff8d00008c820a0846a030000588024035b700426080035949c8ac805401af7401a4c300a4001206f0b0008808002332ec86080722bef54000608000b557b3d0801a06c8ec001035cb2c0044080139d005ef480160804445045768801e05966400203773fc002a0800373042e18800408006d30b8e90805408000d30f13f880260800be126d4dc80040a104c000608103e100070880120803833065cdc807e10906800d208008ef003bf48036080903700a218800608002e3007a3480180adeec000c080745d0049d4800c08018c115639c801207078800808b6fe800c4080015b3c450080782d99f00062095374038e1a28f0000865a9a001ba080023b01766481f4080281f01187c8030,
  0x801231392210800c0801733002158803a674f34007422f834017841fc6402fc08001013ba184810e1484d8002a7572a40034080253100671480bc0850c2900035c81c208006f1035d4081e4080023b196f08802c0801475003e2080720813c9900096480ac7e5e740024069ec4001287ece8000608002f9028824803008629890000e480322ffba8000601c0dc0004080014b08af6c803c01ba5c0012080004908004ff04c159002c08003b9003be08054087231900009880420810b7d000ebc80c4d5afd4003c08002930574a4801808000e502cd3c801a080cb05000410803c093b9801985b992800780800e1d0032d880ac021a2005a00801a3f055e60807808000e304e390800c0802f4106253880b0080a6990019588004026d30002002aa700006090236100001480120803c5b000e8080600802c6900674080c60c1a1b5000004802a0800a6101a6e08082080452b02b4648006995610001e,
  0x80085901b030801e0800c73001be480182b029c000e1fc2680136080353b00152480020725d800306ef28800180f9908003409c9c0006e08018d7022384804c0801c3d00972c803c02eeb4003208019790073f0800c149ac8002e08002690481ec801e87264000320800b9b00d574802a0872b21000028801c080187f07b2d0803e08064a3000c4486d0081b4af00165c812c08016b50934d480800dc45400120800151017bd88004080127d0a2ab08114080c1e1000258800e0800f4700210480180803215009b5c8004080b79500075c8074080773500ff2c803417d93c003e041378008210db4400269caa18001c04a820006e081d1bb000fa480040b3904002a2e3cf800300801867002e38805c0801da50d7f308042080082900517c800c0233ec002a080074f18586080360800551a413dc803c092247100001c804601ba500036087d34b0000e4809885e7dc0012,
  0x8069830003488108080016101c51880740226a0000a080025f0ab2ac806e0897b3b000050802a08007b5002c3c802a080015d080095900c8f9003a16f0ec000815a07c0036080191b046148801c3b886000320454e4001608137d50001b083bc4175f80072080c011003b6c801c082314003e08831eb000040809424f378001408049730092f080420880b6300001c82280a24f402620800043049368800c13a1c0000822fd3000186bc80000460dccd400245c54040030070aac009c08a4e130000848014100008308102c80541a9d74000401a304000208015b51e50d8801c08005f30466808078084150003802c9e0008e3789e4022e0249d802163a874400a2080098f10f0388044080094d04da7080480805563024e20814e1813bc00560a765b3000008800637d3cc001e0800b3f0459708084075e08002a0801da7000f1c82c2,
  0x800b990b360080220956ac003257c5c800126e730400520800df300c4508060081e923000690802c09b49800780800eb90026a8804c0800175358590800c080f863000498801eb9b7c40060080085929772c801e080013700e8e0800c08012c1003e58802a08000672bf65c80420c5bb0000206467c016008030550589d481ce089130009e01cb2c006008012af000fbc80b4080b2c7000bb480640808e73000dbc818808391c10000dc810862f164001c347c64006c115314009e08006b9003b48823406665000420e786c005208013eb016698800806192800220875c1300011480060bd2e8005c08007db0232d0801608ecf4d00006c80120d23c0000208029830034c48078027af4022e08029d500a37080e820a72001461e511c017404cb4401c0081d5210000e4804a0800ffb027478801c0801bbf002760801e0f981c00660800503017a188120,
  0x8566c80014033d60003c100001308000fb23c5a9000a45fdbc005ac388e0002c0802d49001c8880120804f19008c5c801605221800e00860b5700005880a0184cf80014080109308e2d0805e08037d505da74813804e30c06e0253b14004c083c88300003c8156265fe0001e0802a2f001314805c080bf0b00025480040f8454003853b2c400120818251001730803ab12574000817d3a4006608047bf00c9408048080e97b0002b0802898676000800801d21002da08004080012508001cd0af9c9004e08000170a473cc092080029349209880540748700012485c74002a08093430001d8802e08011a73d1c04802008001fd0a3a0c8016089a07b000030802a2c2e0c003c0800e716fa29c832003ead400d0506f6400380404a40036029d2800a808011390033688012080521b0343e480060800a630020488006b2bca4001c6d0b0c048e0a926d90000088024,
  0x800373194fd8800a027024001408b7ca30000148004080238300d1dc80960800727003e2880300800b6500ac38804208001b108003f50093fd004809a2cc01eea1f78801fe4da4fc030012d534000a8a65b8006c080025f0069f0806218a1d40046084480000e20744c000a083482f00009080780819b8f000720800c02d978003029a168004e086235700003c8108038ae40018080226300681c80aa422df8004c08001bbc764a08006335004000208004bd0116b0802a0c7a14007c080159b01d5a480060800dfd0218e8800615500400322c7d88000c080e9b9000970801c448ba8005c4d95c0001008b09b3000060823c8fc9d801f20824703000d9485aa08044bd009b708020080178d07fc10800a0e0e5c004e08000470d7b808024080090785be888006080010f04ce3c80360294c0000808006bb010670801e30f8740060da7bfc0016,
  0x2c64dc00480821bb3000884800a08015cd034cb080205830f0003055ca3000160800aab02d78c8008080a93700238c803c08008c304921482be1e416000ca0814791003654813a5fb498002a08004814ba8d48018b3f5f40004080112d0013bc800c08006851b71dc800c0800a8100d794800608015c10309908054602ce8012c1422f0017a08005650de06c81d408052610017dc814a0801dd70b7ba080200800f3123c9e0802857bf70000e385d84000a0815e21000ba080c80892f000180801ead0099e0801e2b045c0006080043f04d6f88024281db0003608044c9006274805a080017f0deb90812a084c93d000204823c01a47c004208010c101c2a080f0080001308002ab23474100a8020690007808005bf0ad80080cc0801843001e088034080016102ca00801eaff0ec0008083533300031c801608019990015d8802408005b3048e40801455a258014808003e505d2e8814c0807be90027b0803c,
  0x8011ab0b0b8081e82000007385bb080b80f4440008083504000520802c57002f3480020800745031d78804c0800043073500804a03be0400a6be9920004a12ac24007e0a39d0000a08145c70000b48048080038f00732c830e0800b6509daf080e496d5c8003487b520004a24239c003408001af01c58480b408241cf0000b480140a51cc010c0800e8f0020c48056085afad0000d080780802f41000ee0803c0b67aad000008802206969c0096080151101abc88066087bc7100003c802c01f21400600809a8b0049ac80a00819ecd0003fc8018085ace300011480320800e35097fc0817a020e84024403d53c01860800a7f00154880c621d374003c0800935a6091480320801343001450800a0800f0b438384805c0dc694004c28fe3c002007077403dc08e5fc00324fac30008203b4cc0032080d980066080207d006f04800c08a97c00d8,
  0x393b40084091464007a0226100172099101100000c81e6080618b00834081800856f4b0000c08222080005908000ef07e2ad0108137ebc0026080015b00e0e0802e1bcf0c001801aed40002059ad00018080002f08000490a196100060828169000184801e0acbf8009a080309102184c819211e2c0002a01c4dc006e080a295000a10801e0804a8f002fb48024058d6c005ab93eb80036081689d000364802a08001fd00fd88807608007453b3fac8008080264b01e974801e05636000120802d3b0013b4803608001eb0173b0801e0805dd7003d1c8052080007f08003970311110014bf363800ba0801fff05c86480485c91d404c2081f7e9000140817e1a5044001a31def0000a1e4f2c001a08005db3f5918801c08000610349b080aa08011590c516480282cff640012136758005c0802a5f003eb080ac08008dd074c58801e434fac001201d868003008000f117b4e8803c,
  0x4289c00120815c23000ef080820804ac301debc803c08007bb008454814a080026500876080205bc2a00036257504016c0801e7104ca34826608003d10a3f3080121758f400f01f4294011a0801a890181e883a2080e4eb00199c801c087b46100003c800808003d70d619c8034080009708002511d469d00180800c770070d480060801ab100ca088008100001fd095b880403159a8001a080ff4900010c802208028750068a0808c0800c5f041c48806c0275b000a0979d7000541639c800ae0801d69001adc801868c1fc0044080afbb00035c80300663bc08164b7ac800540833d0300008080100800481150660800212ffd4001608003471263f0806c0803d33021e58802605e4cc008208015b5006738804208001b116d96480145c61bc001c08087350002dc8014082fce90009348006080184d016450802e080009725e3b480607561ec002a080507103ac8080665e2834000808c87d700002c801c,
  0x2000007657fc080d40803d7500234880fa36c7bc001a080476f000d1080100827e9f0001508060080037700e3d0804a0803071000f1c80ba824768005810bd080020080d4890007a8805e80a27c007808143470028ec802608001a3122720816808069bb0016f080b21589340012152ec80002080011b01d6b480040800b2d00204c8060080078d01818c8090081538b0018cc839e0800ffb00212080185174b0005e5c5aac017c4e62ec00047222a4028208000611501b0802408001b10c2f88802608023c5001a848040211b24000208020ed00a3a880040805a7f000330807408017f3000b4880060448540094134d0c005a0800955003540802c0806305000a5880520991bc00801c92bc004e9cd3a8002a02266c00240948be50000348006651e80002808000b508000e33d38f100062e4334001208004e105d900805008a41490000208016143a8400142a493c003c,
  0x802b3300bbb080020989540028080028302c9ac80300800c0b02d2c48024080de7d0036cc805a081daa30015c0801817f9700018177a20006e0800d790010ac801c080089f00567c803e080285d016610803a0805135007ecc81da08018eb003a38804a08023e3004ef4805a0803bc30018e0801008120d3000fc0802c08001af009d8880962b2f1c02080800841006024841c0800c6d3cc18480460800c31001ab8801e08003470233ac800808016c30a2dac808e080121f062700807208002330456fc806ec3db400046130464005608002e30a4a38803607e52400060804043029950801c4efbe800060801f7b0a5a2c80120801a87002f2880f209cb2c0024823f84000c541dec003c08017b3000b6c802e2fd57001920803b9f00198c813833fa1400d808001fd15ab84806e093bb000f61839bc005a08027ef05981082a418e778002009306800d208039bf003cf4804614cbf8006c,
  0x2de2a0002e08002e7007a6480140805c2f00d33c800a0800511014e98801a0d5dcc00ee33985800541596f00060046e9000380729a00064080207707b558804a0800e7d0033dc80ea0baad000c60eb8d4001c17d24c04da080023907ab98801e59ce140050103eac004e6d6340001e080051114af448100b3b494001408013912c852c801c0800b1b10b6b480200800ed10311d482442b917c00740800fb502c4ac8198088fd9d0000a4804022c9ec001406514c0010080071306ffb4803e08000350800049337701401626ba1c00b40801ae300d014807e08056e7001f50800c08003290c2bc8804408006fb00d7b0803608257bd000cd4803c2868d40058080080f011d3c802018fa7c00120ef0d80352080832d0006cc817611e1980082080185500b06480aa1219d0016c0805827004728823608089cf0058048006081c09f0006e080400803ee7021ea08018,
  0x8222cd0002c88060094348003605519c001e0bd8f0001008010b1192ed082060964e4026404ef2c000408011ef008d0c80420a107000a4097cd80004185d00008c0800b470046a880fa3a61ac01b8084ca7b00027481021b78800040080b4b5002400800e0802861035adc80340caecc013408b4d8100001c80ea08068030002c080780800a970077508034083ddb10000a88042080485501fc5c80726eaa8000082345500016080038b121d6480060800841028398809e07a254002a0801a69008a98800a08004cf00f83480321da0100028960d2000120dbffc009009c78c02760809c65000510803e08008ef01c2c480760800a7b014568815208010e700995c8322080044906bfa0810208020c3048594803c52d2bc013a069bf000060800fa30117c480300cb26c000401ab8c004208fb2c9000018801e080071f01088480241e993c004a,
  0x286bc005408030230701dc80a40801475193b0480a232e4b0016e1f115c001601e4f8008443e3c0004a08004c70bafec8070aeea8400029fbcd8024c083c599000050831805af80001c08000e308001850a69c9001205a4d400a408091f900037c806a2c0868006008004cf45aba8800e08007ed9dd25480102091fc0062080024b08002e70096b9000a086a1810001bc80664d0ce8001808028030005b880323c9f340010080009750d8c4800608293c5000618800c08a56fb0000908030056e50006c14a5e80312080055105c04c80684e115c0022080010d080062f00f8a100320808fc900712c800c03ad3c0078084c41d00003480360800fef0395d8848a080178d06165c802a08001190face0804203d3d4000e0800cb312a540800a080267b0028a4803c41c30400440802a8900256c8052ac1328008a030b4c00200804021000874800a0239a000620461a40012,
  0x262f6000e208001330121d480186f105c005608010250019c0805e0243b4001201b8a00050080089b03df40803a0800fad50b8fc80060802ce9000840804a07003c00160800071022380800c178e1802ba0800209015b44808e0800b57005ad8806c080000b080009d4d580100800806ca1005b0080a008177df000240801a083b3c0046120f0000d80802a4f0388b0809602027400cc487a7c0026080139320e64080e8085ea8f0001b08008080838f0027e0801210000a30f90c4801208136db0002388088083f39b00004880621ed864003a08006fd06603081a60800cc703ab0481aa08013f905a1d080be080644300a52480ce01e598020408020e70d2230818609aed4003a100000d080009dd8efd1002a080018d009204803c05be3c00320801807086560801c248b08000c0803e29001ef0804a0800029078ebc80b80804e3700093c8038084d00f0000d480940824065000ef4805a88d340008c0412d80052,
  0x800815004478800c0800277220720802e0803029005fdc803c0806a8d017034803e081be2d0000b0801c0800fb30219a8803008016cf00235880600800abd00d308801208013f900a5fc800c0805035005a84805a0800f29007518803c08004ff403c508230080997d005390813208005cb05648c801c080527303867c801e0800239052908809c083aadd00006080a80863f350000908038a3a9e002a4b04a9801ee0e992400ac0806a3d001f2c80202459e4003a2f11b0004e0da784001e199e18000220c3bc008a04f480002808019450028b0800e1aac2c00460917b80014316a2000280865dcb00021080aa08001a3036adc811e08000c108001610541810014080172309f6b8815008455d50001a881aa082cf5d0008fc805804521c000e0800a13aabf48803008003b98e839880520d90d400300805da90007bc8066080214903e77880602e147800b6103114024c080030108003d1005cfd006a34209000f8,
  0xb69cc500000880de080576101090480d0088a08f000024802a08037a300649880060801b7f0dc44c801e080011b080052701d6a100da080c23f00a2a4810008001af00bf94826a0800e8f0022088132046a34001e08005d5208ba880200830cd10000c8800408008e1266a908038080055d027ec080544095c8002e1400dc000e08036f70258e0806c08214ed001378801c1b6750005a08020e3013254800c0b418c00245cc8d4002a100158008a0807fb500e7e4805c080107b03965c80b20801159078378807e04df34001a080ca01008048812408025ab031680801411024800fcbbebe0036608032ad02268481aa0818af90017c0800a087d0a700012c805c08001f300798480060800ce5001d98808235702400860800c91912f688204913810003408033a3060c4880080825493000088805e6669cc00660801981000ed080063e7984001e08010af002418803008015cd000d3880420802a65000b4c806208026d50346a080b4,
  0x800199080077900b22100264a9a440016080f5990009d8808a0803e770531fc801e080067f0057488042080a13500165c812602413800b00800b0361cb68800608032ed002d1480341629b40030d20744000e0260a800c40917d000863b9644013e0805a3b0014a881c8033ff803ea080074b0b9974805e0846b170001f8801a0802bf900150480526a6a7000960801fff00780c80c0080035b00b85c800808006f70172c4805a0800c73047300801c01f068010ecfb8a400680801c331907ec800608002f5007a30800a080006708000a706f415000208000e9064a48803401e810002c09e018000408222d3000b70800608038e1017b5c80720821b0f00120080120a4664002008002f900bda4801c0997140012080050900864080420801475027e0480780397bc006e080100f001c10801c0800d3d025d58800608012af264aec800e08005cb05fd108094084cd9b000078812e9a4564006002542401da,
  0x13798000ba0800fbb0ce15c80100e1f0c007208002510283088156080010f04787480ae1be10001e803523003b217382c001e16791000f6035e2c003809940c5000014803c060e8c000a08103f900016880680817b99000128801e2d8e540012080143b2d8ba88042080146f00ac0c805a0800a61298b4080402dcb4000b4081e02900040880320b8c71d00000483a816110400280804dd700123c800c0810675002f94806608000c5080017b0b87710056327a9c000a08000e9071fd0802a01cc14006e03598001fe74b3dc013e065d28000a0842ef30000e4807408056e7004cc4800a0813f270034c8804e0857b8f00015c8008080022d00de94801e084ae5d00005080540802c8103aad8800a0800611025dac801208002a1019b30809608599ab00027c80245d900c0060080a9eb001d0481580801ad7000bd480d802be04000a0800871004398801801a1d800c00800377009588803c,
  0x8375530001308016080c6130004448038080511700701c806608003fd02bfa881860805d67000c2c86060800f310182b081480801a4d004e008138080048b0099908012091e9db000024802402f034003c080207702ccdc800202ab48005e08004cd20ab94800e666a10009c047818001c14a2a00008083761b000410802a474f440006080014b0a50b0808802f22000780308d0004408201230001a8816626424c0008080189b00502480340883f110000b4802a0806c77004b9080786cd6e0046263a8cc00325286e80018080da0f003a5880600804609003448806019cb98007808001cd01e8488012c0b1140010939e1c00bc031e74001c080010d08001f713e3cd00141895d4001e0d73c0005a77626c001e08896d500005080ea19f1bc001c894d2c001e0800cf70656288008080c8530002a8804e08013df001d3c80460808ac100075080542d28680014,
  0x80e357000134803a080052901e600804e0800407004a4c80140802b4b003b24807052ce24000c0804d4100078c8038080421f0003d4805208002e30cc9308012080021d02900480cc0802737006d1480560800443158498805208011591f03bc801e08a54f7000018800232e07c00d202f5c000880800515020c108062081097f00022480a001ad5400500807a59000ac4809a02e5a80002080013701181c8054abfd3c0018083b01b0000ac804c356e14005c0800cc70058fc8082080ce7b00034880540802a1d033d80825e08005cb00a53c826a0951739000030804a0800f67002c6c806436e0dc00440800d01005b7c80120802ea509d83880180802287006e488024080403f003e50808e080bd3500254482d208006ad004e50803408639d30000488024080402b005a0080c20800b650cfb9c80364f57d0002e0934dd900000c80380800d8d464024801e01fc48000a26b2cc004a33a160000a07a4fc0036080012525c3e08068,
  0x80016fab034480b808028db00072c814c0800af10e1e148046080078d011640834e033aa4004e080018d08006bb01438900e00801a2d0081b8801e086432100002c80a2061478005406e72000700800107013ec080a808006790026d0818c1b376800fe0808f690003ec80420807a050056988004087359500009080029911140052be8d9800e408012af295860800c0ca4580038159ff8009c08000c10518e08154083361d0006488326080118329b97c80be0801d7d00087080844d1a380038458888001e407a9400343b8c74002c0974a1900002c80420800097080011b190ca90084081d747001550802e0803b1106117c8126b91df80020080580d0006c8800a27849c000827001c01ce080217d15fc88800a08ffdc90000548012080018dbc7810803206f7f4014216ccc80012050f94007a23bab0003008024df0885b0808a0800b57032f3c833c202dd402aa08027190013b0800e,
  0x41c83c00dc0815f2b001824802001adac001208b85800040812547000300809c080020b009b2880363d19ac028a4ff3d800120ef084006608003710066b880d80815001000cf88456080016702b7148022753048001808016390030a8803cba9990002a384294004408002bd0cf5b4800a080002f08000e90acc21001e08118ed003ef4801a03f770001204e7cc0084125894006a08004c703f39080bc8fa00800102690e8005a1573ec00260796b8000608001f708002e703770d000408017630020048146075748000a080ddc500663c80140801fff01a7f48064029f1c00d208000e501c590801a11a4ac006a080316100250880660801795230de4808c0dc234006c080043f7f303c8016065ee00060609360021601aa6c00022011900054081adeb00009880787277f8000a0812f010001bc803e080387d0011f880be15fe6400bc,
  0x800aa900763880300800119029bf8805a0800eb103116480f82df52c007c038ebc0056080181300d3108066080005308004fd088f05018669845800a00800161018c1880505612d80274080023b41919081be08492cb00011c80c4ae4674018e049630006a97e5f4007208010c10054a8801408002d70c60b080340ab4c8002c0801f010a02b0803a01d5bc00e4084987f00003c804e08009230033a8802cd0abc00042a8867400a60800d3d0091b0808a080040f012d74802002faec002e7803c0007a044b6c000c080150b0fbecc805e0800d1f0c4a288002080305b056edc801c080006704e57c806e08038b7029da083100802b6d02034080e470a6e801020703a400fc0807597000bf4803e6fc880008e081d3dd000594808c0800aed00293c8012080478301b308801c088dff10000f080180207c0000e08013d5000b44806008009c7017bac80240c0a1c001801e7040024,
  0x10a30c004e080006b08005930354810034028038004401d51000760800c610057cc80903e5a4c000c0856c810001ec801e184170004a0c7e0f70000048018080975d00fa2481000800de7016f5c8192ce4bb8024e2cbec400542be3340456083774b0002788018161d88002e0fd77c00420800dc91e4128803c08005db00357080300800119080042d024a51001408121db0002c88018080ecc300081880340476700006080033d0800955004efd000e080085f021608801c109470006601e32400360815edd000228803e72ca7c006c05fe3c000601c29800600800a6f055e38803a10b80401941ad58c001210bc380034080033700b370807e08002774a94cc810a080cb650005c080820803daf001c8c801802aaec03660814fab0000c081b208a0dff00004c801e0e372000482c5d500088d38d8000020825bdd000fa4805a21e6f80016080f5950064bc8012,
  0x381080004081c37300015080620802b4f019a0c803c081aa41000554805a0869ca7000040801c91a6b8003e0513ac000a4bda58003c03d380000808097c3007d5080a008011a1023730802c0800e1d009e78819610091401b208003b9006998803a08001dfbe1e2c835c082b3cd000cdc80107a847c002c480be4000a01b9f00006080017b01fa6480381227dc00402de34c00d208003d1005310801e0803f3700246c804a084471f0004a0801c08006b901bbe88036708edc0050d1aff40126d52fb000f01c6eb00018193d80006a0811333000144802c02736400420800f25026e70805208001070a010480b608013910b92c080b295def4017608103a300029080ea02201c02020805bf10232c8805c086f200012083b45500056c802e0800e27119b2080720800e2106948c807e08001cf01638080ec0992a8007c0800139846f908006080019924312c8044,
  0xab23c40008080a85500379c80280c7fa4005605a3680018545708002e029604003e3d6b20003a1c529400681cfaec023808086210008348144a22e7400740802b6f00088480700800e9508f31c8030080002f144f9c804a0812a010002188036080031304b64c805a11be8800162123ac03f20841d310000c8800c0bc9e00006081406500064c8070080022d0f783c809801acbc00520d06e0000e084e00b0001c4800c08000c70800449051965001c08008e900786c800e01a908004c08034550157808018081fddb0001b081520800425004fc480345eb4d4001a0804df9017db080a21e33f4002a0802309000b78819608003b300a0bc805408064930174fc827e370ac8013008004490356b8808609b06c011e0cae0000720a2d74001a2561f801721c7964002c19ef040036083346f0004408114481b08010009acc800b0,
  0x3497b800ce06b6fc00c60802f4500f8f0801e46bb9c00240800e6b02468c804007d5440050022174005e10eb700026067e1c004e0522e8002e48dd1c0060bbcfec001e2000005d83750802c95b0e8006ab837c4017c0cae0400fa245ce80230080e8e10035988064080009508002e706c931035608014b70cf1b480180802d9d0027d4802828de2c00200278bc00180802ae300ec74803a043b00008a0803af306cf848018092bc4700000c80420800241050b688020079e3800a8335ba80034080051b009e4080980800a63cdfd30800408029ab09ee3880780801cb50204d8800e0387ec00f0d2938c003a08019451d9d188012086484f000024800e08007450068488006082f5450000d4802e08038d7025e00801e0801efd0161c4805608002b308005b3008ea9001c0806e750004e0808c1f0df801b00802d89015f6882a0424e6801362f0f7c0084,
  0x803daf0010a88064080078d007fb0804208002d7266064801a0c34e8003c080a795001280802e0834ee300021c80e0397fac021a0800409083a3081be0472240054da216c00e80803cf10008c48006b73270000e030884005e08d77a70000488042050a0c00129182d0002008009ad4e82f0800608000df0141a480340803e290008f481d637a4d002c8032f40001a080010708001eb07eeb500160e29e0001208007e108a1ec804459369c00de63d418012629f35c00c60388a0002414f9080004080006508000c7865891002a0806d93010b548024bd1104006c080004305d74480d408021130184ac815408d3f8500003c801822290c00121220e8003208016e11772d4802808004070126e4805a19b930008004e7f000b24df51401d02b077400460801d41006b408024b8363801460a0c3400240802dd30006a4814201ff200084,
  0x80af8b0008248048d54bd4007c022584003c0800727012384801e08007eb009be8801e0804be3010c8c800608027c500285080f238662c006a23fe08016e6e688c033207b628015aa833840162080004f12fa80800c0809bb10002b880381f66e8000a08001fd0b0004802a10c710001a57f64c00400366fc004408001d39b75448058074e74004a092c3ef00001080120801cb500b84c803409ce94002608046c9007c88802a0801525000e6c804c12ef04002c02810c002a3ec02002f209251401b8373d7404740804d810005e48040345fcc0030080260500099c80500802d610017d480225770e000aa2c1cdc00c4080015b59e1c4801807242c00120801e95001e308006dbbae400200806343000f148018038714004e08098b900018880340800c9d092490801e08557e3000084805a0800083023400804208004eb00af8c8002,
  0x5c1280018080110b001e58805e0801db709dd04801a660f3800040811d770003f0802a0801e4f001014802cdbb8cc003608019150078f8808e88fd1c0012084ef910001088014a00df00046080385705304c8006b79c7800360800aab0137c4800c0804a1d014c64802608927800a008040b70003d8803201eb9c00c01cb2bc016808001f70800223008c45035209659e900003080440800b9b811918813c08037ab0059d080560c52791000004800a023e50000e08005cf039a8480240805d3100808c8006bc34a0009006a5800042085873300010481cc09011400180f30cc00380807d6300ace480120801d71153fe0800a2ce11c00540800bdd01fa1c800645847800720803a5b00410484d0080006b08003a902350d00180805e2d02291c800a318bd0002a0800107080019100d855003208638e700002880a20839d4500004c80ee025968003c08000590d5fc0800e3c519400100800377007a948008,
  0x576b400020806997003980805208003df004aac802a08c02630000188038080539f000de880180800773205c78803608308b100004c8084084789d000334804008065a50052ec810e081d0bd0000a8801e1aea94000e248980006608226b10000dc80d6039048007e02709c0014084db5b000154809408001a301611c8174100001f590e5c86f238b45000181badc00010516960006e080dcbd0023548018080092b02cb7c802e080006d05c9288006080298f0178bc800e7058b0005e080e761003c548044080154909d544802808015cd27540c800c08006834c770c803c08134b70000fc800208002ab01d1f8802e69d50c0008044614003c08078590161b4800c79da74003a0805f990004088038080585500914880d208008bd0379948190080061703a80c81c8ab5bbc004a08776c5000160846008000bf08001330cdf21002c08000ad51b038807808136490001288054043f70002a0818c9b000e0c8042080108503c6b88090,
  0x334e2400080802d43007da48036080079d0255e880c63882f4007808001610ed4f4803c080ddcf0001f480360a18477000008808a080021d0d94b4843608004a9276348801408000491d6000804e0815e210000c4801e10ae18000429c9a0000601aa9c005a0800a81071820807e0801d71135b1c80aa6461f0019e08003df4c53f481ce0ac328008a0800fa7062adc80d208020fb004480802a08028c10012ac80460804e370005a0802a8ba96400300816bfb0007bc801e8b9e3000780803d2d001a40802004528000340803481022158801208018a700bae4800cbe0ee400180808ba3000fe4808607a1a00058080720700d4d080c608572a700011481b0026ebc0392080066500f7a080068018bc000433b0040018080160908d4d4802a08010a3001e78806c0800859003270803c080321700aa88802a081716d0000b480d2080007f031b00811008009f7120ee08024082b7e700006880040638700006,
  0x80316100c1148060761e5c0030080185500609c80d24db8f0004228a3c4036008126ef002004802441fcac0008080b8670012448012080468b001090804e069f44003c838abc001e02948000067a0aec0082081cd1100015080e40807dfb0023e88080306268002acc1b34002408095390013cc807008004c103dd4c800e08122d1001ff08012080127901d02c80b208001751bda288026086659f00002c822608034ff04ae5080021278ac003c1103b4004e080119b2ae18882020801ec1021c8480a83df464012e0a9a33b000008803a080017f08001e7033a2d0050081e39b000e2480287bb1b40156030f1801fe139ac400129ff768003602bbe4000e08003358f249080065474fc00066e3d68001e08000651ff7fc80040817c17002844803208287a7000830801208014330122fc807877d55c005823a6cc008409c42c0026080033b006c98800a,
  0x823797000090803008009ad002730812e0d1324006047557c01681293140058080161b00f4a48006562e1800060803bf5000ce480860762100054080abb9001b3880060800c5f0025648010090da9500003c800c08024d90046d4804e080184d03a548803c061350008408108f50038e8800c38b6b0001e2e17cc0032080653f001570804216b58400947b1f2c014408125a100011482307a3e94043e02a3800186db7244001e028358002218b7fc000808019a90031c4802a0b3f300030b47670007802d6400022dbe72400180803c17006da4800c08083d7002c4c800c1a2914009e8ddf6000040b8278006c080151f0037808042080777101212c800c01e8ac000e83f7b800105e50d800e60801ff305e45c82f208021f500637880120800f53009a5c8050080219500d2ac802e0800f4d59f148800c080002f080015b223bc10036,
  0x87110002a0801615002704800421b6ac000208001a303abb08072080233500de7c80420801d230007a880520800c890861fc800c2534ac002608188750005c0800a059b74003208006ad007ee8803a08001a506a5cc801e37d1d800540804c0d0185d0802608006df06af24804e080020b0800277015249004e02358400241103cc0036080db430008c880343516f004dcdace28020e08006792f630481f406ac0c000c08000ad06d8f4806c59c3ec001608000f102ee48801453b9300024080f265001648802a1a0c84002208000295210d0803811968000540801763001bb8803a082f3390003cc80200bcaec002e03d338001208009c713fe3c802408007c9002fdc801a0802f05054308807c081230b00093080ae0b2d1c011408006410ac7048122080010703b098801e02742400220b8ff800600818efb000a3880ce07a3140250080a4c300033c810a0838eb700047881b4,
  0x7a2f8001982ceb9002c402cbc8001408017d50195a0801c085fb1f00022880d4069dc00040859ec0004e080302300360c800808242cb000dac805a059060012a0800b510b319c80b680dd6000540801979003b18809a080227500075c80240800529003c84811608000d3080014b01a5f1004e0803d37001c848018bae7ac006c08012df020fcc800c08124bd00326c8004080016108002230619d5003243dc9800b408004eb0073c0822203b1ac0078080a2a900041c801008002e3c4f284800e0800a99005510805e01fddc001e08014992dc2e8807a08001e700ad5c802208006df8a162080180d0b90002c082a6ad000068802a02f27c001c0803bff007d1c804408000e3080016113063d00720800137010c60809a08065530009fc80ae0805d190075f0804208009850433d486560437600016082a0890000848024080d973005394800c0800aab00b52c80b4080244d0d16dc808a380a48002c06ec0000243633e80054,
  0x55298c007e080088301c280807219d54c00240418cc003c0b90cc004809d252f00001480ae060f500196041a3c001e08016d91015f8800e3666d4001c08002e304aea4805a08001fd1ec180806208039af00367480b2051048014a01f29c037408002f50219c4810e0400c0000c080044500c7b88030086177b000148808878a9c8000c08004432738a0803c0803b7b01894880aa08004c1080050b002fbd0058080016700d6a4802a0800e8f002490805a080032900eb8c801e08445df0001e0801419a1b80096080194504b44c80ca0286f8005c080179f26564080540533a800900800ddb046fe8801c08018ad032640801e0811e5700047480b40801d530069b481b2080224f008af88288023038001c080003d041370801e08002f500639c800c083f6c7000054801eb5c9e0003c081a663000198803c25563000420a185c001408119a50002248028082f4bf00027c802c044504008e,
  0xd133cc00c008051f700a1cc808208086ef0086888054080013900c0f0806808029c30012a080660800191010b44817405060c000a0a888800c00804df900064880300800b11010668802608006b92e732c80120800359014fa8800408001cf1fd70080780800c5b68d9f0804808029ed01758080f00809c670021608042080281b0284c481bc080e143002ab480ce0800713004c18805a080cf79002cec801e54210800340812a9900021080920cc3a81000004802e16d670003c9550c800a80800409068148801261d76c018808095750023fc80460800d4f041808800202386400a821a15c0058071c640096d8d5d800c071eba8017c080102134640080100253200020080060d0e66e0801c0c583800b008111ad0003b8805e03cb1c01c2023298018c0858c5b0000308032c50944001e080052f00ead0806a029d9c01ce3f38a0019a073f4c003a0801c8103b178803e,
  0x81236500027c80780dd6f40042081468700171080c2080a00d0012ec802808005ab325f748014080037116d69c80cc0800ab500abbc8120080a1b70032b48226080016703bf1080180c83400006080756b000474800e047b180036084a9470000a4800408024b50c04d4800608022db000ee8801a0803eef0083e480220805989001da0800e07c26400780805c4d00124c80d003e79c00f2080675b00143082d64fa4c400a002edac010e0800061080015d17ecc901c219c0ec0002080bff30032008018080032bcf77308036080285d008044807208000df0afa80800aaec27c0030082402f000a8c80020801ad5052838808a0f2b84001c8808fc001a0809da500aa68808a080dcdf0009948084080051711c4f481c84d3654002a08047fb01fd6880164375a4001201ed380012080009708001fd019f1500500800119080017b01381d0022033ff0007e08000a3080011b0b994d001e05f3e800c64fe4d400ce08005cb10733081da,
  0x817b930024c4801204d3a800340807d8d00099080c20806ee3002b94815a168b88004204b3840062859690006a08003d10146ac80f608000e308002f902d69101d679138c01420a3fe003aa083e6bf00024480ac4fea2c00440800a6140888c8054080017b7858dc8004089dc0f00006c800e08001a3330aa0801008111fb003540800e02069c001c080163d00945c800c081f89100027c80060801feb0c4ae88024080264b0cc780816408008e1001a688064401eb000c20800b6f53bd0c801208001b70aacd88010080029509a248800e6d5a3c000c1f41c400b80f7a4c000e0c20180094080f02b0003c080fe09652400600a6fcc01420d3800007a5cd01c02b82ee7e402c808000a30c99cc80260418c00018080139d00cd9080122995f4000a08000efac3b488042135c6c002a04a880009603cbf4001205d2d0004208003d7018e1c8054,
  0x802803011fac80420809737001c20800c98c748003c01fbf00066080636d0006248018080017f25fe9c80380923a400c408092d70049d48018894f6c0008080e8a9002324800a02812800660800c89042c54804203103800b60577ac002e080358d047bb0809660ad7c02d6080010f080028d0b9d19001208154f10001d480440801ebb00445c80520f6738003808231800906c5038002e059334008c74a6740006082e0800580642d8001e08010e700611480f00f45cc033608030ef0309c0806c1f6ab800022121ec009003618400180c4594005208003b31170308032104e6c00180805d95009cc4800c285d3400482347b40120d44e8c012a5cee6000920804f1900287c801c08033ad000c0c809e0808acb000fc88076080006d2e6554802c0808bdb00babc80d003b31c00261bbff800460800a8b024e348038,
  0x80019122668880f008001cd008c48806a08000590c597c801e1989a8001e0fe8bc0032088d287000028814284864c009208000e30800443039521000a0801b3100b034802a09c79800260801da7001124806a10d4a800b472f2d0000e08180c0036080cd51000188801008000bf0cf67880480841b99000168800c270d200026080143300602c803002104c00883b5bcc0054080031d00492c8054083527500024c81be080629b003ff884b414b350006e01a85400120a0a50003a080111500faec800c08001074d763c803e17c788018403eee00018080066500a2f080080808077005ae080120dbf4c00ea08009a97e945880400da7d800140232c0000a026c04000c08000c108001c90128f500e008002a5021454802847ced4006e0dd9f802da0800dd5006c6c801e080009708005bf03a489002c07c360003c08007c902124881380801da514bf1883420802fdd003bfc8028,
  0xa103c0010a7d5940024082b51300057c80780826ddf0000e480300800095042ef48024061ee4003802875c005408171130012bc803608001cd04b29080100805f5d0018308084080023b061e1880024f8df40064094af4000c03efac00360802b6d003dc88014b82d90007208004cd00956c8172093524700001882dc0800a8b01c7d0802cc7ded800720d8ed400120800bb73db350804026f4f0001e086815b000204800808004bd006fac800609f75a50000088054c887b0012a080a3f1000dd4811ab9bea80024080037304c0208006931cbc000608001d3080050900a579000202750c00ac0840b4005408019b11e22448002080008308001cf11dc81002a0802abb0120ec802405e60400c00beb2c002808015410032dc800202785000f6087f62700007c8004080004926bee4803808058d300055c804219f6d8004e09b8cc02c80df9a401fa08018c1002be881f8,
  0x119ca000560800ed50070c4800c080217d003c14803c03bbb4004026d2dc000e08004cd037c888016085d12700003c801408009ad0046dc801e08020510020a880be080004308000b3066b35000808001a308003d7012dfd002a082169d000e38801808008a5004468801e02392c003a08006076ad7d880600807c810014b88038083bb49000158803c0810a7500059082e00803ff104dc108356c126dc02620812acd0019e080620800b9b007c0c801008001a502b8b4804a6908c800ac0800593012f30804a0a417c00180de764004c097be5b00000c803608964190000188014331ba0000a25a1e40024080f4450010148020025b5c007205ffe0005a05ad540040080015d3edc24800e0815900028080024bd46580803e0803bf50012a4800a024510003c08161270002b880380cd1180034080b40d001aa0801401c10801205286b802701cc4a80126280eac023e01ca10024e,
  0x8018df0b8240826208f460d00003c802004861c004c0d75d4001a0d063002bc4f4bc8006c0800737006f6080147d94b8002e0d94dc003608000350fd35080080759e00012066a4c00041181ac004e080011b00e8f880682209880012021a6400ac0803d7b009a8c8036077be0003c0945147000018801e1299fc00140800c6d0013e4805a08007cd035f90808e08047b10301ec85580b06340018080023b00a37480020d5b30003008006fd003350806a3c68f4005a0800cb90485e88050080059f08087880460bdb7c000608038710006f080140c7ac8005a0804a4100747480360800fa300fa188066080c8ed000f1480120800aab0026f880100805d47000a38805601dc54005a99554801ba028614027c06e3dc02f408002090534b4804402338c002a0e079800300807baf0009c88012816064002a0802e5700a3308028,
  0x1a3bc8001408271510000a0803008009a9008cc0804c08001d301efa8804a3258140060080006502591c801004059c007a080b38100034080d008024cb05ffa08642080015b00e5a480200800ed1008fec80065bf13000180847a610001a0801c0cf0480002080aee3002ac4801e4cf7380042479dd40016ac1b980012080422300db24805c122a2c00282178240210080035f02b584808008159c10005248048080044f038c0c801e0800cbb002da08016080af3300b99480380805f650003f4803608004fd034568801c07cce0002c082155d000098807c2605b0002c0833ac9000878833408008a507d5b080382ef6600006468cac000608001f72019f880ae08009c7077f148018080058f0081bc80663c64f0009608010c90271648078034e04003a08008bf00b0a08018300090001204d88c0018db68f4000e0800eef001d0080a00801c8d01d04080d808013f30054908128,
  0x3daaa800500806f9b000388801c0da790000c0808225000b28801801c938002a0816e05000384803e1e749800660811bd5004a2c8090316b7400100800e8f338c1c803808010fd006a548048281c3c00ba080b0fb0028b8819e099004005208005819645a8805601a39c00ac0f9c0c002608004a90101a881488c1d9801dc0800c61017c8080100800a31234420803e0802b6f05edec800c3c118400e208012410307c880a80801b9d0678d8800c0800773b3a7e080a4254398005e1c5864000e0805fb3001a80801608188950005c480060801af30327a8807808001c104ea98839603885c00c20814dc70000b880e810e468005607b21400160810ad70003008026080040f0c0904804095016c00b0086c2c0030080ae05001c24802e567168001a080bac10006a480a82f167c003c08006f72e0e04806408e5e8500006c82160800fd30010388026080044904a894800a,
  0x800445006db0808008003f17f07f08048080285d02404080820807d1b003f84819e8f328001dc0801ead024ab8802296591c005a080079d00cbd080b0080b82b0023f0803a9d554c000e0800b9309ac608024c9a688005408065390002f0804e0800251080061100ba7d000a08008834725c0801208009070110ac805a080016f012dc880ce0802a83018e24801008000e9080032b01638d00aa08b76bb000028822806651802620819d65001314801208007b5573d2080500801e8f0e2b80804062850000060a49ac002050a14c002a06e42000a007f86000082e00f00024169468001e080c17b00398c805206cd6800ae0800e75002bbc8096080002f080006d1d9be1039621192c00ce08017d5001e38802a02ffbc001e04e4a80022080e2af0015248080081172f003acc800c0800d2d400c24801e023cf0000441ed2803f208071cb002df480f0080028d010bdc807c08000470357e4803c3dc8840066,
  0x61c3400be031e7800680cdf4800060e8b4c002208008e9013fc880120800d8b037104811c080014b03aa9c80b23ae948000248566c01180af1940042080002f080006107242100140809a55001b08802a04b214004c080201b000eac80780800b570048cc807a081bcb3000118800c0803091000ef0804602a6b400320aeee000a0385f20002412bd7800cc080b23f00054080386eea300180081577b000f708148a01f4000e6091da0d0000148022373dd00018080002b05cb808042080206300467480180800ffd00f62483a22ef458005a0f1404005608371870000b8800673db9c002808007bb005ba480204906640012080092f441f888040082db29000108802654890c002a0800b1b14aae881ea08003d70066b481522536d0006c86580800520c6e6400300dc104002603a53800280800269007cf88002080018501c3f48082,
  0x80c491006dec80141fd18c005813a5a405460800829067d288066088ae2d00003c800808aa89900001c804c202ecc00bc01abdc000c0660640004080015d012edc802c885ac40012094de00016080020908004250092ad00ec08020ef06a49c80900b74cc000c353e3401006c98dc005008000c108005d10154b500720a7ce000940b0028002608014710192448084091439d000044803c0801bd90024148016080116f001d408222080004f080009596d50d01b20ada6800c40815f23000ff080cc085c525000198808608870f700011c800c02123c006cb77ebc003603535000164a74bc02e408013ff000e448072080ec51000b388028cffa6800140800377004e40800c08003fd2e3088803408001df00aa4080301393e0008c0814db30002a8800c0830f0001001dc10001e080031d006dd480560802e0301337884426a664400aa2bd33000280805d1300c6008086,
  0x19817c012a01ae2001c408000b5080025f0841b9007e080cb0300229c801eabfd60002adaaa240010080010fb4bbec800c080683f00e1b48012080017b8b44f0800c24b238003c0801b6b001c2083600800337017220805a08012710026f480260373a00016081a7f100048c80ba0802a97020d008002080223100070c803c081079900019481ae03d1e8005002de08002a09f1cc001c080bde300426c81560800647c1aaf0817c32db6801a20bf2a400080806ebd0060f4804e2724e8006003f3e8001004fa88003c5d59d0003c0e8c380014080e90b004ab0804e3ad6cc000c02bcb400160800c6101089080200c89900006080100f00161c8064581a9c0140054a24000a08000d3026d1881160e719c00220915a800c808001510152c8812a23481c00320731900018217100006001b1c00016081c91f00035482c4,
  0x8003558aec7080080800b29261460803408000e3080035b060a99009e42c814020405515c00a2ae30d0010606b37c00a20803fbf0030608062087d4170000f480f03df73c00060800841001d90801008001010584708030947fd0002a08047710403d48008080127331204c806a0d81c80014026d500034b15d78003c177c3000de2b680c0026080374f05d728802a02864c00660806343022a08800a08003353b1c24800e13fe8800d80800b9b00dfd881f008072b30007088234b735a00198408ed0029c0804945024298801c08017bf02bf8080061dc4e40008029fe4003c08d544300002c803002dcbc00ae4b1eb0003a081d25d00048c801a0290a8002808000130800049407029003c656040006e080501b0057c48036080078b01ebf8808408003b906be30801808000713d06c0802e03888c003c0800df302477480300805d5500131480203dfe7c030c,
  0x7a804400180805eb7009384801a05ce60020e3814a4005c0800071080007f0ad68d000608001c91262c0800a094404004208001b1020e98802408000c503dfe080140b56a801303e4ee800c80b6db800760603b4007a08022e107e72880cc0b0470018c0809887006758837608006fbadc244808a30b0b8002008000ef06da3880664c0eec00066291a0000608042c500505c801e083121f000058801c08005574771e0804208ed6f500006c80540827d4b000234801e080094f0039d8803008000a7080014b2361a9000e12653c002470358c011808019970035ac81ac0805c05000b6c815601d7400022080ff8f00516c801208004a307b2b880140800f071a6bd0808203d9bc009ec8dd9000820811933000dd480320881e4100002882b0080040f107da881080221e8003c080010d096ba080780803ebf004e3080501430b0001608ccddb000054801e08002650482e8801a080010fbfab448022,
  0xdee0003e20cd1c4008a0801337007008802a433ee4001a317920002e08580090001d48008239b340064318dec007e0800047045ed081b216e1c4003a080006d080025f147dc900080804ed7000698801e05597c002e081f59d0000908018080028d0bf4c0809c080274d0046088080199a0800f60675c4018a100006b81f738801e58e75c0098080613900426481aa08024050032c8800a10c32c004e08007bb0066d8802085202800c008bfa80210c242c80058080060d2f620880420247ec00180805171005364809c08350770000848036096212b00003080b408289af0000a8801e08010a500a68c817c12e0d4007c043374001e080475100036080029f17ec000a0816ecd0008588050a645b800123b973401d81f800c020408001d3015aa4803e08004a90a63f080160b5b9c00320fd64000d008078dd007f2081be08006a300a73c8010,
  0xb45b80032080013d07d7d483dc083663b0000cc80380803ba7009bfc800c080029308003e5006e3d003a080266f007fe080482b37700014080adf5001a68801c08065a5007d70803c08009e3875ce88024094290009e0805ced000d3c806c081be5300010480120808885000b9880de0801c270034e48298080580d000ef4813e61c6b0006e420fec00580800bb9024b1c80a407be74013c080026b080062f00e7cd00306f3ad4003624ac08004e084323b00030c80c208034130299f8810017ad68004e080037306c18c803e080138b09790081baa3b9b40006080015d3a1b80801a8c764c003608026c9005620800c08079b1016a08800a104604003e08140e90000e880420800fd900287c80a606df0800a40332e0002a080031d977b4c801691d760006cd87ae8020608f7ec0066080003b08000bf4f4111009662f854018a14bb90009e08195070002ec801e08003c700dd78806a0240240032,
  0x800a992b86b48146080574700089881480800853d3f3c881b20804b65008a6480481171e4001c0809cfd000ccc806206b648003c054650006c080020b08002ef0517190180088438b000068819208004fd0119b4809a052c2000360801e2501e54c806c08006490cf4a480080800b936571f4804208001df0e8768800408000b301c50080780800a7b03c5d0802a6ee68c000e3e9da00046080046300c54c801e080032b004a28806008003df0071e8801e0800347b03b8c80e608320e90000508318080059303082080a8098710016808009230088408054971758000a0885cf300006c804e0802221021eb8801a0801d23008464800437ffbc0012080eef1000168800808001190800269018839002e080dabd00138c80189940ec006608003a9043260802a5320d4001a0842845000238802e080340101d09481623e99e8036808162a3000578800a23193c0002080065b0979d080240819085000c88802e08004e1006594802408008330034448036,
  0x800cb30096ec804e0802ce3002080803a080052f004f2c80020a7468000408021d7059a00801e080336b027d2c808c0814ced000d9c800408000c708004cd01e23500500804855044404802e8ab928008c0a12345000010810e11d25c0168080654d0053b480300800397334ea4806c0d2cbc03401fd7fc02724b7528005201cdf4007208010030bda80807e08001c10a38cc8002160480000c462e980076250df400269acbd0000c08000830800827022af9007005a85800366afb540020080346d00053c800446a844003c0361d4004208038e1011f588054080775f000420802615092c00d00803b5f00675c80a80800e7d038de48072082bd3f000840802a0800aed02024480448184ec004208000df0d56208010d1f9400038080366d0361f080b4109618003a18000118ad9bc80b6081ba3d0004d8801e08114490003d4803603122000406b1ba0002408005510800755004cc901c2,
  0x8aeba0002208034e100fedc802608003b96e45b080280802d71000780802a13cdac002a10c758000e0801849007b4c803c0802fd10273ac806a0801da7000d50838a02b854008469999c01f208058a90011d0808c15e398001c080187d004fe0814008d9fe50000208096080f1d500016c820834356c00180800df300162c801a08023d500920080542d21c8001008008517809788056080415900158c8042080074f0444f8803c0800e6b02c290801803a5e00004a6b9d8005008105430038988090085f18000a323a6c007a08059b301b73080467d8434004208001151df880800e0802069019d3c8024082634700017c8018162d0c00d6b84c4001d00893b8f0000208226080e0f30012e483de0800223010968802008049630235b880420399a40160032784000c8782ec0024080003d08000711638fd00620800529007910800c08019db0248d880a002fb98002c16b9400012,
  0x865b430000cc80320814107000760802e08001bb080089b00824502d608006c50527e882040803d7b01581084fa08000ef3ba67480040805b7900044480061e0888006208007cf006424804e080007f270bc8803c01bfd000840801dc50195e88010041478000c08004a33f1dd0804a49d3e40012169ca8000a08011e7005e2c803e650d5800064a270c005a0804f190047688040080051100388880060810d9b000b0480cc080065b0978b4800608007d302d168802608030c7007ec480220800acf00abd880384436d8002a4ac7d400f4380e5c008008001672e3edc806c26f14c0048080008b0b1c5c8426076fd803c049e748001c0807321001dd0803008000df3533108008080c4cf0001a0800a0800c41002cf480060800d8b0089408012069cfc00120800f0b4a7b5880f031b07801202902f800b609f68c001816c07c0028080bc33001dac80080869e7b0000a4803a0803b9b004b788044,
  0x67e6c003c0806745001be4800208008ad0044a8803a04e00c0018084859b00039c809c08020ef00102c801208054710031c880140811e2b00074080240b063800220827d2500018c805c21c71c0004036324001208034910009308006a3a664006e8d1618001608286a50009248014033e3c00b20801a03094650802a08008c3001f2c80125204e8003e08360430000dc801e08000b502ad00805408001f3080020b089ea9018a08039950010bc830e0801979000d4883ba080033700496480ee080e9800120834a410008ac806203e090004207a50c0010020cc4003613cce0001803c8100042080080502a804804e0b94f0006c3892f8004808f19010000488008084f9d50000c8803c08001cf8fa8e0801208002d70b9cec8018129f1400120d06d8000c096db0700001080060227b4001e0855373000238804284e3b4004008008298d855c80d8080010f5f852480a8,
  0x263478004e0818ba100009c8060330d14004e1b6e4000740806e7b0007d88028080016f0146288038031ce8003c0ca0a0003a02dc240044d883bc009a37dc1000720801d5d03c7ec807808c0b5f000054800e0803079062a8080b40329180094080313900267080140803857004a38847e0507e4024e05b450001808016090e7b0080063f5714002854261c001e080360700340880a85736d80072819ec4003803942400ea0809f910023908064080049d89ef0880923488e4005eae1c98003235197400460227e8007a082df970003748030c0d6c400160231a80090636a08003608001b170e204c01e0872faf00015080060804a81000bac800e0edf98000c0800d4f320510809c080358100e128802808000b5080036d09ffd904be05a4f404ea033288003808006ada14ff88010080010717fdd88038711f38000a,
  0x801cc90223fc8048054efc006c538dbc00060801ead009e0080a608004e1010b6c806e08034bb000b68803a08018d7025f5c800c56c3f400121775e800420800a4900ac7480124ed38000443a9f58005e0809b770009e480e403e33401dc08003971c90b481321f27b8001eb17d8c00a60807a7d00d6b083f20806f8f0003d4807c0368340182082c20f0007d0800a08653b100003c801e08026590010e08002095684000602f150002208002e7010fbc80484cc914001a625c2800220807bef005724802410000bf03f5ac804858fcec001a08072ef00d358802208005e74595f4803e0808bbb000248803611fb7c00040800dcd128a9c80080809d9f00017c808408001df00a024805208001af127548830008088910075788098083f461000478844a08081c700b3548010080078b13c07480740332bc002e0bd7e0000e08007ed03e174803608015bb0069f8801e08000ad400a548052,
  0xa8ee680036046be4005008000fb19bbfc800a7a116800300840ded0002b8805c08058d30003d0800a08196390007ec81080800fb300d74c8018c847d400f2027c880006130de4001c080329901e18c81584ff8dc00de42d77800280800137013ba884280802719002b88804c026c10003204ce5c005a04f3d8005e09cc6a300000c803608006230035d0800c0809af3002e08803c01e7e000261e35ec003a080049d029d60803082a580002427dab80044080010f08001d302d831006069af9000340802b9701d358803e0802b6900604c805208002411ce31880780801c73192018813208047890010a4817008ec1e300003480520802e37026bb0802a080a8c1003bac80020f3c08000a08003fd092a84804a0465d000600800b2928031080dc0800043080004903a33900ce0803a2b03c94c80f008000ef01104480e801df34031e0800641086d308084082c75300064880bc197e90004e,
  0x71c880003653aa740042080041b006690806209124c005a080070908718880309daa08005a0801e070561bc800a0af0500032081551100017c80be08007cd1fa8b080c604253400c2662f00008808015050065d0802a0803631004bb4804e0806b27000300819ed0a94c025a0819f85001930821a0aef6c00140803383019f1c802e08002c513b8888002817cac0046080012504bca88072080352d0249fc807e0322f80072080850900294c80123022e000140807e35002578807e094384001e080010f9b3a80801008012df03222080440820851000728808e080981500432c8044c21f94015ca251d400120800d1f01106881420802a4f00c77480b40bdeac00aa081cd2d00093881bc08ecc8d00002084c213187c00104c4fac001e022bc0000c045678005c080144d00cd90802e08000d3080024b0cd0bd000e379d38001c0800089080026b069b4100360802e9d01914c8006,
  0x6b44f0003c3c9cb800ae0b207c01aa4eefa8025c491490001801cc20002a08000bf01aff4800c17dffc003c0321e401aa08079d900c1c880e0c405f8004608007cf33513c80b0cb6ef401da2d33c800480a923490000088054080283d00bb9080164ebfc4000e0854c5b000098801c080824f005f7080240812193000108802a08001c100cb34808a335ee000180802ccb003330805008093d70066b0802e08001c903ae0c800e080833f0036e8808a080d09f00058c802a3c5e7001780420c003445928080088047ec803b42598c000020806d6100132480720562b800040800407270f90803e09f970f00001480160552d80012ba309c004a252b3000e2080bf6b002d3c80080db28c00ca048558005c0802527007b5080300859cd700005080180807825000f4080061bd6f4005e0800e7504c008800608083ff0003848036,
  0x82c8910006c885700809497003ea880a208246790005cc803096706c00045282f40074c86fa4000a08115930000f0802c08004cf05b44880040829a2b0001b0802a94758c0018022bfc00244dd12c00200855e3500019480e45f7634000c0dad64002808001910236dc801408074e700322c803c811844000a081129900012080440804f87002f08801e2cd4cc005208000ef080015d1c0ff9006008087a9000588801e0803b9f0090b4800e08000c7080025f0160a1003a08009eb76410c801e08822c50000f0804e02639400f2,
]

theorem S0 : RSFrame.seg 52999988000000 52999988998016 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000410414400114500114010514104000414410014514514104004415555514014555514550514554510515555554555555555551504515551515551555515555555551555555555555555554555555555555554555555514555555555455554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999987991808 0x0 D0 7575 = true := by decide +kernel

theorem F : RSFrame.finOK 52999988000000 52999989000000 52999988998016 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000410414400114500114010514104000414410014514514104004415555514014555514550514554510515555554555555555551504515551515551555515555555551555555555555555554555555555555554555555514555555555455554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999988 * 1000000 ≤ n → n < 52999989 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999988000000 52999987991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999988 <= b) (hhi : b < 52999989) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999988 52999989 RSData.cov b hb hlo hhi
