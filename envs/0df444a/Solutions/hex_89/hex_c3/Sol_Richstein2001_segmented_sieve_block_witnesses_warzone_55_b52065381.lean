-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065381
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:01:47.657853+00:00
-- url     : https://prove2.me/submissions/6e7eb0ec-bfa5-4f50-b756-19d5b0f17d8f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065381. Every even n in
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
  0x8003f1020838803e04998400822a67680044080b663000d108096656aac000c0ba11c7000004803608009ad5bc180808484e158004848b00800060802d4d000854801e01a920004c0800a67007758802c6ecbf0000a0ac589500000c804208000d308000e53b0989000687b6940036080011b01d8e0807ec64d64000e07170800360800e954e491c804819dd2c008e8fa9f003a8080064d00a7a0849808d33e5000030802c0800dbd084f2880347788f00014082fccf00084880660921140016d1283000080801bd70043008006081d3110001b48022080085314a2108066080a603005f7c800e101908014e08014330e45c48038080188501a59c8028080047f02202c80324cf0a800180e1068001005f178001a08007eb0562e48006080fcfb0002a8802208000591d94b480440311fc005a080254b000ef8801205e40c00340801169231e9480421723081638,
  0x9e89c00d808000b3daf14c806603ded0001c080061119bb58806c08002e70076808048081725b00069080180804c0d0006c08006080144d062994802a2683200038077990001808b0c00124080001d16579880ae11a27c015008322a50003e48042590808002a08038cf006894808c082b03f000a54810c03c654004a0495e000b2138ce4001e08001fd01d1c0838cb4b428005a08045d902ca4c8004177b1c0090080141b04da9c80e6a8d480005208000ef0800101480e7d00180805579000e1c80560800059093d0081de0806db7002b44801e080d2e9001548800e081b1490002b48006080c7cf00016080060800b5d2b687c803675a1f80078159c2800ac01b120013e0806809018474802408003cb00ba6c80aa080c1190021688012080055700fbec801622a0e800268e267c002e76677000680803d73000f4080784d3dd000462a5e7403360805d6d009f788210,
  0x6bcbf4002208000ef080041901fff90024080026500c00080540802975001638801204617c00542ea634005408075eb0009e4803c0805d5b005c7c803603ab0000b60806cc700137c803a08033ad026be080740803c350009f880420803afd00065c800612a3b80054083bee1000100806408024d7016ed8803008ba09700001880200806b75000238800a082d0ef000aa4800608000170eaee8816a95a244045653fa8801d80814ee500079880060c51fc000e08005ad052ae08040048de00038416d5000a80800b290022a0800a0800ed1001134800c0c6114002c13ed9c00820800a390064f8805a0de9e4007e08080d7000828802c384f7000220800101080050b01080d00263f9440012008002b3080041900ea81012408004b1498b58800e08126410001ac807c5410a4010a09221c50000108024089c161000028827608058150004c4821608009d9afe7d08004080007f02ce0880060805507034104804e027000007a,
  0x6a0e0000c080175d0026b8802003378800100809c5f002058803e1f5f6400242ec7a400d803b0840012081545d0000d080e80255c00146080109d00652c80c602a2a8001808014cb22d188801c0d1c4000780800301013830800c0801cb701c218802a776394006e08053ff007cb8816c0858b35000270802a13f95c015c08003d7010cbc848e08005090a57b880061114e400180800a93b5c75480ae080b91d001670804c080149900af08805a860a6c0078109fbc001e0849867000228804e08008e1007524801e08000e908002d701ec61000201c424002405db7400a20588d000ee0800ae5006e64801408000471cc3fc8016080844f0046208044036f38001c08522f7000060800e5bfed4006008001f3030ab4809a081b4970006f0803c7798f80098080b26d0014f88024046fa0031827a7b0012c0f3ad803780805c4b000a288018024e680036,
  0x11d270009c080067f01cff8806e055e4401324696280082077a9c0090228e4c00b40800067312a5c8074109ba4014ec3946801ca0800d5542235c800c0803d79000cc4801e707b60001e0297a4004e081147f0003c8801c0800115104eb0800e08008ef00a13c800a08021e90107a08044030758003a24defc000e08002c58a12988148bab838018c082f3a700006081ee9fe4a4005808004d50057e4800e080587b0021c8807eb5408c00162cc8500128080e90b00100080a0b5efc00072082a88d000a2c806e0803f370017008012118ab4001208002f9080050300ecd90024b5feb000d0087533100003080a811418000680b4ad0004c04f4e8002c0800a6f657f40801008002c5007620828a08001f300d304821c0881da500008c81de0811a7300076880240805fbd00045080082326400060080010708002cf02c1810024080125301bda880460800679003c248006,
  0x1c6ac00460800209009258800208013ed002b84804808024f5043d2c800c0805bf3007b14804e0888db100002081feb7f71c03ac0800b2300ed8480440803a4b0017fc801208080a5002c2080240830ebf000428800408054c5016bf0807a4a1eec000a08e301500007880180800b5d684c1880360801c2d06d8cc80783db9b4001e08007ed2bed80801e081cf5d0002c4803207dc200088080299b0134d0807e080017b034f4480361750f8008c0800acf060a10802217a48c00140800239013514802e0805f3b006678801a03f5d40078084c25900015481420800595b5a760816408099fb0018588078080064d00a40880400867b8900010880b440134002060801c2b02033c8030140dec00340800b9301110c8054080015108006ad015805003c09a185700000c80065a4ec0005c08092150022a880d81f1a6801a80801835001c08816a71442400302be34c008e100003d054c48801e154494000e080010f00fb208028,
  0x8060730049688024133d400020080006704088080480ab1f000427f0024002204138800145f3900000608034af02c57c8010081be35000354800e08071cb000b3880288910d800902066b80012080003d06f054801e0806dcf000bb88008081173b0047c8800c08005d15c65c080220ae2dc008c08038c9002294801c0d493400481c53240056080050b03c910803a0419f401ee033160013808139870000d080100800cb50022b08774080015b019ab8800209f6bc7000014804808015c50049dc801c9af59c003e080ae9d0004a0802408013912e2aa8800c88bf8000540801a350089c8800a080679100429c801808287fb0002048024080357b03abfc80060b07c000081e36700006cf9f14002208069d3001aa0801a030b14001041d80400122449f80032ca7f4400d601d478021008005650830b8801426d5900046080bee5001e3c8008,
  0xa1aa68005a084cb3d00003c804a080378d0115f0807e09533b30000148040119d0c0014305eb40046080be25004320802c1d8588002808001cf047e08807e08062fb00033c80080800e4b02746c801c08000ad080025f0c993d002c083b43b0002ec8058080115900ccb4800608010c1001b6080c808023ad05911080160801f1b073f8c816a082fc0900049080de0254d400cc08002e704a9b48130080004906c81c823608021e50006b08310582f300020080ab9d000470804034b1500002084e035000154805a0800b3f011378801c0550e0000c080010101c458804e57c294002a08001b7009ee8801433e230007204673c001e0925f0008aae9f1c002e080294704b8a080022092fc0022a24ae800180800ad90125b8802488b1e00050c40600000411f7a8000c08068e1008160803c0631c80494089df2d0000408300080018d080080f00d341003406c16800960800cb9001d7c80d2,
  0x8237400360e3da8001e08061c9007a34801401d56c008243c620001a08002391263d48006080043f0236e0804e0802fa5000754800c0800f0d048bfc803a080b435000738813a670ba401966c868800062991fc0014080f04f0003a48040080074b0057848056080753d003b488064085cecd000030807e080267b003b4c800209a25c1000010803a0812e9f000384805a082726500043881ee08000f1030cec83c402c7b4008c0804c8d01e58480a6080004908000c550d301000e2ab9fc007c080049308006a3005fad001e08006d9010ad0803c080010108008db012979001ec744cc001a0801da70012b8801e03772c005a080564d0012888024cb443000301ad850003a0805f4700d41c800e1c59200036080dc7b0002cc802211c850000808006d32015208004284b980012471534006e0800b0328f418801c080028708008f900726100f008005bf0029408018080048b026a308012080153731f374847cb3b9c401ae,
  0x52e468008a01da24006608fbc8000c08000c7080047f03e40100120805abb02e524800c086804d00008480540814275003b7c801a080116900a768802808009d9002e98802c116ec0002e08092c3009ef480269f59c800ee08000fb080015d03413500e40a85af700000c802006cc140630087d540010d1dd8c001801e75c007408002a50292fc80540803ff100104c824c954f2c001c08003770bd2f4805005d5d4001c0cdbe4000e08028130692b0802a0855ec0012080582d001768801c08003cb06f900800208003ad02059c80340800c5f0447cc80300ed84c007e9f6fa80048055cf800621a35cc002e04b5e80018068dd8002008754550000288048d34788002e0a191c00180807b5f006f0c800601e3f000b07013300028da76c00384080253d002fe882720801d35002cec8096080017f0a1f6880120801b47015cbc801810c52c0070,
  0x80064711a9048076080298f019db8803c08000bf03e3d0820002689000a808071c90089e0801608008bd00eb1480020399d0001c08000a708000e901baf9000c3fe52000568a3db40052080118301a8b08002080279500b7a480ba04e2d8009c081192f001520804e080048b16c9f481cc0800989231b7c82780803541007054805e0804243006d8080060800aed0057fc807840f3d400080800a1f00be9c803a080007108000958b65010102080139f09c5c4806637f410003c09c97800f83abf6800400809c7f008388802a02541c00720829c99000210800e125e9c004c35306400560845caf0000b0802408013d900192880a00800d2b0660a8804a080a5e3002534805a14ad60009cbc5a480210080040f1c6e0882be08264130006f481c2080f4a300327881200a8538001e7725bc0010080079f0091ec809c0802047047a548014080028303b59c803a11e48800240859611000030805409c1c570000188018,
  0x802d07002d9c806ed1f648015c1d84e000640802fdb0045d8804e06ef040066080146f3862b0800e4f02ec00044d816400840800b3f008994802a11c07000380800b93006380807008368470001e080120800581011754803e0806e290082008066832814013208003d1017ad080280801e25056280802c0832a11000878821c0805a0100fd90827629169401200800d4f002594801608043330055f8800c02688000320648a40040080003d0e4654805424cf6c001a050cc000b408018f5005a688034083632f0004b08036096a47f00000c8054266274007e08001918c982080d2af6f5c001804f2e4001e08038710012f0807a15ece4000c39686c001c0800eef1df574800806766c0034080152b2347a4807218d8900540572f7001b20802011004234802a56951800245d48500018021280006a0800e7d008b7480180347f40074,
  0xe9694003e2c8c600034083238000c08001df21ebe08032422b940024044264007008d36c00b4334e3c0276051fc005480471b0001221e4ac002409b11c002a0815127000eb080b8080064d0a5300803c02161800260805107016a0c804e6816e00004078dc80024080bab5000a5080500345d00066084804300007c80160800083625c9880120803d3f00072c800284b950000676285c001c42042c0006597e40001a080346900094c802808000f1052a94801e0d54800020082c10b0004408006be895c008208001671fa370806e087b92300002c802a080982f001400808e10000650465cc802ad1a2d0001a0803b71004a748064080078d093c24805a08263b10001e0802608116dd00022c80b4080012513f5ac80c4062d3c01a00816a590001f484da080e1bb0007f080280801021257b20805608007733f42948036080394100c488800a,
  0x3c9e58000c08044f900def0825408002b30ffa7880400803095048b8880748ef8a0002808003b901149080080801613032840801008003fd080056500a7a100860803103004cc4814e0801ce10d40b882c621b5cc0030080085901d9d48046080058f02b980800808035dd037f9080ba0856c3300025480b80550d4003608833e1000120801e08053b9004e24800c11435400180803c17002514802a03bad800206f95d800600801da5046d18801e080babf0003f48016100006d1582e08008d1c05000de09586c0106abe0e800a80800edb0d64e8815e0803701000dac80b40ff104002203c150004e27bf040014afb0ac00280800409131124806008004272866d48356080dcd5001ff081de08003f101593c80c2d1f3500012022034000c08000e9426a64802e080001d08365880506f0ab8001e08011e70011e4807602c7300068096620000a0ca08c00c80734540010,
  0x43ad34005a2d58f00238d4cdc002b81a805000020802e25001964804808433790003ec801c8cd00c00f008000b330797480e608036370455d881182105e8019808050b70040f88068080d77b000148803008995f9000028801e08003476e512c808e08009d90b25908008279b60001c08030fb0032e8802c0800a610074f08006085c8c90001b4800616119800060801f0d000cbc8054080189b0044ec801803608c0022024c30008c0820275000688817808000df080035909a249047608700db0000dc80a20803c110037e88016080c3c7000204803c081447f00354c801a080002b06d600804606327c000c0800599bd921c802ac53448001e08001a50441b480140b02540036080da15001b38802408006a314891080122f7bfc0012080b91b002968802a08019c7004b44801636ba48009e082697d0002ec80d008000e9091c4480f202d0b800d8080553d000368801e122d9400340800c9100837c8066,
  0x80042d6d508c80540d09c4000a08148fd0001508020236630002a6ef96c00ee08002b3431e8081b007a0a001280801d3515047080964c6c04002808011e703f5dc800608001e7031ba88014dbb9e002220265ac00ac08000836237e480ba080015108002e707bab10038067460012c0a677801f208068e100aa9c8010080017bc114cc800c103704003613cbc00072080184d0092c4800c08db1c00200c1634001c36e7b4009e8a1fd0002a093d255000014805e0321000036080279d00bcdc81320802e57001cb0800e0800c4100386c802a049840006608005d501c5ec82ee080011502231881600800cf720eb18817608001a502c86481cc230c64012804f264000403d8cc0002080811d0013d8803408001330ccff08092068e6c0022080038b013b488030080109327ac6880f008001750c7128802a080002f2628e48008080e7e9000dac805a01a0900036,
  0x801c2d0022d0802a0800a610071fc8004080dd8900386480260805e070021888034080082316c4a080360800e7500ca148014ad57fc001001eaec007e08000e301bf30818e080028757660480540801381002a7c8024259b7400100800aabba6a8c800606c5e8023c0f61c0011808034010007b08024bcf928000c03a2f000de152a54001e08093dd00b5f8805c67088000100800bb901d2e08012080d483001dac803c1b4f44005c4b08fc0018100001d76aec4800a08f1447000018807e081e24100099c80e00631f403240c9e74003c0260140070218004003c0a6be40044080061f0fee6c808808686d50000548056082c5eb00005081e408005cfa31c2880420802029092e8c813826379c01aa08013c301692080600224a000189c02d0002c8fd038004e08068d700a1a480520492480006036d74002c0800347028e3480100806e950113f48074,
  0x801e4d020994816e17a348003c156ed0001408001eb00c45880060804997009bcc801e2fbe2000060814ad90000dc8030080481d00102480480800493007ef4804e08000c5080010f018db9003c08e010000c08000b3080011b0212790084233f300024145a68004c08ae08f0000308008689380006440cf980062080013d7936dc80c6be08f8002429fda00024080396b064a788028080af090006188032631fdc001e08001cf08001d300f8490064080160f15ac208050026980009a20271c0090082be070000cc8354028b54022e050148001408020ab016f0080062f995400121efd30005808000e9015720800892aa3000040800a7f005f8880621079e4004e087ea800ca37f17c008608002ef0c3608801802c4b8004c080069d2643c08092080085d5d80cc808e08053ff00030080260803c350005b484320ad450002e09b424000808bc717000074805a,
  0x801e0b0e5b9480a0d87b84000601a7c000320244b400580801d7d0023c480686bbe34002a33512800040952800002080082165b59480160802501001cb08050080004f03a9108192051f4400580820cd70011f4809e08004093624a08256111144001a080006d08003d7020ec10018056750005401e7e8001c0b6670001e08199ff00047480209af00c003a0803cb50003c0803e080059900b26c803c0800dfd009d9c816808023b1001594823a082660500036881060806efb008c048128094f1a7000014801c0810d35000c9c800c08053ef00c594804e17d0c0004202f46c0060080ed410005dc800808011a70060bc8070031b3c0002080152900ae588084080011b15f1008018082c4230000b08016080049d36888c8020080051706a71480a80f53d4001c03561c002009cb929000014801608004c1ac09b080380800a9900ca00802e17463c006008039e502432484087e5eec0438,
  0x1f48c000c04b784033c064d0c002825397400862e59b8003637970c002e080d5fb000f308024195708003c080061f766a10808089e8500226080188512fcfc800608010210174d880600800209039a0880aa08000ad01ee2480ac1225bc001208009c700ee9881b8080020bcc05388090024818002425cb500046080015d02538c800221b68000340803bd1000558806803a7480016036f9c000c048c6c00420c1080004208016ed168a44804a0c00280016080009d080036d039ef5002c6955cc009c080052904cc8480ca0800d0f0058688012080d4e70001a4805a08458570003c0804e0a5aec001a080198101663082da08000610800337068095001a308ab8003604021c002408003fd00e43480220835b0002c080213500215880e208000df02dabc803007190400600804b6d009edc80b60cb548001c04d73002ca4a02bc0188,
  0x66ef0005808039ef001e0080d20801c2700137480266438b00016080074f00927c80c8019ce4002a080039700620080420800f7f0015ac800a080082306ade88006080298f00b994801e080025f0725a0803622c08c00144d677c01240801c1900209481e0085f5c022834ed14027c080023308002b30095dd00600806b5f000e64815c0739a4003e0800d85001088804ebf3b7c0042080b947000518800608b14a500004c80366435b0000c246a580036c1883c00220818e03000a98801a0a1b7c00300802719001ccc806c080577d000e9c801815c9d40004088f00500002480aa03763000340811a5f004b788054ba52e0007208002830065c481faabef38018474670000840802b6f04d688804208000530c2cf480b6686c78000c080028305335080600800aed0e141080407385d0008c2044480004080006704701081646a85f800280abbb8001a,
  0x80062f060eb880740800d210014008016141bac002408005d5016cbc80241e5cf400420378c003565b67e4006a08031430300c0820c08253c7000358815a8e06d40026d51778001608027d102e2fc80660dee1000440800265013948807008011f5003af8800208011e70c421480640800c830012548008080048b01ae8480300e0c5400c00afb4c0064080028365385c81100e6c0c0058081212100372c800808004490301c4802a08002a50762b0801e0800c736b3d7c801608041650008888030331428005a165714001e08242e10000a88030d80888007a080332503770c806a104d30002c08017cb2509d8800608001c959a134800c03355400ac08023c900450c81140803167013f2c850c07e11c017e02ef2000120b5644004a0751580040080453100fb2880541d6c4000440800a490c7178801801bc98003621515c001e08197690001608018,
  0x5b5ee000423b57e401c019d8140230122fbc02100d012400d0407424003e0802047027740800c085a6f7000038801c08001af29739080a8080009528bd208036082ef5b000114801208044ad0422708002080035f037ffc809c01dffc005e080079f801258804201dfac009208000830800445098ab100b83db600002a0800ddb2a3b7c80e60808bf70128e080820653c40078080241900fbf481e00801693019884815e080130700acd080ca7664f400506c75ac007806e15c004e080006d080010f02f03100780c65c000040807019017da880aa0800df32e493c80ae0252f8000a0823a590002c4806608083b900958880e0944b58009008003f1090b0880100800a6300961880080de09800ac08000a301d34080908d8ca0002a08165c700254480720800283300a0880420800e2f11324480020800c5f001a6081c20800be1001cf48084495b44003008001c1173744803408057b50016a480d2,
  0xaac24000dc0805341036ac8842e08191b90005d480180b512c00ac0cf474004a301bb000048bfd2800440800053080006b03db81000c080d75700012880420807d59003ea484140800239010f24801c080017517df54806c0801b65007dc4801e3a2810002a08009a9001a7c807808000ef47d3e4800cce4a2c001408ecf8900005c800a22f8d800060803e0900a584802a0800fb300d818802c08198cb0000e080420637cc00580800d81704b5c801a0a7176b00000881ea182a3c012008002dd02855481d60801bef000f88807608d286f00003c8012080033500c4f8802c41999000a205231c000a08003fd028638801ac665ec00a00805117000384817a0801bd10010508270080092500c630808c188498005837318800320801607135934801c83ea7c002a158f8800440763f0003c158228001008006fd005da880380638f8003c01c750004e080051b010c4c805a,
  0x85016500016c809c080091dc2a4cc8046a010880566755e540072080016f0182f88018083a62b0000f8801602ad8c00020233c800129fc98c000a08001a3575ee080b60b8bd1700000480340801da700360c8078080387100addc806c46752c0038080105142426480163a75c800bc0802ccb01ec1080062f269c00b80609cc000e4f0ef8006c0803ff1022240808204743c0458080055d74e1ec802408837a1000134803c0e9314007c0828ac90003e48062080f5f90041f0804028b870007408001330c2c1880306d5ed8007c0800f0d0c2490800c0c23e800ec080121d01dce0812a080189d000bac81aa080fe6900010880240806f9d002c108048084c04b00006080060828b43000534800e04fa68000602ad1c001e09bc55f0000108054080dd5f000e68803008000470347d8801608023bf0a70648008080937300e1dc8012632588011e080c2cf0024e4807e1b4b300008,
  0x1b141001e21c1abc000a0800b65053418806008016eb0028c880b6080bce1000f4c8010080052900543c80320d8538023a126f6400960804945022bb8800408033cb015de08032080014b0654bc803c0d637c006408080e1008d84800c080006b02a2f48006085eecd000078805c02d3a0001c08002ab0137b8800e080065359b78c80220943c8000c083a5230000f0800c08009851eb95880120816d8d000564801208001f31766d0802c0802bcd001f7882ee0f9854048024c67c001e0804dfb01a2a0807e03e9cc00221261e000060801f9900a7948078082561300021c806c08000ef06d14c807a080065b004588800a7dbd4c003608d5d3d0000188042080015b0d668c803001f8cc003e5dbd08007c080001308002f5301801003c0802fed01201880c2083514d0003f4802a080232900db10804e08005150030ec8084080112726baec81660803f0d04b84080ba0804cf300068480f6035ca0000c369078006e,
  0x80100304c624801e03a7c0003602674400304a20cc003aaf0980005c08016af023f788016080adc300246c8030081aa5500012c800c2728a40002080669b001820802e0b735400200d2e8c00060e055800220800f3101a2ec804408053b9001964801608001c1950b80804e029d240030787fec007a0800313074590801c0801eef00bda8801a0d59ac009c4c267400180801a0300423480300810c3d00092c80c608003710bb03082020803f8b0012b4859a1b50e8001a37adec0010080624101ded480080800ceb00691c800a17d060000e08038990624ac809408002810ae98480b6083dea7000290806001a8f0000c0804429001fb8809a0816ebf00024c804a080a49b0003d08010024e7000060804243000bf48020084b88f00007c802409201450000448018080263f000a54802e0800d8737cfb0802c034f78007608020890010a48008081551b00012482a0080ae490020e481f6,
  0x2e8c90006c080002b08d588806e78586c000402bd64005a080118d001980802008007e1005cc0803c3fb9c80010080103d3a5408804408005290a75a080540afa61f00000880340664b001b60801d39063d5c803e01ca6800880802527080ef8800808014e7014468823208119ad00182480c60802a1d00b6b8801e08010c1001ee4806e080058f002e008006080360500c4b4806c08047230244248046080040922a6d080626bb304000c07679c00285b2d1401162f3fc80504080add10002b080040800e5d0040f8801423fb00000a85101c003c9548ac00541338cc005c0800f53004264801c08018b90023c480ce023cc000c42a6438029c730180000a05f3c4003c0800a8b005184803e0edda8002e0801459041a3c800c082caef000054800205450000040a4c880018080121d0d41d8802603dbbc004e08079af00116080520800259081114c620,
  0x4c8fd800320804fbb01057c80700800d2d037af481e805aa3c000a0800065030a208012080032b46038c80666e82f00062080834d00021480460802a89008b20805a08008ef051a1480200801cb7002ecc800408020c3000984801807cb8400840862a4007208017cb02191880b0c0695800820803f590003fc80320800a670049c08016c85e540110080a91b000394843601b3d80024080261508d840801808003df0114f0800c2929c8001a0802fab00152c80303738c4003408037c9005154802a0e4ee8003250aacc0016080033d019cc880600801279002e6880207f6898001e7acb1c009645ce900070080001f1b2d908026cf208c006c24a07c007802e1bc01b00ed514010e48dac0021c085fc5900014880ca08009a90022bc801a080001f0ce2c0805227ac14002a026538009e039fc40106229f8000e401df2800e4,
  0xb708c006613baf0002837e7e0003c0801b65005e38809e0badac05202bf7dc000e042f50002e469b3c0264b2dcc401c4080d4930003dc803c0f1e34002e0807e670013b080a4085651f00008880241c28c000704d02e0002a05568c000e08012230f6f70800a01e93c000e0800097080013702c841004608032b700098480140800cb30021a480a01162bc000808000a33fefe4800a08bb831000078800c08026b3000930803c0805beb0277c880b6102a7c001c5d9cb4002a080018d98766081fa080050320a0948288a813fc001608001a5013dd0818e0842dd90000d483a26990500060080010106683080a608085a300099c803e0805e9f0051e8800a08b70b300005480120805ea5010950802a370074000c08003a100d5b4803c098a0c00180806d31009f54805403e00400120806539000c3080128b269c005608032a700a76080242042980028,
  0x5711f800480bc608007c08001b7054d2081380801edd000870805a3521f400a40803805003d1c8018049ce40028102c9c00a40803afd000c64801c080077300e7cc803e0808735003e1880120800c1106bb0c805a080113902e9a080a0050460005003020000540804e95000a488006080037100fd0c8018080bd17000494804e0621800076087de6d00003c8002238c3001186cb9a0010408004a300846881960801c4f02156481e00878625000084834408014590773fc80360811677000328800a080106904c6d480b4080a9390018848048080017b025e548026ba2620001e4d5ec400060807e6b0032388022080023901d0dc800c0800185018b6480021139680012077e34001605c5380192080005304961480680e3194001008097b70008f480420803ad500069080bc4d517800060592dc0060080183500134c802208dbd9f000018801a085cb4b00008c8018080836f0006348054,
  0x3e670000864df6000881aa33000a4080029500702880d801feb800283f985800720811e7300168c800608004e1b038c8801e4049ac00363875100020065db0001c08001bb00979880f20841f330000dc81080807b5500eaf481660353e800b0080092307a9d8800c080eaad00028080580895327000030802a6d617c000c082a0b50000e4801e0892ce7000048808a0c0a4400ae0831b8f0001c8807405c8f00004058308001408012790823a080040804d8d03ac6880180803b9f00faf88074190180001809b330002e08005bf048a8c82b21bb790001e0800aed008184804a0807bf10023c0806a08158c50002ac82d6cbcc400060080591b003480808008003a167468080781eca9000480804541004100801e055244000c087b4610000a4808e08017b30ce2508056081370f0000dc801c5fd2c4002c86182c00300d8c5c004e026d280018,
  0x80184d012930801e0800bcf006414800e08003df1b6f68802206c0b4006e025948004006f16800480800655837288813a1931d4011408033d300f3bc807e080178d22c130804e08010391614ac8034080687101136480080836aaf0000c480d608023b1000750804401ff1800340809f610026a080066cd9440042080075702ed7080140813f870011c88022082a61f00020484561a4a68026608005270e660c801e08009a3001d308034289488006e08005bf0bf084800602f9e0008e0462b4005aa92ab00002862de40024248dbc0028709af4002c448a240006080011505a5508028080028708005ab00a14100720800139017754806008001c1027eac801e08007c90049208014080028d011a088046c880d4002a0817e870002b8807a0960ab100001c8162080045501dc6080ea08052b1000bec856270d6b8007a0a0d2c004608016bd00190880381631d800160800115021ad4801e,
  0x25ec003600dfb000114080303b000b5881040809275001b7080481f5a40000cd9a0680016080006704953c802c08006f13de2248004080007108001252f8fed00e66c6950001e08c4439000034806008cb64003608665b100003880c00802c2304eba882520801d4100b42c810606b1480030081068d000768800c08145d90021c08002085158d0000bc802804692c0044073a14000a081a9ed000c30808c08003fd11e568802203e4fc0018154c5c00020800f250592408070080356f01332080300800dcd03c000806e08013c30446ec813e080417b004478811a08bd661000064801e569c08007603f294005a0809ef900c5e880380800599bcfd3880600267c800280801efd0a00c8849e0805e5700485480aaceef48004c0800239030c9080ba0803b5f000d2c801a0801fa50b538880f40800281238860803c5fc68800060800061221c94802c085ab69000224800608013df026638804808014d5008f08801c,
  0x801ddb004d08832a340634002208003c702e80080624fb8bc001208009d90e96d8801c08a654d000060808c0888b0b0000b8802401ca800010080023b0187e0809e0801c9902cd048016080050b2235a8802c08055d9008720802e080096b5afce480140829b870001f4802808000610a57bc801e08802790000f0806208045d900038c80220800cb381be6880022a6bfc012a03f8d00084080092f00c70881080803a15005dd880ba0cdb8401fa080015b080017b081d310306497d94006a08003fb542e50800808743cf00004080160805ca701abbc8012b3f8500068082fabb000a6080c4080065305ec38804a0b5ffc00060e4bf80040086b48500004880e40babd000144f9f480054027220001804ab90004c0686e8009208069c501d72c80c0192efc024445129c002408007ed00398480200559c400e8091ac400423d67d0011408001e7789348804e7fa9640006,
  0x8000b31425c080021948040036d9bf500070304cb0005ca06348003a0800b1b13c02c80146584d4016608001a30708908318080059f01b120804a0854f9500004c8006031600009051fca0001c2c326800620809a7500e984801e085a34f00002880042b6fe0001a080067f0072c4803608100030001008018081941b0000d08054080560b00144880120ee2dc009003579401180801e95009d8c80a808040250005f4802a86ccd0009e7ebeac003008279050000dc8034087e98f0000cc8032081162900294880304f7f1800640800a5700348080c60a7031100000c800e0b80e800709074e801520811cbd0000ec80421c6f90006408286a5000108801abb59ec0042020d50012ccc7ce803180800773049f1880060803085000d5480108d7c440006080085f01a130802a09e754003c0840ee9000054802a0800de5007f5080800803f67002d70806c,
  0x4b6cc00d40802beb00b794846608311e9000240801e080025106e454803e026a98000a080071f07c704802a08001c9d027e0806ed6086400460800cc703604880380801633003d78808e0808c3b008d54800c08001cf008784800c29b55400620804bf100036880a80811a3b0001b88016a5b91c01b60803aa90039308002024a9c013204ce6800a2039cec01ba08000d309bbb0804808059bd01faa08114080024b08002dd03cd99003204e0340072021f5000be0419ac001a8cb180003c4f9b8800f00d3a6801602155f800305b62d800fc08df3a3000030803802bd2000100a6080006e08b9ef700002c8028080085900624c809e1c9568002e0808d79000aa480143f05bc0144060ea400241bd4fc00280be7ac001a08ce9bf00004080101000097080520804e38f6040222080300105f1c081440800a6130193880c806638800f4,
  0x8162110001d481ac034d3c0070082a08b00033c806c02a24c003ec7b6880012868ae4000a080006d0800593020b2100260c0214002a0ce68000941d92380014080146f02c71080603f3f70003008234170009d0803008018430021708016080134f07bf5480060eb368000608346a300008480f62000005c2148081400804d6500050080d670e1a4015c0800e7563e94c81fa855208013808000f1054e9880280803a6703982881f408000fb20a80080c6080033506c5b4800a08006470064208038080071f0369d0801008002510591f0801455f61800b2080083309161480aa5edfb00004080089f91d358803c080040703f99080020a81cc002208007eb2e0818801a03ade4001008041cb01cfd4807803878400aa02d41001fe1451a401300804283002ebc80cc080266f00060c80fe598d200006026f44000a080052f0a3680802c08002bd00ea688034080022d08006cd006b410006,
  0x3b4b700002246ea400280821b090002948002a781780070025ab800440814075000130819c080eaf500682881e60800c6d013b3c80f08f2d3400c00803d75000b9480244e792c002c377f54004e093cb000e40237c8001e3cab8c03880806209014bbc816a0cabc8002e01a87400180800bcf001bfc802c0800db71759ac804c080109100a524804417d13c008a13ee3000040804aed004bd880080800851005f9880420abf1400460801b3100bd7881220800ec3042c6480160808c0b00034880140fdbb000960a081bf00001480340965eff000024800202ac08002e035e44002608016390f1cd0805408023bf00248880421a0c6c00ba0802777006350802806db60001a9aaf7400a09f4df402ba0802d4302d9f88426080408700251c80660810ccd000fe08010046a40001e0959e2d0000248006080023b00a5488080076078000a,
  0x8029650bbf7c80480807f4b00103c80100800623b1c81c806e080266f00be288004080e1d10009908060080058f01527080962a26640152183a4001187e507002480800745101600802e08066890004a48024080010d01392c803c0800503067614800e080011b1e71d88028025818005608002590065d48072080006508004cd023a9900e8080017f00a84881b808001eb21db58801ed54b5c00b80809a8b0082bc80a808005bf0471cc80f20801ab90488a8802e08002f94927bc803c0800943075abc805001aa0400460816cdf0016f88048180ca8059636c88c00240b7d0c0006a93ec8001c434580001e080006b08001330432fd001a08011a72b157080c05be230002a08005570037e48006081187f001b508376080020b1448348032080078b007fa0800a2be0b4004202fd78001e080024b04a40c801e0d7550005a08004d503689481040800b11001e14805408001070800529024b75001e184f10000a080586f00123c8036,
  0x8011ab267294805435f06400080802fdd0353b4800c080e2030001e480102f81f4001801beac0012080159b00e3b880e4075f3001043c3ea802980800c5b45b3b880f00803a03008058806c08000c708001b10a84e1402a04227c0032080042d00ab888018080275f0218088022080008903722480380c272bb00000480722021e0030c0a779f9000008808e0806c5500042c808603c22000900800089080009d01b2c100066a8194008204deb000140848ccb000058802e768744001a080e6ab00129881f63d38fc00321aaf980016217464000e080023300dd60807c080094d1948c880240802ed303c2a08042086fa6700002481280edd3c02440322bc0012053d60003c039ac8000c064f500044080f265004328801e63c9ec0042057718009a08580c000c0874ec004e0801c0900fc6081c2d3de740290a42f84000a08009890061c88062,
  0x8022e103b918801e52cb1c02aa0800e7d005178801408009efd73b40802208001f301da84803e08002a128e88080d0da952000020821f6500035c801c221d9c00b4083b2b5000054801e443d000036056eec0074080b47700059c8064080154100531c805408017e103012c80740f03a4007087003c00127f9050014c080a37900354880c00801da50016b8829e61fefc002a08001b7034ae88054081c80b00060080560800d8b00286c8078094083700001c8162834a60004208000bf02ca8c80a606bfd00044080680300c9c8802a0805afd0082dc803c08002e300cae4804608000c10ed7b08090080114701047080142d9bd800d2b07e3c000a082c9630007b08026037e440016080c7730013988012080546d0134c4801208103bb0000f0801e0800fe90e4534814a2ecf200014b7dec801d82e5378006208116400dc0803b2101ebf48032080009708001b101d5d900346629400012,
  0x1bae4000b808032290108f081b60811fed00015c82b808030a3020e1480248f529c00140d831c00883f36e40062772690001008004430800683007d710164604ac8006608006cd01379c80420800a970ecb18804c080008308006d3022261012208108f500329c80120802fa50095a8803a1d6514005011bffc003042f3f4002a07751000466b67b40086080a6b5000188810008001eb00ca0880b608041bf021a24801608083d70094808012089ce15000024801a08005db00677880ac08000f108001910cc1510342080180700522c80300aa88c0174080009d0640d4820405b11c0014080366d00251c808a080017f080018d01a5c10096963d4c003c080059525d18c800a7d2668000e0f43fc001e7aa590003c0807883012ad8804608001a516e36c81700800bcf001c84812c086c95f0000648016075768001a08008cb00d2d4800a080001f1ddc00810e2093640006080063d00343880c6092d3c00aa,
  0x80010f1b3458800a0802f41001344808c0802ccf01a74480221878a800787460e8001e300c0c0002745388000c080013d041b1080100802f75081090813808001070448e0806e18502400280801c99005a3c808c04ba3c005e08009ad001f20807808000b50aa3108018081102d000540803609fe13700000c8066080335f019db88018080243d00c798802c08002598f9500801268509c003a08de605000048803208025f909fd8480704d13cc0048080017f01422c823a1522e002f4aa5e780132035d240024081c05d00030c802a313d58001a0810b25000e2c80fc03050c001807a71c001e08004fd5b292080540801b73059cf8802a080003b223cc4803a522c3000380879abf000040804e2156440024080046900c7ac801827f4dc0052080032b0ebab8803204651c00240803e09016bac802a08001af082fd8803008cd5fd000028803c0800281080067f00a0f10018080155f000b008060,
  0x800cf747f50c801e01ef880028080d0cd000c7880120828b7f0002948008331f0400160812ea700016880905c4558001808003d10f604880a208008cb01ea8c8098081230d000164808408524ad0000f4806ac2bcf8003e051d0c02f4080ecc30006c48088083c6610000fc801e02d2280086b671f404800800b1b00b73480340878f9700006c80240f46a400d808023a70460a4814408003e51265ac801a08732e5000160801e02de0c006076fd2c005a06bd50002808000b501e5a0801208000df08001cf05a39d001a08002d7006d4880549ab6a000100801bd905d2408036080332f00bafc800c0800f5300b2d48090069c9c006e2b564000d2081119700526482381379ac00060800ec30061e08018080102b0024f0804801bba0003808003d70130108018080048b22ba40803c5a479805dc08042f10028308028081002d000540803c02bb7800081e39c8002e080069d0a380c801a,
  0x25dc9c007e080051742eab080c40841080050a488e800c6094340100001c8160080082304470c80e47f9d7c005c13c394002203a038004277ec2c048c08243401ec081594d0002948084122754003002001c006812ece4000442951c001e3c5dd80038b4420800121742e400600803d7b000fc4800a08000113d2f60800c0800d87007878801408001a301d1a080720800fd90029d48054080199305b724803412348c000c080018502ce44801a7fcb20000c1c2ed8002a080022312c23c80420d8e90001808000c10f8b0080582edf10005a5f2f44000e46a380010e0c653c02b8080011901b5448318184a8c0204080035f00e804801e08074dd00f3808022924684003803fd34000c063a4c000a080671f003660803603fc9c005a08006ad05e680805660ca34002208009710171f08026,
  0x2e1c1c02e2094278002a538224022808013d90b919c801a0806b5700a910800a0a3b9c001e08072670076208048080002b101f10802601985c00160803d1f01c30880980801df9091a1880cc080020900e810802208ac0c001406ba6400063cf5080060081a62f0010d880120818d4500022c80240836b6500046c800c0800bfb01a7ac803c08000b508000c7014e25000a0804ec103abd88002b6c2dc007e08004a9018fc8803c08024050533f08036067a3c002a080a60d002450801e080076100c7cc8024164914005a080ba0d0002a88036080682d0007548006080b6000780800a9310801080660a83bc00161e3768001a080dbc700134c80fc0803d0d00a204805a08003d149eef8802e5e7f640020030f5c00160802519007290801a0a0dcc000c0c925c0004080079f13a25c80a40800f0b0052cc80900917109000044802a08007cf1eefc080540801073003b18800a09a71c002c,
  0x808c1d0007248060080229d0e1f64803c0760840072081424b000148800a09979c300000c804208011c303f0c080863fc43c003cc3ecd400460803ae5002010804a081d3410008a48004093078d00000c800608000df08001af0aac2900180802f110020e880300800be901f6f880300aff38005a080684b00066c8002080333504d12088a608094010001dc8096026ed8002e0815a990001a48050086c2c003401cd4c000c08005ab73be34802608013f9183920804c3a05d8007e08139eb000aa4800e08062d50182f0806a08039b3010a1c801e681c60000e08002dd072794800446ffec001408007bb063c74803a0800443c04fe0803c1107d80008084e8ab0000e8800609df7c000a4aaa98004408002e73a3c9080e208001d300decc806608045f70178e080f808089110100d08070080002f06897080140804d290009388012080143b01159c800401a1b4001a080060701944880a60804d9b01068c80189a9f740360,
  0x80da15001f20801a08000658a6a1c8006101660006a0777540030932dcc000e02a1100016080074f209c7c805608031670004d882da0802bf301fb6c81e81e72dc0016037668006cbe3b30000e080483d01286c80424b5fb000347861f800f01550b8028208006cd04467c80de08076df000be880cc0800313034dd080020805f0900abf480166edd80007e0fd0bc000e08003b308e568803c0199d0000a08000e500fbac805a08065fb00103880320801391004dfc8006136e080006080015100ac548004080048b0e6c34801e0801849001368800e12108400481ff3dc00be08000e3162b40805608004190538f48048081519700011c80a60d43e802000269a802ca05339c0216124a3801901a9fe800f290c43c000a081e67d0018608008044e10009a0800097058344806008124bd00042c800c08005e701244480262f2d480042,
  0x115d94001a081b70d001388803c08076b5011a80800c08052c9001eb8801e0800683014edc800c0801a17024df4819e03b96801c2030db4000a08017230068408090080015100ba6080840800aed009a088014080a6f700bb10801208308710006648012080405d000488802808807d1000168800c080024145e040801e0dbcfc00300800a4971aad480481019dc0030080e13100198c82e819ab8c005a08024c501d13080380391c000f40801855143e3882366870f4003c08001e7036ca4801c3303b40014080cedd0002ec80400801f85063864804808009f5059004807208001d3019ce0819203edb4003e1dd10000460803865017064800c081466b00156c809205de08006689a22c01020b03380004080157f00fa20800608001df33d1dc8008080be9300023c8024274fe4004e14bba0031e08006d30191a48102080154318002080480391700016320cf4015e0801997006e088064,
  0x1fc95c000808006c50026fc80121a5df800460800d3d0062c4801877e0bc0062080015b08001f70219590004a19df000a404a93801121e87cc01b809064405ec0337440038bc702c001808023ad001bc4802e08000e9054fc0801e0800bfb005c04801e080305b000558801e086a2b300015c800808001c901c2f48042102148007005df480008080121d00164880167d8ee4002c080c55f00158c801208412c30001a08024080b07d0058188022030aec008c080c2ff003c74805208024df00b028806e0805f4000a08135e90008b88038080052994bbc8801208d328500001c805e0806c5901fcf8803c13d220003e79ebfc004608001eb0476b88024080109d019d70802004477000960801ec50137d480b40802c390116e4804e0802965008a2080a204396400420e31b800c4d3da90007408022730007a882740849e010001808056080602f01c054813e080103f351ce88016,
  0x231e802820801d4b0b2ed480422b151000540397b80018cae4880024083339b00089080820800e5d002ba4803c0804c4b00162c808a0802c59008460801208002b31e189c8012027198001808001010479b8803c08002cf1a5c50800808bb8c50000a0801c1953a8001e0800d1f0620948050634b4400a60660c000d2080023b8d218480420b66e8001e0802b3f058d7c801281cd08004232c30400244a9afc00780805cc3014d0c8026082883500011080060803e4000a09052ad00003080720801d1b00b4248782089a1b7000028801816d308001808001b1019e688006083a74500031c802e10000c501fc20805a0831e4016a0217d80066080024bd9660c8072080358d001508802e08158b10005c4806c08032ed05a534807a08235450008008028049dd000140809f2f0098988004ac5480003c08004070613688002082f02d0000648022916d40004201b2c40048,
  0x8038570396f8801c08038c50003f0805a0808acb00cd74805c0371e400120800d8d08698080240806a070002c880160804bad01a2d4807a1efcb800ac0800551028d408018a804b0000c0800c956e098880140837333000730802203b19c00080801327003a2480c41d3c7c00242e8fcc00380800313005fb48186080ac6300ca3080161123a407c20800ceb0c2d00802c082ac7d0008788024080006508007c902ab610034082874b00007880084cbe4800520800071899c3480a40803daf0037fc800408007bb01b38480421440300024080026510f8d8800c24a410005a7265ac0012053e08002604aaac00185faafc006ab4ba48001802038800080806c830005c8800c0802ec300599080783171a000100800025080017f0feb81002008000d3080011903e6c100d00800a99026e20800c5bd088002c0800083062230810206f154001608003fd65cd0080ba08000fb019f8c812e0807f6100169084ec,
  0x70198024c0800dc7168740831808007d30a0af0802808044530003c08090080098f0067e0805002938002880800853019e708012cd337c001caabc2c00140803f0b02debc8004a47864000608012af007e788066080065b005244804e08181ab0002708006be344c001e6e3da800305afa0800240800a9f12a680802a026afc003008055ed02cc34802008349d30002bc802808000e9124fbc802a6a3488000608102bf000204803e0801b2f005aa08034025d880032080085d0056bc800a0814cff001c8080120801da70556a480360ea8100068080080f0020e080182b8790011e08056750002c480980c605c054608120170000c8802a76eb3c007027c15c004e4fb648005a27ab54001e0802eb700a3c8803c08003cb015e4080380235d000040c3d68006c323d900018080e7cd006fc08044082a22d00009880423eb97c00040802f83058f4480f2,
  0x8008ad56e5008086051e0c0094bf27ac05a68b7580008c8d7888003c131c9000f0a9309000400907fcb00003082100837e050000f0805c0804d8102cb18804c0d8c60000e0801afb04076c80521f3c20001e1633ec000664dfe8002c08006f70406c0800618130c005e2ae8980062081d7650000bc80e23bc1f000b6094a491000014809409d784100000c804a27d138007e0be2f4009c085b2c0022080c9110032d080200308900012082808d0009ac82ee155890011e09336df00000c80b430f7ec0038084e8ad000104812408158ad0002f4802008018770336f48010080031d00c51c805408056ff0088ec80140c9214003c03257c004201a018007008cde190000188012080040700dd04803c0804d0f0026ac802a0801ff30197e8802a092bfef00000c801a546b90000a0827f590001a4806e049fc0004e08013ff0918648066,
  0x8018ad0dc7b880060a18afd00000c80241573ec00560ed698008e08007cd43e4d4801e08021490f6a20802608011ab07f634800a0800f670012c0800208002770e4484801008022a3028a04800211a0f80040300000393bcd880180957d8005408004430057c0803e031d0c00460800493003ca8803c08000970ebbc0806205618c003408026ef004e54805ad5fba0005006a6c0004c0800067054678815e0a85fc058e0888f2d000070805208002dd01268481160a1c0000b2080062300a80c805a0800a93084cd8800e05410c007209e8d800040805c2f0004e0801a04074400160800a9703c78080a2a827fc001a24da18000408066c5004500804e08000b30800419015d7500140806cc7000514807c08025f700720c802c0c0794d000004802414c57c00585561f4004202529000428e4afc0030535bcc00420803983007db8800e12f97c00600805dc100155c8016,
  0x94909500000c8018c19e3c001e080db8f0004e0801e0811f59001e6c800e080648d016d988088074ef8000c080ac4f0001e08012080e4010008f480aa081fa470000b8800a08054f7000444800620953800600371b80068080017508001eb024d49002e42f39c016a050558031c18ef1000ce08026d506a78c804c036eac0036080928300033080380800b9304b140800a080fbf3000d5c8084080293f01c20c8008034fe400d60800edb1d7a98802c08002ab08005f300c3d100ae4516fc003402d4d4002c0290740028123f8401d05e620400c61686680040080a0610013c88036081270100036c80500800257009ea4806608004c704a06080849fad4800160800137181cec800e0800a7f0093b0804631dafc00e008074e7013d2c815a080033b042e108020080083f258410800a0802d6101fdc4804a080008307bf0880420803eff00134c805208351550000c08002186d6403d801a54c018a,
  0x800a930feb5c800e1aec90005808000c7069000805408016e10011b8803008068e10009188024080215f0018f080fe080028d01f13c802a08016bd119060864801d2d0000a555954002a09479ad0000188068209c6800100801a23079de880088d97480028019d880002336e0c009a9844e0020c11759800f656f6ec0040716b5c0014610ad4006002086c000a0811975001b608084080a74d006108800e081ea430001248076207bd000060805b9701fdf4802408039af0041348030080277f00d224803008000472cdd8c802c08043ed0003448010517df4003c0800f0d0518c4802659230000280636300024082be65000558804e2b85ac01ca080079f005b1881ea0801ec1019e2480180814be700015c802424156c00082db38400a66f4b300086046a6c0126bdc8f8018cbc79a0001e081315d001c3c8016a7df780036,
  0x8014cb00731c80ba13bf50000a08003551eb16c80e4080009d048d2c803c04bc54002c146b6402ee40079800340805a5b0072c0803c080015d318768802c0d84100034345648025a080258d00a90c80a20800b232338d0810044bfb000bc0ca7c8003c060b600040080114700126080960823647000774801e08000e308003970175090012297e940012080130d005790800c143958004e59c01c0098048a6c00d208057d1016eb883900800b5100315880280807a0f001d28803e0824be70000ac806c0800185080069d01550d00587f3c44006608000b508000c71d6da90014d4d5800028027d5000a801e1e0002c08002c517916883f603583c0022082795f0008b8802a0f9d2c0038131294000a080016f017e808014072e48007201a72c003a0801ac91b720080445df278005806d818012e08058ff02a0bc803a065598009008006d90065288006,
  0x80006d03bf70805a0816889000e64804452fc4c000c043054004626f3d000c8d074e0002e3efe1401040809c9d00043481f84d2a6c00b20811eff0037c8800e17b1d4009a080047f012168806608ad0d700003c805c0805cd70070ac8028019ac4007aadfa500076094271100000c80080806971002d148040b3169c006802cd34016808001af78910c8108047d3402be713938000406042000360800e3b00b304802402f0c400560800d0f0031008036338774001002c70c0030080041b032844802408007370f501c801808043f10013a480e68e13500124800088009208007db002fe4812c0802cdb00a564801c0801f4b008a3c800608084f10003d8804e0805df100320481701b4504024c040cac00042fb83c00600800b110025a4808608003fb080047f00cc21001c01e348004808010a504006880207b54e80046080007f01fe0c8014,
  0x801c09049e0c8012080017b1a0b8080720802ae3041f04801a08008712bbcb88012035b84000a224370015008003e5037b3082cc080095905a488803c0c508000300800fbb1219a08072080011b08005a701b2550010080236b0059ac81c808004cf00402c8306080008b046380800c080664d0046c880202679c8000c0800c7702ef30809c30ea0800180800eef001138802408046d30006e08054b0069800360801c130bb90c80220645480014020ce000b285857c0048085c6b7000054805008438bf00010c805808001e7080076d009bdd000e036e8000100800337026ca080120800a7fb0e2fc800c748bb4002c5cac1c004cd1b8fc033203d730000c081fca30002a8803c042a40009a933c54003608001afd4c3a085f4597d680008080010702a69880049ad2e0001abd1a14001608049e50023408020085900001899389000361d15e400065392e80004,
  0x53cdcc06aa2a521000403f735000b40800089049518802455e9c00014080033b006428801830d1680010080017f08004cd0298390096081a0a7001c5c803001f2e4000c313a1c00020800617013ca0800c05f378004e0800ab54caadc80c40800eef0016ec807a0800ddb0064f0801c08014e7034d58802008001d3083ab8801e092db5b000014802a4ba648003a080013346fd34809e08016d300104880fc74e640003a080af27000b3480660800071080010f05028100ccb7f738004e0801c19117324807408012312a00ac80360806b410018b880ac08e0dc700006081940a8a7803ae08187ab00184c801c0801127483dbc8018113214005008001d342a834808410ce64029236a2780008081a593000a78803a030d440014027db40024156f0400220372f000ba049fbc001e0819211000600805a089115f0000cc800608001b70477c080840ed888010a3bcadc0040,
  0x6edca4004eb113e8040c08a00db00006080062654dc006e2f5588013c08000d30a4c4080180814b5b000150801e08067bd008a6c80900a740c004a090be00024088f7fd0000f880960800e4b1829ec8220080202901121481c80574ec0032083fe29000188800c0801bd90b2de080040801c73001e18804242f7d400320c96d0000a08026d50d6d948044080747b0011d48010080c8930012e4801a0800083080013701c7010034861888005ad7b314002008847e5000044811808e89c017608001bb21698884da445304000c08006471ed2f4807808001b1012664802ac1bbf80064080ae9d0003908006b3301c002c08008696cdd8480100982ec006c0804bdd03fa8c803e08eb445000028807c080041b03ca2080081fd990002e080096b00e4b4800e0848133000038802e0a356c00f004fe6c0014b01be4009a0800e170036c08084080076d1dd1688210080215b02b068802a,
  0x76c4a4002a08d80800065abdc4001c087f1b700014480181a84040006043d88000c0a875000203406900016081bd99000444802608012800346f9ab001ac08000610605f8801c080003b0800049674ee10062081110b001394800a080169701da4880380c6658002208000ef014c7c806001b9fc0012081073f000750808402de2800680800abd066278800a080042d01440c81b801cd0c008408013ff15b38c8174c4012c014204ef6001a0241c60025024d1400206b61994003a080463d015840803808014d52ae3308004081482b0001c880060800a670030b480240239c4002c08bd9eb00002c801c08016e1052e2480020806be100e0e08018980630000a0800305013c7480060803b5903c03080240803d03049bd8800808000e50460a8802e0804c2100455480680824daf00065c800414f1e40002080135d008000803c0dfe3800280415980032,
  0x80013701a8a08030080028708002bd0157c100120f11840054085411b0000f4803403f84c001205b87801beba659c00dc080e4eb0000fc80ae0b6fb8032607d6ec02ca081bee70009688030051ab8003c0800a6f4519608030027f400018080007f080010d058eb1002e6c723c002a080ec4d005460803608260f50002f48026a15348001e08030b900058480820c4ed80008086f913000028804608028ed0689ac80689b65ac001008001335c5a948048080983b002ff48032040e6800420b33cc0004080026b00786c8066099690001a0800c91001f7c8066a57910001c08001f317ec3880b6080042d00836c801ca2c5c4003c0801f0d000bf4804808096a10059dc80200805fe3005a44822c08ede4b00003c8032080026b12cd70864e0d4764001e0811a130001e880300802755000bd8800c08012df003da0802e0800f5b00f0b480ea033570001e0805f09001764806c08005ab00d2fc8050,
  0xafbdfc00420645380070064de800120801a6901f854803e021548000c08045c7001690807008063ef007b90800e3f6af400520803a87000870800c0809509001ae8803c65b3e0006004aee000240801a05000df88026082296d000124805a100006d0744f882f41c349000d808020c5000940804008667cf00024080061b540c002407af94003008008bd023f04800608018670039008024273288007a08006490053e4801c08009ef63a2cc80500800fb50f2c9c80be080134906315080c23ce38c01009ddb2c00f80d4e240048287b0c036004dccc000493a7640024080142f00162c801e08000a315ba60801e097ce8b000024801808036610046d4807208011c3000e70806c05caa80096080e42b00021c8066080016103360080ba080022d13c6a4802c11a8bc0046087c927000108802001aea8006a080005908000e3232045004a08065fb001a00800a08009351dfbd48026,
  0x8178d50000b480120454b000200804307000410800ab5f464003eb95d6002884d7fb0023e0f0414000e5ba828002423a3d0003c27722800b8080f0bf0002888122088b7c008e1e56b800143cd0c0007615069c001e08114a7000c788042a0e6540014035dec0010080021d007404812e207370010c02d52801521fc4ec00043bfdb400e615692000160206dc00380802303037ab480340801795029a0c8024080013d08003fb011b8d002a200000508000678139c1002003218000288ccc70030e08016f906695c811408f6f83000014804e0817c63000850807004065000180810b79003e4080722a249c008402a2c4008a11bec0004a080574d0025dc8016112f80000e081b74b0001dc800ac265b0004a095ae8300001c800a0800443053658802a080120d0081e480f8b3ef3c00703698c401ac,
  0x8006bb00bd388148080673100343881640850a59000250805408019db000d888072b182cc002a080258d001570802e08001c9d8129c808a08001c11d9100c03208002230fcaac802a0800623052d78800a238b9c003c0805527032d8480140802d3b00a5dc801c02289c000c080045500468c80f208005a7008620801c01c9f800d286f40c001e08001af08005c901abf900a2082df8f00024c80140658e4002408006f1004dfc8064081aef30014c483480918c1f000024820447658c030008011ab08e794800203797000428e450400660805a3b000620800610b7dc002a08011fb018880800c0800ceb0416c8804e621cf4000408009e303c6b48038b2c51400180af11400583221dc000202c7b00006080040700391c803a08018b3023fd08020085c3ab000190806c08ac08000602140c00881000011a6566c8054024bac0006411d3800441d728000420825e530000c481b4,
  0x80e053000210808689d52c0162080007156c140800a0820027000774800602ece000f2080120d03bdbc803c0800191008f5c80cc08010a3002aa481ae36423002105f78d000389493400004080d0bd0005e8808a080006508000b3025b0d001408c2b6f00001480b8080ee63000da4806008002f90081248192082f1d30000a882dc01b57000300800b150a35f080020800e872208f4801e028b70009008009c703a550800a17f064000e0848f05000380801e0802e9d008b7c803c0800f0b006a6480a808a603f00006480c0212a4c02ce11292002300ded00000a08005cf1120ec804402404c000608006fd002b7880040803c1f000990805c397ad8004608061ff008bec803ec99e9000bea8905400301a3d6c000e437008007201e83c0010080340f00194480120801e01000810801a080093500821c8018080028300d2d480c410752c00e60800175040e2882622f759401a6,
  0x819e2f00108c8134744c9401fe6d8cb0001c335508003208998c00340cf51c002602e580001008034bb01872080060809463002ea48044080059908005e70038b50040256a6400740809b59001e7c816013c734012e0806713002d8880c4080020900ef40815e17ee4c00060350c800100307c8003c03e760001e0800a810534e480ae0e4a38006201d93c001672172800688c8708029808394a30001388156080a65100375c804417c2ac000602fb58003c080022d01b32080a008100b7000ba0800e649c0c002a14d3700082080047f01956c81e60801a2f04cfe080f2080614b0263448024032be40018084e72b0000ac803408041cb00735c817a082428015c081a70500087080300801f9d01713080780c68a000140800c9500b8a8800605309c003c2e1edc025209d4b000cc088c18000a0800241007d94802a,
  0x3129001bc56d0a8000e04210c00963fc250003608007cf0050d480600802a6d08eff4802206cae00008049430001c94ce48000e0801b7f003f94808e080298f003720801446e688007e080524500044c81f23b6e480088108d38000e0f313c001e20cad00004021108006c282d50003c0803e2302767880c8444238007817270800c00813b290012888214caf950028a08164110028ac8036092cf0002e0801aab010fd480420830ff1000690800c081f037000228800608000ef08001f301203d005a0800d210e191880ce0800e9b016b1c810e082a24b0008008030080bb61000260804608002a101c5e4801e0802629011688808a08a2d6d0000b480180d3764001a218ae0003c08001990646b8803008003ad2668e881080a8848016808000fb1242e88052080006b2e446c816264af4000020812c6b001a2c8094087846700006c8048080191b0f21848228,
  0x8001eb023a6c82d005fbbc003808596930000f4801603f0480026095381d00001c804c01c2cc001a1b5440001889b550009608006fbd4de2c801208001af322b40800608e066b0000448046080692f0002e8824810710802bc7fcc2000080cb750001203568c002e0b67f000180812faf001ce0802a38a57c0018087bacd00018c80144bff1c001007c524007808211d50005dc8044086a01900013c809608040250013f084980a19c000581de050003248be0c000c08001070130dc807c080016708006bb0113f50054080f6dd0000fc811601d218011a086c3430000c4801c0800c61047784800c051c240012080368f03642080360802717000c24800e25bc38002e083d6c00180800f5b086cc4804224d87800ae083097d0008c480240d03ec006802aed4002e08011ab000df880ea0a51f1700000c801a08027b3008ff0804c0800b8931ada88384,
  0x44a2840006080a8550005508004080033b0ddda88018043548001418e710002a0801a93146be480580800905003144800e02e5b0006a0802ccf00251480185bb5dc0014032e6c002e08042730511388014281c00004608005f300b9948048081434b0001a480f00355d400dab05750032e0cd40403aa17e3a0003c0373480018cfdc880078a4e53800181ca69800a208493a500035c80120b8ed00010019ef0002c0802c2f000518802807b70800aa0804289000d4c805e3929b80048080063d0e962880180800175015168802408f37990000308032080079d0bc83c80285865540008056b640012081f7ff0001b8805429b700001c021468000603b7fc0002397c18001e080c455003f34809a13c69801b60800de70d701c81dc02b504000a134910011408007550038e88090080503f000fd881da,
  0xc8711800100415f8002606112c00165d7020009208016db001694811a4d8868060c4779d0003608025cf0427f4805408001cf0082fc806402e1ac002c09268e100001c806c0a17a3b000014800a0823f3f000c30800c081b4b70014888048080d7db00094880cc080059f05c9d08038080af5700586080465f1204001208008690340508030080094f2a2d30805408007c91c4a4880140800a3d282500801e0b8242f00000480a8080eaeb004ef480062e57d800345b3b0000120806d61003504803c075dbc007ec6cb88001e13890c002408000f17afa6c80aa080d69d005ff08036081b3890005ec808208001eb1ed560822e64d0f405960800acf1508f880ac0405c000425fdad4001426dcd400a80503ec001608003cb007ff8805008001250dfe5880183f0d88000a08051df0003b4802c01c13c00840800f7f2df01480303c223c00183c74ec0084,
  0x80048b080064d00721103f40801951013278803e0812ccb0018f4804008011a705d2ac802c01fea40070752e4400500803571002b548010080260b0032dc813e08000652584f8804a203b94004c0616a4009808006233466c4806408017a50297fc80b603f0c800c002c37800be0830ed700071480080801597003eb4803a0fead8005a0804ffd000a14804a080033701b380802e1b2d6c001801b12c0012a82850000808004c1013240809a0803029058fbc8038080037300f9ec84320804937001238827604958c0114721e4c008201a220001e080132d06c78c80201390e4003c0808ecf00079c80280800493792ec48006080051b4fe3f08072080266f08b5fc80063c01200038643450005e0801ead0bf85c807208049e7001890806c048fa800980804ce1001918803a086b8450000b4803608010c9009af880300801ab9000fa8800808024df000d48803a080308500bbec805408033a100060c8092,
  0x83054700005c807e080045507c178806c03bc600082042e4c00ae0808eeb001ec0853a06fedc00141fdeac000a0800ef901e2d080149f8dc800400221b800743c7300001c080003b080028d04f969003808008f90254c8800a0802b270374ac803c0800115a2641480080800293095764801005d33c002492fb14016808015bb0013a4810e7c816800500812a730001588078082abd50005988018080010708003c702bb59002808d20dd00001880240800e17010b9080260816ab10000ac8060080128f0012ec800c0b6224001c082068d000da48038080dcd300799481f2080018d332da084f20800aed01a6fc802e943560000e080357700276480424cb980001c0984d80044080079f011440801c77ea280050080071f006988801608006fdbf895c802a0807e290001f88002076064002e088343d00007880a808097d900190880ba081bc3700020480621cac80006a0809c9700027c80140818d690000ec802a,
  0x5ea04001ad5fcb000420800dc7002914803c08004eb4873b480228aa410011c08663ef00014880e835de5801e808658c1000238802a201fec003602a6c80004bd83d0001e01e27c003e08003470e03388030023468001c083b47d0001e0801e084067b00003c804e080025f02d918805608007c9009d848004080640100233480140b1c040072080188506f2a8800613d5dc004001e354005a0800cbb00dd58832c106930002807fb60009244b7a4003a080916100a27882900a47e8b00000880760a6c74004404b4c400820805c4d0004b08036080035902a7bc804e0800c7301228880060806971004f8c807a080669b0002f8800c123a1000100b1b10024002ae7000264c8814001e0800617676048801208006f700c6d48090080116f136c7c80120800ffd005600801c0800185046668802001d5a80052080914f00068480620801faf005ae08156,
  0x1e12e400062cf86800cc0803d97001f20800c391cc80008081a0290000b880348dd650000e0800dab04a1bc803064687c000a79bd8000087a3f50001808003fd05d7c080823e070c009e5ecd00002e08455bd0000e480180801529297e64804208001bb58cef0800208006070030d4801e080082700f7308022080149901224c80120818985000918801e23d204003c0800b930051e48048247a94015871ef4c004608003e5016c08805608026590152bc80d60816b49001cb0814a0477cc025808019b10070d4802a0800abd0fd638829402ed1000020803e57028b8c80306eede400840801813004c6c803c082c4c0028080061f012504800208000d301e308803c54a90000128f11ac0066089c88f000070809c080008b1ceaa8804608033eb003d2c802c0eebdc00960801c3307d4688058081553f000108802ac43914003806241c000a08006790da34082be,
  0x3fae804c22f8b34001808000d308001d31578ad002808002dd210a148026026048002202052c00800803dc100d894808e0f013800ba08058a300585c801408010852d1c0c8016080085929af3080a80b982000180680d0000657975c002c080359b017bdc8028080438b000b34800608000df080016f024631000c0800d1300d668802a71d1a40026080089b1ad238804c29fa6000060ba0fc007406f98c0022346a280096090d2c0024083006d00074480483cc204001408a893b0000d480de031cc001b45639e800440800d69567eb08064080d6bd001668805c05acd00126025ad4003a08039bf0003f080060276cc00420801d2300288080240800407004a8883aa8b17ec0360080161502851c8034080032b00abb4805425889400200800949006ff480164ce828001a0803fcd000944801e13b9680046080118103e7cc80180803209006294809c,
  0x841b64003c7e3e14015a080271900474081b0675ea00186210fcc002a090f000014023d08001c08043b500156080260800b1500724c802a11fe00006008059e300074080b808004936b5fb0808c080149f001a78822808016330027e8811408002cf0abf40800402e3f8003208005a71bfd0c8004080095501001480420800095d1b728801a08020e3019334808e08003f50054a881fa1688b4011801e9fc00de1000065361a28801408016b50045108270081199b003e90805801a8e000480d3350006e119fb4003a0800047149e80805a080340100e9948008080652f001e6480940800af3001fd4800603a06801d63b17c4018c0de4cc002209ca80002c08009f5013e6880226f1524000808cde71000014803a08000bf06bca0800c7bd33800fe08308cb0007c480123560f8004c189c9000422404bc009008010fd0034ec80320b43080390,
  0x2fda4000c081d9e90004c480280801e490f4c2c80e0080da8d005fec801c080079d010c14801a046450000c046528000a0800f2908e404800c08002ef04577480327f0048003c0485b0006c2faaa801ce08a108700007c81b00801ba7003a2482c208b4d810000788020080472f008518802e1018bc00204089a400700809e8f0014ac806008015d7210c9c801403498400220802bf30005708062080011500cd3c803a6a2df8002a0801933000dd4803208007f70037008108080f300088080b2c3000d2080bc080065b4ac288805a0801021001f2480361dddb800100331c80060100006d8a4c988012080213502ae1c800c08002510a1db481fe0800355011310802c07647800ba080692f001d14809c029554001e0800f67016d5081c60586bc01f80800cf100284480c808001cd07043c8034156f6c00126e5db8001e1bdca4009808020510009ec800a63f2b80176,
  0x8005ad08005db0068650086080035f0755e08040080013d13dd608246d2252c00740804dfb02b0ac8096382700003002d2e000220a296c0002036a18004c339b40003e0801e250015d48006021718002e01fc74004a080028300668880060430ac00121ddbd800301baaf8008e29a47400560437f0005401d8780082082262700009c81101f6654007e0800755446218802a1b734c009c080085d074c3c818ab2f698004408001f3185600802208002590ed504801408713c0006080002532da48808ec35f3400383cd6fc0124080017f04b4ec82a6024ac800200800119201fe88052ab1a340044080227501d7a480e4425f8400d60812c0100136880080cc17800640806ae1003b10803c083279d00052880141a0770005a0800f0d1a4d34803cca894c0094080051700323480f208000bfa6a4288112093ea9100000c8068,
  0xdbf30018c0812037002bf8800e08071db015bec800658fff0002a0256ac002a025c4800300801b251326088084084c39100004080240811b670033e880ae0306dc00101097f4008609c7d00060081d10009ca2ea38004c0801529020760802002e6a001f008141070015c0821808003ad007c7080f6081cd4d00008c80220800d693fe6a0803008006df002e8080301519e00054d8df0800f60801f1b075d8c819a811bb801200801f85083618801e0813fbd0008b48022081c493000798803208022b70010ac802e0801ad5003a08805c185420000a058d04003c0814c630006cc80da776420000a08001af022e24800608002f50093c0803808017f5054650803008019c7037d30806a0c216c006e0b0e4000b254174c02be13fb60028e02abc400020a49c00058080132701485080140800649517c18801001f48800b0080132d01c4f8805e,
  0x2ced70003c0801e2500169883c0080069d008ad8806e0832a770000f48006404d50006a0800971345e7c802670d990003607f1b40006080010f09bd28800640ae3c00820806b2d008aa8801a029f2c00180556dc002208006ad10722081c8080014b0bcc10815204735400dc0808d5f00690c835008005d100ad0c801208026cb00e270800408005930449e8800210a9d4003a08044fb0060f080140800da3054388808e0800ec3001884804e0828d0900009080c01e1170003808002ef092c2080c0ce47600138083ed07000430801c150af800323e4b9c00120800a3d0250d08028080055d00582080840800239080037700c2b9002408028df0072f0805609766f300001c8088080006b28080c8144080b3e3006eac80ec0800449108b148078023a8c004e1bebd80022080135d000dec813e08005b300c82882b20801c7306b01c81bc080006104d604800e080478701a0f0802802fd6000ba1cb414004e,
  0x819303001da4802e0803c43009f00807812249000243e2a88002a080bfd50090cc802a08087f700ada080a81daed0002690183401f2080bdeb00022080ae1bb30c00940d05fc011c031c240060080380501d0ec803a08003ad006a50814cc2526800164c1e1400c0080fd6f00024c806e081b601000970803608029e9008e9c80466345d80024085c80d00027080140804243015f0880dc04b6f00078080092500f180801a1e90ec00581aedf402641a1abc00bc080f827000784815a080048b11d2e880e6080b9b7000e848126080041b003ef0800604331c005808036ad00294c801a08eae0004c0818df7000138806eb9d0dc001808001cd0093c4805a1f8368000c08042b5000d708034080dcb50033d8803c08c7241000030805a082b495000084801e02a5a003c8080783500023080b80806c91000ae080442aba28002810001c900f0a8808a9eb8e40012,
  0x21e2c004208002cf00cd2881540801fb50113a0803cbef93803562bcc0401660800aab485f70809e857e9c001228c910003c08001d3314428803c686360005e080223100f1ec80200802fd1004dfc809a8f5ad0007a05b144002203d368000e26aa9c009a0800cb5015168806e03d99402f802697c001e49ab20002a06ec4c005ac8eea8003015d878001a5ff5fc004803929c0064053f340086080296f00a72080460bc72401320316500266080037104c76c803c5ad76c000a2f3fb80026068f0c006a1228380036621744002a080277f001b1880e60805afd0040b4800639dbe0000a08015c101b77480bc0800eef2e1cfc80820800bcb26a51080480800277041280808408020ab0007988032095c0c000c080952d010e748036080020b013fd082340800329004ca881c00825a750002588026,
  0x80e1890001c880440205d001a8531e4000c60800647010efc81a008a39400ccd82e84011e2443e000fc029478017a05ee2400a20817d2900159080085ec8a0003c0dfdc800720807beb00415c80600821487001564800c0801a890009c48090080465d006afc8094262c8c00266ee3a800583af51800ba080011b21af44808c22e6d400fa0802309000d68801217970c00080801867014e2480580292440014080085f0057c480a208060e900110880ea08006c59c6ee482a60806da500071880cadbc95400cc75c7ec003208018b3216728800c0803bd1000910811245b7fc007e08008e1044070811c01c1a80018a2e188006608568430000dc800408020ef00a464806ed23b9800e208005d538223c80c689bf08001e0803ec501551c801817fe2c004415f37400460a7aa800862e7d1c000a0800d1f097f98806e,
  0x81bd1b001ec08038c6b710000c61b1880058047bc800661f5aa4002c01f064001818fd340036157b9800880823123000288807408007f700c470803608783eb0000d480d8080006108000ef036555004e1629c800d0083270b00025885e40290f0000408000c70160c880080800133080052f00cff900300800ffb001d6880040800167080018d015151001208594d300003c800c08057a90002c4802461176c0068080037306376c80100800d01002ed4816407729c000a0802065001b60806e03895c003a066150007e61f17c00240811e990015fc80a8080056501bdec801a0806d2500023880780809ea10001e8817e05240400126e2128008c169a6000180801e2b000e5080108f8ad000387c8aa0004c080092b03d338815609c4fa100000c800812c154003612826000548b7de8002a0802abb001ff4803a0800779125b5080180a6b00008c08007616045e88028,
  0x800827011348800608eacc0172151c68018213b3ac04e0080618b021b54802a7ba52000300800c41001240800a08e7dc000e07e1f000460801a4d00a3a480323cbce000dc01ada80038038858002a45fc7c000a0848e3f0000f0800e0582bc000a6367e0002408002bd009fd8805008200e1000de88064080ddfb0069f0802a0323f4000c0800287362afc80960802987001b48800e2cd794002e75c1e000720801f39001b9c8038072d04001008004a9963444800c8075340042080227306c090801811e320001407f258001c0801271016800804801c95000f602d63c009008013692edd9c80801d061400de081500d00053880161b54fc063c41a2940048080039704d12480f03e901c015c080006b0602ac8104080028320f0bc801c080440900879c801401fcdc000c080511700d46c806c08165e50001ac8022,
  0xab603800040800e593fcb70810e526d94006e0800f53069c88801e04ec5c000a0806f2f0122b88020080e7cd000fc8800c08029650017f080600801d87000cb0809001def0000c4719c8009c080002b08000b522222100ee19a87400cc083a3a300015c80080803c53026c3c80be080020b01cb60824c0800c6d0287b880500804369005f48814a08041e700e38480f008002870a2d8480060803e87015b7880e2080002508002652f3d0d0014080545300085c804608d270000e0442fc00120841d0001c2f6d18004a225bd400640548f4003c08003019c2ff480789f08c4013208040db04a5b08008035080000625043c00060903080096080b8f70013248028020ae4003008008f5001d94807a0805e75000c08800461a55000240dda1800020237c4003070aa94009603c4d8002a080624100a2ec803a080009d0359d081ec3faed8000c0804513000900802c,
  0x8000710398f4802c01f46c001e078d4000300835171000320804613dd3c003e08287b30004a880464d4a5c00440800b6522ea34801c07296c002008001af51249480300800a7b006ddc801e13d6f0001008005a70032d0804a026bb4002e08091f10029a08090080016f00bd00806008012790b6dc080720c153c0014026dbc000c081117300436c8034024474001a294580002a047a7c005809759e7000024807a074ba8008a0805f270012748016081013b000e888014ab752000660aafcc01980803f5f000e7486d63494280054214dd00026020b7c00a60800fef001d588042080130d019fd4801410be8c00220ddd18003808012731c6f7880cc08055790034c080b4080b1070027f88010af87f8001ec566dc001208003ad119cb8800808001b1080064d014b190016080aee9007af4801a019f880042ce4f1c005a349250003c,
  0x11c1380060081a73b0000c8800a0800515003f0c801e080d957000348813808ef0d7000018800c080acbd000ba080ba0800029093954c04e01ccb000a4934138006c08002e7025fd0804008005e705fe5080120802419008424800c080099b00b67c804a04b8e000040cb17800560dbdf4000c1244a4000408084f7007bb4809e487a50001e08001a303cf7482820814d0b00059084c83d4e40000a0283140060080545500167481268d48600042117b4c00120800355139b18801e0800755117c3c802a080016f780a08807ea0d73c0032080050b06399880960804a8700042480306082fc000c0f689c0054cf2e0400540aae7c0010080080f00bc94804407ab64004602a7e0001408024d9004f1880160e783400f8078f04008e45dc80000608af6f30000b48018028bfc002c028034033a180000b4e244885e20803a27009a748030,
  0x8012310f2d3c818809cdac03a008000b5080013307e7d5016801b42c0014080010708002590247ad004e0800a1309d108800c0800b1522c7c0801608005032427cc800c0801c810018b4802c0cfcbc000c0800f29007c4c803c08081c700a514800a08004813d0e00800c0816a770000a88006080380b002c7c802002150c004e0800c0b03fd00805419b5d8000c08001c9279a4080ba17e5440076d7b020000e15e944003c0b393c01c03c48e40480064a94021c06afd4006602f118006291f2f4001e0801d7b00b4b8802408002571ebf80801e1492240042080010f01ad4080060800dfd010cfc801608000ef029d4880060801073392dcc803e0800223027b00814425b8a800780800347013e5880220800c5f003744802a608d3000360800be1001aac8086026008003608005e701a2b480100800a3d2013b480420804465000498803808000e906b8788172281d24020608006f105015883a8,
  0x806a3d000bb4800a0af020001e088eba10000cc802a080103f21a6b0803004e8d000681e436000e40800cc7006a188058080013700fd6880720807a050002dc809248f9a00016088558300003c811608843800280845e230001c8800e08024d70023cc800a1256b8008c080a3af002650803a080b999009204803e083db9700044080240800ad967f94880520800d01003b4c81160804135010cb884c6080015b614d9c82a2080078b0030b8800a08e1c470000248014b2484c004025feb4001e080295d0a87e0802a0800241039ef480020341780082087900300006c800808001cf07f864808402fcb40016080d169002f408050080025902c62080580664b00044026f9800b86c5c58001410edd0001c081a8d90003188026081cfb50001f4802a08a916f000068801e85880c006a08001a501bf78815008006ad082998827c08002f9009ab0804847f4c0005006ec20003c06b9a80076,
  0x80346d02bcf88014080f60d0055d080be08016f90def9c806c08428a500003c801e02db4000805f09c000b40806b2300126880e808025cd0039a88054180360009208003d706313c804e0808867008e6080360866bc001e23303800e4080134f00b630804608018eb01db8c81b604bb280236cc3ee40030293794002461cf0c00225a006000066d51ec00aa0802bfd000e808112080f7c016a1b61b8013661011c001a92df3800280832855000078806c034ec0005c204c9800180348b800ee09ba83d00000c808a626628001408209a7001040800c080121f18b6c8804c0800617c06870800604071c00260802e9700119880120808c0b000794805e01af58004a0810d400480808411000514801e085c2ff000028816c08000c1035e2084ce0803979003ce480aa080254300589080ba0800283006a7c80180801085062f9c80906aa714003c,
  0x801369004898800c01d980005806ea9000fc08026810098e883f20af5d4032808029d500087c806208000350681a0804808003d70b597080300801dc5059150812c080007f080010f0d0b89001c080dc85000120803608a3d6f00002480020804faf00b510804ec4fcb4001c080032b0d5e1c807808016e1010b6c805408038e30217d4801e0a7268000e08d494000a080018d0793688024080392f034b90802408047510003488036032c7c005a08021af0575b8801a0801c8b0023b480360800985003d788004080006108000df02ff41008604c27c001c08004fd01a0f4802008003053aed0481540800f070331d4806203ab1000d608000a7026a9c826c0e6b84004c08023290164f48168196eb40392076c40002e4597140066080006d03a4888002080268f008bf480a841483c0012080083f01d920807c0800cb900e5c880260804549031bec80280800a99003dec80080800b0316d8ac804e08000e9370f6080640802c810006488090,
  0x8032c9070a588018080078d06c70880e4081eeef000b1080080ce86007e60322c40028083b1c7000444801208007b5004ce080a4080002905daa880d2081903300040c801008023630e87c480540801df500644480420801597004128801e24309c000e0807705004bb0800428b228000c03813000203e9c30002a08011fb003c4c802408000c507a314803a080046300a4a08020d72120010e08f750500001480820800059080006753c641000c03a0f8001e1fb8c4000c01fddc003608009eb088458802c080349d004f90802e52db1406d2084f267000030808c0800f290d7e588010221b6800140805fb3002b7080220879a7d000024801a080429d000848803c0800edb031c4080523e7e04003209bea8001208031ed0005b4813e7c08e8006a080a8970095f4800e0800425006fc8800608041770059a4801c73fa7c0024080422300039c80140906ec00060800d3d01fd488030c1a2a80078,
  0x801acf0e4c24814c080004308000951ce6d5000c080ea190002ec800a080187d0c1c38804e08000df2cc3c4801856004c00060800653b3628080080802353040e50800a0a0eb400421fa14800b08ad4c8001808019970020d88060080195b0158d88078088937b0000288052096ff3300000c807a01b700000a0fdcbc00a4080594d000694806008573ef0000a48010080046302e02c802c02bef4000a08001e708002a50118f9015083029802d808003f113380880fc616d90001c0806b5f004ff8808408047fb040290805408011630360a8809c0822b9d0000f080bc1fcc4801c808005b331632880ae080135717a7ac801e0c2ed000160800161042c84805008012fd004c7c80520804bf1002ca0804205961c003c080da7b0023c4805607b118005e081bb690000cc8048030b4c002a09b29800143655d000461d898c003c0aa4f6700000c808c9415f4001008011d106627c800208002ef0945708064,
  0x80024100f5d0801e0753e400186e2a7c025eb5c0c8007408023c5005a80809a298c8c001e08009c7003bd0800e44e09c000c40fc84004219110800d00b2f6804b60801ca5001a94801208057070006788014080ab0d002500801247093c001c0800a7b0ffabc801808bb41700006c8002080204d013db080240800dc92b2e3880282bd568003008012fd326f58800202cf7400ac080079d02294480ce181b8003ba0801981023e1c802a093044b00003880760800089080027701c22500a2080052700f2288074080026b0091a080940800d1f006fd8806e0866b810000748054cccae400249dc55c026e0800b8900357081040fc7d800360804f3f00095c802809618c0018080060d00261c8020080312d01de8480a0080048b0030fc806604b990003e08427c90002d4800a44dc00004e1aeb6c0012083be8d0003c0802c041d38003a08040b10017f480ec080007f0519f48640,
  0x8002e300e330804008052a5000390834e0803cd101f4dc83ea0800061148800800c6414d8001808000c50c913880360800dc909bcdc800c0800ac10e2ee4800e1d7308000c100000bc80500c01889da70001851eba0007e02c89c001201d4800006021a7c00780800f4f02383c806408021b500ba2480560656b0000608047e101e67c8030087a67700004480240802e6f03dabc80ee0805b25005b80804232ff34006603ac50003615117c00960800125a132f8827208008ad00463c810e080024108004cd01b23905320804639000b7c804a0a56a00030080751f0003408016843bdc002618cef8000c1fb5f0003c059228001c0802ff9000600800c08000df08001330105d900264483ac006a2b6b4800360867dcb000024804e0805f33007440800233302c0012084f1d5000208800406cff0005a12309c001e080017508003730118e1007e21c12c00020800abd0014e08088,
  0x8005bf036a64802208023bf0006f080020358cc003c082ddc300035c800a3968400068090bbb7000010801e084ea030000d480040813d2f00014480ea0800293042fd880240479d0000656fc4c001a072470007008002230097508056080253d00299c80820800c9d00264080027ef3c4002208a833d00004880420211ec0062080007108000ef075c510028083f39700042080a2554c7c000c3f1464003008001e700c51c833e080010f01d0d880280e2d8800487d09e8000602397c001a080556f000f38801c0b5bf001146d33980482c6b46400ac01e72c000e0802f270006d080b80224400006023814009c392724001208167b3001548802024f7580012081dfd7000d54800677a5080018d08c08003408055fd002d30800e0c92bc009c08cf67d00007c83160801b59047f708042080476f001dc4800e080143b3960b080400556500020,
  0x534a800ae080025103e0ac801e5b83f00008080007108000890448c100be041f7c0032c28520004cb6be78000e08057ef010654801c0985bc00686ea5cc003a08000c1198c30801e726414000c76629c009008038570090cc801a082519f00012881540800cfb03b52080602b7be000300800737026c4080203250000034080458f00bb38801406b890001e59cb54003447e8cc04100c1684032e0ef85000b613ec8c0130129f9c0008081c4db00016480242c9c0c000606ade0002e0800359aaed1c811a08005bf0734708042186714005a2526180032091026d00002c802408001fd0800377012845001cc7fbcc0030080023b008034804a344780001c0805a5b0005b8804429cd4000041a65c8013a080063d117e7486a01db7640014080041907a3d48054080085d01f09c80222030d000f808019fd0041008036,
  0x9f961c009608254c90003f88016080322900cf0c800e1625900036081b89300016480120cfbc0005e036e94006e0805dc702adb880ba0805fbd000dac84cca6cca400180804ec100090c801a081e137000aa88024322b50005a169e1c0064080155f00356480180415ec0032a7bd20003c08000c108006df01a909000c08006a3003070800408012cd000c4880c20817cf300047c801008001eb012dd480c8091fba9000034816c08016db001ca480e008004a3038bdc800a0803dc10475f880e4080f175003a2080d208080c9000384800c0835f5d00032480260800c0702541880120802b6d0020cc800a0801e2f001260805008007090065c080480800059080036d03d1314052333cfc005c0800e87360884806a095880003e684ecc000c0804f19025474837e029cf0000ad00f740038080636d000c34838a30324801080caf18006c1f6d30001008002c50094b08096126d8c0066080024b2f2f388078,
  0x3c090003e0838639000164802e0b96b80012be668c0056156ea800cc080fdeb000c5080040861115000048803208a116b0000bc80e20812811000300802a08000bf0210fc8360080406100e4e480120544f80006049d1c001a105b78004205198c000c27a4a4001618000111547408038080e95f0027b0801c0dc87800aa2bf7e4001e19ef28000c083d373000230802a0807051000284802e08013bb01f440803208019970019fc805431bf5c01aa09a15d70000208034347628000208023b1003c2c81000800371027ad483a21229d000740816e41000148800a08195a100095480380806d3f000d84804008001af994b3c80380806f110038cc805e7cf0c801401201b8001e23c93c00b8080220903db0c8110064564002a08002950084b8808208004c10857c480b44210ec0012080049350638881201e634801620c9a74002a08308b90001508026,
  0x800ffb1586a0808c71f09800ac08076df000bd0801a15bbb400640629f4000c080042d00ab54803c02781c000808000291537c4802426a13400a608004a900f000803201992400ca1c61b800449c5680021a0800ac1003d1482ae08001cf0096d0830a048f24003808009ad00f0f480520801edd0589f88014085209d0000a08028035250002a0800c2f0089f4804e0800d1f106260800e08005771351ac806cb4991400780888ce100001c803a080357700043880084512e8002e08027af003234801809387c000e09fe30004608262d3000804800208021e50025408040083fd390000c08006c20d54003008040db00861c80020802cad000590800a2b8654009008169e1002c6480500ba14e500000482200cec7c0140491b54001e6ce20000480803c170228b08012124b2c0006036340004cd1af1800ae0801877239634846a08091db005cc88004,
  0x16f148005a0808cad0028b480300c238fb000004801e01d51800a63825e400c83ea34400420951c80366080038b7b918481c00801e6d00243c8048084aafd00003c80f20b1b38006c134f20003408000c7080015b09100900080802ce1001b0880723d027c00367e3db800b8080132d163e7881a60821cbb00067480300800c25002264806a0802947000dc8800c0806467003ed080126ea15c00541cd2a40080093d85b00001480842912e4011402027c004c8146bc001e0808353000fc080122144640080080007f03ab74800c0820bc10006bc801008007c30231b480243b9c1c0080bbf3cc03ae7e76c001aa080a229000d34801662c3400066073b24000e02f4c8002209f6f4500000c8012080016f0249f0820083cff001540800ed5005e0880064fcc2c000e0800943001c60802a080759d00065c80d61f686000ae09c506500000c8012,
  0x83e95d00003c864e113d600168082d7ab0007508056562b4c005a1a9690003081c9b0001e080062302179c800c40b85c000c0809cfd009b5c80580800185171a74800262bbd0001e0207f4002a062da000180801b47011090804864d3e00028100009d3e85f08062038984001808044db0074d4805a080a0330002788016080070903174c803c77c30400180a6721b00000c800e08076b50037d8802e103b0c002a0810391000348801208000b501bd7480320802ac5001b4080280800a638db3d08038c5368000720800ed507b07c80160801ec5001ef08020c8c7d000660818a4900016c80120671c0000a024da40012408a08006e0801ebb036c7c800c08bc22500001c80460cdc680062080013d0155cc801e03bee800180c32d80030058268001c0801583019140800e7ca33c0018082197300086c8006080084100224880240800d810a7120803c,
  0x80da09001b5480420807ef100d158810a194bfc01da08052930018a080900805b3d00ff40800a08018b30024248008080316700535c80460800f95008bb080860800c5f00139480820264000006080663b00684c8030080040900b154804801e30c004e0800185124f38808c660e500064080136d003bb8800c08353030004b0803e081428b00013c80a0080aec500c264821e031028001c21e04000266497540016c6b9880110080075101fd1882e8084dd110000b88126084e691000044821c0d8124003a9a5f60007a08addf700009480460e262000260777f400160800035239aa8806602e44c0030080044f7a415c8008080f5950009748036053a4000606f7e800028070ad0001e19df340018080051100699c80420b25c00032080026b005b54801e08005f30083e0807008002935861408044089e18001c08000c1028b0080ae2a552c00b6197db8011e,
  0x8024cb000a98803c08003d106c8d0800e060e0c005a0c1900002a444a240006037be00142080153d000bac800c081c45f0001bc804a080011508001e7023b3100781e3380005e020e8c008025cf9c001c118dc4026c968edc0424032034000e674630003c080586d000448803a08307ed0000b4800867d5fc00520801c5500a5f08054080224f00c228802408017cb05e740807ac0bb64003c080013908002f501786500481147c4006a08005c9060630802603175c0016080068341a618801e0430bc000c7694ac00320301c000240812aff0001788004044790001e23c004007808014750080948024080010f080062b017665001408045f7000af4804c083512b00014481340874b1900004c80848e0fb40178080017b076674800e0a31c001780800115080018d06d831007a1563ac01a40801525002d0480c628dcc80094082fba50007208098058b100142,
  0x4316f00042080061f002abc800408007f7026f1c806c08011e700165c80481bc9cc007e0b4000002a39119400ec44e22c00ae13785800dc080048102b8c08150080b9e7000ea0809c08000b3080013902c419001a61628c001208461470002f0801808c4a00030080183b022600805a08003f50fff6480301ad3d404000840fc00a808005f32c3094801e08000ef00f5a0808c08007d3008278805a0800a1300c7c4800c0810d2d000f5c804e0726a0001819d690001c0801b2f071a788044080100f01f8b0804618333c001208006070045c0800211588c00300809a75000bfc807071cdfc00a404e85c036c01999c000408032c9000e3480061523b8008408007eb00cfc0801201f91400fc080353b004e3c806c0f173401621d9748006e08011c00a00809b9f0006fc806c9da33401c4346384000402841c00022b0480001c,
  0x4b86400020802f0b0014c8801227a334000a084bd310002a080200800b1b088220800c5b5538001c080ab01000a50806c0804c7f000a0880f0080024b23ec08826c0800bb71ebbc08006080364f07198c8010080060710a07c803208000ad01d510803628c664003a080006502cd908044080010f08002950a1d3900a20801ac900aedc8028122cf4003046c5e40032080315d000eb08054083b0d100029880c431d1c0017a08003a10fcf24814c08000f107a6fc81f210c0d001561367e4001201fd000016080544100486c802c083d5610003dc80400802267041a548006a0edb00036080b87500132c80cc5a711c00c6080006b1f04a080200800ae70030a08256080a2a9000b7c802c250f0400f6366730003408150a30022688038080277f0e35b8800c0800239011e40803a0814f8f000114803208000e90800119074fd9002e01ffbc010a08014e3027d58807608036ad015cb4842808012b5003e24801c080ef9b001a04804a,
  0xc50bd00460080147121555080241259e8027209406c001208001df00e44080120817c6b0027ec80c60d8bf00024466028004005bcf800240800d8b39d08080120802f41000b64800808000350800133445625006408001b70f9d44800848cdfc0028064dc4001e09f888009801c04801120268ec008040cec4001c080d8d7000b7c80680801a110a306c800607cd8000ae080661d00457c8036080048b0835a880b40c9470009c080178d033218845a2bc0ec00660365880050342358006c2766a0002208005090468cc801e08003470229e0800208018130039d4800408005ad014a548042192c30017cdaf2b800b80804e6700cf4881ee3d973c005808009f509252c80482ffa8400027bbaf8005a0216340010080023916f74c80aa08001cd055960809008004a90037c08042085bec005e0808e8d000300806808002d701af50800a,
  0x800be908a30c81640800277134c54802e08009c700ccd880480800e091185d88024208ef0000208001753b20f4803c0805053029cfc803608043eb03c068801217c464033401d0f4015e0ae20001500800f95017e608022081127f00150c8012080033b0246a8803208018f50172dc805a10e0a0000a081258d00288c80781f19f4003c080f7f1000ce480ae0801105231198804a063fd400c0080081503193483b407e23c000c65c4bc00224c7eb000620801a7b000d9c80100801567153744800c3251040018682254011610994800e2081267d0000e4803e037e88009045da4800249c50900058021780000208005cb005dac80160800a85001ad0801e08000fb12327c801267863000a82435a0000278a744002808bd1c006cc42aa4003208011810cea10808808001cd0b250080c6025f140110025bec00ee5f4a680014,
  0x9aa244006689b368001e3569ac005c7e0394000a0808c6f00f900803c08080e70003a8800c08038530018908024080020b04d7d880e4084fa0300006080020800a390a6ff480360a340d7000010801210e854000acf9438004e0fe1b40018080d9730032ac801a1876a8002a4d729c002443331c00241b22fc007e083d63300020880180a3238008804bf780080019fd80010088f009000108805483f61002d608070ed00078c8366081f9ed0004088204080314b011a30800e03c5e400064c50b800665113ac005a08010f300dd78808a08000a301a144800c0804f6700ddbc8052080317f002208809c0800aa900942080140802593022e98801c08397db0000c0802a0800709003534800208004cd00a238805a08cbeb100004c800c0800eb7278e9c8012080116f1b6248806415783000800800a316ced50804e080ba5f0014d481384de57c010c9ac31400f0,
  0x8fba4001a0836de10001608060537da00010080032b00ac80803c080cd8100016880180bd25800080ee38800120802da100517c803c1f429400180803bad0006ac802e6923a0003e080007f02b9cc806404d2d40002080c8390003b88064adf790006043c0b00002067a9c0046080012508001af08c7c1001a08011ab02681c8064080085d00d74c80323e16a000244da6c8006c08033a30047c0801c0818517000348808002d0380024080743f0007c0802e08000ad199704802c0801529003db4801e0230900042020d8c001e2e2070000a29e35c000e08012c1040ae0803646f3dc0018080327b08bb0480700803f79001c74805008cc8c006003f674000c0800827001c04803c08012af0048ac800c10000530b76348012039f98002801b168000276418c0060080398300085c802808001d302817c803e07da98012030c2f80562,
  0x138a54000a080438d00696080b0029a4000400c4bc000260921ac00467c21980006082f1f10000cc80b008002a50c5d34804608190f3002370801e080a3b7002acc80420800125080014b029e51001e08075eb0004ec8084127bfc001404ebfc001e080009d10eef8801e08003b909eddc8016021420004a0f6404007e080055d1a22b080280863df90000c0800603f4bc00ea35f76002302a7000047a081e67f0008fc800c080af57000904804e0800d2b16d9d8808e0fae0c007e08133c30009c0803202110c00040805ddd004b6c803e080128f003c38802e0803fe9050154807201a418002c080089b10c2408190080b53f0025e0800e080065b076694801008019a90282cc800c651a440012029358006e7dd53c0046081522d000540800c17cf280002ac766c006408a35a30000248056024bf0004808468230000a081a2095f59900002483f6a3d1f002ee,
  0x80068501778c8034080a3870003248020080be4002e0801d21000bb8811a058a94000808b79eb00001480762ba8380006019ecc00064258b0001e0e031c0008173d640088020fac001a0810f03001ea080b20800449010f4480d478ba2c01260807beb0009b8861215bd94006a080007f01fa708030080065301023080a2080e453000144805a044da800360800119509e448020112a240048080319100ba94804608741f7000030801a0803b2d015b0c801e080004f0d670080100cf1e0002608028750012ec800a0801f0d130f80803c08005fb1b8f58802a080014b6e7a148056b610980028080114702ce98803e18947c0024080305b00587c8018080025f24e50c80120802239022ba0800a08994c700003c8020c0c29c002a0802fe70006588004ab38100050474350000a08157c1000204801e08002f50fc60081440980b8008c2966e0012a0801cc90013ec802c,
  0x38f86c00705f238c0012080042701569080200f45b000640800313096ac88120082e9c10000a88098108ad8003608049e10276348030080fca70008bc801c07eb1c0008080ee19000cac80220800a6f0026a0807408004d523ded880acb0c16000a8084e143000030802a08000255e8d14846a080f4ed0002f880460800b9b2da4c4804e080003d2597408074080e07b000c388010033a68000e0562f40088a5891c00de0800685002370802a04aea4001208003f502152880026cec3c0046066228004a3edb0c001e08027a701ea88801e1d206c000603023000ea080e9d700020c80183dfba401c2080137b1df28883a213f8ac00a203bfe000a008002a502b620806008006b9003a2080860800d1307d8dc80be0800ce3002b38809208007e143b7b480a80801517003a1c807cc8eee400660800a7500ba60804a11f2e4000a0800c110811388014334330002a,
  0xa3878002160804511002f4c803c08009e3003edc80120815aab000f78804a080203302872c80060804b850025a880dccb1f60037e085b80d00005483aa1c069000060800f0b00ceec800a0801b41000b708032080c0d7000eb48042410968003008059ed0006f8802a080078d2dd24c80367abd98004009a9353000018803822d3a800fc077600000a08000c5c3d14c802a097a2800b60803f41000d3c801803ca040006080605f000430802e080083f0e15dc82306f21ec0034080080f73a97c80aa062fa80046020124003008021590e3454802c06b2fc00be6650b8006804674800a0080018d0c9cd883ec08012df00aa30801c0800101d978f8803c08017bf04a2e0803008004ff0597c080140806b2d0183c88016021f840014080483d010f7c800a080019123e0b080c8080014b0420e08028080010715261080140801c81000cf88052080ebb7000114807a080665b0044b080b4080079d04169881da,
  0x800ed52e2708801e0f7a4c008c07b524008a0492d00120019870010208378d10002a4822206bd5804de2d210c000c0803c5b00101480060800ffd257b68805008003a9842e2880103e3508003201f04c002e0800295008c2880326c203c00dc1c36440044226f0401740a22ec50000148052080059f0041e880240867f0000608000b308003cb041db5009e4ab198001c026f7000181e45c0001e1764b400720802cad009ae0801808002ab1fd730809e06a78400a80e9b34005a1f7210006a88c7340062063458000cbf9d8000306a3ea0003a2d4f740008086ebf10000c48064080609d00509480363251880012248574001e1b2bc8006c07a370007204938c00080808fef00079480220cbbc80036088c2c00601b606c00620800fb30084c8803408002bd00dda08090,
  0x80ff2b0032888018c156a800247bf600000608001c102d99c803e08008330061e88060080018d00ce488042430cf4001c08211df00020481ce62ef20000e080465d000c74807208022e5124660806608010bb207a048004080055d0307d4800e024dd00058080042d1584c0801e090b3df00003c8090080298f0024848078d383cc01a00800305019154807608c5ce100001880020804adb00166c806404194c0008071a4c002408eb70500002c804c0800859004704807a083773b0003c8802408002a1039e30809008002810297d085aa08046450026c4818c0244bc002c01fb7c001c08008a50850d4800c0803d1f0011dc806e500e4000343a06c8007e0215ac001408018d70025e480588ba6f400140803cf10004e4802405c234004208014450151d0806408002a1047388803209178ab0000148012080143b0a79c08016042b940018080021d00fb6480240387fc006e19f6400004,
  0x80025908002c503e9ad000c0825cfd000abc801a08000e302e9f08046080035b64eaec800e43d428001c141cf000060c7824008408007f704c6bc810e080f791000b4081bc31c1b803003e6a78002015c6680018080035b036c28804c08a28710000c0806007ff8002fa11a72c008c08035650004648034080003d080005305abad0074084d4350001cc807c04e77400080802c5702164480240ef06c00820800a1f06c2d0805c01fd38003a0ee4640006080068302e458802c129640004808002395cc83080c00a19065000010806008005ab08006a1003b31002a080094304cc34805408022250138348022080002b072db0805603aea4003645ed28003608004d5003f8c801e080063d045730812031871000a20802db500246480a208000e902c3c88004156de0004801ee10002a08147310001d4824e088bc4b000020828c0800a8b0048d8828a0801b41012374804c08e432500003c804e1931400024,
  0x49f81800020467b400160805b3d0020e880143c2380001e0b6c6c00b2ce8b60001e0647640002080015d01c220807c081a97b001968804a0803d330532f4811e080470f00e4d8807803679801769f3a24025608005653f1dd080200800bb71cf330802847ebc000021cea54001801eb7400060825c6d0000808022297b6400141cdda400280800c910016a48090093c11d00002480b60801b59018d28801c04620000421dc36400061242300014080332f02c9a880ae0a42940042038c780028082a6cd0002b88080093ab8071a0d2eec0022021ba0006c080448f008538818e0804b490015a48102902a2800900800293032968801c080086900537080121b5304006011361c000e080a03f0010f08018505de000281cf770000c080033d004428801416da10002808008bd2109c080064ee364000c,
  0x16c85000180808dcb001e408042080049d00908c80a20800199011fa88022177024005483f1b4002a0804f2500ca08812c08084f70010e0812018c120000e0801e2b0194148024080187d004d8c800a4047d8002408010fd002820807208052810012e4803c081ae270009fc803c14c34c0014d6224400180802ba90008cc801c03924c00800800eb900131c804c080623b00027c814409b7a6300000c80660800c892a5c10816208140110003cc8338086d18f00009480180803995000674801e0f3b30005808000e3a512c0805a0839bdb00074481ac3a637c00ca0806c5b0203a080202806a000c408151ed001a88801e0d4dcc007a3336c800180ab7f450000088012095e7c001003309c007a07954000122bec1c004208063c10020788028048bb8004202385c006c0800e8f082df48050080315d00142480604cbd7c00c4080004f080015b2badcd01ee1129280268,
  0x800257017d248044080080f1343d4804c243174000c0800ffb3745748002308470004202bf54004608003710083a0801a0802203030f74803c08000a308008e901c385000a2906a000500800269189a00804008001750baa80800e080e6e90005a4801c0aea7400320802149003688803a01e204006008237190001448038d7800c000c082c92100043c81aa412088021c080115f06d7808082027d8c02360800dd506a390822e081bacd0002d4806a080034702f2e08002c1b1b40030081afed0000d48018080124700160c80e20800607a7e758802c08023bf012f1080941515a8000c0822a09000090802016ead0001c080007f031878806008000b3080052f04420900180a9c08003022f5d800183cc3a800e408044bd0043b080f6081caf90000cc805c0800373007814807c0800cf700456c80e0080004f08000ad0c2c2501380800557049d2c82ee028438018044df58001c08007cf2db9d0808408018670016c8802c,
  0x800067184e3c801ea210f8001203d55400960817a01001ab8805c80a0400030080457700afa080120676dc012610f730000c0885c8003006ea3800580c29e800d4080440b000760804665472c002408003550428ac801e0802b550016b0802c080946d00026880886627a80072080274d0093848080080023326dd4c81a2080049d00e2808500ce0980004208005cf00365c802e081b011000960800c06cfd8002608019c7008d04801c08520c006e2424b8003c0800bb90034108036441e7400280801d9506bdcc8026080095f79ba58801c08015172181f080421dd4ec001a0800971009e98800a08000df6019a4803c08048b9018b6480440800bb70111ec80543e6c0c003009cc615000014804008066d10132b4805a0801ab901861880420f738c000c0802cb70047ac810a0801d8912a438802208003d704b27c804408000ef080017b04a9fd07780800b7b17c34c81fe08003770d6200802a,
  0x8006fb013f5880420804c9300325c807832218c001008023b101908c846e6a6e48000608066010007bc80260800fe9003e2080600239200064059f2800540800281244dd0800606f3540032272d40004690a5e40014080023347cf7480a81eec14002a02aa28007604394401e8083be2b000064804e080189b0028d080460800c0b003c24801a0800fb300eed080be70c05c00fe0809749005878816c08001cd080079d00cd8100660804f6700861c80500802b3100b9248024507544003c080357700062c810e080002508000890763190018028928001caffc5000240800f5b158ef880a408020110c0640808e34c44c0080301a4400421de2200034082aef30000788104082c72900005082d00800821002710822609117c004808038e101e1d4804e0e7978004808054130003a8802a01bdd400928b1230001608001850699b4801403ac34008808e77c0054,
  0x80253d00bdc880a811e4a802b008002efa74a68815c0321300180080016f619ad080a2125cf4001803c72c006e108820002408000ad070598c006080193111533c803408025f7001ddc804405a17c001e080095900d660805e4e3f3c00aa0b263000e4080017b01839880820259ec0044119dc40048279a6c004e08033a108edf08012047ce4000a081aa110000a8807a08032c005e083338900040880c808011ab18aa18807e0801d3f00134c816208070f90010d8822c1491000018b9f0d000ae080059503897c80aa04192002446dbf1800540800dff00141080420800065392c64809008007093d526480500aa91401a20801ab100e8f8800221ad3c0034080003d0435fc80560a17700034554568002a2aa974000e4917f8003408000830357f080a408000f1080033d0108b9001e0bb0117000004803a080045d06cac8800808274310001188030,
  0x8da503000028801c0833ac90004508042080015b0417848006081682b0003c080020800089080035b02ce25008440cc1c00b4080074b4f4af4808206be980012222f3c003008058ff0029f48002081c2a30002c080064b109c002808064750108b48050080139d15491c802a535070001608000950db174804208001f308005a700f541002008005fb26980080be0f387c0036b2390800800347c8003484f8700024d62018001e0800a1f18c2ac81402a27a4010c147834025e080089f006be882a215dffc009a0197a0006008004cd0067e0803e0806a93017b24805208009f504248080260802e7900b4dc8084082f73100007480284c1c64001e08030010019e08060d14060000e02275c002812975c0048034074003608004b13e92c880027e5144002a08020c50077e0801008d600014a093b9b9000024802c1aa0d40012080007f03bfb080120801e89001c0480ba,
  0x8056170153848006082514b000090801408004eb12002880400807f1300bbc8802c0803a51050db080460801cc900fcfc8066080bdcd0001388018080004f0ca2a88002080179b00607c802a1b871000c608e06c005e080102b06b568815c0a7f10036c0844b0d0001c880b420e05003cc58d928003e0813ddd0002d4800cbb71c400120800277012400801c0d86a8002a08213fd00032480d40d5a240042080121f00d22880488066a8001ecb5f1c0016080038f450b7080380852a000120805d0b007934800608869330000d0801008001fd0103b080d408002a50e3218803c0b01b00088080001d07c8608014080c7bd000638801812a9180052080103f07827c80260803bad01250880244a0e1000700800841001d1080180786c0015e0804b0b00548c865a080079d0144b08034080ddcf001d58800c080e2fd000630801e057ec4000802182400d21ba720002e0802fed0018fc803e,
  0x815a6900084c804a1cec08008215c504003208006d9013030800c4fd78800300d6f780034080d39300159080080b20400042030d4c01840802ea300258c83720af890015e07a08c00e4080c3cb005b24803440f35c00da2d74b0000a2cec44003808001f700749c805e3d7b50006204bf8c001c080269f004cec815e03318800840801999044750800a0800577223a948002362a28001c08008a525c56080020800b23001bc480061fa0b0002e08002cf06e8ec8056080116f092d88803c08037df0034d080581e28e000200800ad90bac2084ce061274002208016bd013f8084280800115121390802a01ce44001c1110cc000e0800bfb8ac7b8801c080004f080022305ea11004e0fae84003208015291b7f70807e082d1370006ec801c2cc634006208000e5080079f0184e900160383640002084908000a0436a4005a076da00072,
  0x811c3f0003cc801208001152d0438801802b0f8000e0800a6f002b54807c080064d0b7edc805a08013ed0119d0820a026b2c006e0800ed505998081f8274190001e08877c700001c800a0800d4f00204080140803833009748801608046a901f7348032081d7710013d8801c081178b0001b0801ecc2d840060c2b614002621ee58012408af2650000c0802408005930c8f28802633811c00040732cc00b0ab3eec00c008f15170000648096080008908004c101b9690016042b64006608000836eb02080f6080020b8704ec80082b6e0400280801c2b0018b4807a059f60037c0429a800aa3b8d240070080d7b30005f4801e024f4803e4080559700807080182c86800014557848004003fcd8003608002f99bd99c800612b760000ea5fee4006056a524001e08003d71ab53881180800a8b1ac988801a080011b18edec805e7cc8a8002008014b104d0a8805e,
  0x2f87a0001808003c70800679003b7100aa7100b4001004ca1c001e03414000140636e8004202d58c0012348e9000100581d000e0080d481000130802e46d39400ce080b04700a078801602ce2c003808001c90ef314805e0edfc001c40830a80564066e50013e47761c0016040fc8000692d81c00180800a9f67a16c800e2989f000220284f400140802cb302d364803a080031d014af0808a0800599038d0c80323cc988006a080127d026ff4801a08001c9080020b04a6f100163f9bc400080801bd10091dc8028857a3c003609fca80018045288000608faf0d000024802c0800eb10188cc80fc083e497000154806606ca4001d424afb8020a849b8400600809631000cec801008024430e4024802408004d5019bcc802a0804c61000738804208000e30800161035875005408000a308002e701ad5500ba080296f003bb8807e0800bb902ce448030,
  0x8018670c059c81500801499041104803a0889a230000c0802c094b271000038805802cda8002c21c9e0004c0800fad00412880360800191080048b0092dd0018825d2c002404704c005a8550300006387354004a659ef000e431c7d8003c084a3ff0002f0801c080152900430880a2097112b00000c800c1d189400f602bc50002a080099b0e7ffc80260802be7003c508120d6ef10004608015cd002eec8006080025718340880b49dbc90002c08086410009c8802208007cf0256a481880479a4021603abf8007008000e9466158802a0800b9304f8cc80020804a0000a4c2e6400060820429000b40801816f41000421e003c001e08001390130b080849677b8006209d099b000014800a080004f04d85080660801e3d05262c80ce08a8e75000038807c080051b0819f0805a19626c008a205878000c080056526d0f0801a0c6fa400106844a4001e,
  0x351a140042148038029c020e30022601a2bc00020ba8c0001c504cd8002a0800c9d20f604801a08006f7002080800a08001df2ca72c800208005294f8ba8805808008f52d133880180801d71005748801a03f0ac011a08ffe0002a03ebf4001c062c94001266c8d00018080024b00ad4080184f635000140800427004048802423e8a0012a080020b5b1acc8132b01b88032c08004250659f0841e6d4de4003c02fb2c000e08002ef1cc6c080184ea1f000280801ecb1524c0802a08053b9000594802610000530ea520802a0373cc00400803bad002004800c02b23c00180a572c004aa2e510007229918c002846a844001a080dbad005e4880060800dcd003614806c20253400100813b6b00084c8006daed5801342e7bf0006c11316801fe5d9b5c04ba080058f005b68801e05a834011c,
  0x8023dd0100f4825808000c508004fd0279d5005808005e700462c8144075da40024080044501aa3c803c0e44a4002423a2f400320804bb3000e78800a0800a1302a69c814a08000b5080028d14568100505940a0006a080006502880c801401df74001c0802e970043a4823608118c900304080060811fed000104800a080c8e3000d2080480808af50023d0800210d2c4001c4d184c0032024f700064080005908001c9059209001e7f8684001aada2380006ca02dc001812de7c0028080006714a084834a1e51b8000a6569f40338736904000a08006dfc5ca0080445766280042080e431000b0c80c4080223100251480180805f9500f78c801408112eb00019c801001e1740050080244d00086c801c08125090015fc803c080d1bd0004a48026109d980070580308001a756b0c00ba080052f1aabf0812a080058f8f4804815c080001d0aad0cc0860a439802a6080163d0043848010,
  0x62d880082080089b4113b483120800b23002af08006080691700e6c480c808002d700caac8184082a25900015c80322d41d800060800c9d7eca6c809a8c5bd8004808bcddf000018801a080026b080041b00805d001208009eb17f0808010080189d050b20809e0802c870005d4801c080010700d6748030080108500ba84803e0803b9f05e970812c082a99b0002a882e804fce8015c08002c5008450812c08018b900bc3880a80e0308004805edc800162c1cfc00240706d40012080148d066f60800608000ad08002e701f08d001817bc1400485940fc002a0804e35000540804223202c0020491524005e08027c1015240802c8b083800460810993001e54809c066b9400a808016db13fb24803c15df4400429a0ea800aa0a207c0016a9b7f800661b072c0020cb34ec003ab22858002a08000a317ee2480541e13a401040813f030008a480c008005fb008624812c,
  0x1bb1f0001a0800aed00984481a8080014b08005c902298d0312273828002c08145d9000c70801c5085d800800edaa8033405c4900048080217d000c6081f402f70800060801a170035cc801608000bf773d0080020fe7440012096b18001c080019113f260800215d8940018216cd4001801cf54001623799000900f279000240802fc300070881760800355005d4c803a08cbc3f0000488212080089f00afc482c202d4e001aa0800eb703b1e480e40811527000b1c80202625bc00220801d87030000805c080004f47beb8813e24fe8400780a71bc00340806295000924800803ea3400360800727b56e38804c0cbe2000c00a82a0002c080c25d0003888018080022d01ad288010080165502c6b88012146c94002608002bd0114b88058080457704f788803227224c0340080011908001b702c40d00180800d3f003384802c01f10c003c3bb90c00ae,
  0x3884802d408003f10099f080d408011d10043a8800a08004271f656c801e080dded0027d88044081cba9000770810608021950119f480120800175081720802a074ff4001e0f64500012080493702661c808c063ecc001608016451ab9688050080004708001a504e86900b8080266f02d2b88006080615500594c80623d6e5800a0082750f000918813a080067f0255a4803a02f76000080993d0006618dc240082080041907260080320804ffd0280648076080aef50014108248094cd85000020803c1abda8005208001a319449c80e61598f803644a78d0003808010f30d1e0080160800e9512a8cc8018032784001e089771d000018804208000890673a480480800b6500cdbc806208000e90800599015311001249935400ae206db000300800bcb0b4230800c0432b8003c0803be10394a0801008146b700030080385ce0f000060803c43011ddc800408045c7000c0c80240802c3501b3b4803208032c90014f08040,
  0x3adbf0001c03d128003c0e25c00222082ffbd00006c803e0801f9d03a48080460b79e40008080022d007f3c804808000c103898c80160800577003d08803808007570cf638802a080009d08000e564ab7d00540808461014174801e08004930e6080805808097b70035108026309c4c00128586e000060c886c001c99ab8400320ae5e3b0000088012091d781000014816c0d0134032608061cd000eb0806c08002ab068af8805408000c7051bb080a0080120d0f5a3080200800edb03887080540bba7800c4080443f001bc0802c266d8800102582e800a8080004908004c705d649002608001af4751bc805a080029306344880280801f99008d18800e080026900cdf480126bf6f800889319980020308798015608077e10049dc80fc3fb67400041f290c003c062f4c00c008001df04ea5c80141cde6400d037a094000c080002f06bb5c800c080694f00bd54809c08005ad183c548146,
  0x8000d30800407034ced00203fda5c001ec3ef90002426e38800281536d8005a080022367f044802a0800a1f7a6d9082589d74c0002c08010bb3ee8f880065acfbc00a8080008902d0ec803c30bfcc00520bbe9000360911b1b0000248026080093500bc08802803a998021e1c0604035803d20c00c8d799d4000c096447700002c801608000a708002871352e900064bf03c0050080016708f2dc80360c98f0009a23550c001404fd14000a08009e304e4208018080421f0034b08056080080f002df48150040c3c0040080170f1fef0c80d80803d3701be6480bc08018e5002aa4801012d6a4008c8137f40028082313d00036c802a080642700e6a080260803139001864800c08ef8e5000014801e0800013173e0080a0021840001466dc5804422463b40210080456104116c803609329970000188048642b58003279420c0058334fec007a,
  0x790a000300800d2d0014008034036108001e17e3ec00482def34000e08033cb023ef0802ac259ac003637517000220812cf1000144806808027350007b48066082270b000bb081300f24f0003e100001f4e09bc80e8080085102b77c80f204958000040804c57000468802023c0f800a0535638007203b034005601d858012408080db00e16080060a3644057804f6f40084080eb63002a9480ac0800dd32c7e048032824860003414a4f8004a091fef300001c807e0801e1704bb38801207b89c0034080016f01731c8014b2e80c01720800281008fd080564118ec0052080013d03a380804e4fee9400302189040014080bd9500181c8042116588001c08203330002a0805605a2cc008260f5100006083ba4f000204804a01bb50058e04f04c001c152d2400b608000c708001392a71f1005e7b309c0024,
  0x364b0000e0800acf5ea6248084080a3870015f4804e1548100174b6af58000a0830211000924802a080b03f002160800208038c9041714804c080089fa66224802a080031336e97080241d362800060802d610035c4801e0803c530115e08036080cf0b001f5c815008000fb117834805416b4a4004a0473780096080071304e4f484b608001cd044ec080d60802a5f0018cc80320805689013a30805a24c164003401ce0c00068c971800484d4ca8000802ca38009a0a488c009c0801079005dfc802c0808159001d3c8190080258d013b24806208a640000c0800851193ac880220803ed700060c800c08000c75b33bc800c080165506315c81400d256c00120802719002530801c2d40c80038103e3801f00800aab075a0880141c6f600004a8acf800540767d0003694188c03360816b1d0004c8818c080002b33fcc08134342148017808423410000488044,
  0x83648d0000dc800a083ec800360809b1d00045c80062d9c9000029708a400100802f8301ee7c805a0803865015078806621d02c004a080016100a3d880b80cb29800205ac96800824a4e9400bcd55d4400288f3eec0020a8343c00780a2121b000014801c08000a30800257043ee5001408030fd02098c8040ad6a3c00d8080194900d80c81760800b23054850801e083003700069480a209f91a1000010816e0804bbb005c4483c03348ac0012080e8db0009708070080047f2fcd30804e0a5f54002a3c0b4000bc0801c8d0155a880881558080012199d64005c253a8400b2021ac800445ac350000c09c3da5000008803a0804b43000b048078046884007a1b1280006a0968dc00c008000350ace54803008dc3c70000248302080336700045881e00800577002ba881680807faf006688802a08039a10392248022a3cb60001a0802fab000e9c805e,
  0x1c008009008048970022088126a4cc9400265433500004134028001a0802159010fcc808a1377a000220800959b19534806e08013ff0050c0802e81ba54003e0845cf10000c8801c08003b300d5908020081640f002210800c3b2f48000c0802069026540800614611c000a080001f08001150c8fa1008439c798004408003130cf850807c08003050053b8806c0707400006080103f421014812e01cd6800f43ddaf0029a08125c9000a8c8048058a7c003e01c330001802ac80000c084b283000118805ec1245c0018080121d01824c8086805b50001208007c30020e480724c26b8007825a818000a080c4a50001d481281f642c003a080014b1fd16080360800a7500870c819a027e00016608025190f01a4833c0825dcb000354801a10152802560803d0d006cb48014cad4ac003c08087470001ac8012358298008a080ddab0020248084,
  0x80009d02f0b88036acf4ac001a2e9a3800420455a400540b7ed400ac0812eed00099c810208000df1c5180844c080038f03b738823408001a50f68808010197160002a2a860400360800427034fe08090080022d1bf480801a55b1b400b40807e2900032c8004033dbc00780ce724006e04261000a2242aac00520803307074b988008080204d137e78801208001010800313024015004c08026dd00ba3c80384d6b9c000a19ffc8002c080062f008d80809a080006d06e73c80540813ea100015c8006024828007e02e7c4003c0800053184704805a080b32d0006f08014080048103b5e8812a057f8400600828c9f000984826c448ffc0024063d64001e0809cbb000428804c1aff400018294570008a1161b400de1581c00006081b3d900012c80aa08001fd080025f084ee1001608000610b1dd480120478b0006c88fd5801ee08010c920ac8c81ba,
  0x800761004bfc80380765ac007855f15400180c54bc00184f2b540040080011903a0ec808c081ad4f0007c480120800043380180801c080e681001758802a08001e7b028cc801e112a880026082bd4002a02e2e801200afe68014297d664005a080097700582080800e3360048a024c84013e0b4390000c08002dd84ab488008040dd80046035d3c001a080220f10eb4880422384e4000c08831bf00002c805806a2fc00182e7c9400e002230c001601dc4000300801f970dd46080660800bcf01f0a480667f0068000808007eb0067e8801c0801bc5120180803e42b6d4000a08051a30004b0801808007cf03ec40812608009ef1306d48098080033722e37c8048cfc2140024080690d00331c804c080e9b90013a480b0072f4c003c07bdf400300f73f40082061ab8002a0811851003a5c803e08011e7000e088010,
  0xcf8f400260818e030004d8801c33cc600002217ab400220246780018917598005408005c906f3c0809840a570007c0800d0300a69880546c4d100020080141b01ae1080b40802ee7038bb8810201fb8c002408006cd01e91c80040800dab23658c80123fca50004a3b4c2c001c080c88f004b848012080001d415e60802a0800029343584805a08cb4070000188014566590004c024fd8003808047ed00047880e202718c005c0801ee301c6e4808e0802029074850801808001f300c1e080481367d000620804e1d001b74800c16051c001604d2f8001a041734005e080080f010728806c08011ab002580833ca10238057c08037a9000f90805608115ff002234804208001c100dd6080361ce80c000c080003b080009d24791d000a0801c9900115880144ac72000640800481013128804a078d4c0010080163904428c801413978c001208020ef000e68802e,
  0x3344400020808a4f0097f08040043d7000481c43a0002ab6264400d21321c8006e080cd3d00289480c608004a305d5c08016080048b019c2c804207911000840800761195f78804a0f7aec039c089baa300002c80340b36640572080010f00f1d0801c3b0d18001405eb70004808058f10003808042080011908005bf020d65000a0842e17000078803008003f1041a48800c084fd510002d0801e080189b02001c802a080f521001e60805a057054001408001bb08001c10ac055004c080028703360c8018081c5bf00054c80060290700060080247d005b50804e10da54002a66768000081822f0004c1dadc80086081ad43000964801c080a3e7001284801e01a83800508f2988001c08005d1013c808032270b0c00480810ab7004c54806407bc3c002008000b50327048094080f551000294801208220450006488056080055d00f7648442038058038008000c50193e88052,
  0x80030500cd5c815810f91c0096983c6001d808009e300543080cc2de118001e282b0400020808a0b0042b8800c080854f0063408012096fdc008a8364f8003c08004e112f850805e08018d101b4bc804813a19c0012080b5ab0091e0841a70511401144062cc023a08000b3593010802a0807e3500021c800e73cea0005402a08800160882f7b00003c80680803dc90327348010080051700bcac8014255db4002828afdc0018231474006208007bb0f3710805a08007d3028804800c2036bc004608195a30000d8800e0819bfb0004ac800a080051501cc08804a080a7fb0003a48048080753d0002a480f64e78e800e45e8bf004f20480c400ae0815f35001870818c7bac88002815226800080800da3006b48802a0804e4f02d944801c080049d0257dc80120800de71bcb28803c080183b004dd0802a080060702055c804e0d54800050080286700ef608016,
  0x8000c70d24b0801e12e01c00309c312c0072080e46d0002708012081bd45000ce480025b66d8000c081865300011080540c75e8000408097490030608038034690002408032a700a5988006080146f00d35480d2080b855000cf8804e581974000c9d1d7c005a433a50000c0b5b26b00000880d00472980014080004318ac90801693bff4003c16d094027202621803e2080183500b22c81220892d430000208030080152905500080d20897ab90000dc80181e4c3c0006563f60002201d814004a3154a8000c0800bf50021708004080035f051678807e080079db5728c80669f5fa0002410001611959a8804210000250ee0ecc04a08019450e2a00807e1e298c00065524b8003408006f700fbd080a299288c00240800b5704025480020801ead0ad500819638bee400f20875c5f0000508142cad6dc002a0f59580032467a04007c,
  0x25ddc001408020c500760c801e12e4b8005208001fd00be44802607df7800300a874fb000008800c08353e1000050803446dc8800200807fc300024880280800dfd2cadc88014057f50001c086b4d70000d8802602312c002a90a68803d213b08c03b808009fd43a37c801a255a10002a333074002a2e6a18000c0813ee50020f081201188d0000c0825f810001d88004080004f08000679ee2910054080157d1865b8806c080017552143080180806e45003ea080441ca1980016703a04001e2d42f000080800713123520802e08001c900ef7c8024039fb400e408060d9001d0480a804b30c008a0800815008f1080a408004bd0c4438802e08000e30b1d2c800201b508003608000b507112c8064080391d06a25480447e001c0034080d27900011480420258000210d8b160053401f158003e119b9c000608004070f59f0804808000890468208028,
  0x800a9916288480286cc024016e0800e6b02be3080960a125c003e062108000a054e4c006e137378004e08263cb000c44805a080a3e5003958806620d16c002e0802b7b039660802c019768004e08002ab02ad3c801801a104024c080b629000cf4811a081f6ff000110801e08017cb038bb4800ac17520002408018c101d26883fc0804dd70005a08048033c9000265fadfc0066082b90f0000b8803408010c11692f080c80800527344140809a1395e400a404100c010c0800d1f04cbe4800c0800c6d028aac800c06ec64003873d00c004e0800371005a10804208006d9135afc8024080fabb000104803a0800fe9014fd0803e086d65d0001f4804008000fb0800191022e6d00321163b00118080049d04b8a080e00385a0041a08226b7000644828008000b308001b118e8bd00320801609003cf88046076ca40020080080f1b1c648028080038b0397ec805a025968018008006850084d8807e,
  0x80031327f8048032081b48001c1653f000d208009590049d4802a0805c5101630880060800df304ac1c80b69b3c00003c0acf580034080094f07dca080b0080006b080020b081641013008000a70494a0804e08001a5059de4800c9310ec00d43aad34007c08005112e5d14800e09f069d0000108034081202b0048488014059960030082ba6000340800d1300c348808008004190038a882b83e22e80114090020000a08249d30002dc808a0800175048b8880480966a8008c0800b7b00197080240800c950150b8800a9d62b4000c0ed03c003053dfcc00020802a250014a8802e08002cf05d6cc802a484248007208008bd024e7c81be2354d8004004e648004e266eec00423152e80054317ee000960a844df00000c80aa08ec1d9000020806a080112d071ba48162b151a80002a6f00c0010080048bd5d6bc81bcb157cc00bc477604000c,
  0x5788e8035408008230052f0802e69d79400420800eb7008e50807e0800059037c4480840a63c4100000c80381da44c000c081ff2b000fdc802a08004ffafbd70803a08007270b5af48048098917500000c80061095c00018593e500098084eb81000260801c080a5530014b8801a0802b69001bd48016081d02f001ab8803c08000b308001df14e471003c080031d8776988096080075500d3a4800e080069d01bb3080d033d23000f0080185500777083a20801df500200480200803be300085480180be8f4003c03d2a4002e0804eb500a218801a08002dd00b5cc8058080027701551c8020115ef400300800223cc425c802404507c00760813feb00135080484f04400006080249b013bb483140392d401063ff48000120803f0b002574800e173ec0002a0855003000094804601b720000811d6100024081adc10006e8800608a62c00280807bef0009cc80741422ec039c08008ad10e67481c0,
  0x8002870094b08006082bd930009b4803e080e42b001dd8807003607801340ca8a000a20803d210004ac804e080002b08002ab0a6901000a20fdb4001804ea7400ae08023a7003f6080c078f1e0009807e73000a808003550308e080fa2bb90c006c08112e5002784801808001610131f4812e080570100e4b882d40806ca900042080ba080005313c3a4804a080048b06a618805a04fdcc005e084234d000288801208000b307a4cc803c0800ddb0122dc801808005f300314480088aeb64000601e800008208006fd172ddc80741d56ac016808025d90126148240080096b1b4edc8048080028d08005a700ec250064828504007e206490000e0800dc90481c4800a6c9b4000a2080def10003cc8018080052f00345c80205b02d402f20211080024080004f04db208036039aec001e28d3e800140804b850012b0804e08000df02764c803c083eda300005c814ab3ac080058080003d08000475d5fe90140,
  0x5653405dc3e014400180803f3d0004f4800a08b695f0000488006080cf550007ec800809bdbc001c7bdaf4002a,
]

theorem S0 : RSFrame.seg 52065381000000 52065381998510 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104410414411551554514555554551515555555515551555555555555515555155555555545515555515454555514555555555555555555455155555515555551555555555555514555555555555555555555555555555555555555555555555551555555555555555554555555555555555555555555555555555555551555555555555555555555555555554555555554555555555555555455554555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065380991808 0x0 D0 7652 = true := by decide +kernel

theorem F : RSFrame.finOK 52065381000000 52065382000000 52065381998510 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104410414411551554514555554551515555555515551555555555555515555155555555545515555515454555514555555555555555555455155555515555551555555555555514555555555555555555555555555555555555555555555555551555555555555555554555555555555555555555555555555555555551555555555555555555555555555554555555554555555555555555455554555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065381 * 1000000 ≤ n → n < 52065382 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065381000000 52065380991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065381 <= b) (hhi : b < 52065382) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065381 52065382 RSData.cov b hb hlo hhi
