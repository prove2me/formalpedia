-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999890
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:12:27.097165+00:00
-- url     : https://prove2.me/submissions/1b3ed772-d7e6-4086-b6df-7e3af016774b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999890. Every even n in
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
  0xb230400049537e4043201fdd000ae057dd4003208495000168231f4000e08a03cd000038800c0881b99000050801e0803d8500b73480460800a39001d8880028cfc0c00960ed3e8001e28eb2c00ac0806fcd00042c803208eb039000020803c08008e90040a8801e615734001c16be04000861eeb400c601d37800ae5852e4004e080236b0d6a6083c408ad980056a6cebc00121b74f80022c70a94008c5d589c0196080002f08000bf0849c100f60b5044001a080022314e420805e0800ae7006bac803208147bf000400802e080184911e11c80d419826c000c080b40b000a7c80182709f4000c0467e40022ab70c800300806e75000378800c0806b9f009ae080120802e3f0a85dc8030080010102619c80200828e71000364808487b4a40076342ac80020bd12c8002e160bfc003c08000df08b614960e,
  0x80169f003864805a2c1f4800240b1030001808001b100afe0803008007c977ae408032059fb4001c0800305080035b0263f500300994b03000024801a080397903ac9080420800b7b311474803a08009f70285a880780991f800ce15e84c01149fba1401541d3a6c00140807e2b0016e480164e1ed800200800d2b3306e8801e080266f000c8c807608000ef0da400801404d0d8007e08008db584a14818c045db404380800175080024106d03d002405251c001c0839b33000084801808012b301650c801408003290084dc801008000610a5edc801801f9ec0002182b1800100800e9b0016f8801272182400aa1b2b100022b24e5c000809a2ad5000014809a080ee0f0052988012021ec4004e080019915d30880083555f8002eaf8e34004e08003a1003e40801e0801b9d0118d4806010f7dc031808001df01b15c806201cff0000a08064f90064bc802a08002c514296880e6,
  0x801bd71b71f480140802db3000f448006028e3801ae063c54032a0800a99001ba8803601a67c005a080b91d00265880080800955a3cfa880c6084281700042480120815e99000b08800402cc70003c0800eb9147ca880b0088fd83000088801608005c900fce480b60805633003740802408002cf0558f8803608003f1051bfc80300801d530007e4804810b95c00660805da300bd50818442a5a8030e08511f100023c80180800425004c6c800402292c00a20929e8f000030800808001f700f8e0803a08096c10001a48048081e4eb0003e482ae0ea34001f808000610800067ac09f10024150bc8000a08001cf008724800663001800060800a6715a374800e080d6e10020c080421353940022080015b0128288030354a68003c04eae0004408017bf001fb880ea080048b42b48c85040802acd01055c801608005d5005550800c0800f0d0042a88006422dfc000c85af340018295efc009e080006d083738808e,
  0x46b78000080803e230124d080160f6e7c00240800d0f19dae4802a080c3070047b8805a9d1cdc0054029ae40006081381f000b4080180800397c29fd0805009c2ac70000108022080610f0004d4810447b04c0384080c89300055c81aa045298007c080089b0088508072068244000c082110900086480d8080015d01575c800e01a968007e1dc9b400040802d1d0027b4806c0805fe3002844803e08006859ae1f080b8080b66f002dc08024080010170ec18803c02388000120801145000e64801a08076c30026088022081e41b00018c803c09f144001408525c5000034800a058e90006608004ff01155c809208016391340c0807609d621500000c800c18225c003c0447b4013a0492b001f00800bdd0b5d10821025ef300042097a94003001f08c0002144cf800460800eb1153cfc801a04643800c6080014b3bfd1480060290f0000610cb740004,
  0x709e1800600800f176be248801804d29800563a456c001c080083f084bdc802a080116f0df2f080c6148c2c00204c0cac001e100003d95bbb8802a08023270afe5c803c3393ec0016080036d08003df0061b1018e04f3ac0444080262705cd9480100609b400721b8cb8009e22bed4001008154ab001c14801a080c59b000908809c0800bcb15d7e0805a1d971400280800c0701abbc803208073bd0045888040080a3e70080888036024654001803888c001a080049d07ef38808e0820b690003fc8062080039701a85880c41113c000380805a7f01a95081020800da300ec3c80486e6fcc00760800067022c50854808009a300fdc081d40801f9d001f58809608003e5015adc801608055fd0012c080180801387021db08036080008908001331b06550038080006108003fd03053d004208024b50217f0801c101208007201ead400600800cf100e16c800e0800065080006b0485d900460800061080008309b6dd001456948c0082,
  0x1c7c04009c1784c4009208050930006e08066080012501ceec80460807aed00112880480801b2302266881b837959801cc0825fe500063080c60832ab50004a480020806d610004a080580b92b000bc037ac80028063768006c385d7001a001c270017a0964fc00d831a94401380800af305099c80040800b3f8e5624801a0802f11087dc0809a49710c000608024cd000780802a14c7b4003028968c007a0cee4801540813e91000b7080441a19b800467724dc00260801391038830802e08000ef02aec480922c029001381e3ce000100815e350006c080200800445011f808094031b18009c3326a0003011c940040e04d79c01e8b5674400e861d334004808000653d2684803e37dbb80018080229d0047a8800c081f415000230801cc009a8000602d7d4009208059d10060b88066081df810003dc8142,
  0x800e9b0049ac805208003b9003d808056176eb401360a3038007a0b8c54002808001b706af2c8374080570b002944802408067e500097485d4080ebdf002574805a08102230007c8805a0800d13007c44801a080141b025610800a05e9140020089427100008c800c023dec00280801b370054e4800608018eb25a89880608e3818000e08cafcd00001c80180802dc7000eb4801608001c1260b5080180800b5700c78080020813b610000dc807808a5d40012088c280052080008307290c805a08000c7013dd0805a0800c3100146480200800815003f8c80462d4e900020080051706edb0801808004690800907003aa10054081d4cb0008f8816008c5d0d0000488524dc18100186081fa1100178480340803413002694803e080a6d5003680804e8d7184003a0800f25055050802c139358002824c8e80030068e380026088647700008c803a140478001a0978f4002e080e95f003318800e084de030000348040,
  0x812b7b0005488004284190003c08001c900ece88048080089f403968800c080120d012f30802a08018371c9194801e849660001a08065930003d4804608001df00df20805069e9c0000a080038b5d6dbc80301188e400200800bf516bfd4800a0866437000078801e0803e810004ec806c080266f045f8480660800b93109938800c080008b037380809e061d8c001c0801003063444801e080015d7d8d1080ae08035ef0086948486080164f0280c8803e081799b0001b4800c080c881002444803c0b1124002208235f7000df8801a0800fef00f134801e7935680006205e2c003a22eeb800181449780150271ea802dc0800ddb09b0a0808002dd60001099dc8000b4080051b11f748801a0800c8305a794801808e1b400ba08006df0800713002bc1000408006d304e2e880300800d870497e88002080715f001bd4803a13fc20006e080787700063480060df7d800060802b9700340c801208035b703d6d88012,
  0x80105104ad7c81de080025f0b6250805c08019ed003f688090027ab8007c1578c000d808184f3001dd081385920e00012066e3400aa0580b800a61e59ac00aa0438580028080001f1a40a880420808af5000294802004afbc00060d35f8008208004fd087ffc803c080575f0006e4803e1ee6f0000c08024d7000fe8846c08005ad01830080c80801a2f181cf080be0800c73157284801a080041b00f140801e0801229002b3482aa080281f008fd080d8034c80000c0b9988000c1f623000b0080422901d4d080180801ca3000bc0804ea4f4d40012080010d080013d06f201000c0800209178018801c08023a7002790807e0effac007e08004270153d88008082146f000f98804615ad7c004208016c3010218800e3e3e6c000c0327bc00281e87b402120823a31000eb081920806ca1000344831808000c105f45c80a8232a5402d608824f30000208004084fe950000488020,
  0x6dfbc0000c080334702515880301625b800240add0000c27a000c017a0806ffd000ed882340881a9f0000e084ce2575b4002808014e7124464804e08005a7060fa8800c08045a300eb8080320485ec000a08018a721c558804e2a32dc003c080179b182424800c211044004208027af000708805408006f168e5f080924c958c001e0c5170003408001cf0efc588066083ea0500006c80540800f95018534804a08028f70008608030080b93b000280803a3b120400021219e800183cb67800c40801b7f1e7cb08036a88c1c00300802905018ce480240800a134344fc802a3ff228006c08016f7000cf080560806fe901b394802808003df00aecc80ce22607801f2080401b0016dc8150140d14000402067c00543f6ffc002a062e5000180806c5b000540802a080091d5f95ec8066087f60000c85a808006209403c00be0806997000798803e,
  0x8036ad00056480140806467009e84807c08007cf112bfc801a0800a61238d1880128d1a0c003604a61800160800f53009b0481520802abb0049a883000800641103cb8801c0801b3102f3108020080438d054a10802208001f703bab4803806575c004608002a508003b901e691009e7aff5c0022414a50002a080591b00a614806c0800b0315b16c801a67cf90001808017e1028a60801608029d7006174803c257d0c00060800a3d4931d080480800209069ba0803eb429440064045354005a080051723e2a88056073154001e080001d5b4f00802a085b2f100022c837204176802a40800061080012503f48101e2778b6400060801aa7008f308040080095502af90801208dc14100003c800808007731141048048080006508001fd1f2e6d00040804459000eac801e02629800240ea7e000c608000432b0a1c801402460400a23f0a4800b808003d70041b8801a0405c40046031038009e0806b8901702c805e,
  0x750dc00100800b291c104c802a08001fdcd0cc884340ecc800016080010d04293c802008080e10008b4806608c69f7000038802808021c10065e88014d489700028080004906df80808c151da8000408003e5005b2080a4080015b07caa880e8080004f10fb48804a13034c007c08773e300006c800208006ad52b50880283949f800600800049af6068802c0861a89000170803a0800bf57b5f0482780804be3007a8c80600803d3300b3ec800a0809cbf000258803008040a9013248801abdac0c00228bfa40000608010b100aaac808c048944005a085e12f0002c8807644fd8400b60801d2300b530837615cf0c006201aa20002a087c15300008c8066080023333fd4081920805e270011d480060802b1302dd70803c0802d71019618801c080a31f000f608018080085f00d050803c083660b000558803c08083e9004440800601ef54000608000d396edd880242927a0012c0805f33001338811a085e54015c,
  0x125160006c0800a99006318804a0803d2d00c16c80520e91f000241d48b8000e082c5fd000094803a05a288005a4dfc64004208292f9000a80803603ad1c003e087ea99000098809a0806079026e2c807810b2ac00681aebc400e2080585b029160802a801d4400fc2e46ac018e065518004e0205f4002e2173800032080749b0006bc82680b502c03860812ef5000340803c080f971000268800a1bce4c00ce0a6f40b0000088004940650005c028c780042119be4000a08000ef012fc0806808006cd00655080e2080143300576c808a0800139080035b05d5b900fc4660e0000ea64cec00040801511000da48024080327b09a5cc8014675d0c0090080314b01847c804008007db0027fc809208005d5019c78826e080a7b9000474808a080597b002178800e080032b2c611c801e0803469002180801e81de1c001e2c7fc800ca08005cf0cea3c808c,
  0x2d28b000424809240156080025714a1e082be080a82900933c810e08040df0124c880140801dd7038c60809c08edf800ae082d34f0005a4817406599c011808049550047c48068343cb40054084f1bf00023c803c080be150014e4802accbb300012041f840076080149f1c21e0809047244000620d2de4008e31c9e0001e080091d596bd4806e08013c3033b98801c0800be9056850807e08000df05358c80666d0f38013e095eacb00000c803208086410014f880401cff38001a081576d000a94806004e74c000a08025070030608032154cc40222961a18001e2ee4c402708d118c005808008f9003054812808007eb0028fc821c08000b302f2cc80a6080037300673880303456d800060804d29012d14802008019ab22386480ac0b42dc004208005171c4130802a12870c0012091b801000018808489a7b0001403a7780018a29c88004c,
  0x80011550d7648058141a4400427fba50001e080102b01a37c801217d7b0001208007bb5c7c54802001d9ec0070080002f058c74803c3df83c001a0805fb3005f00802808004e100d890802a05b08c003c08053ff0078fc802608019990997788028080154112d33880120801d4b15c564807e0803367029fe88008080076d00d8f880121ab8dc0028080115f00558c801e0a2a08006c4bfb7000421234bc002408023c9000ec481b0080156500180c806e08018d9067558803c056530000a082cf5900045c808c18c55c0030036bb4003c0806673000c1c808402036c002e0d645805ae428594012a08180d70001688008179308001ebc9fa400040800359005fac8038b027d4000602dd280010059808006e08002b32abc1480481000017114ab4808a13f9e8000412e8800012063684001e01f9e0005c080123701ded8810c,
  0x80368f01589c80ca0804f7b002ef8800203133c004e341068000c08004cf0043c0804208616401023d5718002a080158f02db54801608002d70562c8801e0800f290010d4806008043e7000c248020080085d4a6bf48036acfcf0016c080067f24a5d881b21ea5d4001e17d638002a08021d7016424800608127fd0005c8803a0801237486dec801a08001df0800409014bf1009c08004450089a8804eb66aec00ca216d0801f20807de9000e64800e0842b890002c880240800233007d208084030728006c08624a900008080340800a310434b8808c08096d1000500800408005db004548808a0476340080080051500934480702ecd9400080814651000d84800a0804c3300186080201826600034080179b000df880e608006a30307f4802e080371b06b490800208006410450ac80640800c83134a6c80f8514a14001c0800b2305fcdc812e0800ae730afc081440800fad39e69881262f8094029a57cb18029a,
  0x8000590800373070e4100640800097a2d848802008002abb3b768804e081d0b7000b2c80a8032f54009a080017b273f18829a04e7ec00965cf868039c08002cf195600800808330410000508022ad9afc00420cbb380044100004372dba0800608009e30064e4801c0803bb7026cc48096080c5750009f080080cbf20002204d0dc008c0377ec0094417bc4003808006834abbbc8024080034700fe1480220800f0b1c62608042d1b734003208008db23b5f8804278b3ec0004133d04006209c3f2500000880ba06550c003c44fef400420b99f8008a169d0c01660238980726080018514f244800808000ef08001c1012cf500960801877012a1080161a6904002c01b0c400041637dc0074b0d67c000a01dd4800361123a400560eff9000600fd07000405850f00062085299300003480240809efb0005fc800a1622d00002,
  0x8006ad06eae880280801609001f9880480aae38036008002331c4da8827c08005a7117ab0806c080015b01ff98808c08062d70002608024081a180010080c37f007698803e082573f001184800608e7b9b0000108004021c18006208069a30010f480d2080100f0132408036028de4003c3e6d9401b408016130013ec806297a330001808000970efc00802808178910014108078080490d01adc080140d4b78002a0f7d0c00c404554c008c0800047080006d0375dd00160804c4b00832880d80800209014d1880ae02fff400c0029d0c00aa080d43300389880420e8b5c00126cd0300016060a2c003208077b30024e08400082296f000420800809df70009683690c025e39b5b8016e1148d400420800a97005de8801c0804bbb00da10800c08000830800115055cf90030942888007e080020910c644803836a894003a085698000e080156b001b2c8034080125f0012b4801a,
  0x8e97c0012080151f02a470811442609800240807079002620835a0821965000364810e08007b51016f082aa04ac04002602453000b80fd2c00008080032902b25080283aff200002080bc1d0050cc804c0800ce307e42c800610b498001a080006517a41c80f00342c4001e080018d08001bb00b1f9003c0800af300889080e8080357b0076e080020804a6b0004948006219a30001c0801d6300b59880488e5cd8002078e96800ca129fcc05d661ce180212080067f10bca4805408078ad01346c802a08016eb0315988010080033d0cffa8808608002ef028f0c802e08000a30c7920803e08270c10000a4801c0e400c003c080368b000ec480440803071000a1c8022021ca80150080013908002e3039679001a1134bc001225e0d000660816bc003a01c9b000060867fc005c080074500413c8064080018d0528b4806e20dc58001e08012c1006cd4800a119b080008,
  0x84f2e9000048800c0fe0d000420801e250008ac803c517c8c0266080244d04e4888058080fe270010f8800c0897c00006080a5290044ac8008cc8d5c004c080db6b00042c804a0803aa50018f881060800bfb02ee3c80180ee29c00240800089080008b041d85002a09366000305a3fc0026c1236f800ea15fa4c00420e3ad00058080060dc1d52080501b94400004080004f244cc8801a0803daf005b1c80960800b2300141881800806c0501dcf880a60800301080037701aed50380080055d003314803a22a32800422735f40032071cb0002270bb1c0020080041b20824c8088080010d01ba4480080809025002374810e542350003c0878a0300003881300901911000018803c0801a4d0152a080148a821800280802605020f2880300801f670d1448803219a3fc003408000491e79d480660895a91000030806205da7c000a080048b0d60f881144b52b0001e0800517013f8c8020,
  0x1e3d403d608001f30fd50080c608066c500963c801e04210800620801dd70122bc802208023590e06d080480801a930158a0800e081db6f000184806a0802eeb02a09080501e92f000640802ea3019ea88018035b080068149b48008a08001f30a6e1480a2087790002e080008b08001b1029185000cd6ccd400120895b3d00001880fe04fedc00d208040f7012dd8815c08012b30055008094080010f080018501b25901be03a0cc012a08054a90005e8800c086dded00003080120801f85000e648066080029501c50080380800f3106a27080b2081f7330000cc824e08022e5000c7080ae1fcd3c00e40822283000604802846206c001208005bf0160c8801808ff995000048800606021c004803b4fc008608013bb001b2080582fa57000428efe9c013a080b69b000f58812c080011b020aa080a26c33f400305ec67c0318087692700004c8030d1a47c002e0e7750004808008dd258000800c,
  0x91b4a8006608000d3080044905440d0066080065b4e25d0806a08004d508a7ec8054083c3310002ac801e6b40d8003c0800133029c408048043bf00092080008b30d144804e43e4300052737274003696f060000e0801b41001574800408002ef1810ec80120800425007788801e080b0cf007314806608b5765000030802633c2b400c608000c113e608817e080074b0fef4c843807272c000c080159109866481740924d95000024806808006a3346574802808c461f00002480320801229004568800408007db1f70408042080a3f10022a4801e0800313007680801e0800557022a348092080160900182080d8471670008a080316100124c8010667c14002c09df540018080470500041c802e0b7b58003c080016100f360802c9d77380012080332503af34802a08008290170b0819808000b508003a901f36100fa17c8d4003204ac68006c080033703ce5080a01d4030003c1bc738007a552f94012c,
  0x801475001850800ad09df40014a7561c00580801af300b004810409836cb000014810c25c55401d608015b51156a8805a080edbb0001fc80c401de74005a120cd800361434cc007408021e500086c805a0801f85022d20809008011fb042bc080101ecd2000440822951000308804c04338001440848b7d000048804458cff0000c05d488004208061ff001b4c8240719bdc00100802fc301188c80180ad7e401f208017270250e083d20800b510a170c807a08001510101d8802e082cd1d00008480741159e40024239e0c001206c1180010080083f2fb78880080800257080058100aa69004c02bdd001822da274003008015cd0128d482500847be50000e480121c51980020082d91d0001a88022080048b0435b48066080006d080007107ce490036083b1a300033c804a080fc97000458800c1b2380006607f85c022e0dd97801c2084cff10001cc821008085870012448096,
  0x82dac90000508018080041b09f400807e0475540004080050900fe1c80960800685d642b080440801f750081f88010080023bda3f28800c01bb700020080025f00a51080480869b990000408198028df002d6080457d0015ec821c0800805298e04800c0fccc40058080893900303c80560800af30088e88094626550004808000e3414000801a31516400162e28a0004e0800e7500c15c803628711800d205b1ac00ea0873373000060808602edfc00341de2fc0008080028d1d029c8028cb994c0060080597500969c8036082b7ab000360801208017ff11baac803208021fb14bb08800a080312101197c80120804897001aa080540524880026080003b08004c704d9cd00280800ef900201c802a16fc68006c08000ad015bd080de0c1af40038116cfc0118144e040020081666d0016e4801c08149b700258c806e4043c001d808003b30069f0818031a8500074511dc8000c,
  0x80ca9d00788480142abe2400540800fd11b8b248016080266500de30817a080019900a2fc810a053168001001ff68016a06691c066608c872f0000288034080052f6d8060800c12c108003876c5c800120550c4004207ccd000280e50e000129a05cc002a081cbfd000b2880300803ad50004f88014045760001c0807d77000f78802c039730000a04cfbc000e5fdaa00010080050b10128080380816dbd002f3080221203e400ae778230002ad3f3ec0138080136d00636c80b6128bc0005e080009d0800a1f016b25003208030e5037e2081600805f6500096080366666cc027c11b674035a0801163082788801a08254c9000f94809a1660e0002a069c6c003208010f1002a5880300c4058002408a5800012257c8c007e081089500076080ca0d8b94013e07383000d22b830c0032080263f007408800c,
  0xc468000d203069c000cbcbe540002036bc0001008002694d0ee080307d4fc0003c080058100eb6880140800e2f683f60802a080015153f624808e08001a503117080420802273009c8480020806e81000de8807c08009050042f0800606df7400200800ed5007c7c80a0031cec001e0803173000648801ec4a33400120800bb9055758802008036e306e588811e08163f10011dc8018095c08b00000c801208034190038b8800837655800282397a800200806e3b00c0f880e40800059039f7084f0080244d00a890818208001c901d03c80fc08003775184ac801609cec37000018800c08007450311d08018080038bcc3f00800c0b65f8004e081c71b0002c48020416cfc000c0800eef03f7c4808a08001a5247a20805266081c004208029e300d428800c0809df10001e080860801cf302bb3480040829a3700018c803229f5a800820801b2300732c80660800bc300ccd8804e11d75c00d40800abd0066448004,
  0x800c91014c5c80de08009a32f3ed8803408664000140801505003398803458d8500050190f90003a08006ad853df4807411170c00820666900018080078d00db00803c0801b9104e3a88008818968000408ae463000030800603ec4c00500acbd40040080043f003eac80ae080009d2252588230080417700bed882a408005cb002ac080965a360c001808045af00149481b00800101015a2c8020031384005a14bb700046080004f04569c802647a7e8003c08007270125c080120800b9b04b224800608015370036d080a8b6a340005a080070900ed3480520801b2f1e1848802c2a9b900004043c080024080179b049140803c0827d2d0001f880483a38d8006c082fdc700036080020800a7501ecbc80461fc2f0000e080015d0800257080045056a0838600226080052f0d497c80360b1018004a0801da50be484804208002a1005dd0806408029e901a418800e0b24140016,
  0x801733009adc84c801b8240094080051b007fbc80200800e57010f2480124c317800280245b8002a0802beb01c92c802613206800760803623004644806008006532372ac80180806493001ee4800210df38005a0800335013754802a6df660001c959ef800361cbb7c0006081522d000a50800217aa3c00480804429010ba48058080073700c9fc803802dcac000c03203c002808000e507ea2c802a0800509388a40800c080b04700934880ba05238c005c58c5740480029ecc003a08005ad1cb6d8801e0800dab00a41c804408053f300debc8058d0d0ac000608009fd017ad88054049920001e080045dc9c1d4816a0803a5100bef081020801813002fec80464dff40004808006f70c0f30803c080032b018df8805a0803dab0023dc808a1e82b0003e0805f3b0092a480a8080018500b4f480ac2475fc0002080e621000c98809408003550e89e081c4167048029a,
  0x80099b16aa3880400659b8016a080824f00076c804e080e6cb0053a8812c08000b3080022304af010216080e369001dfc801e08005d500c628804608026270022d480060800115014400803c081a5c3000198800c0f4dd000125e494c001809030c001208000a30800455034009005a1ec86400120345600018080016f29997080300800d8b0293108062080274d004e44858806b02c001c048264007a080006d075c50805e0800d810dce548006531018001a0801c33003dcc80040818a3f000144802408362150000b480a81342d4000608124cf0003d88038081649b0002a8800a080048104f77c800c0d227c00080800779004eac8040080016f18a2e480546491ac0066180c18000205b8ac00420dec40007c10bdf8009601e5ac009e0800a4900cda080b808aff39000030801a02ab0c0018be0544002e46e150000e08007bb00c8448010080172700a17c800c68025c0344,
  0x82c6a700011480060836b390004388030025b78004a083ca7f00055c802e0809ce3000e2880964a636400060804c0f001cb0801808802f30000c0803c081be29000228802a089b3290000b4806e08006c5016fa8803a09f5b2300000c80383af5ec002805c40c0360426a74002c08068c500145c804808012fd00394c807e365ec0001e7f330c009408016e100381c8048031e0c006608044bd001380835408003fb2020088018080062b004248803e0800463016814803c0800f95193e1c802a0800b1bbf7d608012080040f00f58c808e080003d08003f10494a1001a08000ef02593c802808abc2b000024801414e2640018094179f00001c800624ea58000a080213500363c8018d853940150080062f03a8e4800e20d308000c0802b270314e081b6249c74022808003cb00c694800408005d1008724801e6d5ae00006080004908efd4802c0800061027f8c805e85c800004438ac98000a115404000e,
  0x8010210290e88014080025f0221c080040800fa702a318804e08139db000384802620225000fa41ca84001a08001251160d88058118038002a3eb38c00ce080a7d1007148800a080151f00a62c820609f3fd50000088082084010b0003b482c008000f104c804800c14656c00240800b3f063de48022416dc00072080094901077c801402e4e400a002dc2400ae080a2d10001988008080013900e3a8800c080009d01e350805a0800dfd0025ac80ac08026590b4264813276a70001880801d41001b10808e0803263000f24806e73af4800220f28a400500809d9f00532c800a0807721012f00806008011392577c08108331e3000660804735002364802a0800377024b7080080800f2506a90081621cca74006008006f7764954801c81555c006608008710146b8802012e818019208019b5013e7481203bf08402b8214384014a0800241013b70802e08002f504bedc803802894c0040,
  0xc6850005808001bb4c9bc080140801b65043a688016228cfc00420800eb7048be880c20bb06400885fe614001e0800d1f0057a880440806697003eb0819c022b78000c08014cb0078c0802608009230091b480ee08006493deee881e008000e308002e3076939002003c1b80016080173300402c808003a46c0066400c60001c080058f01d9e883360c2454008c08211870000c4801e080074b091838800a0801f9d0e0db4805c080187f01362481509089a400700832b9900008480b00800e710231dc807008000a702ccf480e02e505c001008000290b546480200c604c002a08014e300ee5880180f0ef80028080335b02a49880ea42c74401100e7a34028801d6cc0256107688000202a4ac00b4063e54004608000d304d100806608048a1000bdc809208a6cf9000050804e02a82c005e0a33c8004e08006654ac16c8008080051100640c80dc0807a27007a648276,
  0x8e48d0001e08018b313cce4804619eb8800060801b2f007cec808a0801d53071e38801a08077d500047c808a08013810c07c0802a0235f400280e754c001205b96800668beb34003004328400bc0800fd11d086c808a052240000a4bf20400f2080034705b1f8803a080bd4002c080397d000d64817a08023d5000cf8803401abe0011010a780004640733400140815be100041c8030206d44004e036b5000220800025080049d1929b500780861f310000e4805415c054001e08000970800239083b3901fe0803e05000d1483a20805e8b0171188144080006108004c707c711003008000972436f0805c0800edb0124788084092a67f000010802e08059bd01980c801e1c0548001e080e6c500120c800e08100150000e0805447f7c8000c81af6000845bf718001008001d3018a08805c0800455003d40805a08000590351ec8052538ff8004406392000cc4a9b78012c,
  0x80003b42a68080140800a2102dfc880700c32b80012080034700eb8c80260bc4c8006008002b308009ad005a09024005fed800840801ead04f940803a0800119265b248012080038b005658803e0800d210444bc80040800ec365e1ac806c0333cc000608000e3129fc0801e0ef694001e2412a8007e01a394004419d4140282081798300194080fa0800397a59d5c83b6080089b0022a080280533d00006083377b0007bc806e08000430800089cd9cb9001c128610003808019db040180804208005032801cc8046080419301a6d080020802b31000544801c421fbc0014080074f01d63c80520a25b8005008003a902213880e408006bb165800803408038530031f8805a2c14a400982300a4004009ff90700000c808c5f333c017e080207d0ab72080480807fcf0010b0804e0801087004434800807e65c000cb0548c00b408022870026d4827402a00c032084994c01360800e5d00471080b0,
  0x1f144002808001cd1b482480020e70f8001e52d27c002816a394000207715800227a8e6c00060464e8001808010f11377a8806e0562c400401186bc00140fe13401660804b1f007b48800e0800c0719bddc806ad7f6b8002a10b1a400068b2a98002408114350004e080060238d4002a08000c5080015d042c0100780804783028bf0822e0800fa109cc0c82300d82840280080d28300056481803b27c4000e080098f02daa8802a0802f45041104805895fea4001a083154100070080060800047080015b06b86500466115980032084fe1900008c80fa08001df00e01080d4080f2bf0002d88006813c5c002406b744000a080001f1f1400800808016750031d0802a080ba410075dc8022593868000e22c90c00640800e7d01001480600806371000b4c80a40839cb30000ac800a08000a7571b7882f06d4a88048c080ff2f0000e0800c08005d11c57788064,
  0x216ae40004081bd450002ac8024080046903b4cc808c08007c3002bf4803c0814141000efc80221140c0037208001b117106c81b608006f10032708390066c30000e0934c3b00002c8010234edc001408178790000ec8018080030531486c80c02a5a1c007c080015156dec4800e2921a8007808153c5001b38802a08011810f6a04800c080730d000a34801c0801a210205bc801e080079f37b018800e948944009a01e2b8000208000c5080017f01a7ad0018081568b0007f481c00801091054e4c8204083f9bb0000548048086ffa700003c800208025430c62088028080c2a7001878800208085db005c9c805a03bff00010110a30000805d580004c049e780012080008937368c80d42d88ac0042080136d039c388058570108005602983400180800a8100271c80401c10dc002011633c001e18b03000241abd78012008026830008d88354100001740d4e0819e08002f907e29c827c,
  0x79eb000220808a1900651c8018080377f0135e480ba01b528000608046010060e48008502a9c002405b454001e080035f005f18804034ed98006c08ead001560809ebd00bc7c837a3418f000100800241c99f90803208008f50382cc805450fe340006c62d08006a08096fb0018b48032080100328382080a003ca200060031ce0003605fc3401765ae31800f61de154010008011ab004ac4802c080103d022cb4801002394c000c5225ac004e0301b0002a08005030da4b4806c0812db7001b6c800808064db000c3480403ca6d400da79aa40045401b1c8014602e96c000a08001f76ed10880aa50c48c000a095e70b000030804a0b709400fc2967ec00040895ec00180851ecf00006c801801a67c00980c364c00a006ea2400120800a9f005628807820809800140a593370000108006,
  0x8004070345b0847807416000860a653400762d39a8000c0802a01041f10804418a49801420800dd301eb64809812804400c608a08801980815091001478803038a4a800ac4057e00020bcabe0001c080006b13e408804408052c7037ea0800a2da314007e05c3d0004a07720c00340802ac508eb84802a080433701da0080440817cb3000a28803c0800e5909290080280800097548a3080f008083dd000690817c0924793000028810c080017f4164c08156da9cc40066080179b01bee8801408060e90022a0800a1ab80c00260800e2736a9c0804e1b337c0084416a2c0372b2152800060804e95000d6c801837a90c00a81d29640096080c0f100028081661362fc001e0809d970031f88054080016717bef080b01a3cf0003408044db006798801803091800365741dc00480800a390015cc803e08009770059208084080308507713881a4,
  0x80e5cf0007a4800c0803bf5000ec4803c0814629000294805a0224e8001208000e308002090b85850048080042dc14274800c212c34005a23cb6800ce7dbfdc0162375788001205e04c0012080029303a4c0805e080426100df1480a810eb04004e080545500148880ce08009f73869fc823e0800ed507b60081a4080748d012fd8800c0cd6e0003cbaee38005008d322b000028800408003fb03ee80801a3690d4000c06fa2401480ac74c005c08002f5a4448480c608011270064a081240800511150fd881b80c1df8001e0857d270001248012049c78001208bc8c900001c801e080336b029488800c080097171d3b0801c08000c12b8918807e08020b1000ad4801e0818eab0011a08036080035f007284803e065c4800700800b9b2a2dd880064399ec001e080007166b5508014046aa800220c93b40038033fc4000c08009a300a6f480220803f0d0003a88074080062300dd908090,
  0x1878480036034ac4000c06e064004808219050003e480a8080178d000a8c816a080072700d1208118d91c70009861ca80030a0802653010c44803217a968000607e634002e100001d210d20c00e0247c400b82e7a6c001a85e820003c08006d9583be88048a24478008208005ab0080ac80c00800acf08786480ba080454900c06081740c8c58000e0dd14c003c524f0c0022c97da0003203d36c002a7ffaf800280800101056928800203bbcc005203b13000a408113950001a881da13c3e4020a07d9e0001c080f517001848815608192af0006fc801a0800d8b1e5ed88094226ce00020080b3e1000be08004082b963000138804acc056c006a0afb3000860e690c035416c574000ad10628003e0c4f94003c061cfc004e063128003a075a8c002a080044502d6908012,
  0x4e20480082080062f0411e480121aff70002a2ac15c001e55ee4000a8080247d01aa30801208001af08001f300cc25401e08000bf089a3080142ebc3800540805ddd0010c08004080031d01c6c88042080085dd6311c8006081d3dd000168807a204f4c008e08004fd890fb8805a148d9400140809bcf003ea480f408001fd01367480068e2558009c249ff000680b8dc000365bb07c00102c4fcc001e56d8b80036080009d02007c800608036230009008050026860029227b904019a0801a7b003b08849212fb84002408383f30000f48010083d63300063c800e080749b0111e0801e71f9ec003608004071daa588006756e54000a0829113000558801805dfa8005c0804e8b0103908094080275f034218800c081ce01001a108006080004708000950d302d00300800d3f01a19c802408067ab01bfb480540be73400020806073011f308004080d2890001c880500873edf0000588028,
  0x1350a8005408019151fdb80803008001bb021de080b4080033b01510880fe0802b1300100c8402bd2ba8002821289800360330fc01200bfb5c015e029b00000c0278380042084a23f00008c800430d0d4005668f8d0000a270984002a20a2e800660613bc0006787ad0000c044da8006603297c00562391a000b827c57000085c4b600030038900011a14b0e4006a0800655002e988056082e96700061c800a0265c800600800841c7b438817c6588800462080076d01330480840802f4d006184809010be5c000608010210ef318802e1193c400300d1004002aa21278001e02880c002c3af2ac007c8d43a40020037b04007c7770e40018632a3c0038041374001c0809b3500ecdc80c60800095030cf0800c08006a301a238800c0802b3f000f608014,
  0x804879016fec80ce088a78003c0384b0002e81021c00140813fed00011c801208027e30006288030cde5380004047ac00126086d66f00002481be080250702508881e60802acd00071c814e3fbdf00072080292300e8a480b607364000b808004e103b73080180810a0f002820801408002570405088046081759100248480180800377d3cfa480020b6c1f9000008804e990de40006080f6df0004f0810608009ad009b648242080af2700a18080a6025eb4004207a2b00020095ed00010080038b0063f0800261491400960800d4f0015e080663d5b2c009408000ef05508c80480800a3d03d56c81b6081177d0000f0813e0800071080008905d54d013a88f3c000120e455c001c9aabec000219a96000ae0be2c4006c04f7b4007e08027c10101b080041b4de8002a0454a4001a080062b05fd2080de080025708007c9008865005208006bb002c4080140801a93001dc880b8,
  0x1f758002608227ff0011e4801e08018e50091f08016080751f004f5c8032bed6c000300801f67000aa080a015c2a000780805615000c3080e009979c3000010802e07dc940068034fcc013608039cd0005b882e42e79b002f808006c5015a2080060477fc00021b12700030169c70007cbc41c800da080282100076480100803ba7011004803801dfd400181b9c8c004029d774020608019c704d00880be73b1bc00120803ee7053a78802008cb6930000288016022a3400300802c0f036aec80080802069000a9c80220800d3f00337880205d11d800b80823201001368804a0851b330002ec84aeb861b8014a4fb6cc00620801f390083008042045fac005a1bda68005808008590803288002080374f0008cc80120816705002230801605577c008c080c499000d9c80580406a400020853945000088803a18155400a82fd6cc0228,
  0x64fc6000120a0aa39000014801608014b7011b508024081061f00022880242a8ac00030201f60008a4b3714014c080d531000344808e0803d03004788818606708c00ec701624004853842c000c215824004006a8fc01801f6e3c0026080080507db40808a08006df00e58480420800cf72aeea88064080158f0040e082c60cc94d1000004804e30e168000c08008290959e0801c0811bc90001c88056081f9070002548016080ad3f002df080d203d6bc002a0806f1f002bf880d80800ffd004ae880060221c4008c0800419003a7c80720800e1702cae0800a081aed30002dc803224138800280813a69000f4880560f4f34014ec7059000ce6f44d4012a045d20005608034d300c07c82ca08000a708001a50bcaa101cc0800dc7008c58800c0800c2f006cf080060816a0b0000b4802611a1b80010272e380158953528002808034af00b628807260d5b4001e,
  0xde207000d8164b80011608001df01815480d810c42402b870185401da5bc7800300167c80002e10000971eb1fc800c080004308000e9079eb500020801c27001448801639942c00684c47d400040801b2f13bc3c800604b2280098080114502ac3880940800e6b0635a0806e14716400708c337c000c0f6a5c0012d9eb580054080b4e5000600804e0be854003e03543800f6080bcb700024480fa08002a198d07880c008dfad10000188164081e07f0011c0811a0fb41401ce0800a6110f3908312042dfc00240fa88c001004059c003202800000164dff64003e080b6e1001268802202fe5c00360823095000198802a0800463adac6c80300b24f400780801a0500b9f4802426868c00140801fe707a78c800a01c680002a080166f000f3c80780dd2d400480802d6100072c804ed042b0005a080170f001dc4821e,
  0x801511099210802408008db027e888084abfcc0005c08002d74e986882a6080038b035cb480ca08025b1000a9880da080fa5b000244803008005ab00727c80066d4888003a4eefac0020045ff4009c118e4c0076459a5000142c02780040080260f007cc88008080246b00174880760801ca3000c548006080055d63c600804208006d90a57bc80120800ce500c8e8800e08012410026a4803a0c208800fe0addbc002e232e9005ae28edf401ea4bef40007206fe340036084cbd9000030804204836c006e0e5af00022052cbc009604e060001408001e704d948806c0800da336e020800a0cab0c005034a06c001214646800781159d800c008007cd3708988070081b875000c7880260b2c6400be08028d90035708050020ad0005a0808321007bd4800c106b4c0088086f6400140a0ea4000c0db2cc0022,
  0x3e088000808001c10ec0188040080227502b9c88014080ac610016108018080020901f780801608000711c938cc01e0c9a68000c11b800005099d160000a080187100234c804e080010d080015b04e57100aa080862f0001cc81240bcf040150087bdc001a0802da100d640800409e118003c08001eb13c5c08032020e6c00640e21dc019a08092410026e08130097b0000380a0bd6900001080340803e09030a98800801fb98004c0847d7d000180827c08006ad0721c880ea0809fdf001404801816737c000e0815b77000f5880240874ef70000208084259dd8002ac2bc64003004e14c005e44afa800140811093003c808076675fcc00c808006473f35b480ac20a624016e080001d0800257106cb1004420691800242ac2000024168c0800e40f92300004080034700b9b88002374f5400900e50dc002425de0400421184d80034,
  0x800b110598ec80120872ebf0000f080089ebb200070080026900bb80801e0800265202a4c803e0803d0d000718805208000b508001bb02d45d000e1bc3c8000a08007e1004c74804a85d3200046118764000c9893940024080015dbe6dc4805c080138703241c800a082bab9000c7880f20801bc5002054801e080fc9b001b2880040808e250028808020090ec0003a04b15c00242bc7ac02c608108430003f880b40812ed100013080225723ac00c008014451ef4ec804a0800805002998807677daec004e05e65000480e4ba000800800067093620805824f4b0005a0808945000804804801ece4004449d5c40004d379ac000602e6500014171d48000408001bb080023b01902101740582d8017608028bb006e0c80f60806809003aa0806008006a3598c60815c08123d9001898849e02a29c000a30b358000c08000df0d1dc0801e74e95c00120801aad00db6080fc,
  0x64a8801dc080109300cb8081ba0801c4b01019480c6cd3f800002080031d03d504804e08004b1070360800c080035f1981d8803001f778007e0801357001bdc800a0682c800120ad1ea900000c80a208028df0b0b5080240809e33004c688072a371240008085721d0001348060a1b2dc00360cfad800ca08000e51eb6c4817ca55d2c02221a367801244b5fd000ce0226fc03ca0800125d0dac08018576ab00008d3720000460800b510b7c3c80141cbc7c003a08008f91fe468802a04eda4006208001fd02fcc0802e0c4f5c001e080026b12a3f8806c08002a109a710806203dcac000ac78198002c08006410395e0801004dd0000620f2b3c001e08263f300040080541f5988030c770fc003480807b3701291082a60804bf10060f48058080a0f1000354802a13c0e0002621ee84002802165400060807af90003d88012,
  0x19322c01860801459084d9081540808491000a388012080042d08008ad0046ed006e0844153000338801009479a7000018802a8df5f4002a0801c4502cee080260e4ee4000a080359b013380803c080f7090004388072080556f0007a4804408007c300aafc8382080041b07fe1882ca0802d7100615c804e0a4b9800621fdf24000c080288104f97c800a0803a1f00040880240800dc722f350802a032244000e59bc400046080032b45f21c801402149c0054066dcc01da08000893d8d90806c04d2d800720486c4003a0810007001080802408004071d6da8803e080f25f004d44801e06298000b4080f017001d38800a8f85cc0030081c91900009c801808022f7001c4480980800683076f04800a080fd0004e080215b0039b48030092d240120080383500053481da08268d30000c0804201fc1401469157900024182798007609245400d44aaa9c00541b0e74003a,
  0x225e6c00880800cb31e2d248014082883b00046480cc082cf2f000124807e0813c7f001088806a080055700837c8018321564001e11c41800240801da5001950803c49a1d80020075a1800520802c2f004cd480180800a390276fc81141ef5f4001e08003c7d0a280802c08160550002688006080156503d1848040080110520b2cc809604d370001e08013271b7974804a071c20006603f0a404200321a40058080222b00087c8126084228000c02e980004a053194001e080025908005b30080910016020b5c002a0800025080016106c871004402f9680052080629f000aec800608000ad05776880f6080410b0003e4807e02fc10002008001af00a09080100f1230000e08018c1000ed480b20800ae501fb30839010b2d000ce1494640004080305b01f3148006080062f0fed6080500b9240005e082d2ed00018c80320801999008c60800c0800e17524af88078040d78001e,
  0x801b7f119e008048080f86f00013080286586e0003008003010f7440802cc8cf48003a08008590084b4800c03b16c00060555f000500800bfb02ef90804e080a04f00016c8046080061f0048d8800c0800ed5000ff080d2080269b0008ac80140801cf3002fbc8048084bc6b0003c4801210b530000a0807bb301020c804a08006d95201d8801c081e8ad0006f0800201dee4005a1f10c8001c080184308766080560608cc005a6cde400064081569500088881bc96d800034801d13003300801fff0225f0800208129af00053c80040804a39007f5c80503b804c0004045534002008134401021d1b78007808009ad006458800608009350113fc805e0d8d20000e080143b0f90f4808e16a89800c615e3dc002aae1998003c0800ce319725080627e2324004e08002ef005e1081ea08000251e3e1c8242080161500132880b808016550050e8805c0f0b500216,
  0x5b398000613254c005408012df079d94801a0802a9d06e0908054d9ea28004c08000ef023010802a06d61400320801f75010fb8803c54efc0001c0c3ee8003803ee78000ade0bf4008002521c00b43e3614000a03d038009642bde4002a036618005045a868040639adac01344b9e8c00dc08000f1015294814a08007cf097308806204a2f400be341d1800ea01d19c0014081bae700054480221211b80006080cbff00015c80309936b40030b9c6340002080857b005948801601ec54000e3209f00024395b18006006f1a8000c13f550003c102ed80096082d19100031c800ad75b78003e4ad554001808057ef01850c8072116168006c0800b035c9630801201a8cc003c08011a7017e04805e080024b0231788254080041903239081f004bdb003f8,
  0x80098f067d2c8054080036d1b967c802e2b6c6800185e8018003c0800107044a6080060801c73026304804840f0d4004e1c3428000c081053d0027f082a854d7c0004c08016f9002ef884d00800ffd02a4b88004080002908005ab0b2801002c08186a30000e880107f1358007e08003a90099fc80360269a000180810b5f0012f0800c08143cb0028c8803c08000c7080016f08412100023d92140024129b7400040248640006080020b1cb9008054d7fec8002a080121f4aff1c808c080013d1164d4804c080028700783c80c60800095091908803ea5c04400700808233003fcc80062c8c20003804b0d0003c8da9a8026a08001eb0176fc82aa0c8bb000ec08005b30075f881740818df100011080280800a67002dc0807808012410071d0803c08024df03a008800c0800097b3ff40801e8b398c00804bc494000a0f29100038036400008208034f101fe9c801e080890b011c408054,
  0x80260f03471c80300800ad90d5b1c815231c6a8004e0800ceb00164c81182d0444007408033c10012a4800a0800419080061f0090310080024e30008242dee4011408002e3901d64810e4f3278030214f524002a1fe7d000404055d0003008182e1001890805640d21c00041be3dc00f803d234003c080d2e300286480ca080397d0302408044080281b017b88800a080bdeb002db4804e17ca18003e08026690017fc801808063670122bc8028080064d00341480260b2640012c080eb07000e78826201ed2c00d80800d55008184804a6c0c20001e080b91b00043c8240064a5400f00800827487db4800c080470501456480220800b03c5a4c8800808e92610000388046157bb400060804e1700e04080780800f1707953080600801a3f014610801a0811fff0005b4800a15637800140812e770006e0803c08008dd002e188052080724300ad94800c08000b301bf0c8060c4cc8c0050,
  0x83cbdd0003188074080038f08029080100802e01000a508018047e20001a01a91401120804e67000df8806c08001bb00ddd080260809e170001cc801664e82800500933b801c20800eb11a2dfc80a802a224001e44d60800401642c800f00800493004cc880500803d2d008788808859f628000c16ad6000600801f010ea5a0804a9c337c00280823ffb000204800c080003b08652c800e109cd80042080526d00056c80100694ec005a0804ed100915080300800655003c30800c1207c800540808939000270804e080030504692c821215e210001608026cb002d54808615cb78001608001bb024c8480540800c41033ec4804abba59001b42ceed8001a505dd4004808002c50afe4482ec0a233c010e2afd50002608014e70cef3c802a0801e170087508012080015100b45c801808043ed000644800a042708004208005ab0d977c801a080103d0a2e30800a,
  0x804e3d00102c824208019a9005318832281fc5400301c54ec00560843aef0002c88022619944001e0807973000918806e19c81c001608004272a13e0800c3fa78800125c853c00500800527005f8c803a2cbcb000020800af31d0344804006105c006e08050ef00a490803c0e0468008a080074b00febc82f425a86c025e08067df0092c080940807a8007408039230756108024d6568800460800449005d54800608a15610000f0806e080013709bd3481f808000ef080020911b88d002208001b71da840802a041f64000e08053ab000950806a19d55c001208011c30031f880180d48080006096edc0054080062b00690c800c08013df0032f4804e0805777002ac0801a0803cf70164b48016080055d809760823008013f9002f8080c681bdbc038a0800455006ca0800402fbc80054109ad000120801885081f24800e0b7e9000a0b2e690006001ec30006c,
  0x800829053148802c081cb230009a0803c0ab533500000880420800c6d0018d48010dd570401040db2d40010080014b245d9c800208004c7450908802a22eed4000a06dc50000e0807ea7005da4802a0801a11000dc0800408003ad003fa880420801dd7069654806209cc4a50000108004080269f05680880200800a7500e698802208856c002067726c044208000b30302a080cc078af800120fb1b400e627ec4801a209ed5400182e545c009e103c78007608008690ad8a480c80800f0745874c805a0cfaa8001c6bdd800056080570700647c8060080010f08003350366dd01980fd09400422f39e0000a084dccf0000cc8074080b6a500724c801c08041f9003384809c04cf440012080043f9afb3080302832f000020a96340076080f175000780804e08005032de094803c50430c007a0802f7d04d0a8820808001a508001b7060c490090080042d0487088122028b9400c4,
  0x4f66c00b808002cf3a541480b00800d01002aa4818c318584010e1895e000180842ecb0001d08070079590003c08001e723f3e88002080065b87914c80349bd06c0032080c2cf0001a881543f0ba0003c081cc970001f8805a08017b9073eb4800808de77f00001c841a08073bd013630800cce08780064080031310a850803001d5500032027424002818876c002a080024102d04880062ee38400300805ed900084c801e0360c000780554d000a2080006123094c801e080006708001611b7a1100665e05e400ec03491c0034203ab4001e0800503005a78800e0384f4003a080fed70003d8808a175aac000803e44400346d55c40032080a2b3000c08800405fb80001a92af0400640800dfd28044c83028bbc80024c080565f01b44883040802fe70607208008be5d90011e2e466400080807a5700783480340d3ecc0072,
  0x3088c002e080109d4c90e0802a080188f002f948080080980b00038c8046080025f13d7c0811c0800241093a18802e080151f000f24802c9cd964012408419d500054c803c0ae564001a08008830afbe0803a080008b02427c80060800593a4ac608104085cacd000038802e01b51c00bc0804799001abc811a08257530009b0806408004c1937d58835c023c3000a20229c400060800955002c80800a57249c008c030ae4002e080040f004ff8800e2be55c00340800713066594800802e124001808001b104b40c80f60862383000268825008208cf000078802c0801867000a3080040813c7b003e28804a8a2144008e08611bd00004880441af05000e20803f7904e0b4801e081bd7b00009080360800b5100629481be080044500582880e20833e93000504829a08024f500d4d08048080030500cd20803e0800a8500c20c804602905800320801a23009fd4801c30873c002004dc6c003c0d09840090,
  0x4d02d400180803ae100995480120822b110000f0806e39f1fc001e0d04f8006c0800241018d60802a060734004808029e300fe84805819215c000c08011ab239f04809c08080d700dca481e20823f830002f8800a0808c5d0005dc804e0da7d8009204b1fc004008006b9161bd480d408002e3171c04801e7150c0009a51f8f400420800047080008ba462090044080a331007280803602e00c00b208006df011df0834866012001f401ede80046080040f18aefc80021b49880052026244001a2a643000486ed0400262080008b03ccfc80da08053ff0250a8804e080150b17d99480360800a7b16504080101d6d60000e08170e70001848052aa86e0005608224a50010048084080018503394c805a080393d007538802e08018d1079ac4806003fcfc004e081a35d0018c08098080011b080014b30ea11001c0829c9f0000d880de0e12dc0140454ba40178080a80500021c8098,
  0x2c47c000608001eb0199d080040212580012021da4012c080017f00cc9c80080809257011cfc80040800b031543ec8026578fc80034067560025a08020ff00088c854a0987eb300001880200803491004ad8808a080c731005c8c8022080ae8b001140801e08005bf013f2c800205e4800022c6174c000e080023b080042d00782100280ab8d0016e082357b00075c805c9a946c001cb8d6940018041b4400aa08041ef035f8080460806b2701410c8044081506500035c8066080003d0800059069621001e0813a810030bc802802ebcc0030080a423000384801208023090111f0803803cb20000a0800ed1018bac80b40d3f5c00261907d8008a0773e401360323e801ec9d3800008c45d74800dc080094f046590801a07e79c002a0806dc3000b688018082942b0000b88100080002f06a33880a2080b3870007148104040fb4008a094e6b700002880a20240440178,
  0x8099cd0019b0801423d148008e01b6b4021066a434065a080d199004488800c080004908003b9069781001827c2d0006806ef80001e09e29c002a080016100cfd0801c1f7f5800f00845ef50000488072080018d5c9cdc805608000e90236d880060bc1640060080199301480c801c0807fcf000324800202f440001e1b66c4005a0fe15000540800b89001cd880aea4600c000c08e188d000014801e30a868000c3449e0003a08007570482c4802c080134300e32c808806435c001e08001330bc3b8800ed2804400ae0801a0300187080fc081afc5000208818408014990018f080480801d4b0012c0801e03f264024805c9ec0130080038f045a8c806808004cd067cf480480f64240010081abe100021c80f816d98c014a08001cf00a8d0802a080cedd005ec48016037e30009643db4400800805aa1000974809405ff9400b604d8f0002a,
  0x302d40064838aac001202b3f8002606a00400a80803b230216448010080195b007a648018c9978c00d8080025f041d6c80f60285000054082c78f000108800806ce380096dab56400101b3c0c00020800119080017510781900b8a127e80014080762d0016608058080332f0256b080966974ac015008001a5c8064c80200778e405800c2db4000e08020c5074c68805801a748000ec948dc006008098c300265c802a0800d3f002768806609355b700002c802e080e005000780803e0c42051000004810208001cd10400080be9e091c001208000bf080052f021d21008608089ff0003048030080002f923aec8066021268000605e30400160f78f0002a0843b31000114804e08000e3013b0080200821c6d000bc080245cb44800b8080006b1dc118803c0617700008097b80007208030710018648010023ba4000c648fb4003c07b90c001e,
  0x2694c0030293ff4008c4fcea400280874a1f000024803028e2f40086097ea8d000010803c07d54802e205cac4004c021ec4000c080002b08001f71b90550020653d7c001c0801b83002634800c0820e1900144c806c08090370006cc802008cf6bf00003480e40fa58c000a08007e10023a080800800269426e60804c083635b00013883080803f8b00467880780804ec1027218800a0802fdd00065480b408005f300756c8080525bb400f608006b942b7208064080017f015678803608008332c5824802a0800043080010d0537790050080013d1c4b48800a031ac4002a08001cf00b3708066080728f0020dc809c080092500693c804e3c01b000c008027b900339080026a1f240060687dfc00a6299ee00026064324001e7e88e8001008065f3005b38801a080122300a52c802e154848023a08004c708730c80f24e43d002b20801d410026cc81740802351000f34805a0815869000670810e,
  0x8000435a10188048080051b002f188030080006b080016f0715e900a03a29d801100b18d8002a08040f70030ec8088080e095002b5c803e08007e105c6c88066080b3f9000224801e080032b005f20804008026c900a7a0800c08017f300214880966be374006207dab8005e0800a1358b804804e08001af080028304920100e603b4ac001c0b0f4c0066317e5000261a603c004242c920047e0800101080038f02784d00680877089000074837c1006bc00480803dc90071c4801415f5bc0006080055dcce8d8801607c59c003216230800cc368db000361c06dc0010083034100081c80140800bcf64e4dc804002a80400721c16880048093aad70000188054080641500282080780800f0d00bb5080a408025f902c75880a808000ef5b8358817a08000b3080034701661d01503c71cc007c0800c613e8a4c8018080010f160c14809c0800f2925a69481a6080092f009998814208759e9000174804415c4e40004,
  0x553e400640802a0103971480ae02c8c8003c0801af3172fe0800608000c708000d31a2fbd003cb69e2c00186f7b0c0038080138b00101c80280800b230106d4854c20cd54032a15e400001808004439d18b080422c6a0c00320800a13004658801220b9cc001e0809d9f005318801e0801069000f1c800608018e50589c0801803b590006a08004691ec00c8014080e84f0063648022113070006008007b53a35f080060800ce317ba34801a08005cf0a77b0802a090e89f00001c808a082b7e7000b6880362a5a2c007208001eb00a0e8800c1eaf00000a562c14003208009a9046348800a080007f03ee2c806608029f3001ed88014076d80002403e1c8001e02ab3c002409bfcc001857cb54001608000c708000df10ba09003e025cdc005a337dc800d008001c13de708846875e3e800720803e77002bbc810a08036ad001e40807c9a681801fe080153d00ef7c80da,
  0x94473c026c10b32c01502a51dc00180808d41001124800a08030fb014790800e08042f101672c800c08046df00a57c802e0430800054081082f0001c880240801aab08589080a20c18e40006081b865001140802a0801e070007bc802a0802ce302df188198080000d32df48808a0ab4c6900000c80020805bd5002990800a080085d0074f480da080008303f7e8804c04b0900128025c60004e080b70d0004cc85e850ccec001c0800e4b002784803c0819acf00009c801e6d027800480800101080017f166ae9001401a3b00028080e0710003c0800e01df6c004e0806ca9018ae88028081be2d0013c8803c0805671000fc080140802f450038488016080015b013b54801808002650b3f64802c08108f5001ed480a008047290455ac800808000b30652fc804e06084800160816d590004ec80300800463003d8c80ba0805bf1000828803c080006708001a5153481001a57e7ac00465850c0001e17d8c4001808002f908006b9005a0d002c,
  0x801f4b006f9c806008007ed50df3c801e4e37b00014080046305fd28802a05828c00b8127e0c0024083139d0001a48054080230b01cbb480060800bcb0030488180071d78033c0800e591511108062080012526af5c800402b1f4006008786eb00003c801e0800fad0705a8802a08018e5013f8c80380a65c4000c2d0c1c00b80559a400444d1fdc003c08001d322337c81d203e1d800cc1fd22001a039e5a00006081454900271480242af2ec00308e68340006239d2000b4081238004604944c000e0802c5900139080241616a8019822ae28021c68a7a000481574f0003a080629b00b6f480260ca7b0001c29f628002c3f92000064a4a138000608083dd0055ec80244d307c006e0801f910051f8806084de880064080003b08001190610810078adceb000183b44e001d608013eb00326c80f4,
  0x80013d0800151063fa50034080538100036c8026047cc800120300d4000405e76400300807087005fac800209caa80036080249b001de480700800335024a2c80781a0b4400680803d1f001ce4802e08003e50a55a0804e080207700084c8758350e840088080027739beec80740801e4d004114800c04cc3c002e0325f8002a0fcbac005402ef4400088bb7cc01b403e58c0056080022308002590231890018711f08000a080004908005d103f33d003e40c928001203bbe40052080000b6ebe00801e2eedd4000c1d64e4003008325b70000b480d208022bd00601880500819c3d00093883060237ac028e08003131594a0802a336f94006463dc74001e08000130d5a98c0180804c2100361880c8080f0a3004288800a082462300057c80240802c87006cfc8026080444b0174a0800408013ed001c088020080d939006698802e080017f0cc54c81520804e8500e7f8819e3f22040028,
  0x835a400d20ad4a800680800dd31158b882bc08016af0419408120080092560828083b40843aab000168802a539334002a01f23000564480cc00040836e650001bc80800e0edc000693aab0006a08094a5001ecc805608009d9b95ff080ae08006410025b480120800905353b90803408040610309d8802c0800ab5003a30801e0f6bfc000a088d943000120802cc7f65800600aa83e9000008808e07461c00140800eb9103dbc800a080068300f69080121529f400684744e40006124c3000c008006a100fb90802208656ed00014480620804ce1001258806c0cafd000182841e000540803bd70149788072297b8c001208006f73bc9508018045ac000e2045c54005c0800dc724d03c83b408005ab1169e483dc0800043046c5c80aab423b00010371a30000608000713bf1b4802a0dcfb0006208613f300017c807608002d7015a208002048ea40048,
  0x80003d0b5ef080a802f340012808005fb254e30802e08008ef452e1481160a688bb0000088010080127110ac288032080061f004594801e0802afb0038a88012080dcd3000224801e020348004602a66c000c0803f3700f534806808852c500004c811402df7400d0088b999000024801a0803bcb00051880100804549000fd880080803db5010408802e02487c012208009ef8409f88450365af8002482882001300429c0003008010c11168e08012383ae4007e2601c001820800acf04130c80c0088563f00001c80100802d710407ac802a07ec480002081bc350000ac80062b4d0800340800757184a7080180800f430028e0803c080043f003f7880a8084e4af000048809e080359b006ff480546ee714002449c334002208003470bcda8801e0806ceb0004a4808c080d7b1006944803a080007f1c15e08030083b1ad0003c080120801fbb0125648006300000382a8508042080037721b484805c05c7940094,
  0x51e9000d2080701f01aa148060080059f01cd8c80168fd180001e11c8bc000e0c8cc8003c489e30007601d2d40014082072f0003a480420a5fd7500000880060840e3500005c803a08006fb0855d88012080fa9d002ae48050423e84008a0e6240005e080044f05352c803c06518400a8062a840440080159b0018d4822808066b5022c548012085aa39000058804c085e087000030800e02276c004208004e1004c108030080224f03031080847a0ed8000408004ff228ba080360808dcb00033c80020800dff0638f0809a03a6d40036082767f0007b0801218f90c000204e1e8000c0802fb30795508088080016708005ad01a041004808082df001b90801e01a19c00200800445051bec800aa2cde0007e06da4c00c80803e630006a481c05b446c0054080793901922480200812ac700263c80402fb7ac0246081fe850001e08278367250003a080034761c6148096,
  0x868e9700002c8034080009508000a7060e65006c08692cf00006c804208005290bd7208014080c9bf0001e8802208092bf00050480500808d5f0001dc802a080024b629bc0803a13449c000206bbe800c0080e1bb000818806408005110efa0080260b848400120800c4107a4d0802a08044fb0009c4809436fa1400660801ec1005208809e0d4ca40052080c95300052880b636988c038a080017f3181a8825e4a83e4001e1dea9000220802f6f0211a48006080018d0d0aa080180810e4d000510802a3bc0f4002a01aa7801500803761007b18809c080002f08001a33163510126087cc0d00005480140801edd002d7c807e0807b19016e80806a0800067080010d11e98d0018081fefb0000e48006090ab000260808207000c04807e08054a9026f7880101208b8004a0807dad0021648042055730000401c2480044041a2000460800a9f001d04809608061570079388368080260b0178a8802e080122b0c086480301b30540086,
  0x268d40044080d9a9000e2c802e0809ea1001788800e01e5d4001c07263c0036349a8800362dc4740018c5238c00660366c0003c2cac4800180800137075bb8803c2741a000c8080178d001d908228081b677001f40801c21b0e8003c08030cb059eb08060080024100b490801408098150003388064080136d0052e0800608255130000b48036029e38007814a498003020fbc800d20800f4f0128dc802a091b6000ba0c98c4004e08007bb0023708002080025f009ca4806c080233500238480243aa4a4000a4e4de8001e08048970004d480449ae7ac0064b1996c006224b28802be2bffe402560af320004e5f2554005608006ad01b9c8807c080013d7588e081880cef90019e08094090005bc809621e3d8001c08000f101e450806604b1bc00420829d89000d20801808043b50008108018467ac0006e,
  0x7eed7c0024709174000c0800ce51982b480360800de5171550801c0974e8006cca72e0002008019450356e080344f6d580074081df2700023080c018ad90003c046ce8000c083bfff000400804c082c05700061880e60b84d4005808001a504368c800c5900c400360866ee7000048803011d558006c08002e75fd390802a080cf0700041480200803bad0207f48010080007108000c1025ddd00020808e750039b8805808050ed00aed8805c08001cd010d9084a408009430043a880f0943b58019e1eae2c005408003fd01f834806a08f13000320c3094012a080135d1603f8804e02d99c00c614ec50000e0c07e4003c5cf5dc006c082469700008c8028081b2d50010a48066080163d016c98800c0812c1f000bd0800e080045d0e318c802e07a868008a0803a7904b78c804e08004ff0a9c688084080243d001380808c5556f8002e045b04005a36b9e80006,
  0x262984002e0804be30168f0801234562400380b5154002808394d900054c800e0803b9b00251080400c47d0004e14157c001e08002691dbed8800c0804b77023e80804e08043af02cc7c803c4f99bc053c08049d300b48c80d608001af01cde880180800d79005a48800c08007cd0a9b008008d585d0001e062ce400220291f0001a0846a750000a4802e080003d175e60801e080279b062a6c80128dd080004e2aca740020080292100e41c80f601ab780286081c1cf000ad4800e08007cf01c850805a71bf340022b98f0800080448b8005238a6b400b63d5f38004c056d60004808695cf00009080440810ec5000668803c051e50005401d068005a204c7c00a807fc34020e01c038008408005cf02148080120f76a4030808bb1a500004481961da7e0024c08016e503cc488036080358f000ccc804808004630e736c8008,
  0x321750020a0803fbf00077481a408002bd080092500669d00120800ab5003810800808054c50011808018023830004e8c1f94009c0b500c002a6891380028554718003208d8e4d00001480720800f0b0014908054080011903bde880040800acf8428e080420808803004b2480140529e400540803bff0049dc821a3d27c8002a329eec00320806e3b006760800c081b5510014f880304dcb580006c462ac006008002e3005534801e07e26000241fbf5802f80801cb5070968800c0807655001e9080140815a0d003068803488f8c000500800c2538332080540800851017158804208004a90e6fcc81da09ee40000c085c2b70002a881384c4318006a0845733000054803c080d1d70001d4801e080031d0618308006295fbc001a080002b10d0b080e82c2320002a08000fb0103d4806cccd9ec0042078f30009281dc6401c8b346ec00fc8df90400fc,
  0x3182e800120802e57000c9c805ab3e3200134080652f00f758800a080ba17000f3c802a08023f300b19080380800185263120808407f50800b8036228010e09b964038071c744008e4f5cf0025a0464140006052c10000a01ea8c00540294840068026c7400067aaf680046240f0c00c807e1ac003c080f58300065c80040823a65000aa4802a08009eb35fb3880681405d8002e08079910010a4804e0816b7d0002a0801408000c103060880cc080003508000833066e100100d0f8000c80940d35000010814e04aacc02546706fc000608002b309dde0800a0802e6f00fbac80ec01bf1c002802dec4001e080224f0340f881b60801ac9014ed4826401b33c000e0b3475900000880ba08008a50f3034801c0807825008424807e08539ff000030801249ecfc006e080653f013090801e0802b3f08434c800c43d9a40072022e6800f4,
  0xc54034003c03aaec02460800577088e70807203bf5c019608000470800059115b61001a0801e1300f44c801c0a1634005a08162a3002c40800207afe4007642ee50005a08097250024248038080107302e2a480d808f457d000014807209354800e2080037702144480540802285009a2c8060294e4c00487b0294002602edb00094081ae510004f880f25dd23401de080c0b5000e28805c0a1590001608009074cd58c80080800b6f012fac803a08001150af0e080360852e9100027c8062080058fa2e950801608005e70901d4803e081515100167880781272e8008a083363b00005c8142080510b00228082d809dd82f000010827c2ed3c8002e080006505555480302e305c018e259400000c08610e7000058800a46c1c4001458cb5c002827201c00383613c400160765c0002c081a6d70011c8803001b578005808003ad00bbf8804e03e6dc0042,
  0x8016d300d7688076a18c1400380b2954025c0447e4005a0e7c90000808027b3000640804e053a44005a080025700b69080162b4454003e08032750005a8801e081df770006bc807808040b700b06c80840f28fc006a080008303ffc0801408003f5004628800c159100003a080c7ff0006548018120aa4008a08026ef0035288012080421f00efc4805c01d734010c080085300fb04810e0810345000ca88068571f78007e0802065003764801e08004b100401080be6f61d400e40802cb70008f484c8080a5df000324823a08011d709a3c8800208107e700047c80180813171002a7c80061fd8480028080238f059898803001f7b800080e9098001e2a8744000c07e71c00e208000955a73b0805cd93898003c3797e0005a11b5340018080927d002b54801010ed5c00508188dc00042ceb84001e01e19800323e702c0030,
  0x67938002030f728002251357c0132080617900f960803008000b51d8c8080cc080dbad0033d880380800ad90519b880700802a4f0416b8806c0645c0002a080035900fdd4801e08044510285f080f2082b4a7000c7483540801eef0018d4818a0808ba9003990821e0973695000014801c08008213ef844801a082aa9d0000b880820801e1700fda4806e0806415000ef880a608001cf3d0c5c802c055214002402b21400a208091c9001e688010081d479000588800c08001f7024ea080e0080bc8f0033a0801c0828b8f0001f8805a080357b00084c8032625550000c086d973000058806a0800e3b01730481200801c730430a4801a2110d0001e08005e7008f9c80540800eed00d33481c6080009d29574080bc43b68800048df84000080c7c30003c0801bbf050f3880420ef914003408085d500047480181e3744003c25d07c00440800f3102488c801608002950525f0801e03c6fc0258080442900555c83b6,
  0x816741000a38803cbe8720007a0980a0d000014805e02d45001da080a6c900153c805c0f3f5c00e4081df7500040482eea008e003a243d1ec004808009d9b31014801c09e481900000c807208001c9093330804e0587dc00660800607003a3880145016a0003a296274001e0801ea10289b0806812cb60003027f980005808007c90242708048080108534bb40800c080218500100880180800cbb012f1880543d9d1000120a5a14002001b914004c080058f01995c8078a09e6c00b002f87c001e5a693800101035d8001e08004a90ec8748086080017b0f57e0801804ca3001180800347007500807a08004493b009c839c080148d00808c82c40800fb300a77480f00800a6f02b07c804808008ef031b4c804225ef68001c10000d301a16080200840c2d000320801c0806dcf0078d880420800a9301968c8042080c27b0088e080182f8d100026301684002e,
  0x161ee000380a2710003a181e0c00562a5fb0009a07fadc000608017cb19da90801208004cf0d1cac8050530a4c004c274e24000c4721c4004e08001bb130bc0808608007eb9be0e481cc8e4e74016a037628003a0800f0711883c8060080298700e214803c0808f590002ac81e60800b5199c3308054080038f02f89880020801fb500599c8064c358d400500812ef50002bc802a08002f58ff2d8809605fc1400c602837002c40801091002cc8801808005d515a828801603414c003808a55bf0000648048179bdc002808011051342ec800608009d905abd080240806ac90004c88074189340015c080774b008be881c602b2e4027e08002f908004eb00e601001c0806d4f0116b8802c08003050a8af08076c55404005401a27400060804d2f002fd08008099bc000043390a800420822625000bc4807408188750002cc80100801f1b03de3c803e56f690004c,
  0x80016701c28081a8080004308000490f05d1000e08026d500181c810e080015d035bb8804208011810034c480400837e0500069c80120800713003b10809095dc30001408677b300008880405fdf780326275a94009408013df001fbc807408008bf0107a48018149a14006c080456101a19480480810e65004a14803408004a300a50c801ea545900074044db8009a22287c003208db9000220a580df00000c8084a75e5400140800829002ecc80349ea45c000208001fd3807d080400800e4b2111d080320802b4b0a7e6c80340807f19000b7c808a05f85000545247d80066080555100036c80122cbc68006e08003d7071e248024090cdc027c1f006c06c00803235017b9480580800abd081eac811608006790040a080160801afb001c5c80120b26500006277aac00120807439000f60800885e8500018022720005a08003a9029e04801208001d31690a8800a415d1c002a,
  0x80025108003b3010dfd004e080014b1bd96082be08049e100263c81327852000078080333500509080220800e591ebea4803085ab740104080004308003cb03d00500a20818bcb000220800c08006fd07b9e880786de178004008002e300e148800c080023b3220808054080480b01450880720804c0d0316d4800e0374c800300801d4b000cf8802808012b912478880260804d51000764804611dd50007208002d7af553480440800dcd00733c812a080551b000630803c1c3548000c32a000001e0800313021e94809027ca5c03c028a22c01680801a3f0c93e4801408024df01cf1c8162ad6c38016c08001512b37d0803058a43000320831c2d00006480bed7b1d000080800c11230cc0805402bce8003c171b6001ae0ca53c0038cc788c002a8cc30000408b66800024080003d08000592f7679400e0833f29000524808202d97801081ac9b800de080022308003b9012f8500f20815401000bf88174,
  0xf84080034126a50004e14805c007a01aaa00034081244f00271881160801993024c94810608027a701f80083ec172f880004080009d074a60c0620800d8500517c822023d18c000808004630054d480348259e4009c0800685264b3480188958e40012080321d000d38801a0806fd3000e0c804608068c50003d8803202a52c002208016f90041d0800802de600090080008b080051101bc8141b604f39c00241e7c94008408002cf00a604807608046390110288032080c2bd00879480160800083027ee8803203abc400900b23e4025641b128010a0802ba5000f94802808001cd02322c80420800593006cf0816e080334102135480a44280d4006408003372ca4ec8026080b3770014a880164ba3bc004408131dd00013c800a0ce430007eb1b60400de08021c7021318810208006c500c414807e080026516ba08811c53fb4000c4081e079000c488050618e68004e,
  0x7a650000acd9a6400241bafa4001e0399d800080b4628900000880760800cf701584c813a081c39100045881aa08135fd003f5c8040dba5b4001808007ed036bc4800e08015bb0030c8800616d134000a021be8002a0c34ec013e08004a300ab7880aa080082152225c801008017c901b27c801a0800067041c3080340804b85000af8803013be8800e40802395092a6080ba0a12dfd00000c804e080002b1dffd080380801e2b004a2080220940a0d000024802008048a1000b0c8088080034702529c82de049f100036045f04002e0b9e08006e080020b40ee5482940836d3900007c8204c1537c0046080ef2f001ef0803267019c003c0802923000604807001dcc4004408002414fe32c80540401ec009a08191dd0002108006c39aa40026080004720fb88802808851770000488012080185500b78480120807b37003060805c0bd038008e0800bfb310b248042852be80098,
  0x80199302197881760800653009f2c812a080130701add88162080e1610003cc815c0995c0100000c84860801ebb063330803c58c6680008028658002a080007f04225c806c029f0c0034081059d00012c80126bd630003e080dc6100247c808208001f353acf0800208005cb01fd14801e08014990737b0801c08001b1080050b0091c90098080083318a8b8800c462e50002408004cd0a1e28800a080f7810003fc800e08005bf00281880060805ed90135c48016080038f0a206080960f9cb4005c6f7e4c00120801af3000b9880581a1648008008013ff001e9880060802f6f0284cc8024122b7c005a080177b00fe60803608087a90035a480040de72c0020127b2c0048080017500a91c801253f6d8009408011d7002550823608736150001ac854408045530386ac809608079a300141080261cc4ec001221a780001008006410035a0801a169c0c01020c6578000c0800f2912e8f08022080115f01b9e4800e,
  0x34cdc007203718000227615a40186083ecc3000090807e5258ac002caf3834003a080004725dc58800e05f5c4003008006830681c4803c0807c0700239c801e0801433006818801008018d103a608803e08002ef0190b48084083f23900022480700812f130014f481040801727000e5c81fe08031910074b08334080276d016098803c080017f134550801a1a3f74000a080700f0007f8807a08b03c00e40802b990026fc80be0800b9312cff080b60823e09000a5480160289680056080246b003ee48028080189d00173480aa0834f4f000118804604608c001808004c73d39748062080028108dc888030314548001c3daf7000381353a0000a03dd940012080179f05ba2880443cafa000d204453400120294b8007c20f0a0001205b7ac003e0452c0004c08002f900c5b8804208000a7080020b0596f500380807597001784803a08000e508004c10153c100a20800557050fdc8012,
  0x80dd5f0042a4804e6a34380034140a00021c072b2800080804bdd0006e8803c08012b31abcc08004081f4800060800115da8dac801a180878009a0d35b4000e0804b13000928813cc60270003855b5c0007c08036d105b278816a08040a300094c83f4080ace7005cac80142d5404001608006a36627d880060803e050059c480201ea63c000609a8c330000208088080016f108930806008001e701347082f6080033b08003a1005a1d0082082c383000360801a15a06c01029da078000a0780e4000c0811cc5002cdc801408959c001c04515c0030787cec000c0800acf7a3664808a080015113af10800e235a0c00120a5e30002e02c4e4000e0804337000778847208002230eaccc8072080ee7b00033080080f724000600800095aa800080be084816d0001bc8038c493dc00ba1dbd2000340800097b939e880f00808bff000c78805a08000d303bb748020,
  0x8076b5000408808c01dfe000240800551080094d002dc9004608038b70003fc80180802b6d00726c80740800e1d003afc809a30b9400032080259f00541c80640801ae30d4cac802408001510211748020080148d005bc48372027478008a194c8c00660bbca80004026c40001802d6f0004e0d6ac4001808011a70b7a8c800686d828000e093a953000034800446aae4001808085f900177c804411524c00f4080483d01482c825e1746480078322788023c08050710186d0802e080110500a02c802008095f9001d7480120801c550017f0802a78de1c005e05c28000e40813199002448801e050ae4004408127250003ac80406387fc00320395b0001e30b744005a0805e49000920830c0bcdf800280800fd900199880622822cc003c087198d0001c4801e080db91001b408016080ac37002cf480ec1170c400484e8854012472ac7400b0,
  0x712f00004608013bb015414855e08026f5087b588072042f6c010410c5140004059274000c09645c004408001af01873c80e408044bf0018c48034080610901acdc817c0834ecb0000f4801c05d5ac001e0511f800361a8584001aa22948003a080103d06f264805603f5c8000a020cac0026b38358009c0802afb0920f0800408018d91f22588044100004f61e860802a0a1bb40006080035f03d840800a86dc6c001807b81c002a2da428008c08007e1025e508036506f140022080019908001df10f3e10032080786d006ae48034080085102a5f4801808000c134fca480c008000171a0784801208006bb005340801e3dc344000c2f89ec0012081259f0014b88024028080007206030c002026b36c00a20898ea500003880c42137b001ee0831c4300004c824a0804679005520800e08037a30017cc805210000177170608056080f0f7000154805e,
  0x2094800522080092f0bc824801c08002f52e94c4803204c720001608697c0050c1d4d400161f4fe8000608c930500003c801e072420004a08004ff0031ac800a22a238000608037a9000654801e07f530001408004813b2478804002c8380074b4e42000169703a40044080e7f100754480281a0d240068022a84000a29ef68005072ad98004c08006df00bf40814c0800503005ba8824c085a2d1000230851660157400645fdaec00800773bc007c4f2bdc00120803ebf0004808014080a58500207880460bd84c0014d210fc00160801f7500e298802c08000b51771a080280801433332af08014080206304b098806008019cf0e80e8804008450590000d8802a08007e10b8344804e04d568000e080144d003ddc800c0800dbd001fb480b827df5c0072080179b1a16f08006081123900045c800c086611500003c803e0802b7b00079080a8,
  0x6eb38001e0cac14004a0a4278001c087780006613aea4007e8de1d8005a01a94c007208000bf1490a080140800fa1047648800a086fac00f60800935006078803e0800c95458f448022080269f042948803c0819939001140803c08050930081a88006059cf400980800b65013a8c801e0802b4f0030d0802e326a6c003c0800335007434800626a2d0028a084630f00016481f20816789000178801008021b309d758801854c1c8003001e708001e1ca91c000e023630025c0826bc10004f882660800a8500836c800a8de568001208004450327e48014024374002a1a21a8002e0801b650239f4802006a5f400644574dc008ca1cf5c000ab807b800cc0800e574d7270803808000970357a08034080333500aea880782a47880066080011b080022d051f6d00140800e2729c204809a080007f08004cd0698a100a4078178021408010790083708158,
  0x800c1107722c800e08000c508000d32812d100220441cc0060080580f02634c8056080059f016ee08048059f9000100800049130d108038080091d004ac080068f933c006408000a70800593030805012c0819fc0158c73c84005a121eb000601044100136080215f0fc4a481bc0c8acc024210b66801960806c7d0078fc8006080011b01af10806e08017e90054bc80420805539000370803c0800a7b0023c8805a05e1b4000c080092b004ab4801209c1a8001603849c000c1475f40006215fe800b408004b10abdb0806607f4940056080047f0091a880040800377106a1080e60804c0f00c3ec80dc0838c950004bc80d404433c00061da4e80004063270001495f248004eda0234002e08000530521d0826603c4b401320800295009ac083cc08004eb566698801ec2d10c001c0800e3b11c63480500800175113d2c802208009e3da5410801a897ecc000a,
  0x2cb080062081bae50002e4805203a050002a080252702bd94800e083a93d0001a08060085622d0002e0801008000ad08001510e04c100a4198f080006080c65900085c80fa6fea78002c0804ccd0199a080060515cc001207d5d0003622db2400c608003a1c97c788190043d2800ea094a2fb00000c80620929191000040806008008a5b695008016080074f00a2e480540f438c009e01b650001213f4d4003008553a500007c8040080017fa35fb48026086db890000a083640a4a4800fe5c6d4c007e08015050362608018080ea71004910801c080404500fca8801808046df007728809e089c5dd00001c80126597580030059b1800c0026228005a08311a100080c8028080d21100021c804a13f9100022080036d00431481e2080d0850002f8801c0805897019a708084080813100430880960eab64002a120a08007428b94000160800a8500459c800265ec1000b2,
  0x6400c002aae349000520805c4700b7e4800c0802635000c848032083b7bf0002b080180556c0061208039230005cc801e08004cf6ec1e08048080055700487080280800bc3010200801e08005b301554c807804b174003c080028d00e82c801a080127d000e3880340801d210009c0800608039dd00240c80960809deb0003a8802c08006f70226d0801008001b7034770801824732000020829611000214801c50ac84000c08006bb011b1480560813c21000460803c08c18dd0000288016029c9400483a593c0012080161b001818806002df18000c3079b0000cbbada800c60801a21043fbc80020232180012403a44002228b06000060803209000564801e20e608001411b57000ca08abdf700009c801e081e8b900036080140806da500027880f68ab0440054832b2c002e01ddd8003c37bc3000200311f000b808050d50004e0828e3a5f540306,
  0x35aa10005476be18002408002330800355018761000a04a0dc00021cf4a8003a03756c00140839b2d0001ac802a02bb38000a080033d19dfac80120801b5900462080660556a4002010fa14000c0829f23000464800a08b4d69000018803045e838002408003ad08005cf003cc1006e66ad240046082a211000c1880246a00b000560ec9140030080228702c80c809006bb7c006c0801a05006ff487f2751a38001e08436a900018480541039240046081bfb9000198800c080085d6b436080203ce020003c735aa800960801b23000c04803402d78c00360c9048003c0800125080015d02fc710024080026566a7b8804e0800fa30272ac80501392ac0034043e3c00129e33a0000c08005e701a898803608027170087e480241132a400060803f0d00ccd8805c371470002808081df00048080140800dd31801e88042080055d00d8bc804645f5580032,
  0x8003d102eec880280800d0f61fff8802c080e101000290802e3b417400081af07400220894f730000c080b00992f79000020800a0800685044b8c805a08047c3005bf88074046750004008001c1025830800201a11c001203f9e800225fec5c00080204f400be06e7a8001e08002ef344bbc806e0803bd700122085040273280036080181d00496c83a8040124002208108d9000558802c08b8267000040804e46369c000411a3e40024080191b00102c804e0805579014478803808080f5005368803a5d3924002a3459000038080d0690069508028158c40002a0ce8a400260800059042fe0802a0946dc002e080976f0021f08018d5eac0002a2391cc00260a75a0001609c864700000c8078080107b00179480d2acfb60037a05e07c005808000fb01425c80120800e8f00c198854008033a307fd88801a26bc54005808ca3d30000848032,
  0x808ac1000840805408005cb00d7b88014754790000c0a9e58001202cdc40106080079f75c6a88630080007f04dcb8801a05059c001809f60400660801bef000fc88018037ec80012080f0c5002384800a08001d301e15080020801b83012fbc801e08067510056f080044b50e800380802b990091b8807808012b3001378800401b60000140fcef8001e159464000639875000060812f91000a3c800a080010f032af08026336784005208024bb037c80802c0801a0309e2a880040800e1d002520802a080127916830c804e766d70002c080138b001aa880a8082ec490000c8801808008db063f6880120800b5d002e94801e082737f000638801c080076dd398c080481740f0001a1656a4005402b6cc00760800067066fa8803c08003df22af1080f2086bf0900002c84ce139e700250376710014a12ee1400380486d4001e08003ad00fd70802ab98dbc0012,
  0x9bcd400222cccd0003e08035dd00065c807226ecd000220802849097a6480f03d64ac0020080005303d8a48024080031d051784805e08001f72bbc48802c56fe30003608162490001dc800a08025190087908014081189d000868809c08028df003350805a0801aff03437c802e3ade20003808355ff000230801e0f1f7c000a5a9ba000680a7db000181e8da000180801421003970842c777428037c2255a0002008009710630a0804c08622210001688036080b3cb000894801e0801c81075de0801408097390004b88030080103f001cd8800a08007e15c90dc800c156c0c005a08005272609e880c60dcbb400988624fc006a0800551d48ed8804e080332f001ee48038080602f0002a480367149b00010088968f000030800e01aee400de080134526c07880160806d6100048c805601fe20002e0977e9300002480420808a79001a40828e0844e2d00006c80140824613000ae4805e,
  0x110bec0060080dd8900015c802a08002b30abea08036080116300158480a80808a190015e48008997b2c001e0801843004808802a080587b00098c80e401dccc0052878f2805a0040488016a080ed8b001834802e1e28c800985750c8002a424a6c007c10466400020806bbd008e58801e3ea4040004081cbf70007d4801a080654b021f7080284336e0001e0d46ac0044030b1400220634f8001a0c644fb000004800c83ca3400700800599021a148044080064d0030ac803c0427fc00468c74e000c00800bfb0022208044082b98b0000c8802a08000970f0cdc802a46b29000b40804d8d0063c8800a04b63c007e0242e80018040f68002608000df07daec803c3aa774001e08001eb3207c881a208000ef2e7f3486127f22a0003c0800509006528801408002831091c0805a080a2430022b480a80877dc00060801591272e70801e,
  0x80b8b7001d3480ce0807a4b00b90882a02624380004c724200038081002b00023080220807e4100243c813e067a100122080652f00f66480e2080821f000dc88038084deeb0003b88010080022d00f8e880200a4331100000880580f589800180b2788007e08003b903915c80142eff7c004e08000c508000ef1075d900f4080a64b000750803e2b01b4003a33d26000440200a80124082277d0014708026080e1c005808017ff004464801e0341b80086a73fe4006002d754004601f140024e0800cf70014bc83ac08006c5a4ecd4800c698fac001e8e69f802d005a8e800080800ef913ec9880660849f9f0000dc80160800b470b0fd080320f57ac0046080006508000e3024f610006028e3c003208001d3014ab08052083418f000384802c0800bb91688e480067deb2800300825e800960803e6300a73c80480802fdb00148c803c0800db702425c803c08001bb083dec8034,
  0x389f4010808002b313dfac80020800b470109588010211308000203fe1400d22018c00076058f5c000206c7d000780802a0102c0e0802a749c840036080baa100aba08016092948d00003c800e0807af5003938810035ad68002008116db0005388006083904d0000bc801e082e691000070802a0809e5f00422c802a0800b6f001ca8809c080161500457080ba02b06401260804f2502cf5081bc1d76e802e008005db03eb3880387b5f6800040800469008880805408086c50015a8806c0800cf760540080480809ce300a3b080140802627004d48803408037010007e083740288b800040808209000db0803008004a3030570805c0805afb01e90880b201ff2c003c0803d430030fc80260800c31136c1080180802f4b038780808e08093b300078c800e08022db003058802208004090668c48008082c11f00008c805e08000e50179b8802408014e7004bf08048028fe001f4c03e18009408002e763add08066,
  0x8000ad01b964823e08029e9002298801e061e9c001e07b5100020036af0007eaa77c4002263dd1000ba0800a49650d24803e03484000100800b895dff60800e08001fd33bd348042080125f004780813008015410022e081f20801a2308a53480e408742730000e4811402688c0026080084101640080960809b170005fc803408005e716f254801a1000011d19ea8801e0802737000bcc802a08010031152f8812408001990f73e082dea980a4002417833c003ad926180026220b64001e0806c5500046080840801d7b087ea8802e16e084000605b41000746d23880012475814006601ca48001208106390004048024080089b026aa48004080021d080033d026e8d002a5b6e90014a08065c501d1b483903b95a400d20814083000288801e085ef630000548026080008304b910804e256f94000a080496d000540800e0af9f400481ac30c004e0807781000698802e,
  0x80438d0013a8807e0253e401e602a4d00394080015107a9b8806e0801a03000d8480229789a8002603028400342ce4dc000ea7e0a800520dc26c0066083f3cb0000d88014080ae4d0034a0803c08007c91e85188028080247f000eb881502a1ab802d20803e3300242c80040ec88c0018096d44003208c21d9000038802a0e4034001c1a646c0036080393d003900805c1d06a8003c08000e9080062b017ad100d8190be000c6803e3400a608001157ad7c881200800d3f26767882a873319800280812805001278803c0801acf001bf08014051998001e0800dcd013b1c802a080380b00065880180800d011b3d28800a0abe1c0084080022325083c812069f2c400ba63d8a802ae05c6d4018a0804e95031278801e336ffc003808067ab00094c804802052400e483d164005e0813f0d000678804a04825400cc0800059096464809c,
  0x800eb90109e0804e08023f900297c80020808ff9004e408030059ba0006c0754a80034780d20005405ecf80026aa7d84002a25b938006a080007f4be934803c082f92d0000b48014080124115c8a4801e0615f80004080024108003710093610074080032b019618803c0c74c0009608001b700b20c8004aaf3dc003006be74001a080077305db188004082cba300039080a80800061080017b4d5261045008001fd104e8082760819117000a5c8108080051100381c8192080075727fba0805a082147f000294800208000e510f02880305804a8001e181a14004608005db022380802a1e0c540008094cb4003c0f08840012080016700ab80801e86a7c4002e08032cf00aab8800e080429d00fa1c802408000ad080078b0242ed00543c6e5400189fd4240046222de000481ec0f000060800397152dcc800e4e7cb800180800af34da1a8804273dabc000a8afae00044,
  0x800c5b00acc8800c080055104c2f0804408053830002d8809c080008302435080360880eb500001c80460f5658002a0367d4005609afd8000a080103d061ddc801474ece4005a08004c708fcc880120800d4f0045ac801843be5c003010381c0064080b5ff000474802c61342c01d4c2f384004c0817c17000114803e2a2d08001e625804058e08136f1002ba0815c0806fe30078c8801812d8f8003a5e131c002402cea4005402c0f40012d5b790002a35e6a4001408030ef001bf4801c08008db89f97c802608005153f7c10802a0800959001ff4809a0822a1b0010988008434cd800eebf6f9400f81653a4003c080d6850021dc80f40801c810249e4800c91bccc00304b15b40012080631d002670801808011ab16b060805a080b58d00026480240849b070000b480b6080433300092881ae0800427006c2482a8080329900096482941ad4540082,
  0x629c94005608030a30071508004080012503dae882000816399000308810c090210018c0802149002ad8801a08039bf01a7f48018a2a7bc000c0801b6b00dafc8016080568f0134d0804259088c002008092c3000adc800c023e040082080025703ed90807abdfc1400880800971062b7481da08007ed095d1880f808004cf011c0881ae0805d4f0003b4808c0800827005c84801e0742a8001e36038c004e31bfa000e40801583116038805a08023d507fdec802e08001af13de98801e0802e93003aa4801206e568000608019db00090c80540f93fc00080800c071066ac81260b550802a408017410f6090846e06d8fc009207a53000360801d39018694801c08146e90000fc807e0801979021b70800c3f31080032081c231001f048016211e18001a1d9dbc007c0806dcf01a9ac8006080986f0045f0809c02d31800320b7bd1900000480060803095009308800a08000d304ea5c8066,
  0xd694800484c2448001c8b5060003c05a7f800b65cd66401b63c1270038ebc69340062083a8f10000d0801608064430016bc804e9718380006080083f4257b4816467d5cc0228c4c184006a0801c4b002bb0801434542800780a1754d00000880100800ac10016c8805406e67000380800fb513b020802258b42c00d8af06d4004208003fd004c68800e08000b332cf3c80543993bc0006103aa80028080085d095b088042081de9f0000b4801208022a30245a0802a01d8440110080a6ab000394840c06678c002408007510b199c805a02c59801320801b370f03fc833c11f7b40042121938003610c554003c0831ec70000fc803e0ec1f80030052ad8002424bf50002804aee0005602dd8400044ccd1c004a0cf088002a15af54000c16b92c00f66ddd400022,
  0x78204037a0d5c58010c0800cb9004c8080029024d400601317bc00220808717000cd8801401e31000064d2f9c008208003f1cc204080180800905180870807e2d8fac001eaae03800140800067080074f02c0b1000a070a9400660802aeb019e30801408021e50b7d78802808000491007888044082f5a500005080360d9edc016e0800ce30020a880582cc448007e0801ebb06864c8050a46d440024080285b06e44c802808004c10139d480020864a000302d3ac000280800679193e30801e080062f33d77c849e83b8d800c61343f4005008bac710000148034086619700018c829aa6d1900084068f880068037b5800060803e1d005744803c02236c00d00cdee4001e08000a3037bd8801a041fd400066bbe0800340fb19000300802573004fb0803208020b101c8a480120b6b78001e4cca3c006008007eb0030648042,
  0x81fe3b0009c8834e08d88c016205393800880805035000858800814006800ca04b54c000633a608006602469c000608019a3000ae08084cf68b800320802f5701c28c80820800d3f02da508234658ba800500410a800400800371092c2880841438e000620806295011f248066c1e2b000ca0833e990006fc800c08085a50019d480b0091af41000014816006a8fc01e608029bf005c28803601d2ec002008043930013548030080244306544480480801b4700664c801203113800120d799c00a00849a4b0000b48054080215f0006b482a2080045d8c91e882bc08026f50203d080a40ad279b00000880480836ceb00012880040803571002430803206cb5c0022b76438001a0e4ff4000a5e2ba0001408061b5002068800c028be0007c07f338004401bc20002427fab80006de21a4002e54e07000360a0ab2700000c803c,
  0xf100c001608223270005e8802c0803fbf00b1208016080215b008994801e08035c300b0b8801408010510e4f708022080159100e76c808606bf000028080422f01e7b0802a0863e5900003c80cc3cae3c010e08008e90055f880140ea08000226fb0c4000e080095505ada0803aa9aed40062081a13100050880f0103e6800c46c6480066e081a2810001548030050f44007c080010701cc5c800208006c5515cd8801208034bb000cf4802805e17c000cd7fbd4007447babc00b408003138f72bc801c023a0c005a539880000e08018ad076b3480340fb454000601a130007808000110db600807a0b70a401b436d3ec007e0661c8003808000e5010b58800c0c4820000a0808f1d01139480140800655002b4c801e1ee968005808003056692e880bc8f78800178056b50001290b2140060099594300000c805608055fd00a9008054,
  0x1d3dd0004808069b5011a808094080933d0001f8800669a9d4006008019c71c355480b60ce7e0024404fd28032623aa6c0036683b600058080043f00b8b0800808004491e39a0802208016972efb8483bc080138b000c6480101598f4009e21c9c800104addf8002c085bf070000d0801c14ed58000e13be3c000a0800d01104478803808000df08001673261f90096b57c3c00640801d71192abc8002b4f1c0003408000970402488036112284004a0802e2d000a4880420c890c001007f11c008c0b876ad000004808229f7d80096080020b09dc1480d808000ad08002e70cb28d03c208000670915f882860800e5900228c80181fb21c0060080128f00230480148cbc6c0024080b7c100023c802e08000e903f930806c158e3801680529f800384e28b80006c399ac00528bc48800380803d37000a88802408018490eeff08040080004f0d8b108086,
  0x364de80074066950006004baf0001608091f90096e4801216ad00004e01ae440018080569b00ab8480440828ced00097483100864e7300002481bc08029e900ec94801e08c68930000188090080013d357588805c08006a1196000808a08024f500813480e87c27140036080045d17ff108248026aa0005267281c001e080024b01fd40800e0639ec00b40800f4d02e82c8052080006b33f0188008056a08001623f0dc005c0802dc70028fc801c0a46dc005c09c8d2b00001c8034080247f002e5c800e8e0cd000400800b2935271080080800595130060801208db9c00543ed8cc01320afe70034e4d2e4c013c08000290800089592d4d013e1984e0000e10e7c40024511804001008017e92510dc801405e25c012c0209fc004001faac00060807cf7000f90803041ecb0001208001f30800371009895000e08011ef001490806041b4500030,
  0x806b2300e91c80f075a26c00fc057f3c000e1563b8003c56d350002a080013ddda2fc800408022f701620c802c080004f32d18480420802089001828807c0801b2f02c7c083440807a2d00254880760b6acc013208006f70f49f882d00801b37001a5880480d90f80050026368003008007510313888024080092317f4708114397948002a08153c500087480100385bc002c3f7e8c001c0802e9d0060cc804a092e22b000010810203193c007058803c0008080988700050c80160278100030080491f00aa1081be45e6fc03700801159001e84801a025ea0007c66b56800aa0e6c8401aa08001e753a380809608015c500daa480580800f17002f04801e0800d210137888062917684000ca33e4c000608002d701a980805e080024b008574807e090c9f100004880242ea280009cacfe18000c0218d000064eb304003e0801a510024b88058,
  0x21d28001c0803f3d021570807826cbe000720813d93000b4c8008089984015c08000ad01b1fc800a08005e704c4a083986b5fd003d64eac44004e0879d800268b744c008208170d5001a888068035ff800160803a6d000aec80382883a4000c080082301091c800c080becf00056c803a027888003e0680e4001c01e0840030d80c0c0062094bc2b0000108034080028706880880840802d07002dc0801a08020ef016264803407a45400020802581017e6080820815767000144803231f3d800ca0809fa300ca5c8042080067f02346081400c43600144023b2805b20d923400d0080014b04fac4800e0270f800360800959030154802808010f300f24c803e083c0df000640803c080089fa23ed880d6030abc0006069ff0003c080074b010248801808071830027488008080020b08003c70133e9002e01e4a4000c84a38c0048020f4c003c,
  0x8006fb14bc3080820800cfb007e9c80ec0801e4900c184838e05f11802a2423dc40064376c44003894c12c007008039bf0143f480300800c0700fa1480140b2f0c00ae26727800880800c770057a880362887d4005608000b508002d70b347100182bcba00028080064104f7d08030080008b045570801436704800100809f91000888802a1c8cfc00c8080046900364c803008004e152c064807e080067900c028809c84a670003a08248d5000594806002b71c000ea2506005b80dd47001fe08048070008e480fa025c8000240c6e88002a0800eb9000f3c802c08000e3025b6480060800025236680801608003f110302c806032415c001e250128000c080033d014dc08054080015b8210e8804e0d923c003018000250b994c80140802e3301af2c803a08000e3016b00803229edb4000a08003975e3908801a45e02c0046080b8850001f8805617ab74002a,
  0xa6128800d612c80404b010928400780a0cd4f00000c800e08010850b26708054081f159000bc8804e0800d8b6231bc8016080d31500060080ce0802821001c94808e08016eb0025f8801e480954005c080006d080025705b595005208000830994b0800602e7ac000c0805dc700087c800c08003df00cfb4801a0832c0001c3612d800487529e8000e08fa24100001c8006311230006c2104d800180b3d199000008804c121c500014071948001602aef400ea0525180194080756b00ff20818608016d308056483de0802e5b09485880b43a0bd0025804b8800016080188f000a148020080059f0b7a948064083f39b0001d480080800c0b009a4c8004080a5cb003d5c801a077b00005828e93000200800ec30040108022080ab070003e4804e0709b000080731e0001e08014d500125c8034084eac008c083367d0000d4809c0fbd7c00280a50c8b00000c8056,
  0x1b224003408054a901a0c4806208013eb0ca3a081ec141fc803ae083145f00004c80b8080085103500480920803cdd000548804c08007ed641b80800c080018dc2aa08804808026830241c88054080325d02f3d080c0080010f088950833e080006d1e107c801e1797380022080ff8f000eac803c08065570089ac800808005815d51dc802ace64e8003c216ca00004077a18002a080011b0725c4802a08032ad00fdb08030080048b0af050801205e854001e4d6310002009eb1002f2080085902d5c4801e644df0004a46240c006a0800277144618809c08373370000f080860801615001634801875323c002208000b308fc1080b008001d3036410801eb368c4000c1d680c005408001a308001cf00f5a50096034d48000408025e10226e0803c08000e3019cc88042062e140008085ab350000948010081359b00162c806e080016f031fe8804c080357b050040802c030e38000c307cd001a4,
  0x80095f0331508050080c49d0001f0801608043cf006dbc803c08000250601748008081c3930015d48102033b08000408000c7015e70801408002dd59a89880360d7164001608030850011d080543dd478005a1f37dc0030080add500093c80da08000ef58b56080541900a800463809c4001405d4f401de080911300e0b8861a9e8934001884913c000408061c9009b048006058530005608006b900d1e480100803e0904fe848002080253102df40800a083a6810002f4800202daa80082084576f00020480083680a4000a0ea30000064b70d4007e09336eb000018814a080063d14eecc80320802ecd00590080245ade58003c08000890544c080045bcf680054048cf0001a080150b0047ec80ae08006d900520080a008002872a5ac080fe08018c71b4ae4805208010f302aba0801a080142f01807480288b554c003c134afc0026081180d000518805a47b5dc000c,
  0x6b5ba8000c31c89000260804c550033c48010080e2c9002e44802a0802b4f014190808a081371100018c80ae0800581080063d00504100060cc0e4002008002f927a574802252ec90001a7fe34c0096082368700023080a847b900009c5f582800880585480012182b14001a0801c4505d76080040810b79004ed88098028c580058080029302632880ea0ac02c0120063ccc00c808002393454cc80580805df100393c8092080132d0a850082760c0994008808003590283d4800818db1c000c080404500391c809407170c013a21e3c002860851673000054804aa4e420003a0800469080066500353500320800119d02668802a080223906f3a48028080088333cf54800c04debc0096066ba0008601d3240082c72c90001e06b1b4004a0800b2d0cdc00802e080003d14f7cc80c8b97a040018094c1c007008019ed00621c802c86a37c023e,
  0x242b9c03e20f7b0000860806da5004454800a08595750002a0800c01d448000c08005db0060f08002080bf33004214831008231d300009c81d00e48bc001c0800a81006414802601a878007077e09800a4080546100e6c0804008046d5005940800e0801727014b4c801c080312d088e3c80c00800a61007c1480081b6bec00400800af3064f44809e917660000c5ed0480046080114707b1bc8042080002b080006d0c8b690072055704009c48975c005a080353300304880cc08006d9151e30800e08007271b3acc8048085a78b000104801e08003e5151d78801c0800a671781108072036624002a0238c801b80804a23003c3880540ea52003f6d1c06c01e60800b9ba75ad8807008001e705ef38806608002870800355025e85001a031928002810000597853b8803c2af3c000480805e0700c7b080b41b5418014016889800c605426c002a08006f10020f880400809b51001a588030,
  0x7f5a801520cf704002e08003f12f8c6880ce080c3470010cc803a3b839800020800ae508ca14802a080b48b008b00804e080115f2d80fc817a5d79f000100806e95001890803204b2ec003a085c89f000138801e08013af00a50c80120801387000e88802a0803235064164800c4d1aec009008100b50012548006081485b0001808032104e3c008202fad8001e5a33b4003c2fa084006208003ad3d1e60804e234bb401f808001df018b0c827a080033d0800593007b61003e08004a301e064801808089c300022c8040080016702b9a48054080085d0e424c805011e8f400600318c400704363a4027e08016130032b080d689fc04001a0c1130000a080065500bfac807e22a8e0002607481c004e199448000408002dd1abfb0801e180234008a01e72000600801eef036de0801e06dd64002a080028d4373d08014bd94a800b808004190392b8801a,
  0x801bc50d2180800e2e3b34000a0801541269c708014057518001601d6dc000c0251f4006026fcf4003c0800097080043f021e65000e086e461000070802e028a7c001a080762100020080be02304c0012080021d011e20806008380b1000060800c08003b907e018805a097cd4000e02bc4800460808eeb010b0c80261487600028931290001e08097d9000804804e0800a8b43a1488140101d28004808f038026208133bd0002f4845c08003df08005d5005125003c0800cfb0195e4807e4680d8009c08030a3004380804e100cbc00380800b15032d2c804008009ad0fa52480500819229000efc800c285ba4006615c590001c080166f00b38880964cb954000e0847aa7000170803c0800515da607880600821cc100057880041a87d0001a22fb64001808003c700764c807e080002f08001378673b100e40800fa70111b8832208fa48900003c8200563f6c003c0be6e400b2,
  0x8e9623000024800608006ad0bb800805c080091d80d6c8801603f054002608004550797b080300bc2f0003c08000ad01f0b880ac0801e2b0112e080480800dd300afb08044161f1800060be0e3d000004801e5f27c00016025b0c002c080069d01181c8012080026b06abe8800c0800fad030b80805e0809a2500807c8036a02b58063608000bf10cd9483180d43f4002c08052c30048f4801009672c001e08002d7146448803802ce48002a78b9bc002409c5240060080121f016a9c801e080009508001bb2ccc01002208003c70188f4802c08008f522c0b4801c24dc2c0096080079f0c12008026048bbc0064102bf4000205eb2800460d974c006c06753c009208074b7017da0802408043f1002288801c080146f018d2080aa08002cf0e274480100b92140050045554006a08009ef02569881100800c9d013928808a083a51d00006486e408002f5080076d0086450054577fdc006a,
  0x2594ec001e08030d1003f388018204508002e1c0284002601ea9000780802c9303b120803a0904bd300003c802a08036ad0006d880380801f85001a48803c01af300040086cf1300003080e608006c5014d94835872f42c0002066670001811fc80001c084c8ef0000488008080031d0a8f9880a008002090254b880620303bc015a33e88002ca0282b4008405feec0002080009507dba080280800b51009b70800c03925800320802cad07a984802208d0993000030805408097370026288002080092300e88480060806ff50002f8812c4b2440006c08245ff0000b8801610593c002a080016711206881c4080041915f2e0805a04d1f4006a1a1918005008053f30007a8802a0804fbb000364807047f0ac00420807cdb01590080480802bbd00297082460801db7008184807e18c1f800da08006cd002f2482b86fcacc0040024f2400321092a0006a,
  0x53868006c080205f020910800601bfb4001817214c0086081af7b0000b880821d8d94018c08245d50009e4802a2ec6380048080043f0c8f8880200800f4700464880300326c8000a43da6c00b6080ede30000f880460805b2500cc0c806e0800083080014b5fe40100464164fc0056085f0350001b8809a0800463008484801a5ed9e0002ab2854400580b043c01520a4d2af0000088132082634b0000c4815408002e3037af4805608038ff002800806c0265b800600347c80076080074f002694802617291000548001080004085f789000180805c0800f0b18b758836406cf000018080262905de7080e60207ac002a0564d000581dbe00002a2573c400cc08c7acf00005480060802b6f04b6488024080096b004ec0806615960c002608001332f85c8804808012b9000e9880de08164e900086c801c08005d525796480c85a62a402685406fc00b0,
  0x442244008238b788002c08000a30530008004080082321e8088084080038b0192308044080541301c3e8805a12fd6c00360812653000d58805203b724000808fac37000044808a0803f59001b80803a0801b41005a84807e08436510002708006c0761400e008005579a486c80220810f07001800814008002ab0a498080720746d400a808033c1000e24800c091a41900004c85640d99ac017a31d0a8003a08001335337548024084c7e900009c80300203ac003c7c9ecc00260a863800ac0800ab50060c0804e7e9b040014976954000c080a44d000214809c21fd8400165cd0000002080acf70007f4801002a63c000208092d500048880b808bf57500001880ead644fc003c01d76c0024080144d001d94805608015430669b8803635dcec010276bea8048608006850f7c4c80040cd89c0018cb31fc0018095ab4d000024803e2ef9b80010,
  0x80028108002f9005be100680816d7b0000b0808808032150012c08026082ae890009d4802a688b20001649b3540012080aaef005af080020801a210030ec804e0877a2f00019080549628e80270087a327000038800c13fe7000040841fa1000048800e1ad1ac00600800bb90020ec80a638496000da0800599017edc800a392e38000c1b7b0000d4080f3d70003f881f208001cd0184ac81b608082cf01080880f41313a000a20803835072fcc81140803cf1000a148012100001d52a6d0804a080019102590c80be08002d7041880800807f6700016080010708003350701dd00141c2c7400b208001990e5c68800e080052f04e9dc801003a32c003e08000671ee800810608003fd016fec84041df824001e08001a50efff080ac0821f7d000d6880300e25780026080297505f3d48036080060702e9c0801c087c2170000d884380aab3800660800ae707d04c80260880f590000808006080044908005d5009555000608004c105a5188006,
  0xf497c002815f51c003c080aa57001c2c80aa081ddfb000e808214080831b00022880361cce0c002cbc788c051c080025f0798ec82c41449c400160800e2f005f2880127ef42c002c080df1f000afc802a08042cb0004e8801808015973089f88018080b659000158801208001df054d6c8036070f880004156ea0001a17c48c000a6982f8001e6a3e9c0012057a3800480800d3f00f1c8800603375c0012080872f0003188024b415f0005a07059c001e338f40005008000b501b2e0800a605514000689b980004e0831247000084801e08012bf22fea880600a3d580134080274d04d78080e20823939000dec8084084fbd1000294803e080110501962880480ab1e80004336de000fc080006508000bf05a16900cc08016f900d470859a080009d0800713030985000e01bdc0004832fcb000240802027008188801e0800199080024105512d001c0803f8b00636c802a,
  0x8c8dc1000030801a06803c004808078ad00948480460800da301f860800808018d7000a7080246e47a8006c9bddf000302648f00004a26fa8003c080f02f000390809008172f1000150808c08005650ca708808e08127fd00038480d43aa17c0024080f0670019cc80480800301080033b005b5500580801105001d94807a080c29f0007a8819c16596000440802c590013d88018cb6bd800280801885004938800608008f901523480501b74fc0186080154114a460802208001b10ac41c81ca080080504856880101101d800380800b93002e48808815c7c8002c0488b0000a080042d007f8c80320804a5700201881b40800737001ef0837a100006735a03480820801aab09058880080800a9307ba58805ac22f4c00060800209110368804008010a3077b088006080327b003e7c807808014a106056480500800c8300d954802802abc4003c08006c50a113c80322b0820005a449194003c080285104bea4806c,
  0x8000950d34f482160838ed50000608212a5394c000c08148d3000674800604a5d800188512480058176658005c082f1c10001c08030353420001c05b1580036082e3ed00042c8026080064d6a6ff080100937395000030802c0802c230007d8803a08b6ad90000b480b40802a6501458c803095dbf400060800bf5024e108032117e9c000a01dfe800781a767802124737c401620800685007ae0810605d3cc012e259d680258147d18007e0c55edf00000480520805d47008c288072080062b4ad71480080800c8900837480a2914b10007c314ec80002144fc4003408009d900651c800207a0980078080db8f000908800602c36c003a08064c10003d8802447283000601d16900054036b580030332358005008002936183f880300812c77000a28809a09b88c027608071ef00d8788108942798037417ef9000a0,
  0x239958001214541c00600d4334000c0802cef002274802a0800233080059f008a79003808031c3002c68800a0804ac5005874808c086acdb0000d480482998ac003c08001991395ac80180892aaf000094806413f5e4002608001b1013ae080460803325002c94802a50ff40003c0802f4d09b148815e02e0dc0064168e6400240800cbb0c222c8014080245f09e32c80660802c7700a6d88030080ae13000208804e08e1239000034801608003f5005be0802a080025108417480f20801ca501391880884b7b48049a08595401120805e1b0216c0802419ff6800c00800119031038808a38a00c00860800fd10043b880165e974c015c302cf40030081cab3001c5c8084080083f0afdc48014080ae8f0026cc80120823a9d0006408018055bd000127cc1ec0030082b69f00026c801207cbf80034080044f125e808036c7c3d4001e33cdf8001408000c708001190131b101bc080052f0097288136,
  0x667400090064a6000040814c590026b880620801e950de56c811876ab7401220800d850308e0808404596800ba3443d401804062d400c60805c0f001928842608189dd00019c804608005151d670080240800ec3002c58802408008db008490805a0bea1c001a092fac1000028800a08017cb002904800e080026901400880300800e9b001cd8806c08189a10024e080ac08011a10278b88030084471100043880020800bfb9a843c803a0803c350004b0805c08000ef080043f026019002e74583c001e19d2200042036b9400724c75f80066429bf4010203a128002a080048100f29480aa32fb40005201a6dc00fc080ab9d00084c800808014b728ac2480060a20b35000008801052d4a8000e0e623c00b40809ac3004b748042102c200256159c3c062c0beebc004808120df0007f4804008027b30824f48024055854001408764570001648078ac7e54000a,
  0x3c75400120259d0004207c8dc014e0809b8d00093084fe0800455084bac80360802ccb028038801e08031670336cc805402becc002a080d1e3000870802a080ae67001e9c80380807cd500038c80420414f8003a01e84c008a78bd6000200804159038260802a06ff64007e08026f5074810800c0800779008ee8804e02a224001208017b907f928810086a558001408021fb0079708078a92560014408002e70366b880180800071033868812008002830a6b58800420b860006c66c5e800300808621000258800e0800e5d102d6486fa085628b000258800e01f6ac00222da998005698215c000a02e3980014053b90009a09438ab00002480320805f99001f48803c0494c0000a859f5c005408091ed00039c80020b8700005808004cf007890800608009c705cfc48014080048108006230086b500100800d4f29d0e48024080149f00b964806e080161527891880cc,
  0x9bd3c4007043130400181023e40026080044304e470808208016cf000d44805c0800ddb01961c8004083ed65000144800c43ce84000e08021b30346588088080001f358ab8800805b948002e01ca9400860b92f0006429ccb8001408000e3080011b4f6ca1006a03ce640012a97f8800aa080661d0014bc80de0801e07010e58801008b8a80030080177b003e88806e080bb400285c31b400c0ab5d2403ba41deb802a60875dc700006c801a047368001808015370542388030135f8800b2062a9c0006031bd8004a0e0c3c005a0814aad000110801608011c3167b1480500800a6f619f54810846db7c003a0808821001020803e08006070838948064a0056c010808001f3111e04819a0801a210033088124080000d12b0108072030294001a071458000c08064f9003920801e0800071080049d07453d0010080042500600c800e08047dd007fd8802a,
  0x80671f001850813e0800e0900152c824608001eb4109488010085cff5000108802408003cb006de08006a4ff4c00180448bc009c08000c7080014b2226e50044080071f015094801008e1b2f0000548042080041b025f808002081ca47000a7c802e04c7a00096083ab4001e03f3480038080046913f9b8801c080052900d5f0802a080006b08000bf10c38d000e1c9060001e080061100f7ac80c008010c94eb27c81b6255b0801e617e4bc005a80a4d8007c0800337530100805c08542e70002f8839c080a0f10002b0800a0804f6d0059dc814001ad94000608001b71e2030809408015cd0600a8801e08003a97f23cc806020a0cc0056080035f021ca0800a08009eb051d7480660800ce37f71c0803c0804eaf00dd8880300802b3d027ee8806c086430f0000308054080e8eb0003188014080031d01e9408016080903b005bec803008016ed0013d4800c0826b3f000114804208043cf0007f8800808001f300e6a8810608009ef0390e48002080020900fb488006,
  0x3d7bc001608065210002588018024768008c0814c450000e08028a6c05000680808321002c80804615477c0042080021d0800241007a1101d00211f003ca080020b0b2a1c81aa08000ad01d9b880800891c3d000038802808016d3001de88002da62b4002e08000b5059718800c50d1e000ce0803835001d8c800c2cd74c005420e4bc006c084de49000034822c035bbc001808004cd004e5480020756a0002e8a58a4003644e63800742cdfd000ee08f67c0054081897d00153c80205d958405d6040ac0000c0237f8001804061800885afca8008074ba68002208120d70008f480300e3ae40014081d201000d0c80522758c8004203d5e4000601cb180012080184901209c8038080064907beb48004dbeb1400b69c46a000040801549007ea8803c0800a99b49ae080380879361000170800608024df006eb4802a,
  0x800be94dfa24800668988000740d3cd800dc08043f90412e080e64a267c0418080002f08001c925c89d0012080003508004450dd7c1006e0803d9d0012ac800401baec006008013bb1b5f1c801203d84800180807d330021788096435d5c003c080227302799c803e089906d00008880040800a9308e4a08032025004011a0800623377e18812002a8f800541197a0006c08039af047e28817a028dcc00160801a7d007e18800c2e83f00042046eb4000c08003e526424c800207c270001608001cd6bc0948024080312102d384808c7113bc0034078054002404539c0018089db970000fc801a26b850013c0802c39024f7881140e001001f408010bb153c6881264da0ec0148025be40044080403f00076c8192597c40001e0ac45c006008457ab00010c807c08e89c00aa080051b051c6880100d9ab800ba08003a9004fd4803688dc580032,
  0x9234c0000c32c5c8013e08044f900911480540801e6d0c69b4813408160f700028c81ba08001015a097882300888c73000038805808007550278e880140800fad0018d08042051d7c003618c20002c4080063d028b68802a080148d00574c8076083cadf000078804e9b50bc000c080042705b6bc808c080decd003f5c801c0802ec3004ee4800208029d50302f0803a08005030095f48038a430ec00280812b8100027c803208011a70c78e8800a2a9ef4000830c4fc001c0800f0d00729c80b6090cd350000108088080326f0048c0807408001c1312688c0c408002b3006810809095163000a84496a000264f19740040072684012808001f302a56c82ac02763400c410e1a4000c04e8c4007e2aaa10004a08000d301946c80940803c1f01395c803601b258005608093a7000c9481b00800b991de0dc80a808005f3002ecc809a0802afb020028802c0800a1f013cc0806008007edcb8300803a,
  0x8004e1004b2080100803bb90003c083560808c890001ac856acc68c0005803b070000c42b0580018553698003c263370002c080351d00aa08802e0800aa90064a4802608000a309a270803cd79f78000a020bbc00802a30dc001e08000830da638805825b168005c034ee0000a080654b001f2c805a08084250002588020080640900329880100800fef0073f880061998cc000e08069e5010c9080240808851001408803a4261ec00060804c21001ea8805401b2a0002608003f5006c5c80900804d0f0331c4812a9f582000fc060dc80216080922f0001d48128ca676c03e23c22f80038532b98001805eb9800340805dc70005a0801407f418001e0801d530113148048080230b00172480e408032630170848040c8082c0054080558501896c803c2de3f4000ec9c6e8000a08033fd047d6c805007649c001e0869ec30000e8801c,
  0x1e5f50008a080486d00e774802e08000f11691a080a43cc86800900807fc900b168800a0800eef04d244807e08039ef0070c8802001fec8002a080003dc6a05480520a1eb0002c0489c80006075254003c0842e2f00011c80960817d29002038803004bfb8000c07ac300006032b7c004017cacc00063883f8005c0aa5600288080009d07ae90c6400801ad501dd3080e00821a0f0000b0806c1d4158001008093e500268880020801aa703d324801608006b91330c8800c34a7300008283cc0001608bb6c00360e86c800560843f4003c04d8f4001e084ad800065e77d400760863467000030802a4ddec400960801a87076a70803c0264a8010e0801e49003444804e029820008c08001c1a3b7d880480804d6b00d7c880160800185dd3f7c80240a93bf700000c8042080402b04e180801408422a500006880040800c830020708038,
  0x8004490075b480440b9f1400220801c3d002a48829a080009d080017f047a55000208001370f5920806c08000a3089288804e799694000a0803c6b037ff8806804f6d8002e081136b00045c803838167400540804e3d00ec3c80360684680268150c7801a6a9d5e4000c04c8ac00420804f6d00d0d0800a083e7170000cc8192408af801700803f0b0099f8807e04bc8c00540802185028114802e037728001e2e9fd400240804c4b00ba5480080802afb036df4803c080010f08001c9020aa5003468e41c003639a938001a08002dd0070e4805408002ab0d801c801e1304e000760828a8d0001d4803e080510b001058801c080006508001192ed401001416605800424bdc1c003c0804a8100294480e802ad8c001853f1fc0032433be802b008008f5006ac8844c0800eb1001d808088022e90000c08038350061f880260809917000214804c08010c903444c80120800611065b508080,
  0x809b9f000848803c1000025086600802a3d1384000c08043a900091480100802ba9000b048032082a75d000910805440868800580801039123fd881500800d4f00a4b8803c039720003801aed0000a7ca91c00060800c6101e690800e08017270e99a480127307f0002a2f73a4009a08000e302419882a25a1e7c00463a8948003858f988000c08003d1005c30802a26176c00a27dd26801c849d6f8010e08094090018ec8012120b6800040800bb7240780802018c440001208b2d4000a32ef08006c084030000808009770bf620825808000ad08000b3021051000a08336bb0000e4800206074800280800aa901ccc8803c08002f918d17080f202710c008208030cb001db88012080986f0001a48096080004308000d319543900a20802a8b02ab04804408105bb00553c80b80d5834006c08000530a25c4824008001012e1a3c801a01d2d00036080305500163c8040,
  0xdc55c000611207800720801337119ecc80486b4944005408012df2afbe4800a024a98002a080006b8e0044801e080044303abd8801e1bf2c4009e080124101c0f0802449ae480120080a5df00bde880be08d261700005481b00800107080022d060e7d01ac15d34c022c080013701a58c825aa881f8000c98821000300d3270006c080136d10e83880160f8b74001424f7fc0004be8e4c006c080016f00defc80324770e00046129b94005674d7880052188f94010e0801e2f005208802660831400069e1410001804d5a000405386e001500800097080010109db01000e03adb4001208001bb7493c0809a1619c400f0081a57900009c82400801093027e3484500805ca7022c14801e08001d3094b90802cb059a8003c09d880000615e7ac0006ba86780030087165f000088802e105e7c000e07c2b0000c,
  0x80016701242c81f4080403100392c8028566fac00420800edb050f70806265434c022e08002e3028870810c08000651df598807e6f0d140042080031d00f07880260800c6d0018a480220835c03000678801a3df4bc0006083a2b500015880280816d8d0001f8803608021b500a2b48020074c84001c0272940024081bf7300183c802408025cd0006cc800808001eb0cbca4808208002cf46e990800cc45978004a087914b00016480722165c0000689f7a40010080083383796c801e080a0d90039a88018637758001e0d0a0400364a4900007e1d2ddc0014081c7cf0002b4801011e4dc00e69c9d700094080c775004578888e053f940024080285d035664800804bca40034080351d00084c800601da6000200800acf00b7e08006080010f080048101109d0006080232700257880061ae834003c080224f006644802a080016f034f70806c086553f0000288016035d0c008c,
  0x4d9634000e106ef80042021a3c0090188ce40016080003b040b7881440764a0012608007513402fc804a0802cb700b5c0803a08029470007bc80080801b2506343c8034081a569000f3c8086080031d1373f8801e080092b39653c801808409bd00005c801e08000a708000ad01d661000c421558003608009a300febc801e082925d00016080102db040008631c7cc00063ca9d8001ca1f550004808011fb2b70a0807a0801a05165b6c80ac080092f0ed9b481ac081154000ca50764004c1572b400800760dc011808224a500008481b808001b1012f0480240c300b1000004811e08001fd24646881381da25800800810957000208801e0d89dc00180880c510000bc8012022348002871d858004e199b3c008010975c0082210948007208067df0024e4804e08004935f03e8802a08f52f10000548002d263a0002e080217d14b64481040803457035b248328,
  0x8001eb03e2ec8012080ba55003be8802a0800c4100201c8032080052792a0e0801c09d2f2500001880327d8f9400640284340038ab8aac003608008bd0080e08036080165500419c800a01dfa000c640115400260802ff500d348822c0251d000740800517009cb8809608074390092a48070616e0c001a3e11b8002831a4780054078e70001e080199700be74803e36ff08003c080001f09496080360cddc7f000004805402ebac0016086a02100006080300800a850abd8080120807f5b003a5c8530080385f0009148046080078d0163b0801a0802351029a5c801e08000bf08001df077001005408170e7001ca880181588e8001e08023dd001b6480280826d4001208005db027948800208004a90689ec800a08005ad475320805c28fb980054341b00004005748000420814c6f0004bc800608116db00021080245e92780048a293780606084df1b00039c802c0807271016ad48010,
  0x8921e500003c803c08001cd021e1c80661297c8006c08024790c0e40809608105e30007bc84b89ca5440006080283d02ed788010019fc8000208012b908ffa4803c231274002e284ee000020800b47001d9c803604b2b0007c0801777000d68802c0800aabc559a0808a08019fd0549d48364b4c5ac0090080416b00309c80026206e000220816ef500233480d208001250141a8803e08005cb003d54801e0553c0000a0804ed10004ec802a13d2c8005608024bb0909dc8052080122306790881103c1678005a137864001c01d8bc000e08004a9008ae0803c0800e8f0cf838808808002ddc2fad8810e080067908eb0c82ee08001b1080023901d6a1000e080185501d48c800a080908b001710800e08095bd0001e480dc08004450152c4802011065c006603cdd0003c0cb968002a63cefc031208008c300e42082b0080c88d000480802c0801421000b4880065c8e2c00360dd110003a,
  0x295b400b8949a3400960b0460010499cbf8016c60378000a814997000020801741009be4806608000c5080015b2e7c21016c0804cf100055882780800557034af880a0055578011c0800463b7af6080100800059080089f03660100080800233080027700b39100101ae8f00044086bb9f000058802a080554f000584804e038be8000a08006b933c894801213e2a00068087710003c0291c80046083c7610000fc8026080098502020080480749b0001c08073bd000be8801203fe94005c08080bd00dbac804608002e30aba50807a0805c510064fc815c728734053ea5d6980162059f94005a080155f002910800e0306a40046100001d164328c0025ed41c00ba232d5000c0886630003a080f551001b6c804e14088000060a8234004a2f156000540802ea5006c88801c300000308000479d0801403208030bf0310c4800abc2cf800800ac63ef0000088016,
  0x80015b08002f9052fb500040801163002c9480600800e5d00123c80ea01d55000f613d8a40024080085f04632c80181bef6400020800115024dd8800c08046d301b5b0802a0800449003a6480f4031b8400b6081e535000f28800ccec9f0000a0801f0101080c803c08241e100024c801a082650d0002b0801e08000a70e10f480040800b890dbf6c80140520fc009cd2fdb4000443d9040044dbc70c032e171000009008008ad006f60803c080c499005568802a061e54043805894401a4080157d1437b4801403532c008e028608004208006fb0b2adc800e201f58000c0800d3d0abaa0803c06fd48001e07a8240022364c38001406e6c0005a097829100002c803c0269a4001889d97c001c08055ed00047480181d145c003808000ef09e764804e0d25b0001e0800b93005774806608001cf1ba8288012080586d008984801e1a52580006,
  0xc6870008003661000f601a534003c1e17cc00523fd6f8006e19c3dc001c08005a703315c8060080042700389480a8d5ac2c0012080016718c900804a080e219004c4c800a03cb58002425ca10000e7457b4000a0801159461460804e0e24340212080f2b10005e080e8159510003808015c12d3b60839c0f68c80108080024108b168800a0802a4f0062c4800e2fb658003a05355c000c08001a575837c80960e7d500008292ca000bea0baa4003c15b3dc01ca088348002208000fb080017500e5a500560800b0300d888802e54000c003208002930234f8800a080c93d00024c801a406fa0003a082629f00078c80900950d6100000c802a08002f50093d8800e08099d700023c81ba08006d93233b88426080c665000f54815e08001df08002090288e100244585180042080221b10991c80060844b80022082705f0001bc801a080082100b9508012,
  0x80013900e49082660800b2300866c801c0805f4700a8fc806e0801ae3000d708070083ae6b000210802a08002510cfd5c804e081f65b0004e0803e080443b000fc4806408903a1000054811c081afa5000e0c8040059dcc003e0800ddb008dc8808a0692fc008e0383e800180815e590011b880ce0805f1100095c815408090b90030e4808008001f700e954800a08002ab0183908032080089b001bc48076080026508002b3006721001e08003590053ac801e0ab10800204c6888001208047dd0018ec813608637e100007880900802ce3015e8882e808000e31c33f8816a16d44c00ac0834147000114801408173170017ec80760800407051888800e436dfc005a7f8748000a08001073f3e7c805408258a3000084801408066970005e4805a1bf64003f6080222100217c801e080b2fd001eb8802a0e3cfc0060081808b0007e4801608000df012b58802408003370c88b0807e08021dd00c12c80fe0803b7b0008f881e0d0866800104369c800b4,
  0x8067e50077bc837e0800c110026608364088158004e3722ac001408f1dc0006129e780076180000d9326c48078cade2c00380589fc000608501650000d080180801f0100ae40801606defc003c080010f0a7904805404bbdc00240c347400841c2e3400200628dc013608000c1019c988054,
]

theorem S0 : RSFrame.seg 52999890000000 52999890998066 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100114410414114414404510414504010410510400514414104114000104510500414104104114104110404114410010010504504500504014014414514404110400414404104500514410500114010414114014514514104104010000110414114114114404400504510114514005145404100555504550451550414415055555555155514514555545555555554511554515511115515515555545555551554555555415555555555555515555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555515555555415555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999889991808 0x0 D0 7663 = true := by decide +kernel

theorem F : RSFrame.finOK 52999890000000 52999891000000 52999890998066 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100114410414114414404510414504010410510400514414104114000104510500414104104114104110404114410010010504504500504014014414514404110400414404104500514410500114010414114014514514104104010000110414114114114404400504510114514005145404100555504550451550414415055555555155514514555545555555554511554515511115515515555545555551554555555415555555555555515555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555515555555415555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999890 * 1000000 ≤ n → n < 52999891 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999890000000 52999889991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999890 <= b) (hhi : b < 52999891) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999890 52999891 RSData.cov b hb hlo hhi
