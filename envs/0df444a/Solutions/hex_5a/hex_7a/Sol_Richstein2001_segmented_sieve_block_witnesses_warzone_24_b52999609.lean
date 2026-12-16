-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999609
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:28:12.678008+00:00
-- url     : https://prove2.me/submissions/592887ed-3b61-48da-b1a7-d7227daba07c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999609. Every even n in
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
  0x246308001009348870000188218081a8d9000088802208257530000cc801a08003370192e080e207991400fe0800a6f00f26081000800f59002ee0805003368000ee9f972c011c3af70c00240704740028080047fc2df848018054ef40012080017f09df80805008001370800a3100bea100280a8b10000c080011507eb88806208032f300413c800c8c85c400a608308b1000570818208199ff0000948024099fac02f808000e502009482a608006d309bec8811a080020b1708a48008594f7400060fea2800360804be500a63c804c0804613002d0c808c0a1a340012069328000c1c6be0011208004eb0b0a6c801439a6b400ae0a87651000008800a08013ff00129c807e086e3c30001c8800608025e102bbfc800818c3ac000a35d678001a080564b00223c8022073740002608058a302231c80340802c810197f4800c048e94000e080081528ce9880f4194e5015bc,
  0x800a2100b35880540800e8f446af080ce06301401da09797f5000020805a0a8e14000a093f18001e0944dc001a01e5d800f40800355013800815e1c4bc400c090e534020a09c440d0000108016915bac00720801a21001e6080980800935008e30808e080042d04c8cc802a080006d56640080240801df90180d8801e1e7ddc00020d472800ac0852ba3000120801408006a101a468802e080c3bf002f94803c0800067ce9c9480021099a000300800059080010d0cea41009402fa7800e6082791f0007048100080090700192c813211f508026a080a039004fd48002080045500415080160804f810008c481c20850e001b68f5fd4003e080364f000778801002ede8000208006a327985480661d9eb80006098c0c00ae25b62000121014040004080478700051c800852fa2c002803a1ac002091075400d82092ac025c0b0cc40062,
  0x8058f900083c802e08011f50121b0804808004a9025b00843e085ba3f0002348002028780005408001cd080037702a8f9001e05b6fc00360801877001ff0805a01af5c00280bfc9400b6082134d000dc08078080015108003cb013ab1002a176eb4002e0801b23001da08024082e82b000408801208028bd000984800208361390000b080ee100002b894264800271609000b40828b17000068807c080161b10713080604084500056068254003a080019108c9d081d0080115f0699508204103198002a028dd4001ebf2048000a080017f01a8ec801808003a9164f94803c0800ae500636c8006275b5000620864e6d00005c82c83b5fec005a080701f00403880f0080013d08950880cc081bc6100075080321173a400962a6f80015a100003b047cac804a0800ed50282688018098758002a5a16e40070080396b018594806608000e9022398c01e0202bc004408155290021a480122a3aa00004,
  0x80003508000c109000100b0acd3e000d808028db0025d0841808001d305904081c202e22400680801ab9000b2480300888f2b0000dc8018795b2c009a08ef92300001881f85a2028001a0807ef1000ed4800a0800d81006750805c91fc58003405de1000141c8f28000c080143b0af070803606d9040016080015103400880540228f0001208000ef08298c807e080188f0025b0808c0804465007e0880343a8f90006208002cf08007e1007c8500540c04ac01024ef5c002ac3975b800e4100001f2021e08058080074f5d1fb081c2080116301359c8284080474b000a84802207faa0003e0245a400301d8edc001813497400280930003000024804e08345f700007880360803d2100240c80ce080ced7000fa080225551d4003cd03584001208000bf0474c0801a080044f2572e4803689bc60002e7537d400e613f288016e08e26cf00001c81ae0800c0735f04080aa,
  0x79773c005c081541f0014248078a4551c005a080032900944081200800175020a8080ca080050b011784803808019ed18bd04805e02eec00132392db400f2172f7800820ea54c013a82b200017a0800d0100f134801e0853d110000708052682adc000608053e900c120807a080a5e300151c82a679d7e000a2163b1c000a080f7870001c8809c080df33000990802054eed0003a090bac002405952c003c1646ac022408004d516d36c81061e1128000e205334004c4eb904001822ea1400965e4b68003c981900002c07125800100812dcf003dc880b60adb24010e08005d51153008118025ad0007859a060014c0853b0f0000388006080327b024e24804c080127d0014f4809c08000c558db448050080016f046c1c800438ae04006808004a303110c80040801c2d0013148084080010f04eec480440800a39009ba4802e,
  0x250f8006e0805bd500724c80840ef42c005808000c505f3ac800e01e0f80004127ce0000c0d9698002c048b50003a0800db72dc9b4802608098fb002d5080e40800c77004978818a0803143009924827e080020b122258801cddbe60000c23548800142247a0003c16e388002204ff4400a81acb2c01040800b4709638c8042bcc1e8001e0cf84400240800ed100682c81f0080930b000294821608035a1002748802608000a31283cc8016080decd00108080140ae9ead000008800a0817317000a74800e043448003c0800f59001af0801e02a704001ec3b588000606c8e400760800c110188408032086028100010c80fa15004800a8080263f1034e881ca08070570006dc816c5ef4c401380675b4003208006df059a088006080040f080062b00440d0004026544001808ce44004a0800097023380804808021fb00eb108018cd87400052,
  0xbcf2c001e01c478004c08003130958e0801e0800455b3cfac8026026d98001c080121d102de080a20800821101c0480060818f05000ed0801e0800287006d148002080067f003250802a08002dd06e6bc803a0aac58015e095723500001480e408011c300443c82520ca360013203887c001808d95b300002c802e0800a21049ef080480800665006ae0812e080065b04e9d4805808001df06afa48018080096b00bd6c80122c2ec00020188000002808003a900ba308014145f88005e0800049080004f1cf9ed00b408002d77ed914800c2b45bc01a608000f1162e00801c797b3800620800d6909974c80224389c00002056ddc00be08004cd0342c08108d6b3f000560800c1116e974803a094fa17000030804e2b4184004a081982b001420800ac915cc041608011ab089620808a080070900ca0c8172081011100136880060802d710018b4815c0808131015e1c80748c8594002408000c71ed7d4802e,
  0xbe1ec0000c0804bd9006bf880a2080042d007994816e1bc60801aa9793cc001c51759c005c18f4b400d6080314b01ea98816a05538403c408018d902df54806e095e33f000020805a276b6c000a080f679000498800608006d90f099c80266accc000185baad0003a08002f55654dc803c01a69400440800283080052f00823500160806187001950800eda848400400800043080033d0588fd00181220040038049934006408119390036e4807e08043cf002550803603a974002a0800043070cb0803c080a88f000438806e08006f719e5ec8036080008305f210802e08f4b3100003c8096080036d0b0928807a080207d007aec804ed1c248032e15bed40062b94398006008a4da7000058801608005bf2739cc806607f20000120803835007ddc8230b5d86c02a60620f00156087c440034082cb01000a2c803806e95c0022023958000c0800e751cedb0800e,
  0x480a7800a009979800080801271006758800c08023630d2680801008025cd0cdaa0803e0c08a4003a082e4590006908558034140008c0809a0f001988803403f8400014107ea800663f818c001e09d07002e208096c10038548144080371b0045dc809608007cd132ed8801c080006b0800167035e2100069fe61c00020c19d0005e08076b70002dc800808005b30f1c648006c0f6280016080b9a70093e480120406f8001402aa00000a0800f2501527c803860d03400240800b9900332c800a080b0cf004560801808008ad030450808a08dc26d00005480e41139c401680816da10001a480c0dac4e406600846a1100048c8014080031368030c80060c8c300028080305b010680805a11628c00260801b2f003080801e1243cc006409d676b00000c802408003d70127a4806e27ff98003c01e260001c02d888004e080582b0007bc8014080010101525c8012,
  0x305fd00002454174003c080074500224c80961e23c80022080b91b000b4c80ba080032b080037300da71019442491800a6080380501683c816a0b1068004830b6a8004c0adca0005038000028c8570c01c01dd1800500257480018080109d0010288016024c54001e080161300633080ba021da400de0816c3700012083a40397780030503cf8004e1896ec001208032090016d8802803d278000699b64c001802e7040042222c18000608011c323d354802a0806317005a48801a01d10400fc08000e3083af4809a080503f025cf8808608000ad02159c82d40843e370000e480de0801b551455188056081b82f0008fc800c02a974001008184c70003e4812e081a1b900011880d208006d30a033482080800e0903a2b4806cd81d4c001e9c82b00092b2c59400400306b4003601bea0000c4d6328000e3a0f9c0042,
  0x87cffd0000a880440ad4b0006608060cd000b74801e1a814800300e6408001008050ed000c1880140807195003a00800c08002a5013178801c08004cd005b5081080801f990007e0800c0802dc5000eb8803808030bf00ba68803008013bb03a0188016056784000218bfa800ba08067bd002e9c803429511c00ae0272d003385e5da005380800dbd7ea7d0803032487000660801acf000a4480080e812c000c08722e900005c809c2ab7dc0076080335f04a3888014080001d08000a3d641710024080089b001d98801204251400786893fc00063cdb08004808008bf007c88801c371a60001e080edf1000d74801a09681eb0000108004b49c4800420800611007644803001b3fc001a6b2a30000c08003f1080059f008ae9003430a59000480daa0000240800655004c68c00808000ad08000df014e79011a08072d700303480de3ba33800a03a39f801d414a4b00030,
  0xd3319400080800679003764801808011fb18d5a4805e0807e6700c540808c0fb21800160800061080006519161d01e203ad9800d208002e7025a24801c0845217000474805a3b0f88001e02f72400aa080096b004ee882280800a571426a880f6a4e85c00d808096cb0031ac807608a490b0000c08096080100f069e1c801408004c711ea5c801608006bb4e27c0805a0800c310801fc8014948f14001c080048139a3ec8012066378004e080254301fecc810e86f4f000ce6149cc007e080812f0002088004a438b0006001b0300032776014009a0803cdd01c158804210000c70380f4800223d1300046935dcc002403882c0066080572300ab90804e655ac40066080018d5dc8e8817a080015b00d794821e0230c800ca08002ab0136d482420801697080c0080a25fdb44001e080050920798080100841d7300012080360803d7305cdfc8056080103f00b3f880700800137024a688018,
  0x88fc8900006081821f3424002e0800821936600805012a7e0003008026c9001d00800c08bfb800220e74d4007a08005b308009a3002ad1001e081cc25000dac8004080f89f000aa480380673cc005e08000c1014ac08044071c6800480800175080052901aeb900100800ec33de078800e080031d033754800a08f1d3b00004880ba080059f0051548026265928002e02fb74001a08002e31bf238809a080003b08003f1198f2500d80802501001194803008021e50f53f4800c0802a13000564804a08003d1040688800a080d60300504c80080800a7b0d2c0480240802d65072f2c800cb33044001204b7f00036100fb40082b338800440080002b136000801c0783a8002c080037325919080fa07d3f401be08003e501120081ec0bcb8800220804d81003ec4800808014750b97c48010080049d00579c805644fd98009c08004eb177190801e080008908000c502518500404dfb74001407ea24004e08006a3003790800a,
  0xc9540006208022310ca214818c080364d02a48482525cd040005e79461c000608003fb07d9b8800c08031910014a080780815ae7000e1082a2072e1400e22207b800261a64bc003403e01c00320273d0008208003b30481d4804e0975f00002080044905a67c805a08008dd0081388172080aa1700308480660803f5f059ef8801e0308340002a2d1a8000a44cc4c004a080118d2bcca080040dc878014c080033d0088c0832a081b0110000ac80e208002a13d4b6880a80293b8007ac1341400be08004cd20785880a45613e000180801d751b0970806604dd64001c025914005a01f308005608023c50017bc8072081f80d00023880103f9d98006e6dc96c0010481674002a080b53f003d988002c732bc00361b50d80018084f1930002d8811808006d30183d88012080152b03aaac80780f1cd40102080008908000ad07f83105b8,
  0x2c47c01303aee3400200846d47000244801808ab00d00001c80124793800034080107342f348804a08045f500c68c82fa92a8b0011a0cb16401f6033d500008049fa0000a0801051024864803c7a6724000c30cbc400120c4c68003e08064430208ac8006080c3cb0007d0801c081005d000d088002c56b9c002a809380000c08085d3000ad8801e16c42c002808aa91100009c804e329dc00078262a70005c0c7a680036051c1401ce0af730005802232000ce0260bc0046080062300eb38804e080015d00e0dc810e16fe00004e6a50cc0018080327700d2fc84a40392ac00f0a3164c003852e26c003608052a50120d0803a2ad44c00260800f29007c708018099ec0003034d960001e0800d4f5a3c8c8054080009d0e698c8030080185524cb6c80060806e9f008ad080640fb7780084,
  0x44de040212020ed800343bb500002c08000fb047ca8801036de18000207148c00100802eb100075c80140bbfdc00400802485001e6c8066080076d0087908080080314b08b370801221a354003c080030502be1c80041aa2640026083a28f00010080123f0ee4006cdde60c002e0800409220db8804e0377dc00024e31b8006008145c90000c8802208001b10800515009fe500920801e49000be080d008000a789ab40816a107f0c0348080473902e234808a0800a75002548816e037f54001008098bf0001a48030080008b080033d02c33500e60800ceb0b6de080721a995c00460807075002370812202080c00780d33fc003a01afb8006c08009230351f080240a1e980042080004708000c7041d85001208009ad00624080724d052c000c08000a70970bc801e080bd9d0002b8803caeb9d0003208008e905ec84803c082533d00016c811e02b098008a01bffc0038,
  0x8002590b2c6480040803dcf00f45c8008631a2c004c080095f01611c81620800dd50036788038080007122de8881b4080302902022080c602fd24000808043af00193c802a0800287141f7080d8067f4000480806719002d50803c080160706966880540d0ff0003a080163900a2fc8008080055d01edac80a0080157d026f3480300fd8e4002c1b09d400700800d030042fc801202121001fe080e9a1000c3c809e08000d30af438839a08023c9117f0c806008015cd0065c481861a17f800060800ceb002fdc800e080077391e7d0804c08023bf006138808c24a880000408132b50006a8802a0803fcd0005dc80361938d80068230eb8006a080051b030414803804ae34003cb11bec006c08025ab0117ac803c098704001808008ad04495c80480800e2f01760c80420803079020198803c032aa0002a08023a7007894804e4a2450003435bde8006c0800089080032906351101e86f7be003ca,
  0x8000ad018f9c805a241080002a08051d3000bdc800608001995760608038080177b005a70804c27a128002c08002bd00a34080102c646000200af8e00378080058104dd5082ca01a7a4014e145d4000660816a330005dc800c06621c0038080050300473c80520803d21003138801e08028610017ac802008008f94ac204806699550000d20808c5d00250c8076093492d0000308024080010d108af8800603d6ec00500803127003b8c8022080624b01621880ae02a66c00027d6128003a2004e4001a0467f0008e0833bdb000834804a08000c1096380801c0802047001ea880429eb17c003e08006d303ae5880de08028f701d4dc80b40b331403ea0930b0016c438fa800241b501000080b1860006408000430d399880140df630001c08170bd00205883241d8b9000620802a2f0045dc8084023cb400420819dc90004608036100b040024,
  0x8003a13429a480060801edd06ea8880100802d3b002ef88018080002b05da08805c0868d0001e021c8c003a08029a106f1208162080bd4f00126c834a1530b800040b0e80001408001c9008f0880701000199185ad880720800fb5002a848018084e4930000fc822208000bf08000c7119b2100ba083045100012c80e608028c10bc3e0803a32c5140074083f38f0000948004ad427c001430346c002e08108050011288038049ef8001607c55400a808004fd0189848050080002b08001337ca43500180809203000194803c08000a365a9348030080075501e29c803a0801b25024810845808004bd4ecd4080300800251080057700b861002a080159116f424802e051ab0001e0800d2d0eeb54815e0b65b8002a06cd540076080084100850881440800281080035f0139510002054dac00120859e9f000158800638210c00180805219001ec480466a4e80001a08030d101c814803608009ebdbe4a0815053f1400100080008b080018d0a4f410006,
  0x72430400dc0807f6d0016bc803e01ef88001e484814013808cb3c01e40800185035f04802a7cfa1000aa02b9940480510ac400c0080018503ebc480042d915c00748d7a8c000412074400180800d8b644e1480060800bb91aa7f88050080565f0022a8805e08011a111f19c800608038dd000480800e08002ab01e7f4810c08000ad08001190717b50018080314b099d5c8024194574002a38f2800030080002508002a1077e21000e099d24002408c969500001480160800f0d052290800847ba8000700fb8e000ba080033b1e432c80baa56a98015804b128001e08003df0eb484814250890801c205805c006e080156b00ea8880901889c8000a09450f300000c8044c2c7f400a60819067000ae0806608002e70296948144082c189000114806c08002770079bc805a08025ab0732008014081bd790000f8812c0802c410437808094021318006e0810e4d001aa481ec,
  0x8001198818c880480803173000a98801202f9f4000e0802513035c18801c1451a0000608009ef00f63c80368134f8001a0808ddf01083480040800f1714ccf4814c08007c31333c480a00800371281f64804e081aad300010880020918ec009c081f66d0011e480b208121af000558800c0800e750a71c0807208000c102031c800e3d12c0005206c17401621b5ad8022e0801c3d04f44c81741314b400d2066db0006201d8f400060d6120003c08077a7000328800c68e7f00066090228d00003480f00211fc02aa8e5510007808021b300cd20802c0830367000808803c0800493170a10800a08005090048fc802a3116b8004418d820001e080071f01e1fc80721a8b400030080085f049520803c08020b900d4f8801221f8bc000a193ef00096080007104838480141eaea40010c4923c005402895c0066025ff8004e27df740020,
  0x1ad94000a0874f8004808000ef01f6f880201410880024081a4ad0007008036cbbf64004e025a080016080017b9a14e480420801639075858800208073df0097cc803a080010f15db30800c08005ad00d36880c80807091002dc8800c082572300007080c6080018504f13c80181ad8ec007e084d7eb0003e880c6080147500108483240f1b5c012c2568ac02461646e001c8080222500ea10810c0e500800180800a312b35d8800608002dd02e01480240843bb3000084800e0800bb701950880220805449012dec802402b6d4000c04a1b4001402ac740064080191b001374800c0800b15a030a48002607b280040081880b0014e88066096fb400c8080c51b0001cc800c080fc0100124c80280284ac004e080063d0b6148800e065b3400a008023e30f5a6c8392158578030c088b183000130824622595c000a080035907c290803e080176309604c803c0f4e2c003a,
  0x8256130000e8802408025bd00dc00801e7514440022080060705b0808026080115f0085c481b4bd4b6c01a6080737f000280802208018eb05c6f480180800cf701308c806eac4230000c02618800280800101080052f02c179004a044914006002d1cc00820803a13058c5080260455cc02409df3cc0144758804002208010932170f8801a080931f009e8c809c0800eb10195ec80a6080007f08001152038210072080b8cd00734480300a9df1700000c804e4095c0000c08001b700a428805c70d110000a0800107a8b76c80360789f001ce0800ceb330414834214061000260d5b6c004e08053870049e8818a1cce5401080808ba30003cc802c08005b300f3a4801208022310013d8801e048bfc001811821400587c9cd4002601b9e0004808e58e3000010803a40275c003e080095f00412080e4ad775800460804ce7001be4813e08001f7030870800e0cce8330000048024,
  0x22108002a08006f701408c80660802ba3001228803a0800b2d00164480441827bc00060fa4f002ee080b903001b74807c71985c003e0804dd700050080dc01e258002640ecac002a5bb508001c0e2cb00014024b7800160800223080068300e57500aa08000e97788c883d80810fb50008d881080800fad2222d8805e04f08c002a0804c0d000648802c080130d136ba0801e08019a90080bc80040815e9f0005c4806e0f9b80000a08d4ec006e08003130cf290804c082a3b50003a8802c080083f016fa08010395e80003808f9fc70000108060043c1000400800aab2c8f5083e675a0ac001c0802cad00bb44804e2a933000f00840f6900009082f40914e21000048813208007550074048008080e0030001648022080298f0a48b08026d4ebbc007c9bc3ac003805a014001808006a3018464801808000a71c0694805402ba9c0024080eb010004cc805208030010062e880e0,
  0x800e21028b3c801e08391c10004f8801e080041b221bbc803c0808851002574806239d8700018080003558f4c08082089885100009c805a025d58006c156e70000808003c701a860800a16bf0c005051b864001811ea0c0064081cac300110480c20715f00028080056504f3e0809c08071db003828800808041650004488166080008b04877481561165e000a242b3ac001a0abe780034d1280000201380400036022b4c000a08046790105c080fe11ff3c00100800a9f0faca48020080011b03a8f4808a0226700072a2fa3401780a8709300000c82a80800f7f04a084804808001fd00a58c80b408adeff00006480120800aed0b64d0804608001cf00a854807a23b090000a08011f500369c801844229c00b40902805000054800e080059500440880b808000b5085c68800c080501b00054080266c4f34003c080043f00d2c4801008009fd4c5474800c2785bc0026,
  0x28cf5400363a7fe0001603bd6c003e0800cbb0d84a8800a5d435c00060801b4f000e2880240800fa30fe0d0804208010e70cbe44806c080529701919480360815fd70001c8808a5db754011a7e3c00016e080006d08ce5c8162080011b00dce080120804717000834802c0800f310016c480460278880038478cb8023808149a500013880061beab4003209deabf000008801c080089b01ebd0815606167400aa237830004634983c001413066c01800826a5f0001b4803c099014002a087f22b00005080841c3a98009c080028d09553082d62d910400a608add17000078801408010f30153b0804608001d32a1d7c800c27eacc002a026ec800123726b4006045d4c400562d7538003a0800af304f4f4800808093e50002bc8438080052f61b82c803408003a902553c801e0b049000124c6d640036707640004208010f120286c800c,
  0x3b7e4005a08002e70dcd1080440800c83015838801c8280f0000208003df051bbc804601ad6000080d8dd002c2080718300060c809208002dd00f028811839028803a4080130714837080e80b2560001806327000140cf308001601b33c00e4080024b161fc4800604eb28008c0a2b851000010801c099e2710000188044080028701a4508078081814300104080480648b00042035024001601ba80002c0802beb009ec88022080dcd3001d64805a0f2f70001e08018c10122c481f408002f9004c9481e60801c8b0082c0803c0800971106d188024acdc8003b446f47800160938dc003c07d1cc000c50aa44006c55d8a400140800cb5219a1c8022082035d000a088024080079fc18f90800e081ea3900056c8010085055d00003c802601d5480114080903b000860801e0802d890057d4807601d7a80078080a283002bf8801e080095f4021748020,
  0x676ae0002e2af00c001a032d7000de080044905effc805808011810932c48030039f3c00a20800c910012c0818e1de4fc008409a0819000014805201c428003e1cb2ec005e080a9930009c0825e07a94c04a608001910097a880b4080c28f0008f0804c08cdb19000078801408051a700073080362fc6a4000a030210000814a38000060802f570a9384804003246c0032081e5b7000a30803c71411800467f41b40032025a78000a08014b700eae4805c08017f30035b4804c0238d40014080310303c71c8030753dcc005e58788000de1be4240030081994500018c806e08007613800c8806c0804ffd0064f082c801cda000f008001997082408146040a840142055f5002ca0800d1300225c800e080364d00ad80800c080007f0800095021f990084082de75000860800c080a2f70027b8807208b361700002c8028080296f01026c80140805ba300179c8004,
  0x801feb01016c80de2055b802dc0801e6d01550084e008006bb00dcc0801c082dabb0005288020080032b03e168800a0799d4004421cd0c00b808021e50b7d748006080060d04b870801e080001308001611f16ad00360800a751873c880060801ec7007224802a081d755000588801e0800c77434034803202ccd8001008000970b77f880240801ad50affe0804a08005ab0d3394809c08016d3008aec8096acb088001c02ee3000bc0629a8001c08001390761408018080444b001b90809e08005f30053fc800a08005d1056f40800cd417980030080043f72a4e8804801b1380008024928006408000c136bfa0804e08001a30730ec80b6acf738033c08145390016608546080281f00061c80429c3d90001c0800097027558800608468d300008480420802875001de8801818abd80024080667d0012f0801808007450716a0800208038d500436c801608fc3b30000308002080a2d1001bac800a06436800aa6584140072,
  0x1088b400420800a9700ccb0800a080009508000df4a8b85004a080122301d788806ad7247c00440805bfd00734c807208090df0006988042080303b0502dc822008001df6b26bc803208080bd0013c0804c2a973800b407a7c0002c0804771000f68801008000df080038b016ae9003c0e1c9000060456cc0080081161700427480644dac0c001a08000ad07a5d8800c06d5100004080017f1cdcb8803808000e308001191af24900d20585ac03fc08023ad01b18480de0e98600058569eb000260800511048bec832455808c0046079470001e08b674001e082f35d000138803c08003374b9720809679dbec00b60800a81070ad8800a0803d3700423c805608e328003a137cf400246028440054058734000c080b5990018248012230a1800020810439001c8480520d06800024080062b0049f880140809271007790800408002570396a8808cb8cbb0002a082bd1700028c8114,
  0x802a6d0abed080320408ac001208022850028e8802a2e15840076080d5b50003a886566710b4009608005995bd8908222080169305d23c801201c38800340808ef7001a40800c08041ef015cd880020803833072584800a9689700026032ad40034d2f60c0024080062f00ce048020c2de44000cb428ac00600a6e14002a3e9408000a08007eb233f0480240802e1900dc2c807e4c09b00006080a9eb001734803e2997b800d8081ee53000158807e08004698a973c80be08000ad18cc6082160809f890017f48114081802b00014480300b64e4004406d8bc00467936c8005a0fbe8c05ac08024dd1199348008605cd400300800ad90a37e4806a0801a4d015258800e5782cc00240800a2152ea0c8018100003b498de480060867f85000158800601e7940064081e8cb0001a480120801475001ad0800202e00400460829341000960802008008e907bce08066,
  0x802cef01048880660577ec001e27ff60006c0638e80168090cf4900001881d008008696311a88184278a30004808027550028808002252094004608005810adfd0806e080055100511c803c0801acf11d40c82a407a79c01563196c800bc08016cf053b1080300a191df000010800a56c2a400240800d0102ca5480382c3594003c637144002a080e90f00528880a2080066500baac8024080acbd0001f480129ea998009a080025f0181bc812e08005bfbb691880c490aa100078080044f63a380803008001f70214208024023e08004401baf0002e08004b1009fcc80d2080b0fb0003f0815e07819c01060800595a5e35883c808107ab0006f88024045070002207800c00200b974400160d1a0000120805fd500a8fc8026082d3490006b08016080279b000924800808013d900e26c80de5b4758005e080c38500327c803c10ee1c0030080283f001d64802a,
  0x80066509e8d0800a080048100d254804412a304002892b92c00d20d07a0001e2000005da12ac80021944e0007008000a73e8200809c080028d123c488080d660d800a0080c75700238881640800e27008440801e02278c0184085be610000548416080015108001c101d93100ac0bfbf80096080067905f49c800808b1fa100005c807c59baf40048080064d0131048006080095f0029b880083063680048081fe3d0016588004dc188000920a1269300001480040801867000ef480a4033fbc003604c2e0000c2a69e800221e035400020801d87184340809a060ccc0114080326b0014648044080c24b005dbc802a08000290800397181349001e082504f0000dc80c608003130f01c0809a0e14bc0044080098909c52c8346080269b099c48803c10a580011008014e70191e0800a025cec006808011392d3a64800419c8540074080690b0072048042080b1d3000488804e080406d0106348082,
  0x31fc780010505e4800486c982800b40800e7d0010e08026081309f0000c4804c080363b0060fc800e0295a0005e08accc001e08002772bdc5880443eeea0001e100003597ce44800a08063eb0013b080a8024c00000c0979c8005c08002a14fcf3080528dfda400260805e6902b6c0802e116244021c2d125400fc0800c2f00e9348012080041b085ad080480800a7502850080c00800137015a808062080033701a48c800a0800161080025701e7f9001e07f47c00140800e1d001234804e0b0a580040080010f080012501df29005014c72800a2080b6db0008e480d203bae001d208023c9000834807a08db68025e09125c001e3531b0000404b9a80026084315f00006482100800ae701186c81b00800a6300454c807808d0285000014804608000490c15c080180833a57000150803008006a3021c9080420800985002f04802a080038b005e38802a8948ac002a0802d4304f8908080,
  0xd9c42402160cafa000d22205ac01387ca63c00b808331f100009c800809bcd4001c13d36400122342d000185af300000c080074b064e7880240800053068a60801e5809bc003227ec00002208017b30052d482d80806073005b0c800c0808fc900052c8018082556b0000c4800a6458d000f00ab4b001ec0499f801400801afb052be8821a01a46c00068cecf8002608003130800565009f35002e0936f000aa0804f8500031c805a080058f035428811e080281f017f1c8014080574d000b148042026f200022080470f00081c807e01f0e000d405c70800060802a9d00101c800409e66f500000c80380259fc0018082141900088c805808005d50103748002080033700c13080f0037150029a2ab1f400c00823917000a3c800a080068530676880660800e2f06bed480d80803be304755c80660802cff0259e0840a08013d506752c806c080011b2dba14801e,
  0x898b8000606e20400940712bc009c0800a75aab94480420c8ce8003c04cc8000060807c8b001284800c119814001e0befe0008a08053ef002364801e080017f0159f0801408018e5004cb880a208001b101481c80280804a570141b480801cad7c00360803ec300e6f880dc50de1005ee08005811586ac81500801ca30010d4801408185870001848066080629f005c80804604707c000208000df0292d0801c0801d7110006880d201ae8c008c3291dc001e0800061516bc0805e36392400540804aed00c984804a0801ab90015588052084ae0d0001bc805608021af032de8805836ebc80048273dc8002c5a22a0009006a9c0001e0674ec004008008dd76aacc807438b6f400ae0800a492017c0803a0800ab54cb95480e6080035b144880800c209d28004208036d100e20c801e061e0800d81d6a38015a08000c5024504821e26ebc800de,
  0x39c00c000c0fb34c00260800649007420807008024170864c08002080d31500032c801208080db000a28800a07cfec00660fdc98002a08012230057fc804e08004693cae4880660e90940008080474b0041fc8154080020b016164805a080095f0350d080de444294038098132c005401d6e4004c080395b03b1b48014bf500400640800c9d2e6d6480aa08000e5080023b0381d100ae080015d00ca4c80a807e1cc00d2080a3e70009808024c85a080024080112d2b141080100bed7001740806ceb00037880480801e070053b88006053a84004e0800f6b151410801a080a6bb00743c800a080043f00aab880240800223007620800e0800a8500430c806c08001cf0bd49c815a0800e8f00d4e88656096e5b1000014801e080ac1500019080120802fd10010fc80221c93f800380805e31005698807c08005150063c080123b2824000e085913500008080283a89300054201858001a08000e914ecdc8036,
  0x926b28023207e83400e6af277800120fcfec006a01ef900002027ac400120800af1004ce8800a0838a4004a080008b080028107f001001c080013304b078805a0804d3303d2fc80fe083bfed000418833c080020b1e75a08120080085101856082280800493003d70802808001850228c0803e085a6f500004c804086f94c002a06b850000c101718002608069d3002774801e01b35000220800cfb7d282480060800b8d006180800c0a3248001e0a0854001a034d18000408005e73121b0804427d918008210d8bc0018080eac50001bc802c36a5d4011a40fc18053a08a35c014495875c00240807fcd00446c80280804789007bcc801e03ade800f6399264001a07a5a8001c05838000aa08004a308006fb006b15003c080b83900868480340804a87017e44800c4978bc000c0804a8f0007a480920801f49007828803409e0100006,
  0x80322904c83c809cd42ddc0020cdf67c005807950c01283655cc01e00805453032194832a080018d0800223090cc900ee0806779005ed4800c202ecc004408064c100886c801e5ba83000e80814fab0000c0806008006b9005280805c0800dd50f6cf88028080028700f468806c080e6ad0005a080201939a00064062da8008a082af430003848002080c13700778080240802cdb06a5988036085c9ff0000748024bf8abc00460bb0c8000c0804831002b20803008401f30001808032080a231007bdc805e0802bf90094e0806e04141401ae22b648025a08000f10ee83481e6080266504e098800a6c46d4000c091c1bf0000248050098dbc00300803e0500268480b2080009d034ae881740800fd9005370810408000f1028bb880a8577568000c0790400016080044508008330044dd0038080191507823c80e808c15b900003c80180ac7dc00120805dad008a00800862575000a03880b0005c,
  0xea2400072080130d00270c800608047990011d0802a5e4b44003208001070102c8800650af7c0078080946300219480b40802507042604817208005173b89b083a408698c300002882dc0801933000f70800c0800259bf88288028080e417000138808a08118210000e480121054500048086ad05000060806c0a10b800028420fc002a024110003a120e340042559818003c08000a308280080aa1e75dc00160803481000780803201c80400046e9f94005a08021c70010208044b957180030080003b0c4798808a376b7c008466b084035a088a96100003882e602bfd40002083a9c9000248806c08009a92003008136080045d043c7480661350a8004808022e100850880322c6464004208073810064f0806c0800161349808801808165bf0021f8800a3fc89400020808c9f000a10801e093835300003480100804261013344804808031ff00096c801208000df77a4208066,
  0x801e0103d33880201e0158002e05f75400840549fc001e0800f2500313880120801349270d7480420800fad013da0803c08aa2150000d8800e0807225002aec8036cccf200016080032b035a3c80180801813002b4480060aefa8006208002dd03b944802408729c000a08002e302eae8805c12c320008e139b84024e02024800524fd7fc005a21d050007802ade0006206d054008e3557400068080f91d000a30800408006c5006b2880c00800a8500ac388014087651f00004080b80801279007a1083f60619bc007a4052f000360801b2f0159bc803608007512901888006080006b080008310ae9d007c08003b90815ac804808003730446ac806e080015b08001671dfc49002e08017d502943c82c00599740102080425b003488801208001bb01a3248022082ef0700072080320800e1d785f748024082271700008c805a08000b308003a906c2010028080032b6481b08032024a54000408013c30075548042,
  0x805efd000c0c805a08000433dbba080480800a9f010d1080800ba4900114080003b03db9880aea3fd6c001e08007cd006b50800408b788003c0801541001e30803e0ae97c00940c7ee4001a08002870995c8803c08652f3000040820808006410049b086ae08001c1605f1c805c08000f10406dc8022085d6ef000048804a1ad5fc0016082db1b00061880260801db709a6ac8022551f28003e080267b024e448012a843a8001e07c8dc00646f9a5c002a3c10500032080329f006c64802e0800089c994b0802cbb83c8001811c87800400802d0701903880120800047032c1c8036179bc8002c05e3a00048080cbd5000910801608039fb06393c80260805ea50005c8830c08034af01504084b00801d410f87a081f2080273704da5c800486730c0012080152902a3f080180800ae51d69a080063da8ec00201e72ac003408270c100060c8036080002906078080060800a750242048006,
  0xac148c00424a6288004e08cc3d900001c82e2183e1800ee0961fd50000248020080041b142c24800c293c8400b426f4d4004c0832e910000cc8024080139f0f588c806c14e044000608003370a9ff8803e080102505710c80a271a4d8014206e70c011c08012530b4a4c820e28bf30004e1531d400020fb4d0000607c5ec000411253c001a0801733001b58803408035090028e0803c080023b0800305006469009e08035b700c3dc800c129a64002a08029a7000f808004038448011c5ccb400136d9547401ac08947c001677dcf000380806a910009a0800670df54002e05aca8005a082d4f900021c815e70208800549cf46000be080a4f300b514817a08011d100f99083a20800e570318cc800802d60400180204bc00060800d3f203320801e080048b33447480580db42c00960809a7f002fe8802a081a6810008348030,
  0xd2cec004601be10000601bef400440813b890005ec81260800db700d0f082b808003b30048208046080006d04215c80060339d8002408002c508a4808014080074f5bc77880520801d530c5e74801a03c9800070080004708000e5223261000e16fffc00720804dcf000860800c2f32a8000a084459f0000b48090084f6d50000fc804a080010f2845c080280814f21002cd0801802e140007e9edeac000c08042910022ec80300802a2f00126c8024cbce8c001291986000a8196770008a10c56c01560800bcf1d5830803634f5840036080029500c6d88002a2ddd4004e8538e8005401d350000a08136790003248138080597b007e6c8396080071f53b9808026285f64001c03912c00365a15300008080052f58d180802a14ea8c008208127bb0002b880f61b519c005408071ef00531c80b6082aa6f0001788006080006521c3ac801c080103f004824808c,
  0x801a2111c13c8054087246300006c800e243d10005e022b9c0038a8bbc40022125c40004495b07800280800fa74fc9c880301727b8008c08043f9015ad080c0080286703b83080ea1f2dc400220cc198000237c81400300804c7f000dc4816e0857331000038805e08012af00224480e605507003b81a2b600002135db400520800de76490f880380807ded00066880340804fa50026a08092087037f00005c828e080009742b1e0800c0c46780004154bc0004204c134004e0827b51000120801a081a66b000194802208073030002288096021dec0014081494b00064c800c4ed9c4001008038c5006f5480e008007eb030fc481500826491000d8480043e57dc00420814a4f001590800c237948000634037400360801c8b0f5ee08006080337f011b7480243547d400500e3264005e0800a9901fa7080602228d00068080122b0061a08312,
  0x800b110912a0800408069d30003d880507f6208001858445800160805411035c1c8006080a6df004fb0808a2ec98c004205bbd800080b740f9000008805a0803daf00b7f4804c69b82c000c8aef1c00c208028d901abc0807c0802849000798802a1dff4c002c24f42400360490d000e214d09c01340818f6b000574853e289b480006035f34000ca5d52400020351e000780802e1f06e530803a026c9400063685b0001859d840009e1586b400360b68a8018c080b6ef000280805408c33801620582a4002e080013908002a5079099001801c4b800020802eb104130c804882cd0c0012080b3f900217080460800805006504801e083eeb5000078805a080e8690071ac817c04d8dc004608071fb00e5b0859a32ce440026097528b00001080280800035080004914c10100060f789c005408001eb080068500ed55002608033250316008046,
  0x800527009308802236f7d40008081466b00010c8028cfde6c006037bd2c001a08002e7522e30803c36afb8006c0800eb104fe80801008013ed0031e0804a0705d4001e838550001c0bd588004a3d8f8c005a34b49001200964c65000010819202ffa40178279a5c02120dd88803880b2878005408001b1032e208020065fe0001e0804c0f0224d480580987cc005a0fbd0000060829ec10003cc8006080026b3a56d880189e6dd8006c175c20001a0800c110416d48060020ec4003cc7f60c005808000bf053e2c8030080744100461480120800b2301e6c0806e0311a4008233a920006e08013df00707c800c0801a870030ac806c080030185a27c80060800269078c8880cc0a546bf00001080ac0523c801f408033730009b083420804b0b008c2c81f2297b78001e07155400642eb3fc00f008933c50000248002,
  0x80c06d00031c816008006853f57fc81aa0802fe70004b0824c088b967000048821208084f701201c80de039e68001e329254001808148c30000ec804608005f3a4a0008006080005903b04c803203ed5000640800067080014b04a089001e53433c000e0826fd500017080940801aad001a288062092bed5000014807608299ad0000d8800e082987f00010c805808601d300003c80140800b511f276480460800139ba9258801208064030004d4800e0800a1f0016d880e8128ad8004a0801231001f9c800c0c583c001e080025908006df006d6100a808044ab01b0b080360388e4001608035c301c8a8804407bdf0001c08176270014288026080ae4d000bec80ac3ec3940014080022322270c823408005ab004dfc84a2080287500c30080261afbb40034080009708000c104a40d013e080006708001d304557101b808019a30065208010081a08d000840801208033790022a48030080008308001bb05ca6d0002173cd8000c102560008a0ee2bc0010081e9110005048002,
  0x83677f00048c80203c5dec0010080076d3eda14803c080010dcbf034806608002651431c080f808090c500feb086c0099b7b5000010808e7cf344000e02381800dc06ba600012083635b0002f4801410099400280fe76c003e179488007808009f505d9288030267958006c08013eb00212080220821b090003cc8086081f2cb0010f0802e080094f9814748006a6b19800aa08027c500c65c802208057770009f08014c48dd8003a080085f0070ec801e08000e3c0f978804e8172fc003c0804b31031fec836608020ef06547881340802417009a90813009f75000de08018f5091bfc809e0804cfd01307880f0a778c800ee0e9cdc00260800fd9229c30800408002a100691880d805806800380d7d38009c080006d0217f0801208005f302c5b480060800277026bc0807605e3d4000c06c774000e080018507eee080482537300016110c0401e20803cb50034a0804e,
  0x636408003e0765bc018a0806845001a58846ebd2724000c02e9ec0074089134005402087c001207e440001e0802e9d00082c80586c852c005c08017b3004b4c817a043d78001c0ca050005008005ad004bd0807064d070009603ed3c00180c9084006e0800d55001958806408014a100f45080560800d8b117c2c801e12ba38008a0800119c065a4800a0829fe10006608038035870003001cdf0001c17f3b805960b73f400180800e2102c4a4808847e44c001808112eb00276c801803b91c002c088076d00004c80100a6ee4003823c03c000408926930000e480840552e40012080055d09ec708038080010108001990bf001005801aa3000c608e028500003c807208051350007e0800e080e17f00086c8006080045d1d663880240800449515f908046080156500189c8012080012508008ef00d14100601f7d0000180800a1f003f308036,
  0x8000c71e8ca080780844c330000f0800c034b7801282ab3a8029e08004c708005bf008dfd001a080467f0258088010080063d04012880901c31280050bdf5980082083101b0000e4801a0f46000526080f7f10002048024039cfc002663976000160800ac104b4a480060806f65009ee8804e036d2c00a45f1c1400060802221002ca880161a65bc009608000671816e08032090bd31000014801e185b00013e0800acf1a466481b48025cc001401f3340006d5ffe8001808002bd080033b00e7f900a003aff8000801d798002e29201400180342cc0098027fa40004080275301877480d2080015d080073700fc0100ba536f040056080c2930006e080280c70b0004408416390000f8803c080313900089080045c3d1800c601eec4002c9c8e9c00047552a400de0800e3b00366080c0080833f009de0801e08013af0016a48048099ccc004e,
  0x245cc0012080430f006080804008003cb1d1c00803c08044db014238803e0802fe7001384800a081b07700037880182a6cd80024080098f00be8080362e038c006020411400565a8908001608013ed002e8c80560800a13667570802a08000e3035c3c806c554ee40004080d81100078c8012049818003e08f7a4100004c807008009d900b3948038222acc037204203800f632266401bc08e2bbb00001c82e2080010d195460801c0cbf5800247a9a6000600800167014fa080206be2a0002e0cbe2c003833cf740010085c7f500003c800e01c5f8003c0800137080015d023921000a080b947000324808608002a1080035f01b38100240e98e8002808059d1000c18801e0800b3f29291480364cb540000c0836b71000258803c042db0001e0800d0f008124800840dd7400227c086000660802fdb0543fc80140805dc10011ec803a108048000608009054369a48066,
  0x2da04013cb7ec4c01220a816000ac08003d712dd5880f2034f8400ee042c180030080108500f2588050202cb800940800119791be0802a080298f01a8ec801408011c546481c80be0800095080037103a7290030049698002023a578003a01afac002c08006bb06363480286396b400141700e4004208005fb57c440825008000250800509156c61005a08001cf63531c800e0800e3500e5f0821003e090015c0800469050a2880be029b44002a080017f080052f02317900060a0aac000c0804f07004d948008080484701b5148004080667d0014ac809c0ea5f4002a080031d17c0a080020804d5103b12c80528b435800c601cc7400981a23dc00c604c2b00084194e280006309c740070081708d00014480560802ba502b6f0802202da2c009c096611d00000c842808007bb0ce0d4836610db48004c080dde9000120800c0800ddb004e48802a080d5650005348008,
  0x811501000844813e08002dd111ae88028106b48000e4b96bc001c2b563c009608052eb006528802068f318001008016f7014e38803c080162501e1e0800e0801afb0a213c805e3d9ab80002080e327004b6480760802ce10371888018089d1800b408002ef005b80830866cd9004f60800fef0011f4800c080195109b2bc801e108ab00078c6d2c0001408007d31c36a88004047df000140800fad111f58802e02c0c40090060f2400380805e9f0013c480160802cef019a70802a080222100089480380801e2b00f08c801e080074573e5b08028655680000c650e98009804dd58002e080033b00d32c800209e49800780800c772a36e88076083bccb00021c800e399460004c08001d315493880840805125007ec0806209d814007293afe80078035948005450000028ac2b4c064080ce930013f880e01ca1e800660819c9300020c80f605e9c00252,
  0x997ef4006a08028510016e083fe2a7a2400160800b1b547f08807e7f080c00cc081da190000fc8030084330100003c800c13e5f4003808024a103698c8048080023301912c8036083afbd000080806a080205f01a2d4800e0a588dd0000108072535e740010080d19900750c8032ab0c2800100371b800680bc1680120023128046008000c103d398815e6ebc4c0048066a0c002e0800293009ab0805421b8c800f008000adbea238813e0402e400381e49dc00400e90040020084d203000214800608001f7030250800c037748006a903dbc000667651800185cce380050080023301f89880640801cb70294c080a208051cb00030c8008054bec0286080004909eb2080aa45d75c0144a05e5c0394092f81500000c8032041ba8001808020c50f15c8804058e70800021477940022080016700d800807a080127d0013248084,
  0x83bf3b0001a480020804de1003358805885f72801ce08043cf0081e480a80483b4000808085a900ac7c80282a9fe4000e080601101a440804c041d7800920480d4006a08001c903c0f0805c66d31800beae078c00a808001e70d302c802004267c00100800a1304c9d4800617574000320730cc00360654b00018080041b4bafc0806008003370cb6808016275844000e08023c5000bf8804c02652003c2085c940012059ee8001c080015100f0c0801408e1a800180860b4b0000e8800601aec400e8080027704194c81b81a6c24025c0801b3102d42c8090080008b0375548048db6c6c0020080883d000ecc809c270adc0024c1c99400405913b4000208000a30ae5b0800c0801d750028e880ba0800bdd00bbc4800a547a10002a0a916400a4080271700656c804603be68003208016e118b86c801008011ab075e048098,
  0x8024d705424c801408008ef017fb4805e08005c907756880d4cb1a1001680808ba90004608156085094000a27ed60005c37761800400801c19005da8801e082b9b500054c81941b42a4006a080585d008550802016a3500004080267b000b8880b4081f3cf0006c0801808001330d3110801a231704006008012790a27c4802a0806d4f000d28800a021f3c002408012b501cdac80420800cf7002bc8823425a70002be34dba4004e081254b000a08800e18c2ec008408eb51f00002c801c08007c3011574804204705800e00800d1f010b688154081f6b500012080440800287030e08800a1000029519dd4800e3f4ca800ea080009519a42c81da0377600042095fcc00360941e09000010801c03f7c800cc0802c0f030060801a089a1c006c08066c50008a483701793940024080317f08195480240800059080006508bc2d009611e3380048080016f3f43f880b6209ddc0010,
  0x38bf800c608006ad27d80c80202e3204006609910dd000010804e080067983011c80300801bbf000cc4803c5b6dbc04ec0803e7700045480c03f203c002a171d10002408023830008f88006080079f0658cc805e0800871095040800e080a4e100058480fa0816e83000e7080300dc9b0004e082c8070000548074080f2bd001afc8010093666900003c80181798d400360800137080018d08e7d1001a08014b1000d6480e20808e8d0009d880300c38b801be02c804017a107df8004c0800481009b70807238c7fc00b608002cf018fa08010080001f080002f32c1c101c20cc2040062082076b00150881080256b801ae0b05ec013e0801051028d70800803e200001e0800137172ff4809001a97400240b6dac000a05a738001e5ce7c40036080ac5b009a20801e1867ec00380bd5a400ca08100010032a082a2ba6a0400b4080aa15000a24801008043a9052c7480cc,
  0x801145002bc08004082254300112880600800a990e53f880500800925002288800c038ec000460805fb30157bc80d8098d4c900000c810a026050047253328c017a08000ad26df188026082c28700014c800c099d7c0034ac539c00209ae9f4003a74e548000c0367800038080006703719080a82a1dc000100b62e00012080032916fa34806e0800d03001ba0800a173bec0192080993d0068e8804e657b04000202d5a800ba080a529006194802a0841dad000200800604259c0036c0f6c8001c080002508001f30feb5100c80800295009ec080720512a400a00a08ec500000c8072c0a5d8018c08002810433e0838a0801fe708b59c812c08024cb0019148014080094d0053fc803a123408004a080139301f0948070932064007808601c000e0800175075488802404dbf0001c0808461009978806e1f50d400100941040096535fb00174,
  0x800469679470806e296174002e0801da5004128808a08007f704089c800e0801ddb0008f8800a0c80f40002043ed0001c6806b8001a0801223001564804008ee0c90000248002aa7aa0000a05994c00360800b115fe7a08020081683b0000a080369a028c00d208010af0650f0815cbd2b18001064e8b8003c0801d75000c0080065973cc0044799304007008018d12017bc801208002f900b328800c080263f0dfbf080242424a8005a0800665002364803e8aee2800100852979000318803206577400280258e40006080001308006fb13fd890032081360700084480be08006ad089ce8803803158800ea0801af31d54bc8256054ac80276a754c401dc74a1dc00460529c8026c256960000c0a214800220803857002dcc8032080a8c70006208010080059f1f98c080363e16b400ce083e2190005c8802a6cc2cc0010025be40002,
  0x472e480084080004313c0e0802608029c3003e9c802811cc9400240801ebb002244801e529080001a03fb24001c0979ec006e0ec13801ce022984004e08000250800049153a01047408071db000b4880160886bc00180845a9f0000fc805a0819583001bd88012099e46f000024805a0860d0007e14e3d40002080047f014e108034080315d0083e8801e080b5870002c4800c4f404c009e075a88003a08003e50366b4800810f6f4005e080015b0e4498801208007eb009894802a08045a3000a808096083d68d00008480840801edd007a348170080831b00220c8066177b200006080348100e70480040801ad5002754804e59cf100044089b480016116d9c0014080025900f1b480280802d610340d4804849c32c004e09a3c80096080f8ef002304801208002870117d88030080307d001578800ecd2c440066d18700002e0807a6500c51c8332080bd6b0013c08358,
  0x4af0c00a091bd8c032c03d024010219a1800372d94f9c00060801127007c10803a2de58c0018080ff85001a948038080811d000bec80360802d4308c950800608008db001c948042080a0fd000380800a0800371009c9c805ace9ec800180811d3100031880240801993004140810225b594004e5e9b6000127a6f64000608001e71bc570801e080055709633c8036080076d00f3a88050a85c380064080bc8f001ce0801a080094300226c80e2080ba2b00034880b63bdcdc00ca080067f004ba8801434f3c0002e0801acf199bb480320801b251ba580807008031f700c7e080c00e63a000ae8e93140162080084100840080f60800a1f03fe64801403094c001608002f932064080801c2c4002e8080156500547080de3a3bc400360c3338000a023f04000e1faaf80016080035b21b9f48014080010f06404c8082080222b001bc08074085c8310001188058,
  0x80fdb7005d9881ba0805713017574801e092e0800440801537019af0810c080002f1038188006c98c1c03b0080179f0428e483841bbf6c000a01b8100038b5b02000f408035d50022988038080254b0b4ea8807c06e49000020800c914167d4801608010030ca7a0804808008c30c4f50803055b3300024048f780084080285b004ce08084cfae78004e08004e100d0d4802a08092bf00af08809e08009053d5284801804813c004e06d52000760500dc00140802ba500e72c81541814c402fc0805e8b000f448058097bcc03bc16357c00180bb25c000608000ef08002e701e719003c08002f501bf50800a1e708c000c2c568c000c485e8c00084eb72c005a080095f00c2d8801c297bd0001ec08f04000e2d72e800520214ec00780b27c4000e080a10500abf881d8327dc800260807e670001e4801608003df015ea08002,
  0x814bf3001bac801040334400660cbe080170080178d0030688174054dd00300080059503f83080ac08019971216c8800e0809271001664829a0d0b3800708d2c58000602118c00660800ce51cc5f08020969e300052082916500027c80080807de90001c480120800c7391601880040824c3d0003f0800e080161b010f948006080ec4d0004b880fa0804eaf004554802401cf5c004a0806f7d0002c8801c0e8e6000260800829002e0480760548e8007808066e3002ef8802c02426000281636b0000c08056330103c88252081333d001674839e974158004c08019a30b4b40802a0801a3506873c802606662000a0134ca00008096053b000010800c08018b9018628805a080050b004eac80181036540090136574005e08001b77841e880660800e87132954800e436e10002e6ea95400260828007000a88802a0801f0101384c8012080025902b810809c0c94880048,
  0x3550800320adb54002e1d8308001408013ff0b2540806ab42d3c001e080016f8fd270800c0281e8001a08087a100b1d4800409ff00f00000c807a08001851bac78801e67153400280800e7d00b4fc80320807163000248802e080170904e084803e0806c310057a0803008007510b89c0812c2fb048005e1f1b44001211cd78000c82851000321e727c00940556bc003003ec4c06f8080037104e9c48096085a00d000128802e9a04ac004e6fa2f0002a08008050b12c480260802b5500d31080340d3518003201a0540018cf9334008a08001a3145040801c0800bc347ba5880780803b1b03be98802c08155b9001dc0802202ac8400600803df3023f94805a5de1a8000e8a6644003c0a0a6c006408007130046d4802c12999400300daf5c005e080144d030e28804e22113c00440803ba70028b48036080078d0a92e88012,
  0x3dd00005208008f90122dc800201ac68001c080006708000c706432100307d55c00110080010f04dc60818408002a10b6538814c058c00016c080010f08009ad00dc3900244ac5e0001e4aa3e40014415d84009608014210138d08018080628d000860806a081e52700030c800295ad78005282c164007e081eea700016880720e532c0044134474001e0806341006b00805a04e4f4015420967c0050080074b03970c801e0a961801aa080074507519c801608005a7a75b48803603eb44001a080018d052fa8802255cdc40050080421900059c843e08020a100660880040808d5f00024080068ef134003c57ee14004e0800bf545bca0802c08015490323d8803c0998f000308cef1000040800287abaed88042059c0400081d5964000ac23c40006008026270439808038080011b2dd7f0804608000d3080034701da25003e05b25805640c6bc0004c,
  0x81a9400180802e190005d48022080f48500027080bc0809aeb006338801e02821c000a0800b650017e8806c083cd00006a0c164001a2578d000fa080076d001f2c80900826a350000848062c9c48800fc080004708001cd0ceec10064064f68000608011c5034ddc80080803d7500d99c802e080043f91200083b06147a00018b3ced000fc1a1458007c08011d702fb8081880818707000b908012c24fa4008220431800726181ec00a80ae894002002d52c003c430d6c0124080b7c100168c820c08045610037fc8016062430001408003a9008278800a3ad34c00123081f0007e08079f700042c80060800e710052f8800289ccec0064080092f007284810a6e1ef80150080015b05ad2881983c3d2802620800277c029c4807a080085d053800807e08083d700391c80280aeeac002a080135d012ea0804e156e0400480fe1cc001a,
  0x80c4990027a48028855dbc000e084e88f0003b88042c5744c006c036724015c0a922c000a080010d0396c080c21b36bc012a080033b006228802a674e7400ec080234508f96c802202d2e800320f7744000a080139d003d808030080178d002fa0807e01b63c003213a14000460e9e7400aa22ec2001600389a003680829a3d0006b0800a080079f003234802008bd5d1000034805a4900580012080253100f55480820800655008a6080300d85400126126cb40090082d63d0002f481380800a3d007a1c8014080016700cddc801e080016100b680801c082b8b9000108802a859b84002c0812d0d000bec801204f5e800060b2d8c0078080dac9007f0c801e084630f000040804c5c2ab8008c080682d000e5080d6080003d080044904494d05d808220450001dc802208037f7000990805c0800139084d28800408001c1110070802607a57c0030080a0db00d6c48090,
  0x804ee900069080300802f27085ef0801401b478006408010f1003f0083ae08008bd0021fc800808000ad08000b30c8ef50046091a8800de080059301b774801808b3c710000848176080014b0398908066080016f08001c10b1db500186c8b5400827d2590004204a394004a080346300186880067c441c005408328a500005c811808004a30373bc80441ca7c402aa093db09000018801a4a0b64005205e68000321cfed400a216718801c81eef3801440800185080022d0c4c410022600f0c000e0806751007e20804629a4ec002a6c858000902047e000141fdc080046209814003808009fd1cd5ac802e08009eb005fa0800c0802e9d0ac8a8804208e5840042089ac000183f9570005005be10001649c3d402b208158ed000d2080aa029914007c02a1a40170085f0400be080754d000768803e03b71c00640853cd50001148050,
  0x8036d101c7648012021ba0005c0802d07000578805a0800b7b06f3c4804603b62800269185cc046c08245b10001a48144097788300000c815eae428000280800265219e10801401bc6800040804f250351008020080392f03ee40802808011a7300930801208005810090e480a40803b5f0013b480100802c9f03bd248006080044506a03880d808000c1026688806e0800eb70e603c800a95f628003060ce280068063b4800100801a3503eb388050080023b059708804816ccb801484274e8014c366910002a05e3ac00660881b990000d080120800ac11698f4802e080033b026df0801a56cbcc002e08001859263a0803012cc0000fea29c74012c0801459000ddc822c1d6e8c006689d0780018d6d478004401f790002a762b44002e147c6000260214540036082ace5000148804c1291b00056082188f000a24804c08005ad1e3b4c801e,
  0x8017cb119cc8801e08c588500005c801c08ba8f50000b4805a053d90005064a7d000220800dff1a9094807808065a1002784804e08054d10224a08066080602f0058bc800608006f1288c78800808033730042c8800a17ea7c00d201a94000360804c0f002154800808038d70693ac804008020ff02129480120a6260004e080092f00d41c80120808119001f208024051228004e1716fc003808017d5001484809acda9e8064a49b3a4003a080032b00e970803c07000800aa04d29c000408e00890000248050080019103815c802e20000039c8d80c03c0f6c480122084f8890000dc80401cf86c000826d1ac002827a9bc0012080049d3f5ac0803e2d7a24002a05c290001c08002f5235158805c3b9e000022857cdc003c3c03e4004808f314f00003c800c3a28f400020800edb003c08809608ceb3700001c815a080006102bcc8804a08005cb5881248010,
  0x818d1f000b7880ac0800a9307c7a080c2080597b0009bc804c08005ad0032f4800608054fd025698804802d7c800200801d890055a8801c0805c75000750807a02cc1402201e52ec03ce08002dd1105a0800a1437cc004203e898000205cef4009a080dea1003330816e081e05b0005dc801e08006d30117d880fe08000a70e18ec80060806b0f011990801e0804625000a64800c080b1f5001f1c8028080c56f000f9c810e080097700237080989ac600006a080ecd700012c802a43a658001a7aefc4002a08004cf67d770801ed751cc0084080551b0002cc80460a4280001e080020900a65c806601a2f8006c08000ef080010f02a7e10012038c34006e0800cb5360ce08046088c5c0008080606b0003dc804c085420b0000e4807208200270001c88018360a68005a080978700080480bc20cb3c07aa01fe5800100805dc7001728802a08025130013ec80200aed540066080585d0021288030,
  0x80e68d000eac80680b4f1c007e0b4040014a0992d400040800455043f748032080100301d840800c080013902604880b2080169f0018fc82a8080148d0e0ce4806608000c7125728818a026ba400f00f54b40092080903700019080d0086eb0008c038638000a08006790065648048080143b00102c80086cd73c0042080109303256080881956900008080013d2845008064043c68000208013eb1b603480820802635052cb08018080001d08001f709ed01000608010a5012714803c081177f0007bc80120800a81007c088060080545300037880b4298a70003208390c500004c8030afaa1c001e080157f003d10801609b35c900000c807e0809103009b28808608004690b7b3c802e080044f605d60801e080006b080028d106ddd01100805c4b000b8c83a20be300009c5f1e08037cd3b990003203820c001608042530008408008373d9000a2080227500466c80240f9814000a43b030002c,
  0x805e75012f6881aa0cebc40060c23a9400160267a8000608004c70d9c2c802a1141f80104200000b24b080805a08019db004dbc80c01bf5d4001e080319900c3d080120b19f400280676ec000c02a3e400807a2c04000a08000e500fff08050068ab0001604dfac007a080043f1ada7081a88447a0001a084abf90001b4803608000a70293c0800c0812a2d0006688022080234502a6cc808a08f94c9000030800215979c002806882c0012db0528004e08027770092048276080050b08007f700483100c808020ff01b1c081420823971000b4c8366080430f0014708050080016700d3708016055d4c0080080010d08005a70185cd000c087f75900007c80822802180054080033d299ee080023be12400640880a40044414154000c085507f00008c803c08043250037dc801808004cd0f88c480180871af10001c4805a091c7800041a74e0000c0804fdb000318801e,
  0x80184d0017d0802a608fdc008a06a578016a087f73f00007484fe193b98002808029110005888026740324003a082616b0000d8807e100002b54d20c80320803e29004a78804c08000b30800241055411000c0802c59017178807ad5bd2c005809c00c00ba022fe0000608006c51d136c809605455800240800af32194e0801e080504501e474800204d060006a081895b0002ac800208390910001188066080136d057a04803408016c302336481da02c8200356a226ec002e0eb9980020080d9a500200880123c7eac00340853db900003c80200ac1ec001e01ed90008e085f5210000fc80b40800c2f00138c822a048f28002a5be49c002808002337c331480ea030e4000d2080446502301c803608001671cbe10801435844800420806949005614805e08006b914fdd880c808000830365f8801e080141b01c88c802a081c67f000848800c082169d000a10807e080443f0009f48276,
  0xac56f00024022728001a080303b0220c4801e0800c6d0141b880820fa884004808045ef001f148008080a2910029cc801c0800da3002ff4805c080d4f9000c44803608022db04ddf8802408e66a100005080463fe1fc001e080045d007968801808820fd0000d8805a31d82c001207806000a801c110002a08036110216548006088cb000240801f01002f88801269384c00a805db4c0066080c1730005e880061963bc003e08006d9024220801e14f44c008e939348009601cf7400e408224a500012c804a080058110b280838e180e6403b00800107080026b0163ad001e10422800041a3f400008082c189000370803608003d71f4d0480120916a0003a08006650138e48096c7a880002c06c448003a03d254008c080222100a09c80460905ff50000308060080011b0423308092064acc005402350c001817d9c4004e0801b7f08dab88034,
  0x8141550001fc809a2908e00090080015b0800241010141000c0802aeb0063a8806e01bdfc0042115eb8007817f04800660808095000a04802801e72c002a81a8d8003c08007cd5e9590802408012c1424de882f60804357000fac8484cbfc04007e9194e80018080020b018a98804e080eedf00063c803808004a902050480220809d61005ef8802a08000c102e71c800608018771897c8805c0264a0005208001d301d4cc8044080006705c0cc801e08016e5005998800a18080400960824db1000558802008052ff01b158801e0297a4000a9a33f800440830911000160802e08a321300005480020e470000900b7da0001805927000240802b4f002c18804207e8ec00224e2220002c08030d101232885c4081c8bb00184083c0080061f01c540801c0803ec30562c88006080113900359480140ec8ac003c1d14cc002839612c0060083e88500057c805a08029a7001cf88054,
  0x4b51600036c76164021e08001f70123688282080102b4321cc8250080062f4a0b7481ee05247800b4084bd2b0000b08004086bc63000198801a08075eb004ec4800a08009d90093008018151c50006c08006077031b880e4080115900141080140804d59003238802a0800d4f00800c801e080028d3028e8802a08024fb004d1480100801273003204806e6ea08800ca080204d000d5c8032088547d000050801e034c240004529d64003033b9dc0048080e311002ebc81dc1ae0dc04c22baa40003608357fd0000ac80280803b23002cf4801e0cc2e8002a0800aed01d9dc8050080075100f7dc824c2779cc006a08149c5000138800c4e8e50000ebbf474001e08188c300053880182bdb48007c258b700092080015b08001d302ad95002e0800f0d004ef080140800565793aa880406ba618004808007c3351858805408002a5211110801e407e440006080e129000168803208065fb0006048018,
  0x800a211c71d881a66ec56c01ae08013430b40f0800e0602cc005815cb94004803bcac0054340efc02a00fb7fc022e080102102aed080020ca4cc004e080030155f4f0802201d7fc003c20b254002016c39c001c0347ac001201d178007a14bafc009c045c8c000c9e893c000c08049d3002fec800c4b3dfc00786498140022080312100b5b0802a4b97a4003e1c9e2000600d6de001aa08007ed01c10c813e2847b002620802e8500503483020800ce57c23b881200320c800f008009ad02d848800a1b88d400180a3b51700000c80300b95a4000620725800aa4571cc0010080d7cb00024c800e01d458000c5b301000a8178fc0002208013d50032f480bc646b1c00220321c0000808003730079708030080492b00e330801c09690bb00001880023e53dc009a,
  0x667aec002a0800a6f0063a08024237d8800420800b9300241c808a08044590052c0802a0808e0100183480a80800b9b01b7f481a2080082912d8d883d208000ad08002ab054ec50074081cc790017ec807c4a5d040002101530003a0937cd1000024800c08018550054248026036c8800f42f1e1000300800a3d048f3080680a4860006003dea00012b9e7fc00d608009ad10b39080621489e4001e0c841000480e134000d81217f0003408016bd019ed88098089bcab00003880b4080a42100b39080700800713004e90811c18d5c803ae0802a1300431c80ae0807e710025c081da7bc5bc004c08006850268ec804e08005c900694880aa0acb7c0064080352d004e6c801e080889300048080443d2b38001208596350000f480280801ff3061be4805c07759c0004080238f000e1c805a105a500024080004f080006d0a3db9002a0808b0900039c801e0800cb905cda880f208d25ad00004c805e,
  0x807f6d000e1c803e167c900094080035f77fe688002080b9470005b4800a08006850031b0800c0803ea10015d880620806073006964805e43240800188241a8002c01e0b0002802154000600dd280000c08000836f7bd880720802b1300a11c80380801c7300457480d60802a6b007908803808a778007c080006705ca00807208011d100711c805608014bd0049d08004080f847000cd8801ec44ae400b4080062b002b14801e08005db10b3d88002080055d01651c80300800a3d0fa9e4801803edf4000c11e9c4001008000b308000f10afc45004e08001073a7160801e34cfa400de08007cdd8f6a8803c01aa9003480800a6700276082b408018eb00489880060c9b2400466048600036081103b00015c8014080aa59001bc4802408599ad0001fc802a281630004608002c500dee480a8024624001e080067f00457880380800a63006b188004080970d000660802c0802a89048638803a08028bd01ea148050,
  0x803cb502448c8096083f9d90003c0828a39083c013e02cc30007e080011502bd6c80ba0802c5901bbc0801c080545f01918880020800a81135d1c804008003cb01968c8042080014b054d80803c080092f172fc880300801c8d013848803208040670449cc800608005e702cfc880a0189ac800320800dd5001114802e08003130152e88054080341306c81080800800eb9000fb080d00832ff90004b082d82257c001620800a8b02d464811808000710474e4801e0806c59018f90805002b990002408000f102aba88112ba33b4013408005a7245054800a24646800080cccc800160806c2b00030c8048074a0c01a604cd50000a0807c070002c4806220aa18004e7c720c007684ab30000e16133c002e08085090047e880b00800e4b003568800608000df363ea4827004fd7402e8100003531f3c480c408022e100b9f4805a26eec0000e080e1ad00163c80460358f8003e080b03f0001548058,
  0x18532400780425ec001e1191c80010376608002c0800f0b0171708112080364f00b37c80aa0613d800fa09c54c00de1ecdc8003e08080ff001e048006080808f011920806a15b5ec00320dd618002407b020000c0222580006639104002408039b3003ca4800a08004930031e08080c56120001c080044f588b588072026d3c0222080010106018082b40a9558003411fd3000080824f550000e080529ad85c000808018c7006e5480a6161220004801bb70023408b7fdf000048808614185c000c8e3c6c00d60800ce50aa598800e03628c01003663b401020253080026526e1c004e08042550074f0802206996c003e439210001e080089b02845c80245322bc01de080023b3fb8b0825408165b30002c880761a60ac0002080046305ba08808808011fb0379388014195a00000a,
  0x3296dc0084105174019808045bb000d5c82ac0807cf7000804800e0800551014440802a1a4f1400e408004ff025f54805a080adf3000d30804605886c0002080062303e9e0803c0813e6d0013d8801e080cbd10001f48058082c6ed00015c8018a5d0a4003e127e7000221c71e4001e080026901797082dc053fe801fe080006b080018d080b7500fc0803acd00072c80380800851009fd4800a0406e0004a08000950438a4c0100827cf5000084800e0811e5700011080060815aab0001ac80180804ea10053b4802408014b702458c80226d3fc8000c09056fb000030801a0805ca70089bc80120802e9d04a0c880a60802b6909a644801408011630011ec80060804c570003e8800c08005b3026800802a0806aa3011704803c0c274c004c035c6401f2080151700b178842608000890b54648008080135d02baec801808003a9080074b0067c5000a0808e250002e88044080419300a870804808024170a3d00800c21044800065d64fc0054,
  0x80002f080016728fb910032080009708002e3024785008201f248001808007c90040f88050084a49700032880d2032dbc00060800445018c68800ad612440126080283d000cd8801e082e4270000fc801a0fa02800300800295043e9880700802b3f002d78801e07155c004e08007bb79ede080fc084af8012608000b3314f4c80740a4d1c02aa8589600050080060d007f40823a0599e401560800cc700166080061dc2ac00485736ac0024080050903898480100805b0f000354801e0282600038cff490001e08006b90044d48034028cd4009c082e1bd0000cc8050080041b00d3dc80ea0ce120003a080efdb000384802a080008304e43880ec02318002f4cf3f08003a08007dbd773fc80060800137080015b0ecb99000611a5c400066fae00000c08064f102200880060446ac002a08193e1000168809008001f3083778802408000d308003e50529e10018080235905805080302efad00012,
  0x80fcfb0000e880100f01c8001e4508c400e008200c000a1000017bac94880b0087c5f500006880ba131bcc012408002bd033f9c822808005ad002c94805a0856f8000809c7711000008804c080020919bd8080960673ec00a42139ac00e20671b801880a0348003603595400540803dc103425c803c085b6310000a480282ea1fc003e08130b700032080460dffd4002658a348005e16ad540026100001d0800043b6d501005209879b50000248002080ca9d001e8887380801faf0cdb28801208d59a700001480040866940012065718005008003df03402880b208003f50bc8a48018728574001e01e108000602c5ec005408006fb00489c80181f62fc00320d2b200010080024b009cc0805608015170206fc801c1847ac0096082c947000630801e519edc002a06a860002a0800d0300633c800c08009490838bc8006080014b08001eb01b649003c,
  0x62fb4006a080015d01be40803608009c70a0d64802c08222a7000e548018080289f0010648352141e5800240800295015d2080020800acf001bbc800a0215e80068080024b03776880ae0825b370000948010080050b0aca3480320230180076040d6403d45065fc005808001671fc41c80540803d75008064802c759f4c012408caf5b00003c8134086f83f000034802e0823d770002b880080830deb0003b8803c0801aff022940802a16eadc001e6429d0007684ca2c0056025258005408003fd00df90800a02652c003012f96c006608528c70001b08030080059f006bd080308e8ed0007808013d923040081080800c412308b080ba0800035080003d48d50d0050080079d0054bc80960800ae557103086d008003f508ea708080321590002a081d3c300034c804608035bf00063080c80804fdb0278608052082142d00009c8008026e4c001c08005a75a8f3480120ee5f000540812e230005888038,
  0x80da1d005e4880340a81e0003c0cd878011408002834f998082460805383001c448032217f9000609bd4f001a808048cd0049808170031ba000fa1091f4008a0808357001ed880020800b1b02f31480460801c2b0038b8802a08029c300084c804e080018508004a30156a9004a08b6e9900001c805a0a553000a608004cd1b678c817c646784008a080033b008be88010472ff800384c2ae800901cac08027a08000491d74a480e6080003b40a3388006025b440028080146f02c76c8006080048b62c0a0806c080b7cb0052c880240800a611b0180804a2618ec00b8081636d00087c808a083ce800c808002e75a22d880300f8df80016cd67ac00d208033730209b8807a2e84f40444073f0c000a080413b005268801204b0cc00120802a250375f0803c1330f8000208009350058c48006020b28014403d940004c956da8007a53c0b40090,
  0x812fd70033848068080098f0aed04802a94040800760efd3c002403030c0212083cb15000250809408030c7004fc880de080002508000974b2cad02c60819a1b000560801808006f700a0d0801e0b84bc003408043bd000834808a081ba07001c68802a265d0400860d8058000a32115c009e0856fff000058801c1c9cb000300808cab011bb0800e02e1cc01180a79aa300000c806e019fb80042049de4004c080020b0338ac8036080040f01740080aa080295d005bdc80220806b0f002208823008006f162f1f88192260254006008063c1000884800408044ad00609c804e01a580006237aa6400722edae8001218131c014a080631700e66083eac160e4001e0801c09007810802808019db02ff4080180810dd1005010803c066c480072080022d08002c50155dd00060ad5c8005c08050770005f0805e08098bf0002dc802408106d9000b04801e08542b10000f0806e080004fc9e9748066,
  0x8000c706f8ac80fec533d800dc08006fb002340827606eb14007e1bbc58003208105230050fc805ea78d88002c0ea1600006024d040106088def900007880780802443055ed880021ab804003a08000ad10b120800e080017f00b924806015179c006608000a315338880760800fad004434801429444c00de0ab54800247089a0000a69eb74002008092ad010144801208001cf0aa33880a0082e0c1000858804202a3cc002408001af0ec8748230080006d08000b30577c5000aa4e908008c0578f0001208053ef002bcc805401f54c0084081350700069480400a748a300000c80fc6e2d64027808199bb00202c803a08009a3105ae0802cca42b800048e7a0000860806cb3006d0c802a5322a0002e2a501c00022249c000a20800371004ce480040800fa300327c8018080015d0a641c80620800ceb0bc200803008004b10075208036080044300394c8034,
  0x83e9800060803e1d0654b4804e080783d000c90805a09f0a3900000c8036ad66100012080018d021ffc80320800e6b0138f880664e263c001e0808065008fe08064080017b11392880509645c80118097ed8036661025400420800b9902fdd8800c0800455009ba080208ba3e000240800397005288802a080f0f1000d0c803c235d84000a080013d08002e3021e5900142a8a5000ac080283107054881ca039f4401a8080d1950002dc817008090310004fc80e4161b9c000c2cd1e4002a57d7000024020af80004080017f024a508018c16080003606d3d400560801993008b2880160800071053fac805a063c1801ac02951001da47053c004e2d1220006c080201b0008d8802e75a0740044c4b32c00060800065052b58805a09f29c001008002390122ac809c08000a301b3b480120807159000228802408028d50158a080300817249000e408066,
  0x10a56c001c080cbff0007ec802a080276d00067880083b43980070080352d00f648800e01f294000499b004003c081497d000c3c8042b7e0e8000208005ad25d53c801c89334c0048220efc013a0800d8b02b528803caab60000361ebbac003c6855ac0054291eec00940808f590003fc81a61cc40004807d2f00009c024388007008001c11ee568802608a6c4001c0804faf00cbf4809c296eec00682bdb24002a032f78002208023ef026ff4801803bacc005c305494007c88e72c00560809a7f000898800a080249b000744801e0801391003318802a9f771c00480803e2f002de480360ace7800320aee3c002a11206000304a758000dc08081a70014588362081fd6900011c8216085d1d900003880d20801609000fa4820a08002231b2f6080d008016c3004f8080020800e8f04757c801608006d92c8830800c,
  0x8020b9026f28820c080139d006340800a026dfc0002081319500026880460800af302967c800608000ad08000f101ee11006835b3c001020418dc02bc0498b4012e02ecd8007208584b100016c800a152f10000208d3a99000014805808011f501289481a685a1b000be0d6254008022fbbc0018080e22d000b1480ac3205bc001e2c577000242ca0d8000e05446400a8081a9d500065c801608002d7016d108036080069d037fec8060080184d007bb480c28214e00022080015d4ddf6c8026187f90000401fed800080333f8004e37a5dc041a02064800341bbc40057608012cd048e7c80260daa2800100811db5000288800e06e20c00a60800f3102ac0080240801d7d01b288801808142db0007388006080406702664c805c082bc7f00032c804608101bd005748803e0801b9d068bfc8004132174000e12b00800246c6e50007e,
  0x53f188010e08014712c7a7c852612a560002c6b7608000c08038650217d0803c0802a25000908804e080013981e7948034892c8c0120135b94001e38e7b800068be39c00380321ec00060803edb007fd08046050604005a090ab00020080067f0027d080480800a67beefa0804008015d70e74e080720802c09000ffc8014080108503d3348034084577b000054807e080001108001df17f7f101bc1fa088004e22a3c4005c0cc88f500000480405862e4000e08011fb15cf68807e437464000a0bd10800200214580052080085d00d8fc8264a81be403da1685c8000a0800515760d7c802cacfcb4003603e8400024c9a5f80018080eb63003268803c08004a9050990800601a78c0004080022309021c806e08004d50924e080220830bd50002ac80848e91c40038627c440018024274001c08028c10a74b48074094fb2b00002c80be,
  0xfeb14011641fc98018a08fe2c008c0807105000634800623eb4000220ea264000208227a70003c8801c08001af041c408030080fc4100096080300808c47004c80801a3ee154007c0800517c601bc8090c9f7440204104d54001e054b7000140830b3f0004a880067b81f40088080685700477c802008270eb000574800c08001df0380fc8030127f040006032728001037e2e8005a080169f002b74815e7529f8004005c298061e06a52400060802c23005eb08008274a80000c080134301a4c8804e01ce140040b24c9400600937be100000c80380800409007eac8012433408000a03cd2c0008113bcc0018080884300679480040802f2902eddc80142023c400ac08146b70004ec803007185c0036041790006c08000351ec64880f2080854f007ff480880801b5505f964819408221d100014c80306c992c005a,
  0x74c7ac00fa0800a8580cd3080020802f4b0032148028021da400082be7f4004c0800a6f003b7c801a084ad2f0000a0801e080156b16286c800c08017f3000f1c80120802f830105b880220800757002dcc80242878140018049b6c001203f16800c0081e44f0006a8804a168344006ac911a001460800bfb00f53c822e14dd4800a608000ad08001fd054b7d00680808d0100bdd4808211515800320800c2f0020cc807c0819c550000cc809c081645d001b54801e08001392ed8388078067e48034e1275cc0042429438011a080227f09fabc80020800277046600800a0803d0300f42c803c0800b5d009384800835eda4003c102a24000c5090d401620801645055330805a080c70d000c2c80be02dde0017602fefc00480802abb0019fc8190081fa47000aa48036080314500e0e880d43b579001a8290ee0002c0d3118004290baac00b8080393d002de48138,
  0x80043f00a2ac8010081259f000abc803c080d939005cac802c12298c00640802f4d00d7948002d6d9e0003a2f0424001eab39f0001406dc48001008000d326efc8809c03efd00408080004921d320803c3b1be800200821e890002388042075ea400c00809d2d0001e48178080445100fdec811a08000e318204080e608b51fb000014802808000fb0800347013e85002601cd98001e080755f01854480c008024d900c83c80960800cc70047908070080079d0319b08008ce6080000c096c88000c08125c90001f0802e080022d01fe3c8020083b60900005c801e0aef489000008804201d9cc001e5192d8002219e8dc002002abec010c080016100f4bc800808033670175348064162ccc000c0408b406cc080019101751480263df108001e08002a509b924800c086b7c00882d60e400b012b02c007e02564800127107bc00c045c0040030,
  0x806c5500023c802a092128f000010801202ff8c000a6056b8003c0804f670009c080200803091004480807667f134010e08000c1013878823a53b41c02ccc375ec0006080139f0b19a08022080015d25d7548002344248000a0800071039ef48030080009d03c09c80e6080794b004898800c8c21c00004125a1800180827dbb0000d8803808038330354b880040800359741ed0800608001df080023b07c555000e0800fb3105a2880360817ca10016f4801e0523c0002e0800d2b02bf1480c80801dd70008a4805a080002f301ea081c8d3729002580800101013ae0802e39c36c00c8081044500026c83de08017e10e6f78800a08006cd008cdc80365339b8000e080045500697c804008036590026f4800c0800fad3f9a1480ba45b5500012059ebc00506b72bc00525cd7080032053df400403ed3e4003c0ca34400265aee000060075040002814067000aa,
  0x5d15400c016b9940076080007f08000a3047d79011c1395e0031c08195070001f88084084b7910001e0815c5646a80056258a0c001c080fe69005a2480300800d4f03447c809e08e2501000068806008005950062a8804c01a8b0000e1244ec004e080175d0066988028080006d2dc8e8801a08009230269cc80724205b0008a0804c5503d57c8202080021d09cfa881be10877c001601ce90003c0514f800e408031a90004b080cc0802593004a2880ce080071f002fbc8054392f5c01900802d890398f481c20501f000140ee3880012afdfb4006008548950001348066080008908002b30787a9001c08d40e10000608018080002f29ca30801a0325cc002a08a5afd0000c8800c04dd70000a0800949114dd480d80800449007b54805408000f102007c81ce08007e1003438808a08457690004a48014bbd72c0082231348003e080314b095e64809008038d704f684800c0c1c3c0048,
  0xa6fa64000e0801a23028c70830a098544003208004a9017098801c0819acf0007e0807a0800ce5001cac801c0622d4003808076c30048c480240800aed8d1364801e01c480004005160000e60b2c6c004c080028707821c801e08000d3080010f049021002a27d1dc007404bcd4001098d054003201bf200006091ba40070081eb51000084801a08001c9101d8086e20801615239754801e080043f008e8080180e3f700068757180005e514b6c0026085271b0002a8800c3391600016080035f010fbc802c0b6384003c080089f069844801e055ec8009a08276e3000aec80b6d1cd98000617023c00960800dc901c07080642189280096083935300012c804a02c158007208001fd0078448018081239d00182c801002082c002a08007cd0e844080541195f800cc0802363013500812e080052f2123d4800c5b5bcc001008021c10771848014,
  0x80302900083880cc03272001f2119be400e403673c00fa0800ce5083c40818c08016e10031c8801202c21400741a018c004605e950011049f2500034080042702cb08817055697801b60c040c002e381ea0001808000830a7610800208009890447dc8012080139300d948805408002ef1dd22080346f2208000e0874a9700009480400807aed00e9048006084e9f7000030800608315f700087c806008013d9001464802a2424f0008c080742d002d0883520806d4f00a56c816e145218000e0d5f1c002e389b20008408014590250f880123410c40014080083f0054d48022080bd670001388014080120d005360806408019a3013d88802021ba28001c0661e00020438920026808018df00e5b082525fed04003808004eb008aac807608002dd08002f5009e11000208013c30024a4801808011c3004d2c800608045ad027290800c0801933022e0880060cd5d7100000480a0,
  0x80017f01395c83e03c1c9c010c0806863008b74805409291c0050042d54006469ea8400780831cc30002ac82880801b91001adc8008081dcad000bcc806c081804100036480ac0312cc0008080b0fb0026ec801e08003d19ae85080040800b99806478800802f0a800220803b81001f44800e11e9d8007c08001f300bdc0801208d6b3500003c8014056dc400847625fc00dc080010117c2748020080427d00a32481cc1087ec03564da1100028080001f12bbe08006043b5400320800eef0011f080108bd2b0001e081fd41000dd4800e08005ad00a9788042080446f023b7c8048080d9a9002e1c80d24c7e40034623f58c0084080050b066ad4804e0d269000260dc4cc001609a7b8006e044ad40090080026970dc748022080025900772880243f8cd0001401ef6800a0080065b002928801462b30000a008000f1080011904fd41001a080028331d954808a,
  0x860d9f0000c0802c0800409007ee88030aab478009408052c300b460800c08033ad001c98802a0802bbd00fa44800216e5500054024d5800842b4bc0003008002693d12a08004080257302b8d88030080083301fab8808c0803e770029e0805a080269b0dfd2c805a089a535000028804e01de3c006a080099bc9d3c880060809e3300300c806c0f888c0002081bb3b0000a080341d0748000c080bc6f00282080540800581430a28802a0536c4012c08002770b9ab481e808013ed01f2a4817e70440002b4080a83700071883480afe94f000008808402510000100800f07010fe0808c4aeef80016080733d0038348002080092f0682a88022080312d01d1fc8020080023305ae9c800408008a500231c803808007792b6d6c80041f7694001409992c001e0abd700004080041b11bf08811c080326f081cb08028082dd73000120808408003ad01cde880120cb40c001e01e91800780f67080012,
  0x40f68001a080263b00a6b4803cb60054001824208c00420dd72800180803feb01d2488010080037301e198803e04d6fc007208060730003c8802e04266c001252de68001434dd50002432ac68011291d5bc04e80800683011a6480120800a67004210804208001a55acf148034080160f1b33fc803208021f5106c60817a0834525000754803c08068e10019c480dc270084000c09db0c0044080028323c9748042080440b000478804608152e100165c80d2080d81100019880060800469012da4803c08080ff00549c800208000a31ae2e08060080a829000fe080100800355007200801a08caf61000014803c08021b30790cc801c6bb86c002a0800dfd0019c8805008014d5000de880040800d87005220805049268005e6080185503de9c820608000f112ac58803408070630141c0803c08005db0026b880260304cc002a0373780022080f99d003ef480c201d960000621b084000a,
  0xb5e80000c08006550079d8800a080016108001a30e8fa5006208020ff001870802e10000598455ec803804a06c004c080038b004d948012146f58000e04bbec00480af9fc006a080be6f000618805484606000360800a934b9f6c812685255800b6088ccbd00004c80a608000fb080010f2d771100c808009f70523a080540894c80508981528018e080b9ef000424801c0800b990024e48006020028004230c384001405422c00660800c831d0870805ad0a2ac00660c6850001c084b913000408800c080170f002e8080260807edf010b3480066d1dc8006a08002230737048030080243d01c82480200c75dc00760802ff5002928839008005b3168588801808004c13ce7d88060089916100004880120806c7700141c800804e1c4001e0807eeb00101880de09166e10000348088455fac029a080151f00217881da5b992c0084403e54002c0801a7d00640c80280b93dc004e,
  0x968660001208009a96ecbe480de83770001560807ced001c6c820408026350fd99c8040091545f00002480fc3aa39400080dae9c0010081e7eb00050480240800e2700b0dc80ce152fc000180800191402710808208245e100009c811c02c4dc02ac080368b00054481560847d430001f0800a08003f500b4cc80060800f0d002490800c43e138000608cddf5000024801e080665b0009f08194a3f4480058080033d61dc58806808436801fc08011f500441080d4081ea450003288022081780d0005f4805408252e50006b4801e03e16000de2d90cc001a0800d3f294cd0800c0800d87428ab8804608002090c0cb4801e08008690cf09080a80a08c0000801fc30002a0a693c001246d708001e080529d0005d4800a04bcd80132031a7c02cc0800301073dd48040a1befc01dc5aad0c023a0806f9d01dec0826a0804dfb00031c802408141a30006d4801005f0dc0002,
  0x8000b5080062f02a625002408000534ae5fc801208a5b6b000018800209141c7000014805a08001fd3fbd808016081a0c500159c800871b36c006468f844024c36533402700f83ac00f808001eb2de77c846c08004bd04dd24803204b5a8001c572a60003c24d5d8002008005ad0a5428800c08138230003508006082c8190009ec806438241c0008082101d0000a4801604d1c0001ed3c23c0008087af3b00011c803c08003c706c7048028acbdec00900800071080017b05b4ad00800800eb10020e4801e08005950039d0814a12082c02140830b8f000594806c0800b8d3d3b3c800804279c0040054144001408017b300452c813c02bd1c0354080b0b1001c5c800808b594004c08019a314a45c800e1576a000163314f4006e0805ced026ae880540d30100004080b6290002e88014080013903134080a00800e0901fb00803615c234009e0800c2523b92880120c9a64002a,
  0x47b0cc008402470c01d4080059f0c856c8466083447d0000c080440759980048055088003a105bc40044080026908004a3012215006c08013ff003d24802e080232f007f688026080549d0229c4801008003730419348086080002953828080161ac10c00920802a83004b50805a080012508002810139350082080134f0023288068080586f0150f880640802e0100516080380801c8b10fa908028080074f1708e080147f46a8001c080161b00114080b44778580096081a98f0018fc802408011a723325c83d80800de7295d0481040805ed9000f7482620a98d800b0d4cc480006044b9c00580804c21000954804a08001a33f9dd88030175f4800120807af900f494800a08009ad0262e0801a1736b400100289ec004e01d610007808003ad0b6c40803e09fd94001208006fd0048e0802a08000b510d1dc81380805a1f000f34807608022ed0110d0803c0809ce3007f0880680804f0900897880420805fd500062c8040,
  0x3570d8005a0806ebd010efc80120cbd60009e08000c708000fb2017b50028080009507371c802a0804f07001080804408003290690c880220687e40036080ec5d0005e8804a25210c00940b35ec0032080010f00e678816c080011b1580d080740aa66800120807027000a9c86ee08403450001c8802019a0f8001c081444f000150800c0871b4b00010880141d4af000540801bef0041488036082fb8d0003ec806608017e12a3130802408181db000118805204c3bc005c28b844002e080064701383080120804bf70088d480c00466a4001e080138b00f87080c8867c200078069cd00018080b2a90002c0803008065f3001ba08016050ff4000e3c16280034315c900018392700001a0822bc00720351280006081faab0001f48030088594001613ba500050080004f2c4e30803c080a459000208800a080007f0a323c80300800da300336c808c086b0c0078,
  0x80037741db00802808003e5080049d00d8f105300802b9700d730800a01d27400925e42a8005e0d1094003c08027370a31f480080802d4900100480120f9cb000520800125cd7ea48014037e74009408000df080027709921d002c08eccc001c08020e70501cc802c5d7a6c006a14dc00001e08001af00fb048026080254f021bf88042a006e400400898b45000054803c086b4c500015c801408335e30004dc85a602c488002808000bf0e0058803c10000972fd540803808a15150000508064c74778004812a9c80104a6159002a008000497027d08012080993100e56480100a48a40018081ea9d000ef4802a02a318001a0a2ddc00180805413001594803a072f30005a05aedc000820164c00281611240012795b88001808440d500010880780809a61000468800864be78001e14c42c003a0804cf10010f8801825ae0800080800bdd2908888040,
  0x66f06c004e21da880110080e1ef001568822e8981740234c51f1c022e99b4e800a20804d81003cac802e01b34800d808c7dab00001880423a992c00901b7a7c00268451c80024286960002401b93800580802ec1000798813230a794000c045024001e02d4b0007a0249f40070a108440014081d071001bdc804608003f5165a68800e53f66c00340800c310404ac80180560ac004e445f38002409b2b000366e94e400d208021d706d80080d8128fd0004a08039b30038ec80420809c2b00177880780bd4d8004008d948d000018802a14277c002c06c8ec007e03f22000a608014710d3e3c8062158590000a0238a4000c08001010438b4800c08002390380ac800803e38c000c046b9400e80817abf00009c8096312be801da0803749000e0481be080783d001138803c,
  0x81387d000e5c804c01c0a400fe1d5ef8002a02982401ea08000bf0386d0823c080a7bf000d288006081a975000274805e0816fc700135080320ae14c000a0840559000378804e4efe9400aa026458019808e8e8012c1413a000901a834000464edb84000608003b33b2ea88060082869d0008888036080275f000edc80660800dcd006db080800da5f00052089298100003c800e141050001e0547240130080329908475c811a080010110d6a08188202130001c080076d00d45880b4745b30006608046c702e44c8096323208003c15990001a61ccdec00ee0804dfb00b5f880980224780178599868002a03d164000c08ad3d50000548074080016701642c800a08009432c5290804a10010f1002444800624be90002a1a53b4002e080062306cf00801a18a7bc004e0800bb9002050801636f8f4002c0800a67bc19048034,
  0x804aed000f80828698cafc006008000971b64ec804e0801997000a3881ce080017551240c825e265d4000180800bb76c8970802c0808d0d000ce88004080298306e250800c0800a81002a4880080805dad00a648803c0801b9101b190817e081716d000f2480063f32e800d2083db2900003c80084afd04004c0306e400304073640020080028703658c803c080417700145c803c0800d8503cb2480720800c5b10bc98800a08de7c00326d9c70003c72db2800460801f970028bc8104080166d0091c4800a0235b0003ea66b5c013015d584010401cc540150080091d385c0c81fe0800be901a590815c411278009c6f8540007e08175f900067c803a071eb000420e09f4001e080dfab00219080183cf2a000780920821000030803e15e35c001608c3ba5000018801404a62000460800dbd00465c80c80e0b4c001cd5cd5c001e3c39300062,
  0x80d56700027881c801bdb802b04f05a801f20d139400320432100310103cb00050080089f0022f0802e082ff230001a48020088aaab000034805201a970004208001af08003550371f500323176a80040080224f0d1388801844cc28002cb92d600012110d1400180280f400460800025080013d19f98100240748380012081be5d0008648014080041b016ccc806a0802da9000e28802c080010d0e3cc0818a0800a13011e7483800800f4720671c837001b78c002a09d0f8002008011d1004198802e08001b108001cd0101650038080ab1900056c8058c28074006c08d893d00003c80182a111c0012080079f001fb080120803a3102e4dc801408010fd0058ac80180a8254001202af70007008135c5000570807408010e7014ac880900802755001778804e0400dc007e08000c108001250bf8f100165181b4000e08059db01e1d88022080028113f98c801e08007e142c91880ec1fbb9000a8,
  0x556c980012080004308000710bf9c5400604ff98007208009c739404480020801acf02ef40801208139d500178c8106080010f1f293080a20800dcd00ad94806c2766cc0054023acc0030080019100e544805c0874e40022b1e0d0002a08026650882fc8008080060d166d44802408056f3002b9480d0023cc4006c080261502295c8032087b4d90000288016040c8c00480ac464016e0800059044d9087ee1147840030067894001e044e8800480800185014fc880040802f27000cc080362c7d44001e0cb208001a01e7540004027c0c003808011391ea64c804e08b5c6f000070803008007eb126b50804ec03c14007e4f56b8001e081e5bd00010c804009c1f5900000c804824f93c000c08002930f4884806c0806b0f000744801808004b139d11c80240800161100fa48026080127900206880400801dd7005358801409b1a5f000010804c08005a70464e8802c0807991001dc0809c,
  0x80834d0001dc801e0d59c8002403ecb0003c08005dbd0d338814208006790dca4c810e0800737002628814c064ca001143c6608001c261300003803a55000120800355027dc480300807fed00454c80d23d05b801e40ec6a00012080035b0bf13c80c6af14f0000808192290000e0807c08029a7010b488006041b7402400b7aec000ec6ff400006081f579001424802208004c10a4c70805008002950e5a90805a03b20c00241ac554006403ed540090080004f0cc8c4805425f2e400da0800515075710810619548c00620800f290332c0803c080067f08699881020800a7f001fc4806601e7a8001201a33c00b40800b5d0a45fc808ea409700030044b5000ba1eb0dc004e080b729004620805a0964e5b00000c850c0fa1ec009610af08003c08020470747508006704dec000c08137fb0034fc802a08001a543c5e88010,
  0x80040f60288c806c1a08ec001e08021b30011d08026125254002e2165e8003019dd78001e08058df01677c8006080c51d0012008032045f2c0070080153d014424803c190b5400181f8b04001404646c00220a1a78005c16c1f000181dda4000600800443181a00815408000c1080015102488900087ae73807fe025c540028080970d001b5480060810fd9001950800e08183d90007f48088080047f0075e4800c08000530800065074fdd00020800971045958801e08009fd1df2dc80a8080566b014a34802e084ccaf0000c0800e3dc5dc00300800a3900bbe4801608002ab201eb8800202126c002489146c000c1ed66c001608003fd021888800608098b900639c804808001610e580c806e2c6e70003008000a30216b0800c01cf580078831e080064159f60007408035c30632d8803c08874b7000080802e080ffc7000204809e7db648000c58e4f0001e,
  0x100c2c003c080009d0800373029095003008001c102027480a20802653012fd88042080017f023a54800e1b75c8001201ecbc0028080059508a0fc80c208017230065008024749078004e0805efd00ae8c801e35e5e0002a44168c00dcbf609400300802c3900da948098080060d01142c80048a21fc00541f2ec4007e08044db00e3e887b8080075107776880be0a530c007a0a988800060800b5722b2d48036214c40001c08006ad02adc8802c3338b0000425795800740800fbb000f40800403c2b8001a0800529007ba480584b6ef4004e08000b5065ce8802a0801c0906d5cc80805cd62c001c0815cad00105c800e0809b270019708016025ee4001a575170002a01b07c001c53fb740008033184004022c884003c080ca690007ec80d208020510eb3f8853c058d8000e456637801e008073f3000c0880340800dc919c2f08096,
  0x82c9590000f0800c0227880030a16058005c5977a0001c0817e5b0021488086088d04d000034802408031670678f48012abde50001e0801d75098074805a0861a270001008082080010708002c507e835000e0fbf20001e0c4ebc00121f2e80003006b96000240598480060080009508002bd09ac19006c072f400046081e71f0006e4825e499c6800bc0315800064080cc19008718801a081c4450007b4802e01f75800180384d80038c6f8480030080468b0030088034181ec0000677658c000e0a8279d0000088022080011522f23c8014080092561bcec8114080017f0180a480a80801f7b1080dc803c303e740066770a500132b06a1c0432b40368008a0853bbb0001648048319664001e03e7f8007c10f470005403da580042c0a5b4007a129fd00108080032b052960801009678000363ce0340030,
  0x1ffd9c02be04522002dc0803d0303078880641249200006080032b0ee2b4807208002d70079508018a31dc00002080031305530c801e080002f08000df52a8010028042f90005c0803daf03faa8802e08017c908454c814a0ae018000e0808369000454804e51b03000b4082788300066880126f290c000c08030fd0022c480400801fe701d94c807ec8a87000d22d632400aa0800a81106918800c14d5e000b449607800640802b27000b10806203127c03ac08001eb00cd148014494d64000a02c8f800202e5578005a0837cf90004048048142834000a080030509f90080385bfe50001808c1c850000208028080dc310066f08014085e3af0001a88018568bf800360bc0ec00a608000c108001c101b601001a0453dc00060807163000640812c080685900089880283bdfa8013808000d308001670312d900fc0814c8d00015085d01dd2700006099c6e700000c811a,
  0x9ecd0008c08024dd0009c8803c0802da90276e0801e083c5c90000948028080025101635c812c0808ed300093c803c0805567001d1c81fa66539001802c2c30009c0442b800580801537035f288122087740b00019c81320802911000980800c080063d025288801c16707000360802203018d5c8012080067f8995e08018080038f0800647009451000e06e41c0004080110504736480440f0154005808039dd002844812ead65d801604e6e88021008008ad8a6c1882ac080036d059b80807e0800f0712960c805a0802e9306bc10802c08001b70109e88042081365b000c9480700882ed9000054811a080227f0fa1a080500800fb33a9240809a080074f007ac480d208019fd00c078806e08032ed00199480062996800046080018503c95480440920db700001c80343bb5e4003212faa000180ffe900054458708007e080036d03e174800608000473626c0800408012470016c880320272b400b409d55c0048,
  0x2fc0400305666dc00203c154c005e7974d800200802bf300a9888064080017f8e1bb080120285e400c008001cf0286a48342080007105bb48829a080016f042aa481da0801d9f00fd8080260805dfd01f4bc80120804223003bb0802808008c3001a408014080368f0096c880900b10c8010c08d5c6d000060808a0800151025b84808608d2a3100004080180402d00006080cc1d0006d480309352e400062b9e98005a08029f3022f94805e080064d2c4be881aa08473a70001ec821c095647300000c803808003d708ff2c80120839a4b000338803c082a69100031080960801b7f00d3b4806649cef8000a1deb84002c044204000c0800d3d00427c801e0229e8004008023a70006488006044afc008c08002a109158c801e08004492744a880221f152c00144b0724004e0806a37000290804e081cdf30002bc801e0800527008b88802a0bb084001e048a4800240806d7300c8c08028,
  0x2776ac001c08033b905322c8008035ad400400800d81401e2c80680ba3d402500805eb7019f1480540804bd900d44c80180801025005bbc80560673e8000408047890164d0801808000a7080017b2cc1010012081aad3001cd480625e46f80052080cbd5000ec4815601f4e804bc065790000612a94400a426716c00040594e40018076b54002008011a5110a64803c062bf4001201f288003a7704fc0026062cf8002a08001997bbf24801e08945b3000118826a0c2414015a4df8b000063ef364007a08031c704c19080124dbebc002201aad80008027518003a022efc003c09f18c003c080031300a5b48194085965d00019480cc01ce040174080538700445c81920802903011548802e170b5c0018849e94003eabb660003c08046250018988024080001308001511fc521007c26b6f8001a080065b00710c8040,
  0x8000c5030900801a08000b509f67480241d52040034080609d0067a4806c0809749001a04808a2fc910003c0801db3049f38801824d098002008000490800a39031349001043fff800aa08056ff00062c8016024eb80002024ebc007c4e957c0060080018d01b5c4802405832c003080775c00480a92cc005a050a0000140801ec5116ea8801c125ee0009c49aa1800cc0801a9301f4d08138080374900852081ac083f989000448801833453800420803bf50132dc80422991b0003607e37c0022166aa00024080127d02ebd880560803a2b00d54c82c4081a59700047c838211a4e0000e26662c00180802b8d000f5c8040080377f00123c80a20800137403c508018625620001408e18350000588082081143500036c800608028490265c880380819db300039880040801837002010801208003fd0da2bc809e0db830002a08c6571000034808214a0d80002,
  0x80040701de54800a1eaa10002c2f6888000c078500007c08022250616c880366130d4001802c2440050080127d0d2f44801e08007db0ab4708048080c7bb003400806c08005ab0079e88078080033b027ea880a0080183b0021d8805ca41a40001e062cd4001c02235c0008080035f0080fc804e74042000ba319ef4011408001670157fc849c1af9dc00ae080754d0003908114a96b1800621ac2ac004c0800f25002604800815380c00be08024410470a0802a08028db00135c801811085c000e0800e090172c0801e08f6aff000034814a4b3cd0002e099c240096061728003608013910045b4806203f4a800460768540036080022d00b640808c02171800721ebccc0028080011b3ccb7c800ec325d8024c0829309000dc08594021ed8013808074390005c8803408006d900234080209da780002e879a740012,
  0x4af38001e08000c7030afc801e535cf00022083775700015c805a103de8006c024960001e01ddfc001e080161303ca38809619a2d4000c202ddc003808017e1000bcc800408e9263000024806e080036d08003d7007691003a08003050b691c809c0808329002034802a080035504e75080ae4a352c018e0be9b801b008021a100987880f0a61fc8016e0801181271e7483520800827751638803c3c8520000c08007cd017ec8801a080050300d414802a0800c079a2f4080ac3515e8001a08015171083148036085e38000a3cafa40006100fc8008c080509f01f3f0802e05790c00122bd67000300801723000c3081048b4ea800040cb9a00074080be8b00435880363d7dbc00a608002e3009d808062094c12b00001c80282c6e8c00200809f9100323c8160080c32500467483780b895c02ca0491b8002689c5e4000608002e7c621d08006,
  0x8000b5037704800e080016f08003f502e119006a51693c002a325050005c08012b5021fb881788bd68800d4080d837002e4082d408006fb0033d880fe0367dc007c08004693c2934820408186b300009c8060084b3850000cc80082a3cf40010082ea3900006c8098026534001808002a501c2f480ae284350000604447c00400801e25035b8c800608002ab080030500652900080809f6d0001788012080158301258480480805ebb0072448006080007108000f10ba4a9005e0399b40002a2e288003601a22400b837905c0024036bf400a201f4a0005c0e0bb8002a90edc4041a08000ef08de20804008009a3008220802aa2e61c00f20804ce7001078814a1ede640442080011b070e308012b7780c003603f240001e08017b9001e6c8042080021d2fb20080084a0bd000100802fed047910801a08445400220800059080013734b109000808006ad19c5e8801c08009776d69b08014,
  0x808a790001c480a002a50401f808127250019a482be0b1b100090524cd0007e096b23900000c811c080021d5f965c80040803eff020e44803808f7ec000c08000bf019a148016080406100324081880ad270020ec9a0a40030593514002c081e8330000bc800c92218c00ae4a21c8000a0803481049374800208011e70752b0801c2fdb880006175efc001a080365900255880ee0812469001adc82d60c0390004e075c0c025e1cfd8800960807f8d000f84806808066cd01eae48042417778001e087434001e0224800052075d14004805310c005006d2bc007ecb53700024080c9d9001c28804208024410016e480a27b4ea002106f92800046d6e4bc002008d8e4006c0801ead00bfa48034080253101554c800809dc399000014805a62a1100028080011b0800287045ba100261097a4001608022f7110b98808a,
  0x80052f57cb748012081f1d70000a08084c34b3800780864c63000158807e08081c7000cdc80160810111001a408098158bd000308752d0004802a520004203850c00040a605c007e021648006e3ab4b4008e080446f00852080840802ccf0004f88014138a90005a0ec2f4004228f0d8000a51e87400240800ce50109ec806c01cf1400d803ca2c03260bf348041403536001aa1eacdc00460e6d000012278acc000808003d10abe8c80220984d80026080d721006ba4801c30f4440066088bcd900004880120800755008ebc80905c33c400561011e800340a45e0000208ca340040080042500aca4800206bcd8000a080004908000679d5c25003e03fed800100eb1e800420800ddb00ae3c802674e4980010384048008c080a1ad0002208028177810005c08033c1000758804e,
  0x600594004e03ffc000660800e09001a1c801e3a08a800c80b57c80024080011b16e9e08078360e30000427f9180002a74d1c000608011c30617d8806c139000002212dd94005c0ef8fc00400800ce30710f483e0493cfc001e0800107080037100f1b9005a0815fd9002d1480120800a850629908004080095504f878803e08005c90959bc808808003130337d4804a080044f0108c880d202036c002e01e70800d208002b30a71848018031d64004e040d8800d80800e87031f9882700802581000c788048114d98003c08004c1095e80808c0cb0f8001812a7380018066c080006081e5cb000994802808071e100d5e4802a080358100160880084dd4280022080519700036c809e2121b8001208047e103430c80721de04001d2080e5070001748432080055d01df28805608000ad0201f480527d0e3800446583a00042080122908684c806c,
  0x113e20001a7a048c00243d8a3c002e9af998000e0b7c1c00a003954c0008080298700067481000807105002acc8032080052700905880280819c81001b18806608001a3294a8c805a2e18c800e4080343705eda080740860d4f00003880460800d1f001ddc804a080071f3eb4c8801601cd7c0032080c803001108812c0801c3d002f3083f0080095901f150817e0d05fc01520900d09000010807cb44de8000c0803fdd003c608006a871f4003e5b69e80024040bd0002208004c10679148060080175d22593c807e0cfed000086b29400034181818003c0a176000140263c8001c08133d900048080321c450c00160800833064830801a196c34019208005bf00beb8803c0805fd5001a6080ee03eea401b8101d8c0262080307d00915083ba0804dfb0176dc802c0800565008f2c80101053cc002c0cb9f1d00000480ae0803ee1009710800a,
  0x804325015348817008039ef001a1880484dd998001609267c004209d9680012705c6c0048080004f08001b1097375005c08011a1002a2c8016a10ca0001e08021e9004e54809206dc40000c080094d01c898801c244d70000e1ef904001e0ff0f802944129700292064d640012080089f01a47880300c16c8002008069b5009e98800a08001df0a995c80180840f63000084807408000f108001e70767b500b2080375d000648815e01b974026208087710040f8803c0809a0f000300800c084e23f00016880200800095030338805264902c001a0809887000190800c61242800ba041ef4000c0800af3010054800a4bc198004e02211c003e0800abd003700801206a2740034025b0c008408163c700197480620807a9300ea88814e080130d003504811608003a9008ce0815c08001cf07fbe8812c615cb0000c0580b8023a483aac01540851f4001e,
  0x4e8d1800780808d5f0007c88014567e00000602a244001801a444001c08006a300821480183b9c94001a08000a3194588805e08003ad00462c80140de1cc00fa080008308002dd0c327100545fca18006606adc4000c0804be500165c8044085063300008c8054779824006c30a06400d808107290011fc80a208003d10040d8804008007bb0214688176096cec01149054040096055ef8022008000a34b823880e61bccc4005e080169f0093c080ba24504c00020807f1500020880520800e1d002fdc80140835cf30002d480348e581c0008164f14000a0387900078080022d02e380807e0804f19034554802c08003b90067dc84600805bb1001344800c2858040032047dd000a0178dd0003c083672b0000a880260807baf00109c801005007c003202fe880022048054000c3edc24005a083bd5f0000488158080289700132881a8,
  0x491bc009c097a2c00ea08080150002188096026fa4007c0802f7d01e09c8024080f94f00015c80680800d8b05667480420800e210799d880180d0d080010054f4800260800f25000efc80280831a3b000084800806a2ac002208001b700fa3880c6037d7c001a08009050144588054080047f12770080640804e37031818800c88c0e000683e19b0019608057af003dec81a0039cc404cc661e3c0018080d12d00018c8032080035f018c988028080061f033348801a088ff2900004c8004080024100fbac802002562400640800c950046748008a37264002e080022d0170b8806808031210006f8801208001fd00e86c801c1c568400363317a0010e095bdd300000c801a045c100090080199721989080b21c7c9402340e0c340030a14c9c007448340c00228bf1e8004408023f303e170801e73571c004e08014210d0198810e53421403e2,
  0x7c47240014080457d035684801c02dfb40036081daf7000f188068080a64b001118805408037a301f190806c15c6880130081c019000d3881d43e2e300026082ffab0002bc8022325020009208004cf01a2fc80120805d31001528800c045740003c08b1e53000028809608422d100008c803454edb4001246b9f000b60800985006a6c803c0803d91001ce4801e03c6b0002408000e505e2f8800c01a9f0012c08007b503fe088028055b1800200800a8510dfc8802808517d3000048804415f5900028080065b775b008014a633a8000a03ca1400a2080058f006a8080d2051684002a0819ce500013880240c1d4000020f15dc007e04a2c0002e0801edd006dbc808008010b100578c803008022e50022248028080ede500012c810e080ef4d003048847c0d1360023e1c95fc002008031c70004dc80043ea08400020b8678000a08062ff0016bc8068,
  0xbb110000300803e2f040fe0806c080010d031308805c08001eb1332d0808a05828c0040080033d0eb61480c224d208003408d9f0018004c53003840800eb90086b882160821ecf0001bc8032080f595000f9880b4080130708123080040800d690076c8808008000e30800359077f39007273ec4c008a080289f001ed0806a09cc6c0014a87664001e019eb8003644f89400160894c0004e5ad6bc003208008f90082c0805a7b062c001e09c5445000010805a080a82b000d4c804c0800a81009e9480020c6e800036836504003a1fef6001fe09fa5e100000c80aa05ea3000120807c8b000e74805e08009ad0d94d08054081e701000c78807a080205100170c807808014bd0c1cb4803002185c0090077b7c001c0803745000b7c80449c81bc0004629c7c006c0801ad700bb44804e0801b25004878803e01a6e400540800d011c737483ca0901ed5000030804e,
  0xf8ffc001208001a51acc98801604680c0012110538007208016ed036bac8044027d6c003604f370003a20cff400600cda1c02123b0338007208135e9000a9c803a0817a1d0012c08062a90a0c0024c2714c005e8be348003e0ace2c039608eb30f00001083d80802861007960803a08002590ff654803008009d9001f1480060800f7f0129c080240840a2d0000788002519cc4006a0800c9571952080180de330001208032b7019bcc8014534ddc000408225eb00110480680801e951a3884802a080023307bb3882160df7e400dc08004bd0e801480120420f000da1a52ac033c0802a9d00ae04803608000d312b7e880e40671b000540712b8000408000471ab8608066050eec005a08196970001e0800808021f50008b0800a080061708006f7002f7d0074058f940094082036b0005c480b426313c000c0800709b4bbec80440283640052,
  0x800a6307b5d080600800b57001d108012088b0bd000054803e08049ab0327d0864e0807d7700809c80a804c4d40006019ec80016083c9c100003c801e0805399006db08036080089f00a0bc804204ce00003c0cd0c8003008004b13471d8801e08033830010ec80de0801bf70c32d080da0801b310f8b94808208006a30800761002569002a13455c0026080011b03b9d88064a4b110000608080e7008b8c808c081231900209c804008232510013148006080201d00a9e0800e0801607001c4c80160815fa70007088008080032b63da3880547fa1e00420021ce000c40801475006a38805aa36a94003845289c009a080430f00edc08024086f631000078800e0800c8300ce5c802e0800fbb005280806e0cce840028080ec6f000bf4800c0800b9321fef480203753bc0004028a3400680800a63060a64801c08001070800161016b85058208018d1053fe880120800281058a04800202f440001608004490ec1fc8132021450007a,
  0x89a9780038080de41000c2882620803d9d000ad4801a01f340000401cde8001e08033350057cc802a08004091a8038800802f4980070080babf0035e8806e0802f11014ce4801c2eb57c00140805b1f004444802a0a9ad8007c053190006c61a0e8000808010a3027628809a1a2914005001c16c004c08060f5000384809002607c002616c7b0006aca7c34001e0803127014ca0804a0e2384041a4d991803a2080de5b00091c80ba08032cb021e6080040806d73000228800808000df08001e70597b90070080908b0001f8801a55a774006401e54c0002082d1370002f8800a08008414928ac8032418750000a02e464006c01d4b4000e0fe5180046080188f000f84804e08001df00a8c080a808033d3002310801807bcc0006c080036d0080e8806e0882b350000dc8270080122300520c805408004e100500c800a080051525bff08002080183b1f8e5c805e,
  0x80177703e6b4802a5d81d0000a4a112c006292c2e8001008001850447a88012a36ecc001a0800a6f012280803408000e504f218802c0dcfc000f0080079f0068208088080006108001910c8371001808003710238e08030080285b0006c0804e1185b40008080c90500086c800426f4fc007e08116ab000510805c08098c9000fc8803c08000834685208460082d40f0001e0804408013870dbd48801e08008410d45648096127270006626866c0052080167522794080de1f4904019a0801c1303715080401eb430001408214d3000c9880ac08007e132b95080200800821007d30804208003b90250c4800603d4800060080009508000f188144100040801f51020ef8801208002a104f1f480140806109004244804e054b50004608008a5004a4c8068080098f00737c810022a6dc006c04fbfc010a09daf31000008806a0807ef70024cc854809350c002408be4c002a0806493000ed8805291ba14001e,
  0x5a384003230c758019208003c7007744814a5a6b2003ea152b64001c64e054002a080040900af80803001d460008c0802e2500cb68808402b60000ba13e1c4003c0803a270010cc806c088e0d300001c801e0813ccd001d00807c080326b0187c8c02a03f5940030082ee0d000144803e081f66d0004e880583e24b8008c09ab5f100001080280800eb11b75c080060803653023664800cc5a60c001817a83400600808a49000bf4801403af0c002808034a500047480720803c5306b19080ea1660bc0180174f24008a08001d300ecb88504080065543b4e0808c085231b000038804c08103c3000e108030090c771000030802c08009ef0036e88064080475100219080120810a330010a4809801e31400a21b7a0800120800b47013da48016080179f004ab8801408068710078e08042080142f002cec80301fff9c0024c99bd4000608020e302c21882cab76a640018,
  0x80220300dcdc803a080881f0001b080360836fe9000144801a03ab5000340806a7b005d48865408e80001340801c7300a73880ac080006b92a540805c080089b54e8288042080db43000f348060080185527592c80120801229077de08024027fe800ae044d340052020c58000e0800af32ab3b48018082736d00005c80160edae0004e081193900018c80200805f3b000ae4803a41ecb0001a02af040088087877900006c80a8081416700015c801a10d6a80090080098f002338828890698800d072a84801920800e4b00acbc812c080017f42965480024d2ce80024c0a8b000fc0802867004718800c0800e2f00862080e4332ae8001c1a502002720805c0f00989c8022080201b059238801e088788700011480500802dc7004d84804608202fd0001b0810858ad0000201a23c0000a08128cb0000fc80681204fc002a08004eb005f788016080074b008784801e080303b0257a08012,
  0x804327001e2880343a5f300006080975b0003cc8072081378d0002a08048cdac1000cc091c16d000018807202a09c006208001e70230f080cc1271c80004038a3000181ecb4000502c6f60003a08000472e0d4c802c2a87640004080387107392c807a080026b08003a100e589010e0af6cc003408000e912a83c80420800a93138db0800208000a3223fe4801808006bb1fe3a4807ea8a8e0002a2ec7cc00965bc82001f00890c6b0000c084dc08000bf55ef0880301dcd38017e06726c001201ef7800ae81455400260800dcd009020808e0b946c0038080580f001d248022080c697003e10800e08246f7000094800401a304002a0800c83823f68800e0805b0f000bb480060809557000650809a033b7c0006085a23b000030802c080645d000508801064db98001287354c002a08000d306d2c080440800425397f58803a0396840008080cd3f0003648048,
  0x22a33801e05785b8029208007db57d53c8248080040700b78c804e05e5f8006c6af2200034083628001a080155f004264800c46571c001e100001108000f112c5f1404608002e7023c94801e01b2880048078be8002a0803413000ffc80601e9e340018080031d0062dc803c08457c00380802f6f008b9c80040800e59046ca480180893040024081e7ed00096c807203d2d8001408039eb0103a085d608008410351bc802e01c998000c0800c11115f80801255c26c005c0821689000a64805a48b39000280745e0001408006474b20a8803427d470002a08008a5057b1c80180a402d500000c803c082536300014480f203985000ea08113db0006c4800a12e02800120be1dc01020800107530ca0800208221e90004b4819239ad980030103aa800940800a6f168ff0809e095dcb500001c8180be6ae4013e0ad4f803ac06a4a00014,
  0x4217c0036080b21500038880523181d401e20541d00580080085300fff080360801bc500644480901fe204002008d010f0000148036154a48006053e418000408019ab001a10801808ce20001e019f5c00f60801b23002b088062082636900011c801c080017b01cc8c80360801979007fb0803005dc90003831c100006646feec003c3da57c002a0a2f68003c74137000b20800d0f00300c80a80588b4028a0825ef10004a883e4080042d03e0e0805a155bdc000a2d14e8003c0808b9300036080560800aa9191414800408068ff007cbc801a18a3a8006408001b7331e90802003b7d0004e01ff54005808018c115a674800e69ccb80028bf3a18008aa7637c000c183b4c00120800985567f48805c026cb0006c080017f02cfd8800408662a700003080fe038294006008005270800713002e9d00be080004f036e2881e8,
  0x800b476c57d88162080022d0b51f4854c104e5c013208095f9002f5880a211a48c005004e79400521a59b00032172de4004003e574000c04dae4001413d0bc005a080028319c288803c0801bd700c3a0804e0800e4b0610248072080013d02e060800c33c178003c570410001ca45278003212db6400647b7e84006e068b70001201ed0c001608001c10aa70081047c5ef800a60803235053cac801a0800035067748869a67d9940006284628006e0806c8300094c801e0411e0001203d474002e08004070478e0805a08003d75ed46c805608020630512c0800a0800355120da4803008016930064a48038080336703e744802202c5f8000e0bd020d000004803c080035f00900480780912c19000044801e080b37d001cb8821a083f7970000b4806ea878e8001e330284001e08000fb110710800a080ac93006b94800c08024b500174c8020,
  0x390468004e080036d9449dc801a262bf8004c08001df1a26b080200897d5900007080a808007db03a840801803a33000828705ac000616e180002a08016f7025adc803837b47c000a65a288002a08b9d40018080071f0027fc8030080008308000e902e0bd0032080589701f4e0800c0800c730044c8801c08005d51daed0805608169570001948028119b2c00ae082e61f00013880380801867000ae8801843bb480076032b2c001e18c45007708b3d30013e080121d033ab48012080047f0ca990805208006df002484804239a7b80072080094f05edf480560801159003bf88028076ed8002408016d32d4860802c2c6f1800220803bad001e0c805027ea9400ac432c6c00560474a0000a0813bdf00021c8008080157d028094802e0ff720001aae327400a82533f40010434304001a08033d3004588802a0e4974002a0802fdb01c8a08154,
  0x800233023b98801402ac800012080aca9006d248004162a4400140708c400540484b4002e08095750022088042081e559000ce48014080029534e4dc80040236dc00ea080009d0a3560800208044830173548076788af0000c157ae8000808043bd009d8880ac08005cb5c53508018021000001e080092300357c80140abd0c00600c5cec00220800371005e088104038c30009c080444b0151a881da103a1403e4418d5401c013a3ac000e1022c0001c080098f6a8ee8806208004c10186a4800c08030e500116c805a03d4780046080307102df3c801e08002a53b4ed0802c0800043359678801803c14800640801505000ba0800e0874a2300004c802e080032b004968804230831c0012080243d0228c080120800259006c84806ca6ef24005608001af0b3a58801c58a220006c137ec8014c08002f900ca1085f20803707006b048168080392f05a7748042,
  0x80cf9d00041c806a080065500d068801e080a49b0003248032a70338003408000b50198c08018d6a490003808008c300b4a080a0080011908001c1015ae1000e18938c004021e85c00c8080008353f6e480a20803d7b0129d080180800ac1038b4086b4c9ede8000c07acc0006a0811e1b00075c802404ee4c001808004d568d44480060821c5300055880fe020aa400480732bc000a7b33d80048197a48008408035ef000750800601eec4007a01e770001e080947b00032c801c038b44004a1420780018080dc61000ab8809a02fc34000606bc28002a88917c00620813d830034a08004082ae800082457e8003408086a50123608020080326b0108a0806443fa88005aab356400725c9d00030c080013d0476b8869e94c75c000a0801d4114b57880320808d850028948012035930001c37c128000e08009eb0812e4800a,
  0x800a99acdaa8810208005990a23b48180080404500620480a40800cbb00dbbc80101ac79c016e083a0270001e08050024a400018080011508001a5028c91003c080106929d5c8802827eec8009c302af000540800d8521ad28801402f840001808111e50004f0813c080007f06298884700800d0f00d2c880400377b8000608003df3944dc804808000e50275048012080457f04d9b8803e2d5c0c000619a350000c022cb8016230c2cc00d20804ded01a230804210d18c007c04ed5c0060080af33001374800803fcbc0142080010108001cf018f61001e499bfc00140820663000104801c086cdc009808d4957000014804e0805ca7001d08801e08027b3051b8c80060a7690007c08004a300364882a80a6291900000880520808ac1004efc80da08fe16d000010807e18f0a4026a73e68001320944b6f00002c80040801183061a3480840807a6900159c80240c00e4005a08041f3005910807a,
  0xc443480052071ff4010e081a49700013881be084a3d100013c800c0802831005a8c8016ccf8e80078080358d000ee8829c080191b0115d0817a0867bc023427b2f4002a081ccd5000080803608007b5007c0c805208000ad080022d070cb100e40800bf5a61c288014a15d80002a7b3644000ab7f048001206321c00660802f09002aa8805401ed80000608c49c0012080dbcb00021081440800ac13636a88020da7bc8001cd7b530000c29d1680080177998006a0883125000114805008018d12337d482520a15a000460802ecd00107480122bb15000185bee40001e080089b003c0c801802ea340048040ca4005c08197cf000374827c0820d0100013c80064ad8d8001c094141f0000308030028050001e080300d000bf4800c022df4008c0813e3700014c803a538590008608004ff00725c80060805aa30005c8803a0800617447c0c80ae,
  0x80452b00bd1c847a0c46d00208080071fd8c480801827333000260b54cc000cb80b4c006c38f404002809e862d00000c8014080081502bea4808a02cee8001c080a9eb003d50801801a8e000e4081548b00151880e4085a8e700003080cc08003f50040f880200801d211309b8800a0801ef7031134803c08005d100302480182d6684000e080038b20dee080600808c0b002a20800408000ad0261488078053838002607f4cc005408066b5005264804208000ef080010f056771000c6265b8030c0800e1700b080824c0801dc50017988048284708009c080004f140a2080c0080044906dba081448d4b98006a0804efb0313bc80187815fc001e08010b1020118802c0802263012b808088acd0d0004e0801df9009294803001b594003c094d040068080f69b00130c811e080002f56c430804e2061e4001e08020111317188006080266501bc6c80122855b800060e3c940002,
  0x8217c1000564800e102aa0003c0801d5300f45880dc081f8fd00009080e635009c00120800269053f00837c0815aed000378811c0e8370006a080625f0002f48090080481d0014f4801807235400060801d1b0d4a60803809ae45f000010805a02a62c001cc0492c009e01ae7800c002f9a800300800c113660c880765ae634002008189cb0010f480580800f25007794814c080044f059dbc801c2ce9d400540806d99013d4c806c08181f1000294808c0800bfb0acbd4801e0800125122f7883540800fa10013008222986b8400f608005030c8b3080105392b000b401c63800a4080061100620080a816a4700030080009d08001cf1c45d1000442cac800120807ea700135c80600282fc00c205336000760851b45000384800c080075503894c807a0803b110084e88082068fac0072080249b0bbe00807e022c740012be88a0005a08080ab0029c4809e0355700036,
  0x8003770e36ac8012080554f01873880660854c790001a4801816ccec005a0804f8700e1d8800e022d8c00240801f67000a4c8004080033d27f69c80542651f4003e083d34f00006880300808891000d188052b03ebc00267011f80046be0fa400060808015001890803e05e7a40036dab988006a044c64013808d7bc006208e760022608c799900003c80180805e27004494802c080092b0ac4b48016080238312eee080ea20e2e4010e02efb0036008015c5001c5081ce01e30c0050083c34f00017c802a313160003c0a5f5800061a4e5c005208000e30e170880080840fed0002c8802a08101ff000514801e15e938003c0801835006fe080040801ead00979880a40d031000d2044914001808095050049b480be08000c108000c704050101501cfce0000e082148d000e548048080251306b1bc8058082478100006c80328084e0007007efc00042,
  0x12051403780803d75000514804805cc0c001034ebc40020083f7ab00058c80160999237000018800808001d300a348804608035e70008ac800e069ad0003a050004006c08039ef0078b4803c08000952e33448002080077344597880100808db5001098807e0800dd30024fc8024080015b0cdf8c800c024294005c040504003a08008c3212700807808006df136fb0807433b038002414af20006a08004eb0044348096080044f049b6083d40256e80144080165500859082ee0806cc700055480a0083ea9500032480181a280c0084,
]

theorem S0 : RSFrame.seg 52999609000000 52999609997342 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100514410414114500514410555140110515555055514515555414555555555555515555555555555414515555455555455554555555555415555555551555515555555555555555554451555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999608991808 0x0 D0 7576 = true := by decide +kernel

theorem F : RSFrame.finOK 52999609000000 52999610000000 52999609997342 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100514410414114500514410555140110515555055514515555414555555555555515555555555555414515555455555455554555555555415555555551555515555555555555555554451555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999609 * 1000000 ≤ n → n < 52999610 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999609000000 52999608991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999609 <= b) (hhi : b < 52999610) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999609 52999610 RSData.cov b hb hlo hhi
