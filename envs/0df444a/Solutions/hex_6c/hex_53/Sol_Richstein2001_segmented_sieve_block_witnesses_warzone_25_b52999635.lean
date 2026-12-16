-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999635
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:31:09.808923+00:00
-- url     : https://prove2.me/submissions/dab205da-ad65-44f5-8790-8cd5e36e26a9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999635. Every even n in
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
  0x8018851b37d8805808022850012a8803e08df4c008208005ab013cf88050070ee80010089df510000788032db71e4003c05e40c004e4269800016160224001e0216d8001e08036590052bc805c080bacb0005fc80240c0754008e080004904bb40800c0805045000c18804408006d34222a0804e080085d00df1c8010934ddc003810c26400f00804c0f00736486f608083690139a880a80800dd51d50d8802a0b8e71d000004804c18972c004808127df00030c81163e67700066080356f0013248022080170900e0a0803808cc7eb00005080361d1a7c00100801bef00bd9c800c080035b080040f00705d002408011e700a8e4803eaadae800220a897ff00000c803008312400320520c000100ad460001ea268640042080003d08000490a01a1001206240c003e087e70d000040801203455c004c093501100000c80780801e6d006a8c8032acb6d000880806d4f00cf609614,
  0x453b140088080491f0096b4800c19a2d4010e080024103f0d8803205317c0012080132d01793080040807d3b001128801a8e8fdc00280da7b400960800b1b00a1b881c20a17fc028e080bd350028f8800673e3e401161794a0000c080312700a4d8805408001af08003fb00a8a100040802af10007c8800e0861b4700002c8048080043f4d7224800a17d528004408065e3008050817401c4180280080042702c2388114081268f000780803e080a6730055048006080058f11df0880465f214c000e5478d0001e080421904bd0480240817681002a5c805a08009ad0069b880220803f3d001d7c80481fa9f4008a5061f000060687b4001e08009fd114cd8803e051c5c0018080038b00556c803a087755d0000488062080276d0011e4801808282130004f480904e2a1c00fa080040f025140818c08010692f245885940800abd11fb808098080d23b000170800a0f9ef40014080a6b50008ec8096,
  0xdda4440008609dac0004080a87d00cbc480446610c4003ca6f97c006c040c7c00521223d0007e01b8c4005a08000b508000e905664104f8adc7300026025c7c001601b64800020805c77000704804e49103800a0080edf1000ca880b60800883005774804208011d100324880e80803a13046b188110728c68008208074b9001a4c80301411440020330cc4000a08028f7000a20803e04916c0060c4398400e8caa514007a0800a7b009260802208006a300866480061ad3f00026080e92d0001dc80300800097056b1c80401ac63400a8080009d080013705ba6501b008003470604ec80c2080a4750004f080900802fe7011870832251a59c0224081b74b00081480340c2364002608018c100b0f0800c08071f50012b8805e100944003608107e7000510801e08000671e2a9c800613ed9801b8080777100186880960807c1b003c7c800c080d72700017c80cc,
  0x800c91003a2c804e08034370145c8801839bad8002608097d90004cc802e8105d000a4080b0410019a8806a24e37c00920802419001690800408b0143000048807a03e3b401d488f27401560800355145dc0803c080202d08c9d88244080007f080015d0765c100200801445002200805808000df0b4e10816a01b11c01903ca584006ebf9a8000c00802719000700803608202810002b4800408018710012e4802a09bdf8100001880360804609035cac802a029388002a02ce44001208016e104dd00800e08001af02434480606a331c02a008055ed01ce6482620803c110124208008063290003008296dd0001108024080e383005998804c0822d69000e10801e080205102ae7c8102080008308000c5663db10018080049d0908a080981a0a500204080012595df0880c607df5c017408008e901b6ac80040787a4001804a9dc007808011690038c480480803ffd00812480620800829043bc8802e2bc2b4006c,
  0x80a7fb006804803c1a9afc002a081f34b000240802c0b9b2800040806d7b0008a080324d7d9c002a18edc8004e0e6e3c01ba08010c104a6b880601068780008082d643000068801001ff38000e12e0140064180000d543924806ec9ee58004208245c30000f481c20806f3d01c3608004080146b30e448805c08050d500c9e0817a20d09400d80801849001c648418080005902df5480120803c71003408800c08041ab00039080120326f40030080b0fb0002c480540763d400481eba24000e08eaab100003880220d1f940006089a2fd0000488002085ad400120802da90010c080464833e400020800293aa4fb0800a08060bb00387c80c801d89400160800161c19560800c02edb800540236a0000e322d44003008619990000648352080004f1ec300806e0ff884003008005651b244c8010098f86900000c800e0814905002c18801808004637ee278800a,
  0x1b18000063f828c002c0800923002f2480220800a990135a8801a62399c0034086d6c00e0096871b00001c801c08008e9002ba4821041cbd4000801f85c005408121cd0035a480160800089783540806e084ad47000254802e080002542f88880301084c8005c080040700c2b082e2bb25e402a0080010d063c7c80404405a40008086806900019c80160af1d00024039378002a080703900116480420806aa30026d08056587e6c00060802c0f02f648801c07542000060800d1f001104803208003b30c1c7081f008a75000180800f530028208044245bb800100801591006f48808c08366490002e080ac104d4800aa03bbdc0046080048b0317b88086096f34000a5cdd38006c1063b00020aa64b000180808ad10011c080646f0c180128826948048406e46001740864beb0000d880625956b4001e05cff80016,
  0x8009050c4fbc80080eaa3c002a0801f39000f38804008000830a67b8800e5d6694006015cb3c004808018e5009434801e08316e70000a0803c0806bbf01b05880660802ac500081480060800dd5204610800c080016f034fa880300801cc90007e881ce08002d70938b482620800265301a88840409737b50000108004083104b0005888006081d0b7001a1c801a506eb800104648f80008057fb8000a08008dd01dbbc80687acc2400160800c41002f8880260875d400100a87a400ae080064d02976080080804111006770804e023b1c007e08002cf135988801c1314c0000c08ea055000018807408014cb03b9c080d008051490082e08014080cab5002d6880400800b93004c08803208003b30de394813c082b0c1000054804a09b2d80078052538006a081342700417c804208000df02cdc08060080118d0aaa0082e40800a7f13922880cc08a5e001003418e001d0074300003a1515540006,
  0x800f31239484809e081e0890015e8801008001f304f4b88012080024b08002a503cead0008073564001e1ab9b800661692dc018c045e3c000c797df4025c080003d090fe480140801183007fb48058080b087004ee4806c08002bd023ba48002080015b035d70801c080305b00106880ea3e1894048c0673bc0084023244005a08002dd019f5080cc12c91800143295d00010080004910b5d08002081938b000b44803002a544000c08007f717a88c800a46a8e0008008004e104ff608052b803ec00020b55ec70000088036100000d5dc1948036080017b04cc608024216ce800965937bc03341c440c036c086b0e3000204801828344c009208b11bd0000688012080841300cd9c800603839800ba156d9c006a08005116e1360803c2687e8001e0801ce100c4a48012085d1a30002288056bab59c003c2bc06c003a080059f008a908062080170f1105948040,
  0x81b69700030481d23106c800a80801ead004398807e0409ec013a03519801ea08031ff0007748024180000db144acc09e350f00001c5f836800b40801afb0d5de080625a60bc00527f22b8001e087b1cd0000b4814c4fbd94005808003b300fb7c8044080158f00587c8018d7353c004e0800dc705c62081e408000bf1b94f8819a02999c01982866fc000a0ce8e00030080428300078080665502b40008080125f0ba5548022080026900b6a0801e02f7cc004e0801d5d016668800c06eb50005070b670007e020c74009608003fd123dd88082080134f003ffc814c0808bff0010ac82a4c35934002c08011c50026b4801604cbc0007201ca04000c080001d6ac0d4804805d1d4000c0c86340012043a280044080089f095150802a080029500ac04808201c2a802a80805d67000e688012080014b4accd4802a080bf930031708076,
  0x38d264001e080135d07ba68806608009252d5b2c832a08016d90316c88080080b76d0006888054087fe1900002081b0100001d60b000c0821634dc0024080368f00bc3480020816235000850800cca3ec8000608090250014b4801c080dae70019bc801808000ad8edfc480842d30240044080a52b00680c803a08017b90014a08066586044001e0801541015d988056080065305b754804c0802203015c5480540a125ed00000c803c0ab72c00869c5d58000a08000b303908480d808004eb58e96c808408c57e900003c80bcd3c7cc04780801df5040554802a06f660010a0803cc705ae24803409a5c5500000c80240834f4f00027c800e080aabf00cec0803a08000c10d9a1c80300867ced00002480de089c10003e02080c0070033f84001a080098903fb60806c08017b3001cb8803c08006077ac21080547bbba800480816889001258804203d8c4009009935c010c04818c0104533584000c,
  0x2f694400a20800ad90055b880300800419004f88800a080644301c6ec804e08006f7a2c5e88002080041b750e54801e08004b101d3f88030080078d0109b880184c1a9800ac08001b704f4d0805a1028dc0008c53ffc000a08089cf00cdf880b485aaf00042080a03f00039c8006081b4d50000c080180800503002d9080784ee5e0001808202af000990803008031c7000c3080300903607000030800c62b7b800a8197e38037a3188e4004808016bd01ce44803a080016708001af04995100480808b570021c0807a080095902359c8094b1a83c02c0597cf401fc08022ed000d74801a0800c410036988006b60f3c006c222b0c002a0f7f400004221b0800722b9a640014171d24009410c0d40032080024b039260802802eb3000024ec5cc0012056f6800161c7694010a080084186b178804608025e10305f480b6080100f3f3e508342030f8c0004,
  0x8085510002008030080018d080052f00c6210130080049d09d14080140252b8006c08003d701bac0801c02b45800026558340042058180007c0806745001398800808001df00c508805a0c353c001617cb08002608003fb007c248160341f94000203a558003a0817c6b0002ac802a0801835189b4080500b4ce001540809161001788821c0805fe300054080e0038a80001808000a37a6590802e080022d080035f0108cd001e1358e8002c0800335177d6080c008998690000e081180560d0033208012230c74bc800c024b0c001c080076d002e8c800c080092f0206048018080006102e974806857b27c00420810e170009a0800a3158c40066a16580003e44b15c002a080c437004d90800a0800e210e9fdc80246ba2c400e40800445093a2c803e08009a91878108028ad28c00048028a700020a73b10007e0800bcb001f7c817405a6d401320819f9d000cc8858e,
  0x22fa0008808033a1048a50804e080099b1f29b483800802a6b0304f481ea08114c10002a0803c08001390af9f88098082cea30000c8803a080009507caf4802a08006d9002a30800208002a1170eb480ac07788c007208000c108001330311d1003e080078d02786c801608c909b00001880080802f810372f8800a0800a3900704480c008001fd012204809208017e10055408046ae642c0024080b2c300036c800608001c9025da0800805527000364695d4004e6227f8003401b66000208eeda00114081432300336880ac025560000c126af8001a08001f70cdeec803a080120d0712e08024080266f014088804e080122b3515ac8024081d4790000cc802a0800481072420802a06873c003e08015cd02d590805e08007f701a0648218029ffc017230ef4000aa2d746c02440801e2b0f7ca482540b746c006408124b5000834800e0d3618002e027984000c080158f110004801e0738d80014,
  0x800907b8530080420800a8b001d7c808009703c009402268c02c0081692d000cd48234080041908004fd007a9d02aa08e0647000078804a080051b77c924801c08007ed0043ec805a3ad8080062027ed4000a57d8c0000c0800f4309bd1880260800f070202c48004080540d02ef14801208000c70bd1b080080801da70024e080283acb9000720800139080033b062b15005608009250c2240802a045794000a1185480020080017503bfa8812c08006d30749c080e4736c7802280805d65006178836008085a30002988010081929b0000a8801a0803b7b040b6480760801aab0125888078884958000c03af2000300801f9901ee40801e0d1a54002403e96400300800f5b05d8c4801e08013070154208030457a40000e08046d50026e4804c07911c00680c3706b00000480b80425dc015808005a70041fc810e080017f08001c101e081000a0800dfd03126c8042021558001a080ae8b002d2c807e1e33b8006c,
  0x800f311c9e0c802a03196800120947940122425b400444ac8568034608039fb019944802a0811953000198800e3f2ccc002e080017501e2a080560207c4004814fbdc0016080015d0148c8803c511e00001a4953a400d64782600024082166d000348800c01e6c000440968ed100002880160801c27072ce480420800f2906c678802c2bedd0008208004cd04e57c802437109400f2286900010208027c50008ec81800c75a5300000481980fc54404a4682fac00240308b4001208000c10b2288802e08663fd000024805a02dd380014272260000a0801ec700ce34802c0800bf5067ed480340fa29c001814c0c400249e97e400a8799b84003c019efc00321a4728002808004a308e15880060809463000c9c801a267008000a261414004a08036cd00bd70802e080321706249c80ae065da8003c,
  0x8073e70006c4800a5cb8780006082c0bd0001bc8030386c1c001208013d90010688030b2303801b0080069d0b4f7880980d721801cc080043f02d480817c0c16e8001c08004a904ecf0802cbffe580072309194001629632800360de3cc004408011f522750c807002940c0092080035b059dd0807c088de800684ee2b80004081a7f5000ba0806209307e90000148166080002f080003d24f151011003b6f0000a931e6c000c5403fc005a0802da10284d08002d92d24001c029d84013808011154d2af480780266ac01ee08034010068c8812c421dc003a60800dab00165c804409be4c00120b4d28003408016f72a80a0800c09084e1000018801404cf60002a1f6b940010029d24000e08005fb860410804c3928f800c20801e1700301c807e0c8078008408036f7001610803a080026548a92c80ae08002e30087608012,
  0x8023b1008f68801c080cb870010808008191d10005808264970000c08018601590001e38019c001ac73ae0000a08018070137ac802a080149f02e7e8815608128bf00057c80380c154ef00000480d208009fd02e628805e0807ba100a7c48110080660700041c807c08000c508757c800e220b08000c0800fad26639080120800593205bec806a080015b07cfc881440806d73008c7083fe08001c90abbd480760801a05000cd880121a28cc004a4788700028084160f00048080603555c00054bc61a8000608b86f900003c805c080380b0020cc80764c2408000e08025730479d4820e08051cb0002d08072c17d3c003807a6d4007008003df005d54800805a604001279d098005402f5a000a8080037704dad08084073af8020a08001850248a4800a08000ad1100a0800e6705dc001e1a58f8002a0242fc005e032148009c0800dff007800805c08009431aab48834e,
  0x80429101405480e25670c00020374a80002409e67af000008802e0ba1a4002c07480c008808002bd0d03748014083f8a70001ac80400872dab0000fc800e06e39000120800b290b5b1c80160920a00092029abc001806c34c007e0802173008ff08046080263b000984802a080a40f005550806c0936a8001405ad10002809522000200bd56004a4080100f003c5880100802e39021498801a20b5d400040820db50005ac803c7d80ec0068086418f0000ac814a0801ae300202081540804c4b003a6880140800a99002150808209b8140074097114006032d994012011af640004044874000808001c902bc64800a5704680012080d65d001bfc804208006c5021e1080126aeb4c001e5f44b0006209c64402440801fa500102c816a08ff95300001081a431ddb8037c08b38cf0000908012022374002408d63270000248056,
  0x7baf500006d5e58c0056080349700a8988018044338001c0800139036ff08024080eab3002538805a0828a8d000354803808000a708001990349250040080046900b94c8038272c9c005a0802add03b320806011c1a000700e8500017a08030c7015d7483f20802033022ad8802a08058970009dc80b4d984e4008e761130006c0a393801b00808609003ca88032060f1400060803517001dd8804e1dd59c004219c388003c08010e70649d0800a0313d400060676b00050080010108003d105bc710012285fc4002e01d850009c07ae68001208136ab00048c803c0800755775dc4800608001150d3ad0800808000ef02392080520800ae5012a8c803208032e9000f088046080010700e4e4801e081190500261080ce08001b1048f4480be0800dc900499880e692c1ec0262080010d0163c88426080006709b61c80d46bd0a4005a02d340000408001cf43e2288014087f700006,
  0x3b5e54001a4dfc6800240800cfb001c408006245f54002a080360000a080191b009c248014080016f261d248010080a18d00039c802c085ca3100002c8046327d2000020800065080006b03d2ed00360772f0002a242ee4042614d830030436dea80060080338305ad98800e0800b3f0016dc80541c8014001e08030bf027728801604590c000204afc800760471e400321ce0f8005202cd0c003c080089f00804c8060083dbef0002c4807402f6240004178b840014080043f00478c817801a3f4002c0800eb700317c8004080013d01473c800c0811e4b00024c80300802a6b012e64804e08005ab00cb70804407f678010e08c3b4b00002c808e2861d000080803067004720802e037674008008004c702840c81427176c000fe080337f02ae6c814a0226d002142becd8003e678664002ab6a8d80076094021300000c807e,
  0xa010dc00202814dc0058080032900b6dc800c0e723400a2088bded00010880781379b80020080eee10029388006082e740028081f0f300120c80480be0ec022eb8d3a001f40800cbb004ee88216080163d00145c802e08006f758101080a20800b8984861c8042080006504c218802401c0e000060800fbb04e264805c080008302117c809c0f6034008e0809feb003c788140110968000423ca00000e1509d40006081dbf30016d8802408009430025d08082087363700012c801208018e5006318801a08e9d4d00004c80100842c400180815c130025d480183c8c7c00a4080099b00ae44807e08059b3001970805e68ed9401341c1e0c04ae0800ffb003e10800c1b2cb8005c35c4e000e208005a7107ab48060959f9400380a153150000148016085254100030080120437c4003cac560c00624a1ca000dc0df9980150080059500e0b880c6,
  0x80069d01cba4801004950c00480954f7f00000c800c047c1c001e08001f307b9c0801208770e100018c801a073318001695def4003e0275c00120080480100050081440a1818063c08001330dac00801c0803d6f009cd88018098fae5000018801e08005cf028ecc800c080b6e1001ecc80181eda9400a40808e8d000d6c802a174e08001c02d540001e080062b006d8c8024082f74003608004c700aa708012080013d08005d100b61d0018a75194001e08002bd0138c0809c048cd80054080110b001ce080060801d87003444802614a0580004415f80002a01cf2c001a32d09800340494100044088a26b000028800408007cd015c0080121a1cfc002408067e500212480060975d80018cfce88001e01a9f4000c084a38d00012c80200758cc0042206b40002a072074001603a440010e0da63400501a36540010,
  0x4198a40006080f79f000588801401fab000408c96d0004808003e50a71c08012080074f5e3d94802a080008308000ad1214e9002a080a0df004d7c805001fb4c00166e95f80090108738002a080005310287c801e08007d3224a48802a0802d7100705c805a08000b508f1f0802a0e2ca4001a06cae80018081258d001088804008000e908001250dfe790020080b4dd0004888046080cb5900407480320802c23000a288064256d4000541f41a80006086535900003c8014262c9400460f3f48002008068ff00a2e8821c087f1fb000160844a08010c1001964804008003fb09177c801802f3c4003208010a30081b8805e05bb8400660479d000180800aa901548080181b14700012556c5c00121ae21800180800035d48ff8806208009ad0053d4813e025c18002e0800095080009d0aef550006080006d08000efa3d131002c042ff8008812cd98005408166c10002a080360801cf90062648038,
  0x80060703a7a880540908f0001e7c3534003a080a829000b40800e46c484001816841c003c44f3fc001802f05c00420800425608ff880280800097020bc880420809c5f001704804e080187d09d8a88002080662900263c8018081506500146c80660827af9000488805e0914d450000248044076c1c0034070adc004e0de39000f011769003261e59d404f0023e8c00020801d6301d980800a080003d07dd9c8012080b9ad0094c880ec080336b017d1080f00eed5000480800011999d008046982d1c000c02dccc005c087074000605a988000a5cefa4000e080f4210026c8803a05b1dc0030080224b075f6c805a08001e701b8a0800e080094f00ab948004081dc5d000bdc801a0800397239258800a08006855aef64803c413604001803d314000601d7c0005008134510001a085a008085d50008e082522298940060080518f0141ac807c,
  0x182d60003c0803f0b0015188014080014b08003f104b281005208026ad00b88c80300602ac029c080bed900703c812c083d6402c26ec268000e10d86400840d988c005208000ef10e360800c0bd108003c08007db016f50805473843800f2082a025000064800a0806779015db08018080015d9fc240804e12a56c002008008210151cc8058a36af4009cbdbb14001a0800329080038f016689004c0800b11b13ff080f25f7e5c0160080062b069dbc818c080d44b0029f482ba080085f13eb8080c0080009768150081fe839c44002a3f5ad000be080101f028af480500800c91001354801608166690000a8802c08012312620d08010080001d0f279080069b696400080800dab0030c4800a08020330357c080aa08882d30000a4801608003590ea240803e7c8b9c001e0805455029df881c0080823100043880800803fad00c598802808021a101a5c88264c1fa70040e08049190051fc80c80762340096,
  0x629a40028081a8a50017948030080038b024834801e04c26000080808981009830801c08000ef0267a8804208326a5000084800e0822b6700008882040fc2300286032d84002a0800acf0bc01081048d1958003c16a630001c052a5800300810f690024788024080008308000a76846f1007e18a77c001408d915900001480226c3b28000e083e71700009480240801c4b04069c80fa1c3050024019041000a827d56000b4080010d0119e88014080006d1021f080060891d0500002c80a80811ba500018480880801d4104682480860e024801cc0808b0d010d4082068808ec003601dd380024080040989f08080900800025060da0802e1ec3b400720f1b6000680800757c852b0808e08008ad00dd7c809e073be800c0100b0800a8080061100be18800408000a7080013947cb2100980c2750004040449000540d65780110147b1800960a985c002e,
  0x803e570176f880188df148001c0cdaa000c007bba0006e76922c005a02347002b2080642b000c74819c0907e4b0000248068080c4a5000314800a080044f0067b0803805a4a0000608029030b3ccc8052093632d000030806007f9b000ba127d940146d9c970006c2beb38003408008ef56577080322769ec003a0d8558020a2d23dc000c2f8494000c03b7240014080625f0043cc805e08011c5001650800c456ca80014080085dbd6230804808ba98500002080341c3db80026080292307fdcc804e0800ad9003a7080406babd000d814ffa000140808365000f2884b4087aaa900003080c220eafc000408009a325d6948020080286700083c804202d64000de0ede3c00a2085acf500004082d60783340034080033b0315cc800c08000a302b524804e09790800240808fe1000930804808004c72cbaa0801209abcc0038,
  0x801a7d00bc3880c4030a80000608000c7012c9c8056086bf2d0000c88022080147500663c801208030b903a6e0800829d970012608082850124b480783c5e1c00540838557000074846602cb200030080955d0009c080440254180034087278500009080303f5f70001208003fd3835a4803c0813c7b003e4c801e08017f522f8d88098080060d0094e8806641e37c008a1ac1380058082fc95000108802c148a0000e20816ab10000cc803e4a0ec00082080263f00c15c80087c62d400ea064f48002e0800409080061100933d00ae24b8e0002602bd2c01fe0800679009f88822e03518c013c0988bc001e08001070ef508805408004eb3e02e0803608000490869f4802a0803199002a6080a808059ed0010b0804808001cd010f80800615adc4000e080006108004090385a9001c080015d08003550469e1006e14fd2c002413a26c0018080082309a084804608b26db0000c081c40213880018,
  0x8103370007cc80cc13d80c013c0f4584030608bba8007802b2a8005608000bf0800115052dcd0022036c7800088104e8003a13fdc4006601eca800b6162464004e0800fd303a5208054080529d01e7e8822004bf4801e2094e1c007c0802d1f007c5c80140829341000ac4803c038b5400120800aab007498800cbe35e0002808008510215d080ba080025712cbf4800e0317000054080e6b70038a880420800dff01024c805a05aa6000421c208c0046099750003c080135d0c28f88008058dd8004609300c00920808dc50008c8802e08158c500047480cc0801b9d030954802608002a11ac668833401b9f0016e08057af0280bc8038b58f94002408000f109b35c801e08029d500d2a0801233e4d4003423a3fc00440800d2b0012448034080b49d001194803e15b66800b40802285001c0082040289a801f6a54efc0002,
  0x8ddd9400f27f0f10001e0803f0b014e6c80a608007d30063488020022cb80054080025700ac6082265f5554006c0b7c5400740801345004bac80180805bf3004f848010080fad9000cfc801a080069d9ac39080180311600070080015d00ff008032187cac003a08001cd08002410600a9006008000350800097070a89000608001c108001f7066955000e080092f01ec408538aee6100032080023b1abea4800a280000534c128803c080037101f4a0808008033a10040a0800486158800500248c8008a0804fdb001e64804603469800140800209042e5080040800679022a288042080ef71000a14800c5f0cc40006033fc000680ca790012008015910ead3080e40a8c02d00000880640801ba7002fa0803c0725b8001808001e708001fd0120d9003001e618004408003fd65ac108018026260001008005f3004440803e082f1410001548028086a9c100012c8048087c4290000e481388b1b5c009c0800f170069b48044,
  0xb160c000e0849b59000058806a27072c00debfab8800981d3f78006008002a107073880f40800755004da08096080050b2de4b480240801021002d3c805a08005b320ce988242080548f00c70c812c82bc64007c0978f0f0000248020047ddc00220800a972fc76080320805e45004814801811cee400160755a0003608037ab00126c80540807f630006b481040800dc901d56c82a641f758000408018c70b8890800e06a4fc0352085f4f700009080ce080bbdb00020c807c0988f6300000c800e4c7bc0003a0fea240012079668003808248630003f8800471b110001a084819700018480220800139011b388042045bac000605c8c80036080161b13a0f480aa05e4c800a608006230c3924809608089950138308020224cb00010413910003e1d7914019c080229f001614827e08007c9008b608030033500002e0829137000444802ca63a8400ac,
  0x2b2f4052807b56c000624d01800100800d214678088032080e129000bfc801c0802e010056dc800608000610f5f40802a08007d30026348096080013d3c6540800c08033d3026088802a660eac003c4685dc0186085023300015080061e3b4c003c08008cb00549c804a044ba8003008057ef021a18800a0401f400120800823001fe0800e0f2824004e2fc8480012dc738c00220808e7f001080803008003f5020820801a025664002864662c0066b388f0001e080440b00198c856c08449c900046480ba080d21f000458801c0800e9b11b350803c0805d130112f8801e08004fd9603e48024a9eedc00684a4424008a0800eed0036b080300801b6b026710800cc27d880054085d3290001f08396080002b06cc94800608093d7002758801604734c00127878a800240806631001ec080a42394680024bc4d10002270da84000c080de19001cd48078,
  0x800fd109ff90802408001b7036ac88042087248d0000cc80a8084c68b0001bc8002080010700f350828808000c50800139020fe103900807a5900614080280802fe7000570805674a82400180800ec30a924480281662e4003c10dd3c003c08077e100fc9c800608020b10050288012080091da5f9b4800e50427800280801e2f003918806208062d700071c815c08028d900f7fc82280800c070e072c80220806a4b00cf1880ba0eaeac00180800a9303ce6480a80801aab0009cc80201060ac00760d5af8004201f494006e04fcd8000a08bfe6f0000248020086247700008c81a20800edb00ea90805c0802a9d02a69880dc042360005c09c4ee700000880120b2a8400a0cc56dc006cd78b0c005c149eac0004080327501544480300802ec10006848066313140005a081f7450001448008084328f000094801e080099b005bc080060803a8700776c800a08009592ef9208096081d18b00009c80ce0803469001448817a,
  0x8038470648ec80160801e89101d008012dda11400a40ef3540010230c640032099c2a700001080160808dcb00f474801802334c003c08112210012b48146080017550d070837208112b100464c800a08034af0114488074080153700eb90811405b9d8040c080264b01ec30800e08010213b8f34802e7c4778004e08000e50c6504802001b364001608015c13241b080121bdf1400300c1d64009608265b50000608032153a640004747864001211931000500250d0003a36b8bc00320802065001528801008065a1020388801e025c140014080746b00a2f4801c0800be136a56c81340800c830070948118080079f0e2fa480da0ad1d00048511e40003cc1af9800e4080008b313880823a08005c90161448004225dec001e08c0fb3000018802004eab80040054be80006080009508000c10ba4754132080015d7de7b88026322b1c002e0bcc100030,
  0x82a80b000408804202990400f60ebf6800120805cdd02915480a8080064d00486c808403029400202ec3dc005408031030061ac800c0386bc004601ad6003a40808065011bd8800608008a500de748084080856f00718480460800b0330f7c8805004f1780604080007f08000972ce2f1001808002f902142080063e7bdc00440806f9d0153d480220802f1101eeb8803e080276b0c587c805808001cd00e3c48020191bac00420814ef700066880480a0c88003a0320dc001408005cf03c514801608003fb005ac08044085e0c70000c880161776e4000c3a2504001208000a724edf08012026fac01e20801df900b378824026466802b65d5874025e080007f08001cd032c41003208026c3000ff4801608013eb025cb0800c08003a1005a18805002f9d80030027178002a0802b3d0015d4803a1d8e9000300be29000c89dab60000610fbf4002805424c002c,
  0xa70344003c083c0590005748034179904001e08000fb0e16188084084a6530000308006080002f167fdc800208000f101810080180856d0700011081aec8c1540050080115900bd64802e080002b2d45d88066b03154001e08029830034b080d808010f3039fc0834a08001d3038824812c0809af30002e4804026d9e400062753580068085cddf00005881f20803c0101eb44801208008db013e70814e08201d70006e48042080f9310028508090080bef9000150805603e56c00d208a8e000480811eab000a9080600802d6501af5080ac08019b1068ad8802a025bcc00062d9c48000c2088c0001e08011a50050dc8020034c64001e0801607001918801008a141700001880ec08250b100029081d40fc0e803181273b802d408003350331b0800e09f0640088640764002408001bb008b14801408006d9043d0c801e9b0408004c081ba0000c08009ad332f8880560cddaf30000048022,
  0x5469b803c008000e30196a8833c0800db709bd7080280800373004ec080c02ec14000387a6f90004019101000b0117a90008418ee5800b20800d7905199c804a0800d4f891670803a080ab110005dc800e08005db0b24e0807c4ad9a800060802ba502046c80244da24c006233de500010080004f52491080063a3b6c008a08086ef0157b0807208005c90a4d3c809c282fb4004808006411ba92c80500808fb70028b480282384940018080108701a0ac80381e826400780800c4143d08c80721526000042434cfc002208000c5080029502770900da9023d4008207ae8004ee0282f4002408000e90a96b4807c021f3c005408011ef015abc8014080014b00b3cc8078526e6400e808000c10247d4800e0800a390dd7c880100805047000f7880201007d80042add6c4011e09d7ad300001880140887e8f0000d080fa09a404004226ad680062,
  0x11d1c8003808003f10d0108803c0801f7b000d30801802aa0000ae198d24005246d40000b4232db8004a0803c710004ac8016083343900007881fe08002ef008a848026042170000c0927da50000288030777088002408230e9000e90800463df38000c0800515080610803e2856c4000a0800ae71b8e20805608034af006d3c80c008009350055dc80fa080003d22b00081d612adcc04560804369001b0880ca2246f40026095c5db000028800c080012503f970800a098be2100002480140804d65001b14803a02df000030080026508002dd0083a1001402d5080004080507101d85080120c6444003008003550c8394801e080096b00b670800e082f0750001348066136318019e081a66b0023248036081c7710003e0801008003e501830080fe0cbd74004cc34fbc00600343d40050080179f01d5548046340c80006c08004fd028728803832a92800160c20c40002,
  0x7aed8c003c1278dc00780457240048080184d002c74807045b6c4003c0800593136fec800808008830026d480046fc894006c080a9bb004c74801e06c94800d2020e8c019808000651184c480180800623015c24802c08fa60100004c804808069d300c01c809a083857b00064881f4080072701291084ba0dd8440042080a4c3002508801808059f5000b58803608003df1cb66c8014084460500048480f0369d0c00180802fab000914801202008000720800a7f00b1c4802806900c00540801c0901cf8c801a02437000240d26680058a7a8b800560802a010c6bfc80580238ec00262a69d000125304a4005a0800e5d006c88806608038c90010548276080015d080017b0152c1003a1330a4015608012370311a08078907770005a08002cf1d775c805408000e308001af01bb1d00ea080048105580082a008004a90030c0815e0819111000154803c080345500044c801201a1980028,
  0x37ce9400060803b5f000dc08054075ad8003601cd8c000c08001d319193c806408103a30039e480020e4d7801026fedd400160801fa50d9f3880300b245800a40801c81000f708004080283d010d288086080fbc50001c480b40e8f34023a5ac88003ee08750bb00006c800608007cf0041e8807805dfd800bc0801073034e70816e897c14005e1bec88001e08080ad0036548056596b1000280800b5d01dee0807815075000480802a13041820805408023ef001ea8800604a484008610d7a000240800e271439a8801808044ab00035880040843ced0004208084031f38000208026cb00a774802e2145d80014080015102c270804208037ab015fac811e3acf50008608019c701681c841e080083f0369d88014083ad470001608004080115f01bd08804205c0c400e007150400580808c8f000c6c8026080191509ef1880240807a1b009a308072081f12d000b3c803c,
  0x4dcd40002401f7980018080279d000a1880fa0805c5102d714802c05f36c001608004eb01275080b6080067900b7a4807ecd7cc800346d99800020080eaad0001c085920924c9900002480540801e2b0060fc803c082662d00026481be080024b0f06808070080015b01b12080026b43bc00100826779000144803edb0b000004080013702071880d24e3fb4001e61e318007e239a9c002c08049690050bc807e08001b10090388054090760002408000ad01e4d880040800eed0490b080120801543017814807411fe6401ae09423270000188020024ce8005a0823a1d00044c802a080dd870008e0802a080074501ad448060165d3c010e075ad00034027d3804f2082fe690003b482a00804dd7000924801253e8c000140811b80016080001f080015145f5c5004a080019167c29880dc598aa000080c8770001c80fe08002c080004f0800161081a01000a0a74eeb00000c8050,
  0x8280d90004dc80180800b2d00221c8094080100f0152348032080083300b88880340800059130800800606c924007e080009513aaa8803808010c12c2478807c080909b001170800602d1a40012cd2ba000b40925383000018815073258800b0080083f00cb4880e808023dd1174688014080db23000200802e25cdc40014080b567000184802a10bf580004080071f0166e0802408001010aba6880c20800b7b05f044812a100004f08000830d470100f208015171d831c801808054fd015dfc850a0b6d38000a08003b97940f4803c0222b4000c08014e7003714801e0800c41027d08800208009a341f38c806c0463fc00180801e4f007f64802e8b1910001808007570033608030877e00006208007ed004c54800a0801c450009d8803c0800035054ab0803008079d900f5d080c008001f700f69080b40801ce11263a880480801c4b027af8801401aff000940805b4b000ca88008084cb19000188807208005c90029b480280800d2d03b3f48002,
  0x74ea000ae1ae30401260803b8100fea8800480d6f0004e080055d00b61c802a0800fe9447480802008000c7080020b01b2c10010080017b08004930097e100a80806d25000b10800c0806c2b0120488018082b89d0000a8806c080032908003b3007e3100240802359002118806e01b6bc00a60c72c0006208073bd000364804c07d6ac00180802cff01bcb48080336e5400760800a6fc570a8851008196550025988042080004f3681848012080135700cf00801a0800af304a89c801808023b10041d4803c46b39401365ef90800a408005b300a5d0801e19f22c003a917940001408003590144888048081ce97000f98806408001df04bcc08020080b15b00020080640344580012080264b0051848006080668b0166c8805608091c1006014803a095f2801142800003dd2740814601ac24005a080114500878080d6082101900033c808608001c1018508805805ef38004405d1d0043e07e3ac01860805cbd029eb88072,
  0x80025101e60883c0080624b014108834208009f708e8ec80160800883003678807e1e4e84003c0800d3f002a6c808a0347a0000e455194002808004075cd27c8030586e840036061e48000808010a50105e88028080157d0080588042083b2c001877d2dc00b402aec400020806a93007e28805e08089cf000c3c802408019a300ffcc803c08052ab00156c80060800ad9be46a0803c0802fed06bd78803608002a103cabc805608015670743b0801603ef040042180ea00020b69ae0003608001af08001d30fc9950006343618000a08003a97521b480d40817c2f000544815c08bb14006c3ce22405ac089570d0000dc800408001990a0fec80720802ec10022f88006db76ec00b40812413001df480320def4000040801d71003528801e08009590044f4803c246b4c0024c16d04000e08099290025a080220be83c002a8837580006654ce4003e0761800030,
  0x534728000a0800e210010448056377fa8019c08001eb09603080d811bc8000d408000ef03ba38803608074b100731c800402730c002c19a8240012086eb010000c8800a08001fd00e1b4803208001a5ad6470802a080b8f900167c801e3fc22000300def80004e01cd240048080046305ba2c80580a55f4001408000890800097037115007ecbac80015a9bf9c40090080014b0d2edc809008005db00d794803808035410443748268080efc30001a4846a08789310000c8815408004fd06d8308048083a33d0006c080500801f4900f620802e080003508003730bf8a5000e0b1818000c919390003001e7f0000a23c5d4003c02a294003e0804d4100036880be0804ed10011dc8006080141b001fe0808c5d5a98009a08011a10020dc807401ba940036083c1bb0003808004080012554b56880500800047061ee8802e0806d7f0091bc8008a68bec002455114c006004f3240126,
  0x14e9680002556544000a0812e9f00012080a41878b804c608018b905fc1c8090080159b16c5e4806e08010a3002650803608006fb0047e48204cb063c001e080a7650002e08004bc5698002a34dfdc01581437f4002e080241709c4c8803e01e4b40046c2e1d00012080003b080011929d11500200802c410009048028081bae500060c800c080790100024c806e080e1bb004fe8807c08057ef006b1080140811645000ba8807c085c2b7000150808c08fc98003c0800cc727c5608034144e2802c00805d3d0003f88022082865100066c8120081075d0006cc807206765001263dbe4c000c08008f510f2fc805a08001330441d8804a080c8ef0007548006080768b0002a88094080007108000a31273b100140b49c8002e75665400505e583c004208001cf01a608802a08007ed01195c806a08001b761f0208270080977f00e040802608019db046ec480280800bb900b3c4801403cd3400b4107c8c0036,
  0x800cb5002d10800a0b730c000608007b5005a3080180801e2f183960819a50113c0208080293f0181ec81d60842c770003d08028083e73b000060804a738134001008012bf3d77fc8020080048b022b8c800432349c004208004190122a0800808001df030b30807e41b3cc001c0800757008f6481400802f81001d2c807e264220002e0549b4000e2280b800820814ecf00032480180800095020124802618e8b801cc0801f01002c10819a0800481cb553480f45af8c400542dd2e4000c080009701c23c800e0803925036a18806c08000250ac0c080e408c9029000028803a08005d1396bf4805402c55c001a0802c5700c9c8807e032cec009a0856e5d000138808411f670003214baa4014808baaf100006c80aa9a9fa8000408022670536a0801a080011b45d2d4803c021d6c00700779ac00320801b5900271080220808663009b0480600819579000294803c08002c50e1ec480de,
  0x80035967bfd8801e080edd7000474804e0ad5b0001e959e5c003c080007108000a7028e55002c080052f46d39c80121df06000f401f4e8004408018b915dcf0806c0800e7103ced880e80817ff9000a0880d242cdbc008c0cd4d400d005e8e400905eb51c0114171b640096080069d00f708805c4a38c0004e08003350a6c348148080002909d794836c7b70bc000e080062b02ede080600e7be0003608724210000ec804c08020ff0523d480182ab9c4001a1dba38003c080044914f20080100691e000322c2d74001232d148002a08016cf0aadd4800c48f3bc002a6fb3980082080682d00036c80260802bbd0049188010cc64c800d2080024b66f894805630765801f203582400420800617002e708004191cb800140801d21031cc081420805e0701866c814003a93c001c1cb8f400bc0b1cec003419614c001a,
  0x80132d09adf4800c8e647c0036080048100463880840800a810c189080683323600004081a25b0000d8805c175de000160800cf72130848006080ac5b00d12880540800251035100803ec988fc0088d0c17c00bc22e58c01681e9f0400ae08020650017f080a2bd016c000a7600c8015e08097eb00695c80e406f44c035a08007790602c0802a0809cbb008d8c80c4068634005402e70400603e72640018750d44003c080c12b001a34804e080041b04c8d8801e080146b0075e4804e064560015601a0f4012c08842c500003c8084080030122cb548050080062f08146c80060801655002ea880063f74140042080002b080007f625d690070080019901294880962d11f400ce06edb0002a0823ac003c02353c03ba08006f107691081c00806e29015750800209a887900001c803c9da14c001040c6bc004409f53c0018080150b01ee44803a,
  0x1239ec001c0819ad5000ce4804a04895800c6db84ec01de050dc0001e08043930003fc803291cb20001ebaefb400400fad1c000e08030590063c8800a15e0f401041086f40010080489b000d2c801a2aa91800220803daf01dcac80080803bb9000f34811e06985800c80803b1b0004b883601ce9380120061f5800280800c6d00958880b6610504002e08000950218a0806608003f500f4ec8050097054026a03a9a00034080049d00d54880263713b4001808da04700004480ac0805ad30132848030080a4ed0003cc800c34a664001e090682900003080240807b01000e88802a08084230038948006080110501981880180802c810918a88030080010f4e6fd88014080029501a4508012121744001e08000a316b37080b8052d4001ca1457e4023447ca04017a082df130008f0806a067a4c00b008006495b7e3480b20800c910c6888801e,
  0x8023d500532c802e08070ed001ff8803210591c00b20800b296371408020060200002471dc98003605478400121895a8000c89a650001e13e3bc00360801ca51c2148802408001bb029de081d47d4208030008000b307a00882a6065f5c00100460bc003640e1e0004a080bfe1004864801208014a10319488034261480004e59e1c4005008004cd003764801c08051a300069c801e08003ad06b730802008118c9000550805216d82c002a9912a8000e080052903a2048046081e67f0003f0803608002ef00699c8002080064d002d8080100800443a1d420800c741798001e257d9c006c080637d001af480da79448000820803e41002cac80680802a89003064824a32518801bc0800125121b60836602d4140032c2a8b0000c682e88005a01ba0c0024080201d005dd4805e06e16000140800277010988800a080169f0bb9d48008,
  0x12001800240805aa1000a80805008001750427608090080006d045ac08048047ef00004d80318000e0801f4900e7d480160806e77007620800c170f58001e0800fd10a5c3c800c02132400120806fcd019e908372046b9c001a0800137084698801e0801d7b03e7c48012683438006a0800e8f02109c8056021098006608000fb0ac4ec802e080049d4e4ef0801e3acecc005c0460b4002a1f60780078085a773000188814214208c006c3921e4000276dd9800061607740018080302301cc94803a080064d9ae94880744883000036080017b0679c4800a080052701c3808050088120013c080021d025668822a01c2a402440325d4032a9bf0b80032080926b0060ac802e2dcfd80038100005305d9c880040800ab505f70080c0080007f031380805a08012df0142bc804e1c5b7000420802069001b248074227d4c000417ba1c002c,
  0x8008dd0032dc800c0802e1f001a64801a080610f00040080160800bc3003d2c802c089e5a9000044807c0801f750ff4448056096308005e08020ab0a230c8042b30058000601e56400aa080283d0022d8819008000131a7e5880fe05c0d40042080ac8b000668801e083ba1d00008c80282a312c005404187400140803401004954809608002e72461f08046d1c934004437df5400a20803afd00690880c40e439003c208029830656fc805208031f700088880180be2180068147c080048072ff800767fc584002a08001df0f95e880180804ac50154f8802a0eb6a400780820f93001554813a0a1b8cd000010800408032cf00f5b88006185ba40018aef4a4006e0800aedaf49508072080177b13a0b481fe08021c7000d3080a8080048b028f00806c08036070090288046254f640060080073708fcf480fe0578e001420811c0f0043448090ca7154032a0800f6b0b18b88090,
  0x37bc2c00240805f0900283c802a08000e51df1b8801c5b4af0001408054df006568803604cc1c0024839a6400b831efcc007238c40000d4080040710443880720832a31000164804e08080ab0085b8806a02fe74000c0800d81195fb480a827210c00d40820f05000154800a083ff770005a08072036b94002c080470f0039d48024080156b020e34801008006d900f03c80a808017c900f4d480386eebf40018080f44000c080038b16ebbc80460800edb00124880a2080020973b20480440951025000014807c080316101d4e4800642a608003208009e3004c0480f0080d94f0066948058080116f0024fc82c029aadc025e0801619003ec88010080220f0e635880125a5de400140807e71000484808408002c508109482da08003b92392808012a59fe4002411fc1c000208000950b4f50808205a924000e080057701015080c408002d70146b8802008000c508001df06f2a900a6080038b01e06c8048,
  0x8123df0009a8801a0805ba3001c6c82ec819eac045c080544100051c8014d3477c001608002b3031470805c7c95880042080012502c174803401c5fc00300800eef162e94800e0800b3f0af1f0806608072550071e4807e404c7800f00825e370000c8800a0a0104002c0802b6d00acf4801006203400320800469005f7880540505300024096208012a046d7c00320b8ff000100803e6300081080a4080023b0800259055049004008bc035000048818c0800d018a61b0808c0a13480022442efc0050080042d035ccc80de08072d70064d881c60805e8b008ab483080800c0b0056fc8046225570006ea4887c001208000df05ab308028080232907ec6080144b7b3800460800dd5016af4802a08060730103c8801411849000400800223012ab0803e084853300006483040800989001d7c8030088cd4018008666eb00015c8006080110b001e008002080236b00d744801e1450c000de,
  0x8000a77a0b9c808a027e20002ab8367c00be080052901deb080301ee5b000b408039ef04c7e8806c08038c5000810801408bbe7d0000588040082801f000a08804203eebc0018443bd40002afe9d0003a01a55c0008066184008211aa0800aa4c01e40036080059500a148800608018d11291848054047074013cbc14d40008080015d550bec80060801e6d032cc0806a08258310000b481a60801e4d02a46080e4275498003008116dd0001488408080035f119c98813e0823b2d000374801638ff4000a80800089052fb0807808000f102010080020800b114aea0c80162b4eb0005a08007c30176f4803c08006f10200f480060807e43000a68804a08005ab00677c801c0930b1300003c805a053a480002021a0400d20807d8f00dc1080420c5015d000004804c2c025c006e0808333000428807c080062300df80801e3356640138355b24009801fa0c002e,
  0x8004eb0158b08090285490001208003291257f480be08d150004ea2993c0018080881900036c808a0aa610000272566c000a080184301d5f880440803659013c7082221422dc031011fcac0026080061f1a5f40805208a4a4004e33090000b4100003dba50b8801e2e2e1c000240ee98003c0c72200078080064d0030b080060b906c00fc06c19c002a080472f01229880d02b414800128b8b040024d9ffd400d24bec28000608017bf004c2c8036029fd0009c1e3b88006e0802a1300fbcc807809dcc400280598bc004a08075bb0086f88010487c6800a4080337f0108a0815c075fb8010e0800f4301df2c80c608008e93451c081c0064ec0012604f32c014a01c860005c066ed80040d96c38001408003d7059e0080c008000b50f1b80803a130a34001a08ffa80012,
  0x80d493000250800a08118130005c4807e0800035176580805404b3d80002080013d00d3048022080c24b0007b0802c0d2e1800ba7cf77400a60423d801520768440142080024b0825f08140cc0fb0009a0b1894012c43e5dc00680641ec000c080016705bb1c804808602f900011c802e080c72d0005d080a40819945000328803c08008211d5a50806a038f94000e1f09c000480800e8f04d87081b652efd400de08016db000ce880282496d8007801d7a800360236940018080018d7e492c801206781800320802cff06c4948124086caff00017484f4080445100044c800a0800709a0a0a0800c1000095066ac880140800e75000fe080520807dbf00075c800e080c1370007a0809c080364f0376588006ce525c00340b0b2c005a1fe600002a080052f01b09c800608035dd005fa080720aac6e900000c80260385d00028080210d013da080a86834900050,
  0x80031301c0b8865e0800eed003984800604eb1000260832b6700005c80340848e3f00003c8086080118107c570801c0955f17000018801e078ffc00803d20d4000a08005991d2ba8800e12475c001c042b7c005a080e663001b00802a083beab00009c800859224c00a008023e300e8d48012080008b05467880263e8ff4004201e3f80082484d940032080024b514100801007332000bc56fe58001e0e6af400ba2f112800100804f2d009498801408002e309f2908072080310300a86481780244140102bcf83804aa04ebac0048bf705400380800e5900bd4c801e061648003008861650000f8801e1a017400781e2b04005408000719748c4800a0870a0b0000c0805609951400a00803d9700042c80420c47d0001a080c0ef000154800a080011b0c7f3880140d80e00040964020000e04aa44002a0805e2d000f508030,
  0x807c8101495c83a802110c003608007cf164f088010404a18001808108b30003a8801ea2adc4002a0800d3f53ee188008082e0a30005a88054080a9eb004e808028080051b377c70802a08001d382e5dc8030080f373000114816e0859e00014080194900537881260893e9900002c800a08000591e20e8806e0803e6300709c809408000e5080052f01836d006e0f25a801360849ff900003c80a83197ac004a08008bd9bdbf8802e08000670800281252c9d008c93e3d4014401ff0c02a4031e6c00d80cde54007e08010390f976880140bb4900076577e3c0024080003b08000ad03cb6500423d8fd8006e08037f3041bf48048626564000c0dabb4006a3ebd40000e04f6fc000a0800371009e10809074dff0007808002690e3b8081e20800a1f68dcc4811808004eb139b9c8012815748005c2f10700036082f815000074803a080013703cd5080260836bc00120872f770000208024,
  0x125278005e080021d00ce6480c8083d9810000f481b408008a50044ac81880800ec303626c82aa08087b3000420824c2b06080002138ebc0006a129a8003008077590077788024af9670000608001076e099c805208029bf0007e08006080144d001044802008000532759d480721a73d0009a0800e1d00ce9480241ef414001a080f3c1005f0080549f749800f607ac9c0030080064700272c803402fe2c00302abb1400208ed17c00400821a0900062480e6080722500a1c883100fa5a8021608001cd47dedc810aa3fce8000490bc1000420800b6f01260c8068082ca910009ac808a496808001e080312700d87c823e170550009608000c108003fd04c4f500067e4cf8004a08771d900004c800a021510000603366c002c0807b9b00254c803c0801835003cf4801c08000f10155dc801e2b8c000014025b6800a804f08801c2d7efc40198,
  0x80152500386c80520800035080004f0c87c1006e5cbf9c004e8a4948001208002e302047c801208012b908d880802201d85c002408045e3036d1480a4080160700536c800a0800137060d08808c08016e1000b808096080690d0056ec805208053b90028b0801a080092b059f74809a08005d10121c8800e099b6c001e080010f08001c1029cf10028080767300c060801a58ad140006080d9a9000aa081ae4f8bac038c1e7844016c1f0044021808024bb02e18480040804ac300105c80422e03080090080546d008e9880022749dc005e08000bf02be788002080027700d084802808009430030fc80aa08008270022108036082e8cd00013c801208066410002c080124ffde4004e0801fb5046b8080be08000fb015f24801a08045310096708012083aac0010080ae6100075c8066855fc0003c084e14300007880a80808491000a98800608006fdbf811c80320800b6f00ba88803c080008901e610807c08228c70000d880c20b90a4004e,
  0x77d3dc000a08002e7093c60808008006d9007160800c03f458001c08015c501bdb080240801d6909ff78804e08008bd008d0c804e080004304dfd080cc080c71b00049884b07680a8009c08005cb02b3e0815c083b6090001c880c89c53a8008e03762c00720801bf708b0c880aa036c44007c08c9115000024805008004ff003464801e080668900067080360815b4004208001d3862480800408045ad038b9880380800043080017f2962b9002a86bbf4002a0810ff70000e080482696f0006c06d978001c0800371048e4080780800bcf00519080140818695001a188004027ea00032080130d0ca0b4801e0e2000003606aa4400881414ec013208002515121608450c1c68004380800ed1005c7080140800a930027c8801808089c300b4388004080d2110038108014081fcd500008880160f4eb4002c2d18940022080d631003cc08008130c9000120ca39ff000004802a061dc8002a,
  0x8074dd00597c800e3e80880078081388002a0800ef9003aac8076024588002c052e2000300800b1b0c4900802223be8400680801c330012c480180800dc925424c806c3efa4400120800493045440800608006470237ac803608072cb01535880040804e350063c0802a2feb9c00600803e77005ab4800c6c792c002402954400981bb78c004e080b00002e4d4114000608019ed204a688032045e5c00120800d1307bdd0801801d260001208077c501034c804e03262000060b2acc0006082650f000d488136080955d0016bc804a080c2210027b885d00802c2f042c888102096cfdb0000148004082b6db000774802608017cb01a990802e09fb9c100000c800e167f6801cc08008a5007e0080604b0e40001a080815900a874802e080089f0a47908014080096b019348808a080591b0050748034080d1170004ec80300840ec1000084802003a2dc0004083e0590000548038,
  0x13301400440f38ec0058066f6c01680803e0905c97c80020656200012517bc40084131dec0046a61388010e0800e6b1b8c4c81f4041bac02dc114e0c00100839640026128840003c082893f000748800a080027701f1c480920a57900046053454004e105f78006602157c013a080012507053882640801a8902b2a0802a08007ed02126c801c0802965081f2480125aa170003e08000bf07a7c4803a08000532007c0801806429000660801c130060fc800608015970017e8802a08032630773348066070188004208000b5027eac80960800463012e58800c08072fd00327080b02880b00006117a7c003a08013f9001cb0803c1af9e80104084ef310002f0810608000ad08003d101842d0012080f403000840800808000a34648d0802208053ff0041948078097a83300000c800e08001611c9f60819008325c90000c082460805701000b7c837e080bdd1000198805a,
  0x653b24026e0801877107ac081c20b62740090080006d080013712a8e5000804a66c000c3f268c00120814959000bb080240930159000038805282071c0012472bc00024a18ff8003008055790036a880c00c05b80008081d9e1000778802a06150400280804bd9005e14801e08007b51e5058803017b96801820801591000fc4800c080f8630021ac8028082002700012c808c0806d9300503c806432913c017a080091d4b9408805a2354dc0066080013711c718802c0c359001680809095004a2081f008000d3d83d80818e028f6c01e6080299b017b488022079efc00200800745038e648012080019102dd9080a2080051b90ec8c801804a74c004c0806a0700065480180800cc7031a948024080083f38796c803202b688004608005b300b61c808403207c0116068c6800d009a0fe9000018800e064b4c0016080033db67ea0800e01bba4000a043fb00042,
  0x6552dc00580711540048ca356c0018dc6aac00140802ce1000e0c800a0800469003b4080026adefc008e0808335007320801a08053f5001ffc8034080142f25ba5c802a02235000260804a8f02dd348064080016705b0a4801e080044900f960808a080016f0267cc80020800c250095d8805e08001af008ed480784fd7fc00f808013af00293c810e080028300fc50840e0809a2500751c8078080085f008944803a36eaf0009601c1ac001a081fba1000bf0803c08025f90d2658801c08006fd815280800c2939b800300568f8002408051a10009c0805a2019540056040ee0005825e570001208001e700f12c801e083c7000960852edf0000b4803209c7c0000a080f25700012c8036080064794ddc0803059dd20002aa62c2400a42afe74019e0802db30088a8800a050acc021e080132d00744881de7a6f4c0042300000728cb78801a7d090c0054,
  0x2ede1000b8022f80013a0cfa04001c080014b02682c81f4080108508797480820805dad01ab08803e3f9a04002a6dabd8001c080a3ff000f6080a814bb3000620bbacc001e0b2f10000408001f30648d8804e0804ce1000564807a1c87280514080036d633930800c02a168007808112610008b8805608163f70002e4804e0801aff00718080460808f23000f9c8038384b3c004e08007cf005128800abfcd0c00620bf59000300a62f4900001080540838fcb0000b8800c080035b0c21d080280800043080010d040fe1005408216070002e8800c06e0a0001208000590441b48018080668b00195c802a080a6b5006eb881043cadb00096171d84000435e704002a1f7868006c34e510010a080411500235480360801bf7001fd08258a1e3a003ea08711b300010481da0819b7d0002c8801c0802fed051660800c2fbd580030080018d216528803ca266900002,
  0x800971097e548060080017f0e3634802608001f343e4d880b808003a101741880440d20500070166d70000608015bb003ccc816a0803a670007d080d0080b08d000bd0814008006115fe45081b40305b800260c0b8c001c080092309270c801208001cdc66f00807205334c00567fb6700028357c60003601f31401d408002ab235014803c5ca864002c0818581001c3c8006080070900a2d0802a03f74c0024276b24016c080006702748c81acba42bc0154049944003004286400ea0800b1502ddc8800208373b70001dc8004589adc00140b3404007e080d88f0016e88022321c5400aa08af400010168de0000e7aae5c004208002f501e10080120807e6b00965c82e28bfe98005208002f9068d0c80e6810f68006a080704f00024c816a0800089072100802808057c5001b3080260800ce3001654802e08000a7017f28801808ce6230000188074,
  0x85f14004208006a1002bb0807808009a908d9c08384080010d03fdc88050080139d02a178806a0801421040ca4801e08003cb01ed98802608039cd01c51c800c0802aeb00cae48012084c799000080800a1aad4400c8080062b01c0248054726764006c0803fad000604815c080412100083c805a081449100059080b808003f510fc8082120805f7702a7cc80de08013670f9e608012080c383004e448028022bfc00422053f8000c08004bd014370801e0802d9d03744c808a7c6a4000729b142c008408001b1019ac482ea080002f08005cf06dd8101209828400010080625100876080420801a2d03f69c803c080375d041d0c80cc0801f390034d480300804255003d8c800c08010a50039cc80060896e8003c08030290654f0800c08000c5ca09f8803e037574004c080044f0d1394801e08002dd006e2880020800edb1baa5c80d816535c0174085cd1d00008c80c60800d03099b00818c08008cb014a6880a008d9025000018801204593c0048,
  0x800209011d488006a7598c002a2aae18006c08002690252f0800c8bf038002a7a9e5c00261aebb800180883cbd000088800445e40000180905d0003c06c3d8000208012b300102480c408003b3006c8480360800175034fe0822e0800a7fdc929c803c628f5c004e08022b71070708014c4713800160e25b400380b36ec001650af000014081bfd30002f880900801bd904f9588096b87d5c00540800223006afc80d808d9cf9000074802408068d10009ec801e0803cd1005a508064078ca800841481a00020083f2000100800071167880800c0801d350af218805c4932b00064083bae30006d881700808c2700b258805a08002e300721c823812ba2401b823b07c000462bf5c000e0991f0002204f404000204aa28001c08006830625b0804208005c9007c4480027127a800580800337091c98c2a26e15840010,
  0x808f5300288c802a3abe100008080b0bf001cc0804e712c7c000a123210000606ae54001a0801ca30077b080160800095026a9c80c80801cf30013dc818608008590f29488028034818001208001a300e4848008080c197000a7c807208003a19818608024d2bf0800340836e650000f0804408001150e6ee880843ddf6001200805345004520806609149c00b80c8b140042080017b135f60811a4bd68c038a0811ccb00049882580800dd322dd18800c080011b2d9c9080da0800f0700100c80601926c4004213e098005208023ad00daf4801208048f700d890801e108d44001e08001fd373cc880684cc438006415558000320801afb047f5c801208085e1002cc880060807853004f1c8010a363d4008c9dc35400ae080fd99003c0883248dde10006c353a680016080e8e1000144809e08000c1021bb0858e06c02c000c36514c000a08b35df0000488030,
  0x1d334009808b239300001c803a3bc550004e0876e0b00003c806c08005db01167c800c08011394a5d948014080143b000e748012080273702d60880364342b400121f07480054083ace50000408060855e8000280860d5d0000f080322f7fec00780800b23008c8c8142019f6802b2081dcd500123c83e008012d119fea4804e0865c3500009880a2080160716a2f480100809e3b002d3c803e083d6f70000688010080003b080023b0f8ad900680804739003ff8802e98ff34001408028bd00146c8052080001f124da0802a0845cfd0000548026022600000a28b66c002a08f66a9000018802431af700020081f2f5000410801e398884002208000d3024c90809005fd300086051c7c005a0854e7b000130816608001af00a80c8342080028308007c30099610030080006d4aac00803e0da464006010a6e4008408009fd02ad8482e60801b3103c7b081700810217001c1080304fce50000a0800151ab6d8c803c,
  0x8038dd040cb4825e08003b900d14880be08030fb00f714801e08dc60001e20480400380554ec003a0e370002d208003ad02b4e480d67e2d30007803ef40002c170fd8001008f4d8009c080166f11b110800c08071950010988098084c979000038805e0805aa100c444802c080147500b42c802a08009550027a08012082ff570009d4804e084bcbf0003208058081c343000930803c08022db0062b88036745ddc003806883403c60e5c700036080028161699c80040801d99001584806c6a4d0c003e0800761c9e4c881245e7a0000bcbc5088006cd074b00016080396b015834801208089110001e0806c080004f02f89882ac349dd001fa07f0f4000603175000760807825013d7c803c081bc9b000fcc80240804cf3003a8c808c08034130072ac8034457194039295ec6000120800d13006724801c080003d08000955c0f95001e084d95d000078800e0762d4001c,
  0x83358f0000bc805a0800239671000809615ba8c0034022dac0008026e54002a01c5f800e201b06c0078040254003008022030a1b74805a080277707ca408104732d4800660800c2f00625c800a0b2278000204c36c007e0586a8002a080244d00966480300cc94c0018523c7c000a08000e308001c102c3a1004408039bb00aca8806c0800347014c008006080079f0b30fc805a0800aab34ad4080a008000bf9e220080262dc7ac0076080673700061880680f0ad800c608043c70016fc82d02fe3fc02b03e7a74016a032eb8001237b98c00660801139001be8802a2ea5b400280809ce300153c8006080349d00b928801208002d704ca34802a080017f82a28080a40545a80064080366b006ab080300800f4f091cb08002705ff4003c0b22440040053394001e0837973000138805409057000326a18c40082080677900b2c8801a,
  0x8007f71976e48070080bdef00056480080803bad016acc802e08016eb054e8880540804f67000450805c0800fd1003d18800408006790043b0801a080095501c214812c081976900079480e472094c002e01a1600134080015b0e56d883a20805df1006de482f4b8b9dc0028ad3d54006003c9fc0042080014b00d458805a0e6d84000c0800aab06c15c804e6f315000120e09f4001808225d90012cc8020080eea30007c4804668f19000181b5400009c08006110079c8801208007c9dd121c8152080022d080055700c801003608003350c2d5c80cc08001a5080052f00ee6500ba08053990085a880e40801d5307244080062b6fac0024024b8400361ec2000028080009d08000e51f8691005a1fc6d400600818775000c84804e851ca00014029dc80052157bfc0080080167500ec3c806408208c9000084823a51211803485ffd180048085c36f00004880260813f190011d4802a29b9580012,
  0x81c279001cc4805a4b9508000a2e0a34001a080025700e690800c079748001e083fa450002bc818a09c6180008049088001c0800283046c808008140110000a0c86c40006099ab0001a08023ad08fa3480b8041f7c033210b778037208009c70d478c8082b7db60003808485000040800eed001698804e080259f03108c80068cf94000420801733142cbc804a0a3c84f0000088034080006b30a5c0808008832b500004080fc57ff0800220800e590229a48024081ab81000924802c080157d051f648040197f64001e09b748000204539400b4c5f0440036080025100bf30804c080006506286880c009f5580008025f58030a083e4970002048342080147111b830816e0d8804000202afd0002a05ba14001c0801ce10087b4802029984c006008118fd000614805e08523bb0000a880743e7f80000a08013bb0223a48014,
  0xb2cec00020806c5f004ea0801e01dce400360b703f1000008800a08008293f330c8002521de0002203fe3400360807861002010801a0cc3ec0040080b43d001bb48018080040f0186fc8006080023b080c4080f608001f7009f848018081972700015c8018174504001e080122b000f1880a8080002974515880960829ec700012c80c808051490002bc80d00801d53000a4481743097ec000808005db0035ec802e08005810bb2488018080062f025488809008033cb001cf880c6080003508002b30bafcd03c005256c0026080be27002770805e1619f400f20801979000fd0803003349000700800a490f0c908072c94944005c08b5dcf000064803a08fe20001a03034c001208000df08001332d58a900c008008e100b9f880460800493147d5c80560a0a50007205b71400366da440003615ca6c004e0801da50915c880580805f650008b8807e25f23c00060a7d00014409494ef0000188026,
  0x4fb6c8001c02ac900006d066ec002a08013ff00159080540800b89014a4880920586240012a8920000b408000e508008bf0109e90042828b6c008a01eb000010080064d0e0460801a90c4ac00580ad9c4006c0800cf1098b5c8014080013d00fadc81721033f801ac08087710004c083acd43ad8018c0800377007e308014694918000408000b301a820802a0a880400540b7c0c0032080058fbaab4080f403edd8006008026b30e6bc8801a0376cc0004080364d05c964800820cf3c001e080cc430024b0800a0808e69000534803c25be640056080260f00599880060806ff7005d8c81203164cc01a25ef12800a8051708001a080013d04e6dc80460208680030080421f0008b8800808004c1018f38801e6c6de4004801b3ec00c05601f400d808010af060d2483d20967780132031acc001e080033d3d0a7880b2,
  0x808285009048801e08026c900759c80ce0826c2900037081ba0800737017d6c82401dd354005450b974005a080044500cfc080260827ba70003d4800a02bf20000808100e1000e90801608001a50aaab48066cac1b8000225e1240036082505b00024880400bfcb800500800aab4204888046021bac007a080017f08001e700fec90204a58840024c080045d003b4880ba0801297002b94808808000474c7cdc802a086120500015080e40806dcf00061880800809413004e28800c039fd0004679bb34003208004cd4e95808094107838006e02f0cc000a7932d80056021bd400123cb8b800588ccf580072043efc00060803dc1000ca8803203292400760800277025068809c0802267000f308662080046910ed9c81da10000c5029a88801008009070029e8801e0801b3b00e52c801e0800463003d20803820cb100006080020b08005cb010cad00040801e71017d3c801a01ca480090,
  0x80157f00bcd4805a0802027023780801c08000432c31d88020080d591003098807808008272c5808802a080158f000e54800a0817015001c5080120acfbc0050731cfc00e80964bc0042080164f000c78805408009490bd3f0801208127f700021c801408020b901fcac800a08000fb04e750800c0805125000cd8805a0800dab001674801e03e988001e943b5401c4080075502d57485c49e0ad401380803a510008a4800a44d438002a08007eb0842dc8006abc31800080807bc70002c8804c02edd00026020d4400460af458001a08006f709e38c805a081708f000ef08028081500d002220803c06c3a800240800617050ee0801e080663b00098480d808002a1128bbc80324097500018043be001801e1a6003a60781140002a07ef0000a080444b00e5d480141f602400880800f7f077e5c800208007730605c08030aabd600028586470003e080071f0026cc8016,
  0x196898002872e14800083ad488004208000df34b934800a0815659001e60802083fc20003a2e380c00600800043057b6480120802fcf002f288002080794b00056c815403879c0018080acaf0046d480060800061042ba080d208049e500042c81460800d1f0084d0841e02dc5400c8130334028808002831ab63c80060218a800040803feb000d808020080011b0158c0801c0805197000b28802a080977f001944803c0c216c00067f6a7000267cb0ec002203b8200014080161b24179880d0080034720f6e88126166a64000803010c003a24eb68002c03edd0005802f700001e03e214012e080035f00b4088454115d4000129699fc00140800c25007274805408054b3000b84803007195c039408016d90050348050afefd4002a0804f630005f0801c0804de101456880240b0730002608de7ed00002c802a056390007e,
  0x22f00400d60800347032880801e080b53f002c648008234de4004801a90c001c0248c4001e080020b0775b0800279a7740024044eac006a08121d90001b080f001de5003b6080b08d006cc482e0069b040002080010d312a0080a60817d2f000504800e080041b0576b8801c0839d430001e0806808008ad00995080180800a7b240920801018aa4000c2080050901498c8010d21b9c002608077810011b08046080678500e4e4801a08009f500c5908016470d240062080c6cd000760800c9f40e800a80bf848001608d84c700003c809011ba4c001a08035ef048c3880467efb9400080f48ec000a01f18800a408007551fdd40801613a94c01b62e03c80452084478f0001c4812c080024b32858c820a0828e8002a027db400660d3558001e0802f0b015b8c801c34a2d4003e4e678800289862f80018080a5350004c88038,
  0x7b96a0001c0bc68800440c92600088502e3003983c6ca0000a875ebc00bc025154009c08001cf0175f480040bf544006227d67000464a1fb40008080048b003db480062aab88002208009eb002e8c805c080e6b7000b2c80c60844c93000160800a080f0a3005acc83c008900f7000024804a080050b0800623005049000ca9636000060d891400220815995001cb0801808967c700006081227a0854002e9ec40000ba0ada84003ca31b8c000e63b7e8001c08000490381c08002027ddc002808047bf001d348044946d7400240800e21016504802e080201d038340814609e264032e17f808005008083530161d8801c1a8f800164082982d000148810808019fd05bb88815422950000200d27c000301803a00046045c3c011454c2dc009001d07c00560800869004a208006083f1a500019c8054,
  0x83442f000140835a08024410baa6480160801acf00096080180807ba90005d0800605ee0c003c1855ec0018111bf4005a349878001e08026d500507c80260802c8100f040805808003131fae5080c20800c110027d4803626b4e0007c5237e800200806b59000418805e08000b5177f84820c091b5c00520c4170002606374c000a100016f05f8b0812808004550751408004080008308003c70c02e940780808d0b00736880f25e76b400ae082579b00012880cc0dad5002740818199000438811a08012d104a0dc80d40800dc700124c800416734c0020081cedd0001048016384b5800440bad10000402cec8003056824800440800acf008d4080940202980042224d9c0068067904019208004fd0195a081ea09a254012e084886b0000b080300800083080015d01c7510028080005308000c1b35741003c08a3cc7000078802602554c007cc837cc002a080028300a2f08008,
  0x8003d700d368805008001d301614880301533b8005a0809fc1005354802a085ba2d0000508004080c277005388800805e688009408002f5004fb080480e7960006e0350cc002408000b50d6b44803620e670006608023bf0c571481c0080085d3c89ac80201c157c00280800dbd0a93a480ba08000c734f08080182ccbb0004a3dcfdc01000816b0d0002dc82c0080771b00e9bc827c0800dd302edcc80ea0961ccb0000108018080030100a4c080ba08005510b2334808e0a8cf00072087c0c7000084800e12fcb000283bd7e0007a023b7c000450ce7400060800b9b0803b880f00d1e98000c0801b3b00642080120805fb300f12c800c5d3d5c006208058a30065e0801608437ed00015c804e4995a80066093fe3500000c801407a55400e20800ad90be0e080a29309cc003e08039eb0101e08010370b00000e0801867000a9c801cb558c4003e0803d370090508378,
  0xe98cc001c0800dcd00270c804a4203d0004c026148007808001af04315882840819993000da082a00874e5b000160803a0ab987100000c803c0e47d4005a26a780007e0800bc300d2cc80c8081d3050000bc800408009770432e4803c460524003e080ea7d001b288058080098f011fb8800201e7fc031e08051df01509880125e2f040012080127902e3c08016080172701c32c80ae0997f8000614c79c005a0397380050080010fa749c8801c0810213002ca0800608958c004208000610800515057991004a10078c000a0801391000fa8801829eb78000608007cf011844809208002a508004a9008819006408000e3018240806e020fe4000a08003011c9ad080a208001bb01544480440800257021f34802208027b30072c080140895e8001008000f105ed58806e09fd66b000014801808003a15903b484020800061025c8880b25deb2c00420801dc500750080a80800c830071d080241251180318,
  0xd58a0025e08004cf00f864814401b74401c2083ea310001988054080bc45008b50812c08101ed004968801208010911665fc800e0801a930f8288805a16133c003001be74002808050770244bc80741dc4440022080006b05f6e880b40a6020027c03556800060a806c000e4f5800000c08032c9014938800c08f6fc100001080060eafac011408369050000c48036082996b000950803c077108006a080033724ab9c8050d8d684006c0223cc023802b58400182470a40026080008301c2808042080063d02020c8006081add7000170809c0801ce1001ce882e20834c5d00014c80520800257035bb0800c08003b372a66880061ac4fc0084080077900be14806c080458f0026dc80244a409c0146080187128421881442629f0002813ba2000060818a5d00030c80120800e2f0dd67080de6f0c840080080009d419d7c8028083b26700018c800e5eb8f800c6,
  0x151618008a01a1640012411130007c139ba8000613b5dc000c0806e0300b82c800c0b5d64001a0801d21001fb8807629091c004211a5880126063c84004874807400481669a4002408012730014ac8006063e28001a0e6b7c000c0824d2b000254802a0801ecb006398803c69d24000ea0522bc001e08011f501f3d08036920ffc00e2080016f42030083f61533cc0302080c18d002270801210a5cc001e0365b00058080000d630000c03608006f100b304806299a430000c0aac635000008804208031ff03c2cc801004170c007e08007db004b78800208018d7000a24803a080017f08001f70259e101340800cc700261880220801a8700da648020084987d00016c80360800de710dcc8803c05ca5000160279fc002a057c30000606441c004a102fd0022e0806f9b00033480cc7a5f7c0108080203300e4c48046,
  0xab108800dc64f1700038092e0000a8080d513005d50814a0800c91004a84818a0801613277ea8800c08003a903087080262def4400a608247670009488018833b68007a02ea24002e857e380050080163d004e98806c047c60003c080004f060718801608182b1002184801e0dea800012097d23300000c80aa0801543000ae880f642468401c0080016f01aa0c81d64548b001b608043ed017ee480780ccac400040800ddb0de6e4809008b7ac00365eb9000092a627cc0016024bd0005a0801ead003d2c80720800e4b24076880fe080e401000b0c8028080076d004134803cdd0bec004a08000a73a56408006081dad10002ec8010024864009c1b0774001e052260006e08007e10448f480e8020064001e0803a0300154880da0803e6300bfa4806c03c91c0060080025f080033d015b0d06ee080187701575080421c5aa40008080030105ea84802a,
  0x31ccc00520800137140bf8804e04ffec0018080008b15522c803c0801bd701a37c80a80a0a45b00000c80060800043037ae8803e080644300332c800a080065300c828806e08053ff0280dc8064080c325001f2c803c33516c00300805029007464803e08000c70800115136b41005824b730003c9b4e580032080082900baac800a08005c901db20800e08018c100a4d48082080004310cc80805602f2f4002a08002f50be7808112080035f1611fc8026c419b0000a081d933000114800605e5f00020080015b0144108046040ac400443e7aac00340801307032d8480c008001bb0194f4803c08008cb5349fc8024080d6c001808002510f612c800608004e1579948802408035e7001650805a08019db001674806e6c7f6002ac0806aa30005d880280a20d800840800b7b056e508062125dbc00040800acf01de8c80480804a8f00203480b408055d9000804807e0800ed10b6a30804e1b186c00363d82880020,
  0x8038d70006e48044080024b359654800c0204d4005a2b3bc8001c081f13900009080320ef76400be454b30037208001f707a844813402356c0094080006d2da08c80c2027c08001801e718003c080031d7d5f108004080fc0100049880200806d930002c880ae02f98c00160803c8501c7a0810408009d90adf4882a0080e1010001488006085274d000194802808036bb00e064802a33b328005408000e51b4f80802c0fb6d800280800d0f04d9288054085c3f30000308060024ab0001408004fd004dd880342a35a0009810a4d0006658bdc405380800191029694802a5f7360007a548cd4000ad586e8002c0801b7f001c4080340602e8000e9742cc001041e6140036080c3a70003f0800e0800259080055d00644d00041214640048080036dc90dbc800e08c4979000020801803af3000c604388c02e2d2d82000220347f40008,
  0xc78fa50000048078080154100229480220827aa90002b880320800cb50016f4801e0800ed10010d880660800d5503c5b4802240006800184cde38002a08058f100693c803021d224000c7336ec0002c17678001e2f806c00120df7c80084505180019804a0b002b202883402be21c970003a01a3c4001208f5a8b000048800634c62c004e091411900003080240800b992278f8803603120c0002080243d005b288064193dd0007e080178d00f30c804408007510116a4808e08101c90002d08020051a100010080030100e49080d858770000080800dff254dd0810c1ea578000c0800ab50306c08002080c68500763c800a0800ed5362598801e08b4f0700002480360803565069c00802408095bd000ee88042080b0870001a4803601dc58001a080024108e10c800a054d8000308f0ee000600803925000420803c08001fd886ba881b61bd7c400c0,
  0x16d900000a081fd8700033c805c0803ae502f534801c7b23f40044a3744c001602b24800f6080f5cf00135c8014080071f007dcc8006021628002808000e5080013315af09004e16c4dc00420807e2f0001f88042d17dd4003c065b2c006e02342001f02fee00001e2b51740018087187b00009c80266805280094080113901d2e08066022ee400ce08007c90b48d880ba0800a3112737c8012abf460001c136b18002608042dd00066482520802f8300074881ea080100300df8c81740800b6f02d8dc800e0801147002320804c0800167397008803808002e70d5278808a08000c58277f4803c01fcf40010c97fec0024083eeaf0004ec80d217958000c8080002b080014b371591000a29de340002bc19f8000a172194009c0800a61003f54803eaf825000520805ad3015654811608002830490c0812401f368003e03740c0190398f1c00c8,
  0x8057ef00d1a48024080074f007274801608002bd013800801408012df0080f8800c0f4cc000400800185009540805424e9e8001e11c3ac001208005f3016698803c08002952c22c0802a080058f2c65d48032080024b018368801008005a718e6e880ba0934d400540804c57001f74854cae017400c208132830001d0809602230400ae01d73801fe080551b01ac74802414b26400ae081c4770000e88010080080f369018800c08002f945aa1080200b2330000c099128001c080136903b7c08020031780002e0800611077b8c810e059f88002a39fa2c0006511fc8003208080cb00253c80108691cc00622b9f60004606d41c002a080018d628c8080aa12e164000408002bd246dd4802a08003550bdc9080ae0801f4b01032c80fe0818f0500017880ba080321704b3ec81a4080067912364c83060802fe7000d108124081c6310017e88152080ed5b0016fc804c04a6f40116,
  0x803f8b011568801a08006c50067e4804e081468d000bd880460800a3906a434803023fd0c0066080055d012030818c8f8cc801aa0806cc7000b4c80320896341000040800a082261b00087c806c08108950000e48062084b0d10004108016103adc002008010a50351f48004080483d00fd14800202631800124f85cc00a20826f0b000190845a0396cc00da01e4e800a21837b400420800f17025d0080120800241013b1c80224c77d800440801bd1064ff08016080963d00c03c801a0800373040e50800a098c7c0092080562f00cc6880a008001910463088080096878000c23a920001c0800551007518801e024a44000633eb2000f0d61f4000141388a800ac18ccc0002c080384103336881b4dcde8003020b74e403e208001e703bec8801a0bed8400120818bdd0015a0801808112ed003d30800601a5fc00c008000490b1d64800a08203d10004b0800e,
  0x80215b050a5c802e08007450041a080f055578000f8027f5000064c50bc00720891e0002a080021d008e94809008009a90084a480961b83000006080405d009344803a0d158000601b0fc002240859ca50002d8807e029e2402f20f616800660a446c007408077f3002c2480a8081efe50005fc80406cc06c0102080065501257080321485d400360805dd70010c0807ed0082c004608020ef000e888008441ae8003608000c5c360148016080103d01c290801e01e204001808001fd0c591c803e0800c9d003868804e048e74001e0808dc50041b08082080179500183c810466a0c402ca965fb0004c421b180024080064700aef081500e30d0012e588a94034608002c500a488805408015c1222a20801a0800bcb17c3fc800c277c240094065e8c00260801b050282a0802406df5800181152c80016080097719e90c8012,
  0x8005bf002da0803a08022e50017c4801e1337700038214880001201e1340048479674006052b4e400ae08024b5000bb080363b18a400967ec478019c0800047080011b20a121001e2300dc004e080e1ef000af88002080103d36f68c801c020dfc00540801931020f4c8026080652f001bf8802a080185500160c801e06039803a8a835c801800802113000c28809c08001d308b540800a080017500fcfc80d8058b0c00782daeb400bc40572400e408cf3c002a08002598c7028803c080146f36fd00801003de60005402e998002a220a7c0012080043f0213c0800808020770b86f080580827b75000300801e03639c0024080011908e194808a081807d001a2880627d4b140112042d80005a08225050006fc8204b92a1c00a808142c90022d48192080013d031650800c08010a5002b3880085494580004284be0001a3207440018,
  0x87bb3b000068803619ab84000608079cf00a24080300800151080089f00eea1007e0801aa701dffc800c24e62c0022a4bf080026080025708002f902773d001e290000000c432e78003c08071cb00529080540f456800162b8c0c00260803a03036530800a080ece7001d7c823004fb9401b0080a53b00017c803462d804002a08000fb0791408252082f19b000144818003210c0066080809500051080c808008e1002fc0806a0b66ac001408cce40012071aa0008408003d7036cb880400e5c38002c02bc40001e0800283009afc807002ccf40044080098503595c800c08001c101e3ac800a080ca7300393080180801693009cc08032dbce6c0078080d45900039480060800565c5bca0805a67521401ae6517b0009008060ad00027083c808018370fd1e08006065e1c00ac23e5240014b3ea840016081cc9d0000a880120802185000ce480de08005cf2f1d088134,
  0x2a760003a021f54001409a2640070090fd3900003c801256760000680800a39003010805a080076101f594804829a4ac01d40954d7d00002c81f6773ef8001a03ee54002808000350ee6748014193ad4001c4d7144000e208a4800dc0802e2d00f7e0824229e3fc037808022ed005f9c8084080013d00eb64800a08001150a8930800c0221b8001245243c001808191dd0002ac80320ce5c00076038bd400020da6500012c21efc000a81f5e8003008acabd00007880180f0fa800ba0800047080012503bd6d00300867627000024801e08013c3077ce8802a08014d5138d8c8014080045d6d5b8c804e0800f29001960807c0800359006ca8802ab9cb8c0062029a1000280824abb000300803e08008050044a4800a07bd5002d6080001f07f044824608007ed06e95880a80800fb502131884c80807591002f288030080201d05383880121418c4000e,
  0x7aaccc001a218ae000162aa3440002100003d4c5a3080220803983001494804208125a1000138802408002d700b220801261efb4006008001a33a68b48054080fe4d0012e4800208000e907643080360ac444002208034d3000de08018081918d000150800608cb51300002480421c04a0007404436800460e8f4400de08002dd072d5080300202b000849b32980020080118119a15880943e45a000d84e5550001a9bffcc001808024170011d4805ac50308000c0800989017c0081d8080005908000c517cb510192a3b7ec04b0d982040078190fd40068080052f00731c80420dfe280024020e400012b8be84003c0805c750002ec801e080006708005270392f9003421c000000e05036c0010cd9bb4002c08388250000a480885eb564000c080497300098480300a6c5c0008103c24000c04b3d400a0080044f014424806e,
  0x5b4c0001e08004b1094e748030080175d0047d4801604240800080828c130002d8802e0f3c84006ea895900004629538001a9832f4006a0822db3000de0803008008e900abc0811a0fa8cc001a0810c3300444880a808010a3003b08832e064bfc04f408002f528e7048030080591700103480460800b6f009d38800c08009230074408018080043f03b4f0801468412800044ae920002a40b12c00204bec0c003a0800d2d0019c880320809ac70001f4810201be30001e0800a6100524c803608005290c3d18802408000bf08000e31a1b01000650f074005e3f8e08000e100e5c0010081d0930015fc801e080074f00a5c0801808007eb01083080300800053154f508068080bcab0005e0803c0800737015f8880220380ac0050080fa970006c4800a07da30003e1a2b740036080046905e438806c178d5004ce02b21c04ec080412100d544801c08024b5000c6c8018,
  0x3f825c000c081678900015c80600333fc00420b4ed0004e0802c8100b664801e080094d019368807a1ba99c00b8082cad70007d48038083cec0042090ec0009a0800443103d04811410000132ad5b4c206469d38004caa4cc000248ec128004e08003b300716480180800ac101a454802608014b1003520802a32ecb40024c3ead400400801c450072e480620800fbb005c8080ee0805f570177fc808608002f9048ae885282db4e80006080fb2f0022cc800c12203c009001bfa4001e9333f800c40800d8d3d914081f40956ab1000028801802d45800d02e53a8000608006b99a99a4802a08039cd003a98800e080921500025c801c027abc0066023bf800360579b4000c0d6524001807e864001e080009d04b2e880125f3ed400380802329002114803415efdc00c608008dd005df080900800b510f2af0804e0800805016a94804a,
  0x4d6e800a4b6f3b00054080035900b4e8800a025be400ccc2ed4c003201a07800ba0804c55003134805208000e37a0580801e08035e70014648020081ed3f0000ac80580801639057864806c0802291003d8c80185a2ed4003808072a30006dc80661af63001300806283001d7081700801ee3001f3084060803f4105dc84806008038cf0009548036080371b00d6c880380807c310019488064080a37b006c6080060e94b400a81cf98c000c16f0d4000e0838779000130806408014bd015768800208015050035848004080277700ee448080b5d38c001c0806c77001b6c80481d3c3400662fd378001803d668000e0800841027c7480a808d439900008c80900808b0d000fac808a080017b080044302867903180850c7d0000b88088080013300ecb8800c0804ded016140800208a9740022063dc8000208007510357dc800408075d100276c806c1529ac0006536f28009608b21d50000248048,
  0x8071fb000980805e08b1b83000054817c08020110012dc800c0843dc005e077d180078080050302bf68801a0800bdd0059ec80702d42b400022cf6b00006065b6c0016080022306ab18803008000e908001910bac49001e4eca1400aa045628002808387f1000078808a080052f00651c801e051c7800c20800dc700344c807808002f501130c806003d2c401f808007cd9583f480f0089fd1300003483c0080f44500593c80a0080089b2270348042080045d01a6a0800cd290d800840243c0005cc163880078727538019e0807e010165c4800a08196f3002448800601a6ac001aa95268002a05471c0052080059f0051308024080002905e128804e0808ee7002664800c02f5bc00a8081bc85000264804808005db05abf4800cd2da1c000645ddd00006a44fcc0006237468000c1b9d2000300800aa915cc008036080025749d9c4805460a6a4002a,
  0x8004d50034b080020fc6d4003c08033670018c480182d61fc0004082a2ad0000e4803208024bb09c8f8802205fd9c0096020e08000602a75c007e02d2400030041a60004e08b43400188879c4000639a788003c047310001e0802d4900111c8030111c6c000c39cbdc002a084a8ff00046880aa3fef3c022e080006d02a00880ee080470501c89c814c5be35c02ac0800529005cfc80041c7a9c00ae01c0c80006020a3c0048080158f114c0c8012083929b000468801e09bde9b00000c803e08002f503a2508048080496303bfe080c6080236b0508ac80120c37f00024080013908001bb028eb9004c084b9130002d0818e080245f003fdc80060801537009478801c0ee1d0002608008e10fb644800420f694004e0813edd0027c08006435294005402559c00f0089ecad000024800ca1e8b4017c080015b08001cf00d3e50030097a14049e,
  0x80183501d24c80400800061035cac806008039a7000414802c826c240030080036d0580ac803c030df40004080006d080022d078da5001e085e201000060802417bb780020080068342555880768066dc003206a2980028080cedd00025880540807957006c30805608000adb1d03c80f40800d1303bd9c82c408000bf080044f021685003e081dcc3000e688088080003b25c6c884ce080038f0256d4800e08015d70272f0801c08002a5078a08803086e6380044080007108000df06c23140400803cbf001bf0803e06e2dc0042c25ab0002208000830201cc80080376b400a808107470003d4801e080002b0800481067571004008017e90062d0802c080640300033880400808509000408802408001611121108020067f70001808000a7a3f6a080300806d0d00c980811e0800c95052af48032081b947001120803c08063b300c81880720a486401f21257a0024603c0a40198080003b04f394828808008dd06880c8006080047f00797880400800a610496f8803c,
  0x30c0d000ba08001fd1d39d480700849de700003c8276080022312a6b08002080549d0009dc871e37ee10000611f454001408049e102051c800c1c87540064219dec001410625c000c4b2ac400721f4a38000cc30a00000c081f2d7000818800a08018f502922c80380818fad001f94801e09b8d8000c2f7470000a023424001209d3dfd0000188024080085f00ee508092080422303023c801208000713501b880520800edb06a4dc803608043b50004c8801e08001c10092dc804e08004e1149fa08038034f10007c0e1318001403ec50008408006a100ddc88012088044f000074804e0800ec30142a880460800265024cfc8098ad46a401a20803a79001338856c1c739000a24b60a4003614f1800094080038b004ea8804e080002578a35c80a405bafc003ca276c4000a0801f390040688018c9c70800068639c400240801bd10c0e7c8008,
  0x80048103c39c80021736f800520802e57000f9c8096081485d0034c880babbf164012878d3dc002208005a7010e90800202121400ae0800581002b308010080214f015db080bc03104800d6538c14004e0800139034530801e08002e7080050b00e4850014024f7c00160801237003d20800209a55c00126d45a800103cd6680020080098f0178b88012080413300f404803c0d0f04007804c51c00363d642003e80800a6f39e01080125d3edc0032050de8001e080452b002684852c02a18c002c1c1bfc001e08000c104bda080ae8276b40082080230b027300800608005cf018054806e0736e80022081518d00084c802a0800409039480808652f5ac0018443d640016080135702c2088008047828001008002cf0dbb8880d40801d750134c0800a08000e902781c80540801607003ccc80549f0a8c00480428c4002c054a340012,
  0xaa2a803b4080061f013a50806008021b300e870810018bcd00110080102b0a66f0825e14453c001eb640e8000ca5fbe0001625b234002402ac8400024084b8000a08009a300c0e4801e080285d0863588030089c64d000018803e08381830004c4803a0800cfb50bb78803608002a11497b4807e08044f9003360805a08009a9001cbc8036080076d75780081fa19d92402aa08009ef003a988198080e275000dc8800c080004f08000fbc2ac9100fe080d493003a4c803a08000bf396900802a08000c107983c8056156800001e08006c5029be480520845dd3000060803008006adbb1340803e3ba05c000a087e09d000090803e037aec007e112948000c054b20013ed88fec007c0820635000c9c811c6898dc005499ef0c0006045140003c0800599067658858c1540b00018020e80001408035bf014a68804e0809e27009d948022096ec3d000018801808012fd00c438801e,
  0xddf2e40034019e9c0162c1be10001403c4a801a814470800aa09a65400220803481075ae0800c0808a0b00c258804e08057230015e48006080006d1e7860805402ec3800800800aab0034588160080917b00ca38814a0802c59002ba4801a080aea7001610800647510c001e080c1810080f8802403b560005408003730f198880040812f7700027080680800647042ee0809c05271800ac0d467003200800c410039d082d419936800ba12645c0126080006708002a110ada9001a0800c73071b4c800a08000951004a0800808013f300f1708024062c08000a3a5d8c004208002571754d080b687f2ec000c69d384001c08003fd00e994801408017e10013b4801608099d7003420801a0d460c00ea08041e700503880c408003291e9ab080360800f7f0377048012080838f00a2c0808a06b814002008131c500010c80b40802ce103ae7c80469be878001e0800a751850048062,
  0xbd23d00086080a74500e13482320d2780007a5cdde4003009979a1000014801682800000620800bb7001bbc80f4080006d053d24803602fef800360803491081c0c8006051b10005c08109f7001b5880829d4d9c002ab3346000e65b98dc00762bc488005023c378000c08156d70001d0802a0c6f30d000004806a41f2f8000208002d7053edc82d003536c008a7521500040080152b0216f0809608000bf080045d027655024036fc54020a08018ad007d10802609fa047000014809a0621f0001808001b7186ae080720804fd9005ed4802030669400182ca9f4005202974800300800dc90012d8801a0b83ac006a08020b1130ec080aa08003a97ebf448120197c2c02f4080016f08001c903c7c5000a08005bf875c7080180804a6b000600802a08004a900524480020801871049ec880120819093000eec808e0801ef700301880da47154400a008006651f889481ac,
  0x80051501ee508024081babd000178800c08b3a6d00005080ae188d440010080008b08001af268375007272dd100012080dd7d00020481563f61800018080007f08000a31a95b100ec0839a8000a08002ef00672c80bc080878f0013ac81900769140074cbe0ac00fc1d1f64000403df44005608003294ea40880c608109b70000f480060803d85000ca0827603d5ac00e408d58c008a330748009a0800347004b84801470f9640028080dc9f00032480600800eef3c846c8054a3f22400126529e00038080017512fa90807c081b3a1000fd88048898b7800441556e000340862ea5000048803c080023b03a2c08018080312d05f1f0803608001f300ba6c800610cc08003c0e3ca0000c10001370271c880267e8714005e08005ab008d0080421f7b5c00420265c800aa08004251f2e748064080305b014994801a14bce8020262cae4001a080009701fbd08040,
  0x800c5f00255081260800d0f008ea48026441998001e0800b7b53da7c800a080026900e5388026080246b001d8c803c7fe844003c080076d0383d4800c08000c15db54c802808034d30005dc800e143fc8003c0829825000070801c080959f00814880bc1df7400036080f5fb002e8480780817ba300169c8012240940001c08006bb002b9880aa0dab24009a590d000038032050007816d5a000280b7b10001e0800b5d3dc584804a0803871003880804008001513d9200819208002090106bc80080806427003b2c80700dbbdc0002081f3690005f8809408014bd02d3c0803c090948002601fba4005401f5bc017e08002f50054a880a408018df003830813008000e3080013906657100320813e8b0000c4806608005d100478080460804c1b003324806818b5540022080042d02e9e0807a06cd9c026a2036a801cc0805921001080813236ab0c003204356800280800427005bc8802c,
  0x80033d01c9e081680e823000a211ce5c009e08005bf4efbf08036249c8c000c0800f070a3eac80907fa1ec006408004ffa1c67c804808016eb000a8c816a024ec0018408007790043f8802c080189b0c91608006080028112ecec8034080c4f10005ac80320b0161500000880a29f5c2401020802173000a4080a8084fd001ecb97178002e1ab5fc001a3894f8000a08005cb0ceae480122ab9100062082f92f00008c8064080006703f714801e08013d5016a58800c12ba3000a20ccf3c00c83d1b9400c4885edc003e080095500bf78806008002232b9598805a4cb5fc01d8028a64022e1791a800180809e81000498809c0801e17006ed0802a092645b00003c80c6080144504b1b083c0081fbb300021080020800a9f1c8554801e080033d004790801c08007610d2138800e0804b65003fec803a08006df025b4880026bd0440042049dc000c00800f0d0010408058,
  0x80004708002f91e34f900a4080510b0053f0807c1404a80162023394025ad4f84000360247e4000a0824fd30000c0803608003fb440b4480140811e1b0048dc8016080030508e98080c608845ff000024816e0449e8002a086e6ad0001a4809808004b1c2b2c481b001de3c00720800a97028cf082288d95000016080169f006ccc80300815a0f002ae480622bb530005a338674000a08015c5007b78800c08003cbaa82f08018080016104b4e080420675fc00500de1fc00460806ff50008708044af5b08002208056f302255480f652d4a800c00800c897d2968809e03c2ec01d808003ad00713480a4080223901f7cc804c0807bb3000474814004a45c002803fb4c005a3966d800140853a1900014080660394e40042168070009c0800d01001598803a87bcc40014080529300aaec802a3382d800287a2188007204d61c036c16db7400ae,
  0xad438003c2986300028168900002c080298f001318801e08406e70004fc801602eec0001a23f08c003a17827800b608628cd00008c8028080371b01e65480680879c0300004481960806c5b002b20844c08b159f000028814a08007c300e5c4808435c85400a208007f7da1a7880043106e0001e080009702daa4804a08008e9007b50801008093c7000b10801a1a6efc000408009d941727c80063fd788005a0803cc70046ec80185d1224001808005fb025fec803c090d6f30000548020080a7bf0007cc801008003f500a6a4803208000e9037d988004a509f0002c062488005e08593c900027c809c0802bcd009f8480720ffea000382f56f00034080149f000d988152081a69f000cf480d21589800174087510100002880160805e1b00122480420800d13035178803608077f3004b24801208004b130b628800c086e64b0000c0800c02caa8005008006550165c88022084d26300015c8066,
  0x22922c003a080022d04dce8810a0800e212fb7fc80820800985011010801a080017f15d3f4802408016ed004de4802a1d50c003b40805551000f28805a04135c00160806511000408801404c250002e0800257108624800208040a904975080a8080ef630002e0802808002f90fd7d080780671a0007e45330c006c0803dab01fecc804429bf6c000a080076100cb7080440801565150b488006080112d0434148030096d64001213fda800f402d75000188ec5c0001e0803a2700180c80182990c40006084498700037880f20800851006a7c81661e24a800060ae9b400120800b8d00a60880620802b3d07f634803a0800269010230802a080187f03cbf480861c3c1003f6197eac000415a404003c0645e4004e08245ff0001688026126e54005408004d500c6bc8136080037700e6e88114080033b00f24080740808f150007288010080007f08003fd01f7e900d28eb0fc0026,
  0x80002f4678008360089639100004080360801b650027d4800c97c264011808003b9034b0c800e08243f50001f0800445dea8003605f364000c8d6f540062053860005808003a96a671080120816255000144801884026400060800377032790800e0b60a40046d206a800445dfb60001c081eab1000cd88054129600004e080451100218480142b1c2c01688e18cc03cc01a7ec029a02906000ba36e1dc0004028374002c3b6f9c0094589b84007a080015100c8b0801608028df0008dc802608004a304da388094080016f043cb0801e08002d705ba04800c0871b0f000084800875c934005a081eef9000b68804608019c7000d5c801e0804f3f01bb70809e08016db0057748040083a50b0003cc8024080029502870480660401a0002a8bae44003c431c1c007408008a501ef7c8016082c80032a132414021c0807d1d00021c802c,
  0x8018c7003e04810a0806713021b38800481840000620800293009bec801008038dd007f1480060801c8b003a50806e0241240154080080f7b40d4804a080aa3b000868801809101df000038800ad8b55c0030d6bec4004e0801915000d68802c0822a0900016080fa082c143000414803e03fbf0001008000490800067039f310134302228031c9babd0005417ffb802547946200058024ff00092080406103e97480340800059080017f1c06ed001e0859e690001688036cc4a0400c808004bd09853c801c01e45c0062c8cf3000b40f58e800281d1258004a100000d08000496a805d00240800edb3f64848030574f94000606f79000a008030d7007830804e080011908005cf017e750044030494007231e39800d22e5fc40010081436f000834803002c9f400202c7f2c0106080018dd66a58808a081673f0000b480263b65180222080150b1f2cc482163b8c580174,
  0x8000c1032a64805a02b700004608055fd00038480a86e429406080b3504001c39ea5400500804e37006d24805439c67c00060800f5324a018801c32511000360722ac00f20804a8f040f00801c083833b0006a880c651723c001408003775279fc801e08312ad000118800a05795400080f156400160810d80032080189b00aab4800a0811de5000870801808000c7012d2080ec0809f7d0005c8825602429400540913bc007a0593c00010080085d022ce08032085864300017c8066080553d01c7b0801008015d7320f10800204183400360802c4100b7e0801c2821c8006e8b250c0096567be002040810bbf0004a8848401b8100008080922f008d8080281c1e500020080442300d970802e02ab34004808005cb0037bc8050babcd4001238e64000400804c00030080010d09d9208042080251302baf4803201eb78002e,
  0xc3a614000c150804001e080206515060080540802ecd03caf8803e0f17fc002801c1c4005c081bb95001fb48094086814700003c80f0080039700675c800c080010f080027700defd001a0800089323c808016c9c78c006e0989abd0000288012039614000a0234c00048080003d0591f08068080016702032080100800e591ed5c0815e0487c4003a080030108003ad0102910036086d5d900011480308fc7e40002080b62f008240800c11d38802ac0806a7500a8b083340823fbf0011888042100002b0b5dac80626bae2000ca081e70700011480060800f6700e100802608035e701738c806412ae0c000e08030df0015d080b4083c371000268805808000fb217488801461c3d0000a09996c005a0802c39018b2880d4080b281001960802a0805df1007bec801e21c950001208020770013848046037260002a35930400080e6024001201e1b8001c080035f02c5e0809c08003cb139698801a,
  0x800b6500184480100978579000024803666cc000002083a9af00043c804c080029304ead4805a0807fb5001770800e283b7c00468fafd8007e03294c027608034630005a08014d35298006c08003351d4ee0810808000530bc8d082440e167802ee56ab0400320807d090014488016080033b05d3b4806808011d70028f48036080023b08005cb00d4e1002a08037f1006fc4804e09b84590000108012d0e5440066035b00001608002dd924bac80320576500036ae0eb40064cf218400362ef350000c0801c55007308801e080079d13605c80560800eb73e12f08012083c9890001b4802406218c006c04158400600841689000194804c0f2d9c0150080a4b900111c801408190cf0000dc801e1038d000129ec57c00dc0801163001f4480660800fd902b3688194143420001204087400b208004cd33f97881f408000c108000fb0181f103ba556c7c004008013ed0e9c7c8054,
  0x80177700acc88218a05068002e070404000e080121d00d5d08006047aa40034038dcc001e1e00c000620800139018a4c800408357df00014480502ebe9c0010080a55b00b70c805003f5fc000c0bb61c012a0800923026c288050080028103171881ae3e09f400bc0809b8d004684820a0800f310080208292065a6c0038080083f4a13ec80120281a8001c080035b395670800c08bd7c9000018802a12969c00180807c7300024c8002080585d00efb0800cdba5e8002a529d840076081672f00190880124518840012080052f056610800c080518901ccc8802c072a0001e65c510c02e25eefd000fa080227506eff482120c2ff801ea183ce4001ece52a800420842f650002f4800e08043e703849880223f57cc004408095cf001f5480489096dc000a080010f230c28800c0c50a0009e8d3cbc001612cfa80116,
  0x80397902517c808608046030051c880061025ec00188b51ac0012086d55300002880520800137074a0c80565535b80036096cec001008000df08001d3013d6500b00800b7b0028848010080038b004614802a08002e308002ef0262090024080011502c55080060801273025af4803001c46401220800c2f0405e083f008000bf01c700819203dc4c0304334f7400380802e5b08d98c805808031730053c4802a068e20003c0c1458000c60ec100002081340500055480760843600002027ea400048d80f4000e0deae8007e12151c00287346f400385d44bc00548bc4ec00463d87c800380800611028af8802e0f326400364f4550003808000670830e0813025f5c0001821abf0002a08003b3014514817a08005b312574880c008f0e8014c080019908001b700c3d100a64cc70400a408020690a06fc80240808dd3011e0c819608026270027788108,
  0x367a00001607f47c00500825d390000dc8096080100f01cd18800c08012cd1c13b0805a0800469128714800a0c38b8002a08006a1003b348038ad3c5c00b27bb7000164b87828003061cc78007608004931cf50c824202d9580504080635f016820800a085dc8f0001d4802a090b1ab000018805a2cda5c00187074b4000608001610a88e8801208004cf0096e4803202a880002a75373c00220800359019e4880065c2cd400b00802903001b44800466032400269dbab8001008308cb00013880140802abb00856080ae080038b1237e48042080083f662c00800c02f4b8001609b16c009e1f748000647bd2480048080009d037878803c496950004802b9e005a6c8346c02e8868614005602136800123bf7740016314778002c0808eeb00517080180800fe91e4e80801e081e5590001c48016080004f0387488012,
  0x4805402840800e350022b4810808008053cfb84803a080094f0761888014117bf0001e0800407080051b00cb5d0054080044f00e5fc800408006c523f9ac80488e0314002cb59e64000a08004cd013fc8806008004bdc21e8880261da1cc00101528ec00120801b0504d478802403a8f00078080f3770006c0805408013ed0f1638808a1e5ab4000c2c880c001e27b430002403e8380066080019900d6ec80500228940082080007f0b0928833245b714002807d19c002c0e3764000a543258002a080005379470c801878cb640006080f25f0003d8801a052bd4001608023f9020d48808c0805a9d003b308006080786100efb4800408010f1008154805c0238dc00b80adb2c005008022e50c8dbc81f8080154314ae2c82080801459003384809c8fe884003c080e8eb000abc800c0800d6906956480aa2389a800040867301000030804a03b7ac001e,
  0x7971f800420801163004664805a075530001c0803059001bd8800610e24c0038084454001806a90c00187e4da4009ab6ba880066b9a204001818ca74002a08035b70325c880a2080008b18d104805c049c94007e080591b00104082a008670df000200801e08008c3077594803a0465f0002a081097f0003e4801e6cf6c00008088a2350000508022279fcc00268f5a6005327db2e40006080007f022c5080c0080055d057f30801e2cb71c004408008dd002f8c8052547428003008006df1a0088802a03654c004a57268000580800b3f013c50801e01b32400023b7d90000a08000d30833ac80060800eed3a1f10800c08020b10049f880bc0e812001261fd4a40076080017f00b628823c082512100007080280801d75008be08056080008b7a49dc8004047b8c00d2045978006e0800c9100284c802e08003c70071708036,
  0x8134ef00011880042123d0000e0800aab40d17c80162f6d18001e08009f730bcf48098a3a8ac001008019a9001164801409391c002e080e04500715880080816471001118806008016f901b658800a07b774003292fff0007c082ec03000318818601c314025412385c0006233858001006dc68001808011fb0133c8802c08005952cb8b080100806689001a108042080739f003cb4815608007510053a0823c080a1ed000338828e1f514c001e3fdcd0001008018350f02708026022564001c0fb874001e51ced00008080120d001d20802a2825e4001e08000bf0800139015b31001e38a46400520803067001170800654447c00fc49c5b400e00acfb4042048344c000a080102b440b38801408005cbb42e9080160805dc70003248042682d400024080a8fd0085088018040ff8007408003df009b20800a229734028408062d7002924825e,
  0x80013300e7a08010080021d056ac0808c08018c7136f1880d005f358033c1306500026080014b00b7a48006051bd800760606fc000c094dac0012080bd6700015080140805ad3002ac8801608007d300d2fc805008020b10183c480b80fa98c0032031fe8003c24521001740800751005c088096774b240048ddcf4400de080006d03b6b08358080025102cc40800812b57000880806a9300072080260a586c00c408032750004d480380310b4000a25fde8005408079b70190e0802c39be78001e644cbc00a208008dd4de598814808168970000d8805083d92800b40807b2b002ab080060808fef004864800412eab4003c0975c9700000c801e080226700082880240800dbd0044a08036080944b000f54803004572c00860a86b83000008816e2f0e54058c0819d05000a1481940802fe70272e4802e08001850cbd90800c0363180024080101f001cb0805c,
  0x10000bf36ab14805a6a52480018081cce700029880280800a131405f880f8080570500798880fc582a40002241a36c00542c052c002a028800003601db7400680801393000ecc80601d255c000674670800060918340066080003b080011b04e3a1013e0800b1b006eb483fc049a84001808020a1002aec804c080128f00477c8048080096b3e8fd480240948b8f00000c800c0804417023e748012080003510bff080f208005ad31004c805e03f690026a02112c003c0815edb000204808c0808df500028c800a0805413000768801208041ef00d764805a10b120000208001b7080026b00c995002e0804f09026280802a01ae14000c071e8c008c3d9c9c001c0803edb0008ac80024b1c400030080079d00a960801e080325d003b2480d00a70f400fc44a78c03b434020c007a172910000a080035f017cdc805a4a1d9800080802eb701049880060801b4f00551c8036,
  0xc921c002070039c0042086678004e0801fff004354800c19256c000c396404002e023ac0001a7f2fd400780864661000044803a080017502ed28802a0804b3b002394800e08109d50011c8804804eae801d490cd000222081da4d000764820e01cb60008a0802d4308bd348024082c9090009fc8036080019904aa78807208006bb00633c80200d2ddc009624fdb8004008002231923d8801a080195b001f0c8058080163d000aa4803829fb34024a080002908002810a7d61001e0800a7f001b8480182a828c002c081068b00104c8028080338300dd1c8008b85f4c001802930c00040802f570007d4801a09f08d9000010804e0800e8f010a8481600805a770002f4857c08005b30171fc800c08001d3108bdc80321edac000180800b2d008f90804e2ad3dc008e0860409000048804408246cd00007080460fdf2c002608001f301c2288070060fa8000608058c10077348098,
  0x886cbf0000f88150024388008a080063d095eb4813057f75c0368080019104138c801c250dc4001a1bcdd80010080013905488880180807721000468803c08170e10002a0800c9c4fc800720cfaec0092b77dc0014e0801733047e44809208004fd003980803a0809c4d00566480e002ac7c00de08017f300205081b411ce9800c80821a91000d48801c0806e75003f608020056360001608001af2f9e2c80660800b152e9308801a080002f080009d2c65dd0012080774b00da3080360837b1f00014c80c008016a9003e3c8076023538001a0800469005e0480280728f400600800c5b16fc448012144b700204080378d0014e881fa081e69700009480d04903bc0012c86c70003030baf0009808017cb14ce40801c080ea430029288006dc09bc007404decc001208fcd81000010801e080be7900073c801614d228010e025cec025208028db0a0f3880440800eed69bec0800a,
  0x22041000201c1c300012080061703b2dc80100815703000234800e096ec730000108066080206300934c806a08000e308001eb0726f100300801e0b00d050800e082417300007c801623e18800300ee248005a03972c00bc080012500c40480dc08005fb01d39481ecbaaee4028808000a7080013311844d019e0800c952a02a0800e0822b71000c5c8006082ff95000478801208006f1017164800a0800be1087240801a08133f7000ebc800a080080f00ab48805a0806e950070ec8054080043f1c74e481d40db09c01200a601400201e3dcc00308e36fc002a05f8c00036080077916000c805a0811bdf002c2080120dca4400100800b9b4b4ee4800e080103d002fc08094080017508001d300b0b9001233fccc00560800935018a7880b8080d873005358801a01af5c0132080037703d54081620804f87034cb4807c7c10ac00a2081ec730003c08020080594d0027808012080042d00bb94804608000bf014eb0801804d1600014,
  0x800301009b508046080003508001010528b5003e06fc08000a1a820c00320fd8b001fe1bda6c00120809bcf000190802a080c9370002a48024033e4400460809113001c3880540800067024c00804808000c50fcc9080780801f9904e78080068f2c44000872994c005e08018b3000e5880325387cc0012080002f080064707ada1025c080f0bb00508882c6095e4c001c080fdc016e0727f801223d7a4c0154037dc4024602a5d0002c080026b0192b880120809b630003f48030066c4c000a020ee0003001e900000e157eac0052080062f0036c080120800e6b1ea32c808c0800a810142c4800a081963d00009080240800eed00301880420800a930dd814802608322b500044880781a12080024080150b2aff20800c03c488006c080cac90056b080ae3c4ba4008a08012b91183c084e60b37ec00d80800527050654807208c714700002081d2080265900657c8066,
  0x80015b72c804802a08003c7277c988032afeb8c00660811a3d00042880e2135abc000c7f4bbc003612dda0001a08353d5000154807608002e743a40080e0083857300004081c806389000480816c670000a0801265da6c000408009ef3e78dc80060800ffb09adb88006080427d00e85c8092080027708003d700d2c9003408003ad02a51080240823c5f0000a8803e08003a109de7c804608002a5019500804e08006cd0169ec814c0804ea1000c1c803a0898861000048803e15aedc001c823b3c002a551a90015c556d58019208001a518117c800c08029c300237c8014080045d02a1e4801618ad2800300519a8019822c33800d2058d0401340c57f51000004801808011d101849c806c0802a6b07cf9c801c075e34016e1bb790006e080006d02ab74801e0a5eae10000088006155dc40034025eb4001a0800a6f09e41080fa0a88ac003204a2e800ca095394019a,
  0x812c530002a8800408024c50051f08038077ec00004080be930002e88026083877d000044802a0804e190010a88060112fd800a008023c909b118803008545bd000288805408004a302ca908038081066d0003a08048ce3e70004e083647900019c80721788d00028068dc0001a08024cd00532480ac6abfe400e608026c304454882140609c003300800c31007fe08032080cb050004ac820e26ffa00162082b44700045c800208001070519c8800a0d4c4c0098080886100022c80480801afb193dfc80180800251017614802e08060850005e8800608014750013ec803c08026c9000744801208001f30401108042080213503abfc801201cff800140a2ec0003c08f8d80006080671901954480183d2adc00600801885001fe4802404fbc4004e0800209010dc8837208134c3000d6c821cd5ecb4001c02060400620802da9006950800408078610009188038c3cc880004085aaf70001508072,
  0x8010e703ef1084c434a52800460479f40024080013713dc94800608000591763b8804a08052bb002bf4807e07f83802e80802dc5039098804808058ab0023c880a20917d400280800745002304801ac5d8b0002e029a6c00420801625002850802a0f6f6c00662d9030003c081dc5d0003a880ea0800c0b84eae4800c0804b31009dbc803e1b72100048044e600028219bd00018080009d03cde080203f70a0000a080010f080017f0a97f50036080489b0044a0803808018a702e810801e09e14c0022041970008a08019cf0080c48014080cce90005bc800a080008b03972080a808002333cd6b0803208000c10f9f4c8004080f38b002f7c804e1f51c80030080020b047568832a04ed2c05720801a2f05e81080220800a85001e2480426ed378001e08003fb1724f480380803f650333c4802a0204e800ba62665c00520800cb54cd01080021fb1cc00648b45ec0026,
  0x800fa10048f4807e03c9b8001c9baa20003e180eec00b2162300005c0c99b8001c054390003006e91000c80800c832ecde08052080bd590015b480620800ce56619a8802a083871d00023c801008008bf01a93480680800f5901259c8010085de6b0000fc81629c37b0001a04ff34004808004fd18874c807c1c1f040078080041b02792483300842f2f0004ec83320801fe10c51e080540805539002a8880ba1cd714002e114bb800800227f800700800b231168c8801e08e53c9000024802c080f21d002bc4804208080c9001d30804e080657d00ceb480340368ac003004a97c000808036ad00042480d00899c4001e080017500a92080200891aad0000a08096a69a8c001223e0f0002208007b50280a4806e0800df3524e7080423daaec001e03293000d6080006b5057f4805c08065ad0005d4804e0274f000249a1408005208000710800469075bad002a,
  0x8021b50dc9108022085808d00017480120800115bfe0f8802a24fcb400069f0a38000c080509f003d50822e080010105e86c830e08c3a09000038800a4851b400125e2180006208023c9000f34807e08066070016c0800a080183b0026f48030195d2c002008013670357ac803008004ff208aa4803008013f90033a4800c0843061000094806008020690009bc8282080445102a67082320f5de4000608001612cb800800c08140f3000ac880980800a7501b068803c0f3140006c4b50c800046463e000080bcb300034052998004e0801feb00075c80020803e8700041880600802f830189e8824c0ba410000a080087103e52c81569e1ab001ce08006411a00dc801a01b560002808028ed007950800c08009050093a880982f8538000c01e5900042080ea8900026c80de5e64f0000608334db0002d480d6080f23300328880500800223080026b03e16901840803e77001b308260080006509bf30801e,
  0x12bdf400ae2f0fd801cc5cb53000de030744001a08008a500fdc0808e071964000c080036d571efc8038080035b005e9c801c0bc7cc005a2e3e30018c66f408005a084b4d500017480084a1d94004c038b8c023c08001510394048018080cce5000b748010087b23b00003c80bc0802597005b4c80a2081fbe50006b8816001fb48006601b0fc006e09c9a0b000010800a0835b0d0000cc806805bdfc005e0807a6500e31080ec081cebf000238811e02e8cc00aa080033d007c5881fc01fdd0012e090f2fb00004480400803be3004eb4800c0850ce700003c803c080373f008b74803608028f708803880560817e390010f480de089a1830000d0800615691400284dd774008608002516f0178803c5cd3b0003406007800320800bfb0ffbec8064080050b17ce5c808c08016db04a9ec836a08003f15c7b7080863998cc000c034dd4000a08029d70cc3788074,
  0x81c45c001a0846ce50000f8802201cf140024080157d00c354802005376400580800125019584806e01de10005e2d11dc00b408006fd95c22c824208012b500660881f20800827073c2480ea08000490a49f0823808005ad599e80800c02a618003805c10800060c7a44001e08164e90018d0807c0fad28003e0a7b0c006406a374004a080067f004b2080469e202c00c808162c500013c80be0800251016ed881020801e2f02e7c48084082306500009c81d6080035508005b300739100580800e3b0049e0801e08098fb000da4807808014b70f3234807a1f5dc0001208013d51553448070080ea190002c4803803ea9400160800151411f6081be21cb2401720878f830000c080e6044384000606b5180012080cb9f000ea480e4084f4ef0002e4806608019ab01ae10803459e3c80080613f180124080118d01ea8080a408010fd0198c8804008161050000a8800c08001d300ebe080fe,
  0x7e99c0024080cc61007c8c806835eccc001608023c50013808012087c747000054803e0801b23056ba08030083d085000080812c501368001601b204003608039b300153080660802485008ebc803620dfd800e0056dc8018c100008315088083845740e8002805aa0800720800a9f0140c4808c0b67d4002208af85900001880120801bbf03573c806e08005f3009e9880700800ce503d668800c08020b10009f080140801c8b001418803a0826b6d00006c807808016c302e8848030080061f0d7f64809e08092ab0003088034080001d080007117eda100c8080531d035e3080168b1d3c00320805341015dc081c2082634700067481420d9ab80042023244044c0271b402101cdd7c0132025d38000608010c90ccf74804e082c5a50000d080823c5d2400240368dc001808f4b4000c085262d0000b480180815335002124800e082b04f00007080480c508000340b2038001e,
  0x800d2b0031a4807408002b300ecbc809608038e1029a20802825bab0002c080049d0f9b68801628bc84001e0804043056310804404793800dc035cd0005c130d0802bc080081500df2081e204375402740800cfb00297c80020805b4b008350808a080006d08001bb0810c500ca08367010000d880a2080044f10797c801e0809ba1003558802608010932f1a248034a8516c0054080068366d074803e08001b702017080942fec68001a145f0c0058080026b0b226c801a0c43d0004c080637f0004c8806e45edec0024053f5c00303b650401300488c400060aeeb8002c080a45700a270800c08002e7071c08809401a910006209da38b000014800408079a3000da480783d3d64008c080badd000634863c1c56ec0168040d44006c0800cf10106848064084f66d0001ec800c08007ed008dcc802a205d880008080038b008408800408002b31e4b90806c0800dc7001968805a,
  0x81772b0001ec80260802209003c28805823a588000608026cb00b994803c03ae0c0044080127d0c284c802808014e3009ad484765510f003780802ea30362c0811824c87000080eab0000540847fe7000248802266630c004a08018eb0375808010022020000c080326b01baf8803c080013d086b50801e080135d001e3c802a08001cd0204c0801a03c43c0046d0a8800018080003d080017f050f7100020aaccc005e7fc590003c081168000c080031d01a400800e08000c10bec548108a1fd7c0052080160f035610809e08019330f33ac8052080032b08006470069f101b86cdae000ca08000ef012dd4858208002a501d778804401fcc000ae01fb4c0040090bc4002a7b147000081e9b8000600e06c0001e4fd0ec0004080041b028f5c802c087954300002c8034442bfc002605db30006c56fa68006c057740002a0851967000064801c,
  0x8048970345c080320809b4500a0048088080204703f1bc80f6080062f01f0e0804e0801e6d00501c80560886477000038803008002411094f88060057bf8001802ba780034298c20001292b434003e081259f001fc0803c081127f0019488004080033d04f140805a080010104395c80360800b03011be0808c0d0178001e8380b4006a0800239080029502c6b9002c080038f00d6a0802a81bc54002821360c0080096e8f500002c806a038328003e05d854009a081e4f9001488821202944c02d603f1d80322080787700ec34805c08043af000904805e0803b230010b0802008020510767508004dc5d38004475b1a0006609196c002e08023dd003b88802a080378d0067a480061c4f28010a0808baf0124c480120fdf6000160808ebd00048c80260a8bf8004e3a62a4002201e19800061041cc000cb431440030098ea4002a08bffa1000030801e,
  0x2fac8004c0800b9b002bb080381ef2c0003c0aa5e800820800527006bf4801e0800c5b04a0e8802408006fd00a8c0803c5ccf880002044ecc0352080035f15d0e080080604f000221a06640008c7affc0006105fd000460989b9f00000c800c2b1de40050080066582e22c80847a644c009408c674500003c80d2080004370e6a880ae08003f505a114826008002bd00749c80460800a7b0060f08026085048500008c8030080033b008f6c806008002c50573048010120e9400120b484000560807c67003ecc8024023c6c01020806c050130588090182f98000c080010d080052f0186b1001c13912800665b1bbc000608018d7029b8080120801b7f018a14803c020874005a080002b12d41080320800853001bf481180e7ffc003253baf8055c06d380001251003c00a408008ef0103848006080d39700095880106b617800303e51280024,
  0x805a9d001b1c8016100001346080080060953dc001a08001f7007c40801c08009e3001ed880420800e5d0e5554804222098000620800e5904789480b4024a0c016e08029bf001138800a512a54009008df32b00002480068c17c800020807d1b0002bc8034301c8c00620800fe9002198805a0800dbd07a15c804608005931a998880482f9718000c045de000243e4b58003e3568fc0166081386b0004b0827e0800a6f055abc807c28b2c401ca08186a30007588180080064903ec98c030d57c28002a731974000a0800301007140808ac48b7c000c031eb4003c4826ac001a0807e9b018088801c080c0d70021308002392b3c00580880e39000024800e1272a0001008004cf0036c080cc0807bfd001cf88060180be8001e2426ac036802d9ec000412a88400aa0800053c41c80806a292df4003c0800ffb00882c80449bcda40072,
  0x345c6000360804fb7008574801a08011390995c080041f48f80006101bd400a80804a57032e2c801e113220007a04e2140022080023326bcf8801a08013670278bc80460803bd1003138803608004c7102834805a0801c99007f68805a08afcbb000024809008000834cdab480022003f00012063094004c080d1770009e48134081799500068c81c20802f29003218822803911800ae0804db100100c80040977f4001e08038210006a880440801da501ced08064080015b01df8880180800eed4c0278800e66d9f401da08019310253488190082a23f0004f8800c025c500018080963b001260809801c250009a080001d07d43c80060803d0300735080360893f61000024801a52d7d000220804e1700314480240914c4007208007f7016c2080360801d53000f6c807a0800e210c2600803a089f040014113dbc032a080017b099b90820a8389fc007608033eb0007b0802008629000d2,
  0x2d12800280800dab1c70e880c0080180700c0a8802616a9b4002807071c003e0800c0b85ef80804e080017b02014c81360800e7100f94880a40801c810cef3081423fe84400560325000096080033b02e78480700801a6b00168c803e080cc59000b08825c1bdbc0002a1237d40048100000dc26ea480260802597006a9080be0802c570019148008080062f01f97c800608000e90800593029999005808004ff065ad880a80b78b8005456091000fe080139300203c81c8080006d553b04808808003a94a964c803e08a112f000058803c0800a3d004540805208021731157dc82060daab001840c87a800264d39d4002e0803263028620803c08000f103ab18803c080a6df000c9080320c9c4c004e474790004c0d174801040806485000d1080ae080a5770002a4808e2996580056080242905fe4c803408035770501b480a20800119126f00807808013eb0042f08014535178001208040870004e480b2,
  0x80000d174180801814be3000380801a690a2aa080900808335001dc080420941b400400808ac1000d4480023c72380004080267b05dd50801e080039769348c80620371f000060802da100961c80460802239011d48801808029ab008538804208194690000e4802aa8cc300002051394001e2d4cd0003002977001c00803b9f000ab0811c08028d502421881b61811a401ce08022630024508280526cb000c808004cf0111e080e20802db30191c4804a08015f70064b8802a0807fc9000fac801c8e6f1400120805dc7000f7880260803e41002b1c80040a01a4f00000c80260800373080044f0069c900460800af1abe8d4800c080cac900644480240801051024d5c800608011a1004680800e060f64000a0800fe900fd50801408016b504d4c880a208078250010f4802804f25401e005175c012e02b97801720ec8a40314082386700088480367a1100003a08028f700060c8084071844000e,
  0x81a5df00009c80140800c5b00fb8c802208005cb0184e08060090ea0003208084a90012948004026f1c006608079cd010ba8801e08018fd02097c803008001a500bb74808c228614000402c52c004e0800ac1001b30806802e9c000040725e8002a2cd06c07a039bdd4003008026cb07d3d4801e01fb080016080004715cfb4801e080071fa483e0800c0e2488002602cb04001608002ef053df080600395d000120808dd900027c805008017b30791b480b40800a6109125c80ba08345a10003d08060ca23d0001e2b9db400460605b8002a12de24009808007550592c482b603c5e8002c0422e0003c08251ff000638801605b23c003c08005ad006d4480300856c23000084806c0841fdb00003c823a97a29800d208000670b7d2c8066883de801520800f471bf9a480dcadd5f4006e081471900055080660801db300f284801008006490330248042,
  0x8160250006a8801208032d1003fcc802a08027a700c2d08012081264100399c80a848185400c65691f0003e02e34c007808e1827000064805208029750007208056080094d077d648006087a12900005880300804fcf00420880640800a67027180802408004639160f880060e4c240090081a4c1000114803c08018ad001134801808003a918963c85ba080388f00733080e207fc8c003608122ab002640801eb02884001808000e508003e501c6a5004e11c448003208004c102e6e480a0054c5401444311e4001a033ba8001c59f3a00014080164f06486880060800265080042700c60500408efc44007a080085301fdd8802241badc01200804955009474802011e1fc0030066ba4001e85b238009c03fbe000960807d09001f6c8220080289f000ad482240800ddb7a597c82380ad814011002c2cc0046436c50009e08096d1000d7c8006894d58004e082e45900007c8070,
  0x800529002f4c8038080357b00aebc804204df3000ac0329b800300800e8700d098800c0800209010560801e080538101547480200808663000844800a049d1001f208263cf00006c80300800b030035348062025e3800b401aaa00010080006b080012545cfc102f4c04158020a66b1fc006c080029314c9f4801208001b15664a8802c094407f000010804e080032b08004190097f5000c06e674000608001f700d9f0804008036e9001f508020084f33300007080180802d9d02324080240895b8001c15aec0000808018d9007c10804e0395d4002a0a1cc00016080a4d5002d9c800668eed8003c080156719cfb0802008000e30800119276f51040e0800af3442694807c082bc0300024c80620800a130fc2d8839c0802eeb0016c0827c08010bb011968800c2067d0007e08044fb0123d4801608074390107e8800c08c838d0000908008bbdaa0000a08451810004ec803c09d83c002a04110000080800e9b007df08004,
  0x113d7c0060080032b01af7480163f9d500002084cc1f000094804c56d48c00d459455c000a7972c8003c0668a0002a08012bf00116481880cf1f4044a0801345059b488282080529301891480429f39e0006c162cf8002a080045511bcdc8004080013d02f994812c3a671c004408088fd00028c802a08007f7129a18801c332640005a08025cf0038348006228f0000020801b05070274804011f73c0036054870000e7e09ac003a0800025095880803008263ff00006080360800053052c2c801a08006cd7eb980808e08040b700ad3480184a3a3c00066bf1480036058a1c0012059d48002a16313400ba08004a300e97080840808ef700019880240cc48004f2080041919e59482ae081093300014080120d660400060803c8901ea10806008155f5000550802208000c508003df0782dd00c2080b70d001378803c3a12f000287080c0010e,
  0xd4938800180800043157698806c08d73410000308006080215b00153c802a03e85000121f9c5c000c08000e33ad00480d4200a64006c080042516231c82ec081c50d0000cc809c08006d90048b480367c6998001a9592e4004608001f7027f188044080b53f00077080100802ec1008310800c2cc56800360801d7b00a95c800608005ab071e80802a080202716a2d4807a5d7478008a08086ef004ec480120800049b0f900805808045bb000390802a141a2c0008080230b0084ac806008002593751ac807208e8e800f40800a1f018de081820800b65017f2480f408006f102a504803e9c0f280100080c01300025882a2082c1c70000a482da0800281089a00801408e6a8003008165b9000388800c08219b50003e0802e0809bb700029480660824ff10003a8802402d1b00002095b3c006c080649f0031948028080006108001394eb0950056058f7800100806e93000438803003ead800cebbd1440030,
  0x8264d700006884f82e9f88000a5c17bc0036611b08003e9bbe8c0004055be400184dae9400020829eb10003208022080035500afbc8042,
]

theorem S0 : RSFrame.seg 52999635000000 52999635997832 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000415541500514555555454114551450415455455555555555551505555455555555555555555555551554555550515555555551455555551555555555555555551555555555555555551455555555555555555451555554555455555455555555555555551551555555455555555555555555555555555555555551555555555551555555551455555555555555551555455555555445555555555555455555555551555555555555555551555555555555555555555555555555555455555551555555555555555555555551555555555455555555555555555455551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999634991808 0x0 D0 7654 = true := by decide +kernel

theorem F : RSFrame.finOK 52999635000000 52999636000000 52999635997832 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000415541500514555555454114551450415455455555555555551505555455555555555555555555551554555550515555555551455555551555555555555555551555555555555555551455555555555555555451555554555455555455555555555555551551555555455555555555555555555555555555555551555555555551555555551455555555555555551555455555555445555555555555455555555551555555555555555551555555555555555555555555555555555455555551555555555555555555555551555555555455555555555555555455551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999635 * 1000000 ≤ n → n < 52999636 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999635000000 52999634991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999635 <= b) (hhi : b < 52999636) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999635 52999636 RSData.cov b hb hlo hhi
