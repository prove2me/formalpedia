-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065129
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:31:01.288924+00:00
-- url     : https://prove2.me/submissions/6b36fa22-1e93-498e-96d0-c125c8197532

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065129. Every even n in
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
  0x4beb080020080253d004898803639e56c005e22cd40001203285c0032087bc71000028800408028db0144f080080805713001760801e0258c400ac080d82300090c80240221dc001408b4a810000148072084db2700006880c60433fc002a080015b4fa6f8857664c8bc03b408000ef080016f01b4f500c00800df300d6cc803a021750001e08004bd5af564802aadf28000482f2950004408015bb001e68802a08666c70000c4800a0804291044a00807208007c90556ec80209b963c001e080079d036560800a0821517000b7c802c0815b4100073c803aaabec0005604b92c000a0ad100006008098050024c0801a0803dc10006a4802209f468001e4289040006080332f02e68080120232ec001a0800f0d0cfb08800408a8a0006e08016f7000d6c80dc080016f57b2ec807e080109d00183080120832e550008948008d6e8cc001c051534002a098490162c,
  0x570f4003a080238f0007f8805008003f501a2e8801c196f50005a157ac40032080760300a598810608fafc00026ebcd800522f649c0014085301700002c80400800fad00600c801e0800c9d03a0808014081943b000db8802a08011a70ab5a482080801223001194822e0801169113538814a0314dc03e408032e900174c802c080af2b0015948024080020b0213448012093b14b000038802a08813cd00001c8006080003d0741f88094c1c0b00018080034700714080380808f15000650801e19dfec004c0a1848b00000c800e0657a0000c0800d0f001dd8802a1bcecc00e80719040006cf55f800180a15f800380800059080016706263900ca189a7402f415483c001808006f71dbecc802008011a10016f4803623c3e0000470d1a806b408001c900b3d08006022d04006002f1fc0026023d58001e080ea8500014c802a08003f1017318800c0efd500064,
  0x3a39c0028056994001808009070155ac8036080f9a30001808020b4ca4000760800e2702499c81e8080016123bd7482ac08003e503fd9c8058083502100027c8066080bc77001890801808008bd002280806008005db0057c080da0b09a4014a08010f1053998817a0808c530002448124ccd824000c0802735001ee480780800185080035900933d000607e5b800540800a3d00c180801a76415c003604bca000280807c0700381080268dbc54004609949800120802513000c6c800804343c0022080062b003cc08048084de490000908036025fa4002a0800043036c9080a80ab960008c04d948017e01a5a40018080006d058014803ccdc97403b6081b4d30014688036080623b0005a4800408003e561041c8014089288b000044804e01acc0000c080014b8f26d882bc44487000e68dd15c000c10d62c002e080217d146310800c218a48002608008f501d1648048,
  0x819cdb002054802263e040000c2df9d800180aed380078041d180026d76204004c0c34a40006080003b0b2ed8804e0dfe84007a01c38800ee080050300392480aaaef368003a0ab9b400142aa10c00461db230001e080025f011bd4801e081790f00025880503b08a80082082b27100021c80fc082aaed00096c8174090564015e08139802b608059890145ec802422fe6c001e533e6800a808002330094f8802a08000c5080059f0182dd00260209f80058025878000e0955dc500001c8006080b867000640800a1647fc00500804b65000e24801e1786300012080c719000904805e080008b228f908080756f700052020a0c00740800e3b001124800c096bb0900001480c0027f3401c8080aee3006a2481c61d9190006008bbebb000030801408a1ec700008880a208000b3182fcc808208000538688008018080042500b3708032,
  0x9cb148000e03859400220f1698006624552c0030080003d3326dc803647133000440800d8d01f92880d079a62802b8516df8008c3c4580003c0807a5f000aa88040081e08900022880688f48f800b2080539f000a14822808ac1a5000024825e190bd8002c7fcf3000060801db7000ea4804c080eb6f005574801a08091f30007a8800408470b700027080062e665c007845a9d4003e06bc98002a080024100a984806c080306706bb1c801c4a4cb400320800035456d70803a121d040098080539502e84c80120804d5900503880060d3d8c000a2d50b80012080026500705c8008086fea700017c805e0800a7f03f7388062ca5f8c0172080016701701082ea08009e32bec048006090eb83000010802e0800e750068c480140801d5d00b414802209db1800380802a5f003cc882ca08173e3001564821c0edd8400900d23c4000a040c98001a,
  0xf787000420d0064005e1a8c50000208e182d0000148004083a3ff00018c803608003df25468880e60801ec5000a94806008399dd000454802802c5d4004a09d014f0000088024263e60012639b6b4016e2bd728052208153d1000de48070066d8c001e9cfd3800901615f80042080172307416c8020080107b0032bc807e0d1108002ec0beec001208008f909aea8801e41a69c000c081ca03001014801a080067f0622f0802aaf492400760469b0005a3ce8bc00320f33b8009a08003fd08714480080800acf0088fc80ca080146b32d300810808006df08a2d08296235e740022024d80001206c654002013d30c008a0c5018008e080098f004b0c804469419c02c4065cfc002808d3f7300003c803c0801159002c4c800e080152902f518822e4860940012195c58000a08006d992d4d4801208003d700d8c0800c,
  0xbbeda800040b39d000c6080009708001bb03ba25000e036578004249ba4c000a08072550002d080800800655011510801e08000ef17c6d480ae0220a8005208104b3003c548014186a240010080019108002c500a97500020807e71000968803a1a5b6c001203d0500054080033d0340388008088e74d0001188054595c7000540d8698005408009e3096e2080484d96b000e208029ed01d66481ce0801f970036f0806e056a1406402dd974001206a770001408002e31d2f188048d7f138001c08001990f03c080140923c0d000028801802964800400d4178000208004074c7c8c800c079904002a71f758000a93e1cc0008082d20500007c8048032d4c00180800c61005fbc8004080091d346074803e08001677b9e50804638def400380888ec50001048022080af130006f080080f32c000120802ce100139c803608002870399d080280837f0d0001208068,
  0xacf98c00380817807000844802a08006d90077d88012c7a62c002e1abe78027c080bf5d0001e0802cba77a8002e0800b3f0151bc8012080830b0019f88038a2e438002408012311d6b908160173a3002900810d890007708022022b6c00a26739380006080a651000ce4805a904548025a080175d040d0c80ac0660240056080011b07a8f0802a11477c0042080563f002108805a0d0b14002e0800065051ee880922c338c002a7c0e10002a0807a9b015a4c807c081e34f00135c805a08a3ff1000030800c408dc8000e7ee7ec003007516c001c2da08c001e586f38003208cb167000014802a081c96d0003d080160806a87001164809c0803e77030bc4812e08153550002b083b208005bf00dbb4816e048ff00092082837900006480360e0440002e082e93f0008348036216ca80060089d780018021468000e088aa37000094805a,
  0xfd37800362729cc00823d5b88007408007f7101db0803c08065f3005a888006080b6e1003ebc801e08091f900019080282d924000020d58e4005a055da8001008000b502a858806809f5bb1000008804808634910001a88012c68ad40046080143b1094b8805a08004e102478c802615443800360e25d400ba09c568008ea96bfc01f4166b1400302b0b4c006c01dcfc00420806f2f001d9880400800607002c5880562d24ec001c055a1c002a08001af00e280805a081693300144c806857e384000ad455d8002018710800a20583fc009408018671839cc80e40a3bdd500000c8270080023900e87480620800de70293b0809a0800dbd18c72c817a0e91a800620800aa90db2548030087bea500014c801868a5a400a209ad90003c168bc8005e5ad3ec010a33f3c8001c23379000d42baab80166,
  0x2f0f0400b00800853b7c8cc804c48aca4008a080265906ff48807e3787a4000e08fb58d00004080420802eb10005e4800c08016db0e225c80820596a001c4080446f007a9883a2bc1784010008000b52139548090081c5e900009c81160812b570010b8813e080172300271c8028080b2130008f480240af6d4003808106c9004a2480720804f3f000b208042080022301ce4480d2080017f08003b9011a59004603e79c0012278f28000ea04d1400760806fbf0012c0800c02f53800800808f4b0001b88028467aa8004e080244100114c800e08006cd5945e0800a6a6fd40060023004003847d3340040082fc9b000624802a080022d1a76d880680801127001f5880301eb39800100800ae5012a68800c08008bf003a2080c61a34b400600865f2d00006c82101aa17401b603874800ea433b2401c208c22ab000030818c5d676800688ad40800ba01a3240036,
  0x8001f703471c801a08766c30000688012b72dc4000a0a7cd00272069cd4024a048618005008013912a6cb882b208002830ab22480b2080005910a850800c5cf0b8002c0801bf70062e0801809effe9000010805814b680014013b500005a08029470371a48016385f2000aa52fedc00700731c4002c089b19d00007c804208018f5006b9080040801ec1000eb880240808321000840809cd01628000c02043000660755dc00500803091002af481200c5794011e33fe5802b208011fb001a94817608411bb0001288096081723d00052c806a7f7bf80036073e6c002074afec00182abb54009a08005d1003078803c080b56700099080267728ec001208016bd00db4080040807a7d000d08800c08000714cb7208044cea7180010080754d010ea8809c08008db0887408026080064906b4ac819090db6c003e0804f7b0011688004080269b0029708036,
  0x41a48001340803d430007b8844a0801247010d74800a575a30004808005a728b2a0807e080f04f0000fc80500800b89001384802406de7c003a092f52300001880a2caefb400963663d8010204848c008c0f5c9c00160801aff039c9080500dc630003077657000ca1a427c000ec921a0007809b8bb700001080b80800dab004440803808030d1004f30807015d0b0006605b16401e603811804d0093b98005e0800d2b007be480080809c7f000a94804c2b9c2c006808002e3103d24801c21843c0008080082300246480180802c2f000ebc804e080004703a1b080300800935005cf080220a6a4c002a38c8f8006802baa8007004c338000c0802a5f003a5081a00907b0d000010800c08003fd17afe8802209d1a1f00000c80ea0d1340005608047a5006b848018080d4a5007bc48018196d6c001c2e638c00148a0d7c001c,
  0x80792b0125e8800803cae800162e1a6c00a21bdf6801dc083b243000380806608052ff001fcc805a256700004606930c0054080653f0039b4809e08001a5443510807e08011ab000fa4803c083c68f0000a481502ad204009c918df4019208d5dcd000020801c9aeb88001808c8ee50000488024080004308003fb13dfd100180801e2f0009c080262b462c002e46cc98006608062e9001eb480300800295005fac80240212f4006e1321880256360cb4045808036070202fc8150d044f40018080026b4bf6ac800408bbc0900008480180812b99000894801202db4000300e02200014081d4800960812413000524809c080076d051fd480641568340030abd3ec0030d10de4004a080552b000298804209979a100001480400800683028d7c807e08007450023288020080079f010a38805208007c30d53e4809c080020b0d3f2c803e1b72a0004e08001c91557d48202,
  0x80085f001ac08004196d580030acd4d800540801183001350808c1e1538001808c4fed0000988010d8b928001a080011b0800133020b0d4012080076d1c2bf0803678c1e4001ed730f80076080440900a1f480b408021b504cfa480320900b0046e080739300307c811208008270570f0808cd7aa4800d60b67cc00241e86ac004205ca000024081b5c3001068800e210704002808008f50106ec803808008dd005cbc803a0815cb50001f880b4080005908000651d6d0100ae0805c05000abc80140640c4000609ba67b000010825c0800b291211588014080139338e570804e08005bf080067f003afd00a2093e30001c079f68003c0800dff01c200809008004a910a6a083300800083173b80807aa59824008227b29802180803cd10003b880220800c911ae29c8062073c30002a08060650227e4808a0803c53000758807c0b47b00072080529300519c8006114c0000180824feb0009f0800c,
  0xbb69d000460800bcf06345c8048080e4c70000fc802aa345e0003c0800a75001938801808000df013cf8803817f588003a08018c10d49c48012080085d04b2d0801201dbd4003e0d3e50005208005f3450f0c80120800e2102b7288078080b26900016880480800e75096fa8803c080959f0071d08038024da0004636936c002c3ce884000a08006cd0222d8804208002dd883854802408ebe6100002480da0801b310e2f78808408009850189e080a008000bf080025109ca21000602dce400440795d40004a93a64000608386810000488020081ce7f000398800a080010107586480025087e0009c0870771000058801e988f6c00220e1138002a080392f00825c80300821559000bdc80b07cf79c0040281ed40320988ffc0016080069d466698807e0801ce10742d4809e08064db00167083400810283000a5081b60439d4006008939cb0000e480928954e000221bc60c000e,
  0x8009711851d8806e5a3d0c003c30178c00400a1157700000c802a0800eb11a3c4080320800e75304ef4801ccd07c40660067d7c01ce0801cb5002118806e50ba9c002a08227b10002388012793c24003008000899fb654802203f270008c080062b16778880226d977c009808007b506593c800c0800b658e8e2c8012080013300c238806c01bb3000226c09cc000608003df008220802c0804f2500161880763159fc002a46f368009208066b9000f44800408034190070748008cd184c001c0818e7d000354800e28c0180058080146b0044e88012081ac0f00126c803e08002cf5631288138080098f00e73882640800fa12553d080060809d15000e9c801e080399b02d4d884c2080a2950028ac807c7902cc00240846b6b00008480c00804aed00945c8078080064d08bc2c80901078d4006e06cc08001c08009d90307808074981758000408037ab028bf0807e082731d000c848002,
  0x264e7c00321cc708005a35c014003008005a700655c801e08f7680034080002b080015b9631b100140805e8b0044488028085e267000078803e6ffbfc000a08029ed0060d880200ad8480006060004001c08001cd0bf934815e080dc800c4080009d127b60817004fcc0002e04a5a4002008076db0002bc803c0804133017cb4803408000d3080017b04035d00140359cc006008011ef276c2c807c08083d5000d4480600834f9f0000fc800c082fc9300099c800e080102b00425080be022cbc003208e0f710000708058080298704d8208044097bf8001807634800e20b69f4072e8f2bf8009a04b6b4000660da580018080a3d500097880320f3d4c006601a0f8000615d31c00308ec84c00360805381001030806c0801ef7000848808e08013ff00a4ac80240356dc00180e1e04002002defc000608a98010000c88040355a580078,
  0x10cb0c018e128be80102081c23100175c814808008ef5032a4806808004c1008dc4800c0801cb516508c80300ae61c015037f454002e12ccc0000e0800ec3002dbc807e0800463007cb8800408000a7023ee0800e79d96c000a0809c4d001230805c02b858008803f5e800480801159037ab88182080026900cc1480e208005fb47f9d0807ed70dfc006640dda800f008088d300055882a60800107024e64803e0224e00088081275b000210803e1dba8c003a08000c708000f109066100fc080377f004c6883e0080082900299880601880180024360ca00010080016f01e78080780771f00020093ab5d000010807e08074b7003ed4802e080722501cc0880120800d854e768c8002080138b001390802e080017f4cf82480267e3818000a0452940032061130005a080099b0119b480280345b4001a030b48008a08007e100239c80240706f4040608027d100e1308282,
  0x1c6cd0008a084d94b00015480e80800527019b3c81e82f362c00340b9fac001401b0040030068a7400ac25d0ac008c05a5d400640803b2d000b64802a080c1810015c0805008005950c48e081000800175978ba080d492b40800460a0af4003e0c205001843e0fb8003e03202c0172096f087000018805a08020690009cc800e088ab6b0000f8802e041c4c005a08003971cf608806e08015c5003dfc80c63f35c0001c089dae1000078808c0800071080029510a1d100cc0b3a2801d20800161185fc4808004243401a8089dc2d00008480560800ddb039b18807014e308017c0800fad1ead20801212c0ec007e080909b00a1c080a00800ed5006d8080c604f1ac005608005c9466e088010096b28004e08015d702e794805008006850026cc8030080337f026c3c80400800fe9002ff480ae08039af002970815e080173314dd2480caad9ee001020802a4f0005f48114,
  0x81b83300045c803004803c004808447400ae08006d9c86550803202d5fc00707ce4bc003e08004b1036e50806a9e1edc001408003590ebd2c80161c75c80012114204004808005ab002ae481220808215000f50811a04429c0034262314000608000e308002bd012049000e0800d8700b26c80220810d1b0005888002080365900044c805808057070005ac8020be7e5400a00800e8701a34c80b408015490f021c8054087eccd000024804e0805bf3010578805c080040f032710801c080e90300028880200800e59002a98807c693f0000140805c0b000328805208006b9010c5c804e088ce2b000108807e15288c003c01f2cc02f4080229d00092481760802065011570807c0800b7b09bda8804a1aa794002e0800427024348802a0845ecb00003c8072080336b0525f0800e2b9a8c003408038dd0655a480cc0803db500072c8050026e7c00300424ac0046078c78003e080413f0006c4804e,
  0x8174e5000104800c0804c7f03251c808a7a5fa80016080051100393c802002131c000a080c23f0009a8804e501ad40014080694900064c80600308bc00b4030574009063fc1400300800035080010705ee5d001e08000590a87008034080069d02e848844a1b8ab4002608043bd04e448803c0800f4d002cc0803608017232d101c8006d4b178000c147a3000180800f67003b80803c1d26b8004611a5640042080416b006c488014cd48d0001287f50c00180517040024425d8c006601a4c802522c501c01ae0aee28000e17a5bc004c0800da300c50480300824be7001134800c37f0bc000e0800dab03ffa0802a0801a87002f44801c0800c0b6403bc802c07a254000c70dc54000408428450000848032063e680046083057d0002f4808c08021130298ac801e08044a5001558809004a258052e08002bd1d0d8c800ad777f80006,
  0x8013d524006080f80874d11000170801c01c638003c08003a1d913408050190d20001c33d3c800064ed044007e08008272d9ba0801e08014e7003e1c808487b2140048693bdc001e08000e50178b080060800a6f36cfcc803e08020110053a8801008004e13cbb38800253f00c001e0800d2d058d18800a0694ec002c4aa6ac00a608000711a12108018080013d08007e101380100ba0824d690001a4811a072ca800f290d2a4001801fd8400047648d40084080029501edec80120800427c8727083c20800c2f0026e48006229e8000227b8d5400745d0b24003008e4e4100003480160800923035ef880bc080148d1fb890815608020890158ec8012080052954d780807e0ab134000a08026c3003ab080688633e0007008007c900294080fc14095800b60803ee7020b6c801e0caca0002209a7ac00fe080002b0800067c934a100300800aa9385b80800c0800b2d03b698808a,
  0x4fc338008a39bcc4000603c768002408009054a20e080123ea96c002a08a9a800360800269a0e144801a081ac33001798808e0803b21000a2c8098040b4c0006052030004008001b10800445010e31000e11e9f4003c080122905260481328a3d2804f2080232f00a7bc821a2da9e0002a150414003e080015d00c290808808111bf00054080200d2a00003a0c2d54002a8a4c38003e080033745269c804c0808c6f00a0ec803690ea1800967150740038466154007c5a1a1c00140800fad00136480820800071042258800630ee14004802edc4004a0806f650003f88018080068301fd7880182a3038004808000f10101d880305fc6080016309dbc002c080080f005bfc82a07b7b040408095750500003480c008019490fcb74805e6f373800367eb034000263876800b208012790646ec80da0288200040,
  0x5029f80008080235103ce18801008018430022f8801a0830e950001348046875aa801400c70a8003605989c00420a69a6b00000880040807ced000c908038080f60d002a40814403ec68025c08000df13908082960804f63027b9c803002f714005802d6cc000c08004a9003744804e0800727018510805c08002cf330398801202e34c00e81888d40132080002f04c98082480800083205c9080461178f40012051540003e6c5af4003a147f3000365d9294001e08005cf0f91988042080143b29e80c8050080114700148c802208002ab039cc080447e3988001c080003b080006b23e381002c080a05700221880126c19040024080662900c02c8052496308002c0800137200a40c1c2080526d00064c84960800c071dab70805a05f82c012e143c00004608086f50025bc8170080008b080023303e825000662a358002e832df4001e080398b003ed0803208003b90043e48082,
  0x82ef03000a508020131890001c0806da500025880c80801105002008805a0805dc701160c80120b863001ba080157f1281e482f00800dc7030074807052b03c001405d254001209755dd000010804e08004ff02ad6480d6019cc8005043407800220801a89022134801e75b028006e0857ce90002b4800408002cf0054cc800613d358004a0f82f40048057974005e067518038608005ab285dfc80400266940044080031318c4fc801e10c178002a08966af0000c4803a022800003808005950630708124080156b00ade8802628426c002488b98c001c31f8540014024afc003abe0320002a0818f730001d4802a04e168004a08292e50002d480ea347f3000fa0806b270006fc811a08014d5004b1882ba08049e1011f5c80340806439002acc80440800d3f00151480760800167014a788276080031301604480140540ec001c0804e910018fc80ba,
  0x8002cf5d132c801208029a702ce38806008011d722c27881880876553000028809a94aab401fe081e8ad00013882880873bdd0000a8805a080201d00fe94803204eb20003c658a78001008004cf39abd880140800b8953b82080360ff74c003c68e09c00580834e4700021c807a2b0e2800a6029994022208ad305000018800808053ef019d08800c080013d57d2a0801e0800e570013f480241b603400040802cef001e54801408216230010b4807e301d30003408001af0197e8836c080060d0185d0812c08159e3002088804a08006d300d8bc806a0800709003f30800e35e57c002a083295700010080240499580046b17e8400020801877207458802a0803eb9049abc802e08044f9022d58802608039a7001bac8048252d6c003c081a7d10000dc809a08003a12a987080ae0c4f5c01460865c77000098802408002f919eec0812c0a51b80046080008308001e7078b7d005cb522e40024080189b25cd148016,
  0x75fc000260846c4002a099eac1000020812008001a308001af0cbba100f00d7680019c0800175069408801e8b09a40024080002b08000ad201355003602fad800240474f0004e11307c003c0f144c001e0800757002040800c080224f0b3538807808021a100124880860274c400600802c0f00510480a003a7640014082ce630001f4800a180003b0a4d308048073fe00096839f340006045f180056080143b00106c806c0f6b74001c0802573028b548044080580f00b1d4801006e10c008c0c328c017201ec180122080c827005a2c81de080013301375880d408004c7946d6080360bad0c00f00804b590121648246080267b0c839880360c7e47b0000048064083d0bb0002f480ba0800a63002ee080324da74c00120808cab002138802e01e36c00301840ec00240857f410001748006be3608003c4921b00038080de0004808005570060508052,
  0x6872400140806a8d012274811202abd001bec9981401201020dc00f612beb802200919f8021808003f10800653004889019e081c53b0019ac80063d4330002e07d0ac000608003f5003b888036084af030000e4802607a6300016080649300d83c8054080d6bd00024c806601e690000c080085102a048801a0802c0900740c80340301ec000e6122800096081979b0004e480049a1a6c007408000612c386c80b408055850006c4807808293b70001248166934ec00020080031d004a00824a0807e2b0006cc811c0806b410002ec80400374f400b608001c90439b881ae08003fb06426c801808059e300384c8008080025100bd1c806c081e27d000154803a08013f909f660803635d68400c802dc7c005a04f7f001aa09639400660805d5b00091080520800d0106d14c801e0383d00012081d9e9000b048020b599b40016031aa00018080075512597080d8,
  0x804e67005c1c8054080061f0b760c800e080099b0aa770801608036bb0074f4802a0427b000260898b4004008039410130a4800e0800305828428800a0ae864002408131e30000fc80120800c6d031f08806c0462300048868200002616538c0072080629b0004d08004080349101ed68802a0800053289d1c80960800e1700796880200800529374c7880160815af1002a84801e0800e3510a460804208002390623f480ae0800b0321c0c08018d496100006b8c2cc006e08007b5004258800404fda00036082646d0009e4824c0800cc741240481b208003551ef65884422cafe40008085134300002c802a646e10000408000890c9048805ac11724003e0484b8002a083a7b30000bc805a3751d000420800ab518052c800a3bc418003c091b0000b6086f60100008c800c0806785002b7c805208000e5175ff88006148df40072085c65f000048807208017230017048020080eae500503c8004,
  0x83a7e30001088002080080515755c8004080232900b094800801ae1c0016086d0f900006081e601e99c011608cb2bd00003883b82f5c38021202b0fc00220800a3902bd70806008001eb017f7080863e554c00240804e8501cffc802a085fc47000068801007180800240800049133200801e08004d5003e64800e4a51d80072090854007608001cf00e358805c49b16000640487080038080c685000148800c06455000280a1b8000023032e4001e08006c508007550037c1003c0831cb10007e88094080f9610001e0802a06b22c004e68b05000c2080cf3b001ec48004080107300c5dc800e0801279056098800608082b10018a480402191ec00b40801fe700476480660800dc9157a58800808132d90010a880ca02e65c0032080040900ee40802208003cb0149ac80c8080b1b900045484e6088c9db0000e0813e080007105012c804808001a30cfb8c80f00800a310459c4802e1d482800a2,
  0x800907006b9c803001ef14007803b7f4000a08014bd008250800c36919800140547300024081cc4f000658809a35f5bc003822443400d6085a059000048806208017e102b304809a02c3a0033c0800b7b1203a881e008ebf5b00001881d40800047080006d0456010036081284d0029ac807208375fd00063080200802e03010090802a08006a100b90c800c0808ec7004f7c800a0808e75001650800e1147e4000620e898001205a9d4001208017ff0471808130080017502b560800e1abd6c0018081ef770003bc80dc3398640096080033d0065d080aa08014e31f35f4803008019b5008e1c811202cbf8007409367000a25f0dc4001e0800e1d00379080c6026c14000c08baa40114080134f35be8c80220472e00098132c50013201a2ac001c080c4eb00333c8090080014b08003f101143d00f208022bd10ce70804cb717b8001e08004e1003cb4802cc31594005e,
  0x19d0d800ae54c7dc00480ce144001608017c9009720802a08007b5356d9c800e61bd7000160800035080006110f5cd00203780dc000a08cec9500003080445cb228000a080033564a2bc80a89cdf8c001408024af00128c802a0800565008278807c08008510021f0806808033a300590084120800c911e13ec800c080188f0ae60c807e0233b80042534a740240088643d00012c801e19a5c80014b6dfa000180800aa9003cb0803a081546d00050480063758d0000e01fa0c002ac765400006080bd410037dc801e080159100453880de465cd401d808319c005608005290ac8a080185fa610006a05d2dc00180801511011a84808008047dd01210c829e08012b9001e30808a0e36ac0102080031d4b1ea88014085047d0000b080240816ba900180880760abfe400200810f69002194804c0800b2d09cc0c8032080289f024a40800cb2ed4801207343a8002a,
  0x1f12c8002408004690087308006080801d00359480602c964c002a0849df3000030808c03eb1800160a1cffb00000c80360800133a883a080b00800599af868080180802f57000cb0807e1897f400300802e3f0007b4800a080010704bde0807406fb380018176c0800600802eeb002b1880f0075628029e0254dc04a6080026908007b5006821004cd5eb08000e88dcfc001608001d3a70940800c08152f3000378801208016ed00cef4802c080406700eddc800a4cdb080036c644dc003e02ac1000a20807d3b00a6dc80160800b3f05b140803822bd70001802dce0003c82a008005a02abbc00a633c228002a79407c016e0800043080009706073901a4080015d3767d080d40821d85000578801e21e6d4004608003fb00f3c0806e3957c4000a01e87000123406ec002a080201102b458800c08655e10000c0804e13dbd4020009c789900001c8336,
  0x808a49002aa083700800dcd0018c0800808009f7037810804e080004304110480220801d95001bf08030080010f014a90805c0800a7b0181e8801e03089c00420800185023cf8800c080118d00d12080300800373572d80800c0ca768001004c368000609b814001e0800089080019124c00100540800a8b031ea880de09beec02820801c2b013c0881980801069002328825808b99800089004b8000c0419b0005208382490006e4802601c8e000a008006fb33bee08008804d900006276784001e080545500657880280828d17000228803808169e70020f88016080db11001df48174084a35700036c808608006df289a6880ae0c916bf000004800c0df6040046021a3800ce081704100035c803008032d100383c800a08009a30087d8803872200800ae09751c05f20800101b812f880180800de7007098808006a3e8002e052b9c005437fa1c00060808acd000468800e0802cef0013f4800a,
  0xa371f000060800cf16142ec801a0803e330064f0801e055eec004e080319900078880ac0816c4f0005a0819a084a4f5000104812a082d4e10001c88074083c53b000070809002363001b0080017f08002c5025f31000a03d2fc001208164fb00085880a22ac90c00145731f403820838a8f000198804238835c001208004cd5d26a08032080071f1bd27c80525427d8005a16572c0026d1c728001e08006fd0044cc800a0800f530e19188006080846100e28c801a0800cbb020408800404584000680b7dd0001e0802cff00098c81507cf0f4026e825ac800980b07a6500000880460800259cf8874800808e9081000014801c080bd5f000354801e18bef8002c080f1e70009a08154075b5800d40800eb9001e70804e080083f003f8c80c60808eaf0061a8800405ac60005a2b638c001e328bf0004a080035596dd44807c89e1f4005c083a42f0000ec8058203b5c030e,
  0x800065080009d02bed9004a08bd5ed00002c80be20bf68013a2995fc004e08001c90177c8801c05d180054808002410b6350801c0814ad90007c88014cbdd90004809920000580802573005c708042083ddb700005480600805975008dcc8030080032b009a14800207b18800280806c7700b1a880bc08137290001a080d602f4fc010e086777b000048801a06b854000408030710304ec8008a0de6c001e0801fff12ab1080360260e40004080035b00a344800e080033d008f0080a22ed01401a275859800c8080023b1fdeb8849e0917409000044814a05ba4800280813e9100010880367cd93400060837b7300027080563849ec00280b7e1c0008429004002a2d5c300040080dee30001b0800e8c731c001606c318005408005ab6b1d8080d2080adc3004ecc80b0097c34001853639c001003bed40030080010d2a1134800208023d50d26b8801c,
  0x80011b013fd8804009efb83000018800e8d680c002475ab140028333fcc001a0800283029cc080124798f400280800a1f23451c80740eabcc0010080a8a9001c5c802a08012fd06b730803e3e681c0030a8ec84017433dc3c003a026da80074081569500059081bc019b88004e028b0400040802267003dec800815edf4003a643a7000b4080118d114f1880de08462a10000cc82c406660c001408010793d8e5c8082080762d00340882ca0a8a8c003601df2800ce0806dc3001da4805402e184000a080f517002b80800e0984ec0024096134008e080078d1b3f0080360804ce700f4d480260800827014af8801c0220b0000e3af294001208023bf001390800c2ebc98002e18d74c000e1206400060080a1fb0002808118080008b0249f08080082afbf0006d080c00244f0004611b0d40032080336b0609a08004,
  0x80041979c9d48054128f1c003208016a9016a98803c5785400018063f70003a2531f40012600d98005c0800ad9a4efc080222c940c00082139bc005a5a135800580857ee7000258800c080187d0041108080040d30003608032cf0008cc803013c0ac001c080354102ec5c80f00585fc02840800397007084860c08037ab07119480060e9aa000069c3dfc00420352f00034080071f00931880060806d0d016b24805c0a16e990000148046081077d0043f880140849ab3000050804008001a500c45080060e03940008081a0c5000094803c08a720300001c800a0800fd101e2b8803c0800089555150805a096fd8900002480140801d7b15cacc80060806a930007d88046022e3c006c08003470068ac804408006cd776884809a0800bc31c9cc881440800617017f4085340cd84802e8258cd80014061be0007e04dd14000a081861f0004b0800808018c10628c0800c,
  0x35f23800ba374fc400440802ba3000df48028026c34000e0864d6900008080120807211016c4c800c082c9150003ec801c080038b34c2cc802c01e16c00960802be7004b38800a67295400da080a5f700b6c0833a084226900009c81563e1a2003540800cbb1ffd288024080017f313e3080480800269045f60804a2a3e4400120802eb700c278809c08097c30013908028071b200002080f4850008d480820800871768888800e080016700cfdc80120530f80010907c08001a081112b00379c802e08000353a54f8803c0806ee30077108050080136d000f50800434d8f800421a4b7c00c09f42e4003852303400168c5c0800446d7920009008035b7000f80812a08079cd003d2c819a080036d01128885ee0808a6d000ecc807008038d5001644803626f0d00006080dbc70019148054080485901cf448090080094f0023c4801a08022ed00132880061bfa94005e08000ef49fe00801e,
  0x19d3a400581fddfc00c20838aad0001f081a2059fc403a40cf66400300808a41001964803a0490b0009c08000c517bcf8820c0802969090e0080b4080c325009c0880c0068998001201e464001008002770b95d48024092e7d700003c808a13261800186904980020029438004c08008293ed2d08012080156703060c801a0d805800300212d800a80daf9800aec52ad4000608000b303610080a2087fc8b00011c803033bcec00b80800c730136ec802484c5c400662d583800d2080047f0682bc86741047dc007830b9a40090234424008e08000e919302080120a33af500000c803c074c7c00202ab14c000a0806db1000c30807a0859b4002a08020ed0036b8805a06c734002871dad400a80801c33012ec480062953f8001808000c11390f8806e08098c300205c801208010a3054f88801ea8b984009a,
  0x1f29c006607ba98003c678cc000680822e370001708118080153700b4c081645d0f9801b63dba8401f858621c001c0198fc0044080f4450000ec800a48bbc80072065664002a080064d04c470804e30467400e60372b8020408261b90000e080041ae4e801322e923c005c28da5c002a09d1f83000008806408003ad038b20801a51698c003c21aa6c00460cc618002a080006595298c8198037a040182122ba0001008000a3016080800e0e780c0012088e879000040801cb435e8001204071c000c04ddb4013a08000d308003cb0153c90238ccbc880044080016f0800407017a21003409cd9801f2080079d00a79480140800c25006acc817e0802acd00489080a20801c4b000804800e2d1610002e1582ec0026080895100d9b8802e0d6c74001a080274d006788801e083848b00047c80900805bb1000b74800c,
  0x415f8c009e0800b577970b083ba06083c000a4262e800120802e0107748480eabfe5900018080e9950002408024cddce80096080f3d7000d74807e1f3fb000de01d64c00142daf54006a09022800140d9270000c080ac57000c58801206830c000408000c505ddec802608000530399e0802208132410003548036080094904ca108024080435701d1a88072b989a402c01a212c00be0801db31a9088800c08010a30024f0801a037d0c00120d9c48004808099850023c8802a08002f900873483840418dc028c04a634000603dd8800022899640010080e17f000d74801401fc9c00060a9e1000460de00c00065ec9c8000e05381c00a60800397028050801808007bb010c808056c2da1c0012081e87d000290809a08006a30081cc80560341f00142080003d04662c80a20800115582d08801a8c34c40028,
  0x8240d9000228801e7bf27c004a080077301f3a8800a0e259c00120800ddb003c00801858df70002c08023350eba98805a080b947001dfc804231874000b8080206302d6f084160803d9105968480420800ec301f5e0802a028874013c15513c0042080052951ba9080380800067106c60801c0803f59001ae88054080035b0800665005e81001a18c10c004608001850aca40800216eeb4008e0607e0000c11e93800060800a8100495c801808096cb00087c8026080015108001a30fdf01010c0802fdd002aa881da1549140038080eb6f00053c80300801e250ee384808808001e700786c80bc3c2cbc01d408041cb000c44802802592c0032080101f160580809a1b2a3c001a082457b00110880e808003050800355021709002608108a70025e481384e821c001608447c1000060801a02dc940028479dfc000e1000049307940803601d9bc00161d75b8014a0914c4006610eb88004e,
  0xe9d98003ab26e84000808002330c395c8046080079fb307788014082e433000080801e01ed7c0054080035b1fb51483c608012af00269081da0522bc004608080bd002d3080500361d00010085f4cb00009080202d25d00070080074511f55080a824ebe0005408005650062b88068081c8430018c880220a7a7bf00000c81560a9ab800240800fad0a6590804408000a302945880240802eb1004ca080d80801a23005f50805408071630027e880420804ad5035584800c0801c8d09c22c8076080004f36ccc080180801e4d000c90801e080c4c001e0f0dc800121fcf8c001a0803fbf00814080180805003005ef0803a08004a376e95480083053b4000408000c1080010d02784d001e024b88008a05463c030e08061c9006ad8819c0800445045d208104788ac802525a14a4028e01b778003a425acc001207e480000c026e08001804de38000632760c0012,
  0x47fa0009208010511a5c04809a0805b49025ab8805008d2a07000068803c1eb390013658b51c076a38d79000284723e000120800355005c34805a01d2f8000c086196f0000f08008080019108002e7010c61002a04b104004e08126710001d08036130264000c0d36c4002e08063c50004b0800c12712800381ebf380060244d3800120fa24c00a6187728002c0808d9b0036808012080b1a90018ec801c0800d4f48feac80e655bbc8000c69dac004780806449004e30807e76956c00120804417000bd0800208b99cb000014804e01c2100034080151f302a78800e0800eed09d844800a179838002c01fca00060080009d08000fb1da021001808060bb002410801608002ef7eb2748044080202706631c8024080ebb700313480f60259b800222e865401e0080cbd1006c2481224cd180007201b98c00108e8ccc000869d7e4005a,
  0x803899003a1480600d4424007208003a10410d08038061d6002ce08056d5000684834488095402e60568b000a405628800129cec7400340a949a700000c800867691c005a695b880058080058165fce8800276715c00700801da7148f2c801208017ff0e54a080121329b4008c081391900017c8004921f3c00120806899002a78800c0811e3d000420802c2e3838000608007d396446c8022062e68001e0801a23000a44800e080a0010001a080f6080094d0e9d8c851a08017f502c940808c080676f0058b880040813c010019e0804a08003c716cebc803a081573d0007f883ce0817a3500089c8004c9882c000203fbb0001c0420d8003c081f9a90000c08078254bb0000207222c0072080188f00fc38802e080406d01c50c801408fa5c00120808c0b0086c08036080ac1b002e2480280800a31116b2c80121ca8e0003c080055100c378806c080035f055e308018,
  0x147ce400060800653003420802608028d5022c9c803a086e20002608002dd011eb480364511980046240abc00fc05433c00da9dac900052d307f4010e080fd55000ed0805a0801d71006bac808c3a5d240072a40c80000c387f98000c0804219005590804808010e700a6c0804c4d6fe8003e0800ef900bf8c804808141b9000164801e0801e2b002920803a08059030020f480440826d8900008c85c80ae5c4006c0806f1100540c800e08013370918e0804208004ff01409c80187d5ef40048189cc400065aff5000183f4ca0000a05286c000e0821b5f0002b0809a0563dc001a0801933002978800a02f43c005a037380003803c2b0002e087fc5500003c817c0584bc00480b8c77f000004800603cd6000363f5eac0006080e78003408006070038408036049a9400260801e71000dd8802a0cdf340040,
  0x5a12ac001e080044508004bd00737900be0800d2d013b3c80200800c61001b7c800a058cf8009e0800b7b0eee4480400813f6d003aec808c0801f99005444803c080254f00783480c4819a5c006eb04208017e080420500036c801a0800b5d7be22880ea09ea4c0094080793f00102c811a03970803ae057564004e0800c5f0069608042093d74003e060c200012080f0c50037cc80820815f3d000b2880680a3f473000008800c026650002808023bf0b094080f010b3600032087511900005c801e080032b01474080061750ac0078082650f00008c80700e190c014c0cb02c014808003971265ac810a26e448002a08035e700d82c800c228c64001e36b180003c02bc18007608009eb008fac810401cfac001c8f705402700da58c025a080ce21000ff8801c0517500048020e80003c0800d8702dbe88036454e540056124e700022,
  0xae87c00120800edb002af0806608001610b12ac82300800985007444802e0800125080020b0679f9003208001d300c814807878184c002a21aea0002e08036cd0018fc806606e20801403c25a80234080747b001b5082040afe38005808016ed000d0881dc026120001e02d10c000a08371f50002708018099960004808001df0941108002080023b032b848016080019100cde080420800ec300201c80547909a400f80d70cc00be129d680006080033508005a7007ac5000c034314005a080328d0004b08018080138b117fc080aa8553dc0006877c6000780871bb1000050802a7ac78c024a08008db004518805c080746b00db1080b25cfd8402d00801d53012c9c80200251840028084b3a90001a4807208034ff0015d8803208008510085dc803c080017b04d6e480b80b69c4000c081a4e30001a480800809b8d00ce7481f608000a30800233053779002008001150237688046080026b492b948044,
  0x800fe9001d5080040317e8003e094ac3b000014805a35af9800340809ab700a530804e080004906f7d481ee43bec80006d1f4ac016c02e77c003802ec84023a5d0f70029e0801567000d5c814c084d9c00341414ec00420eb5f0005408013ff008e388036080650b000234803e328160001c0816999000408805608637330000ac80280800e6b17f85c80080800685008c8480244bd7d4004001eabc006e077018001608002e311f4e48008344264002a081c7d10017788058080e2af0052c880660e1c9c0626080107b1221a08010080029500738080060802fb304ee1c8026080131901bbc8801802e9d8000656b72c0028327e1c00d2080094d02581881c408016750474508016080857b001e848050123a64002e0800251206658802a0801f0f05328c804419ee54009a2f962800141bef30004e0f63ec001211af50002e,
  0x80619100363c8030080083f1fbbac800e080139300fb5080720824ba70000bc802a08009ebad7ed88016a39524001a356438013c0c8e20024c080139f00ae48806e0809a0f000c8c80100801fb50011f482520f9918013e0800aa9a0b414803202262800b408029e305e6a080360800989063b0c80580803ab7003a1480c608031270525a8803c080045d06360080302ddfe000140801fff003da88018525928000608021af005624800c080326f00305c80221dd1e0000e26d82c00ae265298000c02aa10002269672c008c080413f000a94802e0283080158080118304631882700805c050017a88412080826f0002c4804208001b124c2a0800203c13c008a361c5800460804549049b9c8020080130d00419c806c09c19400523eca00007e1e76a400480b5cd4006c40a76c000602cc7000e002fdd0004608001d3080022300e46d000208008510251c08018,
  0x801d7d07f18880da08040f900316483fc0800dd500da748084090f1c0040409914003c0800779052aac806e08001f301a8a080de0800cb90019648004080020901578c805a08001cf58c9c8802401ffe0000c26a7f8005608bce1b00001c8006045b90002e080006b02ddd480fc08115d90003548218252a6c00fc25b944005a0800a21005d2080160806ac9007dac801206b850001e08005950d4364801244e0b0009004d070000c036a08007e18395400320802363009628837c0884583000120804212e37c000c08000494d64e4805c064cc400100801931002844802a08000c70133088012080467b004194809209b9500078083221b00086080780e6170006a06507c009e03256001f6be44840018063b1c00060800eb106f79880080a52bb7000008800408000d32b67a0808a03701400300805c7d0030b4800ebb2050013c080582d00ef288036,
  0x8009a3003310802e03eea40096215ef8002008001eb074db880a268e1cc00c60800137027098802e0825ea3000e04802a080009708000e538a889001208147c70000cc80180803347001344800c08027a7007a648036080065311bcb0803c3cff4800663ff8f40068086342d00023c831c494634021624dff8020c080047f004ea08016080494500047480f2021cb0006c8d38f80048080018508002a500ba29001c0805a170006908026080328d04cea4801e080191509ebb880064fc264005e08174a90017a080200506e000180ec470002208008712bf38c80a2080ca0100313880e4774ba0012e03ee7c01720800065d8fae08030112bc0003e0800649007abc801e08a8ded00002880340801c8b12e0a0802002c320000a0807a05006564800e080006b1effd08006d4e514006c058bd4002e0259b000142f9078001003a87800420800175080047f02a06d00260975e80178,
  0x80067f018e2c821408005bf1be7e4853c027fac0024080016701421c80362e37980040081d6330000d8801a5d3b2400b2087ea9100015080c60800c7700c3b4801e08074a70036d880324775d400166e09b8000833a88800124fc774000a0800713002370803c05a738006e0802c2f00146c80b8081902100081c801e080098f006ab0805cdc1038000608000c70b5edc803c080d7150029a4801c0808f53000abc80246146ac00680800f9510989480480801cb7014dac801ea3b3080054080109d001ab0803608007458baaf48084bb6e94000c0a68f400160800be107126886c8116cc802465bdfcc001c080128f1412ac8026080277f00d858800a08250b100006c8042080083f001ec0803808355b5000050801ccb36b80006dae20c001e081ef0d000150801835166000025a9ca4000406d65c00801155f400601143dc00040800fd900243c803e,
  0x80010707446c805002659401f80800fb501904c81fe0d7e3000100a6f5000184e53a0001e029364002a0801aa71d9430800e0c3bb2d0000048030080048101456c804e089e0bf000028801c08000c70a3e0080720800c41082c148026074270008a0801faf0056bc802a08010e700cc88801c223e3000961a06f4005a08001fd14f130803c36caf8005c08005e7007ee080ac060078021005863800bc080189b002cf08022026a3c00de0a6bf001c8080018d08001f301e1e104da08003710517a4803e1bfa900018080227303a940800a081165f000e64802c2b9b94001e583ee8001e87573400423412d8000c080006712afc08004083018b00055880380801073197ff8801808490800ba080008901b5e4801809df2400281e11dc0024080039708004b10102fd000c3ef964002a22647000507cbbf0003a08922c000c080913d00a68c8044,
  0x25dab4004e028f380002086ddc300008c80480859a8b00005c8012cfe3600028080243d03cff08014080189d035d688018081d9c30002988022080011b010b24802c05b24c02b0c9d2540066080008b08002410396f1000c3b77f800a84f3338003e29966c00b2986628004408932690000a0801c0800f47006f48802a0814f810017ac8078081adef000dd4802a59eb90002ad3cb3c00442b9b1c00a01923e4000817599400b8080035f00ccb4801e03682801d403207001220808759000f9480340808acb00060c807e08053630004388014080012500c1c0801804a050001c632718000c0800c2f089340803808102170004108054036688006005f2a800160800e57001adc80da0820ec90002f8804e080329f003fec802e0800df30147f084220e3d34001c9eb3bc001e08004cd7af9b8806655faac00563dbbe00060080654b0018a08172,
  0x84740d0000ac834e080136d0010c08004080422f045e588002080184306de748046080195b038bc88014129880004044730000960320f400c209046ad0000108276d45994002e32f328000c526a700012900fcc002a16447800304b0cd8003808009ef1ba17880940808bd500fa80805c0341d8003c1c1270016608001b713bfe481fa252d70004c094743d00001880060800445043d64801406b3b4000c080844f01532c80064e682000fa11d93c0054080285100c32480140805789001bc4806611da90000a0848abb0001bc80900354cc001ead952003a8045cf0007e08152bf0008348108080834d000fe4807454effc000c144824004208449a500004080100209a0002c08002650800371005f9900520fd7dc001e15295800e6087e9b300017c82ca053fd8016c0832183000090802a080b413000c6c804a08080e7001358806a,
  0x8193a50002b88008080100f04571881c6250af4031e33fed0018c04db3802ca08001511189a480020801a3f06fe8080280870f790000308026378e2c004c0b4894001e01e030000608000d3052b24807425b64c0018c3e5ac00100308040002042e9800281104d80026080046900323c803408037030004a4801a08071e10017508084080121d1470f880120e7134001e295aa80018080151700c578817a0805c4d00062c834c97fd94004207834800080800821025a7880661224ec00960800647850520801c0a85b8001a9f5734009a1b74400038da537003d09d5f30002037bbf0003408c508006208006075709c4800a080504500315080200818b530005b0804c080263f015a68809808059f3000328810c02fdf0000802258000b4080a0db005b5880e8080035bd4a288802a1044840006189f780086,
  0x80102b0118dc8016080011501029080d801efc0030e0e6744004837f73c013e08009a9002918827003fdd800220808f15004af4801a080003508000432df1c100041de3980096196bb4016a0805c0900093880480923d610000388034080ac1b0002408012080002f08001b12568fd0048080245f00b97c803606dc200018080adf9000d50800696e514001a081f8a9000070809a08119ad00024c8002cd97680028080082328426880c20800233054b6c806a4b1b3000080847dad0001c0865a0801639129a7c80c608000b5065c00813210afbc0118080f3c10013448054081195300093c801e09bdb110000188008081f523000fc8803cd60600004e08004ff022694802228f9e000423ee254001e02a2a0000c0800c89006018800209bbac00484d8ae4009c0801a5106e1f4801c63585c00540266dc0084255b64001e033138005a2a2b74001e029da80030,
  0x1fac2c003c08da8b500001c801e03a0a0002e080002b0613bc80620809589000200804c095ef80276a25f640014717934024a08002399b4cc080b408153af002e98801a082b17b00053c808e04921800200805c6f025498804c98af300026080107903bbac804608f2951000018802008149f3000ed88046553b9c000e080089b1d4830807899898000606395c001980800d690f55d0800a01a99400ec0809073008a2c80d20722000028088a76700003080321abed40612169c88002a0803b9b020ef4801c08006411d997c801a08016a90036f8806c0aed70001c2cd828001295cbec002408000950a5144805a0b62f8002401f3b0001235bdf400360806fa30082e080740f1348013c08032770072008056080228500d5348102150bf0005215bd3c00080fa6ac00160801e250011d080180800029a863c0807208001cf011c048020,
  0x801723026afc80fc0a2d94b00000c80bc10e60400640803b710006cc83360879e5300004881d60b629400840a4f14000a0800a9f0025b080081829e00066080551b000fac80100801fe113ccd48008080018dda926c801626c5c80296080051500b1ec811e0802e9d00bcd08032a53544000a31b9480002af7cec001689f298004e080bf7b0003fc807a0800f17001f48800607e8440028092b0b900000c806e08157490001a080ac228dc801d6c8b25c0208132cfc001808008712b0014801e081447f0002a0801e08ea725000024804e0807d800020f681400820800959052e008062081f8fd00012480de08006a102f78080960803f7d0199e4801e0c0bc8002e082d34001834b6e400140cc29c0010080065bd2102c803001e11400980800a6140b9ec8058030d4402ea0800905006ad080187c0f000064080025101f788800c8005200026,
  0x80008b1cbd2c81220800425009878800688970c004e064ed000b402bd380010080cc4d000888801abf41dc001e0801f970077a880b8099486900001880021701ec03ba4e34d000ee0800d2166b43c80b415d20c006c955434016260cc3000300406b0002a0b2f14000e055d80007809c9b00042083476b00016c806008006ad0dc474801c0800337008484802a01fa40003c0802b7b0219a8803c08006a312e67080140806371000668804606aaf400e67f7dd001206abf70015008004553b16d082b20800e7d001ffc817a0848cb9000128800a051924004e08011d10720d880660800af107082480a22860c8001808242e90000a8804a5a9b24000c281804007c081bb83001c8c80360527e800840812f130004508176083d2410000c4800a0800b230021f08018030960000877e930003008732c50000b080040266b800c6,
  0x9f3bb500001880260800b4709073480b2080bf5f00a578813808000e30628f8803c0803635005ee080320813ad700057480100823f59000ad480180db12c00140801727118e0480600784040010080091d006a44801a08012cd009fb08022877b54003634ce000060347940001a4ede14002247a16800c2080119b0328b4814208000590b3c40810408015110487d880cc0800be140d5608006553afc014809003c024e0541d800b40801d3f000b8080dc080006d080007f1cb019000c0c2b50008c080beb70020a8801e08032ed008944802208002f509fb5880121a414400020d8670007c08005570499c880ea099834024c0800a6700380480624cde5800400802077000f18801a08143230028f480240800137ce486c8024080015d080077301142d005208be600066020c6400c227b470007003273000f0027150007a08005f310ff2480a01a86a4007a080008302667880d6,
  0xe841401b0080017b080079d0095ed00d00c39e4002a04efc0001e2c2f2c011a34365001e002e6b0009608000bf119d0c800c081b0e50002348006080326300fb4080020800065281ddc80065309500108358a2000460264cc0008080111523440c800468247c001a075d7800ac08108cd001e9080020800f4700cf5c850416f57c015602a5f80040080157d001308804204e00c002c0816c4f000a1c80be06aaa0008c9bb378005e0801a6b02bcbc80a429221c00c608016390039f8801235a45400460803db500b178802a0803e0904e0fc800c0800773022f4480e4083b89f00012c803e0804fd90006e880300800ad90fbd38800a40f07400180801dc50020f4801e0800fb5000e2880300f6fd8016a42792403ba080085902933082ca08002e700721c8088080013712fe7c800c08008dd026e44800e08025d907e178804c0800edb0302a080300805803001c808024,
  0x119300017e080775f00288c801408007c3012df48072080e22b0020c8820801a8c8027e0804e79000bec806420391c001a0802a5f07b5908034080152515c7c8805a080035508004b100567d00900413dc00624a6270000a0805e49000264807a080b729002038802808009e30808c880061b0e04000208441f5000088806a0fcd2c00680800d870010ac801c08000df0625d4823a08001fd008688816a1fe11c0118080098f2ca15c8044080755f001b1c80540574c400460800281030d38822a087ebb300004c80e208002dd7361a08032073bd40054080052fce680c800408237d10004bc80148e807c013cc37f7400cc08001b701fb0c80e6080f2bd0006f880420813edd00052480100806df700e4e4801208011e707608080384e2b30000c086b6b7000028830082c5980040080858700040880480801a11005b9880443fbd20006a044424001a3a8bd80042bd651400f0093d3c0030,
  0x801c130dfd608010080028d0657c080440800b99004558800c08178ed000be0804e08063770005fc800c09bfa8d0000148018155764000408fb8c002a3046200098080118102ca50803a085dbc500003c80fe137240000a95c2ec004208005bf003c78801203e06400209bb66c004e08003a10079d8805401d18000dc0886377000048809e082bde700008c81860800eb708bd80800408050fb000a9880361414bc002c35adb400600800ce300628c8070080002b0b9e74802068b98400340800409a67bd4802626482000fc0807211003fb88280088b2d70000d8804402f6e00390082761700008080060800853003cdc80040803c5b03a2cc8060080bc5d0001a480020808e1f0039388034083c1690000c0804e083437f0004bc8042089723b000060807808002510060308068092ac49000020801c025698010408003293f9ee080dc5696b8004ac35414007810463c003a0238b00038,
  0xc043fc00540800f4f0016f4801608210050006608024019a28003e0457ac001c2027f4008408076f1010ca480020802f4500876880100801d3f039198808a08008cb06b85c8002036ce0004008007d3066ba0801208048a1018cb4801208005d501b828801805e0c80006852a14005a080028101ee88802c08007eb0060b0802e080031d2e28f48086080d4e7000d2880ee1abd94027808033ad03bd5c856a01f838005a27a2a400181a8b7c00c60d6838001e097924000a76a748002a01d25c00ba0800eb90030c0809608029750015cc8008080fd5500092c801601d6280050029c48002201b2f4003c0800e2f49d49c80241ad6b4003686d25800080722f8002a036eec005a0800fbb0670d0803a081fc1f0000e4806e2049e00024080f661000608809a0800f1704acdc801e01dce804f80812f8f002478824e080010f0e23e4801e,
  0x8022b70b68b0806e099a7c000a2db6400068081ac5d001370805a1b47e4002a0891a8f0000288070080046903c37882f60864d0f00008c81ec0817df100025c81380812eed00028c80367593280028884808000c775b000048100000d49047080020800685014264806a31c06803420300e400320801f1b0011f080060801bbf16fbac8012081f80002e080dfc70006e4800e0800c73009bf88010080009d080015b3f43f9003808122b30033b880460800565004a4c810e08059890211b080844c32a8017a0808995000654801e080065b022a88806808011ab00faa8805402c0200006080236b00070c80040fd8fc00022c2568014a081e20500062c8012080d957004cf0802408001990512f8800a08001f300a1348018127eb4005c1c2dac01f203a73805ce0334ec00b0a9586c000a0801369000d988050081d5800c00a587e50000088010028098000208070c30002448030,
  0x8003731af658803666354c00060bb620000c086216b0000a880260800c6d03898c804617e7100078080035514ba40802c0801237000dd8806008002cf063178801e082ddf900033480220b9568003208034ff0014ec803c2697a400220802d4900a278803c6260d0001a0809b17001334800a0800047ae45d8801808006d9004bd88006044c4c004418f01c004c0874ff500009c801a072b0800240810d2100037080400c48300014a8f158001e12020c003a0801a890014b8801e07142400c626d810011c0ac6b5500000883967eff94037c0dfecc005a0830d1f0000c080060800eb1504d44801e080016f0116e8803c08010b1001680806c0b20c800020842b7700015480469e7e8800a8159f180020080161303ecd8805e34b4ec000e9fe7d000040801d87043cf8803c0800397230670802608000df0132a4804e08020630182f8803c0374900010,
  0x801541054010801e08009c70089bc8064080150b00288c80260805827021d0080540800779181ad880129ccfd400123e1df0002e3470940074128324003a0805d470040c88068107998001e0800ce5006f74803c0819787001924805256d9900008037420001e0800a613f98ec809c2f4d0400480800527002e0480ea57053802920c927c02b459b664001808001cd0ee40c802a09189800a8081c8fd00096881540803b5300b340815e08049e5006ebc8034082a8c90001a48014030b74000a081d3cf000960801e0801a7d003d2c8002020ce0002a997c7c010008001a32d65048032acb45800780805cc900e998801630b10c00240800ac141e0a48048080281f02b3a480260230f800460327fc013a0802c57000c38808e0faa1c00620e6df8010e0821d0f0009d4835a88c1d80090087702700005881c8080069d0054888052080db8f004b9c80c6,
  0x83ed2900003c8068081cd1b0012dc80045c549400480801085004c2c801408182210000dc801c080041903bcdc802a1460b8003c080021d21741080444203c8005403d06000244147e80016084e3790001a480300f80f40042080014b0ff49880180800599047898800208002c5005fb4801808001f332d6ac80224bd320005c080752501a068800a1fa9640012179b50003225d66c000a080366b0112f8801a07e42400cc0b85e6500000480400805567031674801a0cfe380024077f90005808001b745e040804e093a55700003c831a080004908002b31df8710022082fbfd0005ac8024085b92b00005480ea066a50003c034c980068082751d0000688034080046902e0208060c01b60019207f764038a08020b9002358800c08011a1003ed0803e201ddc000a802440003210681c00300b1ecc0018080094f164984806008489df00008c800a480dc80014,
  0x80077900e8fc8010083824b00012c80200802e93000a6c803408a1a8500006c8054258c54000eab0a7800060d5bcc00040800d7900315c800c08004270073d4801a04ca6800165e48d4003008100b1000a8c8008b01cac00220cd698005a08003df018744808c081e05300010c80884516ec00ec0c0ba45000004857c01d02c025008014e7002cc48018021d8c00260a3f1000b40828205000068803c0800d3f37a11080480809509004a00801e0805e7302a6dc805e0815a430000a880180806dcd01120880060805f090017c4800208d9eb5000028801cb6c0700006080055700795c80629d9b400094079248000c0a3c80003c682548001a0800edb6c27a48052080089fafe510800c026ad8004808000fb02cdd88078a8223800260fba14013c625a040006080823100067880320800fa1117cd4801808018b312d6b4845a08000351e918082e408001af019138812a,
  0x804fa5001458809002d7680086d8b5cc002408e1740052119d600072080df5b0001ec804e080008305a12080de135144027c1000493013b3c803ec70810004e0804b85003a0c806c68308400d20800dbd0330288226baa4f40002233458001208151a9001b3480d808089510122cc8012081a64b0004f0804c135e2800902c79d8001a080d2610001dc8054080059f004dfc80523ad23800d80800d87001428809821bde8003c40e400002e0360b400021f68a0001cccd038004808001f708239880a4052ff00006080092f0a68c48040085224009639ebc80012085ffdd00014480b0080adf900359c81f6080b48b0008e8813408001c903e00085e808005db02ff30801208010931f184c8018080944f009b448024034ab4001e1d56d800408a8988001208013570e379c80540802b7b0081cc809c4f77fc0030a744440038,
  0x2d183c00242bcdac0044a07be4000431d85c0026080040f01027080040800059358ea880f608007570129e4800e0812deb0005c08172a21974009e9bb460023a18cb84001220069800282fc9e8000c080352d046c20800c073c980006080052f08163c80a46a4bb4020809fc9e100000c80ec030b2401625b75a8002e0807e47000294805a2587f8000c08068170118e080120cdbcc00a4080220300200c80880800d6900119480300800b571efe9480720800d0100156080080854577000050807c18aba800da2943a4000a0801db705a510801e0825d0300042c801a08810550000e080060838afb000074805e080526100a698809c01c1a001520805c4700627481f6081e817000cf0800e33b00c0024bf57bc003a0b6f880074083017f000290800a08004c10fe85c801e0269400020080152b06bf8080760812469002394808c1900e400e2,
  0x8000ad04305080c646a76c00981f79fc0486573cf800a80a8358000a08028df000a5c80b40b60640054195e7c00ce04f7980034061cb0002c10d8d800040801c190039f0806640ee1c000c080152b0090e480260801ad716c7e0800c04361801901f51c8001208006fb6820a480020800e5d001280803c255e48000c02f0f0010c080d4330002b8802a08003772f4174802408006f700369c80a402c05c03d008002f50e937c82640867f8100018c806e080207d000bb080460808c4700185480261e3ae80004054cf0001804ce6000140633b8002a080179b0075bc8012408500006a030aec009641d300009208014a10ce6bc80ee08000a323f400814a0801d3f00462c808608003970d0be0801c081ecdd0009d8800e0803571004d54800608004491f4000809a0803acd009e04806208697c3000148819201e95c01860800f250999388172,
  0x82a331000a44805cd5fa0c00b4080016f01b274802a0803b5f02ee20804e08b3940004080004713bccc802c58859c0042080786d0029608054154108013608009f50c23ac8002080353307b90880fa080189b06bf94808008153e50000d4800a0807151000e4080380809f2f001910802e080493d00099c80440808cb10007fc805402810c00120812eef000e608028847bf0002c08000610c9ad88054083385f0001d080060459ec004001e4bc007a080a6930002308148080d265000240856027d780004208004fd02704c803c019744000446ad24006c1409ac00301f809c002008083ff0051d4800c08253c700022c80d2d1a338004008001e710258880c8080e2cd000e988028020b0800360820b6f0007a480480804a1d00449480ae61c350000c08003d191813880140800fb30c78d0804e091d44004808fdd23000014805e0831c2100076880562ea75c001e0a168000e8,
  0x8515d5000078800226360c003a08000d3089fd080200802bf3001190801e092b3c003006868c001c90fda4000685aa9000cc0802d65000e28801e03c63c02d0726b34017408001fd11b41c8062080b4c100403080661880e400120800cbb05c500801e0800119080012502215d0018080201d00407c801c0805d650003fc803c085b24002c421c64002202b158007893166802aea503ec003608000df08001af017591000c08f7c8002808004252f35c880e05c4ed800780801f9d0025b880221188cc003e080035f08003a1005fc9001e0801b25006be480306aed040070d88b8c002c08431a50000c4802e569898005a08004a3006504801808001910237b48060082b9a900012c80f00800b9900c8dc8108080082903e42483d21a77b0009c080358100121880060972e1900000c800e085fe85000110802a0800cb500484480466036f000ae08147310008f481327bf1b0013e,
  0x108f2400c80801efd0dc0dc80166aaa7800c6080259d0878348018346a7c001a0800b15211948800a68f3940020080036d0c305c8058081073f003174800e05d4b800b238000038cfd6c803e1db08801c0081649b001d288254bf1e80022609096b700002482000814813000104803a169ec0000c080a2890043f8805c0806fbb006490801236c284001e322030001c2467f800e60814f5700211c80520800dd3008e088020365ea80058080c92f000bb8811a1e4044005a027630029c08007cf0039f8800c0803ad50007c0806001a50000240804627000dd880240801247053a70812c080008301b2d8800a08016131c866c801e0820ab30008e8800c0806da50091b0807e0800089187794800e080038b041338801c6cd860003e0801c27001174811e08e7e8015605cea4020c9aad34004c080b867000bf480020800bdd00545880785f54a8003c0802605006760801c,
  0x9f2248014a080033708005db00a49d001e08030790132b8804e484e2c001015f5dc001208001e70273d8805c080296902f650803a0800c890c0294804808001a304e27c80060800061032fa0800e3ea84406b4be704400540cdbdc002e080366d03fa98805008000e92d2c38801c16fd40000e0800eef06c49c800a0801b2501a730802a05a5c40012564768001203078c00bc0bd96401a4069a240004081b2c50002f4801201f338001808007f7278fe8801a08ef18900006480040818ceb0001d480540f0bac00d208007790c9cf080480801cc9104640806208093a700048480400813adb002cac807e08001cf820e00800c080034708004090074b9001e32b4dc001e080028d00be50831a082f2db0000ac81aa0800f4f016508802808064c90003488030080812f00bf88803e028424011a05ff6800dc019ef00014083306100087880be080591700141c800208002e31026b880280347280042,
  0x821a090000f4801608000e9080018d033c49001e08004072e386c802608ddcd7000040800a09ae77700000c802c08001152fa13c80d2083e4490005b0810c023208001e080038f009024800e322240009c07b458001c080134901c95080382d70a000a66a31dc001408003350df5ac80760a4d00000c08002510316c8804404ce20048a0800067080013d056cad021c0857ae70000b4803208028bb022970801208003b901a8cc800a080051500439880420803c4f01140c8018027fcc00060800d01003708803601ee6400140827c2b00023c811805abc4000208012c104dad0804808003737e88a0803c084b641000328805a02459c00ac080128f09e8d480b008026ef004114808e028260010a080090501b02c80280827b21000ccc80c0080635f0008ac80b621fe9001900800dd500105083263c79e4005208001fd02ee008018080080f0081908032080e8a5000134803a08060cd000fd8800c689460000e080f20900349c8156,
  0xd55a400060804541002c48802e096fb40044080115f385454805a09ce800006083df6900020c801c0801afb000d148032080551b0007e8845c08008a5952d208240136a60018608076b50001fc801e08ef88d000058800a080336b01c914805608002c5077b788016080421f00345c801e05d150002a0803b5f0033b48030080156500ff6c8038b1695c00640805047031314803e0801855014758801cc01410005401bb2800300800ed100430880140809ebf002da0802a01b6640016042de000300800133080013909bb8100080802b13025fd080d0080159b005c10806608141d3000fb4800c2f708400420800191306a98808408000470b5c2080180807169003150801a4b961400120802be700158881240800283080037700ab91002c027578001c01d400001e0767f4003c1625dc00bc62008405a42dc9fc01d4080258d009cfc80141a28d4000c080136700c95c8006080125301c6888012,
  0x800779028d58800c08561c7000030800e44d3d4002a0620200052202b54002a081e1af000108804408007c3024ce0827c0a4a2801267d43ac001226315800040800065080006b24db9100183f7f800084080002f06a428802a06d0440012081f5dd000f00803208000b308001cd08e905000a159bb80054086e083000060823608c461f0000148202023a300054189b28000c6d65f000860805209003f0480b8a824cc002426bcec003808070ab0002bc80906e5f34000608699b9000190804e0764fc00423b1a100004080b1e5000c1880a408001f33ca360800a081ba390007ec80260800d2b031d8081ba083b68f000054825a08002f58107e8813002af480024080071f171f9080b00800f2500e330803008004a3006d708040082e15f00021080060807fcf0022bc8072037380007808003fb009990802a0800fef03e28c81980801c450a57d4803c047b2c002a08000b3050f40800e,
  0x124db8000608000590800071086de5006c3242c4001e66571800ea08015430149dc8182b8859003700801471028890801e0803d730011f4802403f1a4003808005fb72ca5480820828e2f000438803e08004bd44f02c80be080480701866081be87aabc000a1e2790003c08035650021d880180807a6900109880e4080064dc2b6e08066802b24002649d428000c868db00010080007f021db08056080040f00b254800a085e9b500015080c80b2a800022080013303e8ec805c094dc6100001480ae02cd68007e4d18cc00a0080312100c15c808a080010f010f08814c04f9c0016820c8d0025208481910000ac83960800f433f0aa0802408469db0000388022027d74000608023c506ffa8803c087bf2b000030800c08000c52f76788050176c68000408008dd09a4d0801208035d502163c8006323ee000240b836800c6060f9c006c0818efb0006cc802008004c701330c8046,
  0x1a4674001808014590084dc81020846d2300005080701b3150016a0501c400ae4ee6e002bc494358017408000b3109c80801e083b01700003c8026bfe4480016094674003c080049308dd74801461f9f4001c44f9040002080006d083450801c1ceb88000e0809b93001534802a09cffd500000880282200f8001a0800905002d64800408018eb01602c801a08187c900039880900e1f88029a1b784401b6081d6ed0004b8808e96cb34009004c65c00180bfd840018896d240012738408003c08229670000f0802c26fa3802d60601e400c60811ba9000d00801008f3a000360dbaa40036080201b1156f8809260f94400340836e030000b4805a0800509021a98806e0903940012034cb8000430c840000603213c00740801ea100318480d81abc9c00222506f800141541500064,
  0x808a7700045083201f2bf001e00807243002e30800a130a0400060800fef031fb080aac88afc0004634d4c0038080034715412c808a0801d09000970800408001a518388880840808551002e808056080014b44582c809623e6280174075f4000603aee0000640800a75088038824608001cd008f3480080802755054c1c800a0800b99004ea8800c0802eeb000690804808004a916d76083540800241010098810206c9b4018ccb7fcc0032080d1b1003bc8805a0800713028e14800a12d5f0007405e4a800123946b40030080020976f9e480ae1b91b800ba08c0eb7000014800a0a42e0003e08013690e3944802489057c00060709f00010075d5000e45caa68028a0801c8d001ccc8016080157d010ab8803ea808d4003c0c074310000048052080046302c670801e709794000e0a9fa80034b12b50003c0800265056b0880200c7b8800ba,
  0x314f4003207f1e0001e01f30c0078080099b08e34c80820800e57003d5080d20800b9b181f2c800649a04000120800971ae83048062080061102cb28801c080125f1f566080140800d7917a9988010080015d06487880500801a89009e18806c080b573002960800c86726800220806fa30003cc80fe04a9d800100801549004cc8810a0d8db400460809b5900073882b8cb96e80198a7e18800062b70ac002c081f2cb0000bc8060080a59d0003dc80360800355ceb768801e0550340054081810d0002cc80244d11cc002808097250085ec8056083ca6f00017081b40223f801860801fbb095d6c800e0925a000cc0800a213002d88004080156717934080324aedbc0006080017508001f70a50b100040800089080008b0283c900440715c000a20800a9f010a84804e080721700046080120800cc700bb84803605b010000a08b0a4006008002930b4a4480240800935d18ca4801a080008908001f30ded0100b8,
  0x80ec2100033c8060080101f0ceff480260800151082328804208005a704d87c800a1ac55000440808261005c38804c76ea5000a2032604002a9edfd800420801a210017f4807e48ccd8000651de0c000c3169bc000608003fb027258802ad1991c002a080004f08002b305e681000808013d9008c5080360800101bc9c8c808a95b810002e0808609006f0c8054080013d080015d00c7450038082a9bf0000ec80464557f00518080326f0064c080b20697bc001e0800a970c48608050080aa15007a808034080010f076e4880ce0800fb30014ec809a0800dfd001a888170080014b05a4888048080089f03ca4880300acaf80036080153d001774806c745b34002808033400f205cc00002208001191533fc802a0800755004128801202eaac000e06ed38001202db2c008e080061700d8d8806e0801ee3000bb4807003759c05a6080446f03426080d40802f5100815880060b857ff0000048154,
  0x80069d00b948802808016db05455880080800c2f019c4880880c3e28001808004d527c558801a7c01bc008408001eb05b07c803a03034800240805cc3010b0080b0080215b016ee080a00802ff5028aa0800202bacc00c4080076d022adc80181a963400500853eeb000044804c0219b400380806d4f004bec804c1f29e400180813e310000fc803608005d1ca5e888090080127900190880560801021017fbc80960a40900022046c7401868a9d800344080335b07ea4880280802b97002388833801f4a800420810975002df48004080021d007d948020265c04001e083d4bf000590806408efa53000048809c52d190009808006f7005e0080460807e2b0066cc801a14704000480bf3b00034080184d07ac28800c5b1d30000e081351d0004cc80c416b51c00088e260400340ed23404b860100c00e4024d24026a0808dd3000248800408005cf1b72008066,
  0x8003a106e088806001ced800380d6178001c08017950a6200803e08a53fd000064805e08000a30694688126020de400d45469c4006c26962400100810b5b00330c805608003cb016d5080ac1cf5d8005c0e60600036080a2c500bd5c80165a430800269024d4002a08001b7d9145880309227d8000a082285b000d2c805012ec4400660877e3300002882c805b2d8025a792f74001e1718d802e0156558000808005990116a880a00801fb5000be880b0035d280028081f9d3000a38802c08004fd0411d08010090ff00006080146b1dad44803c0804d8300722480260801ab1095480801e13f37c00040807f5b00b01c801e080061f03f900800c09e5665000018806e0a7d040018082359700011c80b8087878700005480980b9a77b00000483c0080490d002a1481540813b290002ac80240d938c001449906c000a080aa4d00267082300805281019eb080cc,
  0xd77acc01c8096d1c00121b6808003a0803fcd005334805a0818ed70003c08012084171100005480b40829d4d0000e480061339c8003808536710000c8803a791154001835cc4c008027ee6c01a40818df100080c8112080c5d7000e5880ba080af8b00030c801808023bf01892480124dcee0001e08047ed01d9dc812e4112f80030a4681800d296cefc016e083010f000248800608025010087348010767d84003008004b10584f480660800c7329c070801e02d4ec0008080368f005f5c80040801d4b0019a4801e0801aab03c900803c1b4e48002a0800c831c017c80320913f000580803b2d00222081f4547768010e01d9b4003a08032f3007c388062081259f00034c801608002c508002ef0134e901d408000a308000a75478f100200848be1000050803c080002f0593f880d608066cd00024c816e08016cf000a5082c0810170005a363de400240810f5b0003ac803401be4c0042,
  0x28cd001b0203950003a08003010a422c80125b68d8011a08000ad080025909ba3d00200800b997ee80480780803fe9001564809c0f0e6c000466c324008a041a00000e025d9c002e08001a3080028100d7290048462bb8030e16a3a40300c439c40016090ffb7000030802401f9c800440800ae7007ae0808816aaf0007e3f726c00323c2f30005e0814bb100023480420d8db0000c5707c800029eb244001028b39c0020054ee4001c080668900099c800c0fa4dc00120d674000a8ac9a7000320801c27006794804c0800bb98783dc823a06198000440801a05221ee88028bdfcd801280801ea1002e288426080006d12df54803a3d65d800de08001c9080083f007f45006e0800355008200810208037ab039434800a1ab7280036130134005a080e83300376880200800c91027ab88012080f3770022648010080076101671c8014,
  0x1f966800080800e27003e78800c04e520000a080059f027984805a028de8000208114dd00057480967ba108004e0801c0901dbdc80c0a97f0c00420802b27004048807e17723c0040080035500d7ac828e081fc33000090813e080013900d41c802008025730fa004801601b07800ba080413f00065482160801a1700d78881800800935014328803e08007090337ac806c0807eeb005e64802a0800e350023008028080072706ab308108080135d0091e0805608003d71a19f4802a08001cd07fae080240805d130147288024586930001e080b90300248c80282263ec0374084c313000164801009c1d9b00000c814003724c00100801c99012714804e08000b51f53c080200802231000a0080480925d00042084195d0001dc8036545f80005a0826f650000ec802801c11c00240ad43c010403790400101539cc001a08000a3080016f043eb900be452d240002080008b07af3881243c71d000b0,
  0x8003010c8400802a080139100452480540207540042080193124c4808084080463d000ee88138c9607800120bfea4000c08016f900833480a45613ac003c0800493b5f5c48052080d96f0039a880f8028388001608009430065f4800c080020b03237c805002fb1c00281f851c037a081181f000e9081c8480ec0000619379c00240800407013ed4802808027b304994480d404c024006c049804013e0803e63034fa0800657a81c0010080149933921c80182beb0400120fc2a000200944391000020806408000c708001071e1699007450645000be0801b4f003bc4804408d7640046529b60000c0802947001068803608009ad07101c80fe080060d02b960809a08009fdb5017c80c0329b74009c069bf40120086ab402ea33bc20038e0ac9af500000c8012167760000647dec4003c0800d3d00fd8c800648ab30001a0803dab0003d4800a,
  0x80f0a9000310801c0828687000348800e0807b1d0078a4803a033918004e080007f049b24851e133f3000220800e75083b5c80b0058e4401120800de5007b1881d408011812e3c80809cb4cee800d8d3bdf800900bfb38005008018f5049af88048b8c7980012080364d002f84801008005db43be34800608010a51a9d488002082deef000134804c0f82bc00200804e4f00042480a2080038f00e9388010036b88001a6981ac00240414ec0022080004306589880180808747000b2880200801eef000fc8801808001bb21bc08817a098c8d700001c8028080134900bb2c81b808003350e427482d00790e402e20836cd90001408018b11810009c1d08a8002208a3675000084809c080084100f99c80080767840034082fa310006cc80180801e6d0046d48038039b5c0012152f60000a08039dd00081c80023387b8005408001cfcceae0801c0800cf1007d58804208004250069cc80d2,
  0xaeba14000a080009508000b31ed9f9000c0801f990a0bc0801a0cf4e400dc0800cc708c5bc838608018370816c8829208149ef000c0c80361b7cc8005a080ae4f00048c80480800d8707ec9c80322410f0001c0393480002080024b0647ec801003870c008a0801a6b1c2060800602307c004a01d980005406fd7800248b2a3000540800355c1c5688048080b9cb006848801820fe4800161f0c5c00181df85c004208009fd02bbd8817408002f50077a080a8086d68b0000f08048080aa3b000180803e03a75c00f40807f790002c484700800aa900259c80e408015b50015ec82741dbadc000e202a30000a02af9c002c939674000c0202c400540803af30033ec805e9b8668001a0809e87000af4800a0800355069fc080060747fc003208040b104439080d208000a703efe4807218c5d800dc08001e7040950801205bf5c00620804783001978800c,
  0x800dfd6e66c4803008cfc4010a080039704707880847644e0006408097b100052883c2082a76d00032c80700837f4500024c80bc0813b1d0014a4801608012b344b4d080127d1dbc001a0fbde80018047d5801003254e801fa72cf4c001c0463440008169c84002208496af000048802c08100e100029080160801aab0f9114802a912630006c0800f4d001ab8802c0803ee700568080060f3d04008a0801a1700eea08004098bddd000018809601e8f400780a953c100000c80a8080458f00038480e6080058fbe406080781ff09004fe08001c900dfe480660808153002ff88052080094d494eec802a0803bf502a270804408035770143f8806c080003d080031d0d8591009678ca6c0156745268004c08010910010208006071b2c000807d864000a080df00006b54ff4002a0801c73000c30801808105190043e0803c0801567007e488026080bb6100145c819612ddd00002,
  0xd66c2000140a10799000008808808fdd8000e4b87bc0070019e3c00bc0510ec0006080597b00b3188054080a45700074080f6622d7404f6113178004a01ff640168687e9c0100080e36900287480240801ce103c1d4800e19dce000101f7580001a08002a51b793480523c9f480008083186b000848803408008f500873080e6925dfc001208002a100b2c0801809bdead00001080ee082830900060c801208041930386d0805c0800ffb001f28804c0802b99051840800e08382330003448184bd108c006608002bd34f650802008013f900c470800608004d50e770c801c074a3c02ea12d2f805860807057000f548014080263500cc8c8010294edc003804534400220800119010c5080061a18dc000c1bf5640074027e44000c82df5c003a080069d004db8801a08095b10098fc800a26a6900008044180000a1cd9040048,
  0x446e9000f648f00401b0080ecc3001054839a0800c41075e10813e0800c1100b43c81d4041dcc000e35f9b00010741270007e709e540014a9e71c009494cd64003e115708001801ac68002e0803dcf000da48038080035b06ea14805a0800337129e18800a17f4e400c208a425500002080940734e80042061adc001a01eb800004040368002a36ecdc000e08032cf00f968806408006c50168c080680d4b900018080440004e0801f850010f48012026a80004608094a500072c80d407176400ea10e33801e00808bbb008f78821a25bce4021c04209c027c0809a4b000174800608061930288d8804407c6c0004801aff00006080454101525c802228bba0003ca00c9800360976e8d00000c8032047138002208000671c7634802609d288000a08001cd019dac80140804d3300152c8016,
  0x8006a399969080069ab4ec003c02423400863a3420030c36c7d800f029c0180010026d18005a08d9b7700003c80840802b69001d948012084c8d900007880c80800265013da88030392188002808001af04f728805a0802a970081e48060080549d00053480080805815013d8c800608062e9000538805e0800823511f5c80c8080f7ff0039148046728100004808001010196b0809261342400ac04ad0c036c67b924012608016db000f9080081e67c000a00800f6740c68080b67c7014006a0812ca30006c082f408002dd5e2918801e0974b7d00000c801a0800295080043f01862900462b6bb4008008002659f025c801808173d500100c8012080014b0a43a8800a0ffce4002a08030df08da2080025b647400060800071080015b125c510018084ca0009a19895400b0080de7700047c809c0800b57006734801e087eb9b000028800c08029d5035bc0802407bb98000629b75c004e,
  0x805b25001f2082280a3b9001442e2ee80024237d8000080800209031690808e023db4003c08032ad04e7d480264cc5100058080060d002b20801259a924002c080760f000c648012080006b04754080821678bc002603d6900042080b2b7003724800608220df000aa0801c080026b05209880500800137019da88048080055d0069c880180802f5704d548809c67a890019c0d6b1803009384d800140802e0d05f410802206357c004424b64401720806ca9003d8080200801ec70020c080b20800293187c14809874ecb4014e0804f19003f9080c0da2410004460fa780024080116f003940804208001f70090ec80541db2c4000a844980000808014750042b0802408109930000e8802406f6e0006008205c3000e60803408009430705788050080a0ab00044880340209d00024268ab80012080f9fd00020483620780800012066e8c0016,
  0x80dff300108c80d208000350435608072b9c874000c083f57b00003c801408024af01241c803c08003f56b03b4801808002a12acfbc800a47640000e0080016701b8c08006080096b03ca348004080089b147d4480020f2378005e08002f9770b448006031560006e21882400221b90c000380808ca7000370801e0f55640040080094914da14807e34f3c801e00800e27183198806c07908000ce0802c5700102480287992fc017a08026ef0a6da0808008c33230000a0805e61e564001208001070606c0812e080472300160480dc080edf70001bc80900809f8f0005f4820a05377800de114864008002199400180804799001f1c8012081c7fb000b98800c09643a50000108006081630700015480a20808405000b008030081caf9000320808e08000f187bd0c818609b4c63000018806e080205f00395c8268083245900051c80320bb34800100811519003c1880380b16e800d2080082300418c80ca,
  0x4137c00060800d21014070801a0803d2d00e59c80640800409005e74804e4f060800a2080d48d002274804a080021d034a00821a08009050fafd4809202781803d6080089f02628c806808007c90ade0c80100803bd100099c800808008cb027914800a0851d0d000378801a02afdc001808044a5000d94805e0810fa30001388062022c7c00a001d2a400480875f400268490b80030aec72800400825c810000d8800822bc58002208010c1001314829a0804561011580824808f09000040803299000948801e08005e7017e748006190da00074080074f0cd988800c0f7ca00012080199305d85480160800ed101f710804e0ec70c000e93c248006008008bd006b08808e0805c7500081c810a7d2e5803f6080536300073c80105455a40006095070003208620c00a6080283d03192080143e1ea8007c0801a230084c0800e060fc4000401d73c000c,
  0x80038badfb4c80640801c3d00a26c80300804ded02d66c807e0a5ed0003c241bd8003c080001f1438808036cfbfdc00480801543000b7c8066082aa810003a880b401e7b000aa08002771867c4805206aa5800601b1548016a0e0b94001002ee6c0002080033d06cb6080fc080654b00348880dc08006f1c48f30825a08030d700050c821cb3ca4c009405ab4c005005d9c4008408378410000a4800421738c007a0891e8004808025430005f880a6304fa400421c5e28003c01d22000120ef52c003e6781c00028080149f0b1a508038080156506e00081ea080085f00855c80143821740028355d7c00480800c6d001efc8002095e653000020801ebceeac002e284808000803f5c800d20805c8900041c804601c7e8003808111d30001a8813202cdbc0094639dd4003e1973f000e82976000042,
  0x1372c80036080d0ff00044480480b3b2c01084cc314003808f734f00001c816e080673f0014f081b60801b47006f1c80dc08001fd030c5480663a41c00090461e2001bc020fb800d803556800900805213005bc880e0048938000a080d6e100051c8038080351d012e74801607a5080030080083f001cc8802c0c20f0003a0800b990026ac805c1efe84001c0e156400800803c5b00052c80360801327001be080c629a0a4001e08002e705633880dc08010bb05046080720f384c003008001eb00a67480a21294980062080f7cf00092c800c0807db700586c804249c52800de080044900a9f480a20bf07801da08648ad00007481aa080065500335081861ffe1c005e24bda8002008011f505ead8807008001a308004bd00ac990044089a80001e080009508004430306ed0162080b9e700098080107c5060005408042d300040880620275cc0016038f88001a,
  0x7273e000320be664002a0815e210000c88046b96ff4008a06874800e01e0ec80012940d2c008e63c2b8000c86d2d0004203b484005a75f198010e08008bd74a66c80323571b8001e0698d40078c3bd7400221461780086080051700743c80ca080189b1c0638817608028d5004ffc805a04b2c8007e16dce4000c0c9952500000481d808123650006fc804a080067f052910809608004e1038ac4822608136130001388108044898001408014cb00d180808808071ad000210801e01b054001e09253290000488092079334001c080123109bde4801e08012cd06e1608044759338005208015c100156c8080081715300010480be080010f55de0880a4080346d0226708216094eae900002c801608002090c4e78801e04e71400480ece440008613d8400a808017e9000b3c80700f639c00d408ad8ff00005c801208004cd902540801c,
  0x8000e308001af01a6d100a20817eb5000624806219dcc80066080f2ed0020ec801e771e00001c080094f1162c882840801885029d40800a0801e2b002b44803092c72400020b2f780030080be25000338808410232000100800b893797408032080232f053e9480120b2881900000880c0081a81b000118822e0814017001ab484980807091002bf4803a080283109970880140800907002830806a08002231b891c80601015740006080018dcc2a908048238aa00030080001d080035f258001007203354c001e08ea1c9000060808c6765c80058080386504bfd8806e080700f019e64801e080010f641c00802e0807f3900d0ec8032479cc0000c028e88007c08322730001508012080d9f7000354803802854c00ae0891a1700004086a0080248500390081261bd554003008000d302a06c80481e2934000808018671b9e8c800a0801ab10dfb60801e0800ae526b1dc8068080954b001684804208001cf0108b080308bf4b00028,
  0x800aed0c5d608026c0727c000c9c2f7400c6031330004608012af004d94807a09be5b7000010800602522c00423c31a00004080165506a7b88002092b9ad00001480d602383800e484ace000bc0388d8071408001af08002a101d801002a0811317004fcc804e08036e30004708034048d98001e3614dc00421ab96800260802fdd000d4c80243594bc000a0800653354cc0800e0b4bfc001008007f702e79480a40b71dc0022080ce4d003f7880420247bc00020800359a77790800c08006a3373fb88052080015d126a5c80720800eed001110802a080058f022254803c08b77c00182a4bcc005a6d7520004208000c108000c501854d004801f0bc001a02edc801003ce5f8003008001390816188062080015b02056c811237e99001041385c803640800035080006d18cb41410e0804eb50051248042080bdb30002a0800e047c8c002e04f428000c,
  0x803af301fb98803c26aad0002e08507cd00006c802c0a0f0c00060802e5b00617080240800d0122db488016080114500bae4801a08e138f000058804c0877dcd000030801e080063d00476480d808011ab3e466c80b601b89800e208225850003cc81ce08033d307d2f881f2081e15100024c830808108c70005a48012081e9910011608046161e2c000208f2d61000010801c070de800380800a49873698801608036310040748018080943f00066c801208042cb006168808a0800cbb0017ac8062080016701d5f0803608040870050a4806004918c00ae18b2d8006a4cb9e400b60800c77003598802a0374bc001e08008710890d8864608004930038ac80720800fb309f04880020800d210065ec800a0847c6500009080241062d8007a01f08400480801615130b4c80b80805f3300adf4800c01b42c011a4d9208004e06327c002a080568f006468801e0782ac00740806253001a0c80780800d69001cc48022,
  0x98f9d0002a080886700875480060800191404bb0803c08000df08000fb088d89003c1b6a20002622dfec00be02c6b8005002afb8002202f7b401380636240300120e0400440c7b8c00040828379000084803c080c5c300390c8026584690003006f770001e08000ad08004c70464ed0054589e7400b80d7ebc00b6080141b0037f083a602c184004a500d1000340d4c8800440557c0009c08002090114c8800401ad00001a08000a3723bb4808a08039cd067f1880289209b800240800aa905eda081d09bd38001a2d5168c00144584a4001808416150001e4802e08009890028c8802c080675b01c0d0807c0800ab500490880b007fc58000a14e4c4006208001cd00b6008058c2d7b000c008000470800493051211009803c5e00186080060703f8fc838208022030013508014252ce800340800139080015d1fd401000603da7c0026,
  0x13f77c000e41ed90000606f07c003608000a708000e50dfe69003608017bf09a8a480048b1e440014049a6c004c0ddb74001a080d6ed000310800408002f508539880025e363400280801b41004bb4802a080f94f001920805a08001f70155c4803e413b300024067688003a5a0f240048080e34d0001a48126237f1802e40800709004b708072080048b02f1ec8034026a0c001402f1d4000c1817fc00b29c9d2000200800191080035902bb2100e408e2cd300002882140c67b00044098d28003a39747c00689d30e4006613e058015c087453d000020806008003f5006320800a0af41c004273cc08001e080074b00cdec80600227f40012032ad8003c0800bc3004170802008013ff001c7080e40201f8006a08022b700782481b8082a22d00070c806a080030500f4b0804a02d824001c735c54002a0800161014b508120,
  0x80359900b9b8801aa05cbc019e62e40802e0080004708000a3393ac9403c08005cb027060801e080206900e7cc80540800b23024834801a08395510000c8809a08021e910cf1480cc081439f00105c801434b97c001610000290a4cb880620805f990002cc8028534f840074080467f0135dc809c08001b7032a6481b0431e0c0264080b66300a304802208001853985388086d8abc40076121a10006c0ee78800ec0800f7f030be0826a4d2f3400121871f80046112ca4005008024670149ec80040829f1b000084801e022458000662ebfc001e0805ced00ed30804a5f16c4005e0840bc5000060801e080013d01ad84801808001b105f3dc8008084cb3d0001cc802208042f100882080062b247400ea08004b120ac008044082634b0005d880104d962800840801d5300429082f608b8819000094820a0800e1d473dd080580801723237d20802a080aee50001a4811c0802a730135d484540800eed33ebbc8030,
  0x23e7f4005a080026568f3d08002c99e3c00063bac80003608010911392c4801615a99800500c1118004c4d3af000480715e000380800269c6fef080fc08058d50007a8805208917590000248048080010f3e2e54804407999c000602abb0002a0802fed03113c80520abca800020800d3f182fbc80220800083080013d171751001431f348009616e244008e08000ef08003f502f94100bc088bdab00008884c00801f97002a1883500802e370013b8803008151130009888046137b44000808000fb080045501261500241890c4002e01d718002c02d070001c08005db303b2880481dbd28003808052ff0005788058080052f7bf018801e0a3addb00000c805a0818cdf001668804a08001f70a2a54808808001a5a9308c804a051ce0003a02ef2c013e02091001ec080071f0046c8804a080397900e2b4802408001610279d4801808004eb01bb74803008030a3004624800c0ccebc0046,
  0x804a4500acec800208da951000040802e0804429000384802a08dec71000030806c171498000c080291102fbe0800646725c0014285374007008057c5004e848014080c1c3001d9c813e08005e7004018808808004a9863808817a082682b000804851e080815f000698804272081400060542f8006a080af2b0001a480680306a4003c08002516c33f4800a051cd8002426b56000bc0801edd0050088006080a4c3000ebc80640898555000054800e08059bd016d18801e08014590048d48036081bb51000850800c080042702775880282b46b800140322000010080029508fca0803e080b3e300022480846b968c00243d8d94004e080195b0054f880060814075000f7c802208011a7001818807a08003a90164a48028086eaad00003c8008587e0c0028035454002a3b5470003c08006f10115f8806208032b300068c800604b8a800be31532402b2080006d2a6ca8818c08079af007cb08456,
  0x801c09035f34809e080058f0ba18880540800de700b87080100864f00042083e2c002c08000fb0843bc803c1f14c40082080803f003df8803808002f900b8b880106d1898008a0c1f2c007408000b504c21c80041c1904000e0802f09045c088042080051b0255148034024c8400146956540012939ad00024080dbcd005e48800a0391440026086ac8d000158808a0803b7b0005b4801c080014b3c140480504028bc032450bb5c00a80804643019834834808004450054ec82a63b1ad800360ec1d4001602e5f0000e0800a751df2ac8022080038b03acb08012080069d005064801e0a005000086a048000100808ba30025e0801426d2f8004c079fe0004e0800c311c0074805c08001a50c1f34801608009590098a080966b9a9c0012080013305e65080bc0a45d9d000008806408017f5209790800c47c59800300367f800c00800dff005898802a,
  0x44cc8000a246bac003c0823c5f000744802a0d1d4800060a6d89900000c803c8405dc000c08198170020948012080164f001db881400682a80036044a7c007049be4c000e028e20004014292000442e2db8001808001d307e7a8800408003fb03fea0800c0805d5500e0888072080043f0325a4804e24da280140080327701f16883ac08003a93cbdf0838008027b3007cd080909ccfd0000a336dd40080022484002208000f145e508800ea83b0c003c1a968c004876fda40004191b8c000e17d730002a08009a300283c803c0801af3000cbc80120800dd3004900800a0801b3b0009b4802008116db000334801e256570005401d428002801f488001e080001d3414848036080146f002d908014a3e18800c0951578016007c90801020800a570056048432d8f000016e08534e300003c803e0801a510864b8803a,
  0x801a690d5894801a0805da300b6e0805408047dd019a988042930f4c005a080103d069bc08028080d96d000150803607bd740078083cb8f00045c8096ca5768011495d24002160800c7327bc34816a0800565d8b74081fe5f7ba4002208000f109f900806811cbd000580800095080030103b8810062080a5d9001934801610000119e5890803c2f89380252080062b03f8ac801408001b1023164804e080146b26d3d080240802ce90bba9880e808006533f586880140803ba50013108018031540003601b03400a666f5b8009e147aac00060801645001c40804c0800b1b004428807208000fb0800175264f55000e0ba1d8005a0802a65003e8480a666508800a40f722000a60ace9c048e11f5280024080019910eeb08058081f00003eb012240004041214003208e16800421dee44002a080086901b040800a0800509080080f00479500740800bf50028248168d6426c0246,
  0x54487c001c0801475014664807e080312100051080066b90f4002608129e30009b88040086227b0000d8808a816f3c00963cb748006801d7580076080051102c24481561c353002f4080008b04cd88826a0898b6300009c803808044fb00acfc8082080091d003ba08078093b973000030806c08003290b5a8880fc080158f014d6080143c5c980024085788d000230803c0204b8002a94d10400780806f7d001774802448194c000c11941400360cfdb8003a0800a490a032c80440214e4009608006470050008030062720005208118bb003714804802fe14007a08048ef0003b8816c0808d0d004c2084520805387010664806c030004000608030cb001418804608006170720e4802c080153d04172c800c03076c005e5b72e0009208003fd00b614801003555c00ae0acd40005a08e68c00680805c3901760c804201ab28005a08005cb0042348058,
  0x9ce78b00001c803a553848000c09393000060812f4f000bf4804a0814233000290805808000c7080016701722100600817ed90004e0800c43bc78005a080296f03c29480180845bdd0000e48030025df40038080134900a904800a080654d0063c0800608032cf00825c803c5b680c010a0800fe9066b4881840b17e0003208001df04322c8028094bb4002a080127d3133c880120801e01001224802a0800fad0023a0805c0739b8000a02a5ac002a947400006c08003f5b07eb880120800d2b004a4c805a08018a70a43d080360663cc004a08007510034f080060843e8500050c828e08478eb0000588048080062329853880b804a2c80012048b4c0014d98464000a0801f91000b8880440806d2501c3408004080008b264678801e8416bc00da08078d900033881aa1f76bc0114087cec00c6024dc0001202284400a010791c00200803b810004b48046080061f13aeb08026,
  0x12e7d801440828c6f0007b080aa081a8ff0002548010080016700ea24806c5282dc006e407c68007008074b7000348806206f8e4005a122a70002808007ed1e33008132080365300057c804e0803659004e00810a08339ad0000a48160085c8c0030080060d2cb5848038046c7c00dc63fa140128099a84001216acf000ac18b898004a0816a5f0006ac8006082390f00020880d608007cf0577a48038078e74000a080006508001c126a139006c065df0003815c8c0025e08052c700123480ae31aa28003a08006df02b89c812804c2ec01bcabc7e4001002784c0018080194500093c80300e6f64004e08013070322e080200800dbd0777e0800a080ed3d002f1c8068088e96100004c800a080e575000a98805a0800a1f88cac4805a01e480004e7dfff400320801e710dbc80802e11765400660806785013a88805c3e3ce000a8080396b000f5082ca,
  0x800449075ae4802a08080950003b8804266ca0c0016080a1a50018d880260820d5900040c8018080061f006ea480060803023050a708010080004f080037319adf100060857d67000294801403c9ec00540800aa91cc6b4801005114400260cc1b8002e09f9dc300000c808c080050b1ef094800a0802e93001f8080180823efd000390805601be740006080041904a768804092fc28001a02991400ae0828a1d00038880ee08019b500104480500801d7d021364800609400000600cf1400012a3978c001201cd180004988590003808001af012980815610cb5c009603647800f6080d685000a948142080012505e6c88246080037116d12481160800e2f6bdc80801c1641d80060aa5c68005a0802905006dbc802408006471ff28480260800529002fc080100800a49065460806e08112250001ac803c08036050006748042a57f58005805362800d4c6d6d0017405b8980058,
  0x8001df0e6fc8801c0800b1b2c1b70807ebc2bb40026081bd3100012881c2081887500214c800607665800700800593028848802a08040a30065dc8048207354000e0a9e2800160804243000b7c801808007ed044d2480060801421002a308026d789b4002a08008c37d5af0813808034c900350080460800c5f003024808008ef003000014802202e89000620881fc1000034808208000590800089046ea900d80abd6801146edff002d6080065b17aad480e408074390061d4806e65b04000420807e9b00ea048040c5765400203f07dc000404adfc02f408000b51d658c803608035d503afe0800807667000b40811e6f00123880060801619000d6c80720800bcb4f4c48800c080bb270001608006080cdd900026c801e08001d303ad188046080612d001374808a03970800540800f1701ac1080aa02be04004809ab0400601990c4000a08023590016f8802a064434072c035eec0098,
  0x8012530bc16c80fc93555c00260801a2f0010308082080775f01286480022da478005808da19b00001880f00807ce5006a088008049a48000c3aba700034080bbf90021788026089ded90000bc81d80801231006864825e0800b15b42490808063a090001608aad3d00003c804468167400880801de100fda4804a0800f5901d4b8800c08052db0033e08112080610f0068dc81c20800623031a588006080017b81b3ac80026bcd8800423afc0c003c08005c9285fbc80068751200030080166f027e808184c145f8016208020510d72d4800eb9b688006002c7e8000a07f8e4003c0809cfd00a83c802c0801bc5060d64800a08168c50002a0800c08000c70f27d8803c08000970800107023cd10002083e7ad000554804808016930023bc80182c6eb400c045f1b4003a080091d01c578802c0804dd70290c0801c0802b3d0038b88098080a9fd0096b8811e02055c0200b99e8402ac0802b8d00d30c816e,
  0x31ef8005a08067c10002fc80100800d79003204802a8bb2d00014026548017429ef4000160800f4f05055c801a080018d427520801e08002bdc5407c80280c4eb400080302a40006100003db6679880dc10000355acf008090bc2020000c080132d051f1880a80808bd5000798800e085cc8900005c8028080010f0e8be4808c080490d000364805a0801ee3055ac0832808299350000f08048270c60011610e014014a080013715f0e0814a01d45c01304eae9c004426fbcc007e0800949003a78809c08001bb17a85080040197e800181a06e8008a0a305c00c2080025f0423e0801e0819df300010c80a008064f7000cb4803601c3c8002c080629b01e1a0800a08004810099e48080470504006408001bb03cbf48048080015d080017b0289bd00a208000df0cdd1080120800c5b00176482401530cc01f419e79c004201cb20001e0deb54001eaad578003a,
  0x2f54b400ca0800aa908b188804e080a63d00081c804e033450000e0800b9901460c8030107024002e080009501bdf8805608b90400ae08008f9007e108018080040f08005ad003e21005a08196e100112480460800cf10403e080141200f8002808001376d732880120808af500120c801e08002a10173b88018213c78001208005d5017ae48012231db0000e517f4c00f408019ab0066cc805a08021590c0888806008023b10080b8803c08173ed0004208006080068300aadc852203a65001461b772c0142080007f02d480805004fc6001483899100062080035900fa7c800ab46768003843df48003001f19800a80804fa5030d18803a13b1d4001a080020914c2f0801e10c9cc00060813b3d0000c8804008089d1001908801a0800ffb003cdc800a080006d10266080900800fa35cef8081a008001a300a64084f0afde2000180800e350274b080b4080026b04bdf880380aa2280030,
  0xf0654005a08001eb01d26881580829ac10001a880240800827236c208016500c7c0062080047f52b250802808015cd00186081fe0879e4d00012c81b008028d90a713c801a077a50002a14e024019c0800e6b03b1e482d80f6e8c005e08005b3687198801a03b9fc00040a3242900000c804a100003593f57880ae0801c73058fb4804862dd0c001c4e6864000c080ee4900249c802c080008908000d30281450010080007f08000c51f7c7d006e0800443080051500c0b9001c08001f300e700801a9810140006361e40012c1073c8001008007796de138800e082296d0011a4801e08018b90af3f081b6080022dd27a54804c08010932fe7c480020807ca30086d880580802573047f28800c05cb20003618c24c000e0844ab900014881e06301a8040219d5dc00900807163004acc80340800a97014dfc8018156ffc00600805e2100af8c800c0800d21052f8c802aac1a9000a80800065080009d046ce1001a0801a7d0297448018,
  0x88f62700009080603fddd0010a08006df86707c80460800049161250800c0803cc7026bc8804408009a300c0d080580802d070167a0820a08001cf0159b4806c080caed001b3c8014188a4c006003eeac009a03ef8801445b6fb000da28d8cc02a608100c1000c508078080b327006f2080420806ac100285480d29c51280042080071f00c29c80120252d0001008002f5080046300e91100120800e1700810c800c08009fd07ca04804a1faf60014e6eb95c01b6070878003207c844002221621000740305980012100b5c00420882bd700002080242c95e800160a42b3700000c800c0806a75000264804e08ca87900001880ce080052904345c81723ee0f80060360408001e08003f1012f24825808223910000e48206852d4000a6080211300cf84801a080093500a9c0801808004a332db3080166f122400363566e8000e0844d5b0001fc800c08000ef01807480dc,
  0x800ceb0a6ef082d83982c001da0801e6d03dbf480a246c138004274fc5c004608087cb0090d8801808089510006a88024080477d0012c0803608000e9014cc4804e9d6a880014080abb90001d0802801adc00026095b453000014807617a978001e415d7c001a0800fa10570b88040100668000c08010910e9700805c08016390016d88028080d4e30002e8802402b530006808054e90295a081cc2ed658003c29a870003008000130dc23080da076b34000a01cd5802de08ea0d700003481d40816d5900051480040626f400188ea34c00140803f8b0004f480060800a6300b828800603181c001602f46000c6080006724212480780d42ec00080ed67c00a001e024006601ab0800320afd5c00d20eb00002e808051230159d080180800b03002200804632d7a4000c08008dd093594800e070540008801eff00030,
  0x8001b100d0c8804212d9d4003022d4fc007e080358f000fa8804806ae78001217c64c0038080083f01454c80425784b0002217112c003614f4c000320801b2500464c80c408002abc25d7c823602b04803101e6c1801ca080cf3b000b5c8016080006509e32880060805dd700bd2480081b7684005e080025f03897080c6080094907fc74801e080006b0551b8805a08034a500074480e6080033b03b588806453eda0001404df08000aab3eac00480f8c040002ad52b0002e08120df00021c80120ae7b00018080184902d42080420804dd700fbdc80743656440004080866300d2fc802001b274002a080012502d23880e20805aa901178481380802c870041dc80300803dcf000dbc808c2f5c9401bc080254b00ad8c82465810a8007608afe40006019c500024179f280032065a64003cb0f6d400062473400028,
  0x561100028dc20c0006c36dc68004208017bf121f44804219ec6000180800b2d001530802a080154126af0c819a08001d3080022305dcc90058091735b0000188038081a2803ac01a730006eba32840012080138b2a9fb0806008a1cf50000d081ba08018550233ac804e0800097213120801401ea18003624c8d4001c0cf42c0104d05a84016008036e304719c807a048ab800040800509064fb0806608a26df00003c800c0986040060080aa4d002ba480020800167012d188064280e6000320cefa4001e09e0c000828e06d400de0dda0000a2081412f00084c807805766c00860806341005a4081c2080e1fd0018d482ca141008002a953d7400720807b71000530800a080016100e8748006080b69b001230801a02a8b4006c080127d40f8ac8016080013d0133f8806684c834001237ffc800540a9f8000d2023de40072,
  0x8020ef00387c80f808d1f9f00005c821c0811861000f34811e0807e91000390807e08a413b00003c800e0431180342020f14002a08001e7007ee0803cc2d2d800345c6880007a080bfe300102480be080044900b9d0801e2d62dc00d29d58d0006c080ee730047e880260801d9f006ff4805808003a9029c4c80fe08005fb003b2080480c2a70002408003fb611bd880229a1484000623da9800c60762fc000c080564b00963c803c080007f08003a102063500480800ad9005094802a075c4801a00802581085c7882bc02aa8001f4080014b2af78880e48f7430000650fd4400b29bdc600002080540d00658c803a0378d800840803f5f001020801e0802e01003eac801a0316f0001e100002b1b9c5c800a080001f099a20800e0800a6100160c801c0807f870012cc801e0800355014fd080387073e0001008001510800161056a01001e093d9b900000c801e1f87c8000808085eb0044d88174,
  0x3ec37c01920dee70027c153b28000e08007cf00205c8010080286100f21c804a08043e1044578801808006df0cf548800606fdf4001e08a8ae7000070802e03681c00360800e09001278821801a1f8008a0815fd900046c801808014bd0a5814805802c4fc00020800d3d048560803c09d2e800ba07ea64006624f74800341b6600003008011830817e0804a09f85c0064080bd6100089481980831b6b000054801a02a82000720801f0d0007fc80fa08031a9034ab880b0080122900663881b040a4e8003a080059980cb7480c003a674000c082439d00024c8102108fd80086080004308001251f05d5008808000b51aa39c83ce064e80007c08000c708001f70123a9000eae778c00b2080036d2d3048809862954800061c507c0036064ca0003c2a77f80010081500b0001c880060310d400380804bb5001c0c80520802597004db880a801993800d2,
  0x14de2c002438c444006608024f50510f880520800dab0a5f24801408001b10086b480881f377c00140801583006b4480180800a1303431c80040801efd001e6c802008022310a7e54805e083d3f30000c080060780b400020805f11000d908006080110b046e14802a1e929000401c8030000e0800175030d0c802a08000c708002410fabe1002208011c300699c8068082d2f50001e480d81456b4004c0807eeb0011948246081694900292880380fc478000c0c14300054082484b000ef880420802051001bbc80d20406a003dc1804f80174100000b8ef08080aa08007cd2bdaa4801c080240b008bbc801a170b40001208141d3002b7c8016081bbd5000210800601e12c000c279c8400200f39ac00281723ec0008090f66d000034803c0808837013bf480c45582ac00b40433ec000e044c1800480802419000a18804e0806641003394806c08008c300341c805208016f9006d808186,
  0x80004304d0908030080269f0055f0801e0800061148ffc801c08261df00011480020802b270961b8806c080050b00a4c08016081ba0f0000b48012080040f016e30804a02e4e40048080013d080083300fc4d007e9b64500004080159707f8d880e4080033596db00800602c4cc00d85790240068c352fc000608003a9012c3880460803a2b0013bc8050082ba81000184803056735c05e836630400240804efb00042480460801a6b0038b8803c080027702cc40801408003f11a95288016080286704335c80200b8eec00880802cad072f9c806c0800dbd0011f480b038b45c0028092994001e0800773016068800620e2fc0008082168900086c80460ab5d0007e08001df072b3480181efad4007408e96cb00001c8012080a2070011788006080024101dbf480c425fdac013e09586801fe080b1dd004dac80444ab564011208000830309c083602ddb0001a01d08c000049d85e80056,
  0x800c41002f54801008003d7b035ec803c02cb8c0036080010797d460801a08016b505ec5480581e9b34006015d104001a0800565020198803008019ab026018806a080737f004d6482f40800c7352b17482f6081019f003b808048047db000042b0518001202265c0002a0abc00060080033d00d700802a085df0500013c80240809113000fbc800a0800137016650807418eff802ca080b0510051d480c00b3d1c000a04e840000805a8b000060b9fcc00d65c080800200808b9100197880760811f75000624802a0800de505683880661c2f2400b608001a500b440800a33b60400e408069c100d6448012080045d00564080b6086be1f0000ec811e080048b0157c88050081715f001288813c080001d08001cf26100101f40800823018b18802e0f704400aa064988001c08000fb080017b10fdd1001e0e328c000cd9f29c004808018df01418480441e60f4025c07adfc018e,
  0x8001150a7998805a081049900028c80280485dc00aa2c22a003781c43f001a203377401a408116c3000114802ccdcc0c002a58a3f8003a08004c701590c80247ec48c00ec0418f40024080058130c80c801c085833f000174800c01c6ec000e08021350e0b3080a0472290004e08010c905ef2c810a08005ad04a6c08018252eb0003ab3e14c000215f028006c08007b50931c0807208031f7000e6c805e08037c90022e0801a08caa4001026affc000c19c71c0296185a28003008031d501338882e208548230000648190066c240012063960000ca992780014080d481000fa0801c07e168007e5aa2fc001a095d080040080006b08000a353599900aa0ca3a7d00000480760897219000048804811ff2800382ff9180030d930e8008208000c108004cf01af95001ead0ce8002c1262c0022c08002b30bb3088182,
  0x30e28007a10c54400043b655c010a20c2d8012007e18800520802fd1002ebc801a1056d000160802abb004aac806c0a530c01c40800c73002f14801e08002b301e4e8800c8785d00006093f42d0000148082029d60007223d894002c02f2b4002a049930004006abf0001208004a30c55d48042080169f004098803c03f270000c080002f08002f909238900800ac36db000008856a08f9d2d00003481bc0803f67008d5c80220804b25005778807e0802f8102dad480180801343001fd4801e08001756d5720807e0801615000c3c804a0800293009310800c080089f785ee8804c08002c509f4208018080016705ad50806001c2f0008009a210001807d800005808000954adf308054038808004a07403c00d208005fb056b708022082a2cf0000e48032083de800100801df9001908800e0850e8700002c803c0820593000cac80a608003df00f0d8806608001f30111848002,
  0xa42900048d166200048082fd970004d0805808002771c6020806e03f9ac04d4080005308001151d722d000ab01e8800483a64e80008086008002403f2e0005806a0b0004e080025700864c801408132e9000d348048516bbc00100842d4b0000fc80063d797000500805dd300641080946eafa800b60801625031d248088080146b00bb44805c08bfc0f00001c8136042ac802820800aa9a27f5c80540800259057b6484a6086216d000070800608054b3000ed4800408055e70070a4802c08210eb00045480246ee64c002a1450280022276f2400441691fc000a1dfb0800300800a7b0273a880f00802629006c48801e0801fe1048c9c80500aeb8c004087978c0032353fd80054080564b001340800a2ba85c005c0800c11006cac803608011630137f8802e24bd3c019a082a05f0000c8845a0998ffb000024802c08018d70085b4809608010f30c8cc08004,
  0x801d9900676080240800cf100d6e88040081b2db000b2880380801de105f638803c0804973021130806008026f50c6d3080a6080033500ea9c80f0080136d107afc83380800d55003e3c803608013d500d618800c088b22f00005080660801ec5059b54800a080008b82f0b08080087b57d000190803a08002d702a984800c4b4e0c000e0801247006a4880d8088e9cd0000c8809a08016cf0bfd3c803853e18401ea080335f001c2081a60803f5904ccdc806a08017330063c0800e0800af304c28c800c155f8c00040801e25096d8c801e192c78000608030fb004e9c804e076860029008066b9000b8081900806f610071a080380802309000ad0804608008e903513c802406140401b0046404001e08000e908000f101e48100c002220001be9c449c003626e74800180a93280006081387300121c803c08008690824e4804e398db8004e0801843007bac819019dd54000e31bc100010080011b0b33d0800c0810283001f988044,
  0x84834700019080a0111cf000300874af50000308084086c18b000078803208585b500017c8054088ffb900002c8004019dc4000670a3580014080fccd001ee080a642023400b61406f800580800133488f28806c08076db000a20803c038508001a08012b935ca1c80ae08005b301bcc880369db7c400b2080512303a908803c028b9000021354240034023e8c004a08584bf0000b08052026c640306138ea001bc0801ea1000c1880f0c36af800b008061870009f8809c0800443031e7080180fcb00002408287fb0002a88070080acf90001c881e8080665b000fc88052080109100381c800c0800eed159f848038621934000c593f5c003c080399b039244801c080107300c33c80d408310c300004c800c022bbc008a0804ac3000340804608005ab00390c80383abc1400de2c41d8012a974994016208b903b00009081981c1c4000fc104ec80014,
  0x4db58001008e4bcf00001880660b796c003c08011c3047e1481a40807ded012264837e08019930008a0800e38de7400ae01bec8000a081846700024c8096080021d00715882f40800049664980808c080136702157880d6af5dbc003808006fb0c571480040cf9b4001a08079390008f0805e8aa134001261f53000020803bd100097c802a0801a05009788804e21fe14001216dac8000c0800eed034f008012026714003008018c70022348004080013702f6f4817a080001326c280800e080039775dd2c803c33565400180725140054526f94000608061b5000298804203b7d4001e13c85800420842c7100008c802a05baf0003c1fead800460979a4001a084a8d9000458800a0812be90030cc802a080114707c0b08032080376100141483e208052ab0002b882c40800049080010d088aa1012c0383580014019720000c0831a5900017880120805723008bac808a,
  0x8043330006e8801c0806f8500267080140800bc300a258807208968c01a2084839d0001208008080015110c7f0802208015490104ac8038050924015439894c04380801b6b00191480320800c250055a0801208438e30003c4809606b6300004093a4cb0000188002080129700ad6c8042080046302a1c0803011092000ac07a238011c097f3000f4080139300916880601114c8001408097b70004008046266124000e080529d008d38804608b0d4008c08019c700d1bc80181557a4008208003df00468080500c98e0002a08014bd05108c8036080030101a6e08130d470c000ce08168c10029b480f40800c0b01659c81400cc89c007e05fec000b419128802161322cc00340800377009714808c080075100c7f4801214b64800068fc2cc002224c858008a45ee44002002267c0052b90f40004e0801bd9018b7c80200800c770016ac804e,
  0x8aa6a10000288076080042d02115c800225c268001c08413870002708020080e7df002f3080041cef18005a52d364007408034690170848012080079d00749880645149e0000e08033a30018f4801211daa0001808048a100cbf0801208e556d00004480060800fa70043c08024046d78001c206dc00026080bf0b000cbc801c22a79c00421f9338000e08274e500023c810e25b68000180817cb700011080520a664f100000c80720800337011fe885641d8500005a110c7c001a32a728001808023a7000f3880a00451980074029840007e1337740016080a577001d5880506494c800240f7370005403abf8002e082b049000204801409cf8c000a08000b30aa67080368dc384002608038650007a8801208163d9000ee4800c083677f00080c803c0a21fc01120364e0003602fd540020019d0c001e03e9180048,
  0x8034450019dc809a08003130d873880080806e3b002a28806408000c50252c0801409de78d000008800608001910252f48004213c9c01e8068d1c002201dcd000360800a995edff480b6052b98003c0bda60001c0817acd0003d880680850c57000088801c08011fb0970e08090080068501a1c08078080008902e23080180800653005a60800c25f5a80044080115f006a00800c08005ad077b2881540800373043bc084a0080546b001a00821c01b08801080802da1000538800a090def30000548036080106900b238801208017b300fbf4805c0f75a4002a34011800420801a4d1d8634807077070c00140802e3f00325c8010080095904146c80060c13b000260801a8900479c80100ad49c002a080008308001f70d0e310014080928d000fc88076374f04000208027ef031d08809a081089500053480180803e5703855c80200d06c4007c1856ac00f6711c9004bc0623e8031e0803c29000fb48032,
  0x80284900059080160807a110002ac801208003d7015de08030080089b0074408032080624b01eb2c806492c7b4003e138b38000c0865eab000100803c0804c0f0003c8803601fba400b808007790f7e24801a123d280010080007f08000b5127c990030186a0800141aa5b0005a080ea1900013c806c080963d0003ac8190080042d00362483d20800419010380825e5e8f0c006e080064701064880720800f430338e480100800b294884b4801a0801fb50086b080deaaecac00700640440018038ba400740bf00c0006aef1f000340800eb96e45b8803809f539d00000880283067f8003c34bb70002aa36d1c0068080a379002024803a081855f0006a8800607ab74002c8c4cdc0042368ef0012408010bb00bb08813aabf5440298080904f0129cc83a408008f90e755480460980d0001201ea5c000e9a5230000608047710276ec80c402b71c0038,
  0x8004c7016008801e073974001808e64cb000054800e080006d02b81080ac0801709003c7880800802f5700a6288066d86724004008002810d0cbc802c02f30c000604095800245765200052080090500c444803889da540108159e6c003a22ef48005c080023900ee9081c8080085d00acc084c625a72400780ff0b4003008007cf00ba6c802008008330047a4801c080010d0cd77c800207eba8008a199bd400040602f4003808082c7004dd480062a407000880848df30003c0803602253c0018080021d01635c80740803c43063134809a08011c3007278809c0d9bf00008080024b080045d009141003a08001f3080023306bdb5001e5cde1000ae080f1af0036e4804a033e6000223197ac003e08286490003a080406b2320002aac029c001808001c9080020b06861d0036080c01300015084f808020c3001680800e0b1bb40010057774000208101bd0010c08168,
  0x802f11000bf4801e02742000020934a8f00001c802eb9a600008c240d2800520800bc3004ac4803c0801bf700e1b4802a08086d1004818802606d04c00940801517020e448018080019900d4c4800c08008332cbc7480b417dccc00961d8a8800243d5360003c0800653292db88084022b6000020803f9100394c801c082745d000114808a080002f05cfd0816a052b8c011e17cd00019e180000d918b94800208003f1004840806a0800a6f14d69c806208001cf00a3188006439bf400360c709000460802fcf06bafc80020800a8515de2080d609906e700000c80180426fc00de0834c4500034880b4080044305ece0801e080729b007134806c0d926c020a217de800200804109006808805a043e14008809331f500000c81b20801f9900c5f08190620af000842c07a801341000017ad5900806ca37668008a08011810012ec8082082899d0000908006080144d0d809c8006,
  0x800191b8192c800a080010700e2b0800c0812889002f58800808045410067d8800a55e744004805a4740002231f20001c087965700007880b408000bf018600801208013df00c75c800e084e0c1000040807614ec2c003c08008690026ac806208179e10000f880520d3f2c00260bd608001608006490209f4804408001f3033ae480c420fb8c001e0965f41000030808c07ce58003a040f8c005c3873d40022161658001a17ccec0030050d64004872245c0006025b98008e08000ad08002690229a500260854c6100005081b6080028706985480fc0805c89000cbc835a08072fd000638821608165950002748006080020b108dc080be021c0c004a91ca500028080060d072ae0813208d99c000e0330200010080ee0f00054080ae0800fd102dfcc803208008211c540080420c6634000408003471336ec80120805da30002d0801e6226a4000c18a2240030,
  0x8568c002a08000c50305e8c0ea7e20f4004a08000a3072130805e01a2bc0008081dc0b0006048004080050b00dd1c801a0974ab1000028800c0834dbd000070808433bee800180848b33000058805e1b765c000c02a90c0038080187f04b2e480ee02f59801ee080085f00476c80280805e4500e43c80300800bf500201c80b408009c701002c807808a9c2100003c81e2080243d01057083120802fb3000afc800651ae20002221b69400b60800c0b204b30801834d6c00082080ac7f0005ac803206d14800b20800a81003bdc802a080015d0827a0805a8f3b5c006008003df00e8bc8008081a23100031c806a080078d13e0d8801e10f224001a0800257bb6c2880040808f3f00789080080800acf07da40803008000a3071b6080820800755756444809002199c000603bd3000180800cb300d6808012080071f03414c80b60a0b1000f6042a540094080116900162c85d8d2aa6c0054,
  0x1f515c000e263348002408029a100f6b080dc682ae800180592f80078080098f00b028807804aef800060809efb000504803c05879400923f2320024c080d1c3000598830c0825100052024edc002a032598004e1a75340026bd66d00090080241907dc9080c00802acd00bad0802208013eb00149480060d056000120806929019d04801208024dd00fbb8800c2f1240000c08039910003d880c80d6dd8002e08062db0090248002080669b024b388016080611b009cfc804e080115f00b67081640450f8015608003f50930bc801e08000490580c0800c0809c2f00a468802a080025908004ff010b65010c2157840012137658005422a0d0000650571c000e1a0638006a0695dc007a0808b13000700812c22dc1800a808000df080032b0100b9007663aecc04468cd9e000101bfcc0007a07c04c008e0218d00042,
  0x800c91112d78800a1787c4001e080035505c92880420a5fb4001208000d30800815015a8100062bd7cc007e0ef71802ba0b0e04004c62a51c000608001015397608048080062b02d8d0800205ee4c014a0804e4f0016188036023084002e084a1dd00003080e408024f7078198821008407a5000078802c080101f02a4308040080077900ae30800c2f42e800261941f40018080023357f73c802e564fc0000e0824a490005e4803408000f108298c801a060dd8003608015c10022f480cc187ccc00360801a6b0048b882683994980038b711d800b80808c8900058880140981400054080079d067448806a08018e50646ec80e0080023b01a08c817a19361000181431a0001008006f703ad40804801cfb00114c2ffe8002a280000539e3dc805c080074b002e3c801c08001750adfac8066080011514392880b60807267005dbc807e08004c77e7d908106b44f140048,
  0x8003f514205c82a806560c0010022f14001e080064701eed080200e4070000c3949b8004e201ee4003c08002416f8024802a34e970002e05613c00360813e65000198800c080184909fb7081a0080251902c830817a23d16c02ee0800dab0020c080420800a7f006e5c80220805bc90035888032cc92d400181a621c0058080037700d6ec803011123400a20800b2d8432d0801208008e90035dc802a04b8e8003eb4650c001008017c9001b0c80aa081f9b5000b98815a442914003c084a95100024c807201a988000230e7ec00840800f171c544c803a0cb598008007fbc801080f5f4801c208017ff001a2481021800011201e8080d60803f370035c480500802395092444807e2fb13802520808cf3002e1c801c0802d7101cbe4802a0491280012080325901716c80240802cb300138c80060800061033f3080121bfc0c00384a54ec0042,
  0x80397d0008d0800608055b70007a48042080038f45ff608098080a1ad005dd080c0080224f0047b0810004dfd005940833043000798805c080005908009350306b100308b9130000a3cfd14007e5c0520000626415c002a16dc40000288442c000a0aca8800ae080135d02b53c800e265150002409c9b6d000008821609399400121bce4800640804423000a5080480ae0c00044087769900002880b2081040b0000fc800c080099b00981c804a080058f189398805e02955c033008060d9004fd4818c01b0e4004a08030d1002720804e0bd7dd90000048034080033d00858c800612f390004a080a56d000194801c0801ebb000c548038082920f00011c8078067d5c011412e4ac006c0804a8702c86480120800065056680800408022b702c50881160f8014001e5903f00042080052f01a924801e0577d0002e08007d30053f4800602bea8004a080983b0005e4801c,
  0x838c0300026082b2081d83900092c80880807eb90005f4824808191d70000ac82462c11f0006a22725c0012080079f0047e8801e166b540018329e14004408a5ab100008c800a080291101f590800808004a9003bc0800c029b580004080025f214e60801808f85001da06939c0048039bdc001e3159f0001a2a897400960800bf52332f08040084750000e082f54300007c802404587400a60800757015ea08186081f4ad0016bc8014372cc4005ea59b700006080004f0f14dc800c080112d0074348024ad0e8c008608054910041388034080160f3182d082162c8e0c01c47fb73c0378536bfc001e0802cff08b7b08052031e84005a080111507d898802c080016f3247008012080e6e9000e4480100803a13003e7c809808006f7002c748046080341907e9008014046078003a0815d1b0006248036080490d01fd28800808000c12c5498800403a9200018,
  0x800397011100800c3e42b80038091905d0000288022080095f033ef4806208008f50033b080a80800805501c20802802eef0000e08098b9008af480100800ec302a1d48030060c3c004808092d7000474801e4e400800300801391221178815801a908001c08001d30ed1208102080928300d4648066083e8b50000f0804abcc96c00061af810003408f030b00001880264e238400301d1f4c00160801ff313281082f60800347007e8c817ea11be8030e366d0400dc08000df06a434802408042e3024abc80140c56575000004807e185b480036081fa3900028c805e080a60d008a60803c031a58002008053450344488030080303709c3c8801c08009eb004dd0804a02460400b2048d9800f808003f5007cd8801c0805c390043b0803c08002415db4a8801a08d6075000034804c01cee4009e08000b5aa3f50816c08023a700a218802a02c3c4000625fe18006822307800e4,
  0x2d31c000a458190001808000ef5298c0801e0805189005cac82b21d7660002001a1a00040080024b0080a0800e022bf4001e75fe7800660805f5700559c809003940c006a01a4d801262be57c0056081cc510006b080be0800071076e24806208b0b750000708058080062f003a2080320800e6b11b034805a080100300273880be1f089c020c0802e1f008a8c80becb3f58001a080351d0008fc8048318ee401fc08000d301b24c802c0311cc002801dcdc007e080003b059e98802c080002b08000f106250140360e81cc00ac028bcc012c0865c7700003c804808000e50104348044032f3c021406855c008a45e610004a089b5f700001c801e080113944ddc080280800bdd3d19108030933e70000608001d300c9b4802c0828f4002a3a67c8032e0800301080046300c9e500200d3414006632ac1001600800a6700f2108194080298f036fe88004,
  0x1c77e400f212fde8002e2aa3bc0006080065b0042008032080fc4f000f34803c2eff6c005a08012b300313080721e088c005a126db8015a04107c004204ede0001217a63c003e0804577014f00807c78832800da3d2c7c011a08001c1101f60813605fb8c001208ded000b40805ced003d9881b86ae538019c0800065080013986bf8100120801da5019ee4805a08075970013c880147c3880007e,
]

theorem S0 : RSFrame.seg 52065129000000 52065129997354 0x410400000110500114000114100000414410014410104104000000110004114104104044554455000155554114505515515115555551555515555545105545155545155555155111555144545555515545555455155515545544045155555555545555155555145155555515555545555555555515145555555555145555545555545515554515555555555555555554555555555154555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555155555555515555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065128991808 0x0 D0 7620 = true := by decide +kernel

theorem F : RSFrame.finOK 52065129000000 52065130000000 52065129997354 0x410400000110500114000114100000414410014410104104000000110004114104104044554455000155554114505515515115555551555515555545105545155545155555155111555144545555515545555455155515545544045155555555545555155555145155555515555545555555555515145555555555145555545555545515554515555555555555555554555555555154555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555155555555515555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065129 * 1000000 ≤ n → n < 52065130 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065129000000 52065128991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065129 <= b) (hhi : b < 52065130) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065129 52065130 RSData.cov b hb hlo hhi
