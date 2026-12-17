-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065437
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:07:47.599787+00:00
-- url     : https://prove2.me/submissions/329e0962-099a-4b71-9133-aecc2802bab8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065437. Every even n in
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
  0xd9ab98002a080019104b78c80022801b0003c08058ff01521880244ad17000180800067083a20c00a080e3390003248012ab48a8001a080883d003454805a080119b3319c08024789758000405f610010a0807eb900079c80580829f6500081c80ce06025000100800061080011b7312b100086281600006086336d0000d4807c080003d0fabb4811608006a12e0c7080f408002d7c7d53881e6080139f19530c826c0a9984027002c74400b8080ab4d00018c800e02ff38001008016f70033a880c276189c002e78cbb8002a01c7dc008a08009890034508048080103f2414408008080157d002a70803c088839d00006880400802063002988801a060e5c002e2b5738003008000f109dd58801a080860900a13c8024081231f0012bc801e08094010008508054452ea80054080009708001070b344100100f28e00060d55a60005a08006a10028448014182aec001008001c100b2d49636,
  0x1d9cfc002802967c0044080062b003a34801c08002410e70848066380bf8004824f6180008080480b00ed08810c080092300a6b0819239e784007208021c7001a28805a02b68c00060f052800540ed060002c080a805000568801e25252c000a080043f7af83880140da33000360802c23003b2c806c0243c400b202635800c207f99404de02191800ce080d0ab0008a4801e01fc3000940802239007668807a08007edd3977480182dec8c002e24bce8004a061f0c00180568dc00342463fc006e677020004c2633880026afcdec0048129c4c000a08034bb0009d88036093a3fb0000248024080020b040fec80680800a630b47cc807e0800bdd23b1f8801c601b6000601c026001ca0a5a54019c080d8d7000264803c08026b303617482ea03b3080256080269f04bf2480fc019cbc001e,
  0x3ea6cc00083dadac00ba048688001e08000a308000b3369f1d0010c833c4001a08004bd005d98805e0805dad001fd48012126f480062080570b01483480b809dab4500000c807e71bd58005414ca600032553c6c000608002bd00d070800a080c6350022ec809e65956001ce10000258bfccc81d80800aab00b21480a208016bd00531080180a12e00140061720007e080253d005ddc83f60802dd300cc688010080538100c7088024083bff90000f0800808005c900d3c08004080062b9fc0788024c22230001488eb38004207eefc000434fe6c005c086f0bb000104804002220c00a813197c00320800a3d0900508034080065b3d23d8805a080008b061884811c32d06400de10144000f408005ad0034c880ba08001df18798c83e60ad02d1000008809608005cf0fb8ac80047be2bc009c0a3a88700000c800c0765fc001807e1a4004a080240b0006708036,
  0x1acf30009408005771b8028800808263b900006880780801c3d11cd38808208011d7003b7c800c080033545e3f480022040f8004e4261ac00300801ea1015eccc04c07aa2400240802d43009f9c80d40bda0c0066080269f0019e88090080b7a900018881aa0805815005abc82d686b3e803f608065fb000aac80760350a0001e0800e21278784804208011ef0b2fe0801e70389c000c0fdc8c0096266a600002089bc6b00005c801201a158000a021b4c00360800bcf02b0c8803c0ff48000262de32c007608328bd00070880209fae580034040fe0001a2928a4003aaddd08007e0803ee7000eac806e1515e0010808009eb040990807c080033b00955880380eae380100080c5a10081488536080e08f00011c8136082008d000810801808001cd15e160800c08000670c5298804408018b3003d0080460278dc00242c7444000c55512c0054,
  0x8055850002b8801802cce8012c0420c000c00801d09023c4080360801ec70f701482f49b60dc040208068b10048a880081f46f8002a08061c900076c800a0df4d0004e08117d10006e48014089d26b00004480ea08002953694b8802a080260b00064c80d020a45c005008428170000748010140ff40038032b9c000608003b9013df8808408112e5005120803008002090995c08018080582b0003d080240801f1b000b1880ae98dbd4001e01d570001202c294001e080fc01000a90801608025d900270c8042080047f0800607006ae1002c0febb8001e08020ef033e4480061e6680007c08009d91747c88050076858001208005db009fdc800c04d14400423753e8016c028fb004e6080348b00afa4809003f0b400ce0837fc900008880be03f2f400560804a000188e4d70000c5322f800dc0800a8100a3208044ca2008004c0f19800008,
  0x80a5e30005e880188e13280014081e6110004a0801e37408c003a3d851000ae080108700bdb4804a0800161079700802e88e72c00081bf334000c0801337046ae4801245c17800280800a570483a88044080ca09002f8080c60810d11002dd480460800e71043638801408008a5148cc0803440cc980036080018d08002b304f23d00140800f95203164804e0800a85031f188366b12cb404800801ddb02995c80240801297002044803401b12c0062080598900188880660800949340e5c801056eddc005408af6c004e08011ab0029b8803c1953c000123eeecc0038047bc4007208016130173d8800a0ad88c0024080539f005c048030080411500710480440808fef0006048028080189d005e74800c13ded400480801639253464801208271f30000d880260801a35009b148040133ac400180800dc90028a48036100007f060780801e0800199069fe4803204b1a0002e02b404001e,
  0x8043b500421880c0c6949800122b3e3c004a01e490026a11834c008e080083319eea0802c259fa800280800805001ed88060084aee1000048805a08000a702894482060ad6f8001009fe58006605f58c008c0827a570001f48022080607300051081580800239007a0080700295e0004a1a248c005858edbc004208164f50001f88014080080f002ff08052080185512fa5c80960cc420052a080aa6b000254801201d2b8004018c3a8002402b3e00084080236b07c36880263bbe74008a080f7ff0047a8805a024c94000c0824a5b000334801608000654737c08012081c8830004ec80120805cc3005fe8802406147000240800b510433c8800e5ac68c00fa0579d800541fa43000e008122d1003ad081320802b3f04e26c823272ec28000ebed83c000a5f92f800808cf3d800943a0890011a05eddc0312,
  0x80178d035b5c801227f0d8000e03e0fc000a08006a100574880ec48b2f0002a08010f32d14bc80de0822a87000d0080580bbc5000200314b0001005d75002d8085b30d0000408016d2e0c4004803857401340803ebf0012d482080800a1335ba4c81440b06f40068080876b001c4c805408079c9000964801006c81c0018193cbc00300641f4004408001a51ac74c8160080059f3ce664803208021d701d83080040800bf500e65880180830937000198807a3519d4003607acf800420801fe7009cf4801208006cd08d550805a18d78400cc0bbd51500000480c41bc6fc019e08234c100036080120246e4014073cb5c0012080040f067888800a7778dc000615a81800084e8758002e096ad3d00000c8042202de8004408056b1002500801e29de6c001c4c244401e2cc30980030081ad17001d38812c3799700064,
  0x7930000c6080002b353d4c801208008ef0044f084da029be40028081c4a700083480aa08080e100ae88800c08004190069e08046842e8c00149e303c0042080025100dbb88040036d980006098bddf000024804a080653901215880e808266230005e88038d1fee8001c264b10000602e65c001208040a3000a20802a0c1224000802627c00340800295080033502a78d006208000c7013fd080ca11bbb4002623a61000b40804dd700176880a8080f21d003368808206e9c400323aa75000226e234400303d4814001e46b93000661fdd54004a0803ee1001330809602d4cc01246b466c00bc40765c01ba080018d08003f100e5b10048080084101302080c80920947000010810658fa4c024c080640300170480b6080169f02758080120806d2500065c801645897000422ce2b4002c08000c7022cb4803a21e8e000ce080039706302c8004,
  0x56ca400660346000042081a85d0002e480361189900184080a7b1000738803e08003730fc5ec816803ed2c010e20356000cc0803e2302f2788018136c18001c08005fb09f7e0801e08003e5008bec8036046788017a082751d00041480500802c0900427480340808baf00c0b4803804e55c00040803d9d0295bc8038081eb5f0008d4800c0850abf0000d480104e7404000e79dcc0009408000839ee5a8833607a87403a20803eff05158881e662a75c00744eaf94002443574c0012080472f0003b8800a0a2f95500000c802008de140034022e3c00260800b4723b540802a7d2784004c0858e2f00006c8074b1ce74002e2665b000680800c910235c0802808000b50d93b08038080040f426800805a080286101e1f480c0044c74009408004551364c4805c08015490bc83c804c080011506536480f2b9389000dc04b528002a0f564c0032,
  0x151d44005408011e7000f74807e0803f590008908018046d0000124104ec002a09dd8a1000008800c08029a702c750804c081663f0008e88008c0e738011a080547100260c8018085410700002c802404072c00160482d0004e7213d400b6080399500a86880060800d3f007f6480780369bc0028081ec070009cc803e08ac6130000a08040080848b003360801808006f100345081641714b800be6f85bc013e080008b1e8a3082100882ed10000f082be08001fd17b35c807445c3a4002815be5c002c082bebb00007c805203342000360800bcb0014ac80b4ba8dcc000e05c8d000e2083648d000054803e026cf00018085e1d5000080803c08016d3000e18804c05bb3000200801229039d90803407c5a800902f8548000e0396c4004e08000c7019ff080ac080091d13ae088050697d180012080026b01b4f4801e4b1568004e1270fc0018,
  0x1d5a000b408df1e1000038810608017b3001f1486c03f0f54001a876ad800540800679004bb080480801b7f0344c080640836f85000588801e0800257080028100606d0044743d2c001c084f1e300003c801e0800443006cc08066080a0c9000c848012080009d02d870801208006bbd7ea7c80500891ec100001c801e0801b31000bb080cc0801b47021d58801e0801f9700c4dc8010080195b061c2c80981a6fbc003c080169702e75c803406a8fc008c08005f308006f70046e50228080312d0015dc814e0803925003ee88194080008b02e8a080600802b31005b608048034a30006608015410032fc80100800c110078cc8036626f2800800804c4b01ffb8808a41ee1400465aa818000c561e400018080018d08003d702b1d1002408058b5001f68819a080031d080042d012a350012082eff30000708034080136d018498800208001f718ac1c802e2eb948003693a11c006090a20c00ba04fc38057688227c01141c089c0050,
  0x80006d0b4870801408045ad00363880ac090715f00003080080604000034080022302b15880268a7e4c00161975e00048085152d000030812614640c007208001fd104160802608002bd00b84c800a0805c09004b0080325328ac004e06b6000004080051700592880260805fcf010324805408111eb00020c83e208027af001440800208134b7001324839008000e901134480600d7a04002a0806fcd0067e880281de9f8005c0847f7d000400800649e3ac007e1c6dd8001c08000b305fac080141b74f800280800b1100bf88809c0d4e5000500513d0002e2f7a2c00060813fcd000168807a02431400300800617010964803a0801feb00d740800208011fb00779c805e08030cb01758080140801e2f03eae8806006ba08000c080884300d580800a083334002a03be3800060e3904002a3e12b8000208121d5000164804208000e9080010f01f09100040559080044,
  0x2a77a4003408013ed235e5480140811a7900059c800c080489b011564805e08005cb08d060800208120d30002bc8052080121f014328803008003df0e1e8880320802e25002f6c804e0806c9b0003588460080396b006e888408209658001808f5c80056080009d4c8484802802691c005408012b308fed480540800aed0775d4801a4f8448001808005bf006f88805205669400080800cc755d684801086e194003610f398001e080188f00d4f48006080095f004aa08008080032b0e491080340802a13020ad880861ef7f4006a0805d5b02c1d880140800a13052fa08030979ac00168c3515000760d3fa4011005f63c006c08001670585ac802a34f348000c08567cb00022084bab8a8ec0038080006502eacc80160810279000210801208007b516ce8480500806c5f00058c805203bc580026080c6a9000f8c800c084168900045480d20da32001320801e1309e61480040800199014cdc8012,
  0x2844800c66e8e1c001608074b10002a08012047b44003e08000fb080010d018581007008070c3000660801e1a86a4017a08004e121e130800c081fcff001398800e1a3c0c009008005bf48822480c408001df669cb4823c1ebd7401ba19402800744c5140009006bae001320d25fc009c160e4400828a06000030086bf9f00006080bc06de98003a080364d00cdec8056091238004e056894003a5c6fe8002a03e40c0020080637d001364802ebc96e8002a0811791001794803208137f50008f0801ec3287c012a067d4000f209706e900001c81d8080027701551c80f0080246700306c80e40800355006b6480b60801a690035c8817a705f5c01200803e8100413c806601f988000c565d000058951330003256cc44012a01baf800020803235000694804608013eb0da1788024080035907e240802459c2f8001a,
  0x5a8e8000808613250001888052080101f0016bc80aa080a9bb00023080040801b41007ed8801a01df74000a08a2a0003c080cee3000d9880c20bb3ac0090080050b1367fc805a08065e30051b080dc84d308041008002690927c882a02f9608005a13fb14001c36381c002a0808ad1003b88803c06ea00003e01ac2c003a080247d000690800e081127f00151c801c02f25c00424f9668002c08030d10379a0801c021b8800020800b8d068d7c80342bc38c004270ec480078024b5800fe07ccc4021c080b8c10002a4811e01f9c80026020c0c0046166c8000140cbe4801060be9ec002a4d66280042080011931cd94807e10000290ad988805a0802af100e8148044293e4c0136080d103003810800c0e6f580060080074f02f6e8800c08003d7004260807a393f2c00220800eb71f057880480813e650003488020,
  0x80035b7b3540802a084f1ab00006c80a208032770005e8804a57cd3c001805822c00dc231f0c00c0d999d4011c080296f000574808208002570074d080aa0802b9907c61c828605211000da08025cf0041ec806027715c009ab70588003808043bd011338804c268da00044088aeef0000388088091df43000018819208043f10006cc80c80f99ac00301aa164000a7489e001560803275001a04802c0801f9d000aac8082080201d000be8800608176cb00021c80020f1ee8000c08286b10003b080ba30f9bc003c080060d058624801208002e3cad1a0812c6f02c8006a080018500a464801217469003e408256b7000198822208012af005a54804408095b700106c804e01b62001660801c8d006ccc8036242508000808996800120809deb00173c803c083e449000044800608048f70005908010080017b0190508012080085d235f2c806e0800c25009b3080700800223006810803c,
  0x8006530033c0803264408c0010080269b01a1fc803c0803bf501fe54811a0802dc70031b080720832d4f00057c806008004a90074f4805402f22c0032080b4c10038208040080024b19ce6080b6133684000c0810b950003bc801004cee402a008b94fd00003c803e080097190220080a86c28700442080048102277c81520800a318e86888024db1e400012088471900011c800a10e6780044080071f06658080460800e8f008fac8084080666100f63c802a075108000e08005e706b1c4803408058c1000924803c0237e4002a08184510001088014080091d002b60800a57a614001408018770013048016af9ed8037ac32d9400be0800cb92468b880065c100c0032085dd1500011880ca47f33401e20807969009f808004028d5800025e6fdc002876baec00a816638c0032192a90009664901c00048972c4003e080092b0122c080043c847800fc,
  0x2ee200004080069d030ee8800c0820bc90008408056080034702a6ac800c08012af001924800c08002e70c91ac80be0800409ac3008804e0800281007e9c8030080275f000bf480325825c8001608000610846cc8038029684056419480c02400a934c016611242800020804a390006ec80463a837800120800a990750548008031c7c0004080010108001a30dcd95002c0801ab9011a6480189e0e34002e08005ad0068b8803c03ced0005a0b9874001e080007f080010735dfc1002c46ccb80028080d16b00574880c81f314800528f490c0012080a1b70006c080080801e89002530803a08007570c627c804208005fb004ab880b412819001220806193012fdc80f6082d68900046080842206a800be08000970af47c83480800e9b00212481b808125d100019c800c080061700271480060fe0d8001208009a3253e8c806626d068005e080044908005990051b500724a8398002a0802b55000744802a,
  0x3b97c001408035e70008e4807208012fd0021588006080100f0dfa14803c08006110372ec802a0800eb93197508124080003b052128814608003fd0097c4846002e56c008cae005c0010080002b080030129accd0026b69368000a030384005c43ab040006080181d000e608030080f65b000440804287d934002208011c31b6c188032288bcc0042381cd00010081b0370000f0804a080038b150dcc801812fe9c009a08345f7000468809825d1c80004080026b8e23c08006104d3c000608004fd05df488008100d4800360800a75a6c5a480101bea0c00360cf660003e04507c0010080e68d000ce480c202bd80027a080035b08004ff0097ed0140080017b55491481ce0804219000d7083e208fdb4000e24c8b000400800a31010050802008039830081d0800a080007141e9bc804a059648006408e5d750000608006084efef00018c8030080266902ac54803205b97000d8,
  0x8000250b5090801249c4b40082200000b1d1e5880562ff71c04ae0802629007560818c08002770059e8800c3f97b0004a080033b0057a4801201fd98007e080013900d2ac805404a2c40042081be8f001870803624b254003a0800aab1153508026080451300d01c802208000950e7420803008032cb0012c08002080034708006d900846500d00221dc003c01c67400aa022010000cb15488003a08031d500e5ec803c083af9900003c804e080da8d0001508050080280700c59080181f71a000120805bfd0073b480d65213d000e08fb090005e48d3a400140801b3b00684480f002dfa4004e9da0300208080004f08001019cd56101c208021af0ad21481f8081558900020480080823fbf000e5c80060bf7b0002e080f7870058bc802408001250800151018ead002620b0a0001e0806ee301702480400800d210211d48008040c54008a41d6800006080047f0205dc801e08023c5000fe88022,
  0x1dfec03b808003a104f4f4809c3287f400180804d51003774807e0800dc9005b38801e4c6374002c08001e72b188480c0157de40018ba3db40070080108700d32c804813d9dc0038026dac002a01b8f0000408012c1010fc88026024e74001e0229000012019ba4002a037be8001c08016eb21903080786828600020080157f000b208010d92f00001a08005ab0036d484560801fb5009aa084240224580042a2060c001e0802417002418803e080188f006c44801c08000c5080032b06363d002a0801639063630803e35a88c0072080035f00c550804808281570000a0808e0e00dc001408b2195000044802e422880000c080033757fbe8802a08098b90032ac804408b099900001480400dd1cc00502ec52c008a080802300c60880125e69c400340808f6501142481860800185080050b00ffc10062081504300017c8054afc1140004044064003e,
  0x6fa244005e080079f00259883cc15e6400026081641700028c8010209fc400301a18c4001a08000ad08000c7084141004808002590324b0801c080002b13ca8880540827deb0007508008080043f02044080460802d9d00954c807a08004a90446c0803401aaa8001a1042940046020b980002084167b000394800a0a4400007808038c5024a5080261deebc0054080b8a500268c804008003470a4154861ea5fea002d608004070236f480860805a3b001648807c08011fb073e30802c04e9c8003a0dadcc00300801b4f00180c805a0bd2d0005445d4280008ba7fe8001e0804b3b00e5248028582f3c000c09da7c0014068f5400241e6b8c000a03ef1000060802cad00312c801409349400603ab95c002a019dd80024080d483007e2080041a5c3800560800d210020d4807208020ed01af48808e03683400e608000e5027b608402,
  0x80dfab000268807c080199701df70819e7f1c4c032a08081df0009c080a208012370137ac8206080015b00ea5080069f6b5c00060800c1100d89880240802fb300efb0800a59a024000e08001b7008420804c08376ed0000788008080715f0181a8806601bb5c00460804adb0050a0801e081ad7700012c8032080164f002bc080482ff8d0002a082b66100010c804008391ff00060c8084bf949c009e081556f001e98802e37acdc007420885c003605d2a801480800c95001d588092080772d00fb14818001b2cc00dc08005cb00374480b623ab50032e080116f025eb4800e08020b1000ab8800a0cb1e4004e35fb380018cc9fd8004208000efc9d5248002077750000608002810210f4802a030bb00064080360702cad88050080698300d40880d6081d401000084813a035678017e0800829008fac8188080c6c01d204f27800060802b1301050c8044082880d00023c8138,
  0x8042890092c080100800ce508b7a08086064814002208971f500003080de080188f020dcc814030d8f401c008000ad080024b0e576501520804193029770814a08000a7031934801e17d4a00066447b6c0034223f8c000808621050001248058080010d080013701bf6d00860876ae700002081a2080116911e71c80c6224f700002080151100f0c48006080042700e1408046027b04000c23baf4002020e58c000a081002d0003d880484c12f8005a0800fef002fc48132335d60038408001b104b16882342ee990000808005110072208010080d74d000480805c08005bf025648800c08b8b00046619a940060022e6c0032082ad8b000100804006ca80002049ff4000600808a2300c08080300ae260000c3d4528004808378ef000058802a0812e41003ca4804e0801f99001d188012090a9c01e42233ec002ca837e4006408001cd0800641009f6d00021ab5f80018,
  0x80177b2b3dc480020cb7b8000c4613500012080074f025c0c800608fed7d0000208006071b84001c083c8b70000e4800cb4ad94001208022e1008220801208002cf008304803e2018c00028092eb0005a04065c009e0800061974000811808160b10000f08246080517100125483c25c7140022c080098f643098806c0800095098af0800e8023b4002a080125f01e1a0804e05081c007e02246800060804f81005e3c801c08029bf0084cc802602c498000a080387100416480120800b1b546fc08032970ad40048080040700490c800408027c501dc9480260b43bfd000008800c080036d067ae080820807e550002f4803608000b52bd0d0805c080f805002788803c50ec4000780800d8b02e270800c08001c1008e78807e080115f00ac3c810608001c94f371081ce069a7401ec0861a9f00024c8060022e84002a085528b00031880141c27000048786070001204a8fc0006,
  0x805c7d0158d08008902e600048080303b00a9d080720825ae3000214802e87ddd0004e02d59400080bae8c000a080637f01ee108018197520003008107fb0042c0874cac9a180298080001f08000bf2556a900440b8df00052061aac002408016d9039abc8026094cb8000a3ff1a4002c0a465c001eb2b2f000880800287334200806609a0ec00089ca084000a1b7890002009eed0001c08037a90269e88054a93dd000020802b9706d12c801208000fb0405088024438580000a14aaa4001a0801a11005fa8800a02ca54008a080033b5757f0801a0b09a4007808054b300650c8016024540002c0851d130000388072046174007e1aa57802d6080637101372c817a0cd418042401d22001c246d4cc002445e7e4000608003c7314c2880084c3778000408045130039908080080003b3232f08082,
  0x75864c003c08006a30038dc802c9d5a6401f00553bc017c0340cc03fc1439fc014a080051b77e10880240800f43428710801ea4edb4004664ace800300643c8003e080cd930084d481c81832ec0022080010701ec18801408014a1073970801008003d1085890801802b8c00012adc994003c080006d0e8e6c80328c25400046080096b02868c800c09f4bc004a08024050151b8800a6ed60c001a100000b08000679ae8c1000405a978001408008f5001cd0808808002a106918080ec3b05880076080020b0d5204805603a4b0003a0807a65000ccc804808032ed000804815c0839e2100039c814603c6e807020cac6ef000004804208001010d43c0801608000e5456474803c08007554169dc800e14d280000a084187300011480260717e000821fe48c0006a68a5000244897c800ae0801df900258c801a0802da1033db880360924ec002e,
  0x393b400cc0809199001e6c800608010f1038568805a0818c710000b480180a7424001a217780000a0229d400080803259000bec801e081efcb0004a080a21007fc00400818a7b0024fc802608017d5002450800a080162507a07c801e083820f0000c0804e1b4e3c003c02eb6c0176080325d000a4080760d728c000c080a29100795c8056087102700019080b808002770f7920803c47eba800180212e800b406f6f000540801b550011e8801e08221110010bc801a080336703d9188006262a7400ae0800ffd004f70830602a4b4011e080143b0141d8820c08009c7001fd0802e08001a500bcdc80f601e04800c805fcc800d008001610156788078080051132317880f21e671c0042037be0007808006f10036b0805e08075770025d4807822a154001ab2c550001208027af000e6c800633b860002e080d537000924801e08013430018d880300800265133818801e,
  0x807039000658806608001b1014abc809c081518d0027c4801208002ef0061a0803408127a30008e88008027c58000605839c003c083619300082c800a0231f0001a0801acf000adc801e080132d11206080840eded800100820ac70000a8806607d0640048080017f0b1b04805003d5ec00a80801b2500116c81383d9f2403300c46cc003408260d500012c80120800b99002a908018040620003c080066511cf5880ba519cb4000203b510004e6f3694000608028bb000d18802814f628001a085debd0001048082036d80008009b08002f403683800780820dd1000c88801c0802c93001350802a0801fe10009cc803002a894007808682d300006c800c0da1cc00c6080033506016881c47a4f20026a085b1a500003480060ee7c0002e0806da5000ccc8018080038bd5675c8024081385f00081c801e0e9790007e08002e700551480300aadb4000c,
  0x14f31c00486f43a4000e336b7800606d41e800362847d4001e103f40001e0803a27005a2c800a089f10007a0802947000d0c80280808b09002184803c08000830af71c80a40260cc02d0080015108001bb021b6d07ba7048f80030080013901abf88030080095500fcd88002470644001605c3e8001a085e2eb000034803c08007c3020c8c80520810a75000348802a0800de7171f0c800651f918000e4d102c004e0801183007a80805238cb1400080800d015f0f3c800a31a9e800481ee598005a6e831400d4859f0c000408165c700110480023244c0002a42a5dc0070080006702c79c800e080b729006bb080364d2714008a08000671ab85080340800595aa4d688012081af170004ec8102082a28f000060804203131400c60800ae700603081ec591a08021002e0c8006c08014e7054d8081440801faf000f188108365d4801d0,
  0x8000950f0664800a3d0650009608790c002a3deff0000c080a43b0002e880240949e0f000030800285cfb40090090b14500002c80ae09ef58300001080b808004b15e05c0801a0bf8e3100000480ba08017b917ccd8805a08069470002ec803046384c036c01988c038408069a300064c81141995340012081802b0000b880240abaf00070080001d08000352a6b110044081627d000358807207b3bc002401feec002a01d9480016080d59100050480060800aa942ee50800637656c004276e4e0005008032ed000dc0801c15025800183128b800060a1db4009c080026b00824480bab7f660020008001a500ade080fa08023c900192c805647fb0006a6169c5c000c0801ae30075b480020aa3ef3000008802e03492c00140808333004b64800c4e6ddc0082ad8908000c08001af03cea0808a080002f0ab3848012080033b0903a8800803bbd80022,
  0x1ff6f80032870974003408008590494dc800812de8c00a806940c007c0803857078684800208005b3009ca08090080073702a34080e8080007f105db0823045d5d0022021909000ba080001da5d32c81c417f114001c04a6dc00145a01040048080047f029f0c808408fc2c003a08001a500f5e8805c080062f002c3080602507b0003a7a6f7c0054d572fc00060801a931900f8801808009d9049f68800c08049df005e8080625b5bfc002e0800f430274e0806e0824c4f00037c8028080100f0027b482c00801faf00443c805a0c500000f662e31c043001b3b40036364008009008002e3080035502008900500374c800340801bbf003de08036271f2c0054081d9ef00009c802a18247800265a397c00225b64e80024080416b0017a0803e080151700161c801819f79c005e08002ef00730880024e7a8c003a08000a73e0100806e,
  0x802239006648803c0808699005220801e08085d30047c4800e270bf8004e0968d4003608051a7000880804039150000180864b97000150806208002870103c48058080059904902c802c06bf0c00c408017b9002ebc809003a17c00020801655007d38800604a61400520598c8005001fb280016082223d000264801a08b4461000028807808195170004d8806608dd04003416f9440032187ca0002e08047b1000654804e086b0800ec080038f05f0b0803a1248540002082ddf90000b88280082f9ed000378836e03494c00101efb1c000e0806b8701b7408114082124d000cb880163e68a40086a33820023807e390000824b120000a08003130f1554804a0801b9d016a78801008397af000078804e080d9b5000d2c80485b1d3c002005f46400ee521070008a080141b0393248020bfc14c003a1f0ae8006e05f7f40052,
  0x8040db026f6080223a2cb40020109f3c000a080327b01a8388032080205f026f0c8034080280300063c805608029e9001d30801e08001cf049aa480420803bc300413080124bc8540088101994000208043eb006bf880360818289001da48006080061f07b3e080160c486c011005f5f400ea01a30000c00800be9022d80805a9db6ec012c81a93402c432ee1c0028080503500cc3c82ee080b14d000840803c0fbcb8001408055b70133a0800a17b314004a158408003408051230010b080620fc51400640817cad000f2480066aca28004892e0c800200334b8004808190bb0021888018080266f0286d8808e04545c000804ed0c002e6e2320006008003cb020b2080481d841000382eeb2001620801a7d002174808a0800a211023b8810c08111eb001fb082f008023c90ce090813601aa54034a020cf001060817e7f0019ec8036,
  0x8ae28000608028ed028ddc8024083f637000294802a225810003808003d108004eb00ec61002838e710002c0800509062de8802408003b300c470801e0cd2c40004043be4005c62812c011e080006d02e9c8803602a93c004e6413d0002424b5980020985058005a0808e6300f2e48078082affb0001f484c282a800002e0801cf91c2d2c84fe08d7c09000018801a0800be166309480180800b7b047c74802a0223f0003a0801381003b64800601deb00042b0d804001807986c0002080432700192880220460a40018c0fd2c000208005e73d4140807c08039e5068fb8804e08007271a6e8c800201d578005a080d4dd005e5480186f75a4000a093ac93000030807a09e3a4002208083210049c8803602679c00420578e8038403a380018c100002b29560880620b996c01606016d401bc081e15d00167480b434d97c0032,
  0x7e0d800d20802ac506b9c48006b0059800740f3380007ccc1b48009808089b30068d881600801d35067518803c465ba0000608000fb080043f02b9a500142ac694002e08238fd0002108018080048b009a208042086e2250001748006080059365c9d0800896db400016d20a8c0044080b0150045bc8028073f5c03f81a288c01f80b749c0246857b90002a0801c45001e7c8048084cd9900019c802209424ab000018800613a45400620a22080016080078d9614ac801e080002908002a50e9b51001a08040a90467448052080cd1f000198809c080bd41000c60800205eeac002245772800248859f00002081181f00113c801e0ccad0007603ca14002a08002e70092708042081cd2d00008480360d60e0000c0800f6700538880c80801f7502e708807e190d0c014806b28c0518aaa6ac00fc29a35c00b808038330077f480b00807219004454805e,
  0x803ee104cd98800a0f6ffc013e08319a500040880060800dc7012bac812c18567c00380bebbc00420b0a400018d7a11000ae02230400fa081eb0f00054082527b90b40030080149f00297c83961ad03000860dbc140042080039702950080240803c3501f7188010c044280032869494004808002ab304edc80700800af10036b4805007b2bc002e0825349000168805008000c7080060d01af1900161698b40060080300d008f4c805c12c26c001e080010703261880540800a99321aa0802e07bcb4001e0807967017b388138080016f08b3c88026080adf300049c8018124354006a08019db0c2628806c0805a110016b080c86cb2a0009008586cf0001c08378b0bfd001fe0800bfb0804bc818008000490800515076ead00300801675004924803a1824000066080004303fdec803807796c0070654474001e61a6e8000e0800455080052f0033d5001c08001f33ce1cc801e,
  0x16412000dc0806283012eb880144b2f00004216ebec0024137be4000c08fdc4500004c8064080076d00ce3480204ba8a4000a080904100030080260800d8101ecc480580801a5106b79c8014509ac4009408009e3270edc807801de14005401b1740062080037701b00880480a5db75000008800c4ba9700054080cd310045c8808208006d900296480980a7e54003608d1c2d000038802804510801d42cb1d001b0687030028e4dd7ec0002080062b004c9080540800dd5001228801c08000830efc70803c4b3e880002080586d006a8480224299f0001e0800b1bbd429c804a080062f058580802408021e9069608837e080636d004144804e03b7e000489a75f000160e021400500803a67007ff4801e0800e1700108880240801565012ac0800a1c67f40036080615700a2c080364b81fc001e080008903f348801a05632c0004080340f0168fc801a,
  0x80161502191c801e8f7c5800a20800f7f11dfac801c0808a4f0030fc801203db4800cc080421900450080240802fcf014418812808005170138388004056a60002a0801b7f0347c4800808cf5c002808001f3024c9c802a081fd210000788018080236b01b9d880240804b65018f608032080103d0229fc801e03a340001e01c9e4005a756d900058080281b00f42080362ad464006e0e1368022203100c05b60801003047658820603ae8c000a08cfb77000048801e99201c00024182c80048a41338001e080730d01720c8016080289f000e708014080446f000b488058080501d0006d880420800469066924803608003df006138801e080adff002c04802a9c8a18001a0801eef1824648022080004f060480802c721f5800403765a80020080b3e3000908802e0800049080008305c97d000208002cf00759880ac082f8f90006f0803208019a3000d3c83ac080813b0088ec818c086ed5900003c827e,
  0x8001cf0145c8802c0800161176110808808002f506f900802a93efdc000c3f3fe40068352c340018ccfdcc00960517d800426f5e1c01126a7f400066033c54000608009890c145880189adf2800120983ea700000c803e0b3ba8006a0800773015fcc811a0a68300008080020b08007ed009b01000c080084100a53880a808051f7002ff8821c0814cff000820817225c2cc00de080526d0186c0827202906c00b408253790000a480341dd42c003c051fcc00800b19ec003c08004cd08434480360800b2d002a70803c035438005a0805bc9002144801002c0dc0006080475100409880146fee900004080041900cac880540800b9954738080c83dafb000300499300040034a100014081952b001168800a08019c700213c807e08002e301321880320a3d2c006408016a900210c807208fbf80668535c58000a080118100126c8038,
  0x804fa9001384800a09d6675000018800e080013d63acb4805403bfbc004214be7000660801d1b03dcac800c0807d33001634800a020a78005003e678016614141403aa08019930060e8802208013430227c480200801e25000fd480060f9e4800720803469000f94807cbce01400fe05c090003a08125a100030c801408000c554a6dc80040b55b4003c080064901a8d4806e0a2a03500000880d008000e30800355027709001e0f5c64000c08009a90031a480ec1c14ac007c08a6f870000248012089d7cb00009080200f93100004081895f0003a8803c04a67000503d32d0011a0801f1b000e74800408013670045b480325ed090000a118df400120800bf5802308809e0805b4b0003d480527d18b800e608006bb02fa1481c208310c30000b8802a082a5ab00034c8022080019123d690824e097c5bd00001c831608b068002408016b500372080540801d690a9848803c05a480000c,
  0x8000b30588d8801a14575c00101f47e4002628bbc8002e08010730015fc807e08173750006908012a4e29c001e080021d019e30812e0faa3c02c882efb401b83878e4004c4f965c00020800f25007a0880280801cf3002c8880b608010fd0022dc82221f5c0801262fbd9c004e0802bcd003070800a0845e5d0001a480660801cf90fc750800c080074f01f6c8801e0801655000b948050083a29500055c800a05d0d800140805e2d00cfe08004080014b0174488006080025f06627c801204fc98000209b5f4006a057030003010000353a3350800e08219fb00061c805a119560014802a210048611d8c40090021ef4004808042910545dc802608001cf2f70588066080251902143c801e2b2c40002441c1e8005a080097100e7a48016105cd800200800ae71025a8803601c89400700801997002364814409a29c006c5d91740110,
  0x8009eb00db0080142b3d48000c08002a10055c0800404b6a80006080914f00027c803208b5c8000a08048cd03f2f48026752d280066080580f00047c80c4080004908007bb030b4d011c0ba52400a80489dc0118be8414042e08005b3024e80803a02079c008a041088005c045c4000480801df50d22b08118a77a8000ba0817063002c7c8002021cc8003c0800b7b00235080b8080147504fda080c20cc45f7000004800c08001df2e417c8048167bc4004ed0d2480040091beaf000018800603ff0c000e0e2490004c05d6d800980801c3301e1e8801c080002b063ab080720809c970011c4801208066290009a881880803d0d0336e884981f01f8001612eb740062c07cb8011a37428400101316340032080050900344080520802cad002ae4802008037a3001b04800a0819841000198808416eb4000240803d37001ba88008080078d019cb88280,
  0xb28a80018bd8808000608029bf0080948002091e8800340804b43034d40800653816400c0080acf90003fc80186657fc003ccdad5401b60800ac1013aa080ba4063ec017409c84c03c00805d13000bf480ae080160f05eea880560818e5900017c801c0803167057c6c8050080223113ac6c801e83e65800280800fb300a968803c080009568b020805c0f5c08000c3da710004808006a1004d008096080038b0250f480180a999c000a17faf0000e08022a30007648046274c68000c84429000680802e93002600802a08003352d0e9c8430020dfc011408147bf00072c80020800293006c20803608040a30026b48058080006b03cd8c80020c560001300a062002360842e1700038c8006080137b009128803016d7b8001007a868002ccaafb000a208000430800071d6cf05000a08011831bb59880a80803ea1001548801408002d724208080160805efd000654802a,
  0x8003b902720c801e923800004c2a2cb804624dcc6403aa0800dc70234b08004b4031800360b2d9400060812805003f3080383bf060000a08045e3002db480021b16a800240800185080052900b20100060800e4b02f44c8006080006b080042d04daf900220306e4005008017d50f5374802e080006502d078805c086fa5b0001108064095d811000018805a0801f39001e6c8098ae07c4001808016f701993c80b4d4f3ec002e0818f2f00093080120800f6b00513c80080d325c008a0ac2580018b5ca180100097218011c066c20055208054d101351480f005872c01da0870f8001802c8780034102ab000180a476000240800043103428803001a1d8003c083753100048080020803ae100c7b48012098548001c3eec20006e0d82fc00527f83600006092994000e083d080042080092b00eec4802e0367c80018,
  0x727d8001662a9e400e60e96600246067d3c005815c78c01986845c4037a08089d100068080100814f530002a08006080038f0095c48008020654002208000a3241e008012080f58d0013ec80020802029000bf8800608003a10663bc8010080239503b8ec80240d2834005a0800b3f0def3080a2080927d0023c48042146598002008184c90014c8812a4f82ac01ec2cf9ac003e6000002928ccac10c02d528006eb434940036080356500766080300a6b40001618c8340050080202d0007dc815034df3c0004077724001808001e701812c8060080a3510057cc806e08002ef34a90080e205f51400480a6c1401e6080031dbf166082d608004cf0219cc804208035a1005cd0801408029830069c88018c6b738000440bb70000e360b74004827b11c0028082d60d000b34802c082808500078480480800c310332d4800a024e28000e,
  0x6b2040034080116f001c5c802608025cd090fe080040803991007638803001fab8004e3099fc01c8080006108652c81d00803e0f00d1cc80ae29c0500076081d75f0000b48026080183b008a08804605fea4001a6bbb08001c080076d014520802a30ec04005a08000bf0acde8806c2a69000026080326300058c8030452a1c0054c0c3dc000a08c32800305dcbb8002ac100a4001a080074b1abf9081a8084a33b000060823012b500015402c9b800060840f7f00015c805c029d4c001808000c10800455026345002408008dd5655f480660e9590020e0806dc3003c9c81c44eb894009003236c0022080029304cc388056080a32b00016c8004083940300072c800c08087f7000564803c06831c001409dae03000014801209d8853000008802adc2a1c001c0803df3030c548054097f74001208011ab00186080201a1220001c1187580008,
  0x91de7d000010804e0803bc30064dc801c87333c0042a379b8002c0800ce31e4a20800404813800d2081ff0100011480b0080025705e23484665fc53801ac6c3290001c08001df583f68807a04be3c000a0801025001f50800801d42000480a8550006008053ab02b810802a0800053090c04808e0800a610301e0800808014711d1eb0801601d2bc00320801a3500650080ee080844f00783c8032082a42b000140805a0201ac0022020a180060080844700f8e8800c080358d0192f0808408010a50c0258803008075d900454882c419aa00000e0c05be7000004819003c1bc014608001bb00a208819c0805761001b00808c09f6b8004603f324007e0800de5172260801e12f18c003e08003e50800617003bd9000a0801b47089b5c8002080ab05005110801208009590c5044800433b7e4001e08312ad000228800e081a07b0009d480469b5680000211eaa401ec08010f300264483a8,
  0x770d0000c0c10c8001e296484001408022090047e4803a08243f70002a080aa08050ef0002d4806005b8a4000603af00003c0801c2b00113882c40804e91000b0080101b7aa0002018a7e00004080146b05fda8800e1287ec00047eeafc00d80800d8b0325ec80fc080024b08002870068c500aaa6c9a8023408509002161990540084082afd9000334803056680400343ae594004e153258000601cadc001e5d1710000601e1a40012033c0000540801cc901fdb8803c0805e0d00f420801a1d86f4002202d40800260a9f9c00640800049080025906956500a2080042708005fb003e7101dc0f0d8800ea0817add0002b480701fab8c0018080065300350480245235cc00140c96b1f000004806a0800f6b028410819e0fc21c00ce4b16a800580800b511908188098023bb800400809a1300e238810a0807673016ea4802a,
  0x8001afa3d71880420811da1000c6c8048080c773002fc48008d56de4002808004a91be9648012080b2a9000150803c046098002473b75000060819b230000b4806c082ae470000fc803808005e70add14802814fe2c024e4c2a10002216695c004a0459c8007008386800560801c55005794802a05814800240366b0004c08ba0b500001880684242b8004608002690154a4801e080a057000240805c0a4d0802ca08004fd0039dc81c6080016104345880e60805623006fd480100851ce900024c804a08005fb01b6c880342a0a80006e080044326023c8016738eb80014080d9b5000250801008000ef05b4d0806608004cd12a1c48048470e5c0024a53a44001808011ef013464802a0656280072080103f25305c803608007e1045798800853d608000a08000c701467c80200806e15000574809c195034003408003b9080041b005c1d00da0d490001ba0a7e2c02be,
  0x3b1b40084080057702d1bc8006080013304a820804208008ef7181048032093a18010208002830efc6c808208003350996908192080038fd86bdc800e08207f50000d0805a04bf940336080022d026b10829e11ec5c00300801bd1085a04802a646c200002083cb5100004c800a656e08001e0804445000e7c801a0333e8005464cab000d00568b0006808002b308007e10061410112080044f0800593008785019a9d35e800183934a800580800337006b5880180800db74cbe28800e03c37c00346c348c0068080086927484c80180802d9d02c55480166d30080036080019915312c807201e67801aa2c3cac0008080026b02584c805202dbd000180800059080007f04cf210048082665d000c30804808003d7aad900805c1f5b4800123c5c54001608009d90b2968803209385c00f008022bd06bdf4804e08006f10efc3880f008001df13ee6883900801d8900b308818008020fb0078588088,
  0x8037f7007c208024b1ac38000202b90c000c088ddb100002c805808009e301b2ac802a08039eb000a98803608000a708000d305348500562e2820022e022c6403a09db69c00e00800959004334803a95a390001a01b7fc0016567ed0001403801800300800251073dc8804803a31800cc0897fb70000408076082ec850004d48104080d42f005e8481d40800425b283c48004217b24003c0800251043e24803208000ef216f408010080003b1000e0800c0800139244698803c073ef000069e3bec002404530c003633e970000c080004708001f305377900c6080092b00351c802a032118000c080026915ad408080080259d0026c082c808001cf070770801208078a1004e0c800e08002d7d09b5080280800c610593a08012080045502f5d48026080010f1b5030803a080041b00defc822a038378007808009350b930880880a3308002c73e4d0002a08403bd000184807808014a100677c804c,
  0xa8240001a0801181075074800404373400b45d1584003608009230046b080620802abb00c01c80f0080c6f10037dc80300801499004e948018080135d00119c80300800a67001cac80040906c87000024807e0800071092568804e0814b8500104480de08003fb99e1c0802c0801f9d005d28801e080262902c174805e0800599330150801a080035900437c801c080030102db64803e08000e5080044505591900a6075b34006233b63800fa38372401dc08069e5003c94813c23c09400144b7f6c00120805b010012388052080055d0041dc81e2032a20031e04ad94003c08033f1005fb4804836a03c002e080002b093780801408003ad0180f8809c0800083100de08058080120d002f708044118b6800700814b7b0001c880020805957006b548088080165500dd7c80e601be680094080099b295800800c06079800200998380060acc078008208004b1c83d9c80780abf69f00000c818648be980024,
  0x4e27f0006c0804a7d004c6880e01c24780010354558000c080aa5d0025e0805008000890bfc0080240801d9f1b6a5880420800dd5002f9c80600803d73000dac80126f0eb00096080128f01521480ba02fed0005e389e44003802d69400300805e1b0012dc80b4080013345ad8c81a2080e33900025882a208037010034fc813c086829100003c804e08000c7080015106336100240801159332238802c080549d00068080880800989019e90801e444e1c004a0902d85000020808405fbb80058080ac15000dc88042c2fe8c0006080004f0314e880a8028f680188080011b033298805408012711376f0800408013d5007db8800c08107ab000a50806e08005a7002f44802a0800371038200803c031078003c08007c300c3b0804e2be094005a0801e2b000dc0800a0800b1b6f93848090080016f0159fc8032083c4bb0000f880ee3c606c014008000ad0928dc838208204290008e881b009d089100001880020bf4f910000048112,
  0x812a4f00079880380800dab333c688022080d535000da480e608040bd0004e8868a0806cf5010e5c808408002dd7bbbb480360804a890008308078080955d00e800804c0841dd7000438808a1d46b4002c743fd400281795d40006031e6000180800b47040170804e08e4f4001201f6b000060ad244006008003f502d21c803201bf8000121077ac002e0d4700004202dec400123b01a8007a080009d08007b501aa7d00524de8c0000c8184d8007208005651b4ac4800205014000160ec334005a080413f04b8a0802a01e084001e0ff6f000fe092f9c0082080015b01f9b08048080002f080006b12da41001408002a1005488803003204800160800683004f74808a0823e5700019883ae0cd17c002a09e8d5b00001881e82ea7e800dc11bd40008408020c501ad78812c08003e500486080080cc97000040802d9d017478802c07b6500040,
  0x804b0702474c81ec30a51404060800eb70050e8802608441c0076080015b206ca0800202569c00520800b2907a6588054b28cf0006e21a43c002a0808a8500a820803a0d2b1c006611a4e0000840c370000a0800c2f007644807a080a2bb00453880280a30980014080134f073730808202f88c01020800fd311ad38800c08001391d32b0806208024b500277c8154080018d01a19c811404c59c006e08037a3010580806408009592c6c28804a080c0d30032d4809608682eb000038801e080e58b003224813c0994d6500000c82ee0801aab02a22880d806691800081704c8002a08124bd000104808ac30040002408005fb053d38801e0742b4001008001190c669c806c080a6d50003cc803e08148fd00020880180800fad00206880220800923013794804808002392e7a0c801475565c003c0804cfd000f148018029fbc007e08008cb00af78802a08078dd000a84800c0800293009a34800a,
  0x42587c00a80803afd00090480780cb36c01380d766c0616080051b0b5050800c080c46f0005888062082d455000544801e08000b5036c08801c08001158f5b60800c0800e27005f58805a080f77300018c806230c730000a08016152a597c8018080149f013e24800e0801a2f00b330806499e3b800aa0a7fb4002208f1f0003805dc2000100800b3f287b808056da492c001e48c8f800162ebb040006212ee0002c0801c551a5708800c271850004e24df7c01ea0820cc300018080a808003ad1a71b0818e08a159d0000a4801808001cf0ac2d4801e1fac7800581bbef8000e05c744036c08000ef0185ec81a2111e40008c4fcdf800100bd34800065cc8bc00080822997000fa4800a02f928002c037d000016081ec47000714801212c6f00026c8b004002a0ee490001c149358000c0804a8f0006c08122,
  0x89ea410000b4804a1e6938001e4f7c6c00a60800025b8ca40800c752f2800260800e6b0cf97c81c05f81f4009c082ba6900009c848c08003cb007914801808008dd01a364802608076210012708046026994027008002a5039c54800e08000b308001250360b900360800b93004a2c800c1bf73c003a08005770058b0805a082d0fb0001ec80080801529001d9c800c0813045003e0c802eb1c25800500e480800240fbfb0004008016552720d08020084ca83000050800c028048013eb8d6fc028c0800c8901437c808c1457cc000608089db00932080182b55500042080351700c13c804808005bf165b84821a0800abd022c3880480ea1c8027e6f6c7c0004080069d0345848030080036d05b464800c080017f13a3dc80ec0801d89032e3c81420803347001e00801e0801a2d00954c802a01c770000601e39c00904dd81c00085a9f4c001852837c001008002dd005b2c802c,
  0x50abb800181977a8000e707dec001608018d9000b4081200d5780013a05785c001606f8a00050080b91b0036408030053560002a0803b890003f4800a01f5a800e408006b9367dd080e608018f503619481900801693035e14801a0826f0004608006a30da9ac800601bf78000637f80c004a0802c2f0011d8809015abe8003c022e40003c162548002a08008050235b480220800c2f181830803016da900042082570900027c803c0ba954003c0800e1741db04866208006d31bc5a880640d5bd000a808002bd005a00805408001a5080024103187900060802a2f0c4a7c800e08000ad0294b0801868ad00002a10f9dc01200800a7f02e8f48136080048187e40080180789f000024635ec003c3ffcf4001c0805675012e7c802a08002099cdf08801401fa60005807b210000c080002991bc18801a0801e710036ec8012a6b3800052,
  0x2a924001a0832d3d000280801ccabaf800a2080013902709c801208004a900ebe080b608012b50066bc809a08008f90033c080080800599004550801e1beee4002408006230322ac80ca08002c5080037700b74940b60809b51005c14820a0805d470045e884a4080091d012d708102105dc4002802727c001431c4b40004080020b0099e4801a0a08e8003a1b776400060e6d780030080250104dad8800602505c00720800da3457a28800c9f01b0000608000d30920f48066096d08001a0800bdd6ba10480e8080040708163c80140800283080033b00be3d008e082c05700015080e60ba45400d008014d500102c8008b044640006081a005000178801008026ef0f4038803c0800241010590802603d40c02580806b9f00034c829408310e100004c835208002d707cd8880180802c87001e48800208005cf00c2cc800632eb280034c1fe00006ccbec38002c02a310003c086c86b0000888010,
  0x42cf400300ad38c005808002ef013ca4808c08a813100008c80d2080035b758a288208081a869000708800208014a1000ed48024081443b00020c802408497400d0080d69d00015c800608045f702c1a8805a165cb4001e8c75b800de08004cd2414f482be0800067080007f76f801006e08019ed008dd4802803335401227f457001fc08118b5000348800e0800199048194801808009a9aebc5c801629d0600032a2dd84002810d84401e2ac0838006c2cc3b0000408020fb000d3880540801da5005a60803c0c6558002408003a947a4e080266f5ecc00060800eb7165da8803c080032b05fdd0804c16b7f8000608f6f6700003c80260785e00004037188007a2f519c00c408021e501f464826a3fb898009808011ab0039f8807206a89404d4080b0bf0008d480280801b410014dc80500b7c8c0034029a9c001208002e327a830802a0801b4f049c448084,
  0x80052f00cd70815c0800713147008802808033b908ad68805a81d314000c672f2400620817905001108801e2970ac001c08038c503f11480324d2ca000221ee244013408029d7000d8483c0080319f05961480b85b67dc00120811e4b000a2080ce06990402800801bf700089480721050600056080151f003514805e080417b00157880200856857000068803c083c0fb000100801c05e458003c08007eb010ad0802008023e30d8350801c0807e9d000888802a080e3d10000fc8012306120001403c388009679c39c005a0802b550a31a8801c080d3970010e080020800cb5003704805843022401080800cb900ac74812008023b1006dbc804e36ee8001e808000fb080013726eb5102a4048768000e080003b3663448066080022d032780801e022b64002a080c4a5000610803a080302903744c80620800e27001d1880840891f01000050802a66b93c000608007270236508004080b7a90011288002,
  0x80df9900073c80b20af5c0020a11304c00f60800ffd012840808018e440002808011ab000f30800e0800e5902828c8048080052700700480760833421000108801e08026590024fc80a8080032905823c80b608016752743a083220802867090bf4800e0800c1100f5808016090ccc002a08021fb033f00800208006fd5834fc80120802a1d0488a880120801da5002a1c80b408037d50006f4807208017410013e8802202f9dc008602ff98003443c770008c087210d00008881d45997b0012069073001360801b230042cc808a08029a70005d0802a08001a301b4a48012046ff800200561f8008eb0c51400320808ecf0057b881844069b000c008002650a9d108228080445900192080060804bb3000564800e6daae80024087f50003a0261fc00a4024b240012276f5000040801da716639883b00800a9f200218805a080135d0068cc804203055000100ab0900020,
  0x8040250421d080780809bb700136080220800ffb08b5fc809007500c000e0800ae5001760800a0830d97000774805608002e7005a2080ac02b90800ae08009f7037bb480a80801c9900807c8200080002f08002e30857e500c6080421f01be30825808ef1530000208444080083f00a2388046059c4c004e0816b0d0015f0801a080006728912c802e080007f0379e0802c2e49980042078d24001c0801fa500086480620f7328000407290000240800a8b0018d8803c4815c000480b29b00012080425301845c80180896f4001208016d916cf988006045474000c050ba400780a5bf400321543c0023408a318f0000b880a803c178007e08001071b3de48004025644000c08080d70167948036082709b000480803c080c457000138800608002f5017d248054041fc4001e0801d3f0011b88006139a4c0018115f7400720c3a0800620802e6f05ddf480640801163003bc480a4,
  0x1ebc4c00cc0801669004bcc800229dbc800fa0a709402ba080221b000e308156080a3f10002e4844a64f090001e01ef2c0004050124001a0f9b0800220802d8900219c804e08002bd234fd880540801fbb016650801408067df00194880120815e4003c080006d10538c8046c0f2a000561701ac0016c4f8d800a808033070006488024095dbbf0000308006ab381c0032080358d0553c08034177d380134080050310d330809a08035810027b480c6100004707047081340801b3b03a1d88004082b80b0009c0842c080095905a8b880240e27a000680805d0b0003d0813c343a88002a01e4ec003e0800a1f026d38806c080289f00901080580800b0302cb8080ae0800259073044805601a1e80018085c1ef000268806008159ad0000f8800c13399000160801e130261e4800608006ad02d5888014080064900ca7080108bbcf0002c02f108004c06c9000038,
  0x83f2150004808078026df0003c0806697000af8803802b9d800303e279800160816f6100045c801408004c1919154802808445df000054800608001cf08005ad00a849004e020ab400d2610908000c0800dab77b8c08002435b1401186e7624001e080881900039081fa0807e67000b3c822c080018505130c807208125c9000120800c0800ad916c6c8807a9032e40030080b1110002e4801c08110930013a4805c45c734009456e94402de96de20001e080571f00052c803a0800eb9075b7080300e667001388701e0001e05858400d46c323c00129040e80054af6070001e08006fb00f7dc801c0801bef0008948120080055d0b8e0c803c080395b005ba48098050054003408002efbaf3848024080131914328c801207a40000847475e8004a080534b00065c80060806fd70002f88028092ec8003208ec94d000064804e044d380036080a4ef000bd48034,
  0x288208007631842c0020080433700179c804608004552d2ac080ce05430400be198d080086080184d00e0fc80060827bdb0001d080160807dbd0004ec802a032c7000060831edf00011480140800e3b0a0b1c807808002e301fdd48066091820001603ad1c0096080454100c4388020232348007c0800607002970807a0836161000064808e08001df08002a1050b81006635f9340032595090068408054eb0194788028610818006e3114a4000a08020a1089c2880240207c000180800a3d001a1080080800089080025f0bc9810054082af5900014880760803e0500060c806208002d7131c088046083ca9900003c806c08128ff0002dc80780800bf5217ee4804802376c004e080028d080036d01efa9005417d600005013e9a0002e08180af00018c802002dc44000a069870001808045af0139808032081f4ed000284801e8d602000be0801597002c1c802608131cb0014f8801c080004f080009d0f90610030,
  0x80cd51000df880420817deb0017f480020800d6907f76080360802d6101218480064dd3e8005a1270dc008a4691600010080008b1a2740810408000e95a7408822c08009c70045608050080014b369ac080700800049035e20803e08003b3024434805e06211800420be8b4001208023630b3d00800208002bd02d41c801e08053810185c0803608005771edaec82400a73ec020402fecc00b4042464006684f208000a080008325872c80380800277008404802e08006f70030a8815201c4cc00ca08001f3008b80800608011ab01962c800c0fc894000c2fa6b4003808324df00008c80a009050a300003c8018080013d080017b01de45005608e198000c2bc060006a0e742c007e02d8d0002414b068005a08009550106bc8054080db9100138c80080800bcb3ebcc480340801615005844824808000a3017ec482860800c5b0c5ec881b208028070008b480ac13caf4007a2f07f80078,
  0x6cdb400240827851000e8c8022080e4e9000228802a03cf3c004408006839dba9c80540801ee300d01c800605933800540800e1d0c3e00802420e3a8003608002c500fea480640801471089e8c809c0800a31006e4c802ac76848003c08001f7153d8082a8812270011814550002060801fa5012fec81d80808861000834816a08455000062a034c0006074a8800940800ceb001fb0803e10a74400a81ae8a400060802d8903a198801005f44800360800d3d0bcb8c801e09a350001808010e700cf60801e086979f00009c80a8b80ac401ac0802bf900164c809c0800565018094802e080bd17000e88806c080071f0938108078081780d000de080380814f210001d08006031894001e0804c93009c68809a08038c90637bc80e622554801480804d9b001098808c61a0c00148080076d2e1c108354081316f001938801208000c7032dfc807808004a3904aac804a01a620001c,
  0x8016550015a4851c01e40c02a00595c4009a0805705000330803008004090066f080060954ed100000c8066080258d0015188008ab0fc8000408000ad052a4080323010f40052059a18003008005cf3707e880321c2fc400240805a9d001e2c801818958c001c080016108c604803e08016ed001f28803c086785b0001f0801c2a19080018c7f338000ec8c92400280801a2d0f49748072080b0530084188012b7b8440078ae432c000c0800b57176b5c806208011d704ca68806c0dd3f00010080489700a9508006080112708b614802a0802bcd011d9080c808012411c3840808e0800107020a848030045e4c00e6080259d02f3d8801c0804c6102a6c083fe0802159000ac484fc04c65c000208003fdce2688805e0800e570010d4800e036e9000040803e63000738800608002f50358d48014087cc5100009480222be8700006080008b08002e302a505002c08011f5017474800628f700001e,
  0x5f89100046080df33002e748006082fd350000d88056080d6bd00199c8012081057f0003888058239358007808002230303188026080a111001dbc8010082990300009c800818cbec00420b4b295000008801605e68c001408137e3001aa480045abcdc004e0809de7000930800208433db00022c801ca155fc000c0800377080040900c145008c0801951001bac801c0800b2d094d3480260803e650226008040100001d0e9880878e20205400a0080020b01704c800e0806fa30022a8803c4c3eb0000a080148d05345480787a4f84003e7dad100010080006513a9708054080102b009258804a08074b7000cdc8010299ae4003847633c00360804dfb0027088006080db6b0002e4803408002b301b3e4800c08005bfaa4a8c8036060840000c0800f950df54880020b97cff0000048060658d3c004807f9f4005e1ea098008a410664001e03ddb800080800b7b06ae28807605598c0188,
  0x8002cfab0eb080ba080044304b5748006080624b000e30801003bb5001a4080055d2f0e68808c086fb000407410f0006e0f406c003613d248001808009e300482880641000119060b7080600803aa50017d080480800be90148208014a116e800fa0800a930fdd7c8282080033b072c008020084f4000a80290500384082c0bd00006880b246e18c000c0870b7700008480480801fd3004644805019ed0400960803c6b0004f08030599f50000c080b48b0046b88094024870000201c45c001e02df70001c0e2b18001a15b35c00a0168714005a08092e70009f0802441f508000668040c0026080085d00359080340800a3d01aa18802c08001cd080055100b7d108440800b47041208804a0802a7302333c800608016d901cfe88016080ad81000684805a080016f04ab688026048cc4001e08001e70e70e0800c2bbcf800480800a936ab388800a4f218c00da,
  0x8003734ad7c4804626cc58003c0800061080007109e701003e0b2b5c000a02ea1000300294f0004a08005cf9d4ca4804e0801105008860803c6f5fa801b608008ad00c47c814e116d6002cc35d608026a57986c01c60800f29003d98800604ac64007e6f9120006801ded0004008015cd01d430802608018d7038284805847b49400380808bff00799c800a0801421001e30803008017b90041d0803209af36b00001c8042081cec70001a8801608027350016448084bb104c00320800d4f094df0803008080f5005a5081364606a400d408126670017148064c2292c00c00a7228500000c83b602fa88004c0800d21004290814408001f300d788800ea5a054000a026448000e0807b8b0002148082080040701d5f8803808023bf043838805408015c1005800801e486c1c004e029158007006019800060800101014b44800e0800a49008720804e084969300008c802a,
  0x1c6f7800460501e400303b9b1400324a16c800dc0930f0000808007cd0159a080300ba080002e2109b4006201fca0007008005570196808030080026502cee080120bde34069e0809ff5000340805a080023300997c805444b48c00060843fcf0000f88018081131d000428804cbd8cd0002408001f73947e8801e0426e4017c080170f09257c8054080016733d1bc804c69dd04002c65c21c001c080158f000aa4802a0801a87003270802417e87800783af908002a6781140012083f40005c029a9800d855a33800a608001cf1a4954803c0800d1f22bf9c80ce080844100066882dc3ba0400406080214f0048848006080045558486880140f42800070ce8ce0007208019ab000c2480d802fcc4000c0801f850008f4806e0809319001f78800c0800269014900802208c480d000024802078e7a4003a0800eef2b84088002,
  0x7adda806a008061c7004008803e08000b508000c7014a1500640821e8900012c808c080127326fcb480160e77e0000211e88c0028080007179f17c806c080061109b544804e0801da5000e88800e445d1400060761b001620837e5900040c80580806fcb0013d4800c0803be3061df48042080029508c820801e0801f39152afc802008006533e1a64800a0862f63000150809e04d7ec001ea7d75800300804369009b08802e0801021178f8c801810000675826e4805a100878001a12a31c001e08123470020688036080395b0004cc80185b5c6400a80800aab64164480fa4dcf88028a080062b00727483660579b800520b646c00aa0802069019570800c08010a506bca88028056e980068152c98006608007db0e7694801c08c0f8300009c804a081e1f10001c0801e08089b9000d9c801008474fb0002ac80021495600118080152b0d953080a8080249b040c208024791dd8003c299d600014,
  0x823a2f000d50804a0b2d3c002a0802f4b002be88040034218005a06b0dc0012080024b0afb308024080468100ed78801e84d4f4003e0802a8b003e30804e0805ced0045dc800c080071f007b34800a080035570654880540a72e00006080033d304ddc808408015490035c480081afe64007808028d500e52480660800b7b00cdc080280740700042080493d0003cc802408007f721f03c80060861327000078803e0287ec0088080538703278480020813f2b001a68801c080014b0800233013b9100d4029b5801e4b5afa00120080160f0016e0813408008db98447882ee080085101de8481ae0835f9500078080120730740072080ee730050e880780afd280002358264000408004cf02fc64801e080031d01704080140872780018081aa4d0000f8800608007e1004c4c8036097314300001080480fe02000ae6be78c00220800d7900e040802a02fc0400062205600054085c7590000488008,
  0x59658800b408eb3150000208004117c48003c01f32000629f356c0112977aa8001e0d8fe4003012a08c00380800089019fc480280800fef00339c803e080052704cae0801208000f12da20480221049580006080794b01673480720800df3076008802608663290001cc804e09490e9000020811e08008510053c4810a081fc630007d084ae0807a930019a48054ba4704001408000e3015fd480760f5208001808021d70006d880080817fd1000d788028a09f98007a08309f100032c80280800281005b448060080010d02ff94801208003b301ed80800e4131dc002a058670007c08d66430000188086080021d049f94800a08145bd0003d8800208001eb055484801831078c00705fc3dc0002a36ca000a8080a76f001a908004080abf1002388804acd2f7c00340765fc000822087c0036b398f0020a0848d07000044801e086408100004086aece19ec000a,
  0x8000d308002e304e58d0006082e5010000a080540815bed0000e8804224e17c000c08006490040dc802a08036bb00161880068f7a3c00160805f9500111080120c4a040032080092301673880300802f83015538804208008276e114c800a080fca70001b08128080028101e28080ac109cc800aa05de8c004809584c00763a6398004e1ac0ac004a05d20801d4081ab9f00088081d2080227f00204c833808383890000a480700a6c74006e080118d00c310806485fab8000602108400320708c80018080033b0b5318801c080161b005a90800608134ff0001748032080275f000620804208001b1061cb480300199ac00e8059fac009c08001f3018a748002083a8a3000070805808028db00e100800208005090220b481a20808eaf0007f8811602882c00820800257022f68813a07519c035a08005774cac208018080010109eff0800608c147d000014802a080151f001b1080104888b00014,
  0x593f1c000c08003a90045e4808a0891277000078809e08011a70018f4816053b68c002a0805b79022488801a5ce6c400c40fb22c033e3e33e0033408001850227e8803008a3bcd000048803c0c5220000208007374dc9ec8078c171ec0024069fdc001c0c3804001e0800ffd204030802a0488640026449f5000161133ac007a0808a0b00059080d2084d15b00003480a8413a5c00c60800065080011b0bf51101f001c410012602fd54007e080282100b8988030080113903b4d8803808115250018f8801e08007510b40ac80a20800335034468803c080049d01450080580804505003630834808005115820c08114080570b02c0b8802c0819f8500034080400800cf106d2c080080b92d001202535b0000a08300310000cc80320816547000cb880420804409000d3c803a08000b3080013902eb010062080005903a5ac80667c4450002a0ba65c00186dce040042758f48001e,
  0xaac0400b489064c00480a333a500000c8006080016f0800359020df100480dbde000620c029c001c0803533031044801e08001eb00fb588042a6152c00ba081169f000690806c081a13100013881920808f1d00e04c80c265cf500028080094d00ac20800e0802db500cc8c80183eb06c001208000df080015b0778310028080033d02d1e08102031d4c0084080758b000654803c0800095080028302b23d004a08088610088588076088d88900002480440801147002b848012080122b001ab08048026de0007c080021d08003d1007ab9017002e178044e080202903095480620800607025808812a0813feb002ea4804e0b4018000e08000e509c8bc81c2985b580048080201b000f388004a902c0000c0803577011328807a080002b14b15c808a0800427047fe0805a08010c90051f4801608008535b85408024da75b8002aab2f34002a08008cb009f908044141298006c28955000420801fe1000c7c802e08015c1095b50801e,
  0x8010210015d0807c23a0a8025239c2dc0026374b78005808030cb002448819208721ed00003c80f0085f7310001a480187ae23c00860800ffb026b18800681244c004e4c9f9000060235f400184c0c4c000a241f2002c6084ac9b0000ac8012194bf0004e01d4ec006a08001b101d1c0806c0bed88005619c144000413314c04200a5e1c01267be7a8003e049054001eca7d10009002da90002e028374000e080085300f5a881263358cc001053c66400240860cbf00017480749f2144000407853400920801b73003bb080f40800fad0556088044080124706a0a0800601c2c400240432d4002e08009fd010770805c0fb52800a8082d5f900075880b40807589002080801c0825fd900040881220bb30c03fc08038330099ec80cc0863c2f00002c806a080181d000f60801a08000e92c9b34801c,
  0x26d7c0018080006108001cd0980d5001204dbb8005aa6d4c400160801b3b049cf880d80803983023c5885161274f400c0100001346842c801a207128001609ed9c00060800977011a608002080e0f9005b7c800c08022090165ac8076311988000e3c4f040024080089b00814c80523c1710038409700e7000018806ec00c7c000c86d8bc001805ad9c002e080a6c100ae48804408362830001c0801e13e1cc00340f366c02220801613169518806e08004630097548012080006108003c70256b9003c2dd9600088080149f001b908044062698003008000c7017908801808100ab0023a880300804e350012088076080023b1e873c802c07f474003c0800565112f7c80f01d6cb4000462fbd4003208057a9000830805e01b0cc02a0080001112269480440829ef100083c8024a5c764000c08017a501a054801e7699900054260678000a080133707383c8122,
  0x40f9c000a1d907000080801c45110560801808000df016c708058080406d0003c0804e08003550ce5bc80ec080031d00a4b4814802478c002a8edd1800240f2b200048080058101113080060800685007b9c8024080044301434c801a08003b36e642880181f0048007603600c007e6cc390011c3fd3e801de0800593004ac48014027b8c01d893d32c0012080bf0b002d008002020014001e085c4000881edf5000540800c950a978880080e891800540808ba9003d10814811ab4001ec0801a930088388008230588003c080118110a920801229d9d4004608026f5006f9080141e8318009602ce84001e71eb20003a0800409008c0482220be368002408001d309ff60804808002e33816f080ce091414300002c80240bdd18f0000048196080028d050280812e094750f00001c801220800000705527200008080052f004e70805a,
  0x8001af00b92480461dea28001a080033d00b60c80640800aa9009534803206cfc800280806cc7000828801a08045f5001f548012080368f018440809a0802e7903cabc80260599c0000a05a03c0048080d0bd003f5480302a59f400320807e47007b98801c080276b003c6080c20807c6900285481c8080143b004bec80240c11840478080128f000fcc8216080065506b478804e0804031001dc4800e0800b470b43b0800a080060d55d10c80cc0a2b64001830e22c0008aff8d40028a73b2c002c088024500001c800a080024b5bef4880240800e951c7a0080260b6d7400040803eff000a5c804e08000ef0130b08108429900002c2b37d8005a02c9bc002a080187f272ae080f4080028d080044900b149003008001e708003a902f2c90032083cb210003048034087343f00002480620d2c3800060d14640024319e2c071a03d84000c6477674001608213010005e8800627210c005c,
  0x8000d3080020902b721006002b96000ba080290306b9d4804c08052db00585c80480ab583300000c80560800be900d1c88052019e24004a088dceb00002080122d7ffc00700447fc002408003b908005cf005a3d002a08005d10098408020084be8f00010080360802e1906337481da0857e570000e0800c0a7598300000880221e44c4002a08000f11916d080360808d4100036c807208005ab006f6080c2222dcc00124641c8028e7e53fc015a584b98032a440cdc00da0c52a0000a08000478d03fc8072022cc8001208002dd0221dc802a0963bfd000030803e04d6b4003c081a91b0000d4805e080004f08000c1112d41001e0802a7302037c8014099344000c08020330036ec801c099fea900000c805c4adddc006601f258000ab0d8f400560800b51570b68841a0cc4e402b827d36c000a0800745009570803c440da8001201a10c021e080ee4f0037a8806a0800373007ecc8008,
  0x188e08000c03426000d279683c010408003f5004bdc80f4080574d000f9c815817e12400a005342401d0080010700e9748016080051b037dd0802c043928003408001e700915080020800655018af480763953a0007a0800577047b4c808a336d78009602a1fc01980800cb506ab5c8082090476b000018802408b8f0000e087804900002c80040483fc0102065dd800e4080033d2d24c084a00800fef04c280804e1089d400480575b40058601e5400180801d7d00b814801e794c28002602e55c00067a1e20008e0800283007f44801204bba00002080fe6900152c807670839001bc080230b015dc881fa95d8bc00400ad42400960520c8003e082bb4d0000ec801e08062fb011fe0804208b1f07000014801208003f51a67288004080030507377080020814add000ae48058180924040e0800bcb756660801e0c4fa40002,
  0x43054c002238d19800200369e800545861c000040800ab5004668800e293edc004e08006bb0113008040080112d2fa78080a402912800420cd5740024080e1ef000e9c800a303a68000c36d14000064e443400680d6e04003a08000c59eb4708188080052f04096080060f392c00040a6b9c0014aef34c00645ac45c002408025f70008c4803e085b4b700002880f408003b38e1af080aa457a8401720805f11000648801e092394006c08001df02ab4c816a76e550023a220ef4029208ddc800560e5604001008000b5015984801e051570000e0804627000e14801e062558000a05718c006830bfe400060812c1300029880460331a40038773b24002e03291000800dcd9000b809a3e001160800971007abc810c9cad7c00500802195002624800c080006b029aa48076,
  0x82143700039c804a78cb1800a808000590f3188803408061cd000bd08020080163d005cb080c6025304002816617c0006020118002ad703ac00208351d400100800a99002acc80b40805fe3001014802a0800abd1cd3888026311f0c00040800161c35f1c81be41a00800c40800bb910302080aa807d54027c102a0c005e08f59b700001883f8080062f00a898802a0801bef0050cc803c023d74000ace9628004202b83c0024252dec000e08004b1360aa0807008002658e6d40806c6c79c8000e304694003cd8637c001c08000bf11c574800c0802c41001c14808c080345501ae0480240800943033d1c8018154b1c0058080e23d00099c80080819f0300016c80048e7bbc002a0801a2301465880560360ec00d0081699900048c80480806c0501287c827608008ef019f50801803d3e001dc706ef800fa100001f118a6483f66931c8006e,
  0xa7850004aa8637c005e0800c0b00f720801e0803eb9010ac48006093d3800f60801d69055d3480021133c8002a085ce40036145058006615e924015c14cf3c0046086e539000108800e05cce40066080637f0142f0800a0804ab1017574808a0800013ae02e8800608592490001ec809204334800a0083118069edb48ec00160800907006630801207080c002409df88d00000c805a125fd0009008014e7000ed08014047f08004843b278003c0802b33001040802a068624002808000df08001190fc75d0096080bcb7009bd080e430bcb800d40710000024080038f00945880a00ea648005408001b7023670803e30a01c004c0800c41060504800c08002a1005ed480020338200126080adc30020cc838a08bbba300004080760801bf700b9f48030c6276c02de019b2800d008001d31d7f7880120cee14002c17b5640040,
  0x80011b016d7c840e01fd280012790c5c0158160f7c00d808013eb00355c800408002510900fc80300c1374001a080007f080013302a90900180ab4a8002a080370700059c807c080d27f00348c802c0801a4d01159c80120b95a0007827c59000d008011d100d170800e45de1c0012042590005e14f8bc007e3f52c802c608001510505dc83d2080025900a8688016cf61ec003608012290059d08012080083301adcc8008521c3c00360801d95003dd0805a0443ec0046be1eb00036080020b057dec8018080bb1f000d1480b00dd65c0016037fc80062083b59d0000c480d6080043f006c7881641a7cb00004080169f0082988026080046900cd64805e0804ea101e240806246eea4001c1696bc00da08003711a1050802808015410219c080140e35b80028080b70d000138807a117754030a08302950000c081c408001252681a880220801fff01092c8042,
  0x800bb70d8774803e0859bb50002b080225daf14000c05abf400140c920c00d008009a917739c801408506750000d4801005c3c4009c080006d124224805408111830000fc80c805b69c005e0801543000f18800e080075500721480de080189b0018e084000802a6b044be0803e068b3c000a0ae6f0004408004cd006e08801e2f936c00640810d0f00017480e60ca5e802a0780b68000a080115905562c8066080038f05f68880305f5488001e08088ed0112ec800208002ab016ee8801c08034570012c080260801145007f3c80520801549007cb0806e38f39c00d004de14007208004251f9530804408011e720fa58806c080019912f5508006080261502639c806a08677530000f0801423ead800400806f2f0008b880260ca264001c08007570043bc802a08016cf00cb10801a68ba5400880afdc4017608000350635808196110d9c00ce08048a1007238801c08002dd02ad8080f6,
  0x82183f0000cc805008200b300091c8030080a5430078c480460800b9b01a5b080480803509005700800608007cf14ef74802c9169ac001c08011ef03f834800c0953bbd00000c801408004cd09acb4803a08047a5001a10810207a4cc011001ac5400de08004b1003eb080280802a6508148080260800fa3013324801c0806d4f000a14804a18d748001c0800da301ad308014184f7800662d6c1c007e080034700f140801c06fe88001e9b12040006080042d080064d00714100aa01bf5c001c105aec005a83d7800006080fc4003e080a5df007e6880900802f110046a8807608601c7000204804e080006708002510375f100907256d0046e178d9404b2080008b08003b30b0b31003c08145e70002f88016080341300098480260320000030067960005e0800fbb0086f480200599b4009c143e9400160801b5900fe40801432a1d8000a080012523b344801e097b180002297e8c001c,
  0x8040f9001ea0800a452e140008023f9c000ad6228800aa08019cf0718ac80280800a3100cdbc8054083c841000054807445569c049e0c6d18010e0800e711df4d480120b4909d000008803408002c552b9308026485c2c00480805689011c24803a080d829001f8080420800b112d0b9480540ab15c002a144600001e0800c070113dc805408051f503309c801e0801b470278a0802662cd940016081e0530016c8809608043070058ec802c0bb96ad0000048010080051504017c80142ba3440100080004361128c802a080094f001ed8801e08021e5014a9c80a22579280026080094901698480ba02fe880034080008308004e102dd2100b408000df033a6883aa035be401b00800e6b00139c82c419f55c004008145030015b4805c5f3cec0010277f2c00360800115080027706ade900240cf030004ab1c464001c0800151020244800242f3a000227d9dfc001e110ca00042,
  0x8048590264f08054080038f01f218802cd51df00088054f0001e20800dc71627f4831808002ab005f74801c0802db5001dc480082a2b7c004c08029110361d4800611652000846209280050080f1e7000e98800c0813ceb00086080a8080652f01a5f0801e33d94c0276038e18002e19524c004a158618001c080000b766ec0c02a46ea2c0002a46b280010089e84b000078802a04871400480800e270023f480b00800f470805848012080048b04bd60804249f9f4001008059db001fa4800c0800c730f8d24806c08003b9003f0c8020080187d01afb48196080025708a4e0802a080004f08000ad0787bd00f808674ab00002c81900ab59f700000c81e6080010d126690809208043a901ce94800408061e100147c805608048070012e880c60281440202081228d000558817c5acfb000760802c9f001c5c803001aeec002410a5d4001a08004811aea78801e08022a30028b4800a082ecb70009d8808c,
  0xace0e400260866679000188801e081937b000094803409c714008c02d5d400060beeb0005a01f61c008e0801fbb00b100800c081f585001638805a07cb0c000e6f566800400800fad026bc8803e08004d5010a9c801c080094d07e864813408da5402c80800443004fbc801e0801b3b1d2890804e25e93c003e08632bf00006880120855fe50000dc8078d6996c008406d58c033a0776e8006808028610078e8807e2465240046080052785d550800e080296f050c7480f60c45c80004080161900cea0800208021c700496c806487810c00380285dc00180801b91001a8c80040807f61000ccc809c01f1dc001807bc6c00600803b4501839c81680806b2300183c822a31bc20008e080963d00021c800e0a394fb00000880280809343003528809608022ed00c7148012c93d980020057e08000a081b9bb000594801a08006a1347380805a0809ac30001f4805e,
  0x4e12000060801505002c04800e080065b01523880160803fdd0044c480260801183021f4081320801db30ec6cc8034483b7c00444f06cc000408312eb0004148012080017f00a8c0802008019330a210080ba08011c3005d4c802e080f80b000f9080a8144a20007a16cfdc00b20651d8029c2b34f00130080a98700c090817601be3c00d808010f303716c807c0843e2f00015c80380800a1f02423c80102fe4dc001808005a7002d9c800e2e408000843befe8003447f5b000242e6518002a1dcacc00081011dc007e02f428015c080280702e87080122c351c000a08013c30ade0880ea08003b91e771c80bc080028708004c1014045042a0802e5b0831d8805c08007cf06fd608052080e0b9003e64801e7548c0002a13d31c006c080213513eec480840de63c002403602400480801b6504bedc8012080335f002a3080a401b748003a0804253003d5c8138,
  0xa94e50000683edf4009808ce96b000014803c0801dd71483cc800c086418f00013c80060456680078080783d0001d8805e65457c000c023fc4000836974c0034080038b007e6c8008080157f17c024802e0307b000aacdfbec014438821c03ea0804f250003e0804e057ba4006a0801b3109f0f0802a08016750a6a048012100548004208007d3006fe4810a080003d042fe080f004ba00001270b7c4005e080ed6b003f6080240809ded004c98829608002d7409c3c800c1f591c001c62988c00d208003cb11eab8805a380acc005008000b5aec34c800ac84e700012058bcc00ba9aca880006080031d00a6a480860805563017ce0824c08003f508bf4882280a5778000408002e77bad7080149d9468000607fe740058081fe790012e4800c080036d0055a4803008012c1009234815c080154328ac9480180882c6f000054847a044d18000c,
  0x8002bdbdf260c0ac080458f00406881821aec940082387c000050128720001208011ab0110548004a7bf440096081a0ff001d5883e019880801cc0902a8b000030809005907000f00800377009f9080420800c0b002ba480062729a00014505708003608011c5003844800408003fd425f4c8006193e7800320801a2301c7fc807e08011631b31b8804608000df020ea4806208005c9002798800c08155b1001f9080fc062248005a1e25fc0016207f78000e28ee44000c07a8dc00707ddabc001408aed8d00007c802e0827cbb0000c08014087ffab000088802e0a7d240060080018d010824802a08019790015a883c60800b99004f1482f4080a321001ddc8062080009701a390801e26165c0042817790001e080491f00032c80960824a87000368809608a35c00d6081e83b0012f0805c09033ed000058801c01c0800024b2f30800140808065008bd08040,
  0x3d9b804b0ca0688004e09c85ab00001c802a08004690084c880040815893000840801e0801b41000954804208006790cba00804e09a835700000c805c03dd8c00220809ff5001278801e080002905daec800e080954b0002f0801008001c9080026b00abf10018057540005c0d28c80006026df401480800fbb0049a480780800443006084802aae8d780080080181d0281c880061358fc0042087193900011880767a7ffc000ccace0c00de035f5802903ee4a8002a080b1d3000604805214f340002003c0800040080058f1b240083a4080027705b1a8819e1798fc00f626d310002208005110556ecc01e08097b1000bd0803c028d2800180809167002bf88042080742d011fac8006440a480012080026500665480840800821d196c4802a08021f1000fd880140803b9b004fd08016030bac0068086099700014c800a0800b23006660806802c210003c080031d036e38803c,
  0x19b6c0006080003507f008803c080028716a0d0804a0804f6302bd4480420803c6b002e1880280821857000528808015c87800241ab00000460b246400ce0802ccf081a888030116398003608162490001dc800cc22fe40012b71ff00078047b60011e0800a7f21f29481a075373401f208012bf1d6980808401ab48009c07c2400366080063d072b14801803f07c0094080031d1e561c80060800065080039702c0710006080092bc0d25480140801b6b01fc6c806c06f22c00161d8f380006d187c4000e0321d000181cbb80000408004491c2558806c0691e0006208016f7059ad48016080474d0004b0804802712000247ad4c80042080074b0059f48078081834100033c8014ceeed4001e0800f43001600804c080075701f8d880120810e49003e0480f0080094f0097d4804208007611072e0818c6b8fc80044081d5db0001c08064a0573800b0,
  0x80661d00339c8050064f040006080045d118eb0802201f13400080801223003d848024058ccc005265dc9000f808918d30000e08004080037371fb98801416735000461255bc0012050640000e0807f3d00eec4803a6be5f00044080071f0481e880ae14773c00760800d2b01ff20801a0800f47036d048034080068300d0d4820a08000837f1d3084760802a890a628c821a08011d7006f30807a022154015a0800eb901c278801810c698002408005db0951f0800893eb600006019d3c00183c086c000c0792ac000c08016a9000fec801e160798001203ccbc00be15df38001e037adc00724d0778008c08b2fb70000208012085e1c900027481142e1294001e08023ef00dda88022080b381008ba480560c8df800f404e90001044d5b680322080f04f00048c8210081614700066c81560800265019b488042080005308a5348018,
  0x8009a3001f2c803609f460b00001880140801afb036c80817a3e54e4025608000470800083c5f3a1039008008510167408066080139f20d9fc805a61e0c00090080071f09462080200379600030080b0bf00a58080220fd9a400d208001a573c2a8802413fef00056085f8eb000134804208001750460a08018080051b07aab0805a080541900049480100801e890049d4801e6ade200078080159722eb108026cec104000c3894c4005a10d99800405b7478024e0801163009c3481840805fc500084c844003bc54000409198c0008080263b06d23480768a72300008113660009008006f70b4400800608003290072a4806a06e6a0012631032c003e11da2800be080009508000b3047785000e0802635000c40804657f05400120802777005c708050080035500ef50801c9fcb5800443614f00190085f513000270819a080074f13e3c48286063cf002f608033730080148034,
  0x33ee2c0062080025704f03080061110940004080d8d700063c8026080260b0064f0803c08004191bbdb8805205061c005608032ed0099c88072080287500be4c80280800aab09e0dc805003c5a4002a0800e710019c080100800bf51ffc20800265b3f400120800dcd02ea18801808004b105a628807e08a41c000401d01c0006278d78005a01e65400620825e490007c08016dbeafc010e0800c410e3d7880b608121d90000c4800c042bec0072080094f101c508084080005314183881f8594a8803fa0d4ed4003c0803e5700282c801a080b4c1000a888052457464000e067838006c08011a13b4820806a23291400b008008db0096d480d00bae9400608934e4000e127990002e0800a6f01a79c80060826ebd000d68807e08009c70017ac80320803b03000c0880309b433800f6080152b00a9dc804c220704000808de1f100001c8028080927100de3c8048,
  0x800257023f48803c08001998e6c40802e085cd4700003c8036080f58d005718802608003973a0a44806c01da7400dc0800be1437f4c8036050670003016a190010e796e3c0044080101f006964807808009550311b48054080022d0800463010d0d0036112258028008009773eb5d88066080018502619c803e080089b16e7a080e2092c4c04dc41020c001601d2c80014084ff810001d0803a080001f080002ba7d05500020800935030e7880b43f3350001001f950003c0808d9100b568813a08024050cfefc80040800335207e4c800208018df000d4880184e827800282b2dc8002c0800ffd007340803ca3079800040d4dc0002a080181300438c8030046854001a04ce58001e0801237002924800c0800fad58d5f4800a0800209046b9080cc08000bf045078800e0803e630013cc82141effb400a8080037348f924854c0877717000024804e3d4df0009e09644c002a4479800016,
  0x84e977000294800808577bb0000bc801e0801079007d9080d6082fef100036c801a08004eb0105b080420801acf024344809a12cfd8007e0805b19010524800e0803611000b0080a20800a1f02b8a4808208020510d84c88012080002f08004c10fcad50072080079f095c1080ba039cb4020a09be38036e08022250a37a480540ac00400300802e0304a434801608108c1000558803e04c0ac008a04b998004608003c700a73480b00b779c000a818268003806c6080012080894d0008ec800a0e2e600014082ece50000e880460800f533a227c8030080025f02b9bc8014041e9c001c080102b004914801e03e9d0003208008c301a8b4809ad29cd8006c63984001624272fc06146fd40c003a9180600014204c280042080047f007d5480780627c4003a9c9150006e08020e30023fc800a302d6000060800ae75d210c804809269c100003c804806c75c003e,
  0x8003fd013440805608003df03bd94801e0821c070000c88036105514001e10033000122b4434006a080098f07b6a881760520fc01c80807fb500d514805a08363b90003588034062ca0011c06f80800e22396dc001e106b480012080035ba1bb3c8006117918003c080006108000e94d2bc1401e0488ac001a080055715adb0806c08009053c4e088070080980500b8388020d56f98032808004c71a5ab8805008a0980040239aa8001808000df0418c88006080ca3700051c80502e3ad40004081f6f90002ac81261e23580038019808000420d0c000420269040024080248504ddfc80f0be6c44001a1aac2001480745b000f2081c5dd00134c825224e67800060800f4d114ff4801e08008bd110a808028080067f013830802a0f9c84003e080abfb0038608018046490005e08002a50800425008905007a105380029a0800067080007f9397350028,
  0x8049e10007a880580892d3500001880963110f400140801849002e4c8042080166f007420803622c4d4004208100b70056b08006081938b00010480120801f1b007480802a09be11f0000148078b6a544044e32eaa00012678edc00f002ff1c007a166d380058023b68008c08008590083e0801208075bb00029c80429773c80100080033b1514b881c4881ed0003008005930351108054080109103e58880283d6098001a0800f0d00ba04802208e020002448da28002a601794007e0803c530010f8803eb98994007601a760001e08007cd27218480b06e7fd4005e08a281100001880747740a00114436048002a8079140028080110501413c801a2ada2000360807aa5001664803a0909c0004a083f84b00007c8004080a55b0059f480a2080009708004a30619e1008ac96c540072c4f308030e318e3c001c084c18300009c802a,
  0x80186702a4b48010032e74000e1cc90000129ffebc0012085e16f0000c8804626f28c002c08277d900007c800603eff800220ca4c400300800f4d05400c8038051e24004204eaf0001c0aa748001a0800f31107aa4801864629403c608018b300e2e8802a7bae44008402dcac004601fb600044082481d000a7880160bdf0c004208575a10000a88056575bdc00940801e8f000dbc81f224621001b008002090189f080a2080144d005a9c801408843e50000ac80603ac85c00760800e3503f19880060922ec003c080032b0171b48024080042506e2bc8012080021d0101e8802c15e09000240805d79000a18804201ddd4002408000df08007eb018fc50058080017b012dec801e030bd000b00800959028a9080b23b859c0026080a5a9000aa08094080a2bb00574880740803c43067a308028062a0000082a9c50003408286c1000be880b0,
  0x8004b100c528803e03d0dc001c080260f019644800c04553400080465d40094080f0cb00012c804e0801271002fb8806608002871910f480a80800107037fbc80ec99aacc0394c97764003c08012df1226f4800e08029a700f388801c6b538000380d35b000880800d0101170081dc0d2398018002301800ae0800821001c6c800c04bcbc000c1f39040010083c347000324800e12e98000780800397011890806ab54cdc00b61436b00034962bc800660802c410268bc80421d50380050072308001635d20400300801ddb00201c800e0e0b700004080012525dec8804a2c466400a2cc44b000a6cf8334042c08008f50690fc80de1a3790004e0801bd905c42481f808010c9001dac827c02552400240827ad5000204801a13beb0001e029464008a0804b1f001240800c06cea800182f2888001e,
  0x8017ff04062080480800d8b033630802062e1f00034442ea800900800b7b00bcb8805609252f3000034804623d8d00054100278001425174001920898d5900008c81b60d94b001ea08005e70426848092080ea85000338800602533c030407593c003008004c112d20c800e01b478001005c3280008b818b8003c0800161d09c008016080986b00038480d2dc2b70006c069c78001808147050003a8803e106f7c006a1b1818004acc80740042080041b06dc40803030a3600052080364f0025bc80a8080cb5900039c80ea080519702a258810e080177701062c82280801efd001314800e065dd000060b0074000608001a501cb8880a8081640f0001e88084089ad870000a08318080661d0033d0800c080d65d00024880be4aa38401b80815ba50002ec8004124a7c00507bd664000405435400140366ec0012cd1f900034,
  0xb7bc40014545d1c001c08111710005f4800608000e304d3d0802601b1cc003c740e0c00240800f170013ac80362d8e48000c0e46e001c008000b508000bfd9d2e1049408000c53cef9880224940c400420814863000210800894c220009408000831bda288140058f48000408000c1013ad0806c311d78001e0800c910016a4801e0800101aed4a080240804cf1037cc8800e08006790672ec805a60ae98006a0809581002c348020080042500b0a480905da774009c89bf8400be90d6200044024fc8000c08000e908007e1010541001c08080db001a88802a350a84003008dc9c00d4087410b0000dc814a08019a90050c8822e0800ceb002fec845a080599901f63880f00807eb900aa58800c2c1990000608001d3018f2480089de5ec00180801997007a9c8046080040707c51880c801ac780016081e407000e6480620238a8002a0aafd4001c080061f004b848006,
  0x80032903f5e88054029c10001208054fd0052ec801a080cc9b0002c8800c08060bb003020800a70c4ac0008080849500547c800c3949dc001e02631800a008001b10333d8801408006a300514080520a1364001e081b7c1000420802448b8080020030548005211a5ac0002080125f06755080061c23ac0016080100f02200880aa0825e2300007c803ccb1e3c0006215920000c071d680012080197901da9480ae0802f410333c881320802e3700389c805a05f5d0002a0801fd30a0a8c803c0826e69000fdc801c0dcee4007e080013300b9108074080d0e7000d48801c0800745009630800e0b4074009c113984004206bf4800f016c91803c6080321d02c524814402e94c002e08002813b17f8806208000ef0666a4802e659bc8002c90cf5000106c35700042bff5a4008408034f1085b54803c0db33c004e08001a3307f50814a,
  0x800335057c4080300311600012810524004608010f301fd10815ed2f97400400800443409ac480740800067080013d06278d01c00265ec01080c3eac019853864401ec1243a4005c3f39ec001e080085101cf0080040804283006fa8802008f78e9000028809a0802ddf01671c80ae08013bb013fc88002080065b57e0cc801e08002dd00dd688036084820f0000c48018083b5430005e4803c048b6c002a08012c1042b8080280801471003570832c0801f01000d28803a080085300b2d4806802580400600801d69001e6480ea043600012608005295f513c80183c4264003408074e1000264807408006ad7f3d0c80a00c5274000c03147c003e08007d3002c208094d7b6c8001a417f5c00a606586800500804b0b00d058805e02cd0c006608000c11e3b1080180800b8d0068a0803802b07000280e82600198080009d10d6708048080002f080027733f721064808005ad004230800c,
  0x800be90074f480aa1108a0000c0801df5004eb88028080017b030a688080097b27f0000288018080548f00dc488018215248000402a690004808a42210000c080f0410d6000a40d1af8002248888c007a08001cd0486e0803608849c020865bfa40150377d54022e8262d80006045e4c005041ec4c0034566a6c00020800cbb4cab9080b20801093002ae480185560d401c80800bb72561c4825837fbcc0002b0dc38002a080b839000134800608d4185000028809608004eb1b1cb4801e0d7410004e080189d05b46c807e080999b000fe880e2080059f03e094801808a6295000024808c1513c400be08001eb207630822e08028c100b484801a08002a1077000800608067ab00121c8022ad7d5000680816255000760808458aca800c451d65000e018bd5000720803afd06794c800c09ed2c003c293f9c0052178638005c,
  0x2058c01740c629400140800a9f021284801208022030029c8800ca6fb70000408f4e65000018802c080d591003b90804616088400c0b31fcc00740800f31196414804e5aac4000ac08004450d83d882300822f030005c881921e0e3c010e080008b080041901dcc903300813e65001058803c25c3f00004080009d08000ef197689006c0800067ba67b080720804a0f0104f4804403fadc0024068bac0042b081a80004081641b000630801a08006a1c9d564802e023dc00036080065b0033e48038080341b00125c805a08004a90109f0800a07380c00901553dc001e08008f50483c0800e080594008e08003cb005898800c02a870003c4a8068018c61c6200066236d24035c053f0c00820c28f800a407b710007c025db802c601e4cc006a08eefa500004880364d4e4c002c079424006a311a60007808c8a5b00009080de,
  0x8008214d821482d60834bfd00005080163c966c004809cfe4000608075bb000618802a080562f01530c801208020b9000870801e01ca34000e032738000608017b3123374804602634001ac08005ab07fb3881740811c9b00050082fa5391bc00341835f4001a0800c0b0ffaf080820800dc7001b6c800c0aaafc004249f8f0007a0489a4005808180130002ac80ce03e830006a0810811000b7c803c091215700003c803e0b0c02f000008804e098cfe300001480160f2100009c080015b3b992880d40800139080017b0348a1003c0816307000c588028080008308001af0a5f7900a208202c3000114804408020770a814c8012cf7618002209f6ecb00000c80c825ea9400160931680018080028716ecd8801e06df2c004a0844a4f000098835404604002565b1b7400d895f73c00b008063d90012ec802208000bf1875c0805c080160928c7d8803c0dab1000a008000ad2193f0802a,
  0x80a56d00018c8032080016f04f700800a08013bb002244804e08726ef0000f0803c080350904a7188026034294001e024170001e08194e300047c816e142958007e0802f29003cdc812408002ab052a0482960800985002248801c0565b0002603526400c604487800101166580054085fb0001e025704003e089f0ad00002880300807993001bb8801e02f27c0006080023b01819080040758b800de05fdfc00fc0802ec1030414803008002ef95fa24808c020ecc010e08008e9019dc08388080059900aa7080060800e570022ec8020080dd2300200c801c080068501edd4808abd3228004a081022900065c80340cde3c0054025a4c00240809bdd00033c804e08061e1017b5082302def90026825c3e000020800ae7037ec48046080065505aff080444509080028076668000e1470140060080041b04756c807208015173330e88136a3c4dc0098,
  0x80a42700c81c801e08000353d45b080428b15ec00540d27d40096080fd510012a880de080645d00abcc8530080229d0ae1fc82500825caf0008ac801403193400300801acf02aaf480240803419040ff48024080469d0017d4802a0821a090001d080960805e8500495480f6080125303cf5880ba0b1124005e373b48000224d754000408009e38aeb8c801e0806e890006c080080eb0d0002e2b0bcc0002080557900109080160801ee300c714800c080c9e300261c8030085383d00008480a2096bc1f000018802c0847c350003d0823e080006d03549c8014080631d0062b4801e632e70002e08028bd01469480ba08002e32612a0809208583f70000648388390f2401ca0a66b8001e0802b130008cc802420d4ac00040800a6f01c4348066080006d08005650246c1000618000112b9a94805c0801087009f94801e08020c30124c0806accb88c005608376af0004c0801008003d1005be0808008013c301532080040802303001878805a,
  0x4c8048001a067b9400220802d9d016a10800c083b0930001f88014080013308001392b2c7100040803cf100844880d80800257008058806e08bf94d00001c817a6c309800a60812947003c2480360801607017e508020b07b50001c034c98005a08002810340a4802a0801877011a90804a100007f801adc80dc08126a7000624802a080006502b6b0814a080d42f000834803e08005091fd54083460800ed101b51c8026080085901e7288088190218004a081f23d00055c8168ad93a400220801b470dbd50800805302000a008002a5027f60802c0bf04800c6080394d000c8c808a082ca801da51e824001e0b381df0000088028080305b00feb8801208249d30001bc801a08005290134b0801e17a13c002208013f3001410800c0800c070013c8802ca19660000c4a9228009a0800151080041900c475000e0812bd1002f4880100829d41000a38805408022250021f08054080189b08c9288024080016143d7c0804208069b501572c8018,
  0x80625300f734805e08004254a8bd8802a24a08c00ba0809e2d002a308014086dc75000028804e0800779d15fb48004047d6c000c06621c0032080040900ad6880ba44a2b40082080092501419081ec1244e80008acd708001c080078d0c5790804a08004e1007e8c807e095bc0000a08048790058a4800e08e930003c083753d0002688012956ce4003a08007b51f14008054080505300064882820816f6f001494834e0803a31000d988048093ca2100001880c84c1e5800120800fb30f094c80820803d4300c3f0800e0611a4003a08673d50000608008034850003c0801a87000a288016083b267000354800228ba28010808006cd06d528801608065e30006cc800c060e7c0030080232900102c800c0802a9d00aaf480bc080186700b0cc800c0813ba3001dfc809c089ef8300005c80ca0dd40000bc08052eb02d78880249d0c40025c2fc1480068063f6803a24b394c0046,
  0x800a851833a8821858a128011a0803eef002a9480180802b7b01271c801e0802a7302ef28809a0800a8b00b19c80240218c4004a08002ab007ee8802a080931f00062c801808019c70036dc801e08007cf00209880100801d990c86b8801e0802285006054800c0800e9b00a404802404f4f400f005badc000c06bae402244e4f7c043e08002650d6e80814a0819061000e8c802e0802807005370801e080044900c86480263af9480070080648d0019c8802a0809fb3000e04803c0803cdd000f5480d8080dbc700033c800e0800a49002a108010080063d019ad08042a61c64000ecfb330006408006232eb1388006080036d0283ec80240800599080060d00378d00142c635c000a08003730a7238803c080000b08000fb2e6801001e03896400bc19978c00060428c0004208005a72c7cac834603537001ec23e038013e4a375402fc077d340042080341307f96080460806ceb01e00c802c080063d1bbaf48024,
  0xa17a94000cc646fc007008198af000264800608000bf0800337018121009830b29000041452d800920841f4d00017c801c09e2a4002a086e64b000168805c089b1b500004080101f2ba000065adf8c0126080017f6f08e880d80805a670004f880080805f7b000aa880e4b1f4400036219b54005e2a50e800380804ded022e388012731134000a2ae9700030080004907c0b080a803f9c00038526670051a0ba0cc032402df0c0086062df80016034314003c190bcc00720801f5102a3c0809008015bb01caa08018087e11900003080240813d33000b28806833d328004235fedc003c08096e50005fc80902f7cdc001e08005d100f080800c08053ff009f98804008ba3a700001880020800061038af4800a0800265016530802cafc088006008ced8002a26732c002a08000530e11d08024081ab9d0000c882c4031e4002d4,
  0x8015c10b2708800c08000b53632e08060080325d080a208040095fa00042080035b007d6480f2a3a84801180800acf3f802880140802cb3022220803a08006f101d39480627cbf88008208054550049ec801e0bbd88019406224004a84ff1700026d77e44001208010c100eb00800c02f06800a6080031d03d25480481ce2c400da0800527038708820a080008b08000ad662025003a02ded000180800f53238ce08012056f0400260800043080006b2ed3f1005a665e3400284142ac007e08353e1000090804e083267d000354802410009d9004d648032100003d6a320880844da9e000ee080b435000714804208003ad00a080801a1a9e9c002809423c0002082d6f1000268801c0da340006208005ab01b52c800c0637040052080103f00bdc08092084f5b30000448178112a9400440800f47002c0c80de0807aa10080c880e208ceec05f0080bc8300ac1c80160806689000888801a,
  0x4174b0001a0c76b400460805fc5000a50811a0503f4001a08071d10004788010827d18005a08003cb01deec800610abf8003e04f2c4002a12a618001c080285d0043e08026706c64001e2e9d98003c0801549000e608040c26220001a08006cd3597ec80120749380066080035513633480e80809e0b00771c85dc08007c32e62e4802001e074001213fb1000240800ce50234f880480f188800220bee3c003cc5d4140038751bc400820dc938002684db64001e21da800016080e2ff00288c8078334884023437a5a400562d005000e80800ffd11e380809e019ec40022080043f00360080383566f000400819c93000570812208005c900fd4c80300802659062b3c8148085ec9d00003c80fe0800043080032b167121018608008db003f0480b4082ae40126083c8bf00016080100800427020700801808000b308001cf129871002c,
  0x80010d00f2808022080230300d4ac8060026dcc002c0807b2b01409c80cc05c854002406fa3c026a08058d5006e90804c082c5d5000798802a04f8e4003c250bfc00260a39c0001e03e2fc00dc0643140042083955100010880b008000ad024d88829e0820f6900012c814a037668018008001c9039c78804a08412db00025480520634200014047c48001c757c8000320815c65000754806408004ff00351c805c08005990072c4805e071d6000da78992c00d208001f32f3c48804608018070038c480121042f80062080163d001ab4809aab5160000601a184002c0878ddf0000ec802e08006cd045ae0805603773c00280802ec3004a6480da02023002a008085b7009e9080180ba50003de086583900002c807c080158f03426c801e1ea3b0006242980c001c66ab540066028578000c080605f004710807e08003c7062b2c8042,
  0x570df40022d7cb6800480858dfb000048801a0800ac10023b480a00803bcb008cdc80120805c29006b408060283f8001a43197e801be080135d01688c801e0e7b80001c08d5b810000488032ac1654002e0e485800420800269d3b9cc801e08011830137b8845e0805e57001cdc813c0b856c0026ab50a8002a026134004e7f277800a008001b177ba5880b6044914001e8472100078080015d0adc8080300800581007a60800647764400100821ae5000084807e1126c80030025998007e080afcf00350481261b6ab0000e080067924e1ec807e0800d3d0027c88160080121d0013388360080499704204880080862ac1000058800a08003dfd0784480084520540028080ba5500030c804a081577b000160814e08039290045e482d01870d4005c02c77c0004081834001e0800dc7037998800608023bf0010a480202543bc002430db2c002a,
  0x147c80001608001e700b88c801a0801c13000e60804e69577401da080033b0057b08166081ab550013748018355ecc0062080262700a790800608014b70fcacc807c0802eb101155c8056080010d01f060813c08c8f8004a10d74c007022680c00de0803a2b024a98833e6ca6ac0024080181d0bbbc480280808bf70066248060080013909663c806c080024b080038b0283a50008087c40300008c803405b83c001e0801763043a88805c08032ed003ee081800801b47003220800c08019c7075508808e02be2400b0275cfc00060800449004c008028080305901edb080500805b87000e5080c40822a75000078806803512800281fe948003c08008db178470818603639c00c802cb9c01362cc1d8036e0e660c001c080f8cb001be48050080033d36f6dc80c031219c00a808000e9022de480842013ec003c081e70100038c801e087453f000128801c08371530000f0800e3516940054,
  0x800dc7170d3c802aaa38c800329d9b4c002e048828003e0805aa3015574801208017e11465b880225fbc74001207f1a000aa1a9d8c0192080060d01f6e883ba08005a7004bec82f8261c0c003c08002f90135fc80025272b80036080c34700025c801288134800460803e41008244802608615230000a0801606c9fc0042080952d001e30800208002ef07222c802a0803e29008678800c035b4000820882e5300002480060458d0003c9a21080096080044f00a53c80f20802f29016f48801c0262500140293c90007809e48002c8081485b0017108150081a69f0005d08014082b54900005880040800d3d1eab60803e083b08f0002ec8076c909a8044a0800cb9024c84800e0879799000068804e4734a4001620bec000080841597000070803a086e8c70000b48008081a47f00082480060800071185f2080287ab9500102080e6ab00050480ce1444900018,
  0x56bbc001e08000fb29892080780575d0005a080116f002f1c80b6dac17000580802543001c20842e01d1dc010804f70c00222da71000180804285003000801e0800373677b5c80260800067080009d02357900040805dd70136b0804208016e500b61c803084821400960801a4d07bae0806e08016250009f480526f522000e60801237004204803601dc4800420295f40072080100f00fa4081a24fe86400d8259fec00140803ba50062b4804208025310057a0803c080110500d888800a2c89d400360800d8b032238801808004eb41dbb8803e08001af6673fc8028080116300a1ac86a43612ec001e0292b8001c081d4a3001290801408005fb0027b88048081849f001718806c081b11f00092080125ded140040a7efec000e030d600022575a24006e080008b056f80800a080033b295ee4802a0d49580054227fd0006e21880c013608003f51c26488036,
  0x95ab00004082add50004f8805608001f3080025f01d95d00d210079800300800191080041b0092a9004c0800cf701560080120800115080028d02f6f5000c0800c2f0015e481f20802921017a6084f8035af000140f2908000629f48c009408168df00156c802408059ff0003548332da6398004808005930265788010080011b302e3880140800a7fd1c4508018080064100376080780dff10001c0805fd50011e8801208001370a80fc80200894c750000bc80060805f2700ee588016079c5c001e01a9a0003e0800551003f94802e07dbf80020035f48004e0800851087e0c804808029870be424815c8e2cd4045c0ec0fc009c0801ec500f94c80520802ba50698d0801e0814f4d00018c80140700dc00160803b210009c0808c08095e300b09881aa0808acd0001cc8034080903b009b3480024598d80054080136900f74080ba08022090063f4809a08006c5005d78800e071d5c00885ab13c0018080018508001f706fb7d0030,
  0x3a8ff00024032178002c0337100070035f700048217800010217325c0624080112d0063cc80d8080103900132c801ead9e08008602bf1c002a0800f0d003d48802408166a30000a080760559bc005c135bb40094080669b000ad48048080045517c58c800e0de0680010080102b12f9a8803e01e3ec0006080040f008e00802e281d6c000e08038e3048658803408008f50088e0802a1040ac001a0814c6300153880421f693c0078084df59000274800646a2a800a837b59800ba080049300667c81fe0a668800cc080dc9d0001c084de08002d749a904801a171bf000d003fdb00048080013908005d500cc61001e179094002a065f700048080006702d180806008008ad004ec0800e1f20bc007e080008908001b7225ad90036088d4f30000ec8022086208000e8a7d3c001001a6c400780800a7506fe948020080783500323c801e,
  0x1cdd2400f03a6704002008002330fbce48030048c74009a080001108000a315c901002635d10c01c04aab640282082d977000ab0822e0801ca51ada74819405a28c0012083dbdd0000888048080025f058508805a080061704b70c80b404f7d400ae038980005401cd78001c1fb12000183576f00006082b66100021c80480801fbb001d64802a0ad280001808010f100a2f0801a080085903d1b4801803ccec0004080392500059480f805f4c4015608096cb009c988588080078b048268816e019c24002e06810000180803ff100243080604094d000080801a871e7000801008018130017a0801e023fac00081ffdfc000601b24800600822e17000ff880040bb7400024080017f042c78801209740400320aec70010608015250024848008080076d0039dc806008016cf00eabc80169d663800360813df90026c48018080099b003eac801e,
  0xc893800160809301000d8c8042034de8000e08a041700001c80b4081ffe1000814803a0800377112ce08050080164526f980802208244930011f48044080156500300482dc01b4b4011408000e5b14e1480340a55ddf00000c802a0800869074b98803234e9ac006a0839c050001e0800e08004c1046ffc8004aa00f4000c084514f0004ec80720800b93026040800e07477c001808028d500073c805a02cd400016080090701fc2c803612c79800ae856b5400f2068188013c08017d506bdf082ba02e6f404b60f71b0001c08004cf0bdf18804208cc1390000848002081489900217080220800175080041b017e75000e30fa300016426ef4002a0809ce9000b10800608003b306b0ac80d4082c6ed0006a4800408003df1c8e1c804e0803f650004f8803e05f74c004604b030003808005930258a080160990057000024800208206950003508022080a07500018c80020802231001928805e08029050039fc809c,
  0x6308f4007a3f491800220804a3900087c800e080fbc5001e3880460800c4100393c80a206d12800ccb61c6000600800c0b0014a0803e7ce79400480e524c001e08034a50503d88028080b2a9000a68803c08002c50058b08032028c3c00b8080161b00966c8164111f8c004c0812565003c3c817008001f383bf34809608002773c679082340800c8304cee881d203e4fc0006088f08000607f38c006e08001b103043080120800c11003a9c800a18f5e80048543af8006c08005d1002bb0800620d0cc0008082ab0300089c800c08006ad0c8bfc800a6ee818006294040c03cc08007791efa1c805a0863f85000058804c08001750800241088e01001e0801fe1001b6c802a0d1f70004403702800960802813000d3480b408001151275dc84122a7e90000678b844002022c87400460805bc90092b88096080063d01730480023e2048001ccb92b00014,
  0x8001d3403134801e08000c5048be8803e0803bcb00f314804608006df03a5f0803e082de710002d480f606f748001e084e30b000064807693c66000e0167860008e0800a7500483c80ea08308ab0003908306301fa40026096a7800460802e190013ec802a350808006e02b43c002806e07c0140080a10b0020a48376121e6000060806817001e0c80260e40c800520800a1fb69124801a0800611209630801208000e301ca44806064d03c0054080665b00040c80840916f4100001480300800d3f01c1cc8028080153700ef9480480ac134004a0b6d5d700000880e20abcfc029c0801613002b6c804856983400be080161508b380802a08660d900009c80140ff61c006a0800fb50165f08024026fb8001e0803f3b0041ac804208003a1b3a3a880080802b6f001b28801040336800080801f8504866880160801f0d0461dc8080c243c4032aa29398028008002bd01a3288006,
  0x802225004ae480786839e40082080050b003948808601ac74004608154b500051080480800125043da0806e0cae040052080793f0004e081c4072c9800dc083b9bf000120824c0802e7f0007c883ea08201d700009c801208002e3014c10801204ca7c003208003710961b8801c080122b002190802c0800e6b00b638800609db1c001804e544000c080219702dd94800409a308700000c80144df9d40082180270003e080069d110a1c803008356f900004480360800cc7003f08800a0458dc00f802fb0c004e080195100a76880d86d77c8010804c468000492e380003204d534007606027001b808175330001408142028a7c003e08e0c004cc0d6db800320bb564004e081f8ef0007a8817a04d08c00280800eb7298d64800616eac8000608000c71bcf2480024c95980016080154904aebc80f80803bff001a3c801208002f5069b18800a,
  0x8005db01b6cc80660805e0d000b70800808008412f9ec0801008003c75a6060802a08005cb007ddc800266a088003408030d10029a080381200700012080063d007d74802a08001f3080028702285900180888d9f000098801263a454004208aa83300002080160800269086ed480504bc4040036211b38001e042e7400180e1134000a080078dd35d088042080018508002090142d50056080ad5d0002f880182e9e580018046d38006602236c005a080748d000398800cb263c00102080193300df84803408002f500d4648066081028f004458800808161a10001a8803001b7d8004608002ef01566c81e0080005908001cd02a8dd033e0804ad501513081f212e93c01a447894c01263103180010086c7790001f8800605b3a40032080003b3b268880301ec688005816ea68003008029830302b8802008042b5000f288004080044506849080300800515278c708020020270002813f4a00032,
  0x8ccd390000248018080a8e50073a4805c08015c102b82c80120834f8000c08019db1fcca0800a0807ba100369c81040851ddb0000dc801c4342a4000e277610002e024a44000e08002f534a578804c1e94e0000e0868171000164809c48a7440016080005908001150661210020b12860000c04e2980054967820002297eedc01861ef5d00198080024b032fa0832c02c93801b00814c75003808805e080023908006bb0097ed0002020a58000a1062240032199ab00070066b100012080156b27ca2c802008072cb001b04802a0805705000508800a08000c50271d480921f4d20003c0804369006d8880ca01a7cc007408200830003a4800408034ff006c248008080246b01f9dc800c081b26b000394801e0b14c0001209cbddb000014804608014590c58508048080489700a380818608004a3005bec81aa0fde60005c0800fb30084f8816c8a28b0052e311f64000c,
  0x80435704489880180800449080052f00b77900062cdf9c0036080031d19ba20802a663d8c0012080041b5228b88030aad5e8003c08000290a3a7080ae05eb6c00329955d001fe1d912c0004080333502e7c48696080052900996080260811fcf0001e4802a0f9e00001239941c00607db204001e080009508000b502eca100400800c2f2a192080a80800b653227108012a4a00c002c2f699c000a08000290ba780801e0802ae3013374804208000590f6240801e0818f2f001d64804aabc41000340800c610159a8806801ad28002208007610a652480063e85a800240803745000a20808611ece4005a42ce20001008eec000540804bbf008628800233f374005a7fb3e000280800481008bb0800802f180005208004936ed8f481bc0803229000bac834e08001670217c884040802a5f0010c0801050f1600008080011b0800493014dd1402a02665c001e05bc0000be,
  0x2c4f405e203cb0800d855b988002808000b5095868800608011c30457a480140829873000104805e0800b6f3b419880120803581022a94809c4a5f5c014c2d3afc003408012c1001c7480080286cc000c33e32400100802635001c148038080a040022080ea110002108032083837100022c800a08412c30000a8800c031740001208018c705406c8090ba69b4005c080097700d564809a08001cd00e850802a08003d701953c806c17496c020a080013708001b7024811002c080303b001408854058e20801bc01e08000949de4c800320802047000a648096044ea80034044ee00006056f4c0038080059500916c8028024e7c001e08004b1519498800e9ec3bc008e0de4e000aa0801ac9000e74802808001eb02dd5c80142a5ddc00220810a8300369080140800a750042f8802403746000220800d1300a89c80aa08058a300d2888030080010101be388010,
  0x8004b11982e48196080001d762000811c080099b02ecd8806c084990700007080120814a470000dc801608003739993608030081a7590012c0800c54136800d20828efd00006c809e08029d50051b8800c080017f0fd370801610563c0014080590300286c804c0d9d64002c08068ef01a47c80e4081c4330000bc803408006f70032c480080801fd304dd7c804c60645c002c0819eb30001dc82d60802543000a70839a34416c002a2eee280026080017f8bffc480280615e4002a0801a7b1166e88006080c0d900084c801e0df410000c080021d0081d880800800a1312168880f62d916c002e080017b066990803035445000e00808341001870801c1c4f5800c60a0d4df00000c810a06b158006a080012508001390215ad00020800565028a2080640800c070030d8800c080d387000540801282881c001a0a82380048080235110704880340803029049bf0800203fe9c00fa335418002608003350201648168,
  0x917dc000e0801343000bd880ea01e164026e080e90f0017b8811c04937000882cb4a000380f0f50000c084d3b70003f880121a7b9c001c08c11b9000054801404415c0004080312d00bfdc80f2cfae88005e0803991003c248020080089b66d83480300ec05c0016080007f08000f10dff21000201e9f4004e0801c2b00a3c080700cdfe0002a08033ad00057c8038320c44003c2152b400f00803419005ec4849c08005ab00b7fc809008001fd00be5c802608001011bf2208016080060702ce44800e0800a99006008800a2f469c0002084a1d300014081028eaf24003406d9d400c00802cff064a4c801e080156505716880206ef878002ea871f4003248e6a8006c0803103002cc0831008743c500006080084f97f0005a080d04002a080269b004238808225352400840826dcb000084803608012fd003030806e080128f1c0a5481541a82e400b0,
  0x2b8b5800508a04a80016111684005a39c6d80174083790008c084d12b00029880060800f5b027164811208025e100b3e88122027364001c027b1c0008080e61b00157c80480cb38c015c080116f06e65481620295f0013e080f25f000124804608011a50189d8809e08002f96f13dc80041b8b440006080a3a90014288068023978006c0867c4f0000d0802e67632c00023da770008408077f9000f98802e297c6c009068720403722dd69800180800233014238802c08003f50734c08052080bb970009848060089bc8100003c8078080fc0100099c821c080653f006aa4808a02e7a0001a630bfc001208001f7071378803c4a40d00046066dec0032080c1bd000520801608006d300ebbc801a0841f33000280802a09fc8c0024086467b00010c802a58633001120822a7100006c8026080044f006760800c121cd8000608003c7010f548004,
  0x11045c00460d86d801340a88e0014a080484702d97481260802cad03038080724bc9ec0004026f6400240801df50542c480360601e000067a83a4001e08015cd0300a88014053710001008c4e35000090805a1053cc00f8082898100055c8552080181d0037b8806408001c10222c0800e449da40034278cc40012055ea8001a02ccec00ee08015f7156f48801e1c20fc0084060804000602bf980018080020b042138800608046d5000ce4804a4758e801e008012b5000f888036240cec00a2025eb800043c3330004e080139d000e94801e086a3bb0001c88012080247d001d4c80f8020f8c014208000df5ed58084281675d0003008005d500277080280838573000480802a01a5d4003018ed24002419d334003804b3bc00120800a21174e30802e08005110201cc807a0803335001ea0800c0a9ad670000088058,
  0x817b91000330806e10daac009608000c108001c1013b390042d954cc00ae0b4516d000008801825ba5800e2080024b01ec8480561a5d38001682fc5c003208003293a8bc88172ac4fdc001e08002570eeb78800c0806737001560800e0f8c6c00660800d87001b588066111824023a080003504a24880b219a60400260e77b8005408044230020e0804608432d70002348032080236b004bb080701e075000ba080040700ddf480e60820f000840813cb5000fe882560800ab5036b6480d440a0d4000a0830ebf00006080500802f7500058080120809ef90080fc801e03bf60003c080ddcb00048880b40802f83026d40803a08013f9000f9c802a0802b7b09562880540ef2b00012033f3c00ba0800427004d2882cc080195b018f2080ba08038e3001f7c800c0802ab904be2c800c1020a4007c085efe10000cc804252458000ae0b57c400020800e57098da0801e1175240048,
  0x8004cf291fa8805c085345f000290808e3ae0cc00328447b0002808001854b0e40801a18af9c0028080007f08004d503bc7d002004555403360599b00150080020b03e3508022040aac005008003b37c2a24843801d0a400a00800acf004d04803208046cf000bc8800608bdf610000148040080b03f007adc80183530340054190ddc003006b2ec00321242b000120809f430001c48064080dab30003248006080051b19f7888030080ee190028f8803ebbdc0c001c739f5c001e0802309000a688044084b119000280800a08167810005dc8044091719900004c80182ae0fc00a60800de5040e78807208007570e19b48066d37ec8000e240154002804b75c0096081de000480800b6f01ec3082600b4830003408019930119b8814a08000f10b6db480ea9b1300007ea3a7b4022808001330bc16c804481f66400122670e80004080d8f50003008048,
  0xdb8dc001408025bd0314bc80ee08001b1014be0808050072004d40800ddb0010588040d2187800360265bc003827097400100801acf011e448008a139cc00a20602c80042cd909c001c080143b020fc4802a080091d00ca08803208231bf00024480701ea194005a08008ad033960800c08010252dd3c88018228d680042080113900494480120215d0008008003d1529bd080580b2500007e31a5d400120802d3b0019e0804e080121d0e80bc800e0b57080006080062b25411c80be08054e902ec20800249e7ac006408021970c9c3c802ad29a80005a080033b00f4448056080134f0019a08054080cac90030f88240080013700fed880ee05be5404d408247f30003e4802c08047ed000e6c8046051390003602676c0038080c047000194803603b63800b4060320001c0b29f8000c0800053080012502edd1003eb89fdc000a080001708003df16a401009c,
  0x800e71002ca080500800337099c40803008002591022608048a864f0001008004fd00a7d080200a3c36300001080e2080132d001854800c0eb35c002c3491ec002208085a5002a78800c08001b70277e080320805da300e27c8012080043f080045d00d0790046080974900acec804a0801511022138803a2a4af4003e0812dd300243880d007c3f8000e0802a550015d4809425a07c035c09d8ec012a0804b77001d88820a0495cc006c080009d08002b304dd3d00f806227c00400800925c0546c80020801e2500981880d60800517002de4800e07c7300006080eed50030dc8064080319f000894805c0a8fac001c052c5c0072080008308000bf388c39006e2f9e24001c0802cb3000dd4802008003e512eccc808a0b8060001244acc400160800d81001770811008001196c229080a6080164f004fd480c8108e8c015609bf78003006b3f800a208126410000dc801c08002e705a264801e05f1300036,
  0x34b84001e080008b08003370237310012081ec4f0003b480b60800f2508a7a0804802d35000060801933047cec80721731a000420800e2f03532480180800d8b001db48010bc714400207ab21400480801b8300268c807008015f7013fa4800605e29000720802a6d085fa4802608483a30003a080700808bbb00090082ea88124c0364262b3c001402b7ec0006d5b2f0001008043e100d8908014724b88002a2834fc004c09765d900000c805611f230009a033bdc00840b3394015c08000b31b492c802c028eac0012038ea000340748f8001a081ecc002a080a4d1001630804653f7b4002a16b9f0005a31d70c00aa080401b00234880d8080207d02b978801810190800700800139054888800e0813edd00119c803451cda400183b7cb4001a081c6d50000a0860c0801b550052b88154816ba0001808047830006f08048,
  0x800eef003780801a08027b300a4e48072080103d01a9f8811843b64800982c3f680114080a80b0053208082080326b000654808608054c5001a5085381078e000a4080c03700050880721cb3dc002808786670000548018ad5dc4000608001a52e6b18802408005e70044a0802408000df02f3288014080017504123080160b2b6c007a0805aa3002fb0802e020c4c002a08002f906c120800208032150021a4803009690fd00002c806a0801607002a1880060b1cfc00245f724c01b208000470d57d08036106f0c000c081333d000ba4808a0800517106838802a08005650745048004074ba400300490ec0074080cbd5007b7c800a2ddaa0002c01dc7800fa0801d9f019254831824f44402a2080485b0005e0817808005570c0390806201bc04003008007f717690c801e08005c96ae410805a0819d590012d4801603acb000120800175098f1c808a0802e9d0040f88054080041b0074d08012,
  0x67050000c08491800180800d038607488054c4d64000240259c8004208326930000b4800e8ad5f80024c793900016023acc001a0547d000545ccb88006c1f577000340800355ad3aa8801e080048b14cb8c80440800e75002a9480be0cea18003201e8840022080077300fc608012080568d002eec8012234768000c080005907fc80809654d4ac00300800c83065d9c80aa9420a000be081ba250001a4802a080ce7b00459081680800257391b00856438f86800060bdd8c001862c3f40008a161ac002803d2fc000c0803fad00287480067b8b380002083788b00049c804e0801393004cd8803c0807cf7018b6080cc080206900509880300804c670087288064080049d005460801e0825e490006cc807a098c90002a305c8400180565e400cc08030010367348084080229d002614806a0831e1f00007880080c5d8800f4,
  0x14f51c01f008018df247aac8104080118123fec4822e0827e270000b080160816a7500029480124c668000f0080501d000f60806e080091d002dc4800c0d5dcc0036080096b01fe408046b73384001202a1b0004808000c71755008018616ad0007a08002b30489f4804608000c5080025f013a11003e08a66c900005c8042031630009a095a40b00002480c807f72c00483e67f4045008073c9002264823a08014b70013b88004080010f3ed120800211521400a615c570009808010a300922080460801525021294819a02f2a000100815c19000180801808295190001b08008080177705b7c080181c08b000060806f3d01b88c805408030b902824c80280bed1c001808360110000e48084083a24d0003fc8072ce6550000e081b569000364801076afc400e40a64040098080116f0013b486ea02750800cc08126f70011b080f60800ce504772c8076053358001e083d56100027c8006,
  0x678c0c02e208000fb08005fb02ab59000e08030c7037aec8028027f84001e07c7d00020596950001cc90048001279c5fc002008007f7a4a4dc80461a62c8002008003550046888018080a85f001f488054341f500012080c92f000f1480700917133000024805a06adb80002148f1c0006bf3308000c0804e3701c4f080521d5c5c008c0800665004b5c81aa08029e9008020800a042fcc013810565401e00803bd10018cc80380810dc004c080022308003ad007765401210001fd018390851e0804c99026e048060081c83d000ee4806408018850e889c80020800cb9039418809408092210006c080200f5000001808428270003d0800a08001cd0094bc801a080013700d228800a0d875c000c04361400120800859969a38800c05526000024ecc4c006c08303c10000ac80f00801139086be481d809a6bb700000c8050,
]

theorem S0 : RSFrame.seg 52065437000000 52065437997634 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010414504504515515511154515555114514554554554555555155554515515555155555555555554554554555555555155554555555555155555555555555555555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555155555555555555555555555555555555555555555555555555515555555555555555555555555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065436991808 0x0 D0 7543 = true := by decide +kernel

theorem F : RSFrame.finOK 52065437000000 52065438000000 52065437997634 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010414504504515515511154515555114514554554554555555155554515515555155555555555554554554555555555155554555555555155555555555555555555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555155555555555555555555555555555555555555555555555555515555555555555555555555555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065437 * 1000000 ≤ n → n < 52065438 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065437000000 52065436991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065437 <= b) (hhi : b < 52065438) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065437 52065438 RSData.cov b hb hlo hhi
