-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065235
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:42:32.56347+00:00
-- url     : https://prove2.me/submissions/b6719be0-48a0-45a3-b0b3-5b63ec5c27cd

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065235. Every even n in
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
  0x4616c00046061794003c0ed9b400569405d000ee080113900e1e4805c04ce940058048fb40006075fc000240702a800bc0803ee1000d00802408000bf01ca388016080080f0a76ac80320801ec10122c8801810f64800d00c808800564309ac005e01c7d0001e08013070051b48066080011508002870104e9000808bdd8000c08f54000580800167366450801e08015650039248008080224f001234801c87e9f401380800427043c748840080003d0601748138081ab8b001a3480120807dbf007128802408c1c0001408048a103d5c8800651c314002208ca5f5000018800c25fcb000320800a75005a8c8004123a440012080010d1f81e0804208193ff0016a4801e08000bf044820802c9c29d8001e7a7e14002847b50c00083ad0a400121409c8001e06ee04001e0800067785fb0c0ae410524000c0806db1007ab49632,
  0x344100012095d1a700000c803208003df013a78800c0831a7b0004f080040806a3d0005e8801e0800551003dec8018084efb5000144803c82ca04006e077f18001e08016db00766c80240b95e61000004800a3fcbd00042089d4a50000cc808c080aaab003e14802401f5a400300ffa0c00f0080489b0005ec81e617878001de277ac40062281e00000c0802f290493d88028030ac8004408006410068b082940a7b48027008005d1006e18800a080be7f00050480080801ab903b53c802e0995b8000c080218500ba90802032d850003c0653780028249d68000c082ea51000390807204ac1c000c021ffc001e4aab2800620ce944000a0800e1d008dc0806808012fd01b8b0801608021a100771c803c0802615002d84802408d43ad00003c80980803079000784800a08008dd00fcc08024c00c48002c0d17a001780d9a10041008000ad0162708168,
  0x1fcbc001e080020b0710a0802a083a23d000054812808006d90fb6e4853a0801c4b0022b8800402bf8000300800841028e60802a1a856c003c08000137d0664804809ed3c005a0800f4f002d9080780800577008fa080800d9d200010044d0000424e16bc001e088d40004a082e06f0005748016060180000c080605f013bd88012080022d63261c80300801541001e5480320800b470081808006080442300083c80820800335360e1080aa08009ad44abfc80780807ed30040fc800a033378003808035b7068fd880040e76600042080285d007a94800c080009d080015b2c41d5008a080283f069ff0800c03bce8001401c19000e20800b7b0157ec802c081b4b7001ec4804c08009f50bf9c4807208b3e4b0000a8808c08022e10b6e008052080662901b74480320800fbb0cf0b88100083e69500007884ee08002ef03e03c803a03f5e8004808125150012d8800c0800199150000806803493002a41c71d8003c,
  0x80038f1dbf6481661c3f38001497b2300018057f20009408002650697f880fc020dc000840800b93005268803c08024170d56c0806030048001080806b2d000210800e5b8c94001e0801d95001028807e06998c004c08026b30dbaec8066081ed0f000498806232e31c00220802b13012ab0804208018c11f1cc480080964dc034e08014a1049a8081a20800f7f14772c8140d7dcd400101a2ca4003e024220003c080a6c90002f88046080353b081024803cb8c824004a080871f000bf08114080006105282880f00807f31001108821c031c9000042d6588001206c72c0006080065b00ae48805406f330003e24d61c005e08019db010cc8801a01aabc001c080100303cdec801283cd18000c177bd000c620d4ec004a080976f00175080a808000f1181ca0808a080136d01ee24815402ad14000c080973700d704805c661bbc001c,
  0x64cac0022080082100271880480b7ac8001a080042d004de48018081ec3d0000bc805825725c001408108c100025c802e3dc4a000422b20e400180800aed0ebac4806ea76f90007808002a102c9608046865cbc044c08007c9001e4480d8080122902d01c804683da800018080236300945080ce08008ef0c4d6c805a0800a5702d7008012604bdc014213ae3800a4094a44500001080d20811bc700155c806a1249c8002608005090b8c648012033ab80016080269b003204802a1e25c800181b6fd80014085f1170001308016081538b00155480ae08099fb000e2880380873e050000c880e80815a510018488164080f047002b408004100001d19b708805013c0a800f60810b79001c1c8010080265901eeac8018080037301c704805a019968004208002c50068ac806c080238f009864807e0929d0012608002230d10dc804890e01c01b8080009d0c6c94807803bf4401c8,
  0x8017e90685b8801e08056330002a4800408421570000cc80cc141c9c0050080844f0005bc810006b46c000c080092b0199ec8002080026908006c5006431002808032b30226e08014c633f8000ac1889400aa08003fd50bf1080e408c8e8017208030d70008ac80200803e0f00405480662246f8007808001df0c3388803a74d1740024080022dc82b54807e27ed3000ba06c624001208005ad008d4881b8b142c8045c0800b29003ef08022867b4c00540627e40056067eb8007c08016c325182080021c931c002e080010708007f701374100b64951cc00164ee2980014808a80012008be207000040804e036434007008009ef13692c802a076170002417e0f8006e0ad7140084080107300230c800a08046d300a170807e0807a270002f4807e0802dc50aed98800e081992700016c80ca06772803b608002330aa384809a08009c700274880060471e40008,
  0x8889ed00003c8048087016900009c80b608000c507de3081e0080045d035a50802408d658011296cd2c00ae0806cc70091f880382c645800c40806f170051908018080a931002040812622049403f808002a100fa9480542584fc001e08051c1022fa0801008000fb077580802408044ab0115f8800e082357b00023c800412e42400b608093b3001c4880049ec160004430461800701fb9d8001a08001e7070864801c080015101de2c80380802f4b00176c80466f3cf001220806b9501770480f64002e000580801f750162308126196fbc0014080035900a714806a0800b6f14f7d880ae08038d5007944818c080015b01806c83380816abf001844800611df58002210c22400740805e1301cab4801608002e70a4e2080840811fff004278801a0f1ab4001608032990007088054c7fb900006ab0f5400c2080bea9002ec0802e2260140044080c8390013b482ac37f82c00de,
  0xafc7ec003010937c000c080001f204f7c807008009d90127a481fa16bbc8024a08045c70055a482ba081e121000080801608006bb00234c804243143000c01e7fb00288623040000c0802ec302c6b8800208325c7000724801e0814ad30029d880720802e1900610c80546fa4a4001c08002e303438c80080801c3300bd1c801e08059f5010918800c08003050701c080540801f4b0045c880100800d2d03cca880e4080004f080013308adb1027c080b8bd000b58800608022ed03780c80021f3b680016080341b000e1c80063b907000080eb3600042087d29700002c80720806901000ef8815608007c3005adc8126080017f00f680831609aa7c00744e253c00d20801d4109ecc8802a08005c9080062b003695003018743c00362d5c1800060803ea100049c80640844c5300003c800e0802531037138801c0f6d8000020873fd300016c8010028104001e15ebe00008036310001e038ec40034,
  0x41bc50002402fb98001283e044008c05e4ec000c08320830006048004491afc002408003050800503013ac5000808048e5001d2c802e32aa98001450e1b0007c03a87800549eac9000060800a850adcac806e0802a8900ea58801e065cbc006a083754700049880720802c0f005c7c801a08000e9165b6080100d7dc0003608699c10000fc80800a09e4001c0814f5d00288c805006e21c005808001af08004c10217ed003c080019108e80c803e0800097105ce880044851900038089513b0000a0800c07830801a2542b44072851508400160801c990070c8801a021fd400a81bd4140018253cc4001608006d303aab88054080017b08001d3109801005c08000e311e3888096b163a4005403b8b40012087ed61000070801c08000170800185cdc879001e147abc001eb3fa60006203d31c000a080015126fb98804808029e3000f78802a080bd190007148008,
  0x8003b9021588803c08008e9143a0080420825e9b0004ec800e08000fb018aa0800408442610000d88006080363505c76c804207636800622983fc000a08033fd07587080540873d800380a59c45000008845a1207a40014619f64006a080014b261d98801808001c90539e8801a10ad44001010d6340012062580001208088210001a4806e2ad28000220806a3700b124804221a548001202a7a4009642c7f800540801c2d02a54080508549600070471b4000740826fe9000118802a87133c00120800425659e6080162b60d40020360064000a08220ed00012080e4080006708001eb0a5859006e080b32d00032c806c08036d10110bc814408018f500181480a605ca30005a0801aad030d2c8012091bf3d000048802008005ad013268807604c29c001e08001f3080029302aed10126026cac00d40800be94872dc83a00801fe10377ac8182080830b001078807c0806db10068a08048,
  0x23656800ea08001c10450cc802c448124000c0801517002b34803040294c000401ee1c003208000bf0800161022109010c01c20000440898437000068825c0b5bc0001a08022e10055548006131f800010080008308000a706a8610014089316f0000288036b86b14006a03ed78003e0806ca9002d1c801c08065b900065481a6263578000a080124100d1ac8030080061f5f6a548032080c9e300046081d808070bb000270808008028c107927080d6081d47300027c80f81e76f400d025899c0018080095f1b18b480781c461c001a0800e1d0515e0804808001b100a4f0839a6f1fd4000e11ed00001e080045d82097c804208003d13c12408004080006723c89880480f27d800aa7ad71c001e0b36c80070080153d007a288012084b6d700003c8008080464300052c80b808030fb01812c805c0cd20404b0032bdc0006135970001205634400662753800004,
  0x54db2800360806faf001f9c802a080035b05ad28801026a5e800120800829036474803208001c1008b90802a02a134001819a0fc0004080013702b404800c086ce3300003c802009052c004e069190000a08046df01a7848014028ba40054b732ec00460806d7f01fc80800e08022e5002714808e080011b08003ad013e4900ea080b69f0004bc805a67d640008a08000f108001eb0665ad003c0d4de4004208139d5000150834833a62001b00378c0035c0800aa9015518802a080263b00969480060800cb96c18e88010080052f005aa8804a1dc2dc002e62e9c8003284271c0030084a4970000d4802803cf6c00260832f9300057880180806553008e788010080008904e4f8805c4ffc30001c26383800cc0800cf10046e0805008002ef00b6c0801c08584ff0000d8811aaa1444016e080006b0444a882520804f7b0183b481b62a598800140803865007f4080b408036e30015388058,
  0x6789b800880802ae304e0a8800e08f6fb900002c801e648a300028352b600014072c08003a26f9940098080119b001c3c803417bfbc00123e99b8008c022db000160a6818d00000c80120800e5d080220800602c96400500262e400cc0830e2d000224805a080041905c94881ce080017f02b2d481b408001e7a6dc7c80f8207ebc005e0808be100277882540804ac30004f08220082642f0001b080083938c00016080078b14f9f4803e080a301000538800408004cd01d9d080ce11563c0054063c34004208013ed01458880463956940006037f5000841377a8001e1b76ec002a08027af0042d8803c080031d01e4e08012082011d0002f480020354b8009c0850c000220805345003a44801208043e1016ed88014812f500034703b78024c080016f016830806e0801b2f00a88c80ba080094d0093a08546080071f0026e481ba0800c89002b208044,
  0x2fb1c00129aee30000c0800125036c288060b96c1800660809b5100274c80160cf240004833e130002c090068002808040910189188006080019108006f700c78d001205eba8001435b1b00046a66884015e26f0780610080094d26f8f882881675f80006080109135ee24801e08022f7000ed080360800c610014c480020808837000b00801e0801aad00f89c801e19dee8002408018c10107c080120803f0d0111c4801808019931f05dc800a0801445001e18804408027550005f0802a0817ec30002b4802a08666800062627e4004608022e112efd08002065adc000684c4000034080156b0093a8800208149d50004f48016029688008c034a90000408006c51311d880843a854000680210d003584a22c0036e7dd70c01ce118e880076032874003859a0d400100800295acec0c806e080061f0133d080040e6b380008,
  0x1f05a8002c1a10e0001e08016d3001a748006101c7800660807cf700786480b8044424000e080006b1022c08024080076d13566880400846d800d20804aef004d04800e0e7e180042120184006003a664001808010c1058634801608091bb000258801403be700120080bc3b008e70839008000f11e8b1083600800755004f90808a080380501e38c801c080006b0714e48018084cf910002ac801e08c11b7000018800e08024cd03c0c48004068304003208000650e5f308058080434f005be080300801d09076b0080b008005d56558a080360bc37bb00000480469e791800b408007d3003540805408002a10bc41880300805c39000438805c08005cb0cc580805824879007ac80cf680024080007fa9b55080b808e14000500801945000b20800a0904bc004e7eae900092c2503c00180f7874000c15e91400100815a21002b5c803c161e44003e116f30001e,
  0x5566bc00301791cc005c08006b90056cc8094080dc9d004854802a083c4130000f0803206b4a4000c08002e7016a0c804c0802239015bac801a080078d006028806408052eb005d008032080092b016e6480060802add000cd080a00802273002850804a0800c6d0012ec80301244e403b208004e114f38880d80346380554087d0cf000020801e05359c002a129e900054244cb80004201720000cb46f1800022fc02c000a08001cf00fd50803c080271900673880140800cb52bf3d0801c0831a2d000078801e087cc6f00003c804a0b23ec9000008801c17ed1000480fd8c0002c080095f6cbcc880160800aa915b18480ae080726700ab60804201f98c000e07b040006008005cf1d0d8081da0808d3700a954849009357c03660806b95000f6080843f00d8002408001a30181508012082668f000f5480027fdd98001e08001df027f4c80120800a612990d8802204f35c0006,
  0x883e401aa0d0d60030008001392c186080e4019ca800c601dee4000a0800a9300a30880720800dbd1a12dc80260800097083978805208069650003b48030080002f18b334808c08001fd083a7c802808014bd042504801eab2ca00026080d6870007fc802208000ef037a10803c16beb800ce080031d026864825808182b700038c807c0813ea10001bc802408020a10015b4821882d24c009a080549100bef880aa0ca5a4008208032770136b0800c080263f00d81880020c73c4002a059b600022080a937001434801a08a174f000088806a084673b00038480543d4ae400960800043042f0080680800fa140157080163946440030080074f0e33ac807e1cb6180086080065300a6948054084ae130002148046038a4801a6080a4ed009454802e19adc003420803c5b000ad4808a0800d3d395298808c0559f0015c080017500aca880ee03e9ac005c263c5c013e0251780052,
  0x8000ad02b27c802808002510121a480120803bff00159080482b2fc0001a03f90401600fac4403b0569534002208008ef001a8880180c6558003e083f11b00004c80065ccc90000a08001df0a65cc80300804bb50082a4803e08005f305a500807c8e28880018040f08002a08004bd007c74800c0803f4100123c804e08011e701707081f80800dd3007ce0824808027d1006430804c0800239009ac880143bf890001202bdfc0024080061118eb648024080095f1039cc804e080195b0083c0801e083d0d900013480b413b91c00d2498c580046082036b00144c803c0802e57018d148026082eb130000c8805865e0f80086080283d0265cc801608d84001800801a6b01ca4080a4081967b0007188166044304001810cd94001403a3b4006008002ef03b074802a0affc0008214e7340042080131900a4b8800e0978bc00880800443018b04800e0801ee3001070807e,
  0x4e5f4c003c0804b1f0004d4800213118800248a944004f0190920001801e930003622f9ec006208000f172bf00809008000df02cae0812a93918c006e441df000160812c25002244803c0800d0f1cb06c802c9c734c004627835801fa5e80dc00fa08015bb117cc0808a0805179004bcc8002028f5800120800133080041b0271050058080a3db00119480320801fb516a35080640800a973cdae880200800d8101d1688006080112d00179c800a08002593250f882000802cb7009bc88094080044f0364e0806e0675bc02ee0ca048018611c1c4005e1638600060035be000240800773006a38804a08000df08002570290b5009a0800f290288f080746ef4e801ce02ff44000c08093950003ec80be08021130078d8804208133810001748086020f9800100bfda80020080017b088e28804003088800120edaa400f208201ad0010c0802808b3bb50000308116,
  0x80010fa07400803e08002cf0215148022080013d00b4c0801e08000e9080022314565d006eb93c48007e355ed400a608048ef001fe0842c01b858001808001cda513c880b60804307000db480786896bc001827727c007208c112f000068802e080371b06e03480321a92e800220800e7d01203c80200c22b9900000480cc0803a6d02e87c8034081c0790001a4806e080050910bb48829808008050d98a8801e0e0ab40050080074527958c8010080273500cbac801e140820002609bcec00f6080548f0066e8802408007277f12a0808a08d283500005c80820800acf2f6208802a413fac017602d658014e08012af00429c817c08001c9080033d00c8cd0028080078b04f4dc800e02c9c800640b3ac000aa01dbf4010c1d397c0008b15434000608002a5080052f006da900063337040072030d28000a0856dc70000e4804e1644a8003e7a020c005408115b10001ac802a08008ef0082a0808e,
  0x800293005760800e9b0f44006a095c57b00003081bc01978802b20800ed1115af483121867b00024d59df800560bd2a4004808006650dbc64801c01e924001e080332f0047b88036080002b080064705fa250014676964005a075e5000542fb618001008c6e5f0000188036036084007408000b30382cc802403f8a40012036ea800780408e8008e1b09cc013a0800b6f013be88018cdfa480046d3e5c4002a080f1150008e880205a39e800421e614c02da3ceee00032363c5c033a419e680038080148d030688803c236860003602117c0042080010d02f3f080be08000c5080011501f6bd006c080146b01cdac8002080144d00eb78800a0800595030e1c8008080158f016dbc80160804d510137b8810e0809aff00fb7c81ec080031d00a674803e08009c72ef138801e34a62c003647a85000220801db702ff34801a16d588007c,
  0x8005091b086082880801237006130802a261d24006a01c698007809b010d000018807e0800c7713c49481080819d870014f4802a0874215000078805006957800720bff6c008808044bd0003fc80e60800427898c58801671375400740801e01038314802a01dfb000a20216ac007001b2340026090724300002080823dd52c006c080d141000a8c81380801aad000d2c8494aeaf04000606b120001260131c00a608026ef0185d0806e073cfc008a19250000100523e00006080285d0e901c802408001c10851c4800c08025190013a48062d73ed0010608032590262448098602b7c00b80e7c9c004a227a500048080008b020aa080360bd6127000004800a08016f90064208078b612d0001408bfd71000058806a08007eb10260c80060800e1d005b6880140800acf2047c08030095aa0004008002ab502c208008080132d142670802a184f24002e,
  0x389e54007006f084009c08013ed01b15c80b604220801d408836870000a0817e080329f00366c806e01efe800060832b1b000664802a08004930465c8800403486000309a4b80002a086f439000024808008015c1000fac801c08000b52538848054036c2400320827431000068803a08310c700063c800c0800f310031a4801e080afbb001ce080ba08d1bc008c080d62d00053c812627d928004e080079d0022dc80c61b27e0001c1204c800660805e5700d494808a0807e2f00040880421c0d4c010228c68001d60802e5b0a867c839a080a0d90040e0806c080363500085880f80914b93000028801c080018d0919e080240236280018aa9fb800a2100003566c9fc800e4d8538001008026dd00151880080a0d08007846c3e8000c01a950006c08373a9000238803c080036d004540804624996c005c0800313005794808e08006fd03df20803e0576ec02e2,
  0x8065570036cc800c0ac35bd00000c8090080016705b17c80860803d1f00287080d2032fe4004825424c00c40802eb1005ba4803c7a19e4001208146030006a88038020b280096080d315002ad480460844aef000090802408007f70b9e38801808042b50017b880060804c67001284801e080003b0654f080120b2614007a06d08800f008286490002f881de08049e700057c81281a4a54030a9fabd80084366b70006e025dfc0036171b18001808002e308005b3007959006008006170140a8819c08000350800053058201001801c830007801bae000421e4614006653c310005c080078b00e9d880360800aabc0757c80220801b37007c98801eb8434c00200801345008054807230884800400c77280050080013d0118d8801208005c900a21c801608009f5123fd88006080398301df34805c02ad3c010208005f3106ed0817e080ddf50025448018080b6a500015c83444a8d3c0048,
  0x806b0f00c48c805402408401380801b8306d70480d4d4800c004c04c7c4011a080002913bd20806e0c3ab4009a08070330160b0803219eb9c00fa0800b1b2e2978831a17944c000c080e29d0004c4810211dce8009a080892d0005ac801e0847c8001208011d10012fc80120801a93053eb0801a7f6b8c00be6d4880000e08068ef00a13c805e0800653012ca880f202552c00d00854c5b00026480b6080346d000788811414f5f0001c080388f002d4880500624880006066bb400940806343000804807801d9f40006090836100004880060d125c004404c9fc00280762e401160801a3500a9d88154095b5001340800f0d031dc8847408080cb013a80800a0800c310e5c8c8024413ff4003815c37c00901713ac000608000b302a3c8801c0e39700068080161300ad8080c43e9fe8002408dde0d000030800603eae40048,
  0x1cd4cc0038265624000c08001e70379cc802a222020013c0413e801760804d29019ea48046c132f0000e0800a391f44d48232056a900120080013d01641082b20801655000a2c80720378a8007a64027c004601be880054977400000c087bb3b000078802c0746b0004e0800af30707cc801c08001751b984c803205a4d8002a080061f00dbbc808a06f770001c09e8357000018806e080157f003614805ab191d8001e06ecb4000a0801a0306ac3880e0080083f822758801c080009d14a9608356080040706688480420808ecf0112108022080263f0037a4801806711c001e0800b5121e100802c07b26800241071200024029cf8000a14d114002c080013d020b9c80784fef74025e020600009a0806b9f0002f480023b04980048034fd8004c0ba120005c02f0a8002808007d3041e38802080f2d80016,
  0x802f4101204880a49ec8f0004e7e120400121c57f0006422102800020800f0b16298c804c0b358c00ba556c380014080b377000f10800a080458f029d6c80b408013af020dfc80143349cc00a00800727139044806008a8f5f00003c805a12b8f8007a93ee6c00240b7d9f900000482580ef69c000c57a81402102e65a4007e08014d500bee883120d6e34000a080030505a00080140928b750000288028080002b082a28801e0624e4008a0802b3100b0888018080027706e8c8802a080078b462474805a0808609003300806e0800b93151acc807608084f100337880620800b470274ac809608000c720ec48800ac96c24004808035bd0099e480fc08001193c25ec803808001cf00aa1480660801de1004bd0804c081fb7f0002e8802408008dd027270805a0800cf1002de4801261402800062ea1b4000c080f503005dfc806e08067cd00197880286c3798000c0800fa10143d0802a,
  0x11ba340008080299b0008a4804215cc38003001cc18000c1586c00054155d6800a07a0298004a08104bf00306480760800aa9066cd880020922f4002408018d70049f4807809c7dc01ae080121f1ffbc0843883e1d0004808001c18343c0800e04f42c0022039360003e08003370243ec807c13ec5400860965fd300002080180909327000010802a080010f03ba1c80902652bc003c080004308002b313b675000408014330083ac8044080445903d1e4803c080d463001f54806608034c9024cb0801670a64c00180804f6d01cbb480660800c25011e68807808006d3008958802c0806e450031008030d9cc6000de0f596c0096080addb000268803a0423cc00020800cfb006dc08042080009d02308c80660a8eb00028080134f020460852e08004eb10968c803cbc718c002c08002870071e480241c702400465462a0002004f42000b4082204b000e3880a0,
  0xa7d75f0000088028080273503b02880327b6cd4002821ca4400361cb168000c032760001a358bbc0034080071300b3048020090006900005c802e3aaa48007a20848400122d54b00004080050342ee68804e080032b0065c4800211b2f8002e03c8ac002a080033d05a0a880788da2d80066080093500ce9480080811bdf00268c824c0800a7b0060f480fc0803be1058fcc8024208b94017411c7f4004002b4c4004e08002ef07e6908006019efc001808005f3108ad48008080033d12857c805e08318590000d88030080479900046880c621b7540012081855f00013880241d229000927de0c4018608027370041008108558bf0017a0806a8700028482aa08052b1002b088030080055101dd788024048c0000060805e1b01787480780806c9b0066fc8008521744005208009f501b6f082c40804c79002ef880d203b2ec0024080138b0a68e48048,
  0x80170900b52c801808112eb0006e480e453184c0006080008302dd3882c00809917000268803008017d5002828800c060b50003450d2e8001a080066504dc7480e8894aec0030080089f00fa1480540c753c00b008005ab12a30480d208001b7538d38800c08006530091608076151d64001e0d2f78006e0800fa70070e480b2080392506d2a88032118b440108080051b00842c829e08056390062b881d608000c7080015d011d0500060800161136e708096080a4d10037fc802a02e09000282dd200001e32e86c003208161650015e0800a08004eb003ad480f808002cf02aa84804c080204d04e18c804e082973d0001088066110eec000e0805cc30079c080c4080040901a86880d808000250800029346369001809e5f8003069c0d8000c08021c70008a0803808026c30009b0802a0555ac00a2080031d051f98803c08022250f3da080ee0526bc058a080092f3a5e3081ec04a5b800ac282540002c,
  0x80e74700651080265013c4004e0a7d82500000880728112c4002a4a0890001c0c6dc800320800d0300553480103aa7e402a20429100024083eca50000688054053bc00030cc6820000aae5c7c00a80803dcf0027b48020081dfc3000ba480220811f39003ac8814608038b700071c801e1f8970001608288af0001d4804e08003e55cb728802c08070510002b0807608169b100129c8012070f8002dc1bb328007802ecc800f8080078b20d6b880400800f5b00aab8813e08018490021cc802608044a504f7e080301000011c0944080dc08002cf01b2588174080005906c2a08176a681e400241b15340066080032921e5608052106f740054093aa4002c0800cb500139480120801733001dd88046d86d1400260b1a0000ba08062d700056c806c0981ec01680e390c00121444c000b2034cd4012e08000670cad00812058d44000ca,
  0x5bb0c00aa080215b04b23880580811ec900016881e0096f7800200571a80028081ca690009a880080800a8b776348803415fa20007a0802735010574804009a2d8f00000c801a0804dcf000bf88658341ad8000c405c90000e082c3dd000074807208341870003b0800a08023d506c6cc80064822b0001203f42c0006080016116f1a0806e080154900abd480640fafbc00860bc870000608001df08001e70d060d006675d7a8002a8c006c00460b9328006224ccdc000a2ad6e001c4020c4800060800b8902359c806037556c00120800fd3005518806c2e74d0001c08004630104e88050080adf5007028801602466c00542a9bdc0042080006708000d306306100080800665004a90804202e2640036dc08e0005a0ca0dc0064080064d002e748122c2782004d80800d3f03c57080060451a400441823cc003029cc140016,
  0x1fa4c00c0311e4400bc08016551989a480a60802a650028b0810808002a101470080300803bb9023820800209d78400a8080074b002a948022148b78000e0872cc0040080daf50020dc801a120058004205114c002e01b64800020800c6101cae48012080d89100479080820ca83c000e0849f2b0000708096080120d00290c80a82264840318a2fe0c04680824e7100029c802a0da8c0002e1501440018080058196bd54801208001334d4e70803c08006c50046f880120800d8b76a30480080c799c000a08001df0124b080661205340188083fe7d0002748060080962f000dc4802ac49d2000401a02e0005a08027b3005364800e080fa250003508004080023908aa38800608000fb01f68c803c0800f532611d48072080236b02d3608042080130d001fd4800e080040701df80801c045858003008012311a1e58805a5cd6fc00362eac280024081952b00018080ea,
  0x80ac930059dc80140800c0b05fbb4808a080006b225ad880a002a648004e08015170e2f5c80ba0800da30025c88014080990d000490801c3454c8003e081b39500010c80105cdce400082a0ab4005aa1b2c8000c08068990006e080520800139080015d00db8500380bf3fc002808023b1005bec803208155dd0001e8801836e888036c080326f02f1b0834e080015b01550c8198080b71300853c8096080a24d000a4880c408000fb08001a3023311002007b9d0001e08008bd1d77fc80161309f8001203b0c4004e080018d80ba5880246f3d20003008000e301e6c080020bd5cc001c0cb0c4005a080011905f8b0803e080a27d004ef48010080358d035034802a0fc7e000300801159000f0080540b73480042080022d0176c480120800b6f05a99080f215b68400a04cbfe404080802635002574802005d9ec00b208016bd280188803008018b30152e88002592264003c37d8940154,
  0x5137980006c2a4d400120800d7900f378800e080c277000b44801e08008ada99100801003972000d40810d0f0022d880583b46a800cc29f730006c080033d0800427007ff90068080009508000e3309489006a080077908d66c803e0802e07000b3880520800d210018b480a41b49e400060242000004080e4470001c8842829bee8026e1ff68c0012081225300028880060804e8b0009cc8024160d7c007408008f510fbbc803c08023c0012080074b0c5dd080c402d318004408000b3080022d015141001c0243d800024e339400a80fe7f4018008018490e9c9c807201ded000640800fef059b388038080025f5bcac8803a40a544001205d48000540808927000af88030170b98000c08000fb06f4208012031dac00b6c43250011e080002b080023305337d05cc089e6cf0000a480be08001f708003d100b28100920802d65000b2c80520838893000048801a52d5cc003c0800dc70d30648004,
  0x15a2d00082157a64013e08152630004b080020803cdd0005748058100052904c464805403135c023408113950001bc82de0803eb900c29080d80800c61006920805e15708c000202c320002408001e7062368800a080011525ae2c80447650f4001e0804faf001000800a03111c004208191ad000588801208004bd080069d0057250012080031d08004fd0050a1005c026a6800120800fef005e2480dc080fde5002c4c80620803a1f00ce48803408001250ee3e0801e06318c003063f39c0078080071300375c803e080307900fd48801e08002090191cc834281d208041a0803c89032fd4817a081d7bb0019d0800c080f0e3003e988064087e523000150807e081b5f90001a4800c0800269008064801a08009894e26c8802e08000952337e4801208013f32aee688048082a5ed000558806202174c0058049674009e0815fd9000268803408258290010e0806208022a300ed34802e03f000001e081dd400120506a0000c,
  0x80011508001bb07c479001c08000b50538e0804a080cff100716c800402958c006008024670009fc804e080267b0021a88074080067f0fe140807e01abc4023a0bb610040e0800419011d7c80c60800191079108806601ef34003a0800445073938803c21e0d000a41a52b8004e02102c0070081177d000ccc80546a3bfc000c0801feb037d34809008184c00800800e95048cac8046082740002408009050dd0e8800c0804f87001c2080260796ac0022246a5000620803dc101039c801c2a774c00b40800c11179fdc820a080001d24565884580325d801021af32400126e3e00009a08025cd0006fc807e08002e7013b30805603d8bc00069a314800940853315000090809c081fa330002e8803c0802875001d408038080678501e19080307f3df0006608006c50024f48030089f3c500007480840800d79010c0c80282c5ca4001805628c003c0831c0d00054c80da,
  0x664fc0052080092b7396508030392370001808002f9bc63a0806c08097eb0020588048109a8801460854d6100009484fc089c9d3000024805a080010d193bc08074080028100c2d8804608045af039e7c8152c84e6800180800293068af8808237e3840032074c500016b62fa4001a0800d81015e5081720800f592dc33c801408002f508008cb004c7d006c0807393003634801e0801945003950809a032634007e08000d31c15e08036080103d003b3480245dc444002a080011b00d36880080800c5f015968801008011151c5dc880444fad2000962641f4017a52300001623a7fbc019802890c0372c18f88011408112a9000500800c081aaf1000aa8804608029e902136c803c080011908004c700ec9500060801fd3000be880661874dc001e08003b3878f70802a08003f500f594800c06cd140018144b0400500801bd9003d34817438c50c000408000a708001f3020575001208009c7005b808014,
  0x80158f01b0a8801808008710055388036070164001e08079f300081080ba03db9c00180801fe114802c80ba0803e8100058880cc0815b330018c0815e6585ac000a080064d0042f080f0058530004a70568c00160810aff001110801e0880c9300008480600801ff30177b481ee0800d130011d88342080a29b00582480720802593000770800c0809a7f004b3880760800cf100114c800c21ea3c00c80800281080035500d1bd0040081762d001fd4808c0800b7b006ecc802213b0d800247f2b40002a080022d08002a102b2b500620802d4301d22880420ed9ac01980f020c00060ab55810000088064028260000c6adf880054080992900042080320802a010010b4807c041394001e080f50b004ed8802408001fd642f00800608019b1003e94800208039e506d750800a27e7e400020807621001c788022214a34004208b5f0000e0801fa500086c80044253f400d8093f3c0006080e09f000450800e,
  0x1f0c4000405f6c40042080d531000d68803c080002908005d506e401000c08001d3368148800249cb94034608026ef005d48803007ffc8003608000adc7422c800c08004e1017a5480260800d8b001058800a01b39c0008081a75900008c80540803ec301a3e4824c03ac4c0300080043f01668480640800f4d001be4800e08051e30302e08022844a9400180810b83000eac801e080010100dbf08006080068500329480ae0805107001bd8800204d5c4001008001af08001eb0de0e5002a08007b575f630806695fdcc0068019f1c002408037a3003244805801f26c006015e2ec009809e2dc0040141f8400620f13a8018465838000c2080d0e7000f0482b20802fc30005a8823a085934100004481f00802069029acc8026026de8002a5ef40c0012085a5f9000080805e0c6894003e0667b8001c081189d001dd0802a6d47fc00620802309008bb880242a80300034,
  0x80006b08008db0222c1000e1f43e40034080860f002c3484b00804729008bbc80120803899000a088038ca9fd80040080013301ea3880e6080bb9d00928480060800a8100b0b0802a8c010400840801c0908dc0481ae0b7ca800ec5c99e0003c0802bbd0115b8800a1771ec000e08000a30cdd78810004db0800d412a570000c089a087000098806408a7f69000030803e55f304002208000df05e9b080025767b4003408179f50002f480420805a11000600805c23e0d800e808001150107b8804803e388018c0b44b0003208006790272a4812608009eb008620804e81234400420260000100080041911ca008042080018d79055480260acaf002d0b2619000160808d0d000d5c804e082ff570001088018080575f0110b880f208030c7000d7c8058095a0b70000248104032b8400840801da70014fc80960800e95005ff881200808fd5000ab88006084ffed0000348034108e340008,
  0x3fdfc0006080cbc3000130807c0898a73000018807410bc70000602342c003c08009d9008b348600595b6400a208010850326f881b008004e1ae0d2880ae0800ef90142cc800a02644800500803235064688806a080b9a7000864806808024d7005a5c80220311d0006008006f79a3410800c8dc8b8003c48c9c000b4080116f14d408802c08005bf006b00803adbf0fc004802e2b40006da36d0001e2c15dc0050080065b002d8c803c055f64005e0801a7d002520800e0803a31000904800a020250005a0c705c0020072704038e0800269223da080080803941003b50804c75f52800122b0734003c2ef7c4014a4c49b801320896c0700002480fc080055d01b06c800e331c90003c0a91d45000008800609a14cd000014800c2f282c0048080011b1b3584811208009850018008146080146f001bdc807e87d04800041d69d00018,
  0xd8a40000a3d1d3c007843dc94007a0800c111d000880dc08032e905eb90816a08004fd00448c802408003d70070e4804608b128003e067d74037c07c8b401b608004c705fec88080db3a5800361a468c00ea080a2d700096880de080032b009b14801214955800280836dab0000a8802a080220300189c802c212b3c00601a7dcc003408eaf4003c12f20400120503e8008ac5e94401d00800e7d010f6c801008059db000c9c80668cb7e800321a541400160800347038a78802002d298005808066eb012b2886f0ba6048009608006a17c07ac8056120df0008a0800c890ef89c80120ef038001608211df0006b480020803bb903e15880040850075000060806e088c62100004c800408027e3014e44800c958dac00b00842d2d0000dc80280a1e14004e0800af3057b288056081711300016480421d0e480004080007f080010f3cfc610062,
  0x3debc40018060abc003e05df20025c08013430011b8835c08012bf0017b0806c82b8a8004208087f700419c804805ae2400a8030cd400040800709008604806e707390001c08010bb00403880c24a5dec00460800071080038f05cbc900ec0809fe5000d708084082332d000068802a0ebf1c003a7592a000a81551300012080015191dde48018080032b04683c805a080079d016f98802a08099e50007ec8012675990005003ba50001e08036e9006094800c080008b080025706235d00248709c40052080013308003e5024391003e081061f00289c81140800aab00222480dc0808f1d00495c855a08019490a4560803c197288000a08156bf000834802a0801549016a40807e05bbb4001a080554f0021d0803a080006b0b85848198042c84000e080242900d1508046080064d1820648018063fb4000ecfddd80064080387d0139b0803c5d4e480006081507f0002dc802c08040450006ec808a,
  0x803b23047fd081820800209035df480482faa6400100574d40014685e4400060800293070bc880640803afd0095a0813208009ad0569dc81b2040bf800a633741c00080806fa30003c4803604ecb000d208002770cb31481b4080124101f92c80ea080047f0277508006080017b08003730237b5008c1a5bc4000c08003df02fd648016080b7d1000588805a022d64003eab3fc8000a094194004e0800047055c38801a10487c034c03c9fc0008085df0b00006480b21517e8004a09a15c02ce0237a80072080161520fc64801a08000470fe920800409a72800260800bc3001d6c8066080e5a5001480801e08008150060448040080907300039c8018080006d080013d062a3d003c032ebc00440e5394008e08059f3007038815c01eb40005c5db57800341bc8a00032d0c774006a06a42800320800ed5002fe4804e0a721d10000088022089577f00006c800c,
  0xb3ff28006808245390001a880e20801c8b00f2f480ec082694d0000bc800a080043f005f588014080a2790042b080040983b8003603b34c00300820293000384801208007cf00268880020800a5700841c800c08a27400940801b4f020634800819bfd4001608017a505cf58809608018d9001b6c800c08153af002afc80425a45f0002408054350002e88006574c5c000801a6fc00289695dc0090080cd15000e048050080dde70077cc809c03619402e83e1f7c034008087770013448008080326f00078481f605e9c800860800425014df48004080018d00ae8480448a2e9c001e080031d011e4080480816103001ed08094080062b572178800c0812239000d5080300805eaf0002d080120717e4005c08002b3007364805a080021d111980805e081294300132c80b40692f4000615b4900020080102500329080e43afb38002a217ffc00344f6c74009cd89bf40162,
  0x80198400b67266f800e808000a70d0608809e0800199080023904d87d001c4d6b740008097c9c004008199af00150c8044080a943001a5480340806ccb0019d481f20de8a0001475e9c8005a051eb4001e0804021003ae8815408016f7002ee080080498500006c8126c000a0800f29078330801a080113907b764801c09281a700002480060277c800da0212540198080671f000bcc823808cdaed000054810a03035000600800e595e1a50802a08017b90318f481a20800a1f002c8881ca080309500052c80060b39c8003a08060bf003f548030100001382d994804411ef0c0028458d84005c08005650064dc8016139f0800420801073003a1480180506340002776530003a08003471d0a54808a41f98800200800d038c01e8802e080080f548d84807e0801709011f108326090d1c024c08b0e1300001c837ec80fb00010064fb000361a6f640006,
  0x9450000042259b9c0014024574000406897c00320804969005828801e30b64400b80803d1f000b1c81e20e9e7802860800bcb0093e4808409918c000c080047f0047ac8086d9fcc000ac0800f6b04030880bc030bf0027008002771632b0801e16e0dc00120804eb300df7080340800151153318801256331c004e728208002010a9c800521316dc004e339ac800e48bb840001e0800de50044dc804813617c000e08ed18004e0809ef50007b481f20804ac30099988012060a4c002a0800611004ba0810e08004bd0030ac814408058d3000a24822c60adc401d0080122916d9b4800a11f9d0001e24ae5400d80800bb70151bc807208001a3018d20804e86a144006c080009701fd4c80aa359f08001601a37c00240800905008cc4801e0873780078057888005c08023bf0f3340801c085158002a,
  0x809c230005dc8062089c04d0000e8822208018df0066f4809c4dd2440306364120032a66782c001e08082d50004308010051f9000181b02400036080062f6ae1d4800221acf0001e15fd9c00120815ffb000790800a080684d00071481080800b3f0051b4801a081dc510000888052903f6c0084991b0c001e43fc50001a24028c001e01ea400040044f4000920800cfb63f82c8022080327b081318804e35a4bc003019ce3c00543151d401880f100c001808a3bc010608064ab005e3884be18acfc0006080bff3000aa080d2754cac004697ea5002b47fff88000a053d3c0008080153d00445c805a0805cd10028f08058080163d01b9c0802a08092210068c48030080017b08002ab08c19d002a03667800120800b29001974801802910c001a0800ddb006970800cc3d688001e08325750003d480c00819777000554802e,
  0x8a212d00002480124000003ba250880623a32ac01261f4498006402de700102084702d00009c8116226460008a080a4e1000fa481b07d3f8401603552fc030203b7c800060800035056f9c800406d20c000209bc67900001080820805f1101a724800e080244100259080240a2b080022080ebd5006b7c802008e1c9b0000148058080006d7834ec800e5568e8002e0bbaac008408029c30443f48066083a4630006a8805a08138cd00023480740808d710002748034bc910c00e4080076100276c81dc9e40f4033422c26c018c08046a90047f481e2b7eaa0000a0800bfb05d3e480080800d4f05b7fc8034080298300200480a8087e09d00003c80660802b69048e28817012b308000c080189b005e0080600c6140001018d9200008080062f2a38b080700803457000ed0801408007c3bda01880b40803e7705606080464e57fc006c027324008414e0440024,
  0x22cb58002a08009a9078374821a6324000156080a37b00018c808a08001cf25a1c080020807f390001fc803c59fb1c003c080018515b074804c6b8a1c001a080080500b98080067e304c00224e4a10001a08c98bd00001480120e8228007c0800049115b60809e1e51a40046b4b478014c080052f003580807e080127900154c81900809557009264805a3c60f0001e08027b3001fd4803c080833500041480480524f400080800ceb0867bc800cb64d4c00480804b6500aa8486240801c4f00237480e27de8a800260809b35000584800c0e086c001802bd14002e03c7f8001804c9680030080457f000df8806c0800eed020490802c082252b0006c8802e3f0bc4004e08006bb08b800801a6c84bc001e01d4d0001e08012410018d4809a0801697006ba0804208001753c3e7c80068ef8f000de0805d470021cc805a08018a7014b2080260802ba9014e4c8004,
  0x809ebf000628800408001c90800257017a0100020801b41000eec801e08001eb0f2bc0808a08e21d100002c803c0c11bef0000048088080223107dcdc80540925315000024801e080214911e140800c0801a2d090858803605fff4008a1d4438025a27486402b01f506c00c60817e970019c88008058e2800100800ce5630558802c080031340fb808048a6a3b0000c363a8800c608a8b8700006480180226840058080016708dc3c80620803d79001478801e08001cf080033b032565005a7eb87801a42d2f3000a009e9d00122080016f065edc80400a4ab40014111e840040080028308df84800c0d4cc4001808000350f0bdc80ae3a146000500802795000e808064046248004208d97d100005481025b92f00006083a67f00014480560454d8002808009f58b0bd8832608cd36d00006480360834127000130813605cc9401200800bf5018abc8048080013d01b4ec80261202380030,
  0x7e6240006080008b01db5080a201b45c00140f320c00160802e2501d748800605240400300882397000114801a0800427038c08802e1dcf7c000c774b1c00120801951001c208026081f2710000f4802e0317e80012126c84005a0a00e000020300ec001014b5cc00a202d918003c1581c0006e080006d024e74802a0800779011cf08060080002508003011c1ab1001c08000b30222a8803625464c003062f0ac004814639400b408081bb00080480d8080004f1d124c8174080085904cfa4818e0803eff0047208046023dcc007eb8f968003815f518004e080059516441c802402aacc00a008007cd04cc1480061c2e8802b208018770759cc82420fbab000100767d0002634532c000c02a55c003047c56c004e1000035a9d03080662017840124080021d0a4fdc809e080068300cac080be080033b28d3c4821e,
  0x85bbbf0000cc806802adcc00a6050d60001201e4d4000c0804a1d000624801a02d370000a5070e400480840d470005948042ba61c8002408082bd004c8080181757d0000c100068002008003a16025588028baa788005619b46c007008002f5080031d0142bd0048718e6c00060801ec1006480809c1e73f8006e080eb09001d14801e6fa21001d4080c3ad00047881b4080139f004260803808004c10b0c90801c0800b7b023448803c121200004808001b10de270800608cb39b00003c80720800c956f9480801208001fd055374804e0800aed17f340808029b540003c0804b07000e18802e22fcd4001a562fe8002223474400780801bf700153c802c080408704a8f4803603dc40004c08003771de968802c0801c2d0015d0867208001010800371042165008a5ba01800be0815c19002814802a08000df01a3b880e410000111ac340805008023290641e08102080110b01ff848010,
  0x72b5f400e420ab24000c0c40640046080ed1100027080140800f47041d58801c023f7000483eef20003008002690800359020f41003e08031c3001c9c800a0225f000448fc30800b4080250702f9c080b201d13c019415ed7c0042185c9000ac29cf8802fa0a1367f00000c80e40800c9d046efc801a08010af08ade880360250040010080285b004dac803c08019b5028e6c802008008c300193c80300803215004c248006080100300596880d85a59d80012080079f00484c802e0800493034668800808354800940800bc3023eb0804e612c24001813c3bc00140803a1301995480669f589000bedaa3e40044080009508001511cf36d00100807af900ff9c801e080079d019a1080380c08c000cc01d9180018080044f09aaa880b4080bfdd000130800a042eac0308033dcc04e606cfe00012a3f46c000a644538001408036af0391c08022,
  0x2498c01e0088186300008c81060801cb50019e0841008180000d8080760f001df08016cc95ac000c08091f3000b4c801a8ca388004008005950467b8800c0800313080059900624100120800029080002b21342d40240a7334000c29ca0c0036428370016e0800125cdbf5480121674f0002095a290000c0310e800420803b5f001244800a080015b00cba0801e0800dbd001e9c800e0800b51001588802408001fd089740806a08001b112bc348128080463d00148c837c0800b93004a0480b6098b88018a08030c700b18480b60300e800760803aa906728480ba08000e50800335012d0900f0ab0f48001208008bd009294805c24125c001202fc18001c08010e709f24080e405ab8800381b3f38003a04ccbc003ecd77e8004e3100dc0042082bc7500059881d8c70e4800b408000654e11a08026093c0400c40800fd3556efc8074080079d28b824804e083b480006,
  0x38f88004a0802f2904c75480160808f830067688054080bb970001b08110081a147000370800a080005908000ef12698500720802beb07b34883b60519d40012080480700ae98801c07edb0002c0802f51009ae880180804c1b0393688052080788b002904807223d9c000323c239c0040144bc4001408030370391dc80d87e2d3401a80800bdd00b85c80900cede4018816a53c007e082c5a30000c8801208023ef0080bc802808010a52b74b4802408043a50003cc80140812afd0011cc807c080013d080029500fc250032080207d016f88811208005f3006eac8260d05ee40022395be000120d0e9c00c8080800b002104801c0802d9d01abbc804402f68c00dc68db04009008004cd00b1b4802008b30c00280809fe5001f74807234bea000c8080285d005ed080d8080ab0700892081c8054bf00016080076d020b74800c0804a45000bac804e08012cd218d908020223ab0002208006df093bc48020,
  0x100a4000085f0bf0009c080059f00339880220800ec3363084801ea531c8003208024a10fc214805a0576a000fa08098150024e480a4080030129cc44822e55d098000c08002f5068b90801c0800e59036858804a1685ec001c080c623000c2480a808004c100396c8230080021d00bedc84da01de5800240800989025e80800aa5cdec002a0800f0d09a038800c5d5100000c08d16d10000488024080014b0ae0608008081045d0001d0809a405aa4002098d3f400420800251080038b031e9900040800b5102bf50806c0801a35014d78804e08000670816b48090080bbcf003c54806c0805a4d001df4806c29d984002a02e7b8001a214ad400520800f47289920802c08002c50057b8803c08007610beed0800a1ceec4000649bab00014080299b002af881ba08042c504f92c8026080085f003818800a0878ac0174090de8d000024810a0a6bb43000008807c080166d049a4081100271600004,
  0x485340006080759100fe7080200c5f30003c08025e10592b880120800b930bddc4813cb75a3c000e0800511580040802a08010c90f481c801604a3400074080925700092880540564b000240808bf70088a882440816c490004e0834202183402c611f830002e08000e90363cc802ab92da00008080015d08001990120b10016080122900119480720e11800074c6b128008e0d1e74001a364838002408001f713cf008012081a681001e748060048f5c002a3de758003c080e0f9000190805a311f1400124c4f0800700801349007968800c08054df006780816a0868d2300022480be0814d7300045080aa097354000a080019908006fd00cdf900740cfda000e810000471d15d08516080010103894c81ca0802d6100bcb0800601b0a4001806af3400760801aa70347888018389958000e4bc7f400480800067030afc800a092ce800120fba9c002a,
  0x8012290011c8801c080055d0078f0801408000e50105b8803a4a6b8c00143846dc001808055b7001334803c03e81c0070464d3c0056076f48001208105e30004fc8024019a6c001208017410132088034080e2fd00036080560a2840f000014803c08001f7080046300cb5d003c0800e1d007fe480ac08006412cf964805608102df0056c080400800cfb29b2c080200d808000be27c5dc013e080f517004788839822644800b2080009708cb2c803e0825e8006007b3080130024438015608004b100941481828d0518005e42a494000ed724f00010080066506c270802c0f81f8004601e6e40020a5c27400160802fdb04116080081dd2b0005403ff68007c08068710006f08050084a95900017080522001fc02ca081ead30003d882a603adc400320806a75000878807608052c9006234802c040eec001e042d78002e501edc0048,
  0x80541101018c80400826ccb0001148008a1e3ac001e04a3a8001c08008050186c080500801253001ba0806a1622ac006c085008100027c803214d3d0007e04fe44003c0886f4007c0800eed006ccc8032019cc003e80fd05000440801ddb0021e8807c0807f5b0005d0801a9b210c005e08004690fa80080e60fd024013c870c6c01380f9294017a08011f5005b68808408005110085b0803c08018d1124488803e3992ec004e45f2c00016cb580c000e0801f0f00344880640802089005f10802c080040700c8388024b545900024080015b00d378806009f4e8003a080930b0091d4866008005ad5ffba48014080521501a5cc801c0d2bac001405066c003608007c3091060804e24b77403160801bf700a2a880123b7024000c080631d01b24c809e08000b5089ea08048079810001c08058f9000468801a089864b00005c8024080316d00d46c802a,
  0x1f861c01a80803bcb00599481aa0356a0002608cd4c002e0537d8013a1c937c01724b22e0008018a2e000220805071000b4c800e080017581e240802a080012508866c804e0815f3d0002f080c008827000de08040bd0007fc8100313e9c00323147b0002e0ea66c0018080308500150c8054080434f0004bc8012261678006e370294008208005030259688110080061f0877e881540808c8f000930806208009f5001acc808a0804a8700171880640800137014c10802c0801db30172e8801c08030710331808054a697e800260804409000904803a080431f012a9880bc02402000163732b4003008000610800089098e8d000e080b61b000248840c169e600086080135d04097c80460802fa501cd588020083bf750000e8800a01fc44001e0800529080076d002ce9001a7e87f4007c97f0d4001e080023b018b10803837c3a00054bcce58022c08281330005a0818e,
  0x250ce0000e7b35bc004e22dbe80030080a693000c98801866a8e8003c0b49200016080258d00270c80c817efdc00060309f8005a082c2ab00085c800a0fa050001e080152b001554805008008210066bc8076080021d080024b085339002a080017b619a7c82e81544dc0006081b59f0007f8803208001390fd55c800c08016f9018cdc802e080cfb5000180801a037c24005a18e9c8001203cd1c0012080009701c25080780800713087fa080480439f0000c969b68005a084fa0f00005c800608018ad02bc28803c04da8000a80461500018a60d00001c0417a801e00801e3d029a1883c208001d301d3d4800a080448f0007b080060b0904001a042d70004c01aec80036476c1c001e58a370008c8ef7780054041890000c0818d1f001298800c7a86000010080148d218fa0800e0849693000284805a4217300066,
  0x806689000b34801e080039700dec08032a7ccec004608001c902b650800602eecc00c071e56c0026080181d002d3880360804a0f016a2c801e080368f00079080100800de5010290808c08196e1001e68801808290ad000098806608003fb01c2bc80a018870c045e080199900fb6082320f48b4019417b87c007804186c000c082eccd000adc8066adb540003408050d50006d8801e08301c0006088fe2d0000f0806c68ea58002a08001d300e754801e0800b2303dab8807803d338000e038b4c000608000c50244f080340800dff03e3b8802a2fdef40056080468d04ab78800c100001d80339080f6080202900298c802e08041cb0335e880120807d03002514801e08001670123a8829094c888021408013f30cc42084860801a2f003ef48020222b4400ae1a5b38002e0d8cfc003008006d96fe2ec80ce080089f9f6260800463ea18002413f35000120262a40006,
  0x8004550046c4803008012d10018ac805205df900024019c080044974fe0003c08000b50800257023889000c0840429000370801608005931801bc80146f7c9c004c08044fb00321c800c0802e9d00335480c20800c0b02c488805a06850401841413e40222c4078800ba09560b900002480082192cc03de0b2655d0000088102080012506a1e4800c121afc00840b577400d0080ddbf0004bc808c4e053c00161b084000126dd9ac003c080349701938c8026080063d003778800a0846f3f0004748068081ddeb000274803008002570b3714802e0800ad901c5788096b34c0c0002148a480054d2cce0001e69365c0010080358102457c8032080e6110006e0815408008690878e8858a060ba402d61a762801081080b8001808a1339000058800a7f8b1c000c890cac00240800b03005244802042dd2c001c11ef2c00080804bdf00b8dc8040,
  0x89b494004e0601c800064f1b1400680817207000d6c802e0805b0f005610808c0b44b73000008800631d47c001e080006708008f50243b1003a1b72e4001851135c0024235e54000c080cce5000bf4803609654000f00804e190013e0827005148000860a47bc00ee0800971274bd88122980b8400e80ac23c018208026c3000b808034b339b8002008043e700035880160800d03213264801e086f785000150807405d278012c080011976f570802a0803dc900d514802a0230f8000408000fb022c80802a0a530c008008083a700316480166c570000180801f750ddfd0801a73477c005e08009230128a083a805a0f00080062f50001008088a50005d0802c01af48004c080007f080008349a2810092080005302a74c844208001af41962880a808000bf08001eb032149003e0804f81001cac801c1296e4007a080021d00fbe08018134fb000060801f39065c848018,
  0x87c95b0000a080c6080147500155c802208029e30015f080d46e9fc8009a0800e75052284802c08011a5045ecc8012080434f0034a880341b2af000120803e57000744801406d13c0004041a54001e080071300234082ba08083b10072f480067612c0002e08905170000cc8038080006508004090240a500160b6778001a0803401004db480160253c80438187c9800a208027a700294c803201d110000c1888b800049b16f001fa080425300335c80789580fc00ee080037300585080320b725c3000004800a0800647003738800201d494000a0800025181620806808006170b023080160800151326e1480800848ba10003dc800a080006b02db708014aefa2800ea08155f500040c801008027170153fc806e0801b2306ad1880d210a44401ce080007f7ea838802808005930395588162080630d001f14833808008bd23414c815604a678000cae66d000102ba0d00018043680004e,
  0x8002cf0800577011905002a273c48004208016930066248060b32f7400ce0221c8000408007450c966080560a562c00220802209004170803008853bb00009080567d749c001642de48001212c78c0024066aa4012883c94400d0051f0c004a0800ad90092488058080521b013f38814a080048b011544801408005b3041b0480120800859008e488090080092f1edec880a80821c61000c0880280800233011238803e08035e70005d480060808ce30017f080fc36bca8005a259cac003a0207300024025ab801da080289702c00480aa084b0000040801085018228815e08f9aff000044801c06615c004401c63c02f8080429100239480840809faf004ac48066080015d080049300fdf9000c0803a7900fc608086a888fc003c081c86100126481000fe9040030080569b03222c81c40807dd500313c803c0803f670009f480d208001df012a288006080285b03352c8084b22a040012,
  0x2784dc000c080326f001d24803c080015b08001e70ee69d000a08001af0ea7e0800c08047c3049ff88024080006508006b9053b81001a07955c007e0800047080005907e8b10096080e77f0002e4806408005090435e4802a5815680012d115dc00b40bba94000209c323500000880769bc2ec00c808009ef05682480a81e1304036a08034c901810882b40907aeb0000108010080017f0096f080261235b40046955908008c08009f5001f608010080068300bac080aa08b170d00001c8046101be0002c08019a90010a8802448b540002e0801b9102e3ec806c053a24003c08004c700900c800208003a90046f0805e0ab06c00240800517006fcc80500801615000b548154368274002008631070000f480460801e070012d8803c08017b30184808012158b8c007a0801c1900edc8801e0803b0300d6f480240819b1700064c81f80812b7b00128c862208002bd005970801a08a6def00005c802a616a4800120474ac0034,
  0x18dc7400c21e1aa8005419b23000700800655005cd08008080d631000340802e080009708001190f573d002608054e90070b8808408156bf00047080cc0800b65002b5881cc080051b01c860821803965000dc08000ef080010d0962e9028a062b6c0088081c53b00021c801e08117d1001068801401d510000a08032cb0006cc8012080037708b27880a47b7cf000421f16a40010082b8dd0002f4800608003f1005dc0805405320800140802665001190803a080493d00174c801a4af7e80016080106900459c809608000b3024db0801e082177f0000b480304fe6cc0038080294700088c80540811dad000b14805e0802dc7001080800605705400d8087d1f1000024801402089c0012080006b080008308b7090076080033501a70c807a03f29800a60805723001fd480c2080015d01a55884d80b8c080204080092f4b675081fa08015c5001cf4804e08014b1001880800c0430d800100801a2f03a728801e2ab1240044,
  0x8000e508002ef05f2f9002a080298f00c00c80620219d0001ec0d6f4003631f2f8001e0814783000a9c805e213b7004be61378c00d2064a3000a0085f30f000270803c9c51d800380366b8007c3e54100026020abc0040081021700035480ce080094310e5c880700e8308007a08388a500007c80b2121f5000265d229400b2080109d0199e0801a0800f6b05874480240800b150274348028183594004408036310357a4804606a5000042a730ac0012080e369005358803c080008908000ad05e261009208054a90053ec8010843a44004a032288009a1411a4036c080e449000eac8174080017f1e873c8032084c585000190808206723c000c0803001024084808c0e1d6c001c0802ccb0004ec8062118a8000ac583c98015294d3e400160800b89066be8802a1a202c006208000ad02d640801208053fb0009dc8078ced73400e8,
  0x1125a800740800b8902f5608016080020900b34c80440806485000b6c804c08409c003201c67001540800b2d440058800e1a23ac0108736de4002e08000ad18d740803c12fe88000c05505000680800871115ba081c808000b3a8683080520800fd9003fcc807a0a86499000008809a173cf40024bb779c00240801aad03b2a480203b09a4000c08035770016b4803a375d6800327387040064082a8f900024c80440807d3f005dac803c0806e81006e8c81cc0804bf1000b7c832a0ffff00156a7850c00f008002b300a8b481220800c1103c040807e084dd5b00004c80180803607027c94801caef7a40012080006d077d18801e5f124c009638ab10000e4db76c00120800653223f3080520b90940062080103948726880722cd8bc009a0825cd9000210802c0817cdb00215880600800119080017f0164a9000c853d6000181c429000a82fc2a0001c,
  0x31458006e0806a93006e44802a4ca008001c080396b01dbe0803808038dd035dd0801e086005300002c80660395f8003442d6800014080a187000238803008134ff002288801e080079d00cc4c800410f7c4001a039f8000ca19cca400b408001cd0086ac8332020da0019e08001d3062224803008007510086b4801c158cf400d214b6f8000e08004eb4e3034800408009f54143cc803e08073850002a880a2081314d000e8c800c0630d400ae080037706b630806a1aff1c001e0800fa30e8a4080620808939011d5c802a18f818000a0801979064dc4801808009f7008e748050080e3750011148024080179516e88c801208152a500081880460801d63028d4c808c0816b7700016c81963973380006080b9dd0029348068080135703f4cc80ca08000178aeaa8c02a081b4a5001efc80145e645c035808013f9016ca48024080467f03e6948012080963b007500802008041bd02cbc080100800d3d0299a0800c,
  0x80062b74a46c801e080040707fdb0800a3fd104000c9c16d4007808001990ea02480200800cb301a7f4803a08012cd2f7060800c92c328008408000890da40080422b794c001e05064000361ae1ac002c0801ff30be4e4803c100f0c001608000c5016d28805c08041cb001d20802808f36230000308014080107b01e8a8800608086d101051c806a080156b00f4f8802c08033a30849b084e471d018044c0ceb3000160328a400a8058c8c000e08016eb29dd48801c0801bf7097740800808b970002862d720000e08005a712391c802208001f32bc6808024080029300d6c880d2080098f11e7f4801a617ce00030080023b0800277025001001802b9f0001e0800eef3b5d8c80100eaa44004208003370d8b10801a3659fc00460800125080015d022471004808169fd000120806e08f7d83000034804e60a298004807160802e602454c005a26c538007e082aedd000294802a,
  0x80002507ddb4803c21102c0042080074502a3f0800c08005db004848801a081663f0000ac80960800f9500ad68802e081e3ad0002c4822a0b327800ca0806899000564803eab360800161bfe64000634b2a000260803d85006634809a13d52000089ec23000222c90f4000e0806965001d90801001e450000e08002f9051ea4807008007cdd89ec4806e650d88001c08001b700a5c080240805beb000918848e0594d400ccb8147c016813111401a2080040f0374d08006bed67c001e0816b9b0000d88024080047f0095a080120800469004d34801401bf64008208007ed7db7d0805a0257ac006e0800f43022340801e02a9ac003c0809113000734805a0aba29d00000881147fead0001608002652b23fc80086357c4003402996401d41aaa8c01d056249c02a008039dd000704823a0801307049a30803a08142e10001ec800c0800313440c7c802c,
  0x8000d352610c802a08357890004a88010080d5b9000258803e0803853063d7c8052080bd41006438806808066e3013a7880240802d490007c080ba7eaf540136080017f00ae60804a02cf0c000a08016bd001cc880121b387c002a0ab6c000a40800c076f2518802e0803cf102091c82fc09b75cb00001c805a08010250e2e70802e5e118400260803847000ec880160d11e4000608006d3003cf08110080b5bb008d108138147280018ad8357c01e60800c9d0bece0806c76b97800080800c9538b50880161a040c004845ed8400180804c73015ef48014364f04001809ac4c0012080020b008a70801208acd8f0000ac80960817b93000100801008ed7f90000608060080191b0014a0803cbb4a1800840800c6d00de60805a081a77d00027c8140c0400c018c221ad4022c080062f0f2b1480aa08001752970c8806452c9e000140800869015e0880300800fa305fab880c408526db0000308042,
  0xdb38a0008008009250054e08006080a72d0009d480ee080cb710001988110107668043e08008f535c30c805458a12c00c4083ff4002aa49da800140803ebd000dd0801008092a1000bd0800c027c180078080036d014118803e03359c001036d974009207da680076d9671c0006080c487000390802a08006fd015edc8002080073701847880944b2fd0000c1938a80008080958900e2b8800a1ab8b4005c12bb2400ac08008db04e8648140025aa4006a319c500012080058100438c80180806c55000edc800c059004001e1e71280006025b840044080050305db0c82d00802bf9000b1480643a88ac0036031f20001e080085d01ecfc800c2ef1ac00a803957c015c14fd0c042608034bb002bc8800238b22c000a082efcf000060801405579800100804739000618802c0802615009e0080062d080c0084,
  0x2ddcb00006080aa57004a34803e0800097065f1884d202c424002408033a3023d8481380804f070091d48032083ae110004e88006082459b0008bc80660805e73004c9080188139a0002e080894d00468c801408621ef000244809406105c00ec0800355058e4c804e08000610f52008012080026b96bc848076082268b0001b0802c065f08001e0cc9bcd00000481780e106c00141a846c009c080396b022694802866c0e40018381b1c00180800a1f04a64c801a08001990092c8805e080b3ed00689481ac08036230006a481c20836f550007d083f00801e2b0a705080521a7084000c080095504d61c801a2482c000101b0660004e1c28dc001e0de1f80002cd8ae400f06862b4003a081268f001e908024032dd8000208000c502371c805802d714007a080337f03c280803a7d145c00ec18af94001c02a444002008003a1015cdc815a080020b8d4fc880b4,
  0x8402a3000388804e041cbc00b4080621d0003ac801c0fc26401c408501650000dc81200800c7730650c80880828b5300036c803c080013925628480144511d40010081567700021c80300840fed000204800608164930018788024080ebab0002d0804e08282190005f4805430a59c0048144c3c001208000a30349c880120813b3d00362480540808f4b002d9c801e09235150000308036080056592bc1480360800dab00e8c880845f5290009215ec6c00180803841001c64815c0802e2503305c8102080202d01b3a080840843aff000068802a08015bb001024800a08001cd06c51082400800c0b0089d0805a0807a9b00837c808608000a7044630805402858801263c1354006008002dd01613c8244082ccd500018c801801f9a40050080089b008bfc807e028f18004c0ccb70001808025f70035a0802008003590206208012080909b00ce0c804c926d0c00922632c000545a6e68001c080157f00a3e08078,
  0x6aa520011608001c904397c834c080023b0b6de4802ccd7f2c00240814f39001214802e148f20006c08017b30038e8801e08027e3000cb480020883d8000408000ad9a08008030020e200096d74fb400980803d33004d7484fc080116318ff24802007c804001e02f5f00052047bec009c080906d0002948012080044f01a1908018080010d08001fd0115e1005609008c100001c804620a0180002303c34004808204a70001c4803a0801421320820806e08003ad01061c805208020c50037e0802608040f90252c4803a080026501a16080500800b577c7a8081540c9828016e08009850022d4800e0e4320008e07e5f40048080040f01ef0c8026081a9150004d8800a4105140044080ddab000184828e07039002a00802f41013a508004068b08003c08022e1000bd08018080008356cc40801e08004cd00818480a80805171001374800e0813f2b0001a8802208053b90024b4802a05820000d4,
  0x805ced00071080040804e1d000888802008026d5009b6880c408003d700546080a2080026b039edc8012050118007205877c007808033ad06ee8c802404374c021e0b73200168097970025e08d1fc002808011ef04cf74803c25dcc40014080567101b95c8010080099b0e46e48036083e3ef0002b88006080366b003f9c8036080006508002090e77e100020230b4001c085d640086080078b00de38804605e9bc00120841ac5000348806608245b90001bc8078080108700c81c80f2080238300fe1881e620e75c00640f83f4005a0803dab003840807808000ef08005fb014191006e08002696003c480a0193c140002083bb990003d08084080030521401880106379c80030081d6800a205fdfc001e0801247056ce8802053be08000a03a29c001e0ea618003057cee800d45cc6300010872190005a08207bb0000e48038080c5c005408000950448248022,
  0x803b9f0007788024080003511e630801c063288001404a9b000f00818d090003108070d0be70002a66027c000c0800a9927750c80380800df3022e34800c01a3d4004e08000c504f6008022080588d01853480ea1a080801ce03d3ec019a080179b000de8802a08012470ef21c801208000b50800139091be100300804a0f0065c0802a080afb7000244812a0a2d38001e081cc0d0001bc800e0809e230007c0801c0804f91000708806e081d36b00053c816c0a4528700000c805008002956b165c8130082344d00011480b009085c000408083e7002afc809c54fbc4002c03aa44009a080d4f500517880140f220000ca08146650024e480ec193264012a0803235002dc080484c2390021c08001cf080068500c19900f0b61b88009e0818ac7000f74803c080017505516c804202066000400801ca30007e080563a3ed4010889890401800800ad90099148096080e8a9001d48801e892a2c0006,
  0x800dd5020aa0808e049c14000c08022e5000f84801e08543eb0001b0803008514790000f080120800737015ccc800c086361300003c80080831e6d000574800402898c0032080092b011b88802408007f70031f08048080e46d006040815408000a7344bf881ac080ae8f0043c08270628660005208046010005ac8072080018503ba4880200802cb3000758801208a6c7900001c80ae080058f65e808808408004270054d083c4024bb8003e080033b009b8c803425086c003c112bcc00120817711000438803611282400180800a3952eeac80380802f0b00315480120800d81097e98801c08014b1019aa08048088d9fd00009080260802d3b08e01c803c03fa0c010608000671cf14080740800b47003b78809a080114515e454833e0805c0f0259a882880800115057d78811a01dc4400ee3700c8019e08003350044c4803833d11400300801d6307a63c800c0dda7c000408006c50052a4801808005f3322f14800c0827be7000474800e,
  0x800a636cfbd0804a2a85e400880800ed1010c14803c08000470800053031a95005c08027af00222480280805fc50007bc8086057a60006c080971500026880100800bcf001cc88038084f50500008880280804ee9002fe88092082e5fd0005b4800463b034001e0800949009a80812c0f85f8003008032d10011288006080c917004fd480860d65d0001e01f474000c08005f301076c8208082e42700018c850a0811da700184880bc083fe05000040800c08029bf0044f8806008000e3080037101eb69000c104d50000c0fff58003a080021d080026505d5f5000601c5a8000c08009050efa60801e08180cb000294804a08071510053f080420801327007954801c080694300930c8020034634005808741bf00005480986aa73400044f3b9c0044045adc01fe08459970002788196080beb7002fdc803849f6dc00280800b150d997480360404d00038080abd70003a08042097c0c01f209f6b8026208006490071dc80aa,
  0x20bb5c00d804f8dc00ba07b548004002d4f80056080229f003f3480164bad400012550794000e08554e300008080540801471008fc8801608009ef002f1c8018080128f0095f4806803df340034949a9400660800aab7eba188078503568003e28912400228430180006087cfbd00006c804e08005cf014ca080b69ed2a4032e989898002a0249b4005a080eb81005730803001ddf000380800359004b80806a8099f4012e5aba7000a80800f4f0023008034883698003008110410008e880085fc528004c0e76f0001201ce8400782152ec003c08037ab002fac8182080033d05ed00800632796401d4080074fc3b83c800a08001fd0d633880309d5cd800120801cf900570c800e0e5a08004804fa080088080144d00106882f61e64ac01c20827a93000158807c08008050023d0802a08001a30139ec8036,
  0x800f59000f8c80160802b6f003e40802408011150147d88402080636d00282c80060800eed099048800e0941fc001c08106010002c48002080010d0d96308024146068001c08000b505a3f0801448cc58000629065400be0804faf01c320801e098f6400420800f170b5fe0802a08001cd08003f1020c9500320286e80078080050b013798802401df50016c89f868006e08047290055ac801e08008db01e740801e29148400964e4a6801d408658cf000050805808006f14be280848008001cf0800287028c81007276c8cc01aa081de81000f78808a080141b003cfc807808010b10253bc8056d81ca80006082ede90001548016082a3ad000060804424c9080004080015b014970801801aca00038194570001808004c1198800803602b01c00243ecbfc004c32c2d40050080194909611c801c0d30140020080038b00753480360815df70004f080363c30a402a008006475e0c9c8324,
  0x8000650f6f3c800631e0c0001809042cd000030807e08013f309e91c800c07707c001a8b7308002e08009f50197f4801814affc001a405118003a075ad4004209543c7000030802a080010f04d1fc803612fdb0000e0499c4008e08a569b000078817406bbb0012e080eccf00016c82da08665e10000608042579414004408000a7063184801001ff74005a0800443782c40826a080345700bbec81c8028224002a056bf8004431cc00000402fc28002a08000fb0121a480440fefcc001e08072fd001c60802a1d131c001e08078ad00d85080600805045001130801e027ed4004e0834b800821517ac001a7742800010080269b002b208020034160006a0800029080038b0fe3c50050073f2400062a1d2000b8143a90005624cb5c03960da1b800ca080025708004a900d92d00967c98a8005408013070166b08002,
  0x8001a58a1978806053bfd80154080006d08003970d5cf10018080010101f140802608f189d00002c801603634801220301dc008803a3a4010880121c00620800191a7b46083a203abd40010083066100009c80320804ea1002e4880ca08df26b00003c812e1bee58002e080e1bb000774803ca4745c00540800a6104e75c80440800eef0e3fe4801c0787ec005c20f74c00303c3794005a02306000e80800935001ef0803008c156500003080060801d71004c1480e409a1ac000c9bebcc0008a4c6a4004614bcc8018e0800481003d04848c1812a400f6bb62c800d2582c44001206e6c0005208013eb001af4805c080046303513480240800eed14cb7c80b4081fb6d0000ac801028365c003008b3a4d000024805c45154c00465a0f3000060a8c3c001e022308003cba5a90006608000830f96cc800607c3680006,
  0x569c400ae117e1001d4389e38003c0800cbb03a11080da080c56f00016c810e63b7a003e4083611f0004b8802e07bffc002008001070107ec80520687d800380800b890287f8803a080082909b394803808003a901e19480640abd440038080025f05f5b4800a140118000c0826b2b0001208020080152504fae080600800fb5076de080ac080045d106188808c022b1001740807ded00dbb8816c1841d00006080c6130008c4801e88a14800184732080060080015b00dc3880303cca980078a21f68015008613310000488488081a4c5000388801608238370003fc807296a308005a0800071d4d4bc801a0c9b80004608010a501bb34800255417000580800089080010f0549c1005008004b1004e20800c0803b53008d2880e40828b0d0008c08034ad3b3800300800469015798802008001c9080020b01fc7900420800a7b028724800c63aa7400460719d0004a2b4ac400d2,
  0x5a481802d074bab802fa01be0400de080017b028f0881160809ebf0003d4802a08010c10aacd88058080011bc482b880e002bbf8000601b904001c08ee3b500002480660800bcb305c28803e080d3400160807fb5000a8080620803143003e74801008000a3080010d0570b50032084715f000458806602527400120d7368003602da3400520854f610000a8806201b28c01b608008cb0157e881ec0803f7d003a9080e8043c20006c08052730078d8810a08027770164d4804c086ac8d00011480261aadf0039a0804e5300701480722d3468002408983a10000308030082dfbf0001b0805a457a640014083bb0100050c801002cc34000608004d5029aa88038080127300f02880300801ddb09f7a8805a08017b3071b0c8052136e60000c08004936254e88044cdcd000076045c8400500379ac002aba5ea0005a0806601000e2480460802f0501a22080aa0806fd700f6f480d0,
  0x8039410016ec8024080017b0af794801408001d303dd9c8022b40b880006080089f0a1a54801e10000530e31c0801871f79000140873e9b00014880a0265e48000e0cb88400700801a21009c5480aa05633801060817795001efc812c6e882400421fb4b00078080031328e00080380337300018080018d080043f01e7a1000c0800a21113f7880183b3218003a0800bc3003b7c826a080044307689080d208330a70004ec845e0b6ed0003c08000953211b8802a0800dbd04ea348082080384b014be0800e1966640042300700006c080183b000f988028080050301eb28802c08022f7000b80800c08021590012f880068f50fc000a083478002c062150007608069b30018fc800808000a70800665029ded000c4f710400460651f0008c0806c97009ec88010063378001e4ad5c40002181ac80094080468b00a8f080b4023b08002c08000e5080030502d5910058080299b0099c080e4,
  0x81b059001c5c809808037a301cf1c80340c9594019e0801bd90212b8803c328920001402c5a8007208026ef001bec800a0800481005940802008004190173808096081c0d5000214801c08006859b3a3c81460803ba700431082e008003d7006ed08258080296f0082208072080003d080032b09b64d006617601000200801b31001b508024248e5800360806b41000484800c084da970000ec801208021fb05bc4080480800aed1a9110803c080032901260880240812a630002308034080148d13789880840800463188280816209dca4005008017b90113fc8136080009701fd7080920805f35021cf48012080eef100050880d2082380900013480f05bc004000a161e50003808000df8e68a08070080d2bf0052808014080029313deb8802a01e9d4003a0a16d0002a061dc4004e08008db00276080120804639001584807a3e28f800ac080018d02e650810a080074f00d05484620d7ed8010e080df5b00017c803008004430f24ec8010,
  0x81e701000d38800e139b5c0030080148d0028b4802a0a7908300000880f08c2438008e09d674001805aedc000c080052f00dd7c80720800b291266c08074358ec80076094d32500000c82281553c402f6080285100ca1081c8080179b0188e0800a080067f00906c8024080022301b8dc80180800833001d34800e08075b900b2b880180800d8500405881fe093b15500002c8010080325908b20c802408033f100071480367ec70800140801db7019250800a0535a4008603ae50015c26699800d2ab151c0136079e78000808c44570000388034080d4e7000ff0802a080051500483c807897f1c400d217b7e800800596c8027408016750febe081b809de50000a027a1400180800f5b001d048038351e6c000401e534006608003550800469006919002c01f550007e0b230c01000800397087d5c806636910800120801aff01386c81b2064c00006a,
  0x8356210002ac810a500000289e9dcc136afb7d40102081ddd7000d50812e08eb8d700001480160800cc70094f8801208001a304059c802c0871653000034800418b2ec00c875e3bc002a0800af10015e0805a97aeb4000408032cb00573c809c9f612c0068080046900cd34846e03910000361ea87401ae081970f00031880080837980034030b40001e080031d0131048026058868001c0800d3f77ee00800e0800a39001c1c802a0271300096080076d00c43c804c0800de501caac812ed144f003124ceecc00100802fdb040ddc801408000e9015634802e039738003c073410000e08002a1217f54800a0800e3b196200803c18118800184d9f8800480800c9d009fd8802c08036ad0021b080ea08003b3005ac483d80de95c006648c3200010180600000c08009a3023aa88024150de00060037260001e2bd88c00062525880030,
  0x2009a400180800bb7004ff4802208003d1007c508024080f7630005e8800e08058f9000364807e14bb5000220800d8700c89480240800517038de482ba38e250017e081bfd3000a5c8026080d7570019e880c40800aed0cdf8081ce0805f110167c480a208034ff0004e0800840cbd0001e04b8fc003c6458d400900803dc10127fc81de51e7000014081018100569880523e8b6c004a092e9e9000020805476c9a8002401c3f00082a6d99400382aca34001e09a300014e080013d559be4801806f36c0006080283106ffd88140023b580022084386d00009c81a0081292f000ac4800c020e7c002290e568001262a0e4006608039af04db68800e85759c00a009a2b6700000c80b0025784003a0804a5d018d3882b47f7b4000460808d5f0048b4803c080112d00375c8158080b70d002df4801e080050315f5f0806011c0900012080d8d7002a8c80ac,
  0x845d2d000038803c52b560003a082027b00147c81e804b9ec019c08017ff0021b48014021664009cda981c0186080166d010b2880367e2824000c706f94001008001cf009f24823408faff1000024801e080a10b002bb0800808010513123e0807e09af59300001c807c10000494abefc8150080008308001990d0045005a0605e8005a1b9714009208001f713a8c0802808000ad0432f0801203588c006e08016e102f930801208032c9000e2480b2d867c80078081c283000a3883903022080200bf1a78000aaba8fc002450991c005c073fb400280c2f4c005008040a900fab480300801093002aec800c08053ff000ab4803c0cde4c00120815ef9001c4080420d763c007e08039410049c0800c02729800d20800c5b0ba26c81c0080263b00c8dc817c0814dbf0001548030062a7400241619ec002208000ef080015d0d2a21002a0801b41000f3c800c036f6c0008,
  0x82342b00108080181c6d10003227e734001e0802ab9027230800401bdf80060121098003c0574500014036758009c080038f0b60f0801e0800683009ba4800a127d400024081494b0008e8802c37bee0002208045ad00816c80b6039fd0000c0281a8001e100008333eda4809409c414003208024cb003f708030029b70005aabc6f400b80801feb01d58c803e0815e1b000a70801230e9d400240808d4100191c807e0f411800421c59940076294fa801328a6fb40026029938040c046770013208001f7008b8c807404531c00180805f6500052c806a7f6020000e08002e30c94f4801c08008f5387a8c809e05fa50004808001a50a8680803c0802f0500384881244d7fc0002c0803e65003ce880be08027af01b1a4808c2f51b4009a41e0e00150100001f630f00804808030df00a7d080140420b80018,
  0x801aab0f1220801c597648007abbcccc00520800c830c8bb0803e08021e505a2cc8060080047f003a34800a080008923af008066080014b080033b054f85007834effc016447ad6c01260c45d00046080101f099c2481d6a0d67800280d9e7800740800fad0040c0800608013c30490548006024ce8001e0800359561e2c803c08008f501bfbc80160793c800845b7dc00108080014b080021d00b3710258049800027803e170002808040bd032dc080360821dc005a019fe000380234b0002a2836540046080079d0147f083f2080e8db000db4803c0bd092700000480240b91d4001e08042b5000f708034080040700c918802608002390064048016080027700e1f08030082cc350000908014086a0b10000e88024080051101dd4080100800083307320809008007e104ba80800e933b4400180d4bdc000608001190357b8804c07f47000ba0802417008214832a08026ad0009d88324,
  0x460150009c0217d8007204820c00640802ce3004fa48096038fa000202928e0009a08057b50005c48054084840d00048c800e080025f0139588012080059f099304803408005a7080062b0041c5000c0801e13006e1c800e06005800540807277001840858c08084950007c880ba0804c8d00c534804808000594ac8ec812e6fc7d8026e10d8d4000e08191ad0000b0801008017f30d4e50803618047400200e216c00180800c410031f4801c10311c001a084d5af000038802a08019ab01237c8046051d38001208001855d476480541750a40006084dfc9000090805a08001f30800463010e25002a08014d500f43880500802777013ad8801e28a5640022048f180044080043f00490080b4021cb8001c08008bd00c8a08050830a4000a23a70ec04845b0a64008444f4e40030201564000e241390004c25837803ecb8cd8000100800fd90073e08020,
  0x846fcf0000a8800e03f9f400360809b590085a080e280856c03565506f00034080137b01066880380acaf800641621500068080314b004e80801054cea0001808038d5048930803c0800aed39cbb880181157e8005608000df2f22ac801e139c6000240801aa700e038803408f45e3000030803808020c501b380805e08151b5001dac81045e22ec00640801af30020c4803c08030950131c4803e081bab1001100802e080cc2300209482000e33e40106080010d080042501e1f900060e53bc000208001fd00a7c880a6080c1010004a4807e0800bb741394080060803401001c5c802608b99b1000038803c08000c10ca130800c08012fd08b538801e080025f00646480b80805efd00081c808a080024b00fa988200cf6e78050e2d117c002407230c00063c151800500800119023348802825e10800724e150c004446124c002e082939f000090801a081e355000134810e0e80600018,
  0x3d47640052080051101ee288036088904d00002480141468b400160800e1700f708804859fb08004408814a9000050818a1d90dc01b608d44cb000030818e08055b1000b2c80821653f0002a08023b102cba480120812af9003f4880a808013eb1c2588842808582350001d8800a0245c40084080023b03c80480180800239013f8c800e08007db1ad9108060088dbb1000070805a05b0e4000c585f5c0028080044f003714800e087a0230000f88042c7310c00ca08035650011a08026121cf400040e3afc008022442c0066080085f0b6ec0805e2dc5c4006e08013450012688052080064900387c80d20d8360029c2840f800c430eca0001a03a264000a03fb8800201703d80226080011501bd4481a60fab80006414c268001a082e6cf0001548052080023900fea080806888a0003601dcfc000a7929600006080d01f0046148036,
  0x80102b02ec84801c08002d7010e54802078cb5c00642aed9c004e0817e37000360800c0800dd3009df8804a087f9b100001c814e0802c390168a8805c08000ad080055d02332100e8080d98b00015081401349f00064264bb80014080dbaf0014608070057c00006816fb5000405e57b003f0083f93d0000f081f208003fd05574c80de09849000020801549000fa480100936cc001e0836aaf0001b080022275cc0036080062f1c89e080240801a230845f8800c080238f03040080e808092c30074108018080013728da008050397660001005ebc0004408002c503065880161770cc005608060bb017020804e25991c01000852ab100008483740804801000bbc8246080122301b3508028427980002008006c503a240802ab4605c02082fbb3c00bc0801ead05311c801e0805deb002d388010947bf8000e080006708008e902324d002a08029f301511880220813df9002694803c0806c350004bc8068,
  0x80010707a88c8062080017500a8e08022030ce400120800ac12d74b8801e092523900003c801e0800aa90034808080083ac2500008080dc0800595003f788020080492b0004d880121d4f64005e176118006208c2acd00006482dc0800347b0835483ae0801ab10150b082160244c400401946ac003249fc40006c081254b000398800408002dd00afe08030080348108c580800c083af99000108801a0a549c001c9dc2fc001e06b7c0001e08b8b4002008316930001048004080083f5d7734809c03771c002c080170f009ae4807e080321d0014f08022080015b035d0c80120804c4b0015a88080195208000401f74000180805243030b7080246b1fa800180800043080007f97b10900181e3b5802000801d63030cf8826a0327dc001008016f925f0d480200800335019474801c0821965000d448018acfac40062100002f14f078c05208003f5007c4480120800b7b022ec080728619cc00b0,
  0x80021d06c2dc804a1cbd780040039588005a080b9b7005d9c82cc0800e59002b04813208009e3020918803009c9e41000008803c0c7640001e19a624000404b6b403440c83bcf00000480360807a7d000428801206bef4000a080571f02d870801203873c002c022ea4004e08000ad0795688028082aae500043880540800259080032900abc100cc2db8c80014080034700c980801e0802c770095bc807c052f2c00060804d2702c040800232a49c000408011d701e684800e08150b5001558800413be70003e08686d500005c81180801591010a94806c0802ae30bdc0c83201e63a4028c081ba5100033c805a08001e74063808006081f2290004748126ce72e80092a2fb5c005210212000140b14a8001c0801aad10b30080781b3ff0001808003f5b1d0e0808c0828c3d0001a880c60737b40060078a04000645df10007eacb49400047e50340024,
  0x809acf006744804e0806c67001518800808070a50026c884ce6650ec0004087c1350001448024180000d830a848084080010d0404348030d8ef34000c045f9c007a0801f7b01fcd880162be204001a07e56800840800a21005bd084540851b9f000168803cbfde70001208dbac00020800515029608801c0813a99001a70803802842000040fb5c8005c08000e901b9e080e4080010100e7888010084e73d0003a880780800d8719f3388026094e7c000a083a9a9000468801217eddc00660800c6d435858807a0d229c00ee080031d5d3bb880fc3bf1900366081825f00123c807ed51f38000e0803f7d000f4c80100f2184006c08017f30195fc8038080253d00236c8078080b93b0079ac8018080008b28bd3c8004080790700048c803e217600001008033070009608008d1479000180802ce10060a08012088cac0138110dc40012085e84f000118803c08061ff012890800a,
  0x813f1900064080de195c64027c8cf3ec02f40deeb4001802af4c010808017950011d480c01fcb7c00c41198ec00183232ec00f608000590800595053ac100683a11b00022080100f004ecc801a09fd4c1000008801c08005a7012e40803c08091990005e8803008078dd00a848807808000c7080011501add9003c0809e1700a500806c08028d501dd18800608001f7137c1c8012080009d0799f880843880500024080afbb001c98805a08006b9003ad48048080246708373c80500806f0d0028cc80067f0a680028080006d0293288140025c1802500f7968009802c9d800c40801e250fb7f080d803d260008c037928026a081b27b00020c802e08abe65000048802a080031d00c60c802a0a5ed0005c10f0880006080277f0011bc801602bb0000a8031dd0005a041ab4001e1ae1400026033c14000a102420001406a05800040800f3113bb108096,
  0x70ba800141c0c3000709206d00008147f20002208005090080c485880380dc0158060f44000c0bd955900000480460800d2d001a288012198ce4000c07c4c4008c1a527c0022bfa12000064ffeb40164084c20d00006480160802921001aa08012037d340032080069d0311c8800a07bb4c010e4459f8000e5fded40042080003b03ce38800408002ab1090808006080016100d50c802040569400065baee80036ce7c7400a2080074b002d3880b824fac8055216a97c01880a3d0c00160802b6f00b2088018080011b01b858801e1c3104003225ba28005e0db1ec0008683a940084080133700136480c0032d7c002e1324c8004a0800419065f5c80101ebcac002a5f45a00048b481300038080036d0e07e0805a61b41c005e080164515c690802608d944100002c8012,
  0x840780014080485b00277080360e802401903bea4c00560802c0903a10880040800d0f1ed650805c5aaa680004080975b000390801a8bc1fc003a2b1208039008005151da6a882a20803b11004a8c80608ab83c001008325c90008ac803c035ebc00120801381017028802c5cc2f000160800407004cd4819e047e380038420cc8001c0800e1d00e040802608019c7023ec48012333c700042600a4c0004080963b0001ec800208000f1025e40800c08a87c700005880064d7c3402ee080096bccdb40802a080c551002a448064080011908002510120fd001203b58000060801837000dbc801a01acc0014e29847c0254097e8c001c1b7a7c0020080175d000b54806608011151621d8803008004c7c2b168804e01ffc40052080029302c088808a09fa43d00000c80066734e8010a13377400fc08086b300340480ee153c90002c0802335012ba88040,
  0x8002b3bbd8b0803e1eea74005808001b708005150081e50038023c9c00245db11400400800a933ed2dc8054061dac0014081ba1500088c802408133f700133c82b0c41e1401fa0802a8902cd40801608022bd07704c8018081f11100087c800e080631700212880182577080114075dd000360846d23000044801608008cb2ae6e88072083d6db0000cc80ba080048102298080900c65a0009264ae64002407b14c005e080038b1d10d88024080004f08003fb02cf1101da080025100f81c806e067be00012278444005a080043f00e558806a0bbbb4005401b1ec045e9eaa700036080005303124c801008f5e1900003c802a0240f000506386500016080346300f4a4808a0829f23000510805c080500300e72880e40801091002c5081687181c000641644d80030080020901f33880140803e77005a50803009b44cf0000108046071a3c00360801cc916dce88024080010d011130803c,
  0x8009e300d9988008560c68001070216800ec3056f0001808037f301ebc0804c08053450002b8810a07ab340012048d30002208021dd0022bc8078088612b000114809e7fa08000dc0803c8500c55883140802c93037ba0800c18c428004886fde80006064994002408029ab0d661c81aa096370002208000710ed504803c38270401f210000650d8e10807e4db65c002c08042c5055534804cb6e794000e422b78002408e88dd000020807068f88000020800e4b0033148010d6a9f400c0080321500b16c8012373f68018208002a500568c81e6082254900039881ce080b9ad0038bc805a43a368005808023b109b5c8805c0c94d0003a0801c330d5ad4803608086630010b080125e3974000602f9a0007822d910002010a45000224895ac0068081a5ed00064c84780b442c012e3baeb00028d415400018,
  0x4ab6c00060431c8003c078da000760802cef00054c80140918dbd00004c802a3fa5f8004c174120009003870000600801bd7007440800e080055153560480e408052c900505c816070bbf400302ebce401b808245e10000d482680838bc036808002a507f724806608021c104f160803408058ab00c4988006080079f0f2bd4800e0800a99617f30803a0800b9b057c0c801a0869ae5000158807e080c46f0011148006196720004e080047f014314806408002ef1bfb4c801e141a80000c0d5138005a3cfc6c00660800de700bc28807a07109c00243fdaa4005e03825001500800095936b10821e18b0bc001603d2780090080087136cd08803e0800b991dfac4803c0800649002d64839a042960016a1eb77c001e135af0001c0960180024083b26700021080920800259008a64804608000671ce360801a080004f080036d0d4f6d00046896040096,
  0xd9b78001e1000013681804801e438930006e71a844011a080909b00a040813608002590ed29480540807e9d0002c4801809030c000208002337b33f880100800d8b135b28801408109db004b508016084951d00006c803808037f10013ac802806f0fc001a08027c10210108030046a3001920803a6303375480543c4cc402d602039802a4a4a51000080808eaf00ec608016081675d001e3c803603a8d80030080014b00c2b8801e0802ba501eb4c801408007bb02b8dc80160229680008089c180052094be4300000c800601bdc800080800f170ad5a880285ee2e800ba080035505da148032098320005428220800960800287052b148018080059901b41c804e0800905078dc082141f5a9800c60800d134a7d7480081b6614027a0242280026595c7c00b82e94940090110a0c001a841858000a0a5c54009e22be980042,
  0x99ddc000c67136c02e208145d90000e081ce083030700008c84b0562a5c000a0802c8100429080262f9bdc005e3e0a1800060e3f6400060802a65000b70803008005e71bc0f0803201c8ec002e133b300006095f640036083ec99000228808c08025e10034c080180880e6f000070800a076efc000608000c7080010702e8f100360802c39032d6c80060800745172e188050080473500855880040e7570007e1a1c84000608001f7063828807e64aba40014080161300454c81860404980012023b4c002e01b1080042080005330456c8030042e3400360810765004ed8807401af6000046b53f80024080f2b1000450803c08006a123a6a880506dcb28001e080319f069d3c80280823a67000dec80207921c4002804671c01a6080085d021ad083581b46e0000c8ed2080018080127316aef880242e9d7000541171080030,
  0x6aba3400421283b0003c0800e6b04a9488034071e5000847dc1d8001e1d32bc003079e62400781e866401221c9108001e8ff6fc000a6e76a800060840a2700036c80d4080616f003674800a08000fb0729c080502913a0002a08001f7b3cc14802e08109b7004b30802450b668009e3aba94037c08035410012e4842ea456e800640800a817cf350800608003fb08007c90050dd000e01a09800064afc540052130608000208007c300a84480420800bb900d1b080120800c0b5b126c800c049ffc00222232300036071d84008408001f303924c802a08012970c55c8809c024b70008c0802f7505d218806008029230027588022080a47500aa7c8048080623b00936c800c20060400420816889000eb8801e08002cf2fe704801a08074fb0009f88004080026563e19080485146e0008c08150790030e88022080143306e5bc805a0805c75001f50804a,
  0x8002878d3a38804408003b300b060c0a608003290e6c34805608249710000c8802a08018f5054bd483161dbea8043a08142250000c481de080032b1e187880240800fa102739080020970f4001e2901d0001805e700002209e56cb00000c8018080348b083f4c80201ba1e4001202b16800462d1a34006619f3b00042d100c4002a6afea800a802ee780014081098b002080805808023f90abed080020800bdd013c048030080085f005f6c8034080001d080064d07b44500083367ac002a05366000c608045af006cbc800a08003f108006fd005d01002a43b2dc00860573e0041a09dbc405c208004cd20ad98802a081a3d100012c803c080016761b9e480260a6725700001080460801fe1007a3480180800755024e94803205d7d0000c01f628004c08007c3002d008018083fd0004a085a8c300005c80288b020c00360964800038080007f0845f0802e08035770007d48050,
  0x81415500383c802408003ad0129a4802a0800ef90089a8806c0acc90002e08204eb00138c8006080050b0084a8801e2f6b74009e08009f55f35f0808808002e30072008030080021d5d8e20800808001c90531b0801c03f3a8001e2e4b8c002012622c0070081d81f000a5c803ebdd48001260800a1301ec8c802e0cca0800307c2ee8003208000c7012c7480460802a890022c8807a080205f000df480a88bbf4403640802069001dc480120800425025338802a02187c00bc08001154bb38c806662cb4000540808687000568802e029f04001208020ff007cf8803e0800f1702563480dc080421f0079a4802616e278019e08009770040b481020801445286f188004080155f0151b0806299ce84006a0801c4f0205c88006080018502e6d48008a61e6c00343b409c003208663ef000130808808002d70800959004ec100540800fad1e6138808a100003b298b6c8014129c64001c2c11a4001e,
  0x34eb3c0028b078940026076d38003a0802231001194800807834c00342ec0d4005c08156d7001334803409d355500000c80367228800104080011508001fd149a2900d8080f70f000d7882a60801c450017a4817a01cef80130727b48003c08031610021f0806c08011a10f7ed88038080059f0916788034028500004e8412e40048080042d00459c800808000c50800bc802e0800dff05c7188030375c18000c08118cf00015080060800b9b0402cc8012275f400002080cf89000d0c802a11cb88004c0806b9500243080923fd46c002e08000350c61b080140532280066080118302a3a480343c61d400a8080036d020f7c800619a5980002221104002208ac231000030801203e61c000808384470002448070080d28900014480bc0803e5703b7a4800a080002f080009506e911013a085bb290000ac8148048474061474dcec0016080003d3f130880180800c830071288062,
  0x800283013c78808808008598cd85880060dae4400540802c770043d4806e025ef800460806493015d44808a63af0800d208049d3001f1480201007ec01840845f3100017483fe08032f90023b0806010ced00018080071f2c88e0803028ab0000340819acf000378806208120b30016b4802e12e8f8001e0801faf04c0d48038521e3c0184080022d01a10c8188080080500dd0c80180801591001e3480880802903001434803006798c009208001397b763080160beb54001401e884000c12d03c004e082702b0003e880040800653080089f002ca1001a0322e4005209d5c93000018800810d3f80022080021d056ab480ce1dce2803d808001bb036c2880880802ccf0038b8806608003012e38fc812801bebc0010c1521c003008000ef37ea44805a020a18000c08002a500561080240dc5780102080010d092ba4817c080fa2100064c813808053450011448004246eac0050,
  0x80147520e7348012080bacb000150800c08087f7002148800c162180007808010a30014108038d0c7e001c608facc0006034e780018080071f007338800c0ecdc0001e08eb3fd000024800608a742b000078800c0ca920000c08312eb0007388050907f880072080215b0016548022080395b038a00830808145c7001790849e0801a0500229c800a062520003008001a30800407009cc10068067c10000a0db264001260f108001e0866f6b00003c8012080b65f001d58806e4c3acc000c06d04c005a08000d3278cb0803a083704900009c80ba056118005606a39c007208002810140088004080010d0b0df08050080014b02ced080600296b0018c080cee7001a68804e4f1954004c8c7aa4019808017630075b480e6082048900009880ba0806c2b000e54802e1a9da80018113bf8000c08007f70087f0803c08003a147b0f8803c080107b391200803608029f3003a74800e,
  0x8ef6ed0000648058080023b02b86c80143ce804005e091968056c0800d870884f082be2b8bec00120800b47ab1490804e080052902d50c800c100000b37fa14801213c138014203ae6c000c1aa95400060808c17003b708060080121d005df08054081b2d50002e880840800c07002d0080a43a4e28003008130b70019b880be08003cb5b1dcc8044082967700058c801c08003f5036aa4801808006fba22a0c801208010f11897c88036094314001e0800445013260800e080cd4007c08246430001bc8066cf14400176080472900623c841a0803dab0094a080d2188a34002a080105101ea288040080026b0e2a888042ccfe340096045d080020080422300074882dc08234cd000d0080120801df9001714801c0801ad700396c801e01a92800364119cc0018080bdcd00015c8014088b807000044804008008510023ac80200809e23003c4480062a03280022080067901cbcc804e68bf980012,
  0x80006d080008b0866010028080027700fa50800801c8a000480861ea1000230812c0801c330ebbb880781e8d680028080280d008868800c0442e0003e08006b9013e7c802e037848002a080d3eb00018c803208003df003bf08058080e00300186080c208071f500133c800408085d50114fc80e606eea8007e080afab005d04819e2f357004e608002dd080035500b45d003a08667190000f0802a08006c54bb10c80120802e9d004f3880120816abf0000cc800608000a3715338802c8898b00070080b11f00177080020802dd30748e4800a2b4898007e0eb7f40042080e6800068c1edc00182dfd7400a808000df2286b48116065ae0001e0810ba90003d4800475cabc0008355ef401020801e2b00476880be08007510383c4805a080f847000ac88048450558003c083a3d3000090806c08009ef078d9880501c13f800720276a40028086e4c700002480122175c00024c2b6c8003e,
  0x80125307a978802e0800ef900102c80540800d3f2f310c807eba6cd800267650ec0016334e600048096b70004e08005110515f480b40ac8b400180800283007674801e03f720001808134ff002af0807e08b6d4024c1071cc03120bb278003c0800b23092c40811408ab7b70000a8805408008cb465390805004f07000344dce98004aa7b81c010e0800c070285f8802e08002cf5aab54804408041b7016a3c80b4040e4c002a080152b051478803c0937600048239b300076080044f00cc24802a0328b0006208007130704cc801c05c7e4001a080051700efe08088080047f10ac7081c419d0d80150087b15500006883cc049390005403f838004208018b9016a4480160ecf880120080002b08000fb10cdb902820c5ab4000c0803b530081fc804208002b363d96880120809793000414803c1da33c000c0800de70936fc802001ee3c0012,
  0x80df870002f8803c080d34b00014080ac03eb6800c6100005398a4a4815c0802fdd06bafc802a4285b002ca080260f0162b48050081d6f90006dc801e0877d1300002080245c2d0800123c75a40004080027700e94c800208008216d5758804603a1f4005001c72c00601582f4003c0838f9b00008c80540802b3300683c80580b8b9c003e0982065000010808208010fd0015fc803c23d9cc00440801d750009a4802a16551800ee8b5a2c027e08000d3d5610083b408009770098488018543bf800b2059484000c02c214003003e814004409aad400281d2f5c00380809bb70005fc8076022878001a76039400520800709510180801e08000c1d9cd1c8054092f12100000c800e4e2f8000160804dfb0005dc80541293540182a2b8b8008417bd2000300490c00004080558501e76880260fc6dc000c8404c4001e,
  0x8006b90045ac86ac08015830125ac80483c4644002608015650351888022046ecc001a1a941000d6080075106e73c81860800a39003f18800e080023b00a24c801e0849997000080800608067270006d480ae0800e1d078248803612f634001008000b5080040f045ef5006848f91c001208004c1012cc880f00801c45036cb8803410e090003c0805789000d6880960800f310a629c807428045c000c0800ae7020c74825805396c02160b909000d20807bd3001ebc803a0800107046458801e66cec4003221a558001c433e6000542345b80030051e58008016a288001608003f100c92480300802047012f0c800c75be74005a08036af009780809e08005ad00517c800c024d940030080440b04fe34802208000ad080015d01fff90006d0d34c001283f41800a478e4d0001e151f3c007608010bb03f9a880cc086294b00003081ac080f233003f5880e208001bb08003df00d98d003e,
  0x803455001bec801008006b9a62414833808088fd008dc4800a080006b0a068080aa78c4b40042080fe5700144880701251d8003c0800b1bc39e7080a80800463035d0081324f0f5c01b234f298002401a050004c0820947000168803e0805539031f0c800a08000bf094c388074060e600006080b04b00115c806a056400014a0793ec00800934ff500001c800c08000df0800407039fbd0040080139111a5348074080017500dbc48070125a2401e243e958000a0803a2705a4d48036080009501843881bc080010d0800683011551035408d240f00001880ec08000c109fb5080a216d83c004e0892b7500005080a008311470000f080d208005d50e8cec804e14b050000e0809b35003cbc802a46e800001001e1e0006209301d1000034805e08017cb1f1a6080200571a0000609a3cff00001480ac08059b300033c800208287c90000988036080d2fd0089fc800c29d68c00ae133b5800400800cf7007038800e,
  0x2a8468007208022e10104e4805a61948000760344f400e008265fd00011c80b40926ec01b6034400000a07553400600802c0900bc64801408017d5002c448022024e40004e082185700012c8032081043900064081600800107080015117df010048081ffff000090807e08000ef074acc800e5de93800645ecdd0000e11f7f4000a0823d370002a080140ac82890000088040080155f0028088080d8f5680190080020b282a08829608173c017808004c72efb54801e08001e701c8c08006150abc0026080c307000788801c0801f7504b690802a060c3c0056080151700a7b081b4080064d0063a880080d1318005808022670080e88026068414002e039d2000140b1d9530000088136080013900d17c80ba01ace8004426cad000100f33300056080366d000b2c80720aec20008808005570199b0800c08018ad1a95f88044038ef00012326c140054,
  0x30c000036095d9c00ecc067b400161c587000240800d85080aa8801a0802c3900424c8126080060d06675881320800655177ecc807e028a78014a293344010208001df057730817408006fb399748828c0830bb10005108060080079d005a3080c8081f9b1000380807c080058f00b8988006026cc4005008257a500055c804608011151cb750804208030d100b634803c0802e790280d4801ea78968004e3eb8fc00420800a6f08ef988006080119b0b22e480060801bf7003a20801854f570003c0807beb00d2188026080706300028480282bc02c0002149c0801b6028f3401988ab45c0030080156b000afc800c3bea5c00f408002e301c11c8116023a1001a20800a4900378c803c1d0c7c000e08000ef015a288058081813d002838805028fbc80046435e4c001e08003f5007980804208dc54002a080049d00ceb88012080205f000c84804208002f50054008374,
  0x3b628002c0825ac9000100802808001df4599f08018080175d000a808018040710000225b814002207dbc800cc06e4f0001202097c0054022ddc00f834bae40028c6d08c00c60800bf50214f8811c0800fad437c608256027084003008013931d694c805a028aa000860f9df4006a08004450ae600801223f844009808000e9098f4480540800133035884803608013f91a3fa880ac0800047106bc0817c0f282800c6080276b0727fc80460804e8b00a650801808057c5001b0080480a935001580800ceb1f2c40801e08016e5002e0c804208006c5006d00801078b9a000483a0590001a080238f01a8fc810e080148d063e0081ae3f966c02be10e7f8017608013190013b4803a02fb68000203867400420c88c0003a08189850005ac800608006bb009b40801a141f2c001c01fb84000c0800a9901bc9c800e598de00010,
  0x864bc100010482c80a3956d00000c80f60801583131b388074080f779002360803c01ab48000a0800db70012e480360800dd30ffa68801405c90000060c04cf9000004807208003b9004bb0811a08f3b39000014802a01a728003c08119e10002b081d80801fb503ee20801202339400240800f67252f3c80480984cc0002080023951c0e0805a08003a900cebc806c08003731744548004080003b055aac80ae96a170002c06b708004208008150020b48096080da5900329880220801c130d818c80389f02b400360804a7d00f6f88030d093280030080fa1300353880b808071e100049880620802149001acc82e256d85000f008fbc1500001080280801093167d60804801b210000208001c90dc6248010081bbf9000084800e080f8ef0012b0815416d868003e0803df3002b4c80ba0805c89019258821008037c9005f18820a080025f0766248012080adff0002e080280cd89000060800859006abc800608004cd3aca2880f0,
  0x3a4da00036081ded3000f2c803a2d5f400008080049d2053f0800408003ad00835880182894b8000c067b60001401cb880094080220f104df0803c27d6c8000c026700005c081c693000d7880841e544000220802e250045fc807a0800071049c28806405514000c0086fb870000c0802a08002f50059dc803c080010100dc44809c0801b5900bbbc803607d670038c080037300ae5881720801b83001a4c82c408007e10363e48162080303701c48880c6c1cc140008178c340018080016f032af480100801d3902b7dc800ec4030000068cb234003a080188f138780805008044d702e6608018081f6070001708066088e4890000a480243b383c00720801951008c08801c0804dc9007c808008080153716a8f0807601bbc4000c14c5bc006808009a30020fc80040290dc004a080add5007900801e4427a400a8080169f01efdc803001b994002a080018d23a8c0801e,
  0x2e430003008017b90104908078099260003c14b2c800120813d9b001aa48040032f04003215002000c4080001f0f58988026080cb99000124801e08cb70058e0819211000bcc802a04fa2002d6024a640034058df400a2a5f108007e08650e3000054801405275c002e1b6d98000e733b04002404c06c003005be2c001c08003cb02ddd4801e0494d00072aa4a5c0042080012500d45880260800dcd02dbe48004080280d02fb44800608336050006a8802c08029a107e25080520810f330002dc806008025b1005d84802c0802285001454807c0804333003384801404fab4000a0800e71079ec080a2080094f02ad8c80301a067c000e0800617006b0080c40a47d8019408005d50058d085825fedcc013e08005adc3f050800a72bab4006202c2e8002802605800fc0800f470013b0802a41c70c008005ca1c001e,
  0x80017b02ea54806458b3e40050038a04002a070d60021a2c5344008c08003adcd247c81600801a930f46bc83aa08061b5000a0081601580400038086e0c90000b0805a0819727000994800408003a9020694802a0802717002ac0802608039950005a4801028845c000c0801d3502db0480684dd28400360801d390af400800c08086410039f880c01d9288000608012fd00403c801e080006713cca0804038ffa000240800b3f001b7880de08051a3000564803e0890dff00002080660e4344005408efd1d00001c8082ba289802fa89970c04bc1a7e6400de08097c300f480801812e070002008000351e9470800ccf0a7800460801d3f0f150c8042509b0800140801b23038140802a08016a9002f44801e0c08f0005202463c002442069c0024080bed9000354800e08018351c34208040083511700012080140814425000148803a12c3fc0014162d940036,
  0x8153d1001fbc808a2b65a8003c08003351e6840801a080017501708c80160800f4f0bcca0803e082b26b000224801e554818004205b4ec0088575cf4046e0d7c28005a08009050da9dc80a20800277c7ac408120080544100030082840800c2f011b7880340813cbb002b50801ab8ff24003608d8500018080fef5000f40805e080026bb51c7c80440800cf10024a480c6201790002eb9460c0014080ee0f00034c80120801a0300e788804e3a657400120801a110313b880340af3200020258da003661816fc01960211c8000c080002f08000bf2a5fd1000209712c001608358eb0000608056080017f00ca1c810e080026505db38800a080470f028e24804a05f4500024080052f03b498804807b058003a0800059423bdc805007b6ec00160807a930187f8809c080001f0b7d2080666a59b40068083ccb9000254801e0821b4b0010a8801c0800125013b90801e080a2af00497480bc,
  0x80ded7000378807e051b3400080646fc004e4b4ba003242610b8001c03702002f61bd1cc001208039a7035a10800469dd28006c080136901a6d0802008019b10012d0800c08000a3098798801e08f250900001c80060868d0000a45f09c002c0800be146e784802202286000060801543000edc8036043b7801ce0e040c000e0800f07513130800401c7e8000c080042525a2b0803608440d5000444805402b164001e080010d01bb40807ec67b0c008c03dcf403660531a0001c091c98003818b7e80016086485f0000b4800208001eb00ce488030bd896800181ae8c80046080358f00d9d48062046e9800d0086bc8011c08078fb0002f081c808012730026c0807008001a50602a080062ae1b4008601f1c80010827fb8001408000f116e700801608000a30800115022f75005015280400d6027168001e,
  0x81273f0010a0804608014710043ec8122087a90040cd0b8e8025e08001df00804c800e0802e7f0025a080c4080037114632880360806bff01851c8054039264003e080141b0060888030bf5dc80078035c18001607cfa400380f22c40022080b71300022881800286080144a65c900020b1b150003ccb841800240801b7f0956f0802807fbc0014a080958f00030c8062080285b00c59880c408007130b8da0801a0801003190514801808002f5792334801e08009eb00b8c08042081181f00035c800c08026c9080594802e181ab8020c08f98650000108396080058f08f2dc805a3a01b000962a899c003603f658000408013000060800fad00216c805a0219f00024026868002c6312b0002e01b684001e080007f0a5d9880c625a64c0078a2be5c00ea080179b0082688096080008b03549c805a23b698003e52e3640022,
  0xa20a20003208011f502e5bc81960800823013f508350043bd000820800c41001884802008019a9003bd480420e0c18002208215470009b4806e0e6ee800ee01cb0c00444d40f40082055e6000623500ec0028080b0e1000ccc804a080144d002ae8802a0241cc0078085a1ed00005c8064338304009e080003b045370803ab4326400c00804613001f8c843e0804c07000cc08014d308c80046080c3cb005cc480904c3f5c002608000b51e56e08048080100f005db0801014bbf000c20213640052080050b06a8a8815c44d6f000506d0cd0001c048eb800720f4c1400081ac0cc00125167600054080092b002de880100800517074658804a080007f0519bc80c403a14c013808298c00260d3b80000c20a8d80058080db11000bb880440958b9300001080b443e848000c079db000300800ae53279708018,
  0x28c44007808009055e4dcc80ae02aea000380813c4300109083decd7e0400166b9d480006080038b08610c802a02d0780050a0485800166e871c001403ecb4004c0823bf7000864802a0802ff9000f78806c0800c25007230804809a56000cc08102ad0001c8803027a338001a16292c007008047a501e3fc8030021e7c001808029ab003024801a080fe7b0005b080d808001b102e06080120801dc51335dc815406a9ec003c094522500000c803208011d709de988012023dd403b40808d0100379c81800802395022dd482a0080510b000d64800608003ad0105e0808402eee8003a0800443010c5c80361fa8680036080240502d4d480180805fbd00051c8042080025f00745880ba080483d0107948006080004f02d7088012080052928563c800e086569f0001d88114ae6850000a0d008c003c08017951978a4807e080032b079578801e19eb3400aa091418007c,
  0x5d40e400360800115011b3081e61ac2b4006408006550038f4812208003cb005de882e8080015b95c09883ee08018d700693c808c0800d6900157c80160a65a8001a08025bd000904804208018df008650802e08001fd03267c80300801f7b00075c802407c1940014080008b080010101b40d001c0812dcd00090c801e08008330025b08008d66a000028080c317001b30800281307400341dad7400560800ac1016468818008148c3000a1880f40338d0025e34f074001838625c000e08008f90b38b8803c08026290048b0808a1ff7d4003432e8240048081f9790001d480080b960c0024080796900121c80101054bc000e25237000a03b2830002008df42d000050800c7a8658002e78f72c0038148b4401c80800e4b17780c80280c662400080800eef2a5624800a03a5d8004a080d51f003c5c836671f018002a0418e400760820f23001638804e,
  0x153fb000520a1a84003008000c50aa6f480080863a85000094801808006df005a04804808002b31502248088080f67f00102c802c0800199013c34804208001190800281058611006412775800085743b8005a080321d058d5c800412aca40098050ee400540805aef00158c801808019ed000934800a23646000f80a89d00262080022300c42c834a057518000cc19ac00088080108500de30805a08000e583fe14804a0888f7b000068801c0834235000450800225282c001e0807fc900275080a0d62e7000240800e8704de68804a091fc400120801915001f10804c0801645075348803c10e7e00048080164f11ad50802a7565c400020a9a08002e28af64008a081bbb7000768801808030d1008aa8803e0344140030090d4c0048b7f9ac001e080332b0044b08042080150b08d644804e080071f351730807e64c084000a3d0d40005a0981e40038,
  0x83fd370000b4815e080151f1a99d88048050ff800580830cad0006188036192f5400181977b400060f44d0003805104007d43ce7280010327af8018e268474001002b74c00060801105011df0800c08425e10002288002c99434000a062280003c080121f038028800813bce800a030e77800660808d7100023480380811e870001048022049f0800080a78903000008802e2c210400063dc14000140800dab00488880282c7288001401ec20002402aaa8001c0803c29040860805408001cd00a5d8807404693000841292380070934b18005c0806c91015f5080040d1598007202de7c0102029b80070208031990014ac8006080031d007ad080441397a8008441c4e000160800287005724805a082ccd7000300804e083f887000384802c9aa20c0036078d60004208028070005cc8006,
  0x8036e304e7c080580801aab13e93080203b7c10007e080c395000284800c0580fc001602469001e0080035f4e231080ce08015bb0011ec800608153a70003f88012bec3240066759718004c5461e0002c02b148000a08006a31deaf48014080061704c76c801e08003d7004db0804c149628002a1a181c00c0d45cd4004a0809b2f00a810800a09ea3c002a03be98000e6385dc00060800269020e40801e6f5464003a094d5630000308050080024103bb3080be0817a0b000bdc837a0801fbb00070084e4080026b0be578801808023ad0008b880380a70a8001c1fc860001808006170800935002eb1008c08004930084b8801008005fb00a8a880061b48b40018cb5ac4000e1d15e0001219bdc400220800d850da5f880141e1510007608016c300702c8030085ea4b00003c800e0800a39032548801808184510014f88016ab5acc0014080a6f700dafc8028,
  0x800119080044501276d0036039818007208085b70008a4800608a042d0000b880400800e1d05290880020807207000db480fa08005650f98a0806808190c100193080062c46f4007e18d5580028805cc8000e1d5c0c00300800043080017f1156e500124599f8000408005bf00acb080321828b400061488e0000a0649ec000c08375670000cc8182080625100049080d608009c7849bf48230080aa35000614802808005f30572dc821008003130a5ec4811a080026ba8f3c080480336f000501c0db0000408000e501eb88800e0815e9f00040c802a080281300b16880360804091001d54808e53b29002880ced00005a0800d3f19188c8020085ec9d00008c803004078c003c4a1bec00c008003b318f34480300230bc007208033fd02377080d0080cac9001b308048080059914874083f002346000180458100008080166f019160801e0801b2f000f2c80122146c0004e0800ab583d5e48072,
  0x80032b164620834608013ff02cb8c8018d5ef64000e08114800900804409001fd880dc02103000500803cc700ac9080c4251538034a03947c000c0baf54f000004801e080006b039220803408009eb002bf8803c0ebe00001a065f2c001c08006d349575c802c08341210000748006081b3fb000170802e08027a70ab3848012054f900098b30c8000dc0444d8024c08064930002708024080026508c568800608cc4c00385507bc00580802f0b00075c80320807133000638802a08044ab02b2dc80180805da90007348096089a5d100005881360942b5f00000c814408024d900f8f48050086df4f0000948048082483b0001f4800c080e05300022480420802fdd002a28803c08020ff06203080369300c401027b7000004602be6c0020c67bdc002445ba5c00460800d1f0048608156080017f01f20c81f20800b6f476610801407b1e80024080089b9e222080940808ad7000be88002,
  0x1000527005fc88310081b415001a28828a0809113000a6c8022081fba100063080020800293c09ff4803a0800097080031d082f690006b17d64006ec715100046120e6400060801d87007d2880120fa56c009c0802429000e04803202efe80046080fc4f00171c80300800fa3003f6c803c12822c006eca60a80084680090001e390964002408003d7004484804608018d1023a00823a080006d08001e7032eed00206aad2c004208041f3000f0880727213c40064080019921d0d4802446f94400480800e5901962c80b408295030001a4808ca38f7c0192080e143000b20820809c4b00296421c7c001e0800293021b688028080038b099f7880120801cc9086064802626dfb8000c07f2d00006089d58900002c80420800107080042502654100960800ed51b67f4802e177d9800120801b59001d948024080008310c43480602a2b14001408002a5d59d3c801c216e1c005a3eb158002c,
  0x818bcb0003fc801e04daa80012295014000ec21778000a03009c00a2080e831000150806c260fb8008402dbd0005608059ff00fcbc80180954a4004608001e70087d8848202403401da080411502f09080240813f870003c88048025aa8002808012d10769f8801450c800001808049e10076908010b8029000a404aed800221f1b74013208004cd018540826608056170237c48022080207d081570802008008cb004c1080045b3368005a34287c00200800a570027c4802208325d3000390804e0221c400800532b4001e44a548002810114801080ecb68002c05ed60008e038e8c0258395f1c002a189a80008004088001bc083fb5f000068800608002dd025ef4801c096eae100000c800c0801ddb032244800e80989000280800137020c408024080fcfb000708802608008e1081274815051175c0042,
  0x8000ad080020b020125004e08025d902c6a0816a08026d50d6334808408004630391cc801e02180800060d172c001608d390000c02707800307476a8001e0b730c001e070ce000ba6658d4000608001910580e0808a085b97b0000fc802a0c9588001208026f500324c803021e97c004a080f40d0006208096080139f0539a4822202b75001420d8624014c1c52ec00465b40e8001811da38010804b2e8001a291e8c000c0265ac00309d81b401ba2c161800123944f4004808b77c00260b31213000008806408224210007e0813a08009492fbff48204262e9400480b1bd4009a08146990013e080500800305035bc082229eea6c000c305e3c004808018b9005584820408000a708001af0b138d001c080006b0217d4803c046e8400840ebadc00260800065080040f0e6f19002859eb18001808181510000a88012,
  0x9ef32c00940800de502085c802ab25e580018080151f00cc1880c208019930016cc80240813a410002a481a408004690a13548118080247d0090fc804a05cbd000d62ad6ec033c08005ab0e60dc824808003a18287c4802e23e1a000080800b5d0916f08024050158001e0800c5f02b8c4804208114710024688052080199705ee3c81320803bb9011a008014080058f0064b8801008001b101a2f8800e070c0c008202545800147acf50001841b940007008019a90044a0800e08015050021dc80b40800f4d00181480040243cc00620801aad00b59080181acf6000546d1d0804147cd470021008002832b13308028022ce00014036538000a08000d308000f1096a1500140ec55400040805435001c448012080013d0442b0801213d81400cc08020891668b4800e073648010884e758005a0717ec001e080463300e1e880348b9a100042b822340048,
  0x1dfc4c005a0800fef1727a0802008000c508001b701a861000a08000c708000d30210fd0096080149f08cbe0803c080001f091488804a08b414001e080058100ba88810808007510023a8808e04b12c05480800cfb01966c818c0753740052080cf4d0005a08066080061710ab5c80d2080062f009690800808008a55343a080e40801b2f0b50e8804808000b51d3d28800a080fd6f00567c807808001fd00de6c804e0815061001998806808011630027688012082244004608020ff08da68800208866ed00010c8030080014b05585c8016168498007e0d689c00d408000c7547054811a08001eb1f0700801e034114008802a78c01381b572400d2081cb730001e0837825e5d0000e03711401ea02b440003e08418db0003448018080071f361954806a080b821001740804a08001c101d7c480040ba06c00202bb064004008012fd011de4800208005fb010ae0801e08061e100042480040800c7303e844800e1832800066,
  0x900c3100003080607ec1b00030080160f001fb0800c03ce88002a0800f5301ec84802a0800869003090800e0802653004264807c33e9dc00120803c6b001608803c08007db942780803c0805f27000708803e080ac9d0005a480280ac1f400c00a967f500000c81c81767cc00960627000026080eef1002914802e08058b5000498804a0854319000034801e082e2800e80c514800021ad2bc002a08dbe81000020801c0338b8000c5ecad00012080044f00b4fc8026080042d00bc2080520954df300000c815e28714000060801ec7000db482d0080203304c01c81c2d5e5700126080026b08002ef0180f501f00805563000cb480500c7a14002230f30000126c5fac004e1029c000600805800054080eb630012d88024080035501935080380204e0008e029244003208003c7066ca0801c080028308003970084a9003208002810a927c803c0801df9000dfc80165516a00006,
  0x31b7c0072095918000a0222b4000808003ad30d34c804008000671db4f480f80802af101ddf4804c081afa50002348050080146b00356c80d643d1f0000c0800455080047f00b5c9001e080193115437480260619f00016080033d1c494c8078048a8c00720800df300dfb0800e209f3c001e52d96800068cd31c00ca0aa2f800904bf2e8003c0802db3011340800808125a10000d0800a0809167000c24803e080a3d5001a608022080019900a77c803646b5d00336d5ab84011408156bb0000b4801210c158002408001bb1bf270801a08002a503cc948016025e30001a08034a50005ec801e042320000a027804001a033d4800d80800b9b0089a8814808008bf08e8a88128bc0ac8001073b888008c8d1210001808001f3010de0801e0800d5577f474806c08361d500007c803005407400de059b7001b0070b50044a9225040016,
  0x80031306aa9c80240434240004081ce1900008480020802ac50130d880700802f29008f288092044eb4005a0b4590002204f83c002a08d6a4d000018804203bcf40014334c6c0028080135d0247d4800822bacc0006080040f322000801c1673280024080026b00e280805c0805a4d000f28810c08001a50370b08060080175d016bf080b008000830967d082380957600672080059500663c8002084e09700011880220551ac0042080085d413250802c08013191791b8801e08f03ef000034802402b084002a0800239639ec0800c9afa480010b69568001428c120007017fa00006e0edc1c002419eab40028032964000e080089b001af080a008007ed26d1b0802a096e56500000c808c0800edb17860c803a59a93000300805f5701a3108062081f3130001948106ab73e000986cff10022e080ea43000e7480180817eaf000494845a0850d770002708032,
  0x716e00082081c5dd0000cc81160800f0b041b1082f4080b5990003388408080108514b568802208010a500bdb480501786dc000401fb0c001408005d144372c8028093c5400060840d63000588800808594d30000688084080220f02c710801c128a7800080800851029a68803408000bf080047f014f4100f60801fb5001944800656ccb8001204a4b40024585ec4005c080036d08003a90046b500a208136430001a0821a080002f05f94c810208ef26f00001880140e320000400800af301cf80813e0802a010838ec8068081947d0000d481a8080079f0d304480f00800e3b04babc83027d2f0000109302a00026165e84002e0864d9f0000a8802a3e6d54006807dcec001c0808341002d0c80440811a730004c48030080283d001bf4802e080011b013ba8801a1509dc00122f20c0000422af580104080033b01061080b4080023b031d6886d60249e4002a080e129003be8802c08004e1080c30805a,
  0x80389900269c835402a9d4004603e5c80036080189b0a97c4802408032b70037ec807802e9740008401d7400307b898c007208006fd8ec4508348080025f0800871008a41000a08220c002408afbcd00003c804808008db003204805a080dcf90016e0808a5d8964004808024d701569c800c080224f00ba9c802408017d5211ac480140f0dac003a0801fe1009f00800e1b487c0012080c9110058c0807c080006b0e2c6880c29495a4007c12936c039e0802f4b03c070801008026cb0f8cd0803cb684b800620807de901072c809615fa7800640817fad0000c080080807bb3000910803c080183707dd98803c318bc000485eb4d0008a080007f08000e304a895003a085d4ed000138808c0bf690003408005d102eba88096028cbc004e019ce0006016d16000082363f00066080198100345480589cd7dc003208000df01efb0800a08078e500aefc801e4843e00020,
  0x804c8d009a98804e080019903143481763e2900029204a25c0002060538007c3206a0005408045af041b988062987164016801b56c00280800dab10ff2c8008080d081007ff4804008027c100a9448056080157d1b79788046080a41d0021cc80203c489400164082a000d4080043f06608880220a052400e008017bf1741948016080ce510007388108080021d019338806008016130025c880500517d800180842817000068800c18a6f000dc1c7988002c080480100f68080a00801c190c3840803808038c900a37080f00804dfb005b90840608000e90800509036dbd007a01ec50008e0805f77001974805a0c6120005a08072550024fc801808075fb008c948006080098f02ec50804a11723c0028081fcd50010bc808c1467a4001e082688d000088802e23066400860826f0300031080ac0806dcf0082c8810408002ef49b0b080400800851b9f97080540af098006e0721c40018,
  0x85079100024081340800409070588803a08001bb111534800e080ffd90006e8808a080143b006c7c8094080011b080014b121a4d0014080038b037b2c803a0263d0006609072c014a080035b746a3082d00800355be04108050080183500b770805a518a74000c03b78c001e4a8658001e0800e1705a6ac8016080006528f1a0806208169d3000c5c80120f2f0800402329f800bc08003470c9380807008006f700d8608030080006d08000ef028bc1008c0442a801560800cc7002dc481787f1a8400180d42bc0032080036d0052888024080006b290590805a080b1e500015480b44d9cfc000a0807f33000780803004f4a0009c08007e1028cc88030,
]

theorem S0 : RSFrame.seg 52065235000000 52065235997860 0x410400000110500114000114100000414410014410104104000000110004010004104000504004104004511105411554115155415105545154555541155554554515544155155151455405545450104545154515554145155555155554555544545555555555515515515555555514515555555555555555114555555555545555554154555455555505545555554155555145515515551554555555455115555555555555555554515555515554555555555555555551554555555554515555554555155555555555555155554554555555515544555554555155515505515555555555555515515555551554555515115555555555554154555555555555554555155555515555555545555555555555545555555555555555555545555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065234991808 0x0 D0 7581 = true := by decide +kernel

theorem F : RSFrame.finOK 52065235000000 52065236000000 52065235997860 0x410400000110500114000114100000414410014410104104000000110004010004104000504004104004511105411554115155415105545154555541155554554515544155155151455405545450104545154515554145155555155554555544545555555555515515515555555514515555555555555555114555555555545555554154555455555505545555554155555145515515551554555555455115555555555555555554515555515554555555555555555551554555555554515555554555155555555555555155554554555555515544555554555155515505515555555555555515515555551554555515115555555555554154555555555555554555155555515555555545555555555555545555555555555555555545555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065235 * 1000000 ≤ n → n < 52065236 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065235000000 52065234991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065235 <= b) (hhi : b < 52065236) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065235 52065236 RSData.cov b hb hlo hhi
