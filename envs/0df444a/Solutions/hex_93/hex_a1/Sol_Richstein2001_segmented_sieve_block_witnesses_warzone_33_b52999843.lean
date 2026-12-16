-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999843
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:07:01.664482+00:00
-- url     : https://prove2.me/submissions/98928362-0756-4a69-a4b3-427ebf95e8ff

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999843. Every even n in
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
  0x8002ab080035f024321003032f6c0000a95fd9c00060801e2f00156080840800dfd0014288050080098f0c3b6880d608008f9001e2480380800599061b348016081c201000630803e3fd15c004e02a1b8005260a08c00c805f7a400c608002b3080042d00b13904fe08026ad0007e4814a0830d3f00011880a88c6d98005e01a5ec0030027c54000e0800a7b007640800a04395c0072080201d0490c8809608000df0ac77c8050080746b0007cc8004080a0db0065c48012080030105ded080720844a8b0001448042059ad8001408038d7015a40800c080286704f528808e08050450003e48024080358d04f164807808005151e24cc8018b246f4007e08003c7007c3880540800cb50012008038080089b0135b0808e08694c100002480062c6c88001408103450005c080040800e210152b880120800a75612f24800e057e780046073d1c005a0e7318003291eb8400100800af31275b4802c0815cb90001349632,
  0x15627c0002080026b0121d8800a08002090cae548020080051504fe44805a264650002e7e57b4011cbfa754008e167040001a20d94c00763dbf600266051d040102089b18300005081bc175328004608d3b4006c7656fc00560882331000098800c08008f96fc0708012080529700d2ac808808082850018e480602592fc0030191c640006080051500417081940801d75005248802e0800de712b0648062080092300d4d88010d5094800c00841a3d00025880300800199099558810a0ddd9404e00bd694012008002c5354f4480040827e8d0000e48030b38a04000809a54c000c08010a500110c800a0d81500066080f34100011480800243dc003004edf40022080281b0044a08024080098502eab8801ec070ec000c02f9ac0048080808f0011c480060809a750027d880260879d210000c48046083591100015081c25d9c840056,
  0x800b5702f6bc802805ce74003e0800c911ce820806a057bac0116080083f005f2083607fa7a0044e137fac008c83984c00102783dc00320800b7b001a18801c0665100014032b88000c09a8d0009408156c7000588804802f238002c080877700356080540800c95032ae88052080071f166d04803c0800d3f0318e480c60801c5502b950800643e96c00260af60c30000088094825a50002c09c853900000880d00801499049b4880444f8350001c08006ad005598805603f47c004207d0c80262531aec017c08058bd001a5480fa1ba0f802460800dff011bec8140075644001208001af080044500fed90090080a1fb000fb8800a75c9b400744bc10c0028080035505ad5c805408170150009cc804408002f55d0dfc800653eba00018088d4e50000d08010080068320db10805c167df8003a0805e8b00039c80960808c0b001a88800e028ea40010,
  0x8123d30012b0803c080121f006e0880120800a4932902480460b416803960ac6a40144813bdc0080319a84002808001fd00c684800208000290c848080480eaeb00018039dc0000608e593f000044806c0a750c008a28c3780076094569d00000c800c1dcd9c00089d5d0c0010080004f080035506a4ad002c08792c006008006075b492c80f0a3b09402ac0805d13015364805a2be430002237d13c001a05d3580004080266900f810809c0802029002bc880200800a6300273885160802af100115c802e6950d0001e087496f00006c8006099d3ad000018802404f380001e47c55c0018080abf50009e48006734718002a080c8d500018c801a0804f090003808052080051107b9e4804a08033d30030b8806408000df19a880809c040038004e03297c001a080475d000b788004081a45300081080180800425519cc0803808005033f439080661de034000c,
  0x48c0340060080035f01a5dc80e2080031302c6a081340805ea5028cd880b80804859000948803021f5e8003e1548440046080021d0d4fa08012362bbc005a05f02804aa2de64c01283cb2ac000a081ccdb00069080360a31c1700000c8062c6dd20000c6bb028003c082b17b00007080760819b40032080228500de40802e109fec01927fa94000c20a0cdc00605b08ec001604e690000c0803fcd02a2b88050080089b04b5a88060081bc370000c8801207b8bc002a081d2c100046080368f2d9c001208050a100f4f0802808000b5a43a00802008266230007c08060080055d007d00804eab11b4025c0802b4b0b21f4805c86e184006c03629c00f6080134f183d708040080015d00ab30808408007cd4809d88018c1a41800380805c2900038880180802897000ba8807008278b9000ca880fc08000f1080013d049b0101ecced558009c0800c6101a3108020,
  0xc8ca4007e08002a100a69080300805bfd001b1080060c4bc400b408001a3011a8c8024230a8c000a043bc0004e0800c77016fd480020800e7d002260801808005ad3a58508028080dde70016e08008095f6b5000010802a0b3234004e08036bb03ad6080c44cbd3800060800f4f0192cc80260805827000c40802e183d740006081c3af001de8800e0800067080008309dc3d009c08037ab00098c80600e39cc004e38f9f8000c08b6ba500005080ac080164f170bc8802a08038b700123c8054080d98100080480920800119080025700f9b9001e08074dd005b1c806008018d901345c807608002238573d08038080024b01c0408046080121f000d8c80d804f1dc03560839f310000f883640800251413b5080261545dc002a0818df70014b0802e080356f0005ac804208004eb00a71080060aa58c002a40b030004427cf68002a08363010001848012073cd0001e90176c0018036f2c0076219498001a,
  0x341c400204c03f4000a7d5800002604b9f400a80b307400700800355a81d4c804e0801e95004e4880627135b4000608042f100a648802e08001af0459fc81d4032d240174080095f01ea8c80480acaac01dc034a7404de0802d9d063dc88008080238f003ed8806487dad000740b1ad61000008803608002a101508c80060e57300006080289f05420c803a08000430eb2f08012281694006c1f916400060801b3101d02880260a780c00120803b1b00075880a256b8d4000a08021e9000f6080020802f4d00731c804c080062f0140dc800202db0000846492580010057fa800a826f8f8000c0819769000870806e025d140012027670002804dca00002080018d080031301007d000c01c5f401d2285ae0011a29726404a4091dc402820803fe904dee0805008000fb0b57c080b80800d3f81ee508030027a500002,
  0x8003fd00938c80ee080004908000970f29b90036080329f01fe24800e01cd600082081317b0000cc819a08034e104b8d8811202b35c01aa4e96f00308080259d007ca0804008010390119a0801a08018df0c5dac80064222a0005e080160f0038348014080856f00099480129ba1e800160802fc30005348006080005311ce208108ab6390004a0800d01003e5c80640a3ca4003e08054910002f880b4354530004608001b100b4b4800e96e4880010082fecf000618800c08098510016b0802601cc6400a23b43a0001e05aaac0058081c7030000b48050080082900d87c805e0804c33000e28804a027cd400a2104f00011a080028306b4bc8616080a2290010e081c40a1468006c08063c50076c080a85afa9000245b77f8001c0800641014490801e0800f6706f69c80140801f01003574800606260000160803aa900111c800c21f7d400480800611475e6c806057399c000c,
  0x23471c000a080004f04402880bc0800d690b5e50803c025f5800480f729800520686ac00a804f4f401ec1d472c008a080083300a03880ba181f44008608016af04f568800a01eaa4006208003f10126b0803c049138015c2c4400014438313802a4142dd000023db83c001204bb0800040800a6700fc00803cad64780048035808004e08000c70bc3dc801a085718008e4e000c019402383c000455b69c002003ceec00840aed4c00e4080e833000e248322081396900079881702ebf580048042968001c8a2460000c3f28f80002116d440006089da33000028818a080107b00126c80301a526c002008320930004cc80e2276b400014080153705895880165d0ec4003e080cae5000a90806a34f1ac0014080092331ff24803c08005290085fc8012081eb7d0000f880ea,
  0x80004308000f114f15501220800679017fc0800a08000e314bdc480d2a9bca800de080a72d00ae6c83a40800eb9002d44814ebd340802d2321b44002215f480004a9ffd840040de192c002608008f5014960801e204464007804408400340800ffb07fb6c804208000ad01c2a8800ea142fc00d208041150005f8800c0800713d2971080641c9d880044074aa0004e488f3c001808007d300c1b4801c084153d00005480607e042c000c07218c01040829a0700044c8076080094901695080ae080501b01b57c80b0080148d00568c81c81411dc00240963340070094acb900000c800c08013df000f0c80421bd50000780800eb1002df08530b743d0001e084fbc500016c8004080042d04dfc48030b471ac0048080262907e42c80020801e89044438802e9a374c000c02e8e4006003f39c000c083b9050000b4805c080545500050c800c6e4dfc0030,
  0x91d88000208000ef147f44806c080f791005d2c82ee02afb000a608005d10028a4800e0fe1f800106f6c78001a02dc94000c08182b10001dc80300800071080ad48058064284001e35ca90001a2b223c000a0807ef10003a88006c9624c003e0801aa70076008064052728002011efe80072080c99d0001b482860800f67002e9882ac04b930001401fb680006080023b080044900e7dd005a1e0008001246849c002e0800f43008f58802a0800d870cc2f48002548450001c17ad6800300610c80426100013d1ec68480020800aed2d4ef8806c08007790043d080b208016bd00663c802408016971689fc800e080220f003a5880162c9b74000e080047f15d460803c0686a8003c080f689001f30803608018b903e3cc803405fdfc002014a7c4000a08009850055f88002dbb48c002e0801e170c3ca880ae07a1b4000e0220d00016,
  0x766fc80012080012508007c90103d500ce57d73800480802d490063888366080051b04633480de0800bb901c150804815c5e0033008006bb0b89c0803c080016101349880540801c5500b4208004b25d380014041a1000700801b41003750805a080892d001914802008249fb00056c803408e0b99000024806008e21e300003c805c0709e40042080195b0d7ba880109b5908003c08028490053a0802408003770251e880480800de7003ee88024082f47f000180801870e510004e9edd7400440807f4b00074c81da114b7800641ba0b0000608000891fdd3c800e01e788004e080794b00067c80ac51fbf4002412410400540807b5f00741c800608051350013c880200a7dc8001c09e22000ea07bbdc0008268c840096026750000408007f7001f3880240800151011940803001a8e002840802429006e98819c1118a000ba042a2c00e008001b10274648022,
  0x44bfc0022100003bd7d00080920f637c002e080007103a980817603c43401fc34bb7c02760af350008c0a6969b00000882e008030b90064f880380801d23003ff8801094a958004e08004bd019f2c80860813e7d0000e0806c0800649076f4880040800137080028704fbc1001828ef90000e0803cb5000a848058080005304bfb48044a9aef400240805789003ab480603bfdbc00c60809d2d004058802e080cf61002a3c8024080007103096c807808044c9000b048044b97d1c004808252df0000648064080025f1da3e4808a080069d1369e0800c080a9930007088066033744000207530800ea08000530b49bc8174080222100bf2c8138416434012c081172f00398c82746a7afc023c080de3d00010c802489c7bc000a58b648001e0574140084099f8400320805683002cb080b208000ef035dfc8006701ee0003c080026b00943880500801b23001528800a0808a350002ac8096,
  0x8001850d1904827208037070216a0826808014b108e530802a0a6bfc0060329bec00c20823201000e08821a8a67a402ba0800955015af08004084d9e1000228800c086206f00003080500802a7304a4d080281c7100002c093b08006028efe8003008016e1002c18801006ce88008603da0c002a0809581004208802808273a9000228802c080041b1399a0800624f06400a00804a5700d4c4805488c8b4003c07f2b400a408890c3000074804c08004ff0c6dbc802403cf24000825487c020805cf4c00ce0a8d70014e0804285000e1c8152080006b0527b080460805b19001dc480c2080011906c2c0832808000ad45ae908014512d38001208611990000648022088aa49000120800806c3700030080017501d8d08040071e500042080063d002d3c803c08071ef0029f4809e0814bd30002188010080067f05b9f8801e08000bf0659348026d42ff00016033fe40050,
  0x48cb801aa0832333000184811a0800455009ce0801c080f367002898807e0aa919100000c80aa0800c8300fc38808808014bd03b9e880a40805d65002e00821a3c73bc01640530b400de028528000408069c5021e4080740803c3500a7f880900ade48007c08030e5000cc0800e06826c0052996a8000260831b890002d48046080037705590880500801db7002b7880160804c21004d4c802408c0fe500003c80a201e3f000b408045f7000e2884584a0c480004061ef00024080016f7dfcb8804208009555ef7f4800e0cd9e8001e1e8aec0024d7d7dc0016057a6800f8086f737000028804808001c930092880100a2b580204080127300b5b081c253aef4000e08562a3000070800a027d1400860800e9b0793308052482b5c002604c6c0000c080422f002f988012c6d6240012c85460007207e1b4000608003770228d0801c95a468005a,
  0x8000430be35c8066019f9800f62debd400c2021478010604a00400bc13700c015c0560a4000a051e2800cc479130001e080378d000e048086083b4eb00008880e87d61a80062080684b00095c8048081c14b0004248070080298f001ee480ba0804513029070832618a184004e2aa6580058080364d00043880a40810f19000110800408021e502be78800c08040a30013b0801208007cf004554800e033cd000b2080bd8b00920480680316fc00c408097cd00030c810808004d51fac948216080064d07fb78801808001d39b7528804808006073b91a88068c7cd18000605b5340060ae02cc006603bb90006c080009508a4a8846c045d2000740367a8009011e4980024080013708004d5015d910046080bfb9000444802a080008308003050220b10044afcd0800160355d4009008006d900adc480540800b938e6a1c800602ea8800384ddd480048,
  0x85c88100004480420804800022aba50c00620801f670a2f88801c09aec000b6106c9400700803cf7009324801208019c70024f08044020558024caffab001060800f2901d1b4826a0e3b5000140803ca7001528801e08ee41b00002c806a0706c80054066c900018080002910a4c08152774cdc00040800fd300df8c803c14ecd400080827c5b00047c800608027d1006e80801866f250008e60af44010a0808acd00866082320800751002154813e66bac0004a1b8e6c00120800f4d16a8d8808e08165890008f480440802add0073548006080058114ef5880420abae4007e0818b530001b8836408008db101370801408065c501ce88807e021cd400223e689800020434a4001c08000590800067336535000e0803ec30289d0803c06152800c005dec80054080151100191080280800a3106e760801e06d17c000c080425b000e4c8002137dc8003a,
  0x80004f6061cc807208009350022288294d31060008a0473ec029e080001d080002b248791000e084d40d000134803a2823c000020c0791700000480060630b000401481d0002c0a0a16300000880460811d25000204802408001e7137e74807e080025708d4c8800c9c73b0001a0ba7fb1000004809a2652d8013e0bd90c00e0080134f0028f481a408004bd02a37480300813bc10003c4802a080092f4d9690803a9023f4003c080149f0063b48042080377502f1608036080576d0028d480f00804e1d0014ac80500339a400b208003fd06d470800c080452b001bd880565f383c00183dcea4018c080127906d94c81b00800af303050c80fa080064960135080d408296b90001a88028081cd6f0003a8804859218800d2110eec001a0874d6b000050801e080019108001e7027ed5001c0813ba90000e480ae080136900c6008008081451500019082ec083387b00004880560bb424009408018370d656c80060802c0f004d88801a,
  0x80c2110016a48068040294013c080052900a1c48194084e2db0001ac800c080116f013c7c804005e98c001a0800bf50155188064081e7002be1ba2fc02d2080060d00a4f0807e08016e1000c9480340809bb700053480380801a2d002804801072afd4000813ea9c006c20164c001c0800a6301b5c4804808005d13a6c2c80500815c8b00238c8282065168000c081a1730001108004082b9630001f88048080010f03a9f8803c08000b3080032b055aa1009e2c2a74005a080470500f77081ba959994003e08006fbaba64080d00800ef90041a08048021c3003e408006170059b8805ad76e7400143f09dc00600805e1b0107ec80180800c0b045e14804c0800059ca398c80120c8f400014080031d01e7d880060800f530010e4800a0767e8000202245c00520800463130950800c04c0c80030080d0ab0088f880380ccbd80034080004304ec0081220800557041794823e294cc0004a,
  0x81af9b00039c80140a414c004e080058f006a188084080df3700797080a6080128f014d9c832c080b15b00017c817a082ae8f0007d8801802652800300802735014578800c08408c7000170807e081cec70005e480340800b2d02bfd480180804f070008f4801236cca8001e904c5c006cd9d85c00327946e000a2080006708000f159a05d00fc084325f00032c802202f220002408419e90000a881022a3c8400c8036134004c080137b02e6d4800c08001194f44e481b22e09d0007c714f480048081b4b70009d880440802e37026c2080160800607024414811008018d700226482320359100150080e1890013b080487f7580005007172000301ba5800102080015d0dfd5c80466278d0001404cc88002408b649d0000808004220278008c3a8da0002e0d72ec008a08027b30115b0802608013bb1abfe48022285a20001a080014b08007e101258500460800137377b208036,
  0x14274c000c8d5274004808076db001854800e1ec3b8002803511800240800ed51c9b30801e08016d904b87c8006068268004e1b81e4005a08091ed0002b8801408001f3387ef080540805fe3001168800c080c27b0001d08010765750000c08006df07fde88042080031d01503c80240801df50a51148062128cd8050a08000650fa5d4800a080060d1809608060080051b1ae3e08014b1876800169281dc002c08008e1171fa4809405d9cc0024080003d080009503db55006009932b300000c81fa0858abf00023081a208000ef06f1d4814608000f150a380804608153550002c480120806899000450803e080016702938c802409e96c001c024a74003e0800139163e88803a08008512077bc80184b3c8400d20730b00020082af5900031081b40801c130232f881980806b3900904880185eddd8005005096800420800f7f0010ac800410bc0c003e08014b1275aa080b20805179023b1480f0,
  0x8004d535ed0480309791040036081fd3b0015c081228b6894004c0801eef066c9c800208010210bc4a0803c0800d8d0013b880940e4fc0033212128c00360800191080040900d0d1007e0352ac002e0800ceb085e18804e080078d0051b4807e08008ef003f008474082ec49000108805008036af012e48801008004c7004a5880260e29ac003a0810e890001688048080006d0800071028699005c08036230142908046080670302004c80920f71200076047484002a0810600014025508002a08012af000c7c800c08005a708309c802e08004550d5cf080501d29f000180429e0004208018b900797c80ca08005bf1d64788120080069d0fb928805c08069430049f0800621e0ec00ca08016a900249080622f3dbc0174030bec01daa7879001e60db0ec03f0081babd000b0c8036019fe8001c2cb140004e3da46c003828c204000a0802287144ea0806008000df4b9f60805a,
  0x80261503d468808208c8d1d0000248044081dd5b0004c4805a15a2e800300817e8b0007b8804647db1c000c8c411400b6080038f017f0880280800d13022d88803c9af170001a0818da500016c80340800d8528f44c80185edd54019e080023b08002f50126a902e408002a537d300802a0ea164003c080badd007954800a08006fb002ee0801e08003130056f4802604a90800e2220c14001a01fea000403c59a0007265a60c0042b73858007408000ef080010f2be35100f408014e3001638824e08000e32b3a3c80100800d3d0016bc801203a1b800cc0800377023310801406539800780802e33000818802a023d040004a333bc00060896821000030806802c860018c0811fe30024e88406080013708003d7022add000e08722000840800c110245688034a2bcd00024022728000204935400480819df900055c809c0807baf00e53c801608008c3008070807a080303b0013e48118,
  0x8233b3000310811e0809fdf00578480d20801fff0932d08108bfe2000006d3a9ac000608000c70c421880267de1bc002a0868e69000068805819d1a8002608002b3046a8c80d60801381009360802c0800d85005bd8804601ba5c000e080019900b7a0804e749e4c000c080fb17004d84805875600c003e2086c000ba3b4a9400dc08003fd06ab0c837a08789710000e0805e01cf8c00020802cb700236080f003e9000010080028109dda08020152420005a0802333014c14840c08000a702af24802c08013f900f74c8058087ccf700012c80182239ec007ea9f56000140800b03001b08801608004b101862480420800313080035f0088f9002a0cbd540020b4eabc0066080ae6100036880540800f4d000f40802a08002cf08003d700abf5009a7add3802a27c7c6c00460808a5f00ca9880182ea3e80044a8a25000180800b6f00998080f608b4eff00001480ae020d980378,
  0x424f8016410e2900010080002543a670800c08009070180788048080a8050001f88030974da8004408064930146e080a204e80c004c0800607003bdc80860955280046b1d92c005a29b6c800504067680034042510008c04a5a8002408001b727b05080520800da30065dc8042080682d00121880d8086406d00013883320cdccc01f20343f00034088825f0000a880020801529050224800a0444f0003c0831bf70003d8803c04974000420800161085aac8224082802b00007c8072c945d00052041f3400088e75fc00280800977002a8480422800003c17948c0360ff0cc006c0b97e400c60803f0b0004c8803201eb5c0006398498000418f6c0003eaec0a400040800c9d00222c80720809e81000a988014210d10000606337c002415f1e401d84aa83403a4946a5c007608002571502888104,
  0x800a7502af34808406679400a60800d8b4fc2c0805001a8600066147a64000a080033d03eac081e2082089d0000ac808a0817821000358801c0808bbb000c30804e083e83100057c803608004c70042a880200800133080020b0f91d900220802e3300f6e4820a1fae50003c0800d87407bf8801808008ef004d88805a080356500e85c800e028df800661581140022356bf80044080022d0be300810c081bcb30008e8830e056b7c010002730c005028bbfc0016023a0000080f6d700090080de7d00331080240800f4f002498802e080172700231c8054080a9a30023c4824851b89400300214e40004319d4c002644b640006c0800223012778800404dfa0001a1635dc0034304af4007a0802ba50049908100080d9ff00429082c64fcd2402c408002657cc27c8004080f4a300654c80440800581002c7480180a59bc00044cdacc007e0762180090,
  0x80aee900023c806006ecec0018685b5c000c0647e4001269e6900006080277701d504822c034b84000e08008dbc72010807c05767800023d93fc00401476b4005a0800dc7001e60802402c3580032083c5d100010480960805bf10014c880520805b3d00066c8014080371b0026bc817257f3a800bc0276a00250226380018e08ca8cb000014801e080006555fbb8801cae00f0012608028df0848ac8038084b3a9000134808808008e9014a54805059a9ec006a0896700068080024b023920806c08047c3000d28802e11af84002408092f3003d5c806819656401180800151138a2c80a215afe0007208157a90006b480c804cafc000608017230056e0800c136148002e0805df100207c806e0801ddb003d308078082b1f50001a0802a9786dc01d8cb9d8401c40800a31014d4c801c0875e8d0000248032749d08002a080082700613c80a8,
  0x800e3b00a7f480240e68a400780801b4f00408c805008046270045f4807c080037704fd6480200800175080066500c045001c7efd5c006e081cf4b000c38802a09c5fbf000014803408c67a3000024803e158cb0001e08292f90005bc8028080427d012954811608352430003588070083735500055880fe051efc052e08262a9000700803601bb3c0010080068303e28c8018cdce240020074dc4001e0803dbb052cd880700426180042023ea4003e080024bc86108802a0807489002f5480e848e82c0036080236b000af880180346c801222a521c00d00807e2f00f12c800e0802353034e588046080663100993c80181166dc001808005cb08e3a480080800b15058034803a01dc2800900801343005bf8807e08000ad06a8848006771330003c5a3558001e9418d40078080555b00041482ee0802c1704431083b406d66800020c26de7000004801808004c1003b2c80346b82e40008,
  0x8011a500cd3c801204375000ac080729b008778801e08026590012fc800808005b3002a8c806408001f346638c800e160988000c0afe700082094bea900000c80500809ab70001dc801e0208d0006c2a07b800f00816a5f000188807e4a5c64055e0800239008f6080de080401b04ea94800421b454001e0800709a61820800c089367100007880780800bdd005b68803c0d4ee0007873df7000189c33c0008c021488007c0800d0f02d3f081a608b11400ae036ec8004006b0e80032046b440004ab858c000831a9fc00120a05aa100000880880803c01005d788006080cbc300038480300804f87006c3c805c08032d10026fc80167407a8054e09310c001608060bb01e0c08084788298001408026c3001190815a08015d703b2a4802c0c2ab2f000004809a080080f3be17080980777e0002a144ba4003008003fd0534948028080028701820480a8,
  0x68fe2c002008001c90477ec802e08001b7017bb0800e0e1aac005e78c58800364662b4000c83bb9c001a080083315f5e0801804f490011e0803e63004a4c83f0080057700d6a480420254d0037845c2a0003e0800a990014fc806c0a04fc00340800e211de5b480560800565003ea88018080d77b004be88096080098f0066f48058b232e4009808101ab000ecc80a00428dc0092080031d0087288016085cd470002dc80240801fd3000f84801e08001cd0a2768802c0808c7b00abb08012ba9d0c00cc0922d1f00001c801e08016af0069e8813c08001e72d7260804e03a44c000e1949a800300806dc300e128828c080020b080028300e49104ac0801a350056f8802a081412f00017c800408003c700621c800601ce30002008006230032b0803a0800de51109f4800807d71400360232c0001008119e9000c60808c0beb28010008076b5005388803008006d90a1448804264a8bc0098,
  0x800fe90343c4802a080cb630096e0836c035cc801ec089d7e90000b0806c081d1cb00020880123f779c00400805077001764801e0800035080026904528900321a7d640028081069100081c802a08001a5023b50800801fee0001008003b902d480800c0801c2b004e488030080aa3b009be8803608027e3001c748080672dac002a2d9a18005a08018f50026ec805a080b7350027a0808202c7fc001208003d10241f8804811f358000601ecb4007208a33a3000018842e08002a11f472c80c6080017f08001fd021c510046080136900189c805414d3b400d208007d334c0f880740802345003bb0809a08010bb014574808008031b100073c804e100002f59a740801c08002332d8268810a0801dd7001d6c80600801bf70811dc80ee05587800c8080ac45000568802e08003f51eacd48042080074500c648804408007eb003fe080040800061080010f038ef900806b30c8003c081c98d0006e08058145bf000360800883af7034801402b03c0028,
  0x2caca40016020910005a0beb8400e60828fdb00035080a212121c00be0800e9b0b8a70805a080e80700048c800e080183b002fe080c41563d801400800b9300c45880f40567f000686d4e6000580815ae10000f0805c08026c90008188028c5e698043a4941a4004e02a458001208046e504487c801e08001390120e880460818ebd002454802a127d2800c89f35c80016083b04b000054801e50e8600024080a00d001248801808197bf0022f8803695343c023c03c1cc003606f93800040805b0100d47080ae08019cf04f56c804e0cbef8001e0801ab91f278c806e080028101a18082440fbdd8007a092e1c003c08048f700deac801ecbaeb00012476b8400280814d4001e0934e000200801fbb01f2a0802a42ae04003007c1bc00521b7968006c085be3500021080980801cb5000d0080a60801091005ab48020,
  0x85006300004480720a338802ca0817c17000cac817e01c2480024080017f08003b3040b0100b61f6cfc004208090af00059080ca0824dcd0000b480480800a850032348038177ff400040802635022f2c80620800d810185b08076080179b09ee2c803808000e305270c81a80806521006174809608048550003d88048034698001401a36001ce20ab44004607a3880024080b65f002d908020080326b000550800a0800175763a7c80200807087001c64801c08007b5017cdc804a9707900082080aac500153c80620801183132188802e080010f0cfe3480d8088b171000024809e0801003004940814a084ed87000044838a4669a800b808db4eb00001880440bc660001c08008830a015880480a2dc800480baa08004e202434002a080009d08000b51825f9000608001df0bc8448006ac7940000e06b30c013c08004b1056de48006080033d08003a9013561003008053fb0015c080740800517032eb8806a080061152bad48014,
  0x800ad900366081920800ab502eb248132080016119daa88156080024b03521483960806c650006c0800203ad2c0012021218001602b0d4000e1fdd50003001da50000c026f18006034f50800460800655491a9c800ece4bf00006080e5750005b4805a0816f13000370807838cfc00016810174001408057af0042ac802e5f42d000500802a9d01df90813c08003f101c96881160805f650007dc812c08031ff0398ec80a6080603700d8a880783c03a80014083c92300011080163c84e4004e4cfae800380233f8016e08000df0800185056325003608106c70002f0801e2c9c54004c08000fb6c8a548062081102d0005988004080402b001dd080560803541005d74809a080a5970046b0802451fd9800aed635fc007801d994009c82ee4c01fa0b9a10000418e0b8002408001e7045900809208000bf01dac4805201d388000608053e9002fdc8038,
  0x75a5500100b04a5000481db440030e0810c6900190c8028080c95f00921c804a8952400004071e9800440805ed901081082c80807c9300102080440802795006388801c08006a30dc020804206fda4002418a6140002085d8890001d0803c080156b000ae880060861b59000194802e080059f8d66908026080034713ddc480100800a3900fbdc805a080035b008e508020080017b05573080b808039cd02a420802c080af2b00083880400284580032080c9410079dc806c08089d1001edc816623490002ae0803c8500734c82b208649730001c0801819b350005e05ebe400600876e89000024801a12c7a000602000007a05aa0805808005990058b0801a627f7c002880da14001e7916d0000e8310ec001e1329f8000608011ef10caa48018020bdc000404f854003221f85000104839f000e00800a3d007810807008022f707bf90824c05cf28015c,
  0x9b2f7500000c802c08007c37e2ec4800c0ba82c00a60800191080028d060cc1001408004cd3b7ce880b24d553c00c2080068500dc1080465c9c040002080222100332080600847e430004608030080007f0800445038601008408003b30405888040033d0800309aca28003c0bc220006c080af99009d0880c8080a8370016a880463a2dd402ba0d3f4800460806f9d00266480140f839c00240801f01000d0480040b6334006809d9e40336339b38003c127a8000540486080046080037300a0a480320215c8000a0f296400b43507cc00a2043968005a131604003208016cf07eb3081cea399dc000608017950055b8801603689400a45378cc001c097fb1b00000c801208032e9000ac88054117b1000360800053080007165dc9d003608006cd002898802408002f91331d080204ab5500118036f6002060800c832ecdec80340800209077844800e,
  0x2ae35c004608129e5000198801e08001c100e55c802a080c4c90072d8804a08005b335e964802408065930003ac800c08003f500cebc803a080022300e010804408019b50030b88112080260f010b8480143e80540382080011b080b38804401c0d000f60800f07010394803a080443b000630803e084cb7f000034804019707c00e60ca94800ca0ea894009608032cf008688806803449800220ca11c0006805ba80044051dc0008208002950149ac813408063e90028b481fc16d694004a027f6800c00801d710010e882ec0800eb100b7f080c0080c293002d3080080800a7f001760802401ce38003c08014330012e0801608082150008ac800e1a210800101d710800e09b7b1800b8080308500079880f609e409300000c80260384b0001605eee4001208000350dec00806e047ca4002e08005d100379883b60832b690000bc82e668367000620800de725897c8028,
  0x801d7d03b878802e08009f701317c8018080267b01d6ac804209a608000e088d2c000601d45000668ba0ec00b8083e49100054c80920800c9102db90804e086840500010c80782991bc00a602f3b800e028d158001009a7c970000188024080098f00af5080440834a8d00008880e220befc0114090024009601f3b002601683d0011e08002d7031314812608005fb4edb7880b60328ac001808006550025cc801208034a50096088010afb8e80002080183b0031c480481099f4001204c81000280800371268fe0810424cef800d0046278004a0800971006db4806c027ac4025021fedc0006080003d19f4a080740550480012080972b004dfc805208031ff0090f0804e0264540044ce264c055c08001b102eb8480020807e9b00a630800a023544002692d550000c08659f3000058801801d398002e080283f0005c4802c,
  0x20660000608091330021ac8036bf3738004601c86c007e08024bb01e5a080e6ace5cc003c0801aad0011448018080115f001934804c080049d08e56c80540800ffb000e94802461db2c004a0436f002c20538a400fe080bf710003b080b41ad7e8009c0ab8b0045411c05800600802a2f000a08805402c460003608039a700f6b4801a2ac400004c08006f107411880500803d1b005ff8807e17cbf4002808000c755a3ac802608045af000470800404c2a8000c0800dd3002190800e080211306ba5c80060d1cd8006a2ceaac00c608020ff049218805008013870047a880240cb56000d029940002b20819f6d00060c815c02108400180812b35001ddc802c080eaad002fd4803c0800115411e44805a049970000c08014d5003868801ea8785c006602cd700208080007f0381008260087d2ff000140803a0cd86c001403253400ae,
  0x800a7b0143ac80e0029bac002e2b0c5000f8071860002a6cffac006408012790012fc8036080074f02fd4880260b78f83000004803009750d30000148030080f5d100023c8106080021d5ee0c0835c08038dd02a6e88262341034006e06c908001c0802eb101f110800608068d70151d480860800be1162278802803f978001ac3f28c003c027af40028080524b0034ec80320374180046080103d009264802608002f503c770800c14621800a00826c39000198807e5e581c0048080132d12858c800676dbe0005042758000040806b750017b880260800aa904eebc822e08001e70126508172087c337000114811408003f5080046300804d04be188e7800220d8f0c004803978c0024080253d014424804492f084004c967164006e080019100bf308010d330b0001e0806d27000564800e1bedf8005409043000180800509523ba080880738f00038,
  0x19ad240092058840000a08005f30049d4801408e1977000014801209aa7c300002080700805897004b00811c08000974d202881ea2fd15c001a4f45c00004080033b00d7b8806e0800bcf0157c48012082f9650000f880526b3b74001831e51c00142841440006080346d003670803a25521c003ed4c3c000b80801871000f90803c08000710447a88074080052f08df1080a604383c0066080303b007e48805008004eb01cd48809c0800335101b00842a084ccff00011480360429c0001408007bb005d3881560803cb5067a0c801cc66dd4006e03c17801c80809953000a58810c07095000c00801fe700369080240803925010c98801e08017bf00477c800c080550d00081c8024083d87d0002c48002080102b0061a8803c273530001208003a1211ce4804c080249b000bac80060801b370073c880324f24dc001215098000221aaf24001a08012df03d358800a0800943003ce48084,
  0x8003a90fdf0c800a029fb800ae498d14001a080887b000208804e4790740016486a20001408000a70800355023f790030126d780042080d5230024c480460a3848001801ad7800484fff3800180800611003a6880ea03d04400e03b664400e408027c5032b04841208007270082f88050067568001c51c0c0000208179e100023c80160803841008a30801408003df18d0188040a849f8009008064f70130f8804e087e43f00003c8264073c8c0098080038b04c90c80540c4774005201bbe8003c08016c3062bb0808c08038c9001478801808001370800167033509009c0801931074090805e080035f00453c801e26b87800a801eee8003801c388000c08001e70524e0803008011d1058dc080060802eb706ea3480404b96fc00c803db04004c0800aed02424c803608080ff0002a081a608000a70371a483704097dc00de0800ed1005778800c0413a0001e,
  0x8001c936cb60802e08000c50dfbfc801e080007f08001330311e9003e077dbc001208000b30800449018369002a08093a70002bc804602311800a80800f5900b9b8837403839003580800b11024c60801808000d31cb21080740806e45003748804208003ada03474807e02a968000a0800061080011502646d002a08003351e1ce0801e0800f47004314808a08015290766b0804e084522f00006c800e129dd800480814ee5000748801c080092b4524908008080008308001cf0724c100306fcbe0002408003b300527880b204c5fc0114184d340096080db6b000360803808017cb006cd0807208009eb004d2c801009b5bc00240800bdd926ea480180fbb2c01dc080fed700010480540800cb900434c80063eb688011219656c00bc0802e5b003cf481926cfa58006a08085eb00c8648008080122b0038fc805e0d1fe8001e053bd400f057282c0146080011b02c000818001c100014aba0d04000a08002f520ffe88026,
  0x98d744000c1067dc000603b4d8001808107db0005e88014080040f080067f006b21006a08e2e4001805aa7400a2151bd8008a0808d5f00d11c803c04bb64000c0803209072f84801a0800f47165580801c0800191049cf8800c0800acf00f2d0801e8e25c40050966284002a07d300002a08109db000874801c08b824031442a2d40004080de41001d648092654be0001c0ca6f8020408000ad0a2660813a1ea52c00d6080074f0e184081820800abd03bffc805201f158005c1717a000280800de7006b7080064623e4002c08006a30ccb2c801e0801f75000770804608065f30029ac807a080014b080033b0231b1004c08003a1016d28801208016eb119f9481dc089f9e500004c80880b331c01d008027e303d01c80a00bcde400242271e4004808003f502f61c802002250400220806553000570801808000b30f0c00816406ed5800c00806a8d002878800c,
  0x802beb0a81f8800608203090002348006082b303000120801208043e1005874801e0802485007ec080061b953400180800f29013c1480300800199c8580c803c0802d43000a14804856387402a808012cd0038d4804e0d8310031801d1800046125bbc00060d7328000c08004ff052e90800e0800d1f08c69c800a241fe000060802f2900d0d480125bdc70012822c6a0001208006f700ca84800c0802275000b4480280801a890a4cc480060800d2d1cc2a88030080064d002e38814c10fc70020a69fa1c00240eb664005208014a10ea6f0824e04395400840817e97000b3c80461be820008003e620006408001330800335074479007208001e7015bdc804208000671272308020475c30020a0960340004080373f0240fc8096093d22500001880180270480044080022d00a87080580800515216b4080ae04896c0056080521900762880220808d41000864804824c7ec0024,
  0x5385c004a0807303006970807c260268000c04ab20000e06776c0048418e1c002817c0dc023a080360500fe10809008005a70070b0803c782088001808002e70d9758800e08011d10076f4802a08082430005d8808204da9c005a080008908000e34d4781001408bc04b00006880041a8f5000320bb754003c080399b027b24803c080edd70026b4800a08000a708000d301bd9900200808ce90057f880729d9b340078063b740018721d2c0054083fd5700020c801e032e400010080ac9d0007e0802008001df0118a080b4080151100eee8802a08003cb02b8ec801608007bb7ebb6880740815f0b00023081bc01c628007e0cf90400468cc850005a08001fd008124802c60eda4000ad86750014606683c02e84840e40168109e1c01f24c38e000940de3780014419470000478eaa800544f40a000140ca0480040,
  0x1ab0180004080141b02a720802408d0da500001880260801ca519a684800612fc40007cb254c8060c2984700018080c325000a8080143ae518004e2b5b0c0030081348100337c803008001f701a59c802a08005bf309c888016080637f02334c80264dbed00012d0a50400360812e87000ce08048080010d0ba8908024076318006608003f5082e64802402516c00840801079227eb48022080006704d988802601feec00ba6e6d58004c47d870004a0806065015ee4807e0800d6900178080dc0b64a80090080031d011fe8801a0801229103234801c1529f400500c5164002a080038f1067c8801c0800191100ad080300801a7d003ed0806e08131290009ec801808001b12f081c80120802065000b808030080043f0042e080460282e4004a0436000018043370002a07826c0084080163300136c8058080064d004fec806e0800e5902fcd884f6080387103017481bc,
  0x80023b080025900848d024ca8cadc0028082313d00030c80443aa2840022080010d023cb88006080004908aa8c805c357b2c007c0343ec00680d399c0024166d9c005403f2ec00340803e57000ec480500800e2174aa04800402ec740018d9554c001e052f500006a6d9dc001a08359c300005080823d13dc00260800f0731ea608018080021d0be61080a01bba3004b00844e0f00015080600800f4d6151b083666c147c0038058964000a08000970fc480800608051f5001374807a205b8000d20802ea300b97480064456f0005263f3e4002cd98e8c00cc08011151c5b84800c08001eb0934cc80180800223080052f006fd5000a083f3a70001208026044a44007603abd8002604ab94000c7a65fc00300563bc002808012973a53848098080041901165c81180800bb702394c81102f6bac000a080023b00d80080ba081db090001ec8092,
  0x801003002cdc802a08003cb75b1d880180800397015348802c080002b12fe0080160e6e740020080164f00430c8088259a94007e0831a2d000378803810cd68005a08036ad003d04800408002770146ac800e21e1400078080fe4d004750802223a5f400f60800017175920801e080052f02166c80cc08014bd021204802602f300004008000b3080038b02028101b8d0d3f00472080509f00a05c80923e2ef800d608007eb05d84c8084427b0c003c0863f7700002480ce0715c0006472a03801440954f000f608003352798048014080bd9b0001f4800c0800641007fdc800a08002a1070e3080080841c150000a080180803277001f10801204c034008a0917faf000028800a08b6ed30000b480a20bbaa00014080dd390019888028193a88002a083f44f0000cc806c0804903048c0c803808001af08002f902bcf5002a0b3d08005e080c5a700027c83f8acc54c011a08026350035a881a20db5c4005c,
  0x8010af10534c809a0f0b1000682f6ce0004006a3e001c40ff44800044bbd30006e22afb4025008013bb006504803c089f4fd00003c82f00309a400600373f400100801a6900be5c806802d494000608000ef08001cd012a0100be0828acb00009c800608011a1001c9880a8064b4800240b04600036100007f1faa0c802002f56c0084a9228c002807544400a804f1640044080b827000254800a08001b70800925009e1101dc080c55f00053880cc5c3120030c0832bd9000278816e252d2400dc081caa500024c804206c930003e0578ec00b4080ce1500016c800a08008dd009be880140823773000110800c08005990f48c8800423de7000360800f53002334804208002f98652c0802a451d34006e0800527148d9080400976b000e00b23d00010085da55000030806c237c4800508fee9801fe8dd924058e1671200022,
  0xc4829c00280644dc000232db480040052fc80038080010700dad880ba08001b700a384803408007e1003ec483441ab64c017808000e3080015d039b950104bb52e400220800745005928802c41fce0001c03040800200b5941f000008806608695a100013480309cb434002411059c0082080d82500495080140805147019c888226080026b40a25c802c08427cd00045480521cab80001e0bed94009e043b3800a65587ec001adaab08000a080009713e24c80240bb04400c0101e7400260b59a0001c08002f51a74c8800c0800d69657930829c080201d00a6d8844808000d308001af0639a90006080095f4289348026685d9000480807ded00046080305ca50000220805c870055d4800232d308002e080070901002c800e3907c000940a9e7801985f665800205ee928003001b7880016080028308002b30116c5000c37299c00b0,
  0x2fa94000c08001bb080064900bc6d000a0808df5000b28803c080618700cea0800208012230026248022023538003e363b0c025c50c0ac02580801669001104808608a47650000888010080060d18bec8801a0807c070181dc803a6cdda0002c0a3f957000008800c080c01900245080220819c2d00192c8084080008b4035e4832c0800dc9001cdc801208003fd167128804889a54800a201e0f4009a0800c9502aae0804a0cfa3c001e040430001c080571f020aa8802c08003b3059c008040080001f61e78080c008001751de200800844215000340810d23000348804a53be74002416ba84000414a93c006008002b3328b9c84aa080149f082290800e4d3a1c0048080043f00b66c800a63cdb00062c5d0ac000c355e94001208064010003b0802a319034003408127bd000ccc80140825f4008425766c0004080a6cd00b01c801e08023bf0091e08018084279f00015080aa,
  0x88085700013481442960b4003a0c6cf000080800c5b02a020804818e890000a08018b30015cc8048a23aa4007e4f01d0007208003f5011b2c80480259d4007e080b3f9001e00801e02916c005c080280d002b0480160894600024080035522288880841ba2f000247b6348000e0804b6d027e6c80120857f910000c8809408078a100432080060800d0301ca948006080011b3d0ab8803016c3c800205c42480004080035900eb208030080b807001ec08048084d831000330802c0823a8b000788805e081960f00009c821008001b7bd38dc82ac04d49c011408005cf003084802609b5e2b00001080280a5360001e2115fc00aa26653000841d3d28002a080b54b0023cc801008003470abec480b00823b730004ac80b2080165522b9f082a00801edd006b70800811e9c000a2082f17300070c803008009eb2ae51c8006d258300048162380001808006530ae8908006,
  0x7c128001808024d70780a8800808017cb011fd88060a4f938002a05c594003c0d11dc0028080011b08001af01557d00720804fd90051d880264580a401661c962001582af47000420a8f340162080307d0144f8807c080246b0116d080183d17000038167cf000061e54ac00428000002885a7cc00c0b700800f608051a1010bc4809009677f500002c801083cdb400a208006112a3708833e0800821030a0c802208001512acca8804208000e30800419024c0d0066049ed800022b9f34001cb309c400d21e7de8014a08005d502936481fe05c11801520a4c54000405e20c004a080097102d448802808013f9001728807839c798002a0800665012b4c800c092f3400266d1140003c3e6e58001865e0e800100800e2100c918800208024290d853c80064767b8002e0800815b6445c801414c6ec02b20801e2501150084aa,
  0x81c8610009548086100002fc25f30803c080490d003508800a25965c00920bc4e000a60808ba3000fe480263b85880082142e0c0012312ae0006602e9bc012c080fc4300087c80082fc3bc003446a3f4002a07a7900140080187d00187083060842ccd00020c8192087a18f00014080a203ad3c003407f50c00127612b0000c0860827000048804408001f70f6a70c0161a954400187f512c009801d2cc0252081dba30003a0802e15a464001e0800e95018b288096083e87900030c80b40b48ac000e0801e13002998804602931c0012080024101702880267e81dc0046080763d00249080120b27ac000e037270004c0807877002c28802adcd5d40036080610900988880260801b3b010904802e1d82f0002c0a035800fa08070ab000cfc80480fd9a4028881dc14008409f69c00ea08beee90000188048,
  0x8002e706aefc80fc08000d308006bb0142bd000e9afd0004500800cb538f2a0820408000a708000e90a0af9007c080145900d1a080860276ec0070080405d00042c8030055b840030080007108000e905a3fd000808000615aaed4802e08c83e9000018802408001c922ec00805a0800151036f248048083ff8b00035480080804b43012afc80460800b290097e0805a080005307911c801808001b10389f4800e080305b0010a08022a064ac00c80f351400760800283006ea0800e0801a7b00ea8c80040598a4000c080c2d5000294805a08006fb016cb0807254230401b806310404862104100030783f700034126c4800086b5378000a0800c11020094800c0806e890006fc80420d03c8001a103dd40178b9922c005c04976c00280801f0100cedc80a208035dd04b88880ba080017b00bcac80540627fc0056065b30001213007c004005ba640026080028100f82081b608042550016dc81cc,
  0x1b64800500808b2100c878800cd55c30003a08033cb001fa4805c0812037000134802e1b0408031a0800fd10042d4822208036bb003e90809c080016f0cee8880960895cc002208021f508ff288024715ec00006080063d52a814803edc59c800ac0800191977b208006086740b00012c80260804625000e18800a08058a9000b4c803e0808ff90089a8813e089227b0000c480c00801f51002c74803408017c9012924802467590c00360298e0020002236001307e330002a8105af0000a120dd4008408002590581c480d20bb5300048098be00006022be400680809c11007804805808525af00003c803c08000f1011b5c80e64802b0001e2b762c000a0729c000500fa1e000126bf00c000408044fb03239480d2080f017000150802a080038f514bfc80543b886c004208000df0800293047f710050077350012c0807a2300d108800614a334001c,
  0xc231b0007008000a3053a30807401c408005a080141b02d6a480180801127003164802808001a38e6d6480744c327c00181fe7c4005407ebcc000a81de00005c080012501407880d0080b963001548808408003d11690e0802625a63c009a080008b05fa6080c6080122900a794840a080031d01a7808028080595d00a8f0804408057e5000a18806a02055c000208006b900b090807068d150007a0236bc014e447c600050080775d004ac080787513300046700e6c024e84fcf8007cd88fd0001e0803a3101ad0c8008080036d006bbc80180815b33000844800608005a7007378800a0802fdb029a54804e088968f000048803c08000610408008090080ae05009ae0801491d37800240801c450248f08028a328a0002401bac80014027c1000d0022770004208002810101c48162092e0ef00001882c60804f3f0028fc80d0082208100099c801408024d9006fa48046,
  0x80b91d0019c8808608009358a9a548024b8b35c002a080035b08003cb0156210058b00e5000aa080ac8b005adc80400800fb53f0ec4860e053cc0001805f0b00042021b0c000a7a8698001a08005b3019244804e0803ba50014f880480801763001978802808014330242e880021d1bbc002e0800be1009eb8800e03c9dc0010080c4d30001d4800619c56000440800cf13875a8804824c3e8004e07717c0172b851980006022a1c00202b94cc001e081a0990002808046053afc004808001f30251c480140803bd1005ddc82f8083e1530002f480c006bfc4033c080062f01e84c82360ea118000604fff40046022710000603ddc40080080019903a21c804608010bb01b108801e083398b0000cc802055b3c40004080086902a39c801a021700001e080071f00966480720507a000040d183800c20800709005f6c80b20519f00110,
  0x8038d5000df080220a3a83500000c8024227d0c000e0fd828002e080624100024c81220a172fb000008801e274ba400780801e2f0028c4802e0803437027d20800e082098f0002b4801613a44800800801147002bd88036080ba530018448042dd3408000c5ca5300028866a00003e0801159002264803c080a05b0001c4802824fe4c00060803cf702a57080481e5fa00084867e5801b80804b2500d20880120827e2300008c805a6c72d00018080161b0e9aa08028081006f000bd081160abe5c01fe080067f018d18810c0800e35077790809808029d7096520845c0800209226718801008001bb02737880240891c0005a086191b0000b480480801d35058914800c2161d4001e0961f8000613bc6c000e0800b93048e0080d8086aa41000050800484bcb8009608019c714f27480380800107490ebc80160800fbb00a080805abc679c001a18f508005e11aaa4026a,
  0x8026830085a4805c0805363002ecc804e03bea0001808006470044b0801e08c1373000034801008031f700060c8068081db6f000afc800608733090000b8800c082ca49000460800401e1380056080524302191c80b45fea7400467003c80008080163d001078801e08000b30653148010080015d0276e48072080d8ad00094880480835c03000168800e1b8b6c002e34c56000180800ef9136170803263f1c4000601f7c001081259f0006a0322bc001e08005ad002760805004790000e80800371340590801a762e14007e11f200006408078fb00952880bc0802573029140801606c924002c080266900296c80664fe9d000668acb7400340a070d700000c8042082909900007880122071a400743971240064080070902145c806e08001b100cba88010083fd3300052880440800515014f20800608071d100ad74800a08024170045c0812808006fd005a50869a080040713c5548026,
  0x80033770f0d4853c080025101de24802eba4de8005a1697ac000c08014212fe9d48102083ea4100061880180391c800080a7829d00000880160c43d4006e080037129bcc0802408010fd00a3e8805a6b3a8c005ad6c810000a0800d2b026a84803e0800e87112400802e080e3d1000204800e080d89100035880480800b15009278800608001b1012bec8048080079f01d38c802401cb7c00842180cc000a2fa6480098080007f02ee8880ac8167b005f04c1690002404cb5800120b9a3400962ebea80016080327b009204804803ee8c00080204f400340800fd30106a48030c7356c004408013f9001114800476649400021a36b000360802285002e0c806405a33c001a4d391800540556c0003408001e708003d70101590008111d280016080103f14d714800208ab1e100003880ee0801e071a20d4833c080006b266f1c80029d79c00346,
  0x88431d0000208234136e08005a0cd36400a62c5db8000621aaac001221efe80002084d6770000648022080001f08001751cb781005021c2600010140dc000d20803661012bc4804e080247d01d2808020080078b2a3640809a0802c570006e48006069f0000de02ea3400064c9b48000e01eb9c00160f5490001808006fd419ac0800201a194000a1fbbe8001e0825f450001a48138b00b5c044a39ece801800803aa5004ff8800e036eb4003432319c00020803167004520800c080dccf001d78803008416e3000058800612775400d643bb70019a02882c000a080038f658188800201b3ec00400800ce300444c801e080159b00247881ee02b0c4008247d198004e450dbc001e5f109000440804b0b01955880060806697001d5c8024080035502b82c806601f558000603544c005a09be75f000008802e,
  0x1e34f4004208436270000f8804e4ff93c000a62a94800080831a4d000118801c03a7d0002c0808927000a18802e14fde4002008000c10800469035d050018080026508003d10067550006080020b016c60801c8152f8005c0c8c3000660806faf001294806401efe4001208016e1207c188096037c44004a080e351002768830a02c81403a208000b308001b11b912100603b2ce0000254950c003c4b710c00660800a75001b8881d249be0400ae80f32800120801df51407e4801e05458800480800c9d3a43e8801a15c88c00360850945000068800a084ce3500017480081e9c2c008a08001a5021df0800c08004fd0bd12880180802dc50005d8805a07807c003008026b301853c803a021fc00086080f743000134808a21256000240a40d8500000880905008d80042069e6c0036080855d001b9880520e04540038c4bb84023a0800cf702ef408270,
  0x801b9d007718805211a93c0044080020900943c8456090ca0032a08057a1000674801018e6940074080429d001e2c801c0803e7700b2ec802603b7400004714678004208020c50329c4801208fda690000308018915f600074080181d2a1e38802a355bc4000a081f9630002d0801208028bd00ed84802a031e48000c559680001a029cec004008007573b952c8030ad30040078703b54007a01b0c80012065dec00400a764c0006080002f06f2e8801e02f5bc002a08009f71d4558807e08007c363be44800208154d30005788028080086931c7e88036046614007808006fd014d24801a7f2e4800280803bb7067278801408003d700a73080340809f5300022880c60808f2300e6dc800c075c540168084450f00008482a808019b100217c81c008006fb2de1b4841a08000ef43797080200850daf0002b0800a08042b504497c80120c5b9800200801d63064fe88006,
  0x800f6b090aec826469d68c02fa5a280800a45b573000160804291019014800c080399101cc2c80020823b8003008003a100f2d8804e0803109008624802808022e1000a8c808017ca74001815d784002a0804fbb002078803c08002410170e08004083698500010880543b8fb0000605789400501c981c000c035d7c003c08136bd001e14803c08035090057bc805e08007eb007380811684280400fa0814ef700042080742d2618045c080a7fb0002c0804c0800281ad81588036080643900804c801e0802a6b00d3808024070c38003e086717b000034808202eb180210259c980026080011908008a501071500102dea6c00300785f4006c086366d00003c8012080c96b000210800e073aa4002408002c534fe1c800c0389b4008e048f780012080065b05e86c802c272264007e0800269009c408034080a9070050e880420bc76c00020806cfd00b59081ec,
  0x8012bf001a3880880811a2500091880240800cc70c1980804ab001f400180809ac7008f9c80228db7a8001206cbc4002a05d600005608092ad0001b48006c6a1c8004e66a5a400460469e000803d7020005e08009e302c15480f61d34180026080087100997482dc08065b90004c4807c080002b2f2644806c0804087003aa4805c2ef094046808426dd00052480840802c41000acc807860899c002202c0a0003608113b70001bc8006262158003c0804aed017b5080020d7e2400481b086c005a1bc7e800420809e87000afc8016080009708000ad2f97490036080914f000f24801e08031c3001b90807408054f70005c8802808001990a10b8803c083792d0005a08036088a767000024802416bffc0020080006d08002410302a5000a025068001abd514c00042fea4c003021cc6c005425cd0400ea080045d0385808060080739f0005408180080079f0080408246,
  0x32d6fc000ead34b00010510ed000080808acb000a6080e4081e5b7000208801e0801cf900d994803a4931e8007207bef4027208fe3bf000020805a2658dc000a0801fd3006d9880900802209017748801a08028ed00db1c801833acc4000c1379fc00e4080194900119c8118350784010a0800bcb8c237081c2080a87d0003ec800c07a9a4003c080c2ff000e748022096018001e080a20700312c8006485fd0000204f2ec00b40509540076080288100bec881220800ffb0072ec802244e7d0000628d64c00182014a400260803085004fa8803027f7b8000a14328c00540d1dfc0014080b3f900064c803a0802f05012450802a080463d0016d4803c0603fc009608000b38bd448800e0805491001e7480ba08000fb016c18874206a26c004401b97c004e4d7f40003608004bd03d244801008000ef080069d01dd8500060800377366d688068,
  0x9fc2fc00700800137407574809e3538d8024c08006490ec8d0837208760a300008c801e0805fe7001270802a080ba1700336480820810b9b004a58804408003c773c2b0825612ed6c007a08003ad2f3c30804e08005ad08007bb0047e5000a08000ad021780800c194268000c0b2ef0002408009710089b8801408024850398608078035c30000a080095f017664803c0800f5b009f54802c088349500002c80460804c21002e8080c0080025110d70080268973dc001234a350001606555c00500e083c0082080128f0d3ec0803208114bb003e84804c080836f00e6c4828e05faa8027e148174024401fdc4019208000c7151e00806608e17c00320804a410004d080186786200034080309500124880140815cad000190803a080010f031dac803e08170e9001720800c0a9f180034080d12d0002a0808c080295d00a6e8801e080303b001094803608004e1003aa080ac066dc8006202cb94004c,
  0x8005273e8de8802c05cf9000ee0800b9b3aaeec80200f01c40054080674500066480160802b3302ae40800208001390b1104804264bfe80046028ac400fc949f44015c64f2cc02c08be344002a3acd080042080257300b0a48022080065b26ec20827e0800a63002744815c08007510b534c80220800295a2caf8803008002597ff6f88042080016f05586c8050080166f01f57480280af134002a080048105d840809808000a708002830583f1004808022db004d00802e080636d00f564801e42286800a40301a0001808008bd34b010805208014a102f094801e02c970013a02591c03dc0802a2f0044f4813451997400702a30fc00240828c9f00018c805401bb04013809813c001e0800709003300800604f95c005cd4131400240800d691a0bb4800408010af2d40148026263860008208018a7112ac4800e080145905d88080305e0d20000c0805639000b988042,
  0x801d0900242c80640800727303dec80d2802848006c0800d87120d50828e390e1c00928d2330048a4c5b1c003208008c3004e98801e0802eeb0175fc8048080611301ac6c805a0822b2b00045880300299780030036b980034080021d03c4b08014a2e4c80066622d44004e081761d001040802a084be8f00010c80a8080031d00dffc801e08001670b716080a008003d732a1e080320803e0901c3cc801c8ea61c0006080b5ff00418880080835e1b0001788034084000002c08c84cb00005880400801543002ec88038712eb80082162e6400020800bb70037f080ea080bde300163480220802db50006a88284082a683000c5080120803191011b34805e0839d000600800047080045d0add9101f49e43c801c008171df0000a880c001fd8801a6080010d125c6c8028080069d0038ac8092072dd80024431500006a08002ab7e6d8c801808003d1a77144804a08001013bb0888042080130d010204802e,
  0x80028d10fe54803e094304100002880161d87dc001415d69c012a06c5700078083990b0001e080cc081c4a1000b5880420803161022f74808a062790001a1d9a9400420800e4b006ce88016080040f004f1480ce08043cf010bb080ca08000c52edc0484760807ef700169080341e2448000e4f47ac01140801b4f000afc8112080281f000ba0801409db171000008806008001b703b608803a51df8c0044046b7c005808062e900084c802c083c4910000ac802a0234e002520bd8140016081ee1d0002d080302fdd50002c6bba0800281c64b8000208017cb143a9480420804ce101220080760df74c003c083336b00018c803c2285c4001e4403e8000c080067f320730c0120807dfb00e7fc80b6099ac0002a031c24000c8738740054080017b151eac8072028588003a0800bc31c4db48048080076d0b5c8c801e08012470130c880301caef8019a,
  0x218d000ce554b9400761456980042082824d000cfc800c0835af10000b480500ad32c000a28f668009008000c101834880240a89300002080d217002914806a0831ee5000558805008016af002908804c021ea0008608065a50003f48036848068004808004fd6826b8809a080009702c79c8194083d4ed00007484ce0568a0017e01ac1c002408008e10156e4802cc1cc3c0054082101900028c800c08000ef01e62c803408353d50000cc8030080008324ab6c8080080134f000b9c80520345a8003262bde400be01aa1800fc0800ab5001d4080449991480034080033d008370801a10efc4003c2deb4c002e0800de51f5198807208003a12ff40c80900cbf6400da08010f3005d7080b80800eef190860806e08025130025348270081b2a50009ac80b408000fb080037707abe500ea08018df00230880e40806e77009a60813e3943b4004c080135d1106f4805a454d880072,
  0x81bbf9000168802c6be730007e0802fab042374803608027770157b8813e0800a7f00163c80762b41c0002c0803c71004b688040080002b0edc48800e080c8b700104c800c081b48700040480a81fc95400580658740318080049308004a9007e9d026a10a8b0002a02ec440014296b4c00760801b9d007f0880120801b2308b83c80140264a40004080017b009924801408a00bb000034802a0802d1d003fb880040800481a37a30801a08000a32c1d948024080015105cf6c803a080004708000954cf201007415d88804600db5b800064949f4001410e49c004608015830061f88008984788002408362110002c080600802ed3002080801224010c000407b93c00740803659012d1c8252028c78006a5127e4013212939000544fa5f800022a3154001e08001fd08b3a880c090fcf80118080044300fa3880240801b8303b430806e7eebdc00c0057f1c0292,
  0x80010da7a8988052080002b080003d0f2095404e080cb03000d68801808000ad018fa88038080e71f000f888156047d74009403dca4000c0817a0b00038480140801039009d9480d208001850e669081980871c000160800595002f94801215f330001e29046c00b08ee0dc01365e2288022e02cc4c005002897c001eb5b47000820578f4005008023f311030c8222081216d000d1881aa060fd400060801b31087668808408a13a70000208046082a815000c0c80600870f690000fc800c080076d004bb480a80800fa7000f9c8032085bd210000688022277e6c000808011270099d48082080456100ad7080080800161020ba080700800841017e8080963be6ec003e08002bd11045882ce08003fb067c8c824613ca7000a80804c0d0009608008b4a2100028080003590000080420813643000174801289fce800f8080031d44202880160717840236080035f03b050802479dfa80010,
  0x8006658ff77881ec022350039e049e14020218000890a4fd0800c5cdc78004a0287d4004608003fd003bb8802a0816b1d000ec4800e7a1c0800041a7120000e080026908009eb0062bd001013d604005ad0daf00036080037703006c804e080013d080042701123900a2080387d0012248002085e1710000e080a6080015d48de24803e343dd8002402b130002a743704008208003a901e078800e0803259001984807c0800469013a04803eaa08e800220c7d0400080800b7b10cb14804208fb90008808005b30069c083060311ac001e0e8d5805d2052c0400228d297000240801d950cd9f8800e081d9b3000554802a022f280006080071f0b192c80281000007ad352cc0140616840018c7d66c00100802a6b0035ac808c09e0fc005e08001c10b6070805a01fa940008047d34001e080067f1faad08028029820005601d2ac0096,
  0x800107080028700f125003a0800a975e25e88030082122f000438800c1afb20000c0455b80018083c49d000108801439c550003c080e14f0013a88004080059915a350804e081745f00012c813406a72c0022080648d001278802a08006f7b90454802c08edbff000044802808052190337bc800e08000fb080015b0165b100c40801253000fa8803e03bac4003a08027c503d78881587ab118009408000c70b70c080320f60f400b4092e4a3000014817408018a700130c80160b796000064001dc0008165dac008e08005c923bd888054080034724b10081ca07c52c01360f810001e81152b000540800137060938802808080d70100c880e4080205f00111080380814f95000e0080960400dc0004325bb400140e3dac007808e7b3300001c800a5714a0002aab18540078080a11b0027e480562981500034118b780020100f78007c08004a30038d0812e08201ad0001048046,
  0x3fb880014055b400004080024104ab38806c0801a11001da080620801d3503e65c80dc080685900038481b2080124118ac00804010f380008c05f09800360801d75011fa4804205f94800840a73f0009a080f2b900072c80543a8a1400420808dc500c750802c0804adb00dec880d808003770125f8805e0803bd103a28480360804d29003ba080240232c80006081cd290004d4805008496ff0001dc80a00838da700008481504239fc00500a71d402620800e09037578800e52595c001e05b3d000460945d99000024804a080032b05e4b0817808022630e94c0801808013eb00fb10801e357f54002a080018500ac80804a03001c002801acdc00360288f0002a17459402a20803835032df881e60801085053fd4800408044c900098480149abc8c005e08111a3000ea080020806ec0198080995300c23c82a0967c24000a080005303b088804408001b704d4d08042,
  0x9156c00020800281006a40804e0804c0100aae48070a4964c0398080026b0c15d480767adc78000cda421000a4b331b8002208001bb0083ac8006043de80150080026500d90880de080425b000414813e084ef8f0001e0800e0805c770008ec8010080020952b44480540800c950ead5c801a08b178004e0800bb70025248024080010108004fd031605001e031958005e080035b6e745c8072033cd80044083470300014080a828387000608cf1d000d8080160f00730080041b9d9800ce08002a51ce1ac800c0815e47000b0c804c0803bb70275dc80b0a9fd5c01c205f318009608002510cd0ac8616080010f0342f08060080024bc93a5080023738f4002a0575c800240803199010af0801001bff0000e08623c0024080689901759c80040801c2d000aa480f2080003d03b560807678c8f4000c080009707e144802a08008cb0b4be880240ac50000065f42ac0006,
  0x5285c801540800029d62ae0814c0800a1308a668804c2568f00078030900004228eef40006080014b00af5080200800f53005950804e080098f2b1eac802a5096c0000c713f4800767845fc000604dc70005408014450118f8800209eb1c001c563994003e26e2d0001c080c461000be8805a0bd294003c0800b2910d49c81020808041000618810210499401e00807fb50003b48020612d6c0040080694300270c80140805323019d2c808208005f300f7388254043a30000c080685d000388801e082190500059c84d80a42140012080017f1f9578800208000e508001d30148b5000c029cbc000a063be80006055794000202b3d8000c080027706cf10804c5e63980002080dab30039ac801e080049d0036e8808e080007108000830f432d00ba08008f906ac98804a080442300304c809c0f0e7400580850eed000114800c0407f4001e08000a3080011b046939008a,
  0x800e092bd40c80b4097fb9f00002480ce2296d000c01730900034027b58000c08072cd001530801808004497faa60805401ea0800600801d4b003d9880180803761007ea8802a0800241009fcc80180803dc10074948020087514000408002bd00a73480e61b6dd0004c0800a8bb3e818804a0846f430002b4821c0e1a240036059660000408000c507495881203a93c800c00800593010a58806c08004d5ae984080900800f0b00efa08030034a400024081f180006280fec001e0800d55001110810806006000600bb02000060800059080008b0962950048080033b14abdc8014303b14000612a8d0009a06c45c001a3e1e78005e086a54004e085258b0002d0802a04b24c007a0802e2500f5388006098ddc00160e5ef00012083d04300003c8014244a3c008e092358018e08316fd000104825208f87801bc246cd00174,
  0x1572e0008a17f8cc000a08002f54b81d88072080017f080038f01eead002401e92400860bbac0000609d8140016081b0310007688060080010f260e38802407860000d2919cd400d87598c4040e6ccb7000500256f000c4085ab8006e0802089003c7480222f1dc8003e08020ed08b894801c080a757000324804808002571f368c804a085baa10000b0800ac5ba7c0008080139d00148480345701440096080006506649880447205f0001208044db0047a4802a16cc780042035044007208007ed002890802408011ef0010a88046099d5c00320812d25000b9881000398880038094f74d0000288034080002b080007150a8410002026d4c00240554240066080176320dea88006737ccc0034081a1310000b4805c0813ab70011fc847415fbcc01f20825e5f000b908018815200000a01b6e4001a080116f222ab88018080481300aa38803a,
  0xd72d5c00101ea3d40012080026b1c4778800e080202d00100c807808011630044b4800c648d9c003ca8c56c003a080b263000378801a0b4764002e02c1480014080ff0009611e3b4000608003df38e4d8802a149aa401000840ab900036c811a15a3b001260814a0100054c8026c44f68000c08006530671208036069bbc002408014a1000c34801008031450018248020080062b009d048024046bdc000a080004308006fb0664b100aa080142f0088fc8018108f1401980807af9001784815c0c89bc0294080071f3644b481fe099260000a080065513748480180316a40012081007300052880360800eb100c09c803c0800fa716a484804208212db000690802a08000bf08000fb7c7e75003c0800b1574e64480485c6db40030144c9c00020802755025b50809001d2f0001037dcd0002408009ada3342880c8090fd0500002880d00be8d8010a455f840012,
  0x800b9b00145880020805633002d4c80d60489a801b8325108001e0803b39001084800c04fa74003a548340002008047fb006680806c0800f07033958802a5c4874000c646cf400480c1dfc006c0812d910011548034080020b13af348060064014006208090850002c8813c028fb004a601f7bc0022021720004808002d7005af080da49f0c400820800cb338fb988002081125d0032b4809608173d5000398800a0800133080024b06fedd001e0e7888005402db10005601a84c0018aed2340076083447d00004881ac0319700036229b6400101a124c000e080207d003788802e0815cb50000b480863ef240003a01ed8c00080801567000eec802a2bc4f8000a25af4c00420297f000020ce7ac0022067c080024056f40007a045e74022c5110d4045c09b8ec700000c804e08001a50124e08002,
  0xef4d400044e105c0008aced0c00e85f997c010a0803ffd022e2080de85a59c00162473c8006ca0dfa0000617157c000caa265c015e0807195000500838e072e3400800483f400060806ee30023f88024282350005e080064708008cb0025a50086080016100a2b88022b91b34001a087c8f7000070805e0819a27000e0480d201cef000d8035dc0006606570c00f808fe0c01060816e4100016880860800fb500757c802e6c88b0004808003c707b78080026321f4001204a3680046080037700a4f4800608208850000c0800271a214001c080c4c9004c1480a20a53c000080f2c90002a080a4ff00a6cc81300800eed00483c8348080074f0520ec8216083b5c100024081c20803d19017cf4800e08003350b6b60808a0802a73034f6c801e08043af020f30803008009770092b080ca080735b00021c80f02761a400140ba4b40016,
  0x80011960fb58827654fb64024608021c702421083da18c1ac001e080042d007cc0800c080903b003868801e080129706e0148078080c93700015480b20800eb13a80a88020ab1418002a080071f009c1c801614b5d800d85b74a8002a08021dd0046d4801a04e4a00042107dc400424a990800122226040028088a3c50000cc8002080025900d660803083a940000a080224f041ea48042080009d02e9f8805ac254640102080010104c290812c080037103ae4886d4080004f08007f703bbf1001208193e700066480160809c65000960800e01f99c001e08004093e89a8809c08018c706ed70802808000611e7440801808008a51e52b0809c1c2ca8010445c8b0001221089c004c11d89400446d77f4001e08000c50800241017f9100e8081421f000d808014199bf8003a2c2e6c004e548f5800da36611c004c50def400080800ce360004c80300806b2700049c8078,
  0x80015d080032b05729500260801b3b0136c080dcdc43b80174217b60015e086067f0000f4807c2c10fc00aa0801241451288803675ed0400a208023ad001238804009a4b800060804b6500ba8480c80800a8b317924809a591198000c0800655013b0080f0080130d24bb208032080224b006b6c801c08666b9000174801408c91bd00004c80460880869000030805403af380044098da0035a0800a850527b484b601ee800054080092500fb98806015fcb8000a08006b90ca64480060764580012080d0ff006f6c800621c5e8001e0819b400725efd28006637961400266f2590000a0801327050fac8042d7b3c80006080f0c50006cc800e0800ed1003770811205dbac001a08003010da218800a080999500066c800e080f8650003288004080017b00d440809cc59e6800680802f0b05c188803a080082100af148032b0e5a000180800e5d00125080460806b1101d6f4807e,
  0x836649000230800a080080f04716c80020809e8f00e008803cb8f3a000160808f83002fc480140c062c001e2d6190004208010a5002b34802808002932845ec806e0800101357820801c081d59f0006d880424e9a14015e0809ac3000338803008002bd06e458800c0fd6d00042080011ba16abc802ac2e538010e4b89b400d80801ad7005d1c8064080160710d874800e4a007800700801bef002358802408002e30800337010a4100780804d9b031830801216956c002c0802fdd004444836c6e63d403a2084278004c3be5600018080028d3955b08002110abc00280800083080050904185d00660855615000030806c3ad83800300800d3f081798808c104d80005232dc3c000c0b4d2c001e7f9278000c11caf0003602ad74000e08007610028e8801e0809463005c8c81ce08a1f0002808016f91cfa408018125d30000e02ccfc002a08003f123b7e0800a,
  0x1f12c00160800cfb01851080500802a550507d080160802275079d1c80240e637c0042020da8001e08004bd013f8c80608641740030504b3400e60d7170017803144000260c796400b4080b1b9000224800c0b654c00240812407000514800a3a612800180800679004968800808002235b50e8806a0800aed0028bc837a08152b7000830818608078d30013f480647a03c400360800df30039f0805005a17000de18292c0088080021d009f24803c08005cb00279c803606168000380807825005b90800c08003d704caf8802808018d701ce7880980d77280012080085d023e1c803006106c000408003d1040a04800e09690e700001080a001c590000c081e9cb00106881b201cec4008228cfb0004e097131100002480200801ca5016f84808a01e76000a008009590443a080f63571d4045c0804ded000774801e08067df00060080b4090e1f70000188074,
  0x80826f004eb480860801951004a4880600a208800100800be9001608808a08017b310464c8002057850003a03470400d408000673f49f4805208003e531bf3080de100068300e874803804467400460802875001248803c082f1eb0001e080081b4e7000ba56f2cc00180800ae55d8d648078084ca4d00004481c22dafd8025008003b927aa88807218420c003008008bd6146048014080143303691c8048085c3750000ec80761000013cfb97081ec081afa70000d88042390abc005001bc4c00720800049051bb081f00800b9b087870804e08f0ed5000054802c061a54000c2e56ec0030080ff85000f4c8006086b3f90000f880402a8808007808002339298f8807419912000480800a8b003070848608008ef03a76c8016081908b001608804a0897dc008a0fb5d000160b991c01400801c330b61748088080015d5bc41c802a02f6a0003c09929cd000018820005cf780126,
  0x80020909cbd080321eeccc004e080095909f9b080180800647008cc08034cd8528000e03284c00541ac22400420556d0000a0800bcb0437ac804a08084cd000ba88012581074002808002e3014b2c80020375d0006c5f142803f43f51f00008086420019c080004f08000a7060d0900d8082155d001398803c080146b22a7c0800e105a4c002ab3f0f000462187e40026080dc310001e881de0800a7b01af7c804a05e078007e180000b3a15c4c0360622c0001c0802b33000d08807e24a8fc00240b6d5400da156d900052081ad230011dc80500801e1301a23c806a08086d10002588066080050303228c807a1b512802ce08006f1120b7c80922cc0f800180803a6d000f68802e0c81b4002008010af0378d4801808014710065bc80a608000710861f0802a08ff493000054801a080085f74ff48807001fba801560803d0d004824829c08013f903140c81a8,
  0x801aab009ff480180800bb90026b48064080320900d44c801e08000a308000e3a280890056081f849000cac8024058d2c00e80609fc00445c4e3c001c6e2524001eceb93800060823ec3000b1c80060802e2d00177080020800ad908c7ac8012088689d00002880540800d1f007880801e080a83b0049b48060080009d080089b018c050130081888d001b2482d6bb1e0803740c7c1002260800119024d14802cdc70fc0046019fe0002a080064d00e22c8066100bc0002a9c0c6c001a08121d90007a88082082b31900012c800e0843877000478801eb51e4c00180ba4f40052080008308001d3063769002a0282cc00140800ae727cc94802808001f37eed5480ce080f265000620803c230c4800362ae6140012080098f00a8e8801608016a9007bb4803e08006fb005a10800a0824235000234817c08181970005d4838805a7a402ac06f3b400560805fd5000f10806408007c90025688006546d2c0006,
  0x2c8370000c080606b0003e8800c080848b00c860804206a01c0006281d50007e334a8c000c080497300223c804609633002dc063d38008c08000c5080010702e8e1014e08017f300252c801808000a706e70c801a08051710003e080041983a80060047328000208067910002bc800a0800259240cc0805a082c6c50005dc80502bdd74003008026c30043c4811a082016d0001b88130080139f000d3881580826dd70000e882340805189005da0824c0800071024298800405d540003208786c012c083298900048480d80800ed56cc01481903b97b4000c06aca4003c029b8c001a18d93000220801cb7047ab480424f3c98002a080215b01908c803013fb8400320814fe7001930806a0293dc00bc74b90c01a2c13e0004c45b39e8003c0800119028000802a08037a30007ac800a01a268015e081e1ab00124c807008012b9037a9480360f0c90001a,
  0x803eb9000654804a01a8a0005a051454001e0852ae30001108346032f4c024c1e7a9400e43c3eac01220802a5f001580801e52459c0016085afbb000258801e08643130001a4800e0dd44000b40803f5f0026d8803009255801ce1043ec0018080ca250001dc800a090ddb90000188056080092f4701748006076de00036045c8c001006c35400260801327000f8880544bb2a0002e087facf0000cc800255e380005a0800dc70abf7c808e309bd0002615fb44010c08008bd001d94800c080009708000a302385d000e09de28001c08139310013e0806c0381a801bc0a737001a4080353b02c0b884b0c39288005623a49c00520320580074080016701e310800a040e54002011a10c001e0800dcd011120800c0832d8002808025cf0015a8801e2ed0f4001e080159b0036c08008524950001e081ac9900008c8012,
  0x831477000610802442333800043b8ce0000608070ff00050480320517d0007009fe7000a4a80e38018408010930109808038132070000a0b9a54002a8cc328000e01bacc000408239110001d4803208825e5000020802828c77000603aaaf0024ec3a78c027a8c3580032c049b88005208043f90036b4803e0280a800120808ab3001bac802e08002bd0485e88024197640000e39796c00369dbb98001609ecf40042304f0800300b6778001a0803ae10022fc815c080093532f89480b4080019101926480120800fa10025d0800a080067f011bd4802c0803ba701b994803a080015d059bb0801e9a49c4004e08077f90024188054080019908002c5021b7101160800f0718d2dc806010e09400e2080075700d86080060800f670e48048048080f305000114804208007db1a5b00801e08000a3080020b19437d001a0d0a50001c08004c7007c988012,
  0x1af68005408092ab0048708072080512500a0048004d533cc006c038e8c00143b1e74001608017e9017e98802a080972500024c802c02a70c001608000e91f20c0801e080002b121a4c80c608149ef000dc88020a7ab4800faa2c89401ca08011ab0aedf081cc124f3804b03e40a800740579b0001805b660002a0802fdb00d30480043c91a4000ecb4688000408024fb02b26080800492a000340942e0b000018805c08003fbb3bd0080540800bcb002168804c080035b052140803c438af80060248ad80044d69a00000c231478000408000ad08000b3031b610038080489701bc108018402d40012a0807e61006564831409e0ce500001484cc0813b1f000ad481380805413012cb4800c080002b06a88480261ceb48001c080f3d1000de080240801a17108dc88006080bf4d00297c803e08004bd011ff0800c41be5800b408011694254b0801808033fd0351e08018,
  0xd47ac400b20510c00344080326300198883fa08026dd00879c8008080337f0033f480580fa7dc0006418578006818ae580010022e1800181433e8000c08000ad0300c080200804e35001e80806c1011e8002808010af002d7880bc023ae0002a0802e070029a48064080004f1bb5d48036080380b005a48802408031f7009ab0811c080fbc3000ea880364d5f84001601e3c0003682f05c005022c88c0036553028004c080033701d61081ac076ac8036c08029e3001f0080340f8778001889ce68003cb2e6f00036080107902bb3c802c046f0c02ee92f2d0000a08000bf080036d01dba5009e1e8200008208003ad0092048018080239508fd3c800604ca40000c0805ba3000498800c0893ad30000308036845d0c0072597e40002402692800060802b97022404803804469c003608002cf00ed70809403a1b80008,
  0x8016af0c3fc0802a08024d7002ebc81dc0800edb00427c825636223800aa0831a9b0006148018080335b001a5c8060080008b064324805a0800503004df081680802d1f0112c08004be7c28005c08004cd012880801c0810b89000df880302cbb18006c080161900f03080200b7a70002808000a71aa18080180df5300032209204004e080d8a10004d08076080011908001fd08154d000c0801b5900569480063e0f4000240801357054d98801e283be4003652c590003208081b300022481ba023c58006c0274e000c20803bb7003c448088081c43b00129c822a046418044a01e58c0016080085104a508802a08727c00600801a3f021f8480120807a5f00024080381b1c90000a0801d3f13e12c801e08004630a4a00801a5a7e04001201bea800a208003f100ab2c805e0731e8001e08004cf005544802c08078d900755c8060021adc002e08020ab00acf880121059fc0098,
  0x1f441c000a0802f7d00369080ae63afd400022094d0003c03e30800dc1aa00000ae85a634001a080519701d750802ebd47dc00662a5928003208001a5012a64806008000890954c480241c88bc00360802333057910806608009ef00286480180ce69c003a09a20002540801f0f003f888028aa6cb800ba08009a37c25dc8398309acc001008004550085d480320e47a00040080006d02dc60802c08105e3000808800c08004a91914508090080004f06c71082d40813b3d002fe880a4438160009c385a780036082103500082c8030080036d00d444803c0857d210001f4800a08079cd008070804e080142f01b6e4802407b2040050082b8af0001348006046dc000dc082315f000ca88044929380005e080159701871480d8082832d00006c800c20a3b40050077b3c01842efdf400e00808bff003e24816608023030009d8800e19eacc0076,
  0x5298400b4d60d8c010c08009070dd30481280bcdec009c0bbebc0028050d24006208007d302ce2880ac0827e270004e08038080008902e3108094021e88000e024cbc0058080281f0016448032545f38030a760e54001408008270d4e6c807031d1fc01bc07901400361003680018080003b1fb52880bc08001eb08002650075d103dc080019903085880380800a6107b4e8802e0801843159ce48002080025f040508807e02fe3c0022c17aa8003c08079010084f0801e080135d0041ac80240ec66400380800b57002fb48006025a30003608006fb133bc48010080397d009aec803e08002ef09b33880f63c9a3c023a1ec568003608001cf09bf24802e080010f1edc8080b008013c3036fa0804008552d3000120807216d13c002a0800527085998806e03f514017208002930107b881d0089482b0000e8821454dda0000c02d4f800064d8e54008c,
  0x80546d009de0810ad6782400b20801b550a9de8800203a46c001e08000a74f5a88803408018d90057c0801478b488046808021e5028078830a0918ec1000024805417a2340012100002535b998800802243800340800053080011536d531003c08000bf0800281017ef9003e9f0274001608004c795f6108024080394d001518802c08000830c4070800a05ebcc0090623bd4003808000a31163e4803608003c70287e0806008000d3010fa0800a080d37b00555c804e08017a50050108012870a1400f8b1a60400c008000e301537480c6330b500060081c70006a08000b523a30c80cc0802a89005fac81e8077c8400b20802a65021cf08044080ac09000158809a25514403aa031f6000280800db700ab9080200801741000f70801608118c70000fc808a3efa90004808010511356c080960c34d4000608006236790f880505aaf28003075cb38000c0830439000050809a08117401f4,
  0x4a0664000c0801c8d00096c8026086ab00028261d8000da081d341000194828e020dd00358080b26900060083a4080002b080003b14e859000c0c8b600012080340104c52c8028182d9c00080832b990003dc800a080007102c598806002d91800140800779003da0805a2121dc0082048a9800182e8a080024084579100009080063d3e0c00021d5d20003a142ecc00a2158a1800300791580216085553b0002ac808a080e585000378802408003b90b55c08014749638002808509950001f880380ce528025227ba7c03d0116fc400560ffa2800702d0228001eb39d6c00120800481298e4880023a5fa400641b6edc00b608000e903ea5080460f02ac001a0891d87000050803608435110001ac806423376c0012080147104e888801e080069d00282c8006020c700074079808005e2c71740006,
  0x2cbeec0018080ee81000454824a080015d00b9a0801e0800815006234806c17d714030c07ca3401b20802485001b70806a0fd4f4003c0801c090009cc8024080121d03458480060800c250757b080140801e9503da68801e0803d1903a2148018080004308004d504322d0088b42ea4003e96f2900024ccdb08001e08097150046f4802e7e2c7000420706d4021208058f90002a882b6085b799000084801e11532000242e62d8001408019fd00343080cc036f9800ae0565c4005e3b46c0012e33ce2c02ec04bd2c009608006fd019560801a1f8a7c00040800e3b1046dc802ac95f100006080095501a87480080259e4000c080098f3c6cac801e08001758a2320801e09847c000c080047f005374803c337ef4001c0800f6b06543c814008015cd067c6480463266d0005441122800960801e4d0013148008083fbc300041c800c08004fd5616048010,
  0x37c96c000663db4000220801ca3004c4480140802da9008b8480240819093000544822e0800ae700329080f01a15b00076081304500030c804804a28c001a8858e000e20801079157c748018080151f007974801a152f7800100804fa90036d88012b5925400609b0b74001404c5ec00060800c6d0062c0800a08001370a1bbc803008ee90f000024801a0808e91000e7880783a17c8005e1c08fc007e131b50001a15ec4400f40807f3d0015248128080022d092a2c80460712c800cc08000710d8a208032a4efe401549bbb2404400824c3b0002148048081413700030480ee0503b8001a02e22c0010080514900075c8074080260f0088f480582efd34001e0b3ac0003201ae340052080004905476880b608ed0eb00002c8010123594002008014b10789c48048210d6c00c6243d3000728ad97c000adbc6d8001a,
  0x80082320b4348024084f519000054814408006b9075e94802a03c840001e27dcd4000877666c001c080082101584c80085905cc000a027dc8000c080000708004492bf201000202a494001e2bb440006008021d7013300804208009491e2d2c8064bb0d940006181b1800180264d800260812b8100031c80522efa58008c080413b004ff08010080fe950004b0808c08f2a97000028858c366d20011011a700011e0814f530004148104080059f002e94800a0817c6b0023b880540d3200002608014bd01c69c80340802597001c14806002396401100818bef000244800493a974001208003770195c08024ca83d800020802a9d0059ec804e080082332f28880480834adb0002088018736868004c080001308000831e000100360801c2b008b2c802c08058c702143c806a080033d013e78800e0cb56c900000480160805a1f01b4e080bc080661d00deb880e24f4394038a080015101b3f08242,
  0x8005b3170b1080c009fb30006c0803899002698808e08008db28110c802408c8bd50000248024086f25f00018c80f80540040120a4086c00640802bf903b0c480123979b0006e03be3c00100a014c01140802bfd00cbac800e08096ef0045d0802808716db0000c08030080046901bde0804208025cd00d6bc80600800053616e54813401f1ec01ce2e6fe800ea080091d00310c81802b7144005808006410047f4808a08018b3001f80800608000ef08002570d176d00122049900030080a207000870800c08006bb2125f88042083ec890001148020080d99f0002bc800a099c000012d9d28c00366183f000060801b830345fc803e6a03d800e408000df012c20800408000a3083ef880300800071ceb3c880aa04a18c006403bfc4006c08033eb00a92c804a08000b52aadb080580801e8f00438080684ae9f00342080980b0027f4845a080035900fa98801a08020c30614448112081d15b0013e0801e,
  0x8018b9011e4480660800043085980800e08025430027d4806c6e92e4000a0804b13000a9880da076f8400820800b9912084080e6069b54013008598c008a08000a302cb8080260910dc01800800359005774806402cf94003c08006117d0b14808608001df0ad87881120805e7500084c835a08011ab054ab080da08012290037cc80067754b0000a16125c0008084ca6900016c800a072168001201fe3c00440800283080033701267d00220803161002358807e4c05e40072057f4800ba0800c5b004b8480560af588006a2ffe2c002a080016100cf00810408074e10003b8812c0811171002de080dc0811b2d0012a880800800223080038b00d8b900b808078d9003078800608002ef0ba32480020800bcb01e958809c08225890009708010080114701575080c208174ef00091c82ca080100f08ba68806608010c10d6dec814a1ffa4800100800517017778802a0803af3004764802a0814a35000b108024220038008c,
  0x80930b000a2080b408001a30183d8800208008590060f480160b2c680008035548001808055d9000f888012070d6c0006205da8003c22cc6000b4182e58001008000290c9048800608005931d5e8480320800e7d3b77e8801208009853a9574800c0802eb70009748052080b11f0001f881be0fc164031c45b0f400620a0850007e08000c516dc5c811402f6e4000608018f51482a080468a8e8c009803347c0010a64034008448cd44025a03b818001008000a7072d688018080378d002268807808013df061ed8803e71855c02580804aed0300948072080c12b008a68801e26cb9c000a0816a51000498802a74a84c0012082beef000b10804808006170050a081701c1bc00172080428500cc8480ec01d66c005a08006cd069d108088a8534000500800b9b003520802208977710000cc805408054eb0078fc803e080dbeb00485880040801e0b0033308072,
  0x22a354001c11a414004e080083f98f670805ad0481400260809e95000a308192080642700817480b4080352d001504839c08d064005a0804409003d888058080069d0180a880060e9064010a08052c700051880942e4e2001dc3f8348004c08000bf052fb08006080065500ecf4801e0801e4900a668800c45261000240801b310b9b08801e0804a4103ed0c804808721c004408011a700307480660800b934eeaf8803a0817f830006b4804a448f0000b235d234004e080013708002dd02b501013208019b1049e8480600800653002cc4805008017231925bc800c406964000c161dbc006a5aceb800c61981140104067b2c03a6080080f00265880800803dc9020968800a8d05f400620802cb7018b80809603174400700800a61024dec810213f17002186905c00018a148f000340854a03000078800212a8bc0042080050b06d960801807a1100088,
  0x8062e90041c08016080030100ee5c8066080006d080015d05a6d9005601b124003c0e9e9c000c0801aff07024c824c080501b0038fc80ba20e70002d00806b2701b46080ea02f6a4000c6428b400520801ecb174ed08048080033505fac0804e221cf4000c0801e6d01ae44801e08001b13a8a50806004911000260804d6b000b7480161000013142ff8801e0803dc104149c800e0856093000040800a08010bb210f3c80540df5e4003205ff20002e42501c00aea9e498002a02b494005008010210f28b480b80805123000e1c805608003d70304a8800a08007515edd3c80aa080009d080040f02cfb1016808b88970000a080b8080119b015cf0847a0f61bc01bc2aac2c0036227ef8000e08022b7005edc804c055a1c0002080115f005960801206251c0036080179b00157080120a80ac004859986400a00800be90016ec8020a1fdac0004080103d0059dc800e123f98002a,
  0x1e7dc400060801105022ea880b051f9c8002208542f3000084801802d63c008c08629c00240e53f40072080585d00782080640854ea50000a8808408021950103b080980711200318080411100eb10804008001cd6a6b30803c45eb08005a0800649032b44807a1ce8f0002808001df6c5e8083f205170c001e042fe0003a080120d00234c803c08010b117f3dc80667eaab8001202cba400d80801d7d0072e4802408000b532bcd48026080141b01e340801808040bd00a9308016080d42700116480380828f5b00008c8076a2de48007e1b5f04001a08004fdcb9918800a080ad3f001f2c8192c86820006208219f1000f64810c9a9c2c007808002f50e75c480140bda497000004801e01cbd0001e09dd9c000a39fae000200800f4d04cae0803a15d8fc006e080060d0231b08010085e61b000030803608008db069dbc80860746d800840800557027c708018,
  0x816465002e58800c04591000721692bc000c439d9c002a0dd42000ba08004eb008164807e03c83001c00805c7d00b6708212082fd2f00041c804e2fcc90000a02cc7c0020085c4c00460800905021990804e08000351bdbcc816a08051a100106080b4080947b000c6880d8023a0800a6084323b000054816e08172450001e0802a0800e9b2ffed48026080395b05e4c0803a08034e104a76c800608380210000c080ce080085f888e848040080044f0fc12c80263156580034080009708003e506db31003616fc44015e9b312800662599dc00b4080135d009a4c81fc26edac015e032fe00096080092300674c80161e45d800081fcf28000a0807f4b00303c8038080307d012734802208340ed0001b08018080169709270080f20803d1b03ec44829e0d3da00006577fec0090156f3c005a0801c99007200808a080357700045c80420af6c800b40800b8d003300801e,
  0x7313400a8088bca500012c800e314ee800608a4b9800660800209011da4813e2aff80000408018fd005fe8801e6a32fc00061b0f30000246b7dc00060426e0002e08006f10dad24807e080040f1b37f881220808095000e9c805a080044500b95083ac440c2801220804459000b2c80300805cc302a124805e0800b99001b18805c08142810001a0804cb71e48001e080077301505480140808f650001cc805208002d737a4c08048080094f03a9b080060807b710039e4804414919400820e4168007208af9c00ba35c3400050b694200028080092b0a83f0805a08016a9000f84804a0f7a480016080098901542c802608389dd000070800a108bf4005a08006650eb158802a080176305b4f480420800167028d70810408802ab00002880300800e7126271883d6080051700ea9c802a080028d01cff8803c0801ac902b23080066c8484001e6713b800d2021504000e,
  0x104ab8000a91d79c003e0813b490001d88118080667d01933880360800a6702202c803c02d8c4000c0802c5900201c808c04462402ee0802573000a28801c1129e00006c9b1cc0074035714003486c4cc00d403529c03f60800f0b0328308034080451300d458800834a7b80016081df990008ac802c7e525400600810903001c8480b20800e35008490800208001cd030bec800a080015102857880360800e71002154807810e6b400142122fc00460a096800180805e8b0029e8802a09decc006608008a50091f88084b9be30003c0f460800260801d7107c7b48010080059f181fec80060801f9114cca0800808002870188b0803a080bedb005d0c811008093a701130c84ba04237800300b7048007a08086d7000b84802e0dcd58005408016db0042308008657b60002218867c000608002a10285f0800208013c30077bc807e08009f702d7f0814e,
  0x2a013c019259902000a0257e20011a0792540132080f7b100010882d2048cec0046081883b000528800863c48800821d7ffc002408bf2c0026080080f080d10805808000250800409246301002c2728e800240800905da49e081541a614800b64bc8bc0016b9d5a00068080263f022df0801008010390036f08026080a13500267481860acfd8001008011470031c88042044f04019a080000001e7efeec00760bb1b80008395828006408005ad6ac200803c0804a810017e8800816b3c800343f3db0011008a5b00042994064035823547c00360800509b3d8d080600801421011f7080120295ec001e08003a1027e10805c1a1c58023e080c20300680481b8080082330385c800c080114500152c802a04472000060dc054005408008c32135e480340800c9d00705c801a0592900034080018502ac788050,
  0x8001150697808008080135d001250800a2e3cd400240800269080062300732d001e055098001a08004bd009ac48096173018003c080061101ea00c01c0800d8d018138842808008f9096c9880100370f800660800bfb00210c80260803f79027a40802e9b7cfc004e080014b08001c100b32901160801b370141a4819823e44400102b658400361006e0007e080006b080015d02205d00380224840030080220302ef1c81d80800ed509a074809e34acc8000c0800f170546508046085365d00029480304cc59c000208010730033e080ae081bfa90001fc8022035400018072b70001a643864c002433679c018a0801a2300535880180824ac9001188802ad00a34002605ef48005e2efc8c001a08000950190188064097dd0000c08006858315588068138188003c5dd3f00256082092900009c800847ff540084080420700379c806608002691d0c20806408011ab01ab68804a,
  0x55d8a8001c0800061040560800c08048b903637880ba0804783002c9480744b4f84005e03b9d00036080a7bf00015c80060800c2f00c5b8800e0818b9f00061482d02f5b8c00c408031b10043d4807809adc4003c08000c1080033701f1c501a0ad95c40096080074b0c6b2080182c8d9000e2096c5c1000024800663e160003c080432500e8f88014080003508000fb5515410046059a24020c0cdaec01f208023d5005608800612d64c0004080075700548480320801f01003c4080120800a616841248064070d64001e080004322daa8802a085dc4003e080044900ad188010aa3b38008a21dd9400201fd09c003403023400840550ec0074081aa910000dc802a0806dcf006d18807608010a300300c847401eb7c01b80805d05002bfc806c01e5e400240aaf24001c0801c551ad00c8026080017502b0c0805e0835dfb00020480140801f510018a4801202e028001c,
  0x80f8ff000178801608ae86300009c805a62629800302fa618004e088551700003c81160801837113cb081ea08121c10036b4810e0272a000503268c000360800823120d6c80840805071000fd481cc05b8cc000e08585230002c8802a1fa5cc00401d97e4009e0d506800520804625002eec80a801b8ac0260081d4b9000ba480761d84e8000c056c70000e30809c0012147c50008a081de400ca1554480200026c38003603214c000408000e308001b10a473d014616f318000a084a797000444805a10e060000c04a538003e0801021005a34802e080032b02b650801e095c0530000248098026624005402b66c015008003553aefbc80ae0800c0706e7a080c408002570080e880140805d310086b08082080026944c514803608000a703a68080720804bdf02bf44801e080051b008760800e086172f00005c80100800329da55b4807e0299e801e8,
  0xfd804001e081f55b0002f8802a024f4c05c82d590401e6217cc8001e0b8f5c00181d26d400d4081ea6f0000ac801e080c22f0002d880460d3c8c0162277bd8001ad39ad4006a08115b10000f08020080084104da10804221cee4000672be00003c0808321004058801804a28800346746700072d4991c001e061830003208013df04a474804208003b90ba9c8804608ae94003227d0a800360887aab00004c802e081e4250000f081040804dcf0266d881360800065559614826a44ac48003e2f41e4006c0845c8f000074802a080227500ba40803c080025106b2d880360800c9516ba9c801e0a79200024030548001808024d9038d2880062d5dac000c08a63b100001c80060800c772a4e688034082ed590000f080de080723b00cfb4806c1d6dfc002a026508002a082312500087c800e0f43480114045610015c,
  0x8003fd22743880d27d5694004c0801ba71187f4803008003b301049480060bbc2000420eb92c00ae08307270000c0801403fa88000411ccd0006c0802e19001248801412d6d00016a30d64001e02c2c8002001b3e8000a050934006002f01c00300807baf00156c800e036098004c395a00003c081dd250000a8803cbe7f1000061db8b40030088866f00006c806008004190ed414809808010e726c38480ac081a9c9000aa4853040d40400ca0809b3500037880060d800c003c78552c005c080958100c47c8084205924001e199208002aacfdec001c07b684007a056f0800a80f8918001c0a82a00066083cc2f0003e480c68bdd78000c7ece70008a080ca4b00558c803c0897fd50000b4802008015c1003c5c8012b7688000280801105048f30804a0739f400900661e4000c,
  0x802ea30050ac83020808a0b0048e8803c43b2300034080a5c50013c880120801e2b0dfdac8008080030501589c810808efdb500002c80c603a5f801ba08002e303ff2480c208098b9009be080a208017c900579480224e2aa8002c0800bdd503e40807c3300d800300853171000168802608007ed9062cc800c080040700c9048004036f0c00a801bd44001e080096b061590802a7747d400727e6498001a08119750003dc8108080a247003f1c82dc04417401ea069f78016a0804be5002b1c80d2080bf5f0003d0801c08072d9000438805408010af3f5130804a6038cc000a08063ef0041b88018080023304ddd880440327d000b201b78c00240800985001d348018080091d00e4e480720800e2700759080020efb04003a1d2f08001e085c4e900006c800c028254008a08007f702ddb0800c4aecf8004a08007cf00c22c828208000b30271a081b047d0800016086748d0000248086,
  0x3cd2c0050513d0c006a2a1e90011008001a301abd081540801127254568803e31f654001e1b29300048080007167c580819004fb60008c081076900032880181e5818000a080031310923c800208024b502170080dc08008a5225d08800e3537a404a20800053080007f05881900903d09f8001e2addc400440800269019ea4801e080b61b003dd8800c2861b0003a02793c0150473db4007808695450000e4802c251044010208013190a89d0803408047dd03b6e880120800445030d2c80180e6724007245e790010808005810957608062080260b0078dc80c00805fc5016f3c80067594300004031de8000c0aafd0002608172330008a480c008000e3015394805809440400120366f001525f22d40034021e1c00362c8cf800185001a8005c08012df003610800a081520300189c80129aebe8004208623c300005481d4,
  0x8000bf012da48018080089b104bd4801e06f7b0007e080007111e644800e045e7800420884d85000104805a0801fd3001d60802a080d6c700099484f808112ed00016c81a408014d502295481b608060df000958800a080199700cc6c801a175d20002a0612ec004eb87c3000220cb454000c042b4c005a42dfe0004211fb5c00363d6ef0001e1c7ed4001e08210490000a8801a082b67f0000648016c7e888006208c2d7f00001480a2091630008a14a51400405ccd240012cb1138002a0810f190004a4802408008154ef4bc8030081b3dd001b0c8072080658d0022088002082cc4d000284805809554c70000248006080c029000768802408006fd01ecf08008080024b020860804e080191500e02480520809995000ba0802401bbb80020092a680034089ee7900003085880800b9b034aa0800c0800599009588802c08001190155b0803a080010f0139ec80320800f67029828800a,
  0x1c4864000c080106900188c801207ce70003c0739d8004008007f748c13880aa080c3250060dc805805171401c408002ab00c1b481cc02703c00bc080047f0fb23c806c1000083152584833c08004fd08005e7006a650054080033700854c800a080f241000f90805c14c66800286d2dc800540800af10658208018029970004808001e700bbe080ea080040942777c803e08cb9d7000050801e080135700100480340fbde4001e08022e103a2308042080221b12831c802a080022332be78800c08004a913cc808066080024101b4ec8056080a31f0001b880ae08018a700712480720800709002ae880e8080bd9b00a93885840b7ef0009cccb7b80004086a04900009080020800bb704b314804c08001eb017ebc8036081c1750004688024080380b000960802a08008dd025b3c804208044d7000a08800c5c94f0008a3937740114084498300018c8080bd4964008804439400200800829034abc80120800a990292408052,
  0x8056e700dcec806e03c9500016080144d000dd480540859c210002ac817609b1cc100001081ea081676300126c820487348c003897fcfc007208b5a0001815d4b0001e060fbc000a025920000c501798001e0801a0300b61c80c808003fb00e36c802808005c939a404804a2e8cc8004c080050311634080301e98a0012c08013450b15888038085f297000178809c01e320002a0801ab903ba5c80ee1d6cd0001eada17400020803761001870801e8ba3ec003a080033d04b3c0800808015c1010b5080fc540d580046080010702259c81fe08033a1020c1083960800115b2ee94804a080362300a43080160800c1157f50480443ba0dc001219e308000acff594002008026cb00763c809c43ed940070056e14002a08013f3007de881689793f8006e082a8b1000184801e08003b9005750803c0802e25012bc8801633846c00260863f55000200808a,
  0x80035f009554801e253a680004082e5cd000600804e08003fd4dd1a480c608005e709697880200800065202858800c12c580003c0805453005ea880a6080312100053480360a4250006208005650061e483fa080867d002cb8802008676800de080014b01067c805a081a30f0000f880160801b2500be74804e18762000140806a3d0065d88076029e8c00328a8ab8004e04e31c0070080009701b3b480440819a93000f7c802450af2c001c0800035080038f05b2b5013408016d90018ec814e0800cfb0037e08042033dec000c0220a40114089dde7000054806e0801223012c80800c01a8d8005e0284940096021d80019408000c501dae881bc59b76000e80800cb307a550801a1ee09c002a06ce18006408ba400116623324006c05497401180803d7b001adc80480800053079824805a08008e1060f1881ac07a410002208003df00507c8044057134001c,
  0x5acb4005040aaf40034080031d027f24804a080064100aac080040800b2310f4e8805c080015b031d80812c0800fd9003818805e08015c500635480bc0802a1d00e42c811a0805f95007540828008000fb77bbc08224080934300032880be080e0d7005124806e08078bf003460800c089bb8007e07702400540929ec00281178ac000608024bb0039a8805408077030053a0801a07ecac002808043f9000dd4804e084fc0007a04e5d400ac0800b99015c9c807a0804d290328008162d044740016080991700645080300cb0d0000e080166d0013048082080062367c110801208081890069b4805c081205b001ae48024087860b00014c8028039e1c00060800409021810807e082e20b00021c8078086fe5300003c81080fbab402ea08000bfa89940801808043070024d0801c080af270067f880020eb89400540801e3d00c8fc80420aa338003a081949500009c820a0800bb990ebe08176080016f17dd7c8078,
  0x52ea8018e6b47c401184bb06400780815349001a348008081da1700094c8046080003b45510080440800ceb58e09880a018fcd80104080116924b4508324075f38001c08019990159f08002090c940034080285d00876c8054080242900090c810a080a7d700191881fc025770000c02d9a800180805e0d000498800297adec006408007cd05f58c802c0818101000094801801aef4000a0830919000060802008004c1278da0804e01b8cc005e9e58d800380ae958004c0803cd1027e40819e08007eb009a2c8104042074000a0803c97000df8800218dc24007c080006108003ad0290650026063e60001c044a4800540696c004100824b9b0001a08040080035530ada0800e27e074009c0d12e4000a086c36b00004880201f164800460801e2504e80480444c152400180800083080009d07acb501600ffd8c00600800407080045d003cb5004a08002f50b5d208022,
  0x6252400420a6722d000010804208006ad002954806c04ecbc00700803f0b002a6c817614292802ac3ae3b0000404cd28000212718c00b27874a00006080217d0f5cc480c207aa70015c04afd8012c166e8000fc080b4130012c880a00800c2f0012a880120800599132aa4801258f800000c080094d003c78802608052c70074b480dc08012310d13f480240802965014e14806e08000477f99c0801c3b2c68004808002330abca8804208001990787bc80120800e2f12b7308032194a34007c080c179004224812e72fc98022c1d39400224080122901478881620d73b40042080064932509080880829113000ba08014064448000602b03400041ef53400060806b2d0008e880c0bcd348000c2b89c00072289104007208039b3019068801e12a80c012e08018eb004fa080e46ac56800700801d21004668801a03262c00d6,
  0xe1c24001e08005291629f080560803dbb000acc80e20800bfb02b020806c37dda8000e8fb49c00423ba398005e0d9a0400ec0fa34c0420080103d0148c48058080022d020a0c80425778600084080057700412881582f4848015a759414004e080047f1b5c2880680800493010c88800a0800ddb0011c48012080149f0cd050801208019db001b84803c02f6f400023232f000160aaa9c009e08003f1022cb880ee082f1f50000548036080a0b7005880801a39607c002e080008906b610801a063524002a243c280094080e4470003c080cc08016250061c88198080838f006ca8808a08007c9002c4c80fcd1beb4014608003fd073a608006069a1c000a080003d080005317b441006c020028001a0865d910001348084080213500cf1c81ea080062301cbd881a408001b132997081040800c5b0142a880ac08040db01d430806e0800bdd08ee7480100203c4002ada10600026,
  0x18cd74011a0a6ad0018c0804a1d000318803e0ac42c0036080022d007e7080b40801e0b0015088058639a08002601a504005208302650000d8801e080269b0177fc801a04d6a8004008009710ae7c8804221acd401dc081ef6b00013480e40805a3b02203481ae085b3d50000a8805a04530c0012944760001e03f264000e42edc8009a08318010002c4800208051d3000af080d0080e171000510803c04a778007a083a71700017c804840d9440042083a9bb00025080100800b57011070800604c3ec00bc06254c01723f8b38000e65702c01c008039fb02763c80260802665000b00802434760800580e3e08058a080078d0090ec80640800b9b00f99c80180da8440006046410000808000e51fc4608052034ecc0072080ab890008b88092020b84001638c5c80002a0ddc4005a89e430000687d124001c,
  0x6ff764009a4eb3100038233300002255dcac002a07e6a800020800d1f76ec5c80480ff5fc0082122df0004a080046304d6e4800a05c868000e03cddc001e08004c10039b0801c1414c8001408008e1d59fd0802a8064ec008e080019935100082c00800c3101178080160800647011724801e080014b109758803215c41c000c08016bd0185d4802808322c00c808020c50135a4801c355a3400aa08062a5000910815c080199900eab8829408001f300e5f0805e7144d4008c20b024001c0d3c5c001208006a1040c20801e02e17c002c08003b300589c800c8a3f4400a608038c90017e8800e0815c6500023c802e080013d32c2b080440801517003a2880dc77ef50000e0800133013fb482a6077df801a8104388001e08005994ec804806e026060003a03bc3400480233640054080035f045b4c808c082b4830000c480ac,
  0x1159c8002408002dd8d2f70802a08028310011c4803c080082900917480ce029b78005a162aac0034080229f008ebc800c04d064000c06342c0080080103f0b9a04801e08001918e4500803ccdae5800f608026c900248c813807257401bc0800fa3035bf48556080023b080065b007a590036820df4008a224058001e0800a85011e5c803e047dd0006401c218001e0d19c40068a3bd4c00400800557358434806205f168002a08008053a11ec80cabb4df00008080033b08003e5007fc1001e01acbc001e01e2380016080689f00465c8054080170902931c80024c7390001c930b28004a5f432c007e0eb1980168062578018a1d14140638080279b031e4c80be893b9800180801ad50129d880020800119080039701ed35000c08b3dcd00004c80ba041638000401d2b0001266a29c003c022614004e080077302d1f8801a,
  0x80019901f4288008080011b080024b00ed69004218481c00c60807f790017188028050d780140080d3690053d882b203413c033c29624c001e0801b831522008028026d900014080014b08001bb04f76900041b8580000608007090041dc80361edba80006080007f024414804808026f50026f4805c08ba8400060f76e8004808005d104ba5880300803c4301b5f880220802d6101d8ec8038080040f07ebe4801608119ed000378803008007450577388078080010f014e388008123788004c49662000300c4980001208120d700378c80b6080103d005a1080e477d2d806ac41bbf000ec08033b9001f88800a0803659000d74803808006850157fc802a0801e4d00eb60801c08000d30237a8803008005ad202908805c080015b123e508030a84430005208004a900bb44805008023bf000c94803601bf40003a0800419bb305c809e080026b169f90807208021730014bc80d00801145002d548006080001d7813808024,
  0x8079b1000ad88006069f2c002408001af2fceac802a08018850028c0801208005bf0cc7f480540353b40118080014b14136c8026080b66f0096888076084ac4700003c8446043f0000400ad88000840453a8019808002f501a98881b2d44d5400ac119a3c002c1319fc00164a2ab8000c0804903019e9080081dcfe0001e0a128400040800347004d64801e0b33a000ec466888003a08005150140f4802008079cf0002e4803c0800119354ae4803614d71000120800c313a039c80a20800727005008803a06cdd4002a1f9d4008c4413b08002c8ae420001e080047f1e748c801201c48000180a3e70000418d8d8003c02679000060804459012024802670584800942ab610002c1ac258002e08002cf23c81480080801693012d3480660800b575196408004125208005608037a900062c8058080496d00204c802a,
  0x801ec7000ac480061f2b780004223bf000540803e2f00094881e002e03805be08355e700035480200801b4f004e1c801e0a9c30002208c52cd000084804808014b107fb0c8068027e2c001e7089d0007c6463c8009226e45c000a55d880001a08000c7021d5480d009320400c80846ec00660801085095a10800a08001a500bff4801436282400300a6afc001e0801b41005f98801008005f306094880600801327205d28808a072e0401e2081ca7d000140800c080143b0895188028080004f1cd8c884ce080ff2b0000e4800221bc0800420877c4d0000dc802a08001750c362080b23c0d5c0036080032b099db0800608011f534065c80020800a97004f00803a08010f13ced6c8048080247f003edc813e080015102c88080203ebcc0001e08a26df00002c813608007e109088880661e60b4000608118e5002940808c080351702e2e8801208009e33443e480de082f81f0002088030,
  0x800e3508afb4801e08351710002b8804415f730000608528fb0000f4803c08016c300163c80662085a00018296db0002202384400240803a87057a2c80ba34a0d0000c0800d3f0191e88014083e7000be2d2ba4003808010b143511c800c3192dc00ee08004c7032a30807408038cf0045c8800a03a374050a08004270105c0806807e2900046080016701875c801e08039af002868803861f7f8001c30fa800038058730009a08029750205ec806204f53800520800977015d2c810ac1c5e0001008002652fafc08036082ad6700051c80a4082e3ed0008a4803a2ac3a8001e080be5b0022ec815808012af02ded4801008001d3080062300c685000e08000c1789d70801c2fc7d8001208001072355b48122080025f005e10805a082a0a70000dc80340800d812c1c0c80320ad95000a8080003519d48080be1578cc00621096c00006080081504b47c80040812cbf00024c8014,
  0x4515c00060800a57114df88042669eac0026bbea2800840804e850158e0809409819a5000018806209b8840012024b90002a080d1ff0031c480221e05b8002408002a100627080200800727003970805208022db0083dc8050031b04004e0802e390007f0819c062f2800c60308ac00e408001c109135c83b625ed8801360807c37002bd4805a08002f508005b3007b4900801e61e8005408f7a5700001080c41463e8001a080040f008644809c080009711df64803c064c9400460802333008c28800c35718000060d50b4001a369bc000240810da7000b6880220d590c000e61b578000a0409ec001408009ad21fc7c800a0820a5b001098808c491990001e080105100e00c80dc0800d1300f9b4800608041e700051084320454740036080014b080037700d9e100140801a7b0109d8805a02fb94005a093b68300001080fa0801e4f00255c82004444840154,
  0x80170f18a480801c2daba8003008102df00124880080800b110041f8805e0ea0cc006e3bc3c0001e03b584002a08009eb01f03080ae05257c01ce1326080198021cf8049c087dc0f00003080320800d790111f480be3fe250004201e1bc00ec08011d10079f48030089608f000074800c08d34db0000148016081f9b10000908024084454b0000d8802a08000e50203dc800e07bba8007e0806a2b00ace480160803c4f0149708048bf2b000042080299b04520480305b053c00320c5a3800ae5c7a6400ee08001d308007c900ac81000e02fc8c0030081bbc0016080138b008508802608001c9033584800c91c204012a08273ef000060802a046b3c007408005650453bc801c023c6407b60bd3c000243dc5a8000e0208840052021f78004a046d8c0042080153715a5208012088440f00011c802e5c1d20002408000c7b06928808a,
  0x803d1b000bbc80b808005650377f48048081381d0001bc801408411bb0002ec803a0800f5300b5c880129c67ec00368ccb680008080a6df0019d8803a08005578473bc8030090150700002480020818c89000730800c256be800be080c91100054c8372058e78026c0cba400166216e1c0174088d02500009c803226d398004001fa58000e0807f6300e73480240800df3033274800c080022d006e3c800c13cad4001271179000180c0140005a9e60b4001cd323fc007e0510a80048b1136800320217b400b40a25bc00d68b33b00768080055d10c20080082f6990000c0826e750000c8801c4aa960001a01c21c00540805045002ccc800401b0cc00120512e8000c08000832ec080802621a304001c080d9a90063b4800208040b7020e1880120800481053bac801e089908007e0360bc00822b0ba8008c,
  0x177b70002a26f64c00080804025006334802208001a5080020b07fe49000c0852147000330806c08c0dc70000a880060800773908394803c07730400060802047001de8802c141b50000a08064270054fc805409e2d4000c0a180f500000c800e12c40000d808174890000d08010080125f0546f08068080042d0800517007d61002273b63c0024d8207c004a08036e9000f40800c08062ad00057880b2246b1c007808c25c0042080319901ad3080128a8c9400429ff168008408029f309bbe0821e08034130014bc83a8032a5c000a07200000d8080aa350006f0801856d96000064c7eec006008361db000474803602c56800120336fc005c0801f85001bc4803a080069d3d50d8804201a7cc002a080001f0800119aad0c1001208164650000fc80484d9c3400200801079025e64804c08134c300408c800c0800053043bfc80300800c25012f248042080ced7001b48801e08000f108001af21c715002c,
  0x800c831d6dd480b253c10000141575280022524e5c0012021570004edb47c400840801d5d05eb3c8086080021d12fec0804208004c70030d480ee136f2006ceb9e9ac00be0800d01026fe88020080051100bfc8801e6efdf40030080014b12398c801808010c90044cc8082712f08002c944fe000540839d6d000068800a39d0ec00120800853008700802a083233300008480240803b2101be94805097267c0004080045d061a34803e08001070800251017a41002208008f533837c80062d51f0004435f8d8001c100004fb25cf0800802146000040802ff5008928803c0800b571996e0804e143cdc0066081262b003648801e0802b3308592c80240800b5d0032f48002080980b0018108034066108008408002dd02fac0804a357dc40108203bfc031e080004303d72083c0080011b0235a080b80987f000b412832800060809a4b0047048026033df000a0,
  0x804a8900098880340804735006a80800c08013f303a9688014080059300f7c08004b679d8000c0b9fa0008608006550f85dc803653fe480186085445d000074821608009c7062b908078080913300bf80810e0804d1b0072ac810664a628006e0800989069cac82e80802681004dec81b008026cb000c4480160800119029760804e0806bff0012fc8012080031d12efa0803c0820f4d00037880180980280012080180704248c8018080bea9000264806e0800ec3261188801008000a308001e70263b90048080bdcd001cf88006080165505220c8054035724000608001f3a559588020366758000a080903b000c6c80442e29a4005e08021b3001080814a0800a1f374e8c83020800f95437ff881a41dae6000880804a03003090802a080009508000c7797d55003e080006708001a3023ec1008406fde800400a50480020081395d0002f8802a080130d001484803a0572100014a5309800640800043080010d3bde41000c08016d305cf88803e9fee4c0024,
  0x23b518000e080006b0e0c3c803a0e0c88004e0963fc00023f4948004c080006b1abef08050a0711000ac08002091f92a8802608002c501027c8010081a50100150c800e6e9d70001e08400030000bc806608005fb088888850e08553c004408615130001dc8046263aa80048080052f00565880c608000e96d101c8008080594d00526c805208013eb02d55882d2085ffb1000224801e08013910db39880a01acf880032080833301381480220800089049080801a02a4e4005408820400160804a0f022998802604a734003c080153701e674800c1cd20c001e0805387000320803a08004ff003b04800c0800ed1004bb4802a8c23800006080831b00b394805c7b1574016002e05c02ae080043f0090e08006abca54003005342c00dc62499c002aa17348000e0805e8501ca9c802208047bf01e018802a09c9c7300000c806015bf94008a049860005c,
  0x2c17400ba024a78005a02942c020408008530d7a8c8030080b27b00028c81381f705c02e80846f9700022480240252c4009a081d64d00012080122e07f4008a0802ce9024888805401a5800030d628a000440800c892fded880540800bb9001e70802e081363f000bf4800c094103700000c80c008030d7000594809e0804aef006bc0808a08e6653000014804e06ba50002e08d5667000054803608016bd01d2c8802a080169f0392c4801e08000977908d88072080049d01032c801e9e6e08002c04544000ac0803481013b78800e01a014003a0a8b5800aa08096cb00032c803a080007103edf08090080107b0189f0801825d040030608051a100c444822e03f138008a0801777016fec802c13021c003494c5cc001a08031730009b081020805dc023208001a3024c4880200801ee3005458806a04df4c0014081d12f0009d4805401a1640034654fe40042,
  0x684728005e01b2ac005a08001c104dda88042092f10300003c802c08002e320de8c84bac40b480042080019108001f30651e50018110de400ec08016e503c1cc80300800da300133c80a20805c870005c881486c3af8002a33ff540050082f35d00017c80120803d2d0140808024623b2800180800a9f3ae728800a98c3f4009896bc0c001c3d209c00480805135002f1c80780803aa90007448048808104000208001333c79288054080478300cef0807008015cd00be50805a2a1c1400503bfb3c0036080143b0e5e10801808000a77f01008034080685d00e17880cc08000fb08003b300e70101be080005308002e714ffb5020808000b3016a948030069cb400500800be90133fc808e080004f08000d319390902520808a4100216c802c03c4b4007c08013af0016748048d7013c004e0800b890929e88026288f3400901d636c00060800b475b874080049769f8004e08004c71f470c801e080034708003e5011fa1001a,
  0x8000ad026570803c08028bb0008488004080041b009ed0802608056230031348006084a9d500005880f60e743402a608006fd09dde0801208fb78300001480580800bcb0540cc800e3300d0001e0802f8300a39c80b408030bf00b23c80160800c8902c9a080360802ab900ffe48024063cb4006c0801c1301e534801a0e49a000180830f001000800269080029500cab10038c74680003a07e06c0006080004f0d8c008032080389900560c8016245310014c0800d4f002c78803a08017270c086481200936471000024834403b98c034c116e8c00060814a6d0011e88056080277f038c5c80120813ae3000778803608007cf11644c800a0800a7501309880080803f79000668801201bd340040081522d0005c48002080501d01f0108094080de6d0033d88006080142f00a6d48138067d7c000e0c3a7000060803b5302e75c801e08f6d8004e346c0c002205fc88004e9324fc006847e43c0042,
  0x21984000c8087f700034080035b0ae2b880e617d4dc00b808000ef017c4c81d0092f0c014e0800373926910809c08160090014e882c608003970071ec80047acdcc000c08073c900b034800e0800335006dd08010080f6970051f0801a1f22b4005805daec017c0802c3503eb2480be08004093e00b880d80803c8900e6888032080065bb7db74804c0800101022ca4807a0800089704288801c0d9f800018080025724447080680800b93006e80809c38a2a80006080be1500706c802a080621d0102b8801e080076d05fe34802e080037704deb080361a172c001e08001df00b59883f008003b316ce4881ac0800119080023301a5f102500bdab000200a0ab00028080107900e34080bc080023b031a38801c0801c450afbf080062cc5740026080388f05f7b88006080a8e5000d9c80160807a11019500800e0f16f401540800841003324806e0800853027c20802e0815fc5000a14803e050798002e080259d03d2cc803e,
  0x8002cf080033700530502243faad40246c764c000be28a8ec015e085b27100017881c2171e4400ac01a72400240802285040074801e083a18008408018fd0029a080020491fc003c0484e400060803a03010a1880540802a01004a50805459165800640423000036039b640002458ef0009a978804003208008e9001ef880520800b99059c04813e7fe3a80084230cd0007a080f0f700199c80280800f95001ddc83aa2267f80124132510016a08030d108e50480ee08000712262c0802644c834005a0800089093bc0804610000671b9fcc800217b570001c080004f080035f0e4409000205b91c00a208022bd016bd08042080e453003bec807c23b7c4001a08069c500028080fa08004b1080075700362500440802897002d4c805a0800a1f0023b080e8080e3690007808048080074f0216308014080011b16eed8804c080115f0463508038080b0bf000340801006ebe00030,
  0x803e41001b3c80609a97dc00300818be30003b480380800653007874800a080015d05a1208060080009508009ef0180610078080116f00f4b0803e8beb2c004c065a6c006808002830ea64c801c080b0cf00021c8018080096b0ea30c80240800c5f8c30ac800c080480b00705c804e082b1a70000788108432b58013208021dd003e9480020805b190032b0801e0800469053f4480520802ec10012f080325f4dcc00be080100f01a850800608066b900459c80e0080021d0be2ac80c608046e50011488232082cb1b0000e48074609dac00460803091000b40811602fd7402d6094948001c070c50006c01cae8004408016f7166330803c08ba36100003880360807fed015a248064300000359a5d4c01a0800cf754daf080de04da44004876967c003a080001f08000472b24b10018019f800012082ad9f000054800c4de23c0030080728f00224480c0080ba2500063c804208005d504b96080080820d00040053370001e,
  0x85c36f000108800208046d5004864801079e474004a08028db0605b08024080115f27a678806c0803983004bb0800403037800080805c75000668804041f568003008004270058c8803c3250200008080219700d390804009a1700050029cf00244225c78029c0802fe70047f0800a0531b40048080224f0ae56480060800ceb010a4080500809b9300bea0801e080c0d70036c480184aa5e400229ce8b0002409e5c80062336074008809eeec00180800ce501959c804e043e18003c08008db098c1080eac44f4c01b2086e25700003880c0080254f0278f88012080092f0617cc8052080042d009c90800e07aadc0040774f3c001a0a63c0001e080af5700693480408d43a4000208085e100398085640805ad30003988058080103f007038806608046430021fc801801f70400127e2dd800f00803d3700bad88038200d580006081b97f000be48064,
  0x9c2100086080006d080061f038e5500d2080013701dc008292080050b0077c4803c0c8154015e2e08380064c14b200044080387d04db5880241daaf0007c080a0fd0001c880729602dc008003d25c016c0805449017a5481c2080119b030a0880260800ae50020d4802e558ab0001a664b8c007c031a7c008c0842e5700052c80400876b40042021d380054117fc0001208073c005c19f27400660d96280186082c3d100007c80cc082955b0009a481d824d704004a080363b001bb08030080d1d70003b0806a0803e2f02d48c803208145490012f8804808374b30001b8800a04509c009008571d300018c804a08030c7024ec08388337dd0000c9939a800180808981001db88002055244003c08096a90005148022c2c98800080800593008918800a03aeb40132080062f070c20806603a05c00f21313f003fa567354002a,
  0x1d05c013cbb556403c6a64a78031a197e34004e080006709330880060831f4f000844801e08046a90150108034080020b421ff8810208c5a4001408012fd0067c480361ee3b0005a08c453d000044800a0828b0d00013880661630bc004e12e5200030080006d6d9200804a082520d00022c800608010f3017660802213893c0050051c040004080018d12a20c80ec0809f5300f724801844882c0036080103f1ea60080ac109158008c08004ff8eb730804c08040a900f168818e2f996c02bc01cbe40098080132d01a89c8102080353b004c70819608002bd008a54801e16cd88009208001f7219fbc802240dca000ba086df0700003c803608010a3061380800e0803cc7008c6c805e0808777004398804408018070456a080760dc7dc005a082745d000d80803e2ee4c40066608ff80024480d70005208099fb0059c4803608052bb0004e0801402cd680004,
  0x80fccd00037880383fd6a80004080044900da4080180800f17019650802c4513880012199664001e080e2c90036888012be810400ae0af8eaf00000880dc0248a00056080a1ed000214848c083344300010c8010093ed6900000c8006080001d080020b38d091004e0800f6b007944814a08000bf0e250080080803bcb00041080dc6666d8004e08006651264bc803e2e37e000342316d80062082040d00035c800c0805aa3003d0c8010205a64005628cff0000608013690028dc80045192040050080448300046c8060080026b13b76c81cc080004706363c83660801c13004218806c2e1ca000981e36b00082087d5f900003c8078083419f0005648032287d28001808019ab1cd008801206dcfc002408003df01ac2c802e452ca0001a1cab9c0004080a6bb00bfc480061fa29800549504f00078080009507d100800825ca90003c080276d001c8880160809bcf0008c481d0,
  0x80011928604483de9e6ca000b03797c0023ea828bc00060800a6326aaf880422b064401220815e590000d080dc,
]

theorem S0 : RSFrame.seg 52999843000000 52999843998322 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410110410400504414114510004514000114510400514404104100004054544155410145140414105504505114455055110500444401114401145510555015510105544414100511504554405154010404114154155510104544450105515444514415154514555554550514515115554514514514505514555554514414154515115110554554551114515445514514114554554145514555550555515515115514555555514515555515554415555515555515554555155554555555555555555555555555555545555555555555545555555555555555155555555555555555455555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999842991808 0x0 D0 7554 = true := by decide +kernel

theorem F : RSFrame.finOK 52999843000000 52999844000000 52999843998322 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410110410400504414114510004514000114510400514404104100004054544155410145140414105504505114455055110500444401114401145510555015510105544414100511504554405154010404114154155510104544450105515444514415154514555554550514515115554514514514505514555554514414154515115110554554551114515445514514114554554145514555550555515515115514555555514515555515554415555515555515554555155554555555555555555555555555555545555555555555545555555555555555155555555555555555455555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999843 * 1000000 ≤ n → n < 52999844 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999843000000 52999842991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999843 <= b) (hhi : b < 52999844) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999843 52999844 RSData.cov b hb hlo hhi
