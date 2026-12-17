-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065398
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:04:19.162478+00:00
-- url     : https://prove2.me/submissions/547e5ddd-7d6d-4875-8184-95bb05d1306b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065398. Every even n in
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
  0x80068500297c80020800b1504883080760812247000564800c08000c50190bc80300801feb0095c4803c0800b3f03ec4c8066080258d062748801408093ef002ce080240805c6f017218808e4bb5a4002028f25c010cbb650c00c2030fa000ea0563bc04d80b937c0006020d300078080010d043f20806c080467f0042d8806c042bd0000e47d41c001e7a7e08003c08001b105a220801c08001af0258188048080665b00118880320b6c5c003012ced4007e0802b55007028800608000c5080017503fd85015074d77c0064055014003008000f1080013902468500a4082f1d10009ac801c08036ad00f6cc801292cee0005409a9d1700001880300816a33000528800208307810004b4801c0800dd30a4934800e0800a63d3f9c0803c080ddf5001d78800a080025904c254801a08000f1028f0080281e86100020080138700f8f0800a66b2740008244fb4002207a028002c08000bf08000df02fbd1155c,
  0x80079d0175f0801c08001c108002b3009d69001208014450bd984800e0846747000188801808005fb002ba880400921a4500004880e6c7a714002e08151b50002a08006084aa4f0002dc8018080263504dc1c802c61ce440442080493d01ca288080081451b000a7880cc0815dfd00013080040a0ea8000c3358b000440baf58001001c6c800d808001618bdc88804488d530000699aeec007e07b8180198082f065000068801001dd180012080121d00417c80e6080017f0556d8808819d3e8003208000df0800251028b8d0022080074fc01710801a0b883790000048010080285b03420c8036080253100fb70800e022ad4001c05ab04001e082309f0005a080bc09cefef00000882b2080214900401c82d608001af0800655013b39004c6d2540000c080003d080040f096a09005a080018503e604802408001a5080055100d5e50018460914000693d950002a0803a3100551480200800757b0a5ec80342d19d4001a080019108002f900b2c10046,
  0x14a5b000160800611334974800e08027e308e688801006b9b8008410e12000320812f71001e2c8148080024b03c6cc80480801253057cb480140800db700121c805a080003506010081f208000950449e483842f27cc00400800233059b44803805a5b4008e0800d811e9d688008080004908000f10d9b99004659478c00f01c9f440062083856900009880a6080052f002afc80360433b0000e08032ed001f84802a080036d0db0208040086b281000060806009eee0007208039250063b48036082bb8b000090801a45313c0036080018d072d10802e0879ebf0000248024080041b041814820622fcc001240802185084e88804abb034c00fc08008a50490ac82f808c9c6d00003c806241369801561e70e4000a7665d8004e0800971c66d5c801a03e258005808001d31364e88002a185a400b40bef22d000004812a12f2e80122081f5af000224800a08034af03b5e080245a23580074,
  0x66e6d0003010000b568c070800c080c5ef0009d8805408062dd00459080427b17040168b9409c0020080588d000a0c8012080060d022858803608005993b002c806408104450015fc81b806925c019002d8c403da080032b00a96080a20c6044000a08004930032b8801208007cf0025bc800c080112d014de48006208f800014080835d0035788034292110009e6e5694004808007c30065548004167634000e022a00006615f6940034080326b01779c801a080020b1316a880040baab0002608007550ece6480ee080007f04a328801401b7c0037008058f90296a0802a0b690400500593e4003608001a500da008046080565f00066c8008392d4c004c0800a99916f4483420278280062081fc1900067c81060919f03000018814a1f8e7c000208a111d00002080064a2aa40036080700f001bb8801008017c900985880140800a7b01f36080a008002cf5047e08008,
  0x5f7f0001808002a503114080840802bcd0035e880981ca4e8048408003f52e2d8081380800871289470806c4db4b8004a08265fd00036480061546e8002822069800321d323c0054028e8c007e08080470002c08016080382100acbc80320800305052fd0800a0cf4a4004a08000d3294728804616914c000e0800517027c20802854bf100020080023902d7d0805401c828008208004b1027a2c8026080db6b0011d880fc0800d01005060801c0802e33000fa880380803f3d01881880641b5a90006eb9a614007808015c5006754807e6d5a5802a44f01a003ae08006cd6e50d481e8080844f0003ac800c08002dd293084804208096cb000f58805a087865b00002c80160800fef0095888054080f667001710805408100fd00085880201e33b8000c069d100006036e14000c08070910080d4803615c080001c08006f11384088020080266f002a88803008bf569000068801c,
  0x805a130015188072080ee810012e480620247f000661b635c00b8081a5f7000d8c80244481ac02ee0802ee70a6350803801e0a0001625463400500860d6700002c802a080199900220080180802e250029f0800604ca24004e08013810011c8804e082890700008c8064a9976400200813cdf0001b4804c3a11cc0024080303b000dbc81340c6af4000a9815b80026066a6c00a00818f6100021c808409468c01229383f002ee0800ffb01be24818c05aa0400220804bb50245e88008084d56900020880640801e49000b4080320822bef00008c801c02427c001a0802b330278508024080281f0020a880280801b7307663880c6080c3ef000e34800c08004490035348008080102b1d870c80be105858007e0771cc00180934f6f000024805402517c004236c6f0003c0800305651f48800e0e2e94002808002c500e2bc807a4ebbe800a0cd9e1801a4,
  0x1af768023802f568002a03119400540802b310008048032080026b7a3a388090b7db98040808152ef000f88802e088038f00003c802a8629f8000c0801529109cb0801eba51fc0018080123722bb34804204adc0005608006471863348046035598001255752c009801e62c000a02d5a000d2081b0e50008ac8014080763f001edc8198d00f9c00a20489e000520800b3f00b97c80020373a80078022b38015a080137b327c24803608069e50011b880260f2f8c003a098f58004e08047710080dc80c00802a7301bd8c80c608001af06b64080020804369016274801808000710f376c802808028310206c4806c08000470514ec805c08064390004f48006084a8c90000a0801c080179f0031c8800602bdc4007209e448002a08008cb50ca6c8018cf8e4400680dad64004008004cd2d4c4480420442e0011008000a304240081080800593098ef0822c,
  0x80016f022f0880840800dab00e2508036080d01f00015c800225238000d0080032b0062a0803808233ff0002908042051464005809938400920805e9f002fd882100802e37011318801e01b9c4002e0800751036960800201c5340022080d7210019f880120801fa505727c80660801dc50093488018203fb8005c080e25b001540800a5a47f4003c080017b15a02c8002083879b0001f08010083fb8700015080480800223023a008054081849f000a98803c0fc960004a08018ad0a02a481c2080017b08004c701bcc903ae8d8dbc0174add13c000a080329f08f850801208007ed007ecc80900800823005cdc801a0443680058080023905de888054088976b000060801e080562f00e79c800208bc60009a16ca940090080d4f90001ec80c882a504002e0800989b6ffa080480800581008250800e0801cf300583c800a12b5e00018080193300ecd080840800ae7024c48802aafc5b40026080042d2537a88108,
  0x191904009e2779f0001e163a8c005808003057274ac800201a90000c610efbc024a392b20015c05a6a800120a38cc006e0801fff082bb88040080300d00ec8884a4cb7420003e0817e7f000824803a031b900006080041b0505bc800e080083f0368d8802a081833b0026b48018080052f0098248084080022300b66c80040801115015ffc8062080143b0a9a90800a0800fa10625bc8008a2ec84000a080008bd26d388050080044f00624880302b9678005a08395ff0004e480220807cdb000240803e080289f01d594804e8dbb280102080019900b57c808a0d6750003408002931e6108804e081485d0003cc806808003cb05c0ec817e080002f0800137a473c1000e0224bc0064019944001a5dff28001e09c1b4002e08001151693b0803208000bf080052701ad4d00843d9fcc00e808417400e408008ad1318a4834aaa6668017229de040038162b8c0016,
  0x2f684001c0821689001014805a08000fb0b1f48804208015cd31973481200a61f400c60cf28800aa020fbc01cc01d66403b6084ed87000050801e0805d5500754480043f83f4003c0800eb90025d480320804c2d038a10800406c708006832e138001204513c000a080722500078080200800a670e1340803c0800b510fc4e8802a0803b03005d948030080058f2f4ea4803c0228040064058a1c002008017cb00efbc802e08001f30156a8802002ac08002a080224b000a9c80648dec34019808521770001d4800c08018fd01335c801e05e9c8026608165e50010ac825c02372401f226b0b000540800fe901c848806208008bf169afc801e08107ef0034b8804c08003550140d080de0800c95060cfc805452eef4000608000e9bbddc0800e08002f9ad7574806c0e728c00420802c570035a88004080097100714080140800fd3284618804808024bb06789880d81307180016,
  0x80d45f00499880a20865af5000054801a9efce0005a0904161000044809c0386ec000a0deae000aa06b84c000ad9ec78011602aaac0066080358f0034c0804e058f6c006c1582cc00ca08007bb009918805a26d20400e604a2e8009c1309000126057d7c001c08000a308001070b2765009027bcf40054be1e5c0162028290001a03805c000a6f6fd8003c02c490002c1299e800a208006a300b654804608010390c18d8808a08013bb0031d481b6080003b08000f10aa119031408001c10171e0807808240a1000070802a0800a390054c48022080332b001c088038085ec0300002880762a1314001e08000ad080025f0d794100fe09f52c006c080689f00413c800c08016cf000cec801208013c311035080186ba400005a347264001c40f7640032080b6b1000490800a92ea94006e08000c108003f5045341002808002dd59ceb0805c24f11800ba,
  0x8024bb084eac806806455c00420818dcd0021e082207aee60015e08039250011cc80580810a6f0004ec80ea08002230235e0839607bc6c00485c4894001a08150b5000b908076083f28300018c8066293538000c0800b9900162080140801169004c788006c2a3ec00060800a31005360807c080139102c6b8802a080089f001be48014c3e07400183a903c003c12f604009021d99c003c080092f3be0cc802e729c90001a040f4c01e0080492b00058c81800804a870003a4809c3c472c00341c17fc0012080b963006c4880de07dcf40032080033d01e26880760812509001824800e03e47000580801337031080816e0804327000ef4802a08009f7051630814a11cde4002a1e448800145227c0001e07e1c400820800a75a4190080020803551000e14804e080969d009aa080284a59b00026080026b00f244803a0d00b000500803373036cb0828c,
  0x82ce8d000648804208b462300005483b0080023b951e0c80d20800985b7d0d0802a21ed1c002401f694016c08014710a9fd4811c02edb40036080060700fe188048049a080010ad9aa8001808023450a44d880120cda7c0006452718003c05b7d0006e192dcc009a080062b98e80080ce080319f0012648072080017b020680808a0c3b2c01300800745035d6c80540d344c000608003b3039318805a080051b07bfb480606686f4002c12ea4c04eaa3fd2801dc0800b6f016a00802403f5f8003008005d50098d8801c696720001e08000a307e23480aa08041e70009b0808436bdf8001c0802479006810800e1bb8c400220868093000030801ec4298400380cb5dc00220802cb304e900800243d3d400187ba0f400220575b800500a506800720491fc00100217bc00180db6cc000208000c70781f0805e,
  0xa755d0003c80a1d8000a080001108002090fbf0500309e295c005408238870003b480060803d0303c3f0801e0800685014094805a1480e0005a4696a40072083084d0000a8801a081430b0012a480d6080051ba65fa8802a0803ff100336c8488096b9c02b846684c00d20806a2b006130802a058324001e0800da300202080520800f6715f09c804e08000956c07e080480809bcf008d308006080013332a474802045a34c010008000e92c5a948024080473502d2dc8012117ac8001a080096b006164800402cd0c003008000d3080035f01d2a500320801d71008a9880365606ec001c080018d07167c80240868e6f00002480d876f2cc003677f130007217c04c000808025cf0007e4803c08004eb01e67c80662eeb48004608033eb02328c800608043cf012d80801e03c84c00180803acd008a3c803c082709b000c2480f0080091d0081e4804e0806ebf001c2080f20993e1300001c80309a74140052,
  0x80254b00636c80261a4280001851d55000240808ddf00d0e8800c03b3f0001c081d4d100115880324760e4005e1037e80038061fa800400800ef9001b18803c0e3790006209d694000a0cf3d800240dd550001e096fea300000c805008043bd02d4cc80365a7b38000601d1a4002e08035a10340e0803808011c500c490805a086bb4003c18ad6c019e0ff368003608536710000bc80400800199038ab486d40d172c003008a557100002c804608070e5003c4880240800dfd00a5c08024100004f56fb08804e08002bd026a3c804246a0e8006c080bfb9001c80804e02c8bc000e080158f005b28808208000ad8f5dac800602d1680018ce6808000e080486b00034480ca1dcbf80002080e639004ad480880398f4001a4bf830003008000c5012ef08030052490001e0807c93000dac80a005148c000c02bd940026,
  0x814d40098083aae1000074802e080033500f13880508a3e48001e080038b0959748004061c44000802d51400660806e170062088034b49f00002438ab58003007f9c80006080a69100027c8024080156b012354803011f9dc00020c07600018080296f0d2d10808a081538b000674804608000bf2282708012090713b00003c8176080004908000a7056bc10274089448002a0802e3f042174800e08009431d1998803c1ca69000d20819fbb000a248036100188f0010a08084080025f007df883e8a163e80056045b14001c05073c000e080345706162880460c336c0002872098000ab081f4001a25f7b0004801de600012083a565000064805808024c50077ac802a080055d0070f880300801e950008b880060cc15c00060800b230ee200801808010a300603080d808072b30010e0830e11c8ac038e18c3a8003006d03800500d2028008e,
  0x16a4e4001e029850000208127f700161c8028366ec40044ad07f400887ba1dc00ec08023e3002d8c815408029470d913480980800455010a9c80ba1d2c0000480803a2b03a43080640801c8100c378800e08007db01577c80040800e95009ec480681c261400a809df0d100001480ea9393d0021a0800191080047f01899d02064c8f10009608018850506cc80040ebbe4001e080014b08001b700cde1009608002e700ea3c8044082427b00055c800601cf60003408039dd001428804a0806f8500ecd4800408001cd08003a100b55d007e117d2000a86886b00012409494012c2caa74008a0800223072fc0802408005d500382880440e8270000601d2fc00187aa55c0028080beb1000da48038080312d00dedc806a080007f06aaa0803808039a7046cd080a8081231f001ca080ae082dd8b000ac481140d7fbc01d8278b5c03147fa81c004608019a9014748807a080cbd10005b48028,
  0x12422400620800dc9008ce0800601b9ec002407617400360809007001c60802208006df3da124800c080011b08003d100fbf5001274f460003c0809043001fc8802c560ff0005808060bb01fc2080363494ac00bc03088c012ac7e7c800c8080284900057881fe080c5d700026c8030b3792c00043149ac00420801d7d012c308066080092b0179948026b5923800700800a85d9a328803c080059901f680807855dd9001a6b6705c01d4082be5900076c80de080009d029a20801c0800829036a3880320801e7100fa648012953b60001002700000120fcaa4000c0803aa5000894800e080a5e90001a8801e08076b700f1dc803c050bfc0010083735d00027c80060d5a9800260fb59c005a5e01a8002802c1480048080004708000614fa359009e20b90c005e0b403001be02421400be081595b000e2880ae080d26100075c82b4080113900221c80f4,
  0x8045af008b888126233dac00f608001250faf0080786919f001540811bdf00304882f6080222b0006dc819e72e54000d008001e7018060800e0802b3f0018a4803c080013d0bab5c807c01a97c0054080be5b0001d4801e0803cf7000930801e94ce6c001208029bf06ced08026be09940066080289f038018802a431464002e131628005408042910004e080e605b544020409cba4011803075c001e08013eb049da0803c080397901f128807411b240002208000350800047062a3d000c0fbbbc002c080658d002a14803a08210df0008588002080011914e43c8082080dfc300141080aa81e27c009a04aa18002001ea78001c05e890002c081699700035880963e9f6c008e0a13d000c6082ba4100081c836608002410202688122bff90c0066037948021a8b8ffc00120aa91000a408625ff0001488036119cbc005a0854780052,
  0x413178003808018fd00a97880240f091000280800ffd00924080a2019d94001e058ec0000c094e39300001880740800b65032b40804608018d1000f3c80b6277cb8006c084688b000050805414f76800361942b4002e080007108000a354a801005a080745d0003cc8014379cc4000608000650cd1188070d609c80026021304005e082d0bf0001b08024406578001e080057700300c805a0801a8714b518806e08009fd54bd5c80f404bbdc012807cf240016609c4801ce080fef50000e4812008011fb000d44836202d158004c8b9f80001208079d90002f480200800b7b0366ac8040104814006e08002090e05c0802a080010702fd64803408002e700d01480140801c130dbaac803a18000112a1ae88018157d28002c0800dcd07216080b40801e6d0092d8807803668800482efd38001c080078d007740805a08002cf03aaf4807808061090004bc801a08a94990000b880d8,
  0x8150c10034fc800c080004314836c80302d109c00c0083429b0006ec8028080067905cb74801a080154100ce6880280801ec71452a8801408004c10c8d20800c1fd048000c08008276aea10801046fb900030080249b004950807e080472900399c800608000d301c368806e08012c100643c805e08016db01ab50804e96bb2c00203f4b1400402a7fbc0060080069d00ecdc800808003550c221c808808000c5080071f0197dd005a083c8bf000060804a08001b708001cd0300050102083773b0000c88028100000b32df48802008003b900f9b8800c321b6000820a97ebd00000c80180800b5d021bdc802a12013800440801169334d50805289b944001408019cf0009c4807608007b506c588810a0cc61c018c080094d02ab0c80720804d65012f588046506e5c001a06d2b8001c1d913000d8068ca000f6080ae49000ec4838676ec6800de030d84000a08002e7018bb8801ab09e24001c08148ff00014480d2,
  0x8f18a9000010804005a5d000020800d81001fe48004081f99f0002348018b7af2c002a08020ed01aac0809008031c70048608054540528000c185fa0001208003f50047ac803e080283f032fc080066fc28c001808000f1016654800405c07c003203ad78006a08160330004d4801a06f4f00028080008912f840800e0817a8b0011d480580f905400300965dc061a23cd20007008108ad00270081040800c5f00131880100800bc3003138803c8bc0e0008c080585b01d8a88046081819d000924803e08061c9003f40800a080076d05abac8008080017b01142c8054030db4000418e8d40014080ce7b0030bc808e08011f51a443880482554f800d41a1250008a0accac0034080013900e184803c080465d033bdc802c2454a4003c3f1e2c000608116f50002208054131b58002202affc04740800c8301fd3480080c7dbc03420295d80012,
  0x800517024b94801e080a9eb001d88808a0800265009504806608001c10304f88018080528102b488801e08453370000548026083124100010081380bdcb00054073d780060074968001299c0ec009608003ad03c538804801f52800040807bfd0009c0802470ebe80012080003d04c61480420d4f10000e0846f40132095d5d100001082da08048f70012e4855a0803079000bd8801e0891e370000ec8006c43d6000100801675000f00805401c12800060800053080046303d555002a080083f009b588006076b6c00560803923013f408046080500302202c8008080275f0e83cc80300810e8f0024f480a201ab00001c0d996800180800e5722bee8800608038dd01a96480a40801247003634803c080854f0016ac8010c1d0f401020800977078d38803c080079d071f10803e08124970011e480c0080159b019bdc821c0807aa500244c85ee2c8760003a0802eeb00066c801e03e130000c06d3f80044,
  0x5daf2000540807a1b00028880060800fb50014dc802c0800ce3032c2c8004080077900caec801e09347b3000030805c080346d000a788052c9c4ec00420800935006a50800c08081bb0008e8804e054bc4007818258c00181ba02c0032157a18042408423ad000150800220df4c003a081192300094880060810c7900027c804a0826dbf000658803a0800c7306fb9480a40468c4002264f368000c08002650099c0807808012df000e1080503ba79000525088e4037a0828e05000788801c15c660001209528c00aa479968000cc67370000408020a10110b88006080909d00030c804a01dd38007c0939300048080074f3d176081ca05f6140270b40a7c007809665c008e08001b1122b208036080033d0062c4803609e988004408008410696408004080c71b0008888068791618003c027f5000484d3d20003a081439f0019ec800c,
  0x80017b08005d1019b2d00820800755938dc081d0693a6001840315a8005c76a720013c080011b02a0a884400aadbe9000008803408ac00003603e82c0026080010d04b128800c19b110004e08002ab08007ed00569d000a20a7800002080a76f00d54c80240af294008a093d5a50000208004091278001405233000065e70ec00047297a4001e08000e508002dd02376100140b83d80076080215902351480c614ca000032080acd9000194804c0800761367b3c80180817d2300078c8072080421f01641080080800649985ee08040080012500c960800e171a0c0070081fa690015cc804e2a1de80066019b54006e08003a9004a6086660800dff007b7c814407648c001e080193300a2b0804c0803ec3000558804a5ca80c000c57fee4003a08044590029588012082def3000924801e0800b2900d36880320cc164001804a0d400a0d088640012080073701d5808030,
  0x803fcd005efc806a6f73980092080006d073d84803440706400c60800061080010d62b1a1024c080004f16c578804808019b500c918806c37b120002c0921c80082084edbb00015c80440938e8d000014802822932c00c60805d05008fa0800208100fd0001f4801808003ad3f3704801c01a99400443936a4007603fd80001a0801acf001c6c801e093d300054080175d0014f8801004c6c8006208000b315b7d48052087d5c1000060821608007cd0036e483ce01e56801540802c8102133080381c490000061e8cbc001808000e300fa7c80400dfcd4006e3763a80082db25140066080632f0072a8805408000f1316d1080068d8acc003808000c1ba593c80302564a4005408001af080067900d72d002a05b4d8005e01a10c001e080a829000660805408000c5252438806e08209ff0000c4800a0807b2b006ac880060800a7f0048b48018080022d06416480080802c870579f4803c,
  0x215ac003c1f22640068081a80d000494800408010c141889c801808036cd002b14801e080014b08002570a87e1010a0800fa300cf7c802e05b8f00024080015b080038b00ff7900de3650dc00120805aa9001d88802c08293e90004f0804608193e10006b480120804ecd01bcc0806010b90000140800745002618806a2ebf3c0006022b780012080003d3a3e54802a586380002a080d03d00024c8044081a9f900010480040cc03c00f616f71000e60c5954008a080015b05a89082fe080163300951c81b602182801e8221de8001c0801051001020806875e9b00046119c04004e2505a80012678a14002a0453300018080539500b1c0800602dc6c000208004192266f0803008001b77792f080be09361a700003c80c221c17000300802c2f008830800608611c00b40d867c0126080120d0064308160080071f0102f0815808512bd000040801e46351c003c,
  0x800c0b001900800c08021b300108880100800209065178807a1800007acd80c8064784e0c003c085155300003c800e08029750c5c1880040802e33000c90805a08032990034ec808608044bf00143080469f0fcc001e09db7800440fad2000120801b2f201044802808016ed104a548048080a6e7005a3c81940800a13004054847e03b6e8000e072d9c01440815edd00081480700800a3d00c98480f808026350b1304806a080079f002f1080360801ce100087c80260824781000578801c274b00000c080043f11d61880840349200026201124000a0801445001680801e970eb4005a08009230037508002080404501173480285894c400022124680006080017f01a234806408007ed0afa64802008101c900014c80a63871c8002008009d900525880d2081b13300049c805a8078c00270089b441000020819e45a2ec028e01aa0800160811f6300015c800802278c003c080022d05b484801c,
  0xd32f70002818d08000b408003710ba2e8803cdb43e000c00584a000a2085a061000084800e30524000065efc1c00900458840052da61f0001423c4b80054966e2000304db540001603696c00bc8f272c006a67f6980498080028101801880f6080186706e3ac8002c2f7e80012086d2dd0000dc805208025010316e080440802c0f0218188018031988001e023bb4004c080783d001fa48026089e78003c0800259013cd0800c080f4750038188052249f2400202c303c0018019b4c000a082a8b300039080f6086f25f000024800808005bf12b0d4803408006170104ac8006020ee000020c56e89000004803a08001df01b828805008012d1202718803c08010c10c7d30803c08009a30057f880a00801763003c788296081be65001ea4839a080e2ab0012d881820902cc001621c9a8003008a318000808110c5002cc8800c,
  0x8009adc0b0ac800e08002f501156080040d0308000e02811400100806fb5002424802408000f101b21c805a080017b0250e080d8263e5000ae0806ac1000bc48026080cc590023a880e207c14c00020503c000223e1ec4002404068c000c03d5fc000c08008c3002afc800e1849880052c8e3440002103540005a05a914006ab61a080038080277300cb3880220830c4700033c80a408069df00f65c8012138238000aa161fc001e04daa800680853db90002c8800a080097707f05c805a08201ad000390828a7a284c05080db7bc01ac080708701633c800402262c00360c87c0002008040db00668080dc08077f3001068806808007c3009de8801c07e0c0000c08006790f4c38801408001cf0d6e80803a409ecc001401eaf4001e19145800308dc458001c096210000208000df01eeec801c73cdc40002,
  0x80dbeb00015c80260800337080046300842101e008097b100022081d4081ad3b000488800a08017e90240cc8030080006108001f302f7e5001401a74400700875bb300012c80a408c78c01e6063128009008f99af0000388004078cc00024c0bb6800ba0a3ee4006608037a900148880300803067000528806e080246b02aea4811208065e3008238800819ea580238080001d08003590fc829001808000bf080033706868900180800827139698801e08000c105b71c805027db1c001808005cf6fe06c804c2f46b4004873aba4018e0259a8018c08010af0a8b90802e080001308000bf12bed500363eec0800380800445003cc88046080047f014c9480300851f4d0000e480320a937230000088022b3b38c0030080a469000bf4806c04977c001a03495800720800b5d03976c800c01d6140108080070904b8cc803c084d98700007c80d0080249b00555c80b6323ed80114244820045601e94c00c07b5794001c,
  0x800337031c508032153d0c00ea080025904cf5880ba080152500ef3c8160080081537d0ac822a0aa450018c08247f30003e8813e6a44f401ea6af758001e08000ad027cb4800e0805fc5000f70803c0321c80046a3baa4005a26a88800080806367005c088004021900000608034d30091148012080c0b5005c108032022aa40006499d2000544a5438005e0801cc900294c801e08170d50009c0805a032ae4001e08012d11224908024080cb9f000af8803e0800a75190ec480ac34e89404562f7f18000c080036d08005c9007651000e080815f000eb480060803a6d002308801c0383700026080f74f0063c4808a0d6d9001ba11225400e0036c740040081099300011480200a099c000a01ebb800267edb5c000a347fb8002c0f92f000b4080485b0221388120084625900020880ac0801b23002310802a080659300ba6c8026d1ca500052,
  0x8002f5007584807e485988007808003cb006498820a080001d08003373c07bd002a08032f90114f0809e46443400d208000c503f610804608229c90000b4805c080207d000ea4812a0800bfb03c528804408009e30f959080669423ac010c0802327001dac803208001bb334a0880fa0814b5b0007ec8006080be790041888072080599f009e04807a02611000640801d7d0986e880020804dd700994c802e080766f0051a8802c082292d000670802e15fa74006e0800419348ff8808e923e5c00261d9db000ca0801c2b0503ac836003fc2400ae785d60005a01dba40020080004367ee5480660800083080008903ed210070a2750000260800907003814802ad46260000a267c54002c28dfcc00720a256b5000010800c080042505a8c8801e01d734003c080e135000a24809a08043c70012908006083966700051c80d20800517004020809003b34000200800f530afa00802a0813c0f000704801c0806b95009d448012,
  0x80038b01e5b88008080099b02def8803a08000bf080021d0ace5500120b12a0001a080ee490016dc8010080009724570c80b40800e7d25164c80a402f644012008003010962b4826e08001b7009c0080060800043041424806c3e922c00360801b31130110803c6121f800420321b40366db4968004a080632f005eb4802408037490047b480ba08601550000388046087d03b000054807e080001f08002a11ac9d1000e17125c0018b91c140034080089f01764c8032080051500b0188036710f6c007608115b1000120803e02c134018056377402b8081fd4001c080245f000804806e02482000160800d811b861c8024080149908352c8014252de4002208000a70735c080244f5d08003e8bfd8c007008002abdb52ec800808000d310db4c802852c764001208012fd188d78804a0802273000af4809608bfb8700009882ce0aacc4005008839e300004c80b40bf65ad00000480160800ec3007bd88012,
  0x1688f8004008001cd027f7880060c48540002655c480004067800006e08e381300001c8010080015d08002d700e1b500320802e850191e0801c34eac800560beb105000004810001a1e403ba0d648800560802011000c1c802a1e0458004e18e6ec008208010bb1421e8815c08000a3079e9081321da14400305121e4002408004fd005f7c80c21c16200030080c119000a0080a80d3430008e0800a13163dac802608004450369b8804088c8480008080089b002198801602418c005c080094d2e2f648030080f5d10011cc801c0cb0340020133dbc000a08001eb00a6f880440d9c60002a08001671b37048114080113900407c85c4080191508969c818c08004ff0109b4800a080020b01a13080122137140036080189d01bba08048080993d00fbd0806c08002e36124c8801e040d34001a0595780070081bb1d000168803e0795ec00420800db70094188010,
  0x37980003604fd64007e1640e800920800047261074803609df5f900000880a60800095080094d0199ed00081221ec000a080015d01cfc8805a19244400f6028d8800c2080913300020c81a4c76e4403120801feb0018588040080013904de38801802a948002a04125c000808defc01f237e5b00120080acbd000170800408000950fc048800201a80400241108b4002203e1a80006044ebc003008d078f00002480cc0803a1f01695c80300301ec0032080cbd5003070801c03bb380036080041b018d748012080017f0124f88014126b00003a02cafc001e08025cd095310800c08005e7189228801e080a76b00371480da080755f000b4881620800581006794819c86f07c001a0821b4b0002a880520ae0fc00122b1b50007808140f300276080f28595ec0094080125f003f8482000784fc018405517c000e23d3d000cc,
  0xb3d38d000008800608019310883fc806a08395750001688036080327b001344800e0813d2d0013f0800a0baaec006008069c50004d4818c0800a8128224c806e080028700d9a885760bcc0c002e03744000240805789001ab88012080038bbbe77480060800eb1001218804e6a6554002608031d5007b20800a080b449003da480204f1c0c007e0800be9001d30802a081cb9b0000dc813e7d4a400088080095f00801080263f83fc00520800cb90015c08026082f69b0000f4800a08018c70566a0802a04af7c0036429420000c08002ef1170d880780800a5704abc880121b6ec4004a080109305e8e08034041bc801a00f7af8022802e91801fc0836d0004e0800e211588ec801e0813d57002778800c021480000808024f701615080180801247025f40807007842000380805e0d00253080180800067134240804e280c540006046a380040582b2800067397c40006,
  0xc445c00580800233030414802a080003d080015d147cc1001e08001b100ca8c809008290d7000dbc807e0805d470009788158564bc800340805e850011d0806808006cd0b6c00829a0842421000104828e080382102e010805a08004451cd4948004080060700a41c80240803d7b0114e4807e08046d5006db080480800b230dae208006082a97900009c808c7735ac0070080026b00c3b4805a08001fd0f7a58801274d39c003806efec00ae082a3bb00008880900800d3f05bef8801c08000c73e4ea0803c9a4ef800aa1003c4007001b44400120e529000269f6454000a28af70003c188b08003c08052e502c700803e91105400940843849000114828e080028708d0c0815e081ca7d000094836606f48800280800f5b000ee8808a08006231124ac805a08005c9028aa0800e080fa07001904800a7d1570002c01bd180048194218004e47f65c004608067e501faa0800c6043980008,
  0xb6220c004e08022090007388006313a7c00360900c8d00003080420800a570be7f4800608003df1ddba0801a024a7c00226f4c98006c0e7ed000780214e0008408001bb080032900c1c9007408012290020308090080184302a4d08286246774002650844800ca08000e501caac821041b9ec0090d6ee7c003801c2740042bca650002201a634001a05600800dc08000d348a380809c0800827032b68800c08011c5448050818e2e762400d00933cff00000c801a8b7e40001053f8e0008a08579ad00015c8020030c8c0066080011502b400831608030d100b45480d4080079f023a1c81f222190800b408080e70004a0803a125a84002a080071309919880020418cc0060080028320687c801e080b9990056688028258618001e334d34000e887f900010019f50002c0b4b9800400801f0f006be8800c032fa0000e,
  0x172158000686829c003202a2d8000c080599f001e20801207448c000a4d7ee8000c0818ce3002730800294caa4000608006d3011a80801c127e1800845bbe400078221af000140800e7d153c68831e3653a402aa08130690007f8803c1fa9a00014da496800de08004695c100480c60be910000a0801d7b096294803c0800f0d124b0c800c08000f1177b948066080044f0237c0807e0beb540002080035b084640804c080028334edc880780804b49018c7880320800617a17e54808418192400d60800e0917af60801e0801d63007aac804a01ba90002e18f4bc00260af3d5f00000881ce080052705fb34841a190448009c0800509002da080760801583032ff48158080341901d26480300803a1300742c805e0c28680006080bd17001a7c800c01b78c0020080170f00533c801c0800bdda0d4cc8038180ecc00100273fc001a08008e1001b588022,
  0x5266d801a22d9ad4033e195e78000608042f1001c7c800a080022d027648804e080184326130c8026080073703a39080701525b0000ca7f568004e05847c004e08007d3005fa080260c1997d00000480be080023900f1f8804a7ac8840034411ad4009608063eb010110800808009710620e080664c57b402ec345b0400240d83e4000c086347900003c8032080076d62c938802a035194001023079c000e01bbf8000c053ab000f4088eb9100010880ea082d48b00032480aa08005110151c0833c4b67480004080018d0849c080060804531000f3c801e01f608004417f3b000360c2a82f0000048010039f0c000c083f03b00003c80a82f361c00663fb3d000f87b59c000183dc870003004bcd0005208017f50bfc1c80c844b2bc0100da9124010408074ab01c514816c1a6934011019c7a4000a,
  0x3e627800fc63a25000247c547800040800f952340c0803c092cb75000018804208002e302f3048048736cd40050261e5c001608b4280026c9d36c006404d81400080f041c0016b76948003c0311a0001803ddd00074080123700e768803a048624006608009ad0811c880b4080c23f00276080620eed74044808003c70370d4813e080ba2b0003f0806008077f9002f70801e080018d0100ec80020275b00036b30bac0012278e000084140498004e0bd196f000004804234dba800a627e22c0006080001d08005951a47810032080373f00067c804008003cb0d1cac807e0802a250014a0808408032a700748880d408bd24d0000708018019c40000603ce5c001e11e04800400805c47000a08804a080015d08003a100d3ad0042080410900fee081e408020b901e768811602399c005a592798009408057b5003e10802c3c3d280030,
  0xa8908500000c802a0807a9f000708802a0800dff0087cc80060819f03001278802a1078a4007a22c2400006254c3c006408004810450cc803c0800fbb000fe48042080038b3c1a70820c080009508001eb02351901d81151e80012660984000c08154b70030fc808c080836900085c802202d8d000120800065035cac80600823f3f000234802a03ed780044031ed000240851d09000068803a2cffdc002aac32c0000e6f1cf40016080016f0b7228803608411b50001bc8078080289f0e957480301be1cc00d4080076d002d2c806008062a500233c80300801d3f00656c80a601a4d801282633d80036081a6050001b4808a08009fd501b98802808be75f00004880080e4598007608000e30800151017a6d00360800281864d20807a0800f0b0010348258b8b5ec030c080008b03625c806c0eb4840030083442f00006480160800223010b008066af197c00060800bdd87ff78803c3b27700014,
  0x4422b4001a0977eb300002080240f75e8001e47d1c400040808243012c9c801a0a5520002e0843d9f00047480e608005fb002d2880a80a334a1000008813c080040f29dd5083740d11680162080bbcf0038e480c00c7034001808173a70021bc800417dfb4006c08016f9048a4480fe3bf00801844658d0000623a08400360d8e58000808008c3007eb880280800755009fd8802c08005cf0f7ac08028634ef00006047f7c004a0807c07000890804008020330035d080420800065080031d063a8d00a808031c300351c802006f2540012080795d000cc8806011f76800040692100098080473502f1e080469099b400268407b80052080321d005b5c81eed2d1780046080035b18585c803c0dbf0c007423c974016808016ed00194c803608082df0032608114022e08006c82f9a0035a78850c000a0835983000078804a080003d04678c8004,
  0x800c0b01ae2c80381fbe74002e0800e756ebc2080960ffa14009808013df0016c480123610a000c008006df007ca083d202506c024c0a946c012c08016cf00124c800c080068525e734801e080332b00552880660843f4000608006a10dc6a080041eda8800a22490e400380800a93006a04803a08008510126f0801e08116f5004a7c802a080010108006ad021a21003608016c30e0db4801a6e1e00003408017090804d8802a080867d002334804e22ae6800300827a55000078801808002598604a8802408016f70053708068080c767007f008012d315cc006a080017f08001af09f439015e50622404a2061f9801f208203350012cc803e08735df000068805808006fb01dfb8803e05e924004608040eb010470803c080269f0051788024080f0170000f08002080043f26c83c800608005d1005c20801608000595ed63480680f04fc007c0801a230688d4801e0808bd5009930804a289dfc001208003f545b5788052,
  0xa37c8001c08009771ead108014083b195000548800605b69c001008004270b0a54803e0808ec7011ae080dec7df84015a0584d00266081ce190003a48022551a6000cc0807901019098804808032cb003ee8834e08003f500657c8030083777700009c80320517b80054419210003a080001108001a50cfa45007a080835700029880100817b8500064880060879ea100002480066fd290004e2f6574001a01b88000040801eef004548805c0805387002bc0801e1e95740054334d9c004e039ec0005a0800b1b112dd481e6145840002e083611500027c8056080021d05ef8886120838b8d0000bc800608019ab02cf388022a7964c004e08052c9000cd8802a080433701653c80120804a0f00309080060803bc3002c94802a085d5210000f08050190690004e057c3400349c7f5c004a08009ad05cd5880100779e8000c1270e00042080162506b934802020ffe40058,
  0x8642b8008c0235d0006c0807267000208800c08116e700148080a63ee35c0074ae62cc00a89321d4000c1fc83400280b015400124a91f000320808a0b000e5480582d6fcc011608259d30000b08024080018d3b7e48803003d238006c0849cd900019082dc0d638801ba06d44c012012d6ec01740804ecd000d14804a0435e80036098aac001208035d5039008801c5ee0000024080033701bfd8804e0800779025fa4805c0807151019aec805a09cd20100001080120243040030080033d0c1cb4803408075b900b63480601271c4001808000a70f6894801a0801349001c608054080016f080039700b8b90034080022d18b4f080540819fd30001f8816e0cd6ec023a08000e9080016701324900c608019970b60c481280edfd4002a38f0180090078f08004c213090004408085a500fa58805e08008cb14f19c802008002c500cb748004031c5c003e,
  0x37692c0062080011515e2308036033934003c06134c003a0826f8f000918800808b53800b8080052f02e6388102807e7c0008080021d12bca4806404383c0044303c8c02581054ac002a2e78900028080019906f72080900801cf905b8c0806008000250e2e00822a080064d00a1ec8100191784017a080065502db2880aa801854002269f1200050080b8a50003808010080014b0130e080240804adb016188810a0b2afc005418fbd4009c03e314004608005f3404ef880c208044a1000afc815a060ae0008a2e62e400020e8b98006608004630033648006043b50000c08007d300a2f8801c0edba000024212ec0066080089b2cd590806608836230000ac807608000df080020b04cd590120080a11b00070880e4080180717c8b08384080577d0026588048080010f19426880a214208c001a0800115026d80803c211b98002a0f17d40016,
  0x1faf640038d98e6c000608003fb179c60802a06fbb4004e0800049036970c04005a6f000aa3db67400a6080b50d006bd0811c080175d00a5f883000801475008a0881180488e8000c79ddf00006080298300dfd4802a1aa2d0002602a47c000a02eb300030019e9000fc083928005c01c6c0006602e22c003608022750dd2288006080011900ce14804c080002f90432c80e6913958008a375a8401620800e5907d0c0808e0e41d400300803dbb000b6480600802c1700d07480a20279c000a80809e47005430832608045ef00140c802872c63c006810d06c004608118a30015788002c9bb34009a080067f24d14080da08024df02f8048078ae607c0028250cbc000608003a1018cc08020080002909920080340800c6d02617880740942d0004ca3a5c8008c080538f032b0080a60b096400b414d1ec000c,
  0x8511930000a480060811677000e0880100b0bc800361e0f0c00384fb02c006a08671800120832740110488474000c090ca0f00001c807e080d393004bb080520801e2f00102c8008731a4c00220800517025068801e080009704926c808c01c1a400a80a6f7c00482ad2dc00160800511004488808008196ed000178804c07de80005a08000c787e3c480aa083efbd00036883ba08006a10800727002eb5017208026650053a082d808007511d1d708052243444000c0800853027abc80244e942c000e0a22f00004c8a948001a08017410016548012080043f005210803a0801ad507452c800e0802eeb002720800a13638c005a08096a100ad288008080159b0038a8801c08003ad005550804a0802e57001c4c807c1fc44c000c080008308000df0a8e1d002a34b67800020f340400100800d1f00137480784f71e4006884f02c0010080071f00c51c809e03e8d800be,
  0x80080f00a60480ac3c3a1400f60800c07001818807a080396b001784803046cb4c0036437a58011498351000460803f590006e480202a3eec004606e5c8008a54b214000c08002a500b61c80e00800af10deca4832e29403000420802ec3011874800602b5c0002ad1ee8400623ae5a8039a01d6c40098080017f03ce6c801278d7600034080096b0348a8800e083ca40018080f5c900061c80ca080e2430001088050080217d001678802418c3b00030083f55d0000d080220af68c0008080006d04a9fc802a0800239007fb88028080a5e3002538807e08042730031bc802a08021b300b388805a08016b50e955c8018065ed4001208092b90006c0800c203868001e04c38c000819928c00420817321002368803c18b7e000160f5f6400720800f290070b0807808011d727c6608456059a0c029008000d3026f5c810e01c688002a,
  0x69704005208001cf08001e70b2ae9002a08000fb02a114809c020b8c001e08003593e0d30804802bd40002a1dec44001a13c5380054080b249002290808812060000960812a870003cc806008010c100519c81ac080027714d2a48274080009d0743c4804e0803bb9008f88801808008f5199b48806208012d1071a5c806c055234028e081972900247080280813171000c00800c08028070005b880360800aa9ca3be4803e080008b08000e30c4901009604f72c008e0a7ec8007ad17ed400280800f6b001fec805608010e7021f98805e05258400320b225800102b81f80012020b7400ba0bdbd00132356c7c0278095e50300001c800a0907645000018805a0d25c400422fee30001e6400a400aa080d6850002c0810608021b5121614814013a18c00ac04c25401e208a62800180801bbf0dd2a88036036d84000c3a2a9c0004080bfe10003248020,
  0x2810400540804d1b0136a4802c0840e130000748016081143d000258803cade710003008008590303f081b00801d4b006f9083560800fa100334c800a08d373500003080140652b800540803a6301ad8080400800be1055800801e080183500999c805c03835c000401b6540006072708004a0eee34000c080091d3fe83c804608007378fd540802a08001a30300b4807e03c5700084079d88017073e8c800641122c0005c0800f4d2138388094080004308002e303bd6100d4080a4ad0004d880d6080057700606c800e08017e9000df080240805beb018b0880a873ad3804da7a27bc00101b0abc005441c34c0012080085d380c5880500e51f8007008009a91acda88090d9c878001a080b639002fb4800a2e08f0001204853400088d06940234089f331000034807e08008db013538806c0556a0001608388af0000b4804a080074500c0e080463e1114002c,
  0x805d9500df70807808020c50fcd0082c876db5000f2503e640028095adb100000c800e08006f1968e6080700fd5c00008081f5890000d08066080154300319c800a080183b03a6b0802c5e3b88000a80736c0026185518003408040910007b0808608217b7000ac4805414532400100800e7101a124800208009ef0021e880040c89d000240de55800b408000fb092220811a0839c890001ec81ec02427c001a0f8b60003c133cd8004e8914cc0010080c5ef000f8483740800ef900990480060836d390004588030080006708000ad0543c9002e11562c00860932bc900001080644056a800121f4064008c0801f8500d44480042b0bfc001a128db0001e05c9a4001c13b14400360800e090049b080480802e7f0006c080f8138f1003c00803ba700e99080060d6624000c0800371006f0480660cf8e0000c9ead78003a41127c0030,
  0x94938c027e0aad6e1000008826808f0de700001882ea45a7a40058307614001e185f28000e7a7964004e68dfd000120800f4313bfa4804269a688004e0801b2f009dc4800c080125300109c8088c8094c0030080570b002574804222c80000120f9fb4001e080029505862080741219280100080647500fb5880120a6588f00000c8002080049309d9d0808a01aef4000a080181d263aa881e836062800e8355a58003e0826167000a54810c28d1cc01e009390f1000024818609932bb000018801a08029d7011ee4803448b304001808007d3003e348108080026b0197ac801a0800185011098801ed7fd74001008080150015cc802608065fb002930801696c5940014080377f0026fc801e08009550334a0805a52b23c00820800335d1797883e00814a13000328803a081d4010001a4800e080bfcf000968802808016330010c8809c0800607007cb080260801877001184802a,
  0x80315d013008800e080033d08003fb008f45002a3263f8000447af6000500802615018e80802a256124001e08e11d3000050800c08002cf0179d880161715ac002c6f44440034084f6df0000b480080e284400460372f0001e093fb400140801079003a04800c01e01400581e1c8c003c08000590db0848006144720003208065390060ec80547e25b400820808f710052b0809c08149e90006a880e0d3302800e80800ae50028c8822408005171707808040080074b3fab00813e08003d700576c80507b34b4007608f1241000018821c0813b8f001740800e0588ec0016321ac80090081375300013880b0982028002813e468000e14c27c001808000ef025a14801c0811cf900099c809008032b3000f2480080bca8c002e08001eb0e31a8807e3faf8c00622f1b780012080db550046b4802a01f820000c080092f00c9388108083d5170002d88052,
  0x359080082080004308000470949450012085406d0000908054081473d0031f8800c080422f02541080080826d53000c20806412073800745783b0002408001070ca94880b245df2c02e20800c0700e88081bc1f70b800062bb72c0008080635f007d6c802208003730800623008ce900d40800dbd0d0300831c12fd6800c20825d0300079c8054080f0350010fc802a2efa68003c080040702ef9080046eaf48005a08017c9003c24804408001cd032944806408057010011c480124dfee00032029cd400540807a9b000364800a13188000fe082832d000db4801e0543b80018081041b0028d8804228b56c000408017b30033fc802608008e90247c080cc10000b31d4a88806008b4cf700002880220801a7b005f94800e88724801f610d13c0050080457700033481600827dc00960800dfd020b50802a082899d00009c80d808050290022ec803608099f1005160848814aa3000401d7ab0003c,
  0x80095f0a8ac080460a968c00020800b93002870800a0807f3300024c803e0806c290007608012082457500070480100816d3f00057c802441112c0036179c58004208000590a2e4c805401d63403ba0745f803c0187f3800300443b8000c0e421000140804e3700b128801c09f3300032080358d00db4c801208151750000f880840800101014aa08082080002b22e534805a0801aff1b4ba880441287a00024403d080006080100f017b4c800c104efc002404537c001608012cd1c7a00808669a27400fa03f300005a02d594000e0800af3005cb0807e0801a0315e8b481360800355011298802c0a09c2d000010802a0658240012080094f00887880ac08004693193e080200c87a005ce080031d04922481040802e7f03cc74804264ae58001c08002c50b3a00809e1f958c002805bdc40008080085d0be70c802aabe410000401aef80038,
  0x8098290003cc802a08009850687188026080080f0e898480ac1d2be4002602a908007205da540010098f9d700000c800c5b4dfc0080139acc00040807b17000a5c80200335b4000a0292500026d611d4003a08000df035430801e0800269028c44803e080762d0002788028047328021008049e1020508800808000c1054118807019edf80140907a68007208016f90cd31c84aa0813eef0011c08046033bac006808353a50002ec800603e1880034080036d216ab0801e08003fd00ea9c803c080102500ae24800c080009d0cd02c805008008a5001bec80ac6ddb140008044c9c007008028750008948030080076d005ebc800853311c0072080178d001f288036080026b03dad4805e08000616771c0803008003b90a46a080de08062ff00051c8078080094f051c6c805a02fb80003e17e604002eb73b58004e046674000208004b1065f1880a20df31c0102,
  0x80006105c51c8052080003d055770801436bf48004c1fdf70003c08001df080044901087900380fd618001060c4f80002080060d0b2f4c803a08000ef235d70804e080011508001d309edfd0002080159b009830804008f670000e080673700532c8004615f5400c0d1fab4001208001850312d880121d478c001805261400d2084fb25000150801201ef0c00c00800c2f003d5c807e080074f8c4c9080020804f2500608c8012079f18010e0fe0240328031f44006008006fb114264803011895c0182021d78001e764794005208012d115e6b8805008008adce3a38803c08000c50dc78080cc0348f8004c08002650566d08096080bf5f000834806c0366cc00920a971af00000881bc080549d000a7080043db318001e080005323b05c808008021c10150f48066080467f0027a0801c01c728006c080b6d70007b0809208029a7091b9480d00803a31000d2c808c0274540394,
  0x1329cc001208012df00b550803e4b30bc0024086a52f00015480e874138401c20801087012be880440800871062e3080c6184d2400ea0800683002650806408014a100a7e880740d01c00016081077d00030c80e408110810040a481a610000290800089075d0100d24e64fc00fa08006f70065b88014081c0c3001540805813f3b0000ecefb24004208083e90013308042d8c4cc000a0809cbf0002888006080051500a44c80b4081306d00279c81ca02c7b001e4100fc800de08ad46b00006c804e08012b9003a508084509bf8000e082c9470006ec806051725c00420802e0100066880520aa7240030050ab400200801fa501896480240649040036080b14d000670801608040a90003b4811419eccc004a080124124d9b8815c33515002c40825f51000de8800c0802a5503ae70800a11601c0012244578006608cc6f7000054815209369802e802fc080042,
  0x262c88002a0800185080035903ea95027492ae4c004a08000c508c3a880161129a4001e080685d00bfa0800608051490003fc8008081970f0001348034191cac00c6191bb000ae08003cb03b3dc80080801e0b015644803c438fdc00360800649048a0080182f9150007e8ed20c013c08032cf0447b480488c6544017a08005270e125881b00800fd317f6288032025cdc005208091d9001bf0808c0805083013e68809008009435f267880dc0800137123d80825a344c8400660803bb9004d008070080997d0007e080900800d3f07b30080025ccf9c00340800a992997b48008084b3b9000104800a08007550fe01080140566f8002a01aecc00060800493004bf8807e08008230176fc800a0800125043a2881b8083a08026807fb48010e89e1940066080013d8972d0802a08000fb01fcec804405e24c001608000f100eb68804a08019fd1319fc80ae08001b7066628804e096aa3d0000148004,
  0x74ef14000e25b6700004080f1210015488032471a240022100001327b0408056a4bd6c00e837385400e4092df0100000c8018261b04009e08001b1033590803a1c3dac0006084f83b000330800879508000100800071078ea0800e18c57400600800c31003f14810e05ac98000a0806449000b34801a0801c3302042080d20805ced000694801e100006d1b1c408064080e17f001ed8819a0818d450002ec830046e8b400c629d808002822fd58004408001bb00e620800c087aaa90000c8801c0802abb015390800e048ed400f60805675000b08801654270c00300521f4003e080035f05d980805294775400064e8850008c0325e8006a0811aa10002dc80320800f9502ae8083c408000e906d87880240b77b0001e080044500b13c8044b96c74003408067cd00672c80060801475271cf8803008017270cd7e88018081ebbf0000a8805a036ffc00ce,
  0xac2b8002a080178d048274800a0800ab5256a708048aa4120004408001071093e880642da410002c3e06d8000a05448c003008089b3008d3c804e0800a7b07cf38807208002a10765cc808c08246bf0000a4802207cc38001e080022d00abe4805c01a1440082080fe9f0000f0806803abe0051c0823251000098801623e314001e03e70000b008003b30e84e080220803cc700413480065b329000300802ea5010710806608000890b14a480120800dc9001800832694265c001008004a903c99c801408006490353a48070080c3e9000174804408026c900259480360802921003028801201ba4c00582a7e0c00140801a35013d44800c0a35bc002e080014b022188802a0802f4b02e64480023d799000ac0800a6f02bba880241198b0004e08000e91eb7cc81580d076c003009c3f750000148076062aa8005425a610021020000053fc8d0c25a082c23900055c8148,
  0xd9018006005a8f8029801ec480122229d0c000cd2e8c4002208001b71af118800c74eb9000140800101080011b03ba39000c08dbf000700f3c30006e1ba75c00b2080571f01233080a80e6a00024c080071f110898804a0b4a7c000c28c82c00227be1180060a25748005008007cd006cb8806008005b30531388372046b5c00760800151278b98802c085cc5d0001f08036080e4c002a08004691059508048069c200028081510f0001b080c608004d5b29314802a75a2f0004e08008e10b42948020080015b175d8c8030098c713000014805829e2cc004208048a1000cc0804a027f1401f00802e9300206480308010e40014090aac000a0801d410009308020080029300ead084b4233a7800b608008f5035d04802a085795b00008880160803a1f000774800e0dad80004604da8401ee08004cd07fb08804e080489700481c8012,
  0x8002bd18068480140245ec00a008127f70002648020080009d08000a3050ead00460800095080010d13a779003c0a00800030080005908256080741795b8002a12cd0c004608005d1084af8802a1cc56c000201bb000024b1c4e8009a093f02b00000c8072092ee0001e0803f7d00270c801e081afa50000d8816208001cf0800265037f2d004e080007f8577a88084029940003208005a70092748064080024108002b3041f05006c080138100de6c802008016d901c2c48016bde910007204dd8400060835b31000060804211c8bc00c01e924c016802a38400c01107b400f8b317340010506e2c002c0806b8700077c80420800b115b4ce08028735d5000900838f8900015080120804d330202ec80bc8a698c001e7970680136080444b002ba481e20e0308009a2fca3c004a221da0000a0807ef7000e048006dbce40009008131e3000a2080020801a2f0f27c480a2,
  0x2d1840114080298f00155c80369ce6c00016080074507e624800608010690471a880300800a1f125a78800c08006cd1d6730802a15362400060803871000990801408049d3000478801e07fd6c006666e9000076082399f000e7c800e0806a3d0003c880701882f8001809a6587000018805c032ff0027a0801297000eac8240080085d00a9ec80988aab5c00a6042240000c572bc800500559d80046085597b00003c807208ed3f700001881c208e23c00720800115080034700f15100180810f07000180805628f06c00182df6dc003093ac9c0094080310905886c800e0e2d0000120800b6f3aa444803a08008c31dfb68802a081bb3b0002948026247f8800065100340040055efc005608000c708000e303b0910018052720000608005ad0244fc80cc02e91c0534324a4c01020800fd91625f080640800bf500724880140801f0d184460804676d82c0054,
  0x169d4c0138151f5c000208001f3046f7080103bbf5000206076d0007e05d56c00c0080006d26ef9481180801ab115b5bc8458083f94100023c807e236c1801360804c0d0093548038023594000a08023630010c88024031740000c0801d2312d0f88008080145904ec28804008004fd04a7a8805a0800223080060d00e00500120800a6101e84080020cbb6c0054d42fcc0042080166f00281080283ab5400078080a6f70008d0808008009590820d080a817a9800346270c240174080006708e4048048166be4003c6cf774003e08048e500b878802e080beb7001f2c801824300c000e080042d00e6608096106dec0022082a155000570811a080cb87000d74800e0733a0002a063e84000c0803afd002d1c805a09fe0000ee0800935017034805008012c1031ccc8034080161900b33480380e6704002e080f877000150815e08004eb08387c81f8172e5c02e8,
  0x80011908002e7069ca900020800bc3050234802e02fb68002c12bcf0003c11e118038a51501400660801edd042248800405637000064219a4000e39c05800580288a800420802cb7020c64802a96c4e0006e0800b5104bd34801808189bf00086c8004080084100ec1c8036023160003c03bfb8007e08008db0018fc800608014990074a0801e08000c5080028103278500e6089169d0000b880043a9c50004a080a4e10037e480880805f5d0014f480c810527405c208013492e20d88002023224005a08054df013ea0801003ffc00020cbba80006008004073a33c080040806cfd01840880120803437007224800208009ef003f108084d13a98008a25892c0034080051100c45c800e0801c2d0071908060080047f0031f080580801da500f180800608007b50250a4809203b590001e08002a10572a4802e0800b9b3a1cb880149bc3500070b1ba90000608005ab059bbc80c0,
  0x1b710003608012b50022dc802202d420001e4fa28c007e08023ef000b88804a080035f08388480480c4aa4002a17fa10001005bfb000b066c6d0007e080033714f21c80221321b00054080115f0d73b880981c7bb8039a08206650000848066080035f0046088008054ab8008a08013eb001e648016080008b08009a301b259001a0a7a64000c08339cb00044c80400585b40014080055700f254801e0a019800c40be7d0028e3e5d940132080061f0078f080300800515350d30801401b7b8005a0802e850080a4800a714540001e08001cf2067548020173824001821a0240036026308000605fda4002808037070221f4801e0259b000140801e0b001258800615133c002a68f1b800ac0803c1f01f7d0813a08055c9000694827c08712db000124804008001f70800305008d0d005401cc740098081227100118480d608047a5002f40800c,
  0x800a970465c4803408077f900191480902c6e440026081b0050000b08184080136709fee8810203bae40032058460002e08009e313b60c80180520ec00140808735000ebc8084080066500805c80f008001b710b8b48346080dea7000198825e04e9b400500806ac900079c800a03b208000e080062b08007cd002445000608b5cd5000020808247a51c000e0803229004ac0802ea352c4000808000b508000c501738d00fcb3ec1c000607819000181f78a0001c080033d0189a8803c2b2810007408002dd0200c8801e08000530cda2c80662e8880003c0800493003a488016081bdf7000444802a08000f10800641010b19001408005110be3608060080269b0046a0803a080a07500240c80742d3a6c009408004a94e19ec80480804c0f00d2cc84f2311e38008c08016d30bfef08016095c47900000c800c0c792c002c0800aed0582ac80ea2184e00028d36b9001ce01f074008c08003476769e48006,
  0x12cda0001609eca6100000c80680724f4001e080130d00afd880460860f7f000144800c0800a9900b43c80083089bc004603c8580032081c493000464807e0804f85027098822008000e3041f88802a08016db25d67c807acd69c0002895505000140fe168009454c36000080ec75000180800295c186e0809c0800455089f4880640800ac1480ba0828205f15400300804c4b037df4825225f0680050bcc7b8001608089fb0020dc80744244ec00120800821576400804c23bed8001a08002094563ac800a0800463005be0800208f29400965d08f0001208008711477c480de180890009cbb6628000c08000890800161024a41000a0801bd9010be4800e08377b30003d080120834d6f0001dc802e3d8a5000980a8160006408009a9001ba880c2ce6a4c0094088f00f00009c815e0800d1311d95080a20b35fc011e121bf000020800d55003a648024,
  0x3f42c002a24c76800860800b47240b74801e03e56000060cc882f00000480e4080103d00367c80160808b0d002d60813a0404b40042349198002e081833b00146481ce080262900d83083b441e7b801ec8c0d900014080519700fff880300814ab3000f28804008016c3012288804a22960c001008005514bcdd4801e080591b0008888038083692900011880480808ac700ac88803a08367fd00021c80e608ac28001607aab400320827eef0000b880781c2cc800060800c77001204800608011690011208024087c4d100002880306d32f8001608105f1000a8c8084bccb5c01e80ee96c058608007db6640c8802c01f7b0005e025ac4002a5e80000018080024b3a56908014086012d0000f8804008004cd10b858803255c1ec00100805f3b00048c800c07fcec002c08000e51434a4804008169e7000f6c80020834121000050800a062ebc001e08000253f51608020,
  0x25fa0000a0802f29003384805a0a2b28000c0800425233e80801e080563f0329c480362c4e28005401ab50000c08000831146a8805c08032e900d2208084080c55100044880540206f0000409ed48006204467400900d34fc00cc08019ed053bfc806a0802e9d00673881d608e3f8100004c80d8118334000c02c374001608004c1008e988036682bfc004869855c00540803a7900b364807e1b46f80590080341b068158800408155d5000ab08050100002bb8c370800405ce3800080838cdd0001b8801c080373f003300801a080f1af00059c800608003d108003f50076c1001c0800371a44558802a080ee490003fc808a052320001a19693400820800e3b6235f88054080017500fcc080de08018eb000b7c802a058590008c263f78000c08001a3148a00802408046270223a8801c080009d01758080a408023c5003c68802e37671c001a0806efb005e78805a080050300536c801c,
  0x80022dcb478c80564c45d000366b629c007c080021d04686c815e0a0c10026a08057c501a554800a0810189000ca8802a50e7340006793398002c37c310002a0390d4002808045310092c4801869c72c0090039354006e1892e00318c52ff0003a0627840006028b3000361d358c00661086a80008814ad8002a672ca4000408043e101ebac801e057ff00024024ca8007e080467b0004ec804a088cb3f0000588076080b3770001ec801e028950009e08005a700427c83b4088a56900002c804020ebb400147a6c2c000677df680016189b4c003202de3800d20478c4004608000c708000d301cdb90018080121f000d08805408001bb0124e0801e0b05ec0006080edd70003d8801208001c166720c80745011cc001071e644023406cbac00020801f0f011440802208059d1001584800e,
  0x8019490013ec8014080924700535c802a080018d08001e70b0f990016022464021008014e3002244841c9e6e3c02020de63000180800b7b00678080120801b910a5ce480440804bad029e04808463fe5c0030080baaf005aa48004048a8c008a22ddf0000e080260b001a0c807c04029c002c08021af05159c8028911d0c002402fdfc00480806571006324807a09ed439000008802a5aa1fc0018080006d08002ef0ac70d000419a93400080562fc005a080018502505880b415491000b4080259f001f1880fa0801df503834c81e0d6430400a404d8ac021c02689401c208004cf017d70804637f3bc004a0ed1d0002a0809aeb0097cc80160801d390017d0801e080cc1d0091d48042043dd0000e0801b5900145480fa0d7e80002a5b4574003c07ca7c00080b16f40082081dfa5000f6080123dd484007a080a3090021588132025a8c0064,
  0x8005b325b9e4800e08016e1003338806a0809a1b00056480620801e890ab2908022081234d000f8480020806b270035c880760807a05000b948020093fdc018a03e1a8000e0a180401c80244c4000603aaf00094749358001208011a126d48c8080048fc4005243ba200018080158301dc10800601c58400262d311803d808091f100021881c810b89800340a9fb000080808b21000ee0800c08009d9005528801c55af100006170d0c001a0dc19000fa66e7840020435d04004c0802ba30909cc801801a4cc0042105c90001818fa200048080075500849080900502b0000e0801af300872c801c080018500fdd4800cb7e8bc001206ac20000c0802ee70036a880061dc484004208050290033a8804408035bd00727081600801d8900d7108014083092f0009b88004080008b140580803c15c9d80024080050b0078c08006,
  0x8f494f00001c802208007e100b940802408004fd2ba3588018243408004e08022390058d4801402d67c001627e8380030080019128525880840801997000c90806c0800c0b001e78809e0811695002f1480900800dcd0de584802808022e500d464802608008a50573a0808e0850f5d000174803c08026cb01ffbc80323f71f8016e6dfa6c022c085b1ed00006c8104080025f2cf7dc80c408005cf00e13c81bc0800ce371160c8144c6aecc00920800dd300a4c0802e080b27b0001a4800e2a4558001808004bd140fd881260800c91001a9c80480800ffb013c4c803a2bf4b8002a0802359006bf48012080b23f005c1080ce080151f01e664802a7a58a0001c05545800687ffef800a0053da800449c8330021c161408016808053db003c28819c08180a900081081c808006f10174c0813808003b910e2d080d2084b34000e0803f790004908018083320006008021f1002860802808006d92c1f308006,
  0x800107017d24805a0800f4300a47080840801345000c18805a080773500138c803620dc780014c878c00024087b17500003880180800949013c48802a5d46ac0096adf188003c35561000408ac5d0004e23f00400601956fc002a0801709001c20809e259724017208002b3019800863c0dc968000e0782fc001658e6c0001e08000bf018f24802a08021f5014fd080260d424c004868f644000c402584001208019cf032db8801c080e9ef002ee08018080983b000270803808005951edac0802808067850002d08018080526101e9c0800e080244300758c80183f1d7400c4cda64c008608010c10d50a080660659a4001c080313901cfa480021069a8000a3b8c440006100002506fb588014087ca5900005082c4877138019608010e73b952c802c080109d00482c823402a61c011e091620002c080041b1fa138802a6830540018,
  0x857523000304803a248190004e0800ffb23652c82be08042cb0032588440080103f059678820832c5080014080361100082080120802f1105482480461638f0000ebf522c001c8c2b0c004a085733b0000388022855f24002a0803e65000870806803526000460ac5e4100000c8030029064005008038210011d4804808038c900b1d4801e028fb8000a08011f5026b2c8044080144514d4f4801e02e4b000a8080007108000a70924a1000a2d2a6c001208157c70008888014084b0000ba70c06c00300416ec006a066798003c1b5e200006082e74b000804800e154f180028082fcc5000288809608002870217d4804a12ac1805e807277800ee4d4c6c000c0801a890024e4807e080014b01498880c80800aa900278880161ba5fc00060801c090015608038c8cf500004082f48f000108803c080b9dd0028b0800646ccbc00120800a67057c00801e,
  0x819d210001ec808a09fae0005c08002690800427005d3900120800bcb00b774802a0800d3d007b508058589980000c4acf280026039ebc006403033c0038205654001008043a50101ac80069db6d80072080160f0c7fd4801e03604800362d64440086080cb65004a20800c04956800640800b65065340801808010850021308020081b65f00073080040e7078009c07f35001408ec1f0058e0814b190002a48024b12da4000668d5e000420808ad700166c8046080043f127b9080266bb57c00f408000ef1ef3cc806e080214107f180804228aeb4002e91e1e00042080013d30b8bc800801ba0c009a08000470800083060a99007e080161b00852c800c081ce01001c5c801808030290172d480120805a77004770806e40bc64001c0ca4f4001848801c004e0250b0008a8eaea40012080891b0032e880060808e01001aac800eb125d00006,
  0x80e4c7000ddc80420800a61014680807c06eda8016e093519d00000c805a081047b0002e8857e0800e9b00211480461c1df0003208122d50012a480180805c77004dfc800c3b052400165d2f88000c08020ef0de180806219bba4003004822400040808d410030e4807e0800f17017958800218b3cc00100c144c003808d1bb100004480881231bc0048080876b000bc48042100025f038e20801a1e0cd4002208027370066d880661fde5c00960800455004a108062072d040010b5e90c00446a9cc4007008000f1066ec4801213cec002ea10ab2403f408002dd007e54802c08004bd0030a480880240540044269ac4001008036af00960c80c20800061080010f1da4f100180800a750979c080a008004c1c2d600809e950e0c00b2080011901dca0801a08008db056f0c8022080006b06fa3880209379e8002804af8800140808777007030803a081244f0009cc8024,
  0x9ac78012a3104f400b4080a93100018c804402443c000c08053fb004e7c80a6080085f22fd10800605511c0026083b2c3000298807ed253140028080554f0003e480380fc61c001002a60c00980808f5300e044804e207970003608150f70000bc803608039950006c8808e08014e70985bc80d4617734017a0805dad00c800808a25f89401604c21ec000803c58404ce08004fd4a6080802a04ea0c0004080154306a16480720966c0001e08010f3001134807208126d700042080200ef620001008001fd080041900c6c100c88a395000160801c4f0007d4801e08005510377b8804e01d9ac0014080553d0150a48004080092f017754806e08297310000e08010080001d07bc00800816ddb000e20819a1b0001448030080f21d004224801e7334100066a373f400140800dab01c154803a0801cf3017d7881520800829013bdc8082073c80001810b0900026,
  0x80ef9b000bb08004081e4f90007c88066081bf230000b4805a0800fef002b9880cc08001390ed09080c20febac0096929a800048080462503377080160812f0500027c8006080062b193c08807815d758000e11c0fc000a01a50800060e78940024317ea4001408004c10e53c4804e08003e5017780806a080010707a49c80383d126400fa0800de50165d880121ac01c0300471774007208004a91ffec080180806427005070808608003f1020b648012080db11000320841407aa9800180813e0100114880820e29bc007e0a69f800180801d9905323880140805dd3019f1080520808687000a8c8008d062c4006a0801855000d6880500800c5f012f28800a7c3ee4003805bcfc00780804c150087dc801c080032b08003ad0072cd0090119364001410333c003a08000b3aa0be0802a080179f082134806e0800a31008db08094184728020a10887c01b608002e308004d5007a590248,
  0x80004f080009567987d007c225084013a0801cb7002a20800c68e76800c41b5940001e0800b2301f64480320ceae0003c01a1f80036089d7db00001c850813b0fc0030084f76f00003c804a080148d001c18802e08005f30060cc808c08004630054c48004080354100090c80260d1cf001020809b6300d994802808033f106f234802608003f1114a308004080240b065268801418e7e0003a088ccbf00003c8012080079f056328800c08000e51e2c1080200800aa9002690800a0816a59002cf48062081834d000e38800a022d1c017c080127142870480fa0801181003d68801e0800f29001af4800e6dcd0000400819f27001c80807a0805dc702af1c80d6026460024801d41000ba0826d89000dc481020f11d80010081a101000498803ec5a38c000a080bdef000d98802a0797c4001e080374900dc08802601a6bc00180809e2300041c81000ea18c002c081bcad001994822e080018d0b54d8800c,
  0x2cc4400725d3a10001e080050b00b4c480360800e75002728801209032dd00001480360803e09000fe8810014a7f802100e19a800fca721a001ca1cac74000c0805bd5008354801c68580c0084080095f00245480020800a1305fdd080169887c400ae08092d500037880022afc4c019e080285b0336b8801c027750000c12d2a80008080118d0132f880240801a4d00bb4080420243d400040804efb003abc800e0864ce700003880820800a5703459c820603027800c019dd5804481f822800060800d6900d4c4801408079cd0039c4800aa646d0001e367cec000608000b5147dc8800c14da500050080405d026db0801c081006f000348807a387ba4005808002ab00c9cc802c5e387c000407aa9c004a1d8fa000580802c2f000690802a080050b0059948012080f7cf000f78800e080259f0007b480360801f1b00cc70802a02a29c0108,
  0x1eaa4003c08001cfb7189c80c6190b30008c064fb8026e08013191655c480260ae4300520025770001208004079136448014080323500196c8028264dec0056092ea800362853bc003471456400180b86bc0066080875b008688801804c458004ab830540022080152501d7f0806212d52c001208019b10038c8800a080c03b00072c806e080016f00bf38800c4799600058080293f0005d0806008017c92075d08024115d28002082e05800480957c8004208001fd00a03c805808064150112bc80a24246e000901f87800042080051500567c808c035fd4011219be400014081306d0038088094080013d0406b080441a4898002205b61400ea080894d0037b080e60ce524000c08002a509e2dc8046080174117b92080903c504000e408a61a1000048821c080178d077f40801e1a35d40062080011500fdc08036,
  0x683bec002408099490005948036080375d00978080140800071045398805a251a940262080055d08006cd0055210054080006d03d398805c0859053000080805a1110ec000a110628004a089b24f00002c8034991f7400c8080801d008ffc807608002dd00eac0806608029a100189c8026021008000a099872700000c8074d5515c001c291cb4005604a648002e0807ebb00041480260801ec71223e0801e080878500403480280b9afc01460804a45001fa881540800029080004906576100860270a40076081417d000708806e08002ab4ab58c806c088179900001c849808000c508000c70173fd010e08009550032688022080094d007f5c8002080003508d9a0804e61b46400ac080011b1ba044801e080e07b0002d0801e7de2cc001408008cb0084bc800408030d1039aec80500802f4d05442480460802be7005628800606bdb4000c092d54001201b7b00048bc1300002048994000060800b150094848040,
  0x8024c500da9480089f90f40010cd3b0c0018080d94500240c80920899a800b408000a703c7c080280806221001d7080d809e9400096080a231001a948068080026b032a1c8006a0a878006408083b9006cf080260714c400120a52800004080004908000670c5ce9005007a3d8000408008c317b7d0801e100002b20a5f480e60365c8038e260ba401ce71511000aa0800c2f0090ec8064087c4dd00012c802c01b5ec0028080071f0041ac810a080008b1bd8e881603582a8002aa139c4001a0adb10001653724c00241455e4003255623800040800af1005f708008080038f012200801605486400d43d1294000a0800ce52a3a08808a08314510000fc806e28b86801660800a7f313fbc808608001f3007bd0801282c4e4004e616ed0001208073850143b480780822e7d00007480040800c91010a1c803e08005ad7e24b88394080025903db30804e,
  0x213758002408033a3003b30804e023524000cbd10cc003c5ccbe4003a0ddd3000240801e4f00d2d8800c4634d0003c080151f00b478808cb2b10001ce0801ee30a79fc808201d16000aa3d12f4004c01d73c01260801945003e88826048b5e801800800d031610f88004080036d9db1e0801a0803481023684801e080018d0800259089d7100040800bdd0031c880020800955120494805808b17c7000024800608020c30217088018080006d056b98800c08006fb012660806608012470082ec80a808114610001a4806e08004a31e9e9880224a001c001803bd24007208041150010508042080164500b1b4803208527ed0000e880166932dc014c08035e70097e4801e080585501f228837808003ad0a0988837e08782c300010c804e0889357000020800a26598c00240800b11027f848014084274b00007c804c05ee5400440812e69002af4805808001a3009f24806c080051501bb04801e08018d70055988006,
  0x13d1f4003c08003df2fa6dc803412867c026a080bac1004020836e4f50ec004608000fb5fc23880122994cc002c100b040034afa5d4004a0800cbb07480080460b91b4002403c5ac00426f079800684948d80012080011b0800137023115005a07f100012a0800cb9016e5480200c1a5db0000048012a9cb5800ae021cec003c12844c005e0804fdb009828800e080011908003b901672d006402eefc00021fee500036049c54000c065cd4001808390050002ec8040092518f00002480b40809f7300122481320800287292950808a0846cf900005482b8080069d0033b483b0080006d04a80c8096080f5db000d40803c080564d01f358800a08ccd0f000024802a08000a3055860801e0800fbb0090b4801a05eab0005208001a53cf66c80200800137080033500ed75005413a41400421df620001008025970b1e4080081c95b0002408018b3010178808a125e34007e,
  0x830e27000594803e7e94d800340821cfd00117080660804f7500537c80a40820c7d0003a4802a08009770d13a88036080032b0f33ac8186ace83001b60807e47000ebc804e0802f05071d68800a038a54009008023030596948026253868001c6a5f90002a140ea4009808157e50000a4846e08023c501c330809676761400102005d40056027218001e0b1724008228ac5800480775c80030080003d075288806c08006ad036630802a3c846c003608004810062108032081258d00013c800a08008bd0922c8801eb0fd0c002c08004e100bda4800a080156501de50807a12514c002202e3f8005a080463d04e29480ba13b69000f0394770003c080043f004a8881400a1338009426a4b0000c19552800320800119080023900e3bd0028080517900495c800c076f74001e080860f0001b08008080d06f000140804e0809103011bcc80fa0800067055fb0800e,
  0x88c0ec002604ecc800280806ccb000ca8800e034eec00608b5b1400ac0968dc0008080018508003df03cab505142b64340078060b94005008007c95cbc3c8016080019901902080080886b2100005080cc08001eb32edc880640a69b0013a0802e97004904815a0668580018026568001a17f6d4004c03384c00900802d65002dcc803802e234001270d82800640800a13048270802c0800089058558803c030440004807673000180801fb5007b808040044a0000a2080269f00153c81e82101b4007001fefc005008008270022dc800603f160007001de8000e6080e81b0005a48064235ee400b42cf19c0012080610900906081629442bc036c08006074e4d64800203af40004cce00880014650c0000240885c8001871582800160800191080049300ba5500321a2fe800768ee9cc003c,
  0x8030710020dc8254080127102688480460800cb90abcd88002080dd35000334807002834400ce080121d35223880041f773000260800313d7f3fc808a08000670b5a50804c08107cb004158807408004b10b167080220826ec70008648024081027900326480720800821009480800e08001d378047c809c25edfc005a081d873001468801208020e701daac803a3b952000204682e0000c19e6880226db7254047c038f9c001cbb1124004e5f2d700068081209b00016081b40803cdf011e388006080011508001850ccfb5001a0292e8005808699c10001f8800c0800b9946aaf080ae081707700009c80083ec554006a0b8050003e7998d4000c5a16c400120804e79005cf8801e2fddfc00460469b0003c0800a930149888008995de8002a0800d1f0031c4802208079690012308038080026b01e460803008000a3051f80806008007cf01c3c0802490cf68005a0800871022dbc8070,
  0x4d69140016802a28002601d8640046906e70001a0801b4f0ec45c803001a0b4015c1900b401b00a66f40136081458d0039d8801208004bdcff42c810e08013bb00d368801e02646c000208007c90163e8801010fbd8000c151f8000500807507000320801c0800be10105a8800209f216d000014805a080b1e5000550802808004c7120a2082c408000e33bb8d8807408009430463f0809002be7001b40801511299e9880bc08002b30152f080484c53a00022560094001a081165f0003c8805e0802cad005f7c8066587fa0005a08005ab026d5480260800d3d0f2860802a08003b90c637c80b407f01c001e2e6f5800280f68880062130124001e080029508002ef0118e900160801d9f00396c80140800b7b16d26c802203564000ba09e0ac003c080074b040614800804bcdc000c03122c0054172d9c012a0813f49000db0847001e6700022,
  0x806a4b0002ac809e04db10004c08032630004c88002c8e3940030c32c8c001807af3c002808004c700a70480b4a28e14003808004a906c3dc807c9ec37c003c080092b02ca54805008036bb00b95c8006771800009675d45c00283da90400aa53537002dcbefa78001e0afce400400800e4b0072fc809e081080006a28965c000ec03b3000420800c11014614803c087a7070000448010080930100fe94806e08022310054b88046428e140030d4946c0026100002b43e2208162c029cc004e080024102420081b46ff7c80032090c4c00522584b000d2069e4c00360803bd1001c80804a5e5a1c009a080001308003d70cef5902760800dc9032de4811005020400124eabc8003a01c494005c083e2c7000274803ab19c48000c035a90000c08ce21500001880f805639800340af9200086,
  0x552de0005a080a2d100386480780807c1b00e604800e0356e0000605d43c005e25eeb8001e0800515002fdc807808032f904dd54804e8d1710002a0800683219eac807e080050b090000800c080058f00b748804e041f1c00380803b530004fc80763d83f0002a02685c0030081127f000f84801e08001192a0f00802a080183b00483c801e0d72b0006c080f7d30017b880323d4b1c004c08005bf1088dc805ac7a2f8012635c664002008027d1023c3c8024080082700445c805415e8dc00ee30dad00038080091d0079a0802a7a1d04000a0823597000078800e17107c0010080031304601480842433cc004402132c00520a849800420800c07052b9c816e44de5804ca1ef884000a472d40001e08002a100e31c80440807faf000e14800a27ed4800140805975011a40800608253f70003a4806c08070c300029c80ac08001150399e4812c,
  0x2800c00580804ec100d20c81ac04162c020a085884900029080340b1b8800a408003f5080058f004be100540800af1024c28802a2448c4001008001e700812480840804dd70003548042b5cc980092080f11b0016fc8046240fa8001208074e10023348012080018516a940803c08501a7000078801431cae00022082c4350004d4800ecf41c0004604cd04001e0800a8102ad68806e07258c01ec08005cf01e33481f6028f68001e0809bb700c474802a08000e302e8a8801e080121f008e74806c0dc7dc000c08008290064bc808a0864c9f00010880921c984c036662e318001608000a3063f9c800c7ed9140032080006b82d6508012081cf5d000bcc802a2c3098001e036d040052080002b080078b0545290012080349707457480800808a19001c0c802a08975110000208034b6ad38009008001c1024198802c02384000700800101341d60800e050b4c02f454fc14005e,
  0xa0e100118080332503c5a08044507e3801e42cf43000920a7cfc0054080056570267c80341d0acc000e0803a1f00dd0080a01dbd400018080011b11fd908056620ca40046080148d0bdf4880f20800823426db480900835ff500014c803a068b20009c0802eb1001458800614999400440805135024ee4801608013430c80e8801e080065b0ce154809208000e308000ef04f769022ead2c4c04060805cd10068a0803c095118002006ed980004087ba0007808000b3092b508006081254b0002948002080060d015aa0801e0802c4100158c800c02d5d4007e38f1d00036080069d149624801008004270d9b84801201e660003c051438003c08001c909f2d0801808020c5003b40800808002574a17d080a0079770005c0804d65001688800c04a120007602262c002602541800b8080178d022e18801e0b432400e008059db016b648354080a07500139c8054,
  0x3e5bc00ea08000710ae8408026037ccc002810000170800043750cb500260805a9500e30880400c0b58008002d818004e026cb4005809ccb8900000c80060800355019200800803f8f000241359680006026a74006c08002d7007214800608013c3002608808490727000760800cf100662480020807a7d00d0c081120806ffd0002f4801a08195010001b8805208005c90281ac80561383e800f60947cc016c08009eb042ccc83380f20d40028080049d04df64806e08044a101947880640867685000030804808012790010208026024d340042080119b01705080160800dc700128480480801bd70046d480300350ac000e8f7ad8012604f61c00600220540180080098900236c80b80801a3500813c80440d4e540004080033703c1748012a1c1480012080cb170004ec80846f68340066080c7cf002d90805410ae080002d18f94001610000ad1b76f88044,
  0x80085d005a24801e08076030027c0801808c7235000090802a0800f1701bb34802608019510042508010080063d092190808007af90001c35c5c8001e8d6abc001408001850b6abc803c0e365c007208000650bea9887da01b6a401c808009490067fc801e08002d7006518801c0800a6700876080a20a80fc0012080080506868880020801c81007bd4800a08007db0088e0802a08006b9030384801a088b8bb0000388046080096b00323480020841ecd0000c8800405b80000062d1af40030080166d00444c803608097a5006fd880440800a3905dca0800c0500f8002808039bb0027188030080959b0026e8807208abb0b000024808a0fb0a0004e08007e100cb34807208043c70037e0803c0982a25000018801e0800e6b022044803208003c70788c8803a01ec84006e0abe425000008802e083168d0001448032138d580040080105104f75880de149a54001a06e438009a249edc037e0432780282,
  0x800167018450802072b93000e208000df01be7c87020800293d673e880180800cbb028a88801e080226700a3a4807e01ec00006208077210005e4807e080015b3211c0808208001d308002a500a0a5000c080357b0004ec8012957300000208024c5006be4802a0bb7080024b4d5a0004802ea90000c08058bd0215f88042080878f0027bc806608014d534c2b8800a5648ac004a29adc00036080300d00331c803c08018c10050e480be81b220005c049b38004e080050300cc7c800427d6bc003208002dd1db420802a6733e4000404203c002c1ce784067c080972b0003248038080a88f0001ac803c08011f5025d2c80360800d85005ea0806a051a8c0096080501d00e5208038080152504dc3080105f1f900054080f60b0003a8807208024d7001ee4803e035e580040080963d00019880440802a9d00110080f008c995900002080121c2b540004080078d033894802c0825c810007b48010,
  0xa0549b000008801638a66c001208004d502e398804201e4440062058540002e0800f4703041480ec239adc005862e614001a3b05b80034aadfc0003021dce0000c080079dcec1d88090081a53f000948805a77e19400380800e6b005b04805804146c00ba06bbe00308080b2bd0030708460089b44d0000f0803c08016f703ce888014080018d18209080ac07b9d80002099e0c00b8b910fc000e0800ae700225880840806703004a808054080017f012238800403b85000201a89100010080061101bb708032b0e9c400460800469016080801e0f59c4000e08020e70027c8809091b8c8002408096e5000ac08004549648007202fcac0002b03110002212c7ec00860ba080001c28624800180800cf75ca6d8803c392d600050080015d03b800807638f5d4003e0811f330006288022081284d000b948072,
  0x8ab4b5000084800808001b109c784802208006fb306900804a08002ab1727b480180801cf91c553c8024080038f29e00480780802f05004a0c8036080052f0e3948808e08317c50000fc8026080159b070f1081200800067080008b28e831005208011a1000d2c82ee3bff7003086e4da0003408017b9004f388032080079f00489480a2020d70002e096fe4000c08002830a143c800201a308007008176270005b88092217604003c08003ad4eea1c805208013df0acba880983ecc4800100396480080080041b0081b8807c0802cb7067bf08038088300005a464ddc00a60800665080099b00270100381c9d5005580e782000100800b470063c0807e080e4f5001be4808c0800e57562b4c8072080017b08004690339e9000a08002a52380748036080637101b94880180801a110354188020080122919ac1880300eaf28000c9a7b60006c08026dd077668800a040ecc000608008db00d788806615299400500807f1900256c8012,
  0x806ca101eeac804e080444501ec30802cbb407800360200a4001824f2cc00660808ce9010990803c0800679002df8805a1c047400a00802fb308c304802c1bce6c0088042d5c00e608002ef00e110834c3ad32800f006fe8800a24f446c00c00803e8701f0bc80c071db7c00e0080cc0d000d7c817e0797e80002044abc002401c3ac0064080089b013e9c801804d85c007a0800b6f003f80806cb82958001208000b3030304802208000b505ebc0803cbcbc98004a0b74dc000a0833d03000060807208009254eb63480980342d4008a0811827002338808241e19400920800cf703a21080ba0801f010188fc82d4080021d0800463010675009c021aa4008601a89002aa042414002a039138001e0801b9118c444804e0478b0003cc5c4480066322df4007e080015b08001d302a811003e08000710800083b501bd00163e5338005a,
  0x3543800180800ffb001c88804801fd08002e080326f03f26485d20805df10057f880300800815001f28800a080149900abfc800e0b06895000008805208018a7029a0c803c0803c6b0158dc801a080148d01c778801608c5621000084806208034910015688012831acc00240803cf70047b4801808027770ba68c802808cc3400b40800355080063d007b3d0002471760001201bacc00cc08000530800095a1344d00640803f3b0242dc80de083a03300006080062b1e5c000c09c89400022b84880090084d089000368808208540400f2080028d276f5082201d469001702a35300208080119b0261c080600800481019f80806e032084000c08258c00a0080025f006a2c80bc2c28bc0042bfb7f000240800e871111888046080017f013614800e2f24e000300800f4301480080300800f075d61a0810c034c98001a0f7a5c00041febac004802e374001e080006dd12680802a,
  0x688c44004409d15400520806b9f000db0802c08015cd05aa18834e30fa6401000822895000c6c805002946400280320dc005408000df02787c807e309558006e085b4b10001f48072454508007c1a84d0012e080172311e784801802a514000608004190336f880760c162c000608005510082e080380803095023a50805e0492e400440873d150000f48010080765500c57c802408002bd19b534810e04e94800260800cfb011624801e0800aed003b2080a808007d3011cb080461a1abc00780a3c8c003c08001011b90548438080004f0d61648098080189d003fc4802a071b58001c1000125082830804808001610800167128521004a264a5400605ff95401440808717014c1480061120b800ee080d16900249c805c0803191005b8480d046083c004208163d9000fc0803c08009fd13f158800663dbb400a87db1640012698d18002c08377b90003b08054,
  0x8024670c0cec806c29b8c4006a725a7800181c73b8001808018e502c5c880328d42140024081eff1000a7c81c208004932ae18882822000011164d748172080388f0311a082300805ed9000640800a2cf1b4002c05744c001c0801877000dbc808a0a1ce800480807c1900082880120800527066f6c800808007db003b2c80a0222744005498336400b602a3b000060e95fc002a85b890000c0b2ee80040027f4800541000175187470807e080071300260480a42595d40102086933d0000c880dc0818af70000f082000803c1705ce70800a081400b003bdc8060604434000608008db006b70807408140e9000118822e1fcf1c00d202e4d80064080110b02ba40803603f6fc000c080dd9b003cfc80540802dc700141c8002080059301ecd0804616892400120424e0004aa08c5c0052192fd800d808240a1000528800e0abb7400a0,
  0x805e85000fcc8072a180e000a408030c70019e88672084a695000214803001edfc004e080abbb000188800a0823a590007ec8006080160f01b7c8801801b438005a080009508001331c149d000208004bd3e567080be080013703ea6c80d2c3285000ae080b40b000e7c80086430c4002801dbd4000c08032630025a48072285a38001403181000100800bf515c210801469f5f8003a08330250000fc801e08000df0938b8801e0848f4001a0ab578007c071c700026083972b00017c80f4456cfc0086057e3001f0080007f06b1908362176074019c080004903b37c800c0800bcf030a14800808017ff003254806a07efa80084080189d08c55080328c3944006c0803853000b5c8018af160c00a00801c33004c4480ec03590c001608000ad3413408066b78dcc0002080a283001190802808000ef93df20800608009ef0094d480e6080bd6b0005c881a8080582b000b58801a,
  0x1bcf6000180805fbd01ab508092080031d0221b4805e080472902a93082f605c7a4009c0815b2900011c823e0808405000c9080ce080153703139c802803c3e4003208913d3000020802208002776c8d54816a8dd118000a0802cff01b5048036700ae80042080485b031134801408031a9009a0480189fda5c0016051900013e080b1e5000324801a080080500e2d0800a2491bc00140800e1d0031b4800a01aa000060160bc0000c042a0800085614180012082302900061c802a080015b08002a50344e10066d8ada40042099d05900001086f63983840126a5c938011466dcd0000a080163900111c804e080008b112a40802c080e7cd005d0880461f4e8c00240809e2d0052a4803206c8500052147ef4000c0800dfd16c9bc80020801aa7018eb0800a080549d004944808608ef4fb000010802a0800aed2a673c800401dd24003c02765400140801faf053b6c8028,
  0xc8a1800200800551003878800608cbc27000014801e080030507b980805a0c010c00763d30e000980805cf902afd0808208003fb08cfdc801e87e970000e080016f080026b00e6d50094756c240020080167503dd84800a08047800260336040006087444d000080804c49633800380800239033ec8802207e774000e08004d5020038816c040440039eda912c031608d877b000018803e084cf57000064800a6e07a8000e0803a6700155c804012eebc0048083d62700003c80360815b2300015080ba080003d040d1c801e336300003023d9600020b892a0003608019490041bc803008000e505a0d48012080122b00695080640859f800023a1f4400283d4544004e0ee9f800180803497005838803c0471900032086b4d70000c480180808d8500023c808e0f9060001e080e8e1000b7c800c36921c0012a048f800660377ac013e,
  0xa5a8a000fa0807d8d00260483620800dff004ce88004080232709426080126b5f4400320803a130492c88048080161b033aa880646a6ec000aa258a0c003a08001bb01d17881687775b800720800d2b01a4cc801465bad4019018b19c016e0800167019aa080260804e3d00f5d48018335c74002408eb8c002428e464000a209280003201adac007c01aa0c007a07ab70020a8f4844017a5fc378007808003c70340a880c0d53c880016261c24002c08002c5005aec801e1521f8000a0811933000c24801808013af015fb480386a94b400100800b1167e1bc803c0243fc0042037488000c08158050009f080c6081090300111c803e08007e1005be8808e080d661002fac80680800be9049acc80460800f2900c4b080de08027ef00092485c66cd3a8001e099c7400d6080246702352080060801f9700096c807872fcfc00ae,
  0x8004ff0dc450848408001c108003cb00da59000608000e509144c802a0805a1f003018802408000350439208074317818004c3622200084076a28008a0804fa90213cc8014064e74001673fef000489ceee0001463126801a40801d35004b10802204f734002c080d081004324804c06c414000208001af140de88034080011508001f701299100da03c26c001208045e30013e88022096aee100002480780ae75c005aacc6b000240c5a78007a08003df080045500b05500a2080062f7459108156080149900a3c4804208ec6002d408001b1030a6880240b95500008029f60002408002810a410880280806983003648800807f408004c037da0000e0800c310278d480340808329001c2c8012132d980012080011b0ae9fc808a0801d23010980804808087a90013b0803004ca70001808184c9000360802a85a97c0032085e1090001d8803a0800fef002244806201b1700048,
  0x8001c900c0fc803803b734002408018b9133d3c801c05c7e4003e08310c30005c8806c0a3a1a30000108040080036d67f0508048908e2000860234bc00cc087be63000034869608005bf0041b080100801c450a73108012080064129448c801a080b0e900026880340814d850002d0803c0800047d5bad8800c08002871374608048080007f08007c302d091001a0b705c005a822148005a028ec4000408002811d513480ea53bd88002a080007104428c80508c48e400287ae914002a08017e10e58008044080205f000d48800c080234507a1e080a83decd000340815c8f000108800606909c000c08011633a9b84808a08147c7002550800c08000c5080013d024799001208010210055a4803c246a140024080038f00e964801a86c2c000040d774800180b0e98008402ee00000c0ee6c8006c080044f00447080261e87940052574c20000e08019450028f4804c0800b23001cd4818e,
  0x448b280186080044531bfbc800a0813d2f000978800201a73400705e8ffc006e0800373006e188094080023300b9a08036080009d08000f10935050072082694d0008d0805c088b0801ba09a104019208040f7002dc080381013f000040800c0b004fc8810201abec00085d75dc006c0806c6500b21c816008000e3179b5c80020837601000688801647ce8c001401e2540060021bec01307cc74c0092080133700848080762c891400f208001cf421210806c085032100005880ae1a45e40010080a3e1000324800e0803fad006440805270e54c003608bb619000030802c022b0800420800aa90e1404820a08006bb0035c081ea05de94000c080065300540c808a0882c0012631e1a400066d70b8006c0806ff1000510800c08005270c0fa8802c08000a708005b30186e1001e0800ddb00191c81020801993001ee0810e24fd94000a0805db900afb080667978bc0018,
  0x8004cf666ea0803203fb84016c0815fd300026480720800137025a408030153420002a082d64002a0800335279618802408181f90000f08026055004000c0fa3ac001e080051b00a0f0806c080124144ad48800608029e300ea8c806a607ae8003ca7d1e0000207e28c006c0804c0701930c805e8648e8000e07ac6c001808000c508002a501731500240800c0b050a4c8060081dfa500023c803c080429d0041cc8010080127138895c83861580f000ba5ff8cc008e08005bf002d00819e082f93300006c8038a88c84001e08017770973d880be01e654005a080016701d8088012080a111002334801e080028301e5b8801434e56000723bba4400840800257658ef480ae080163d0ba4a8807e080b69f00229481140802291000eec80d6080413b000b5880560800c89006cac808a2822c80022a4283c00421cf2c0001e0853663000054805a08de70013a0809c9d00050c80ba,
  0x1c37c001c034104000601ca28000601f194003e1e7420006a186fcc00060800241c43bc080800800a1f0037c0801c08000e902320880029afda400100200c4002449e14400f8080024b01109c829a08060110010d8827c4e6a00004c01b558003e03167c00164f7c40003c0b8ba80008089218003c0800d1f001340802805b710001e08008530023c480300807bfd00245480120804997003150800601a58c004208001bb00c8a08030258540002c4859a800a20800305c820ac8006224f98000c08000c101fc008034081f2350000a880360a567f300000c808c0801a6b001ec4805208001753c9ab0805a08b4c0700003c80122fbcf800540800ae5003030801a0bcbe4000a100002b080002f702b894054080032b09990080260a0fa250000148022034590002608000e3074b9c8058080673100a53c8462080ed1f001bf0805a08001f300a47c81ce,
  0x83e8c700003c80121238e80024061c80006c0804fb70009a883c608007d30ce334804a08002390f15988064425ac000de080f2b90002f4801a0800b9b0426d0802a69a2f40030027cf4001e89cf6000780800cb901fdb0809031d950000a177e340018822564005a10ba68007411e85000e4ad5c88010ca34c100020045850004e0803be100175c805a501680000c034d08002e080124710ef9c8036025c200044080f03500011880220819c2d001b548032080065b00539082d0080294700db50806a08002e732fb2c8098148fdc026a05633801620800a67046574800a12876000060803d2d008fac802008105f100014c801008001c100ae0c8060080259f0044f480260817a8b000448800a08003f1d91d848020090fa4005802469c005a0803299000ab080120800b51010be4803c0801ad5008c6480fc7a2e240084060aec0074,
  0xfdea40034399e4c001e080009d081090801e42ff24001807dc040036080644300e748806c029f40009e3cc07401bc08065a1002f74808a0818fd70004d8805208004d500b214801a46ba60000a09c351f00000c801e0800e2f001a7080142c46980016085292500003c808a08afd80002087636f00006480a0220f740212080068547db0082dc0cc668014a1f24ac009c080468d00bac4807c08065110041f48002081ef3d000080800403eec800240803923003db0801e1166dc0054081794b00015c800c0650040066080f1750003a881a0080013708acf8804609825c00386a24cc000a06133800cc0800397008280807a080904f008a5c8034080345500171c80080f503c00a04168ec01bc053b8c00d8080d12d005f648030047c6400140c03efd000004801808e7d8b00004c802a16d120010073c260000808082b50002b08052,
  0x800355c4e2a0801a2b7d7c004c08010a300a1ac807220af90019e0800e570d1f048066072d3800f8103a48000678085400060808df7000ca080120803e57000bd480a608010870ccff0807e08001392cd4d4818c856d1c02ca080148d00c168801e08017e1007b6c803208005290c2978808a080970d000c1480a86b8eec000c25409c00164f278000080803a6d001f708030362b30000a0850f030001a48098081634002a55af380036089f48d00003480700801f1b02351480080800829001ce48028080147503500480aa080017b0800347016bb900421b596c001806dfdc00d20809acf00392080a20800823001edc8072080015d00ad18813c080198102aa80806e107714004641d6d80012614394000e415a18002808007090075788002080848b003404804e3ee3e80106080cd5b000684809e151be003a208002870321c480820800dcd030918808a08004bd0639848098,
  0x80ebed00120c80680810327001ffc800a0800043092d00802408008efd72968802a10000534c65cc80240800a85005fac8002080003d08001f30e2479000a04a9340080081c1710007f4809c0800b234997b480f608005ab147da08028080007102a7b08084027d9802300803173011cc8807008016d3008e3880560fca6c05280320b4004608021850099c0804e080006d3ce2d4800e0b8bb8000c032c900036534cbc00040820cff0007d4801e0801381032c408006080406701b4d4801e5fccb8000c0802ff9007da0803c2ae298002a08005ad01a22c80440b1f94005e628890005408017230276488014080004f04b700802e03848401041000013980a4c8072116948010808062dd00050880ac21b37000a40800371380ea88220241098001a01d884001693721800181da9780036038424004a242c68001013216800860fa7cc00160800851001b608120,
  0x97ffcc005208000df02179882d217a644005425256c011808011ab04208480b00800abd006b148082080026902431880420a599c009e08012230686d8829a0815fa10027bc80820908949000030802408022390232f8801808003470151388006080102118a344800e0634f00006081f5cd0003ac802a2c84f0003468f0e80062082ca6d000bec80100800be9049adc8020080044503d6e4801c0801ec700b454800c1dcd9c00fc08071ad00327c80140cb6e8f00000480300800397116a5c802a9c54e0002e08059bd0013a480540808a3500d52480f2081a797000608834e240d4c000a08254b10000788516080aea70001bc80140bb5cf700000480300805c4d00f2bc801c01dff4001e0801727001020801408016b500b73880360f53440016080d3930029a080088548d00034020718000e083981100040c805406427401020805afd0280a08016084217f000054802008039bf036fbc8024080ce21003fd48064,
  0xb7f9c00500832c650004dc802208036af006c90800c41ef680060080003508003e504f039010201d51400b6080013900f66880b2080039700804c80380802ddf002cbc8036cef8a8003c080782b000bb080240a4b51300000880061824dc00040804c67008094801a080705100820080461d174400d241f190008c0800fd9017c78804088b6a8001e0808c27005c348036179d9000ec0802a9d000878801c478680032c0805ad30007e88102031274001c080001f78a35c8012058428005c02b9d0004608009d91a4834803c08001f701eb04806c080048104d8a4801a0800f4d00580080f40801951055ff8809608012b902dffc800c59b17c0020bba55400d013cbe400260800ffb035d2880408e111800300810639003c78804e5e3bb4007e827d90000e6e39b4005a08024b503d520801008031c701fec0804ec902640060022fa400f09a17b4005c,
  0x80007f109290802c7cacd8001e0804fff0013cc80540801b2f01aaac803c08026350b2b94801e081282d0002e0800a0805639006d148044080549d00a6cc805e080025101654880300800b2d00490880120800841004d94803237262000183e5bd0000624357400040800b5d0a04dc80145f9b6c001e1c4408001c7509c0003e0b8abe30000048024177884009a081abcf001c3882f40547e0006c0802f8100fe58800e0800c77009cc4801208211e1000118801e08001f3009efc803c080022d0e33b4815408021130ed86482160cd44000e60806a37000cf4801e0801c99000a88800a0e4204001a081b7610002308012080290301bbb4800c08d87df0000148070080037740ad0c805609266800c001a518003a80331c000c35f1240012084aefd00010880862de7340076080007108002f501f6810350102ee000780952a79000010801608005bf00882c801e161688000208006fd020a348088,
  0x30fc2c000675af78004208008ef02fe54803c08013f909d364807808053410002bc806412e1fc004401fdcc0042080116f000e78806c74d710003c0809eb30035d8800610088c00109119f400a830e34c000208102130005688054080079d0129508028083f9730000608038081e9170002f0803608011a13549bc862e0f72d8005408033f1000480801808007db239bb080568ade7c002e37084800021cf684001208000ad014d20801602bd4c003208058a9000e308024080048100459880182e16a8002401c8b0002205277c0002022fa80076c80bbc00480805a17009a5c8006080000b1ef000803e0800e1d686f5c802a6774d0003c01e1780006363f9400520800b03891b288024124140003e0800f0700d78c8052d01ee00032bb9d0c013638c670015c080184d000d9881fea592f402b21d02680234,
  0x2339ac00300833cd70000b4805c0c04c21000004803a080078d0d87208032080017b540de48066080a6030050b0800a0801319002d9c806608000f103393080bc082550b0002988012080006508000e9025c4d000c08178c900089c80780801d870030bc813808e75c05fa2b79c800a808000bf01955880280447d800140804a45027800801008006ad010b608036080700f000a74804208002090d01d080140a38f3f000008802a080013700bd74808208001bb013dd08014080249b00921880160862ff900008480ce066e800018080a529000e5080460800ae7006684804e227ce8004e0800f2500bcf4800c019c44000c080011509921c808c0f45d4010ec10c1800c4080033d00a1a080fc080a3e50007f880e608001e70150a4820208018df10531882d0a87f98009c080008b12de0080800825d93000100801608017f5040bb48026526588009a0825da7000084803044622c004408013c3284d6480100802d1d0152c4800e0800a31abb290801e,
  0x24bc400140526c4001008000f1080013d0392ad002c251fec0022933630003008877000e408006bb038208807e080043f00516c82fc08023b10013f4812c56740c045027598c000a08009053b5ba8801208001995bd7cc800208004810411a0801208062650046dc802801a70c007a08001cf71159880a8084407b00011880120439fc009a1fe810000808003a11032408012080477100b35c802e0c03c0003012dce00048080018d0800503009c3100420806949002724803008035bd006e1c809016587c00440801df5039184805a1d71300478afec6000b408002cf7a5ed88026080037705fb9480281f341c004e08024cb0fd2008170080a26b000da08004080684b00964881e2bdc6a4002821792c00620800bcb00a940800618e224004004791c00480800cf100a344809e08000a3080011b035c09004801fe0800120464fc001009dfd8300000c800208032e90011308052,
  0x1bbc94001411615c001208051df0035c080640806ffd000528804808000e3010e18810a637c9400063a853800d80efd5800160509f40012073668000c6e1750002009a7fcd00001080461704b4002408023330006cc80441910e4002408084470131848148080072701989c82b4031fb4008a080065304cac08034081ba87001f98811c0a01200160080007103dfe08066080119b26265c80380803afd01298c800cd828cc00460800067036d80808008001370a04808040080006108000890f6c0100120803f5f000e4c803208089d1000208803c0800ffd0983008012b810bc000a245688002408010bb3bce808090082ce630002a080fc0801279002aa8806808001b73a958884560801e1704e0dc81960800c2502e2c080d408040db00dca8804c029880000e062eb40046ce9cb800080801ca30a7788801208001a300b04480640837e170002ac80a42f941c0076024e28008a,
  0x80335b00994c802801c4c4000c08003f1027c3c8014454de400421f3bc8001c19b3c00018084495f0001b08012080006704cf2c800c0eb7dc00122447d00026024244000a089895700003080380800bf50031a08012c471dc005804c20c006e4687f000480802a83000d608084274f5801b60398d4015a0806cc70033a880420800ffd00138c82d85ba78c02560cb0e800208d26680006080ad5f00138480060802a890005c0807c0292f800020800f530be7e480540efd2c004008005cb00264c800c43efcc0018350ea4001a08009f7010360805e080092b006954807224e40000660801a6914634c80a4080fdb700109c810c5b1e7401fa0b43e000e810fef000c623a8f4001e08012df0919f88054080017f026b20801a081919b000d9c819e0805683004bd08210c2fab0009a0ab7b9100000c80900202a40018,
  0x80025f015ab8805208036f70014f4804879eb94008a08003b3572a30801227d5e40044c7ea6c00720f9700003c8970b800120393140022b7daa0004208029e303b5748020081d5d500010c8010412bcc0050044f44003402ec5c00a433a8f4000a672fa8002408001610de99080180800c07036660832a0802615000d448180080325d016af483da792dd8003c01ef20002e63f45c0018081a82b000dec80300800aed0026c4809215a190008808039bb0039c0801808006470ce2b0803e08088cf0021d480460800a8104666880080801b910084b880042c9970001a080109100d05480060840f910000d080180ed200000c080187f00561880360b3a14013e8f6f0000340800281005fe88008069998004e16673c008a582b080174080045d004ab08022818b2c008a26cb0801e80804eaf000a288490039078000e,
  0x8001d30bc28c80026d2268000a08056f300123c805c060e5400764a0580001408065ad00384880344da870001e0803581000864802408000b52cd86480321e28280096081ca6900008c800c0801d99017284801c08008279e0d548032249668000a080051b0202ec806e02406800a808006ad007e38816220e534042008003d701a3a4806401a90400020800db7003c28800a9076bc002c01fb14003a080006b0340c880060800f2900c9fc800c9c104400a42b6084002206d368002a240c0c003208c6900046080008308001af01c9bd00144ef0d4002a0ce0a800420e65f400a608001397cbc78803c17748000863030d4046c04644c031408029ab000f34800c0800305014d5c80280805761001644805c056a5c004e08115eb00075880040704700012092767b00000c802408000d3208f5c8020497dd4004e0241180048,
  0x831ced000690801210896c007a072808008208010f1001284802a0800f0b03c120806e0951c9f00002c800a0801723053f1080ba08038d505e8cc80360800a67179eb08020a01990000a08096c10008dc80721edd8800b4080d18100873081ce0801db7000ec480300800db71e105c805408006070292bc8044080101f0012d4805a080044303b6f080842e13d8001e05caec0010080a7c900813c804a0bdfb800425b275400160800355d85ec8802607243c0010080085f037fec800e08006850195e0803c0805a170225f88130080ece7000b88818c27ad1000860858fe100002c8100687dbc000c58f7dc003c080531d00a9ec803c05060402ee08016a9006900826a41bb54001a0800259080048b00afa900123447ec006008018130047ec8096080136d06cc68800401d8e000020801b550027ac80183c368c0060080729b008f2480d07cbe7c00b04039ac013656c58000a2,
  0x973a800341b9bd0000e0800fb303ea3480760818abb000138814a04ca3401c20801a5111961083fe08009890542b48018039a9c00520b5fe000140803ca700a348808a080470501ffc4800c080031319213480040800f2504ff4480080882e17000074802a0801ad5005fe0801008000650958808020080008b0800095023441002481128800481176c800a0080576d01b918826a08407c50003b4804295f670008a0800617045b4c800220775800580800071080010707a80900300800851005988806613b9e400260800be90541f08076080019104a274803208006f70094408004047b3800e4080050b02c01080140801e4919bc988048080141b2fb88880428f92f4001e0800bb70017a88100080030100559883142842f0002a92788c00187d5d44001e09c9b001120812ef5001b84801e08001bb009ed08002080163d20fc8c8010404ebc005008073c10002bc809608052eb00064082b20800b23003b9c8046,
  0x803037001b208006080092300459480360824e0b00032880240813b2f00026080783775f0001801ec4000120800a813e9d4c807641d7b0000208002a10385cc801e080a0f100433080721ced340018023d7400060816cdf0001308040080003d080006d0ab871000e080d8d7006fac8010080026b011c94805608052c3020f98805e080565f00078c800608003b302802080380806db7000550803c080015b2f1a48807003c0480038073d38000408003350103e0805008001192dc8c0806665044c00420e8fd000ae0800e75109544807e02d89800c008012530040e882824949fc01f848d684005e080002f77821880140cc94000469b244c0056080240b01a04880ea04ba340034118ca40026058180003a0800b93227bbc802608001b19e1bc0802808042dd000c90801412e66800c48cd6c000422c649c00fc1d421c00d208004cd08d960806e080955f0080748006,
  0x80cd9f00060c801808026ad0518ac804a42980800160805bc900174c801a080247f000ed880286f619800300a4b08002a8cc88c002659a05800784c149800160328d4003c08035ef000a14803008048790049ec803e080df090002a8800c08537df000070802a0857a4b0000c48076080595d0009f0804e35c9c400125b38f0011a289434000836c19c003401bef40008081236500295c80d22dc6b000a208003cb3f4e048012138568006a2c2d64000834d11c0024081040900029c802a261628004e080074f009d2480160800f0d002760813a051754005e08007130055b080de08000fb04c98c81862cc748049e080121f00224480c608006fd0023a0802a2df9b400660800fd3031f80802c15c758000c3bdad00048192e80004c0804165046bd8801e0800427005724803e0800329005050801c45db180006029d540026,
  0x80370100bb948156080017b0bf668811e2a46a40078080035f0177fc8074045824011e2c82d8000c019ec0000c08008bd2e9a8880e6080187f024adc801c8f5164006c080e14f0001a4806208270a70004288004080069d0a260080440820a25000a28800a080ada1000c6c8002080d12d0033a0804c08006fb055cc8803e08f49400300810f5b00088c8040080068502be3c80143dea6c05f20813dbf0002a0805402fdd8001a08020ab00172c802408000d325bfac808a044768000c4369d0004608000132d3534801e080022d022218800c0800bcf052dd0803828c04000288aa350000c08022210460c8803e15092c00a605fd30011c08039a100ddf8800c0803c430221c08010080006d080044f03b6a1006207be9c00280803e4100066c800c08002d7008e4480180804997033f0c806208001b700e90080825bb4bc007a2ee95801ea33072c006808cf6b900003484e6080115f00d7388016,
  0x3c18c000540fd7e8005608012b50029bc802a0800fd3041668806c2af3400060a55a80002e080495502ba3480020ed0e00010080035900c60080241776a8003008001bb019608805a6a2414000c026904002c04b6d4000c08344cb0000dc80164a109000501d38d00010d79c70004a10ec5c005a08b3e9f0000b8801e080052f14f3a4801208004a30068d8808402ba80005a0800f1700fbd4806c0801a050f48bc81f8084e8cf00014c81ea081c5290002708062021a6c003a037fc80002055d2400ba080166f0a228081bc08007cd41337881b00803e33003f38801c02bb90003c83b758003e08d88c001c080276d000b1c80068dc2b800189a66f8001208018ad001824804e02a6180024080008907c5008092080cbd700265c80229f6918003c2912a000420801ab1171ccc80f808003a901213c81b482e12c0038,
  0x8028bb0b8f24801c024864001e0cf240001e832d9400564da29800400801345002d488014093b30003408001fd0ea94880b41d11e00012022a7c008601b6500058080019163c9008002083a6810005ec804c08000bf030684802c0800989003164804c02b53c006808df73500002c800605f1380010080015d16f5188092100001d92fe648070080e40b0011f4823a08016ed000c00821c36b8f802400801ad5003e88810e2a3e64000e030bf000660802359001574801e02a20800b40802db5058060807808012bf09d4b0801068e890000808025cf002680804808006d9165670800a080139d033a2c80023e2a48010c08007c3007bc080022b8754000c0800c310018dc80244c8a4c00dc08006ad65994c801208008ad0aea8080380800f0b0058f0810c255d98002a18776400e0069f7c02140803e63003c3c84bc34c1040030023dfc0012,
  0x801f7b07f7648024021ec4003c0aa07c00b40801b3b0654e483840838d3100009c80260800aa9173560803c6fc398004e0800c8300f8fc80040640ec0074080021d14c1ac82e608095b900081080c014a03000ba0800dd5013164801e27e160001208002f976c61480180ccd74003e35fe9000a60806b8700524480140d6754000c080069d02a284801e08002596d77f8801c0800ae500573080260c6c1b7000004804892a554002a0800b2900dba080580809d5b00dc508080b312b000c0202ab000b40804ab1003c28819247ddc4004608003fb13b2b88020060f980010043c38000e02d7c400100801ec101424480541de1f4005031843c02d0080205f07b724821a377ca0000c6832680054b4efa0005609f154004028c4dc005a080100300f6008048020670008008000e5b11670801608000a708000c101e21d00aa01c390001e,
  0x6c5c000400800a63af6440807808001eb080037700fbd1003c01f87800060800d870012fc801e2d0ff000142649b805083187c800180faea80024080bff3006ba0805032c1400034190578003c4394a00054bed5f800063d7214004e08004d5048930800231009c00160ee920007a08058c1001de4802e0800a990276f0807808005fb002760803c08009ad0043f8800201dc9c001608000bf8b8d98800e08001a308001bb0d3b0500520800095043698801e08004b1008b74800c080179b22ac94809c08011a10082ec804208007cf01750881700800c41169ef8803c2ef2b000060c5ffc00480804ecd006d9c8186028e38035a5e1594005e08053ab0005b8807e0675cc00a20833fa700007880b6085409500013c800c08011690f40fc809035c674001608226810003488012235b8400243bceec0024044a84003e080357d0029d88024080268f014cb0800a,
  0x800fd35d5d74803a38e00800fc2ddbf001d47abd88015008004cd0ec8f880660800f2501c67480fc0804b3b000e1c80500801a9300a28c801e0800e95002c18801651920400089b18fc00060803a4b01c8a08096080ffc70003a4803c0233cc002a12635800780800493c819c8803c080033d006e00811a2a6f8c017e08003fd003e1080300801f91013a70803c08d5d1b000018800c0800b89047a608008081dce1000790807e0bfd0c100000480068f6e58009607daa4009018890c01e63d7870012c0197d800400800e270089288092085504f00005c808808000b50376a48008080094f011654800a080031d03888080380fa4f0003c080aaab000248805405231000407d7150002408095b700dcf8803e08006f10034e48108080c6130005d48028080013302cf94805a08001cf00fa988006080556300585c8020081d49100020c803a088990b00007880180807361001458804a0802335014764802a,
  0x800b65002ebc80300801bd70096b4800e0800f951f2410801c795438000602c49c00e0080039701166c800c080275f000814802408021e90023b481621ea0a8008208007bb0028a480181de824003608f5e1900001880200816fa9000598805e0eb86c0002080021db9c788804608007cf0032dc812c0800029080003dba24e500440805c0500ea3483ba08042d3000c38800ad864ec0024080184000e601cf000100811be70022508014084ca5d00029880606d9468001c063090003801ac60002a29c264003a0f7c080048080194500b38880620800fd1002164834201bac000ba0812f970007dc800a3503e8001808000a3080017b056f290020684178000a080422f024c3c804e092fb75000018805008030d10018b8803a07fd64004e08010fd027978802a080c7f9000564808008002bd08005810061cd00820890ae100009080420a206cf00000c80300803d1b000a7480080c9b6c00660a4cf0002a,
  0x80080f099ac0802a08d432100001c802e0834d830001b0805414461800d40805e690003408004080425b00625880380803277064628810e0895eff00001c80101d6d84000c0613a4005a08082430108c08038053c3000ca080201100f8ac8116ccf07001d808009712ac06082d808107ef0008f0800a45b304004808079d9000474800c080118129891480260834bfd0001b88004080164f04da608036080264b00f0848042080337f04eb70807208001a30140f480380811a5500014c82a608010f1001150800c0808a5f0012b8801eb7da44005e08005c9009300803c080e095000af8803e01b01c0040080fb1b000a4480360802fdb006d20801808151450010b0800c0800dd50299b880e408003d1da08b0810a0800049080018d093b450064080061701044c802a0802ccb00c8a0808c51f92800180800821dc19f881200800151016c28819c080e3750004e083804787e000820800cfb0021fc80c6080187101c6508002087794006c08018d704745c8004,
  0x80003508000431277bd002a080ef1b000e008012d9d6a4002a021028000645ec74004c08004190d66448090080373f00ff84800c08000c508001250799150014187784002a080059914ebd0809c08352ab0000b8809a01b03c003e742f180072080163d000a348252b52640004808001330c5810801c414618006208000a703a7b4805a1df38000ca0801efd0042e4827c08018b901cf8c80ce080030500f9288076080353b001704816802e47c000c5893bc0042080002908000a3065401003c080033d065ec880025bef7c002a0801a0519ab308028023ee00006080074f0022ec80bc081fdc0006474290003602503c000c03c424000a2bd568003201c174000a08000fb787bc0808c0e0b2801ea409b24019a08017c9038c2083720804417003ab4805a29bce800120db66400224816e00008067fd0001c7285f8002a08059ff00d83c8062,
  0x3e75c00281eea6c00600801b4100a79480086913b400960800fd3319ae0808406dee80016080005305d93c802608002338bd4e0800a08019fd00515480080801003537cdc802a0197f800580802ff9000fa8805c08000c7014780805402cdc801aa08019b504f3948130080281b00d10481be1817f8005a4d966c02a0080bc5d000d24804208001850800251020591000a080424302b0ec80b008008e1034c34803a080326f0004c8803008000711ad94881102897980028994ba800120800053071994801421c9c400280917f4900003c8014151e2c003a08011ab079740805a02154c00140802a250030bc827ad1331000500801b370f8030800c080023b0e15a8806008020a106eed88066080154100397c80fa0800119080023901606900fc9f87c001b6080085900351c83120800641062d3080600802bbd044130800e080061f005d44803408019150684848012080a5110068e8801a1eaa540010d3d4fc0050,
  0x835bf7000168803628e954001a08003470f462880480b386b100000880dc080114706ff30806e6cd75400e8080349d00f2ac8276080189d002088846a0808e73000754803608400f300030880840846e3700005080dc046c080012b87e2c001a1d8f400040080033702034080140710a800340800b1b02bc50800e4ef43c00b80800f4f02b20c80662d8ef800140801e010214d0803c08373270007a8801e082cf9300017c80181cea3c001c080012500dfec806251f590000401999800500a5437b000008802e03f9e4005008026b3004844802a845348003a29f1e4002a02ae7000200214f0001e080fe7b00030480949e3d5401d4080f47f00201c876e04a5f800320749bc006641d848001c0800257454b00800c9ff55800380880365000118802a08003f51cbd54802e0801ebb1440788042083358d00005480260e96f8003c220e80002a,
  0x430498001e04bafc0072497518002402d56001540800dcd044cb880b00430e8046ebef4bc0060046664004208016e1009da88016941dcc006001af94003e080009d25f4908028c3690000120806ddb01919480844cc7dc002c04f9e4009a08004090d9ab88036080057765c2a4800608023e3001fb0802c1b3fe800529757ec0006125ef80062080f6df00154c805e08003f551e08880085750f800540800167019f30801008165b30011d0808c08000ad024b08818608002690786a48436080094d2713e082c6068da4009a6b5fe0003c0b4c18000c0800139027cf08068080ce650022c0802413c918002803baa8004a0330ec0018080228700229480340801c2b0009fc80360db570001e9cc4ec00420804bf100e4908008080059f0099408016080040700b5d48008080095f01720c806609b902f00000880048f5ef0000c,
  0x8011f5112e788078449cb801dc0800841a75d5081300803c1703411080380431c0011a080321507eb5c800c080682d0007048058022f14004e0806227014b688026266a6401ba08000bf08002a50b94d9003608045a301cd4c82c601b9b000ae60518c005a088346d000020800418000075b6638c0120800409007fbc808408009a915a7dc806208008bd3c0938806408036590691e08186080008b08002091601ad0102080005308002b302bd71005008000b30555d0804608075e5001b5480b03dbe240042d44400003c09887800340298e0000808000f10306b0801e08049df00530c80a20ec2f0027439037801da02468400f67c42c8005003c898001804590800280800251060198800e0800617003694803442e1540014087335d0001548018080464503841c80280812d5500042c80060801337001d10800808cca1b00002080660800c8900d4bc807208017f5000a90803608005290037e4800408003f1008bd4801a,
  0x802da10015e0808a0af5f400d80802c9f00f01c8072080032b01a1e880ac0a64a000c052dd6000380848761000110800c08071150003e8801c1a24a0000209aed400040800e570166ec807404f204003a3493c8006e0802db50063a4808e6a860002e44c48e800ac048ba0002608041b702696c803c01d18c00280800d1f00198c8020080133722f64c811e06e250003e080013308002570116d50016a63a5800e60882ab300007c823a18237800660800f0d0273d4809408a4909000024801a080016f06b9c0816e08b7b6300004480100742d4003602d0a8000617e74c000cceb17c00500802f570008748052081a3b1001f50801216fa4c0012193f9800440694a0036c0800463004e6880040823dcd0005408006029cdc00300812121000204802a08001df803d0080ec08024c5049d18803c0800f5b1110708058080009db6be00800c0846aad0000788018,
  0x3652d0018a08012d10235a481ca0801e1700183880be1497cc00320801d5315d858829e01aa54003e08003f5008fb0800608aede1000044801829fb3c000a0cffc0006621093c0008080058f01b484803a0802027039f30802608016b5000e2c802e08017e100b7a880563006ec00460800b8d058a7080180806c050046e0804a080025900c3d480b4080023308004b1006f8d00de3a8ba8011808004630093a880900801c2d010ae8805609039401b608015b50e21c080be0304a400420800ae5004440803602b86c000e0802ccb00a658801602bcec005420679c00ae0801d3902eae880b6ccc46c0028040bfc00aa05ec5800540de910002a2cd3dc004e088a48d00002080825b2dec00f6029b500158080035509fdc0803601e68c01a408046cf006c1c809402790c00a27429e0000c059a18001ea504a4005458887c0002,
  0x13648c004e0b4f1cb000008810e08d209d00002c80ac08059b102373c801808040f9001dac803c08129fb0000e480cc08051070004448098080fc43000d2480ba0281e000640225d80062033db400366bd1e8007001eb28001e080101f05cb14800e080033701f3f0801e0801ea100383c80160800125026c2880b603d1ec00280800b11047a9c80800807edf007d3c80640801835021b4c80120800481055b60802408351e90001f880380804d41007dc88052c35124020a082790b00039082c6db1274020808047c300b8148068080021d009884800a0804723020550806e1a0c4400de0800e09002a5880282dceb8002627d11400400801549003b648002055388008808008cb11bea88054080017519ce0080240800337016f0880120820fdb0001d4802a08003770ae240801408308ab00039880540800bb7002870806c08093110008a8824408012b30166b080f8080010746c4e08058080095971b710800c08057a1016e188044,
  0x801f51036f6080120ba774009806115c0166080110545b040829a0800be102f5d48092080329f003458801208004fd00705480060936380040032538000208003df01eb54801e5c63680054030770009a1775f40036a62d5000500807a2d0004f080660805e270084d480180380ec00100842821000054800e63e1e801bc0801ead16a6608262a2630c00d408001afd0c9ac800a08002dd0314a0801286c634005a08003d100ae1880080808d5b00449880a8d019c8023a0ec96c0130080875900032480240803635002244804a08030ef003f0880161cdd54001e080166d0051f080302a45f0005ac75b3400840967c0f00000c802408013c300452480300a1d540018081784900183c801a1a3818005a08cd89700004c804c080eee10022bc8008083192b0000d480120802ff500b8d8803c08001f71a0b30801c0f1ea8013a08106af00039482a0080673100155c8078,
  0x8002cf018b70808008000d3018790800c2d30b802040a0610005a08001a500881c8354061c9c005803c9fc002a08000a301653080483afce0003e063824001c08162a900033c802003b4f4001c080127300257480aa0800257033ee0802a0b0aec00b2a48d5800122fc40c001e1531c8003608067bd0027e48036034890002a04d904000c03b49c009cd7c21400d20801b9d0008b8800c186e10001e08003d100d854805466a164010e0819ee90000908024080020b057fa8805a02c2a40026081c6f70002c8806076911800426c44cc005408008291a9eac81480800239008574806c2563a402dc0ac80e700000c801208027190067988032080049d03b704806c081330100145c801002f694005408001cf0800449013dad002c24250400420801f7b008b48804208031c30014a4801208167270006b08024080e90b0012688018077818001c,
  0x37a10003e0800223011d1480dc0801a2f07dfdc80680801b41028b348366080006708000a707ba61003c080015d086d98804c08022ed048b708008080ebd50002c080889663900012084296100008480603e2044003c080158f000c0c805c08003cb09aa9c800a03d6f80062112e04002209ff0000080801c27039e90801848a4c00030087aae5000020801e0800449019114800a1b9510009e08092a100373c805808003a1254cf482040808ab300090c848e08006110b81008034b43648003c08002ef071be0803264c00c003c05f4f4000a08029ed0146d08002080033706a064801c153fe4001a08001f716d6c0800a05dabc00240801ecb001524800e0802975005678804808000ad033b088004089c59b000030804a08007b5001f648028b2b3fc002c09c434005a0868e6d00004081b008095ad000f2081300801c2b002a00801807fd10005a25d70c00801d53e4000a5b3218000c,
  0x3be14002c080ac400188c0824006a35041800180800eb10f5f8880f2080264b001a9c83f645f24801420461f40008080307d026dac8046080021d007938808418b910006852930000820804a6b008a6c804a9ba7880018080b1f5000518800a080c09100015c807a467830002401bc380034022980008002e180001c0becc800fc0801faf0011d0822e08309190000cc81c4134cb40052080233304ca5880ec080269f000a3080ba08004fd04312481080e40c4001e08216070000b080be02ceec00c80d8d0400c0081c0450003d4800c0805989000c8c8010061254002a0800fa10d29d8803c042360007808014b70bfa9080201adeb0001244f3a400343c414c000c21aecc0096275ee00072080080f00228c805c08010bb0300d4819208029a700e7208274c4f6f8004408007d3001eb0807c080014b235e188024,
  0x80045d0094a4800e080014b07f538805a09364c00780800b5d0afbec81540800dab081e6480ce054e00000a7df82c0024ae2034001e361bd8003c9dd1f0003208014b7024dac802483732c003c0805a4d000334801c0811fb3000bac80745f421400bab5a1f8006408075eb00d1108230022150008a06c3340010129144002c04cf3c00ac080022300f6cc802a0f2e3800de0c480c002c1a17b400062cd308000404161000fc080010d046578806208004bd149d7481c2562a9002b60963a1100000c802008033a305551c801e1224e80004619f800024028128003c15b4c0001e0806c83004cd480060800c2f0291a880680800c0b3f0328814a080170f02d1b4826a76e5c000342f2d28000604275c00e00b176c002e0800529701bb08066ad9004003808192bb000584800a087aa050000608006,
  0x80e5a500344081aa080e507000ca4805e08004070100b080022d20bc000a048eb8004e0638f40140080092300577481420803aeb030e58800233a684002a08000ad037720807610e624009608bdf4100001880240801d71025140802c09c02e9000008801008007573dc158803235387c00220802965007020801e080109d006bac80960800acf390a98828808007c30035e882460800049044f7c802004507c001e085563f0002e08042405d94002a4d0b88002a08094450004fc8042080a82b003a7080460859ec300003c804e07c9f80084080010f13e840803208000653e713c81082ca424010c080008903bba4804402105c001eaa2670000c082259100060880462a28a400ceab0190004801a36000c00d4aa0001e08017b3000b0c803a772770003cd5fe580084085079d0001b082a608002b30f729c80de32062800d425e340000a23c64c0054,
  0x821a31000c3c80740802429000b548070d2f54c00560e0f98006a44e64400600800305004c2c804a294ca0001008000c50800425012841003c0803373000708801808182c90009a880c60800e2f07ed2c804403ca64001e081e72d00048880c61064bc04b4081f14100009c803e0808ddf0001d880940961f5900003081c808100a30002a081fa55381400040802eb100516c801408069e5005cd480608a6c1c001004949400021c59e800488538e800120804261022684800a28a4900050080790700053080280823a2f000ba080300800293009600808c080052708005f3008139002808000f10186788036454bcc00361d1240003e0801f9900490c801e0801327012e08800a081ffc10004ec8066035208006208002cf007544809a03369000084c5ce0013208682eb0000f480be08178c90000c0811008002b3008b608130c54240004405f36800a0613bd800500806139001028818c,
  0x80045d0581e8806e062f3c0192192a88037e060724000a019e180114180000d471060c0180800b11001530802408002e301366880966f1d94001439a36c001e0c91e80040081be11000318802408001a3390690821808000e9047c2080ac039df8003008020510371b8803c156d500002236da40016080109300e28080b04f966000d2080b0b100071c81920b372801140f2230014a12c72400726b0e48002a20b5f400280802cb30141e480300efd54006c150f54003c080015d0a8174800c08194690003248030126e3400186420840006ad2d70013808299710000c0809c7c6ea8000208004c117ef6c81740800d790012ec81a408045410242ec8228080b0e90007b4801c2d84cc00ce0800481013130800408003fb132e58801a0801a2f017c748034226884001e080070949e21080800a79f0001008028310014d0805a,
  0x11493000082a97400006080cd3d000344802808000a78dea54801a080030104fe1080549e70f800462cb86c00a2080364d0506b8804e080006d0800593023a9d0002080ae4d0046788096080fb2f000104802a0bdc3800240811f8d0000d0806008f9f0001c08081a700094880420801afb001944816803a71c00660805cdd002418803e216e54004e08002e7019fa080282f2dd000e004d8700258081e50b0003e080b8080096b04c710802a0807db70006cc81d60802c3504b410803c0800293278d2880403f3af800f605175c002a76e3480060080015d040ab8803eb2297401740800dc70012dc80c602ad28005808012b33d7a7880900e31780032036bfc004604921800023c5dc4003a080017b3b40f0800c0d9e78003635c91c002010e80c004601e000002a4a0604001e080001d0a78b0803008000ad080012504029100b4087836d0001688048,
  0x589ddc003203153800520800c950011dc8096083508004e8d2a0c026608018430c83e080cc0804e85013f58808408001f7037000817a0802a830006c480841ca14c0064080013706f1bc8044707fcc000a027360000c1b5e6800120998a5100000c8002080722f0146e0806408002a500d4588012083429b00057c809c0406740072080007f08542880ae322a6400b008000c5080028303ffa5007001e0b401e208017410019d8800c11a1a000280ab6f00012080e875000b34800835ebac005e652aa000680807207004a908018c675e0004651a9bc00aa08040bd00754080ee180000708000c13410ad403e08002d70050d8804c30b250002006121000c60802627002e9c8034080188507496481da9e2338006205db0c004cd657bc006e0800b3f0017b08132080006b46ced4838e08003fb08005170084910090c58650001e08004fd018d14802a080001d08000df897d810018,
  0x8003590123c48004080004f1267ec80140c4eac005e0bd1e0008a08015b5058d048054080081501500c805608031d5000b188022166dac00320800b6f02c6b0801008007371439d08050080198100e510801808008f903e6e0802808005b302595080500a4e90001c73abf8004429e73000400809cd90005d08078080002b4aef8080262a6274020808178c008008cec40054238b04002e080005908003050bf5e100360c2a5400b40800dc700cb1c80f015ad04018608011c31c1b20809208026c9033acc80be080050305d84081ce849594008408001b1113874804a0803bd700c0988054442a60001e5f01c4002a08001d3009130805408006a1048fb8803cae5ad00034086f2b9000078803001a71800922913c4000a08009fd008550800e08001911d62cc803408000fb15a374808002573c00520806697007008825a97acbc00c00812c6b002b24803c945cf40010,
  0xe5fb4008a080028d080049301295900400710280018084d8df0001088086bbadd4011808005ad00302480f082cbb4000cb0f97c00eab960d0003208000ad0228ac800c33539c004e0824a4b000d28802a080005302b55c800c0811fdd0000ec801c02baac000e080040f13764880361623d400701682940098080003d0a450c800c080033546e4dc80ee3c7ba8002009c81800dc08b77001c80848c730003c0822808007130025b083a2210ce4000608000f1080029303b221000e0fa5ac004208048a104618080787db370000c0796580004083a9d9000090800e7b2edc003c080150501cb04800c08023b1001054802808396a300021c8036080002908004551400b900444c118000a0085b2310000c0805c63ffe800a614e34400680800e272fa77c8018080121d00f92c807c08036050005c4818808e63c0286080026501f4288030099711f000018839808104bf0002688006,
  0x8003f52eaa0082281844d0000e08004a9037cb4800a0803703000a80806e4528940054080586f000f4c809c71e00c005e45d3f800420df3ec008c080800b004774801c01e42c0486080009767a4a881ac080368f0706f0802a105f2c00120801f1b0408b880181c3588006454d6e000060801b3100456c805a08007db0025e0801e8f0bd4002c08005e700c6bc802e0b001000980ce680009a198c6c001a0800dc904b898805e0808ac100045c800e080074b0034c080840808963000a78801e08016090e4cdc80dc0801de1005d8480c60803ba702e488801a080023b188ad4808808009f502916c80620802e0d016390807808009252e82c080e8080931f00b6d0834a,
]

theorem S0 : RSFrame.seg 52065398000000 52065398998276 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014414514510514544554545514145554514515514415154555145504555554111155155045514145545104515154515514551555054551145111455555555555555505154555155115554555555555515555154555515555555554545555555555555555555515555554555555554545555151555515555554555555555555554555554515555554555555555555555555555515545154551505515555554555555515555554555555515155555515554515445155555555515555555551555555555555555545515555554555554555555554555555555555145515555555545555555155515455555555555505555554555555515555554555555555555554555555554555154555555555555544555555515515554555555555555554555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065397991808 0x0 D0 8024 = true := by decide +kernel

theorem F : RSFrame.finOK 52065398000000 52065399000000 52065398998276 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014414514510514544554545514145554514515514415154555145504555554111155155045514145545104515154515514551555054551145111455555555555555505154555155115554555555555515555154555515555555554545555555555555555555515555554555555554545555151555515555554555555555555554555554515555554555555555555555555555515545154551505515555554555555515555554555555515155555515554515445155555555515555555551555555555555555545515555554555554555555554555555555555145515555555545555555155515455555555555505555554555555515555554555555555555554555555554555154555555555555544555555515515554555555555555554555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065398 * 1000000 ≤ n → n < 52065399 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065398000000 52065397991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065398 <= b) (hhi : b < 52065399) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065398 52065399 RSData.cov b hb hlo hhi
