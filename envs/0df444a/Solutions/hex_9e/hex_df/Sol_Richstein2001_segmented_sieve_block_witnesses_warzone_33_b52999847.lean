-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999847
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:07:21.70624+00:00
-- url     : https://prove2.me/submissions/88a177cd-ccf4-4b1b-b225-8848c872202f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999847. Every even n in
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
  0x3c1e1c0016080024100bc1080140cc418001837e4a8000c088003f0000a08078092d100018021c8000242af5f8010c3c4aa0000e086de9100011c80167009f800a41eca900070080015b05ca30806604692c000808001c100aa14801c06f5640056561f7000e2080059508006830028150002080715d00402880ba0802135002f84800427a92c00661aeda00036080036d0b10cc812208002e302167085160a1cd4000c0800a132304d4803a6e8ae8000e08002ab00677c804c1724c40002080071f00db40800a795b64002a9517c800720804087002dfc805008082b5000d3c8004112d640002082aa8002209fd61700000c8038080298700154480360809ac70008a880240a30a0000a11f4b4001e082a947000090807e080107b3db954803608071db0005e8804217a0840014219a1c0016a158f0006c081b87500043893c0,
  0x800d2d461864806c0801b2f00270480100800c830025d4801a04b6880012080842500abd4804c0be05c00921e60980040223518007e080096b080e74803808605510000dc80403800003cd092cc01e08052610009c0801e03b724005a791e5000507386d002880938200138177ad003d2080b74700aa24803008192b300026c800a08000170a5168800c86a9000002083a26500016c80100c6a5c006c02520c002008023350bfa2c801ca1346c003255b4580022d458e4002a1ece70003608043bd000444803e42e6680028080050936dd2880480804e050024a8802602dc9400400810a8f000264805416ebc40018cb3034004e08029d508a04880c808003f528d40880a84447580016ab651c00b41a2674017a080008308002830809a1011408011ab003d38834208012fd1a8fbc800e0801d4b0171e8804c0804dd7000e40806e0802ecd011c848054,
  0x33a678000c080006d0800713024d61000408003e500d1588044092aa0b00001081a208010790f3d2c8012080118323305880020aadac00160802dd300451880500b3b051000008850208068ed003eac80e602f8e80040081b01f0000a8801815a3c8001202e7340020a8b3740024080a5fb0007cc8052080009d1b2bc880664dcae400020dad08001c4e15c000da081106b002684801608029210064208006096d19700000c80b6021598001608025930591fc80149f2cb40010080123700966c80140800407007dfc801055974c002438c30400207a7f34004608001070288a880140a02b0002e08132b5000ad480720800de5001530826450da38007408005814bfc8084f0080156500156080240803ed700589880200c58d8006c7b6c40000a080025972207c8012639fd8001408000b30141a08034080089b0bcc28800e08104bd0002a480361f2c70006408010af011e38801a,
  0x2f16c00ea080023b080026501a191016e520d94006cadcc3401a0080143b001564803608081b3009d9080460806b050003cc80020800f43240200801c124a2800920790ac00100804d8300fbac808cc39b4400f408006fb00219c812605f56800120224ac0020207404006408008ad02f37c801e08001150659d08002080091d08c8e480060801db7169cc080040800329048ca880440dd8300066027374001e080b5bb00567880120800425733c04801c0e004c001e2f229000440a9e8a1000008807824a3480078087b9802e00818c7d00154883440800eef590ce080fc0dda58000a08331310000e48030083e3530000b4802a03816000300804f8100a8c080084c7c30004808008271023e0800a080033d126bdc801208003df295c38800c032910008a0800623002994801a080162500f688802e0800a75032334801e082a3bb0002d0806c19582800360800a496fab3c801a,
  0x800b030152b483ac030cfc000e0800469043988814e0dc2cc00620800aed08ea0880300858f55000088805208001914073c4803e034178009408001eb042db080720804bdf041e5c809008004090041c48020025a44011a2bb59800640802f41001e308014c1d4e800061597dc0004080585d001ac4800c0800eef12548480300e4f3c008a080775f005988801408000710800107025d0100660805d13004ce480dc080052906cd8c8024081dd5f00009c805427d5fc00961a86e000561d2e5c0046080032b569088808c0801d210010d080ac08004b1168ac8812008103a3001ae8804a030d9c030a8d6f300062052664002a080421f007f58801e08057e501bb84800ab07138005a70d604000e6860d800400800c6d493128800e0800a6701c924802a08037010014d8803c080036d013fd080100802c87004dd080080802903050200803c444ea800640800cf70066c0800c0e3d780072,
  0x80207d056d7080940800ceb064a88804e0800e3b002f9480187e629400540829e850005048006088eeaf0000488050545878000605812400480803e11002624800a08003a1080052700907900020805a010041a48028080254b068c4c80260ccfe8004e2f6b9c003005a73c0072ac7b5800604042d8002a098070d000014809a085e4b9000030810a10d77c0136080013301aa90807a0804bbb00179c81960804e0b01a370800e16675c005a06b1e0008a08000353baac4836a028548001204f9bc004208005b3003a50804a08001af0601c480a89a08440012258a580004080044f029a00802408000b330cd68807e08000ef3b32bc8006080007f19bf9080020800a9f02365c8012080063d00e308800a08008f50554c480fc0d84ec001a7814d800ae08001b7093b6c802e204b700072365cac00f2c39368005e770d24000c08000ad02b944809004ad840014,
  0x8004a35c8000805808004b1004590801a297814003c0803581003364800408156470015b4805c37661c005a03c5500046158e5c02880812f970000e4802c082ee2f0004dc804e2df6e0009a080135d0085bc80060800829006360803c08006bb0540d8815808059b30013b882b6080429d0160748002080a1ab002dc8800c080263f03fc70803402c2c800506f0188004c08005650b559080120c98dc00143d88cc00480800f7f015fa480360aab28005a1bbe5400b4d687dc000a0801f9d00b6b8800808030710019e880dc080b15b0034508026080283105d7dc805a08007ed179d5080160859d5500009c80f6080067909f8e8801404b85000100803707000bd0805008007e1001ed080e2081b7af0007bc803c7c851c00020802c410bad3080701b9b10004453f9c8005208004630151a481a00213a402bc1800011142c74801e080980b005af080440aedbfd000008800a0334440092,
  0x800175026be080080801499014c30801c0806f61000948802049b7b801ae9d2ccc00840801f8501af9480840810dd1000bdc80e6040820034c02ad680006c286a400120a1f58002608007554b580c80660af180000c63ea38009c0804739042130803c0a1c48000c0802e1f0018208006064aec00343a005c007808000e9707754802008005d1013d2c801e01a140004209a9dc002e1e02a000442fc578002801b4c8000c08039eb009c3080741232980034080e48f0007e080e602fcd400760828643000258819e080a29100048c80f60f12c0003e080123127f3f480840805beb00f644801e08007c30de40080286e7cf000cc0d05a800140800e9b0044508066086c2d100006480d0080a423000c2481a008164390000a480c40297fc003c0800fef00da34807a080142f00cb3080169d05b40080722114000a02faf00008,
  0x800cbb0077b8800e85bc4400340e552400c029f244006e02c82800307923b80028cf86b8001408095350002808022180324007452d80c011810002e30aedbc830608017950143b88060091ed801bc080003d08003590b69a1400607fa1c00440c09c40018080045d09c23c803008002bd02bc648004080038b003ec48026253fb80030080f6370002a880160806e7b000aa480420372d800020803b7b00463c813e08000b508000f107be1900ca08008ad024b1c80900801a210028ec80260806ca90044d8804220fb3c0060080128f007e8c804c0812fc100201c814008001cf053b248156670270012c08015410184d88024691010002e080068500acec801e080029300c7f880422fca9c004a080010f01f580804006d5000020080c95f0008c0800a0811357004d948072080327b004ba8807e0acd6400da0855d3f000128800c08007cdcf1700801626024400383d1e3c0022,
  0x3f1c0005204df1c000c08133bb0004a480240804b0b00327c801e0800a8b099a808032cd5a540052080006708000972034d902e80803d0d0033d8829c023b100016064af4000e11dff800ca080013701d2a480548854a400320800287008b28807208011d700a24c801805e4b400be1ed00800020859e3d00025c809a08020ed020340800c080035b07ae68801e08001c909dbfc80860802861003260801c03a8a800082bdb580022080023b03987c80140804b6d0088ac800608024d9000be080720869bb100004c81260785b000d8080143b287840803601dcec005a9cfee0002818bf70010e090da401040800d2d0b0614818a048e28021e3bda8400be9df1a00024080232f06c5e880d2087105900003c803208012b3016b70800a0800641003d2c806208001cd264b38801808069d300843880128732b4004853d31c00100296640078080003508000c747a09d0006,
  0xb0ae2000607de72000e408089b3000a18800a025bb4009c4b7a7c0002196798000a08085d300963c807a080352d004b80802e08119050001ec814a5d61b0009c5741e8006e08fc80b00002c800a08038e1003af88008551758008808002651155788054080023353f9a080ba087fce100005480682dee7c002a1a1c08000a7ce72c00ce4fcfb8003c039ee0007c0801e4913354880260829e8b000e0c81f208000ad072628805405fcf0000a080275500078c800e282320011a081a8b700010480cc20915c000608022bd04e638803a0800ac1001f5c803e0a63d8003a099dd4002408140110002dc8042080624b001ba8802608005c900f6c4801037d76c0026080015101d8a0807608000c102349c806e0800167080076100e499002808914800320639d4005a0800d0366da5080280800ed50014a0805c02a6f8001c456690000c080a28900a1e880ec,
  0x913c8002628461400307be17c016239c51800120808acb00026c81800400fc000408023a700171c8096080002f10a910806e0919b0700001c8072027610019604b45c001a08001510125908046232434018e02f318001604a4cc001a64a8e800401b8838006e0800935001e0480f4080032908003b901422d012208001f7294340801608006fb00d05c80020816ec5000130802e089db0d00002480200801a2d0377e4802a08000714d8060800a14961c000c267bdc0018082004d00078c8036b15ec8002a0801307006b04824c7e47f40062702da8003608046b100d1fc803a23263800a292b1dc0038080002b445a0c80282ac36c00020802335000ec08030080091d015860803c080064d00efd8805806cdf8007467277000c60802b97000874824008093c01060a7e68012c1a982000440871aad000038801006f6d8002c,
  0x80064d0108448010080013d00ef34803608009d90565388006177f9c000eba34f0001e08176ad0001fc801c42570c00080808587001b0480a0080732b00036c8018038154002a0862a3d000198804e1be97c0114087a6ff000024820c0803dbb025334810004983c007208005fb073ea88024080055d14340080561d5444001c08012372c061c80121d9d1800aa079acc005475e044020408039bf0007948022080051500d470801e08001b70286ec80780802e07001bfc80860847f690002d8801808008db1a8fb8819c1b069000562cdc4c01300f483c0042080098f023280802a043cbc001208068e10151f880487c1ce8013801f818010a0c13f4000caae87c000a080135d02bd88812c150390006615815400140413b4002e0800e6b0baea080660558cc003208e7e81000010800a08003d17f4724803c08298c007e08004eb04cf988018,
  0x22753c00300806b9f005d2c800a96cca800060806e7501ed8c802a080156502b098801e081ed03000b7c80480a49c1100000c80381bbbac0064080a1fb006abc80540d23cc00de0800a999b89b0810808007cd010e60838a0800409003aec815008021f508a5ac805a0c3ca8004e392afc001803df74001233493800206c8d5800480cfed800420800ce3004d6c800c08049e7003c1c8024cb1d6400360bf81800281e78d800380800cb58fd3c88042d02e5c0012270dc0002a080040f00c4c4807c080a6d5001524800e0802e0102bb28801e024ebc007617b0b0000e0fdc34004008000a30800239021e6500b6d0a548009a0801d4100efdc855ab3e04000b8137cd000741fa4e8002809bb53300001880600801c0904f5d8803c080a5a90014a080080800653002950803c09c548001802b4d8005a053524005a0805a29002740801e,
  0x8053410010f8800c3d95f0008a0804c0f006174803c08019150af83c81e20887f5300014080663f6adc000c082356f000c7c8022080036d05e87880140802b3301055080043215280030070d280090080074f392b9880a40832581000760806a02ee6c01ca3f7bf801f20800757dd570c803408000a725e3b4801e08004551d42d08012080085900a80c802608078830011c080660808aa300139c8066080201d073be8808ebc2fec0012080425b029688803c1555b0001aafc0ac00167620f00062080008b0800359060dad01cc080adf9001314807808001b708001fd098fdd0006080028704e55880140747100004080100f003108801a25e5d4004202b9d000ae21ca9c001c0807a0500053481461b325004120802e9d00102c808608000e38021808024082c05300048880160816b95001b0c800c8356140024038c3400147cc84c00180807aa50010dc803608040310018f88048081d8910001b88036,
  0x8392db00018c803c08006cd267ef480180c3f5400027c69c00054a94608000c08006a103110080160801a0309ba84801e41e1b8005a08ec46500002480060812bad00010880023a1c5400300a5f5c00220801bef009bd0803208003cb14fc0c803a0f19c8000c08020110299408008080035f0075d0803a080017b01601480140801279028c3c802a4856c000460803055019d348008080089b007c948052045600000c080061724a2a880200b6348009008050b701ee688084080036d1ad380805e41d12c007855f464011608004c700d888807e0649f4005a080119b25c9a8804251fe4401260804b25008d88812c244d3001382ef9a0002208018a70c246c80860809e87001b70808449fe0800f001b7d8001608143cb00041480300800259c0af4480180810f030000fc807e080006b0ad7f080180800b47014c408006072c54006c19f9a40002082c580058,
  0x8005ab0065c48038bb8c64004e08003e509eb7080161ddf0c001a0c64d000c00f1d30003a695a3c001410d7f4007612ba78001a0820617000584800a080050b047820804e08002a1013b548084d5f57c00740850d4900026c82f8080003d08001370691a5002c083c05b0001c4800a05770800740a7b70004e2a4a24009638e5580042c3ce14004226ed0001025f9474011438c2240046069dc800120b23ec00b60a984e7000008806a13d79c00082b967c0034083b6cb0005dc80540a1fac0012084de5d00006080120801e0700425480200807ca30004b4800608001f3240c508028066660000618264c000608aa98000c01e450006261e8ec001c0801fbb002e44806e08002ef00d9e8802208002952ad92c801a080121f00e3e0800c08024790021e8800c0801e49001eb080ee08013df03078c84dc0216340298,
  0x800c91213708802c9745d00210240e50003a080006708004c103b9dd00069737100012080036d08005110076ed002a080eab30006a8805608006fd24773c826e0800af157fc30803e08002cfb44454802e8a013802f008049970047d8800a692a9c0012084ca870001e0802a01d124002608012410c3a00800408003f100d968800ea24d2c00220807b550193c88042d78b0c005c08023c5080cb4800a6dec78006203d0e4003402a9cc00360840465000390800e0d5b14006601cc78001c0811c77000930802a01f7ac00800800b0300202c833608352f9000050801e080078d029414807c02d0240054080065b2ca21c803c0808bd500c8ac8048101bd4002603d1600006056a6401d4d562bc005a080107b0297c88174058d30013c08015bb0045d8801206047400060f8e38003808035090341488070080118d003078806c13d58000081edff0000a,
  0x8001bba83ea0800808011d1021b908040080074f6530d080c6c9a3ec000208000c708001cf0ab941003a08026cb03f9e4808c3d708400a008005990055148116080eacb00249881920272cc046e1ff16800b41b2f2000180415300010082f5bb000510800e175fdc000c17eea400220800b29009a9880440800b5d00275080100374d0000609610bd00000c802419466400260801e17002270801608003d101d9ac80200807e41000efc80280810e770002c4805a08006fd17616080420800e590093fc801e6eec200002428ac4001cb244b400840802add0061bc80a4718a5c0162082ed390000d08004080007f02ee1884944434e000300a6b40010e0800551513c9480ca0892279000090805409c97cb00001880240800de5001b60800608028c10a10f48002080112d0058d0800616235c00340800337013f748032080075541651880220808fb9009da4801e20ddf8000e477a94000a,
  0x9f03fd00001880244f3ad001f28063dc0032080005906b3a8802e5700fc0086058ae000d8080586d00533083e40849c6f0002a8803c080062f075170801ccba9480038089f61f000068803a27ce34009808002c5006afc80820800185055260801404f3b80004046890001801c500001208001c905904c8012081e9ef0000a880020802fc300085c804608016250977e88020083512b000098801201e67c0034080009d0800445022c5d00500805d3d0003ec80c6081b11f0005508022510dd4005408f0dc006608000650331088026080574d00b62c802404e9f4008808125150001a4803e138bf800940801ab90c2d30811016c61001860800463009a6483be2ed62800aa8591d400160320b800144f3520004c01c84800380802b270307d88028080058f2d3c48801808001017f1118801e16cd040018083b08100006c80b6082d7cd000080800a0800eb72a2c648006,
  0x803ca7014464800c7de0fc003a4eff78006008005953e13d8803208009a3018b0c815608928802b6080065b00273c80360801e250e1cf0800c080e8930016f8806c08006a102d06080180fd1700012035a84002004624c00c4080138b01a994805008051a100115c801808018e50011cc802408001a5171a04805e08048b90016b0805005d6500016087ffbd000054801a080187705dd9082da03744c0002267178001e080460300dbac803a0857989000078804e2c36040092080009708000fb1c053900040801ae3019e00807e080d240018080b14100105c807a9fb32002d4081d02f000408804ea26dbc004208007130077b8800c08000672b11008018080804b0082b0800808005110064c0801644d5dc0036040e18000e0800e5d01027c8012080d2bf004088802204b024000808030a903c37c805208004070a3e90800e0a15dc005208024850078f080b60800cb9054be48006080010700e0188010,
  0x877440012021678000607eef40030086c731000174806208008bf093a58803c0803ab7001f40808402bcd8001608001e70135fc801a76ae5800181ab7a800120800bdd004774801c0809d61001194801408007e1001c3480d6033cd8008008005db820c2881c80803821036968816208002510c892c801008083ed00033c80482f538c004e3f66d80128036b38025608009074453ec8006080064103b430800c3106c8000e0802ae305d664802e029f4000260805d170025f4802817d684002a080002f080006d09597100360244a4002608105bb000c3880060803367016064805208006fb010c98805c0800dfd003910801001cb90005ad5899400e6080cc1d00065081f8084c0f3000220801c655608001e08008c3001fa4805c0800751d4049480300dc76c000a08001511f7e80800c08000a707aec8803c21177000a208001010f167480fe08015bb003a3080180801b7301e880801e,
  0x8000ef3fbc3c80820811509000630811a0805a1700030c808c22c07c0036649e2800100800b51a10928803204cdec005401ee44005806ea6c01160807ead00a55081a808001df00810080ae0800f6b012204805c080026501cdcc800c02b0b40028b05adc004808008410042fc800808003972b3e7480300806c3501160c801e2457980052268e6c014c0815515002f5c80040802a6d0006b4801a080006108000a7091971001230a1140028084edb70003cc8014113e1c002abafb20001008025190012c080a208009050acee480e4c5259c005a080d7fb002d00804497f2c8000c4769e000160538d4002a4ee0a0000e080033b08004c1014e350024c2a5d401e04ce2b403d0080887b001be4805008b844000a08c393500007880080803c01017648806408027c1096750801a3112b401c608001012e0710805a0800e3b00284480021173f8000c1c6c00003a,
  0x1f9738011809a080d000018809c740e500066087086700014480780843eaf000114807a080008b080033503d24101aa0810ca90009748292095b92f00001880a202e0a4000c084d437000114800204b12800180803c290026d8804c0811ed9000120804a06236c002a05f348003c0526c0002a15ce74015446610400300810933000294802604128800640803e41003ab080544427e8001a081de550003ec806408002e3267bc480140d9cfc008808000c50aaf7c809e0855ebb000098801c08001a300b400804a080013907897c80ba0819859001108803a08068d7000d2c802408364c004a080072700230880cc08007cf03163080d87df2a0026218e22c008624f7100034080fcb5004c988080080c1cd000358803408003b327d8c080260800c9d005cfc800a0802419001560803803041000f4080307d0207488074080107909c8e08100080004f0896a08036444024002c8eb1e40024,
  0x78d8400160806f530055f8801e06bfdc00322eb38800e808003e50430988230070a9801c04f1fb800080804177001658801e061c9c0028080543b000654803208003d7003a48800a080017f08001c90e26bd003608005578a9048800e0801df9043264800a0801ba7010d5880485926f80020080186700ef4880a8080b269007cd8800a056acc000c03f9fc006c080007104a7cc802601ec88021c409450019240b17c0016c6e280000201a014002e080016100ea608014080009d330388801e2f902c0046080052f01c4d080c6087178500002480020800bcf02b6608046080269f026b7480c20800c5f022c3081502938300106080599f000bac804436aa24004e080118100bd40804c0801f9100ed78800e0802b1300097c801613ea2000140800a85051a1880162936040024080247f004bfc801a7bbd1001440805b1f0097a8804c22a0d00072080134909ec7c801a,
  0x81370b0004e080680800269010330802a7c2a9c0010430a1c00260801c2705cab08018080aec50030e0806c021458002a0803661002ccc8012080457d0016d0802a08057c50003448012143228000a0800ad9562584804a01b190008a0c9c94008e8a144000540c664800020801f01023fb48012b966b000c008198f5000190802a5f794c004e08056d5002f80801208046430012ec802a175b8800187d4b980006080015101366480162d0ea00006a1d57c002c0315d40006677f30002e08033470093fc8128c8788c015c080c919000e54808e0800dcd0291308026081c8a700022c814a0800e5915a6108022080011945576c802a08001330800161029149007204cc2c0038081531d00028480b22aac80002a01ef0c00620aca38017e0800e9b03d4c480500801d53001a6c8024080103d00ffdc805e08000670ae9a880427f1fac004a021ef00006,
  0x8005c901b0ec8006080458f001d9880a8080100f0012388024bdeba000040815ce50000a8800637724400184d9b74004838c94c00060b3c40000808042cb02abb080160800907001d4c80980800ac1027854803408009851d04e480a4050764009c031b3400d808004eb003034800460e694002c44182c00460803fcd05e2f0802a081f859000ce480180800eb1522e4c803c034e6c0024057ef400e60800d1f0e09c0801c08070270014e88018061ab8000c1e72c0005a04d07c00b0080eb6300017c8022050bc801ca08013f90b39a481182d185401d446cc74000808008a500994480062ee0e0004602177400141e85f4001c027f5400427e6c90000e04e13c00d0055b54005a080013301d100828808016e1002610804a078a4c002a04e388002408076b70010408016080075722440c80380804b490030f48082,
  0x800097080043f018ad9010891cda80178080635f001f68800842c838005208dea4f00003c804e0800dd50736f8802a0e0cf4003e08041cb006b788010329a48005c0801aad000c8080482d06d002940a73dc900000881b4080aa390011a080480808bff00861080b404846800140779c0001c08009f5072408802a49a55c001406106c000c080099b005d1480300800be14b224c80760804bf7011718809c08004c101887080380800049080010f033681021408002950373f8802a0dc65c001829370c00020bea50002808003e500f780801808072e30005d08006080007108000a3059e5d002c08134b70007c480220801d7b0136388074080425b0005c08024080327b06821880180279b800280801d6303a3c8808616a0a40066038ae0006c0800283080048b0146490078080023b01dc38839c08000ad08001670ba1a1036408001cd3027a8806608007f7a4d0248048080dfb700033c80329107c8007e028924003a080055101a9888032,
  0x800611adf534805a0802135000b18808e08002c50446f480120800a81003a9880623ffb0c004608011fb1f84688086224e24001eb586d0000c080b413000458809a08045490054cc802a0d3950001203be2c002c08177110004548010a56e94000c080049d0d983c805439e40c002621c068004c08051250008d080320801a050c7694801004cbcc001e0800af3182cd0804e0bbb9c002a08000a3139440804e18d70400c00849cc100009c80326e51c0033a0db984005c15714400160801b91133278802c0800fb3508150801008018b9005430802608015650716bc80ac36dadc02160804b6500a0e08078bdc870006861e260000a08032ed0772bc803811c8f400962e4650003c0800d2d0030c880f44fa9d00062b9e18c002a0800517010948805210ae44001e0490f8006801aca8002807bf78001808033ad0088c88008,
  0x80514700f708803607e56400260da120001e080033b5f5f048012080016100c4408034353718006e0800e8f0065b481240800a7b001cec81b6080166900e658815c0803f6700177080fc08003b31d8d88808c066700001603188400120803055013f5080140800745015148808e08052130009e48006068e2000660802bf302f844801a08022e10041e0803c080a03f000e18806601ba1c000a02bcc8002cc0c25000240800dfd747fe880be080025701b24c800c515514000808041ef001a5480760803d750011288176080008908002691798050168080283105c80480246da8c400160800191012048802c1d5d90009a05106c00e6080009d080017b01f37102dc0800d8101bff880340804b1300033080ba080c28f0020f48066080008908001010b6851000e0800119080029300d0cd0010080357b0288fc801813acdc00b408069c5002e1480080a892c002a08022310035c88040080509f000e288048080063d3bd198804aa2334c009c,
  0x6f2dc0008080f4bd0003ec8060080a0f300964c802a080402500b3d8803408ca60007e0802351005664801a08008e9303d90801c1e77b800260803497006d24808a080159b0ea428807e08096ef00023c82ee08002412575c0826a0802d3b00625480700800b5d006024801820327400c0080efb3000474800c1f0f8c00622d82000028080007103db30804802b620002434a53800020800515dbffec809a02f160005608012cd00cecc800406fec4004a070d48000a698274001a08009f703fb908028081c0c9000240801a17195c004808fa4400640801aad00474c800c0800c830faa9480560800083289c9080300827ee900043085a61192b4014e080051700aab880204cda38000a0bb044001e0800829326928800c08005151333808024080f01d0004f8803e03037c00160803c85065af08060080281f00273080b00277d0001210042c001208027a7000b688028,
  0x3ac1e8003c05aea000365bdc940002958930001c03e808000c080553d000420806008000974750e080c20801c2d00092c801260468800be08025b1007b9c813408238a9000b54812a08000593542408006082a2350001d48032044710007609d85f100000c81f208000430800377131281005008001390555a0804805a2b000ee09fccc00c60804133029cb880ec0c3d90005a089444000a085640d0000a8801a081bbd70008848012040cf0001e0853db90000348052080017b0800425020851000201ab8400c6080069d24ab80800403898800562ab41c0028ac317c0002085774500008880b40c7cf000165e9fbc005a0aa5b00054044e68005c080076100feb0830c080189d0167d880340b0fd000620804fff00161c817208004b100c738800c0c2fd0006e08267250004dc80120800907496ab08058080554f002a60800c0806e810133f8806c0803be10023708042,
  0x802a800780800b993f5a5880100801e951474f8803c020a90000e621c640030089ed7f000064802208001f308002f90126f10006080b0ed00774c80e6080286100aa7880b21f589400240800425003894800ea34c50005e08662cf0001ec80422fbb300014d20998004c0975f00128080924100032081b031fd00000aa5723c002a0793f8001807021800560800e211f09e4806a57b77801a62978b401a4080040700c6f4802a08004cd3b0200804c786a68000c081b149000450800c080012500e958803804d91800ac03b7300012080013d08006a300c42d003e1a3590000c07de78004c08006790457e08036080050320fc3480300807c4900c744800208012d100c1f08078176e60003c2e1858000608036d100080c802a08003cb012a88801c03fb10001e27f02400720800301008970806e0f1294000a06f3c0003c25cc080018,
  0x8023c90057048300078bec015a03ce2800240800337026790801408004550f39c8800a06834c00320ec290010c080edbb000a68800625e204002a02faa80008080ca690031e8804808018ad000e38803608001f306353c800601a2c000780802f09018970804009026af0000308134096358011e080189d10c35c832a08013672841a880a20813a3f000ce4800e080036d02fdb8804e10d7dc007e080035b08e7e08016041c9400080801b2501170480420802a250453a0801e080082700446c801008019b5000b7c80200c20b4004e5b8628001e08042c50033f4801c080028302d57c8006080023907c458801a08000b308000c143c11501d849473c000208002a500aa80802e0806c91019c44804a080014b00da90805e1859c400ae080565d00442881ce08931c000804811c0042089b96300005882c808008ef1e56b8802c047320004ec08194001c08008a5001dc4805002c8e4002a,
  0x8009ad0068d0801408009a3008038803c0804ecd004e10804618d5cc0114039f5400328ca7180004080017b07a6d0803e080174105f35c804e28e298019e55b73c004e18000176cb240c0120800dcd0024748028080014b877bcc801a03ca8800a621b4fc001405e54c0016082fe9700013880120823c59000834800e0800943014318802e080b82d00092480a4080006702f2cc80228ea3d001880800683006a4080fa08001611db8fc819205da3800560807be90099f4802e80ece000900811b150001808014148ac800d6082ab0b000954819a71f1e800423436ac003c080410900100c8004023d3c002608005f3123ec8801c080057728743080540800565035c888074021be00036080296503789480ee0801b550076988020042b6801d80bdbe800440801ecb001a20801606ea2400064568e800140e9d40003a0801a1700e904807208002f5008718803e,
  0x230e80126080b32700c21c809e0c01c0000a08002b315093c803c0807fc3000ce480140800977043d1480544b03dc0006080351d008ea880180816ef5001d1880120802e6f0007f4807608000f11107d8801809c7b99000018800608074ab000384801e080016f03f2a0803c3b1f78000e08dde400180215a40046799dd001140803cc70007c8835011b29800240800c410448c080780801bc5002230802a080092b00409c804e0276e0006408001c102d9a880540800db7299e5080120aeaec00123fd0f800180800ae500d1e8806208005ab01659480300815cad001dbc800413143c004490392c000a0eee30009008001eb46c470805a0800a3106909c80e6082d35f0002f0802408011c304a67880780800c31031b288012080422303b9b4801e5a891800160801b6b19b144801255cbd800a40805413020de080fa08002399885fc81389280bc024c0800eb1559ddc80323f58000088,
  0x5186b8000c031740000c040818003e0801d69002d4c80241cf2dc00404d6064001a0801591003890802a66d09400160803feb01b4b080a8031c20006c0876fd5000078804e037ecc001a0603e80004080089b12e310807202882400b66d3ae00028080028700ad108018067aa0000c4ccdb8006608005b3002e44806056eefc001e08003df00dc8080181e0cf000300800043080006d06c1b1003c022f38002a0802327003204804226136000420800035080005323294500060801979067a70805a1b4cd4001e0814aef0005a080901d9a0000241151e800260810391000b5c800c0802ce1000c4480220801b83001bf0803c080065317200880060806265002a6c800c080026500717c800c04c014007808034190456e4806808005ad19253c8016180000bcc9cf0801808000df020ac0801808011a500df5080f0673710002c0519f8002e08077210041c4805a,
  0x8009251406a080de0cc2ac006001a16c005408141ad0003548050138bbc00220da9b80002051a7c006c0800c614ac2b4800a63df6800c0100000bbd2838802608012b913d36c8036080561700a630804e080c3ad002bfc800c080cd0900088c80120800853004588826e08d54c00241762ec00cc08002d701c3d482e208012b516b6d8806c0bc4c0007e080a0fd000b6480140bc434001208212770000b8802a0803d21001e948046083132d00019880081c0a78001e1edb340006080031350bb408052a65c0c003c08003f50800445008035004a76e3b000060812491001c8480523a40a000300a2300002a0801d89000e9480420800283020d48802008ac15900002880300800dbd0092488016080c49d00021c80504a806c006608046c900065080300807ded000cd0819e6c466c012c08019cf057a0c842008025310007e4804812d124000a025668004e08000a79f117c8012,
  0x3db8f4000208000b5036c68802a08f895f00004c8016083c1e70001f8801a080f0a300033480125079b0000c084e5ab00011880287666c800300803037084348802a0808fb3002ea4805c08072e3010684808e0800a210078c0803008017c91e99608014080d181000cc880060360940028080bd610005ac801e076920000e01ea04015c47abe4025c0254ac0158080336b013774801e0300080316080179b11ab048036080545f003f3080080806139001b80803a0800a8110a8a4801806b3f4002408125e700456c802a08054410038408026080a597000d3c801808002417249fc801009db6f700000c802008ee2c0066086e8970001e880280802b31010308806c063ab0002008033b90206b080e8080006b0506a08008080321d01ea30801c19cb48006232440400060802287015088805451fb2000a608817fd0000e481f499c434002e7f1610005a08038ff0389dc808c0214940052,
  0x80052f091c08802a6a84bc00240800bcb001614803208004fd01edb88060076198001c0348c000de080064700e28c819e4352280462084cd5f00003c800c080008b022be4801e0e2c500008585f20002a0800cb510339c8048080230b0008b4800a080c7ff001cf8801492ff0000360ed70c000408006f1599874804e042090002670b404001001ccec00120869949000060807e0a95cc00020862ef70000a080960df174001e0805e570168c8805e080571300060c80062cff10003e08001af0848d480ba54d3c000540800427156158811e3d3e5404ac085655d0002d48010080021d013fec8066080085165719880380807f8d0054f8802a080134f0d3fcc801803194c001201c60000240802e250032d88156080123100fb548034081b5ef0005948030564a14002a19c3b000242bc6c80096080c0b300117c804208019fd06e388801408005770910708022,
  0x1b21400640823125000c0c8038458464000a0801aa713f1408002869f5c00160806f7d0007b080140844d85000098802a08677cb000164804e08001a3bb24b8804e0acef40012080d5590037d880102123b8000808001a501fe88802a08011a1242cfc803c296164001c94ecb400120801e890dff208044080762d01b598802a35f96c001c080e8e100105c80862e0e400058080570b0040b0800808001390bab00804c0454c800bc62989000100277b0010a05e0840550080901700051c800e0562000088080279d0530d080720801981002d6c8002a730c8003c0800e6b0389f080120800d79043cac802208003473f6888801a29b8ec002208040f901d3108048080024b080037700d5610014080adff001138800a0802e2d00140480380801d1b0026d48036080a7570001a880f0121aa800f403d440001a0802c930243bc8010080151700549c8032080020b015ce880126dbafc0016,
  0x8005d5c4b878803408003350056a0801a082956900096480485962e400300802bcd00085480040806f9b00912c806c0800d03552c2480080800755011d9480340ddacc0014080118300f424800c080275f000c5c80280800b9300698480060800761067d588084080006508002830af50100840806871000b58801a0592940022291480004e02fe2c001e08005b308f2c881ac169cd004321415b4004e08010f1001c708012080026b008054800c080074f01016c802a4b5840000a083eaaf0001748078080146f2d4044803c0800b8900389480140398fc001608007cd00351080540805f3b012108804a08084110084ac800612ff38000c026c500028080d7090030c0805408d5fbf000018804a0c64c0f000004802813a36400420811087000150803c0275e8001e081e84b0000cc801a0800083032078c00a080877100155480a80800f5b27e58c8054d5bf1c013e0972c002d008004fd011ee0832a20d1a40020,
  0xc1abc000404fddc0018150d5c00205ef3fc0088080fe690005dc804a923f9000b8080010d396b40800e0801bd7000bbc804208018b30020608336080026b013bdc809608020630030e8800a0802c2302a51c802c0802c7702075c801e09f8e00040080047f05dae0800608007d300cedc800688dbc8005c0800ac1005dd080fc03693800b20801ff30044dc801e08011d700187880d2084002b000234804e0801369139ae8819e080b26900b0c480300801091000e04802a0446e8001408ef60006008009f7050e60803cc1dc4800280b76d800304dad6800ce0802d4d00133c80a608106610004b0803214baa4008a7dc438002408005c90eb510802814e44000d20fe52c01440800ce51806e480d40ff85c045008037c90096348036080025f00d5e0801608505c00140b4ab4004e08002f5022ff0801608014e30442148026092a24d00003880640f867000d4,
  0x30e898001808003290084d8802008003f10370788090080862f00a1c8803608011a728647480be08005db00ab00802a267d5c003c0bcc64003e132c5800580800599285bb880684f89f802da121d3400080c967c001008008bd002cf4806e08008db002608800631348c006a034ff8000e19e23c00227527d8000e184244005a03d9d8003a0748ec0012526ef0000c08000a308000bf018679005a111b4c005428482c004208000c508001c90c2179401e055e24001e0800ed10fc120805a080065b10e0b4802c08000e908001af01118d02a60c7ef8009605140c002a08006bb8c4c0880040810e53000480805471818800420805aa900c054802a8dbd00001808000a708000c78791b1000602c9340008036d7c004c080141b005124815c080035f75bba4802a0d2510001803ada0000c0804d270027d880cc1e5e50002c0431c80006,
  0x24670001c193458003e024b9c01b408007c95ce31482000800907018fc480f410cbfc000802bf6400060df910005e029de4002a0804dc900bb20803608005f300621c8002042a900036080aa39001864801c01acdc000c080191502fa9c800616e1f8005a02a42c0002022630001e01c6ac00340800059171bac8012080022d02caa88002611a940012080050b008ec0803008052a5002da0814e080128f1afed480f002be9c001a08005cb0aae10803408000a708000c5b17c39000808000ef2eea788048080c7d50022a8842ac4a72400540808cf300027c80240800fef0014c4801a488fb00096080028d00c5ec80120800d130ea0a0801202308c005208006f71abdb8800208003ad017bdc804c8649e400da080f7bd003ad88132080078d00367c801e0936ed9000038801e925a5c007c08005a7080061f0069fd000c0800905004e0c803607c8f0000808015050099a08034,
  0x80089f01db90809c13ff78006a0802b6d017c1c800e080ed8b0004e880840800fef60ed20800a080055d005dfc802a0488b8001e0d3c8c001a082f4dd0002488100080064d084948800807a438007e08000c1080028d023c15015a0800a7b41a978800604fa4c008a9af698003802967801de0d5f2400080817a590000dc800a08013df0033188008204548000408002391a9e808020036f40005e5915ac004218ae00005a090f2f50000248032081708f001a3882ee0801b4f1e08ec80460801367002280806c08000df019cc880500802849014138807edd4af4001e3d01f0004608000ad01a58c800c080665b00210c8008719adc028035211c000e0806db7000e0080120818289000d8480b20800b290022c8801e0800293079c44805c08006170072c480043b2ddc0006080008b041eb0800e0848eed000314803c1cb10c001c080025710e2348066a014d800121f218c0032,
  0x80569b003cd8809c080c635000960805c080f97700017880280803dc9014748802a0803d9d0146648008080005308000a3048c050066026438004002380800680b11a8002e0800af100d314812e0a2b20000a08058b501997480141e2ddc000a08003d13826b0806e10cad400a80808bf70003a4804202842000ba081eb750005b480d608000e901ddc0806878f6d003840800ed101eb0880100c3588002c1432d000644b4d28001a0800871088fc4801208329cb0000b08028080016f046b008044068ee800640f3750001208002e700768c800cb6169c00a2085b96d000030805a0777b400c6122730003e02398c0028043fa40032080391d0005c080c4081390d0000d8800e080a6d50005a4806c0378ac000c32a4e40046080158302b320800607841400c0080003d262d34824ead3338010808007b500e2d8802e08030cb00182480f008007f700a44c812e,
  0xa0cdb8003c7ac94000180804e67001d70809808008dd100fa081862de5fc01080800599010f4c804808098f50005148040080009d019d04801809defc0050080e0530006d480040801d7d0ac5cc803c032c34001274f7c0003c146478005406e160003008001cf78ffc080d808009c7206970800210ef14003008009055b943c8016044e80001e6bd74400368e1358002c84908000885ed37000543048d80024080316702e38080060801e13016134806e08090c50031d88076035c4c0018080759d000324802409606c0168591f9c00380802353054404802808018772768dc800e08056ff01c508811808001b7080045d00f76901da08002ab0076ec81fe0829e610000d8800808045f7008bd880220dc32c006e0a90b80028083d80d0000a8801a130f240072028010000a04977c002c080655f004cc480520804bb3002d0080020803a31000af48052,
  0x8128cf00117880782f28b8002a8a97f400e408036af044c54806c15db640066080013901190880c00436b8006406708000183939f00054089ad4b00001880120542f4001e080021d145cf8806c0228f0005a08003b31e18fc80360800c0b21e7f0801a080078d0053e4800a08000ef04522880429e124c000662fb38006e080228700b89c811a036bf800660803dc10049e480969ee6100028080102b294720801e0cda94000808003f5098af482aa08003fd013f80806e355dec003a68f370006208007797354c4802804ac04005059ed2c001e0800337080045d00f141001e3cc83c00041c38e4014013987400122bd7c8010e01d0440010350d0c004808011d702ccf4806c021894000e08058ab0014a8802e080167500df74801e2f7c000072270bc400240899c4007414cd4c002e080015b0202b0806c,
  0x127a98000608f058900001480360874ecf0000e080fa02681400300806c050034a4802608008bd00230082e6083bbbb0000fc808c0800dbd012fbc805a0800a6705f888803cb4a9f000060b43ec001017bee4000e030578000c080092b00ce90800a0800cc70bf694808c02a0bc00909493ac00f60802e0302c7b881e44cdfd0001e0efa540042a3cb90000208002cf25b44c807e080e417002e1080180f2360001c080028371db58803643d4cc00b0080023b046c1c80ac080296900cb9480260838c650000c8801801bba80042080020b012c1480820800cb9472d408062985f8400362aa870006c28d7c8016008016c324b898800c063de00026dbd28c000a080013305d600801208031610023dc803c0801ec1000b04803e0893380346081ee1d0001a480360803bb90007b080600536100014539468000408550000240806ff500bb088020,
  0x8202c7000234809e275e7000360800a7b0552ec800409bf7b100000c802a050c58000e0805f990004fc801c0603cc00920800ed500431081140662a8029201d76c00083c99340004178c7400060212a0008089c360021408006b9009ee8811ad1e4c4001a2791f0000c0f6e7800300489e8001009ebc80092a3ac1400400789cc0024036e3400b60805dfd00c520803c1789180078080f91d002618801004cc38003209622c01300ebf4400f096c72c00080810ed900076c809a080735b00291080080804601003820802e0800b3f0056c4802008004935c58dc800c0801b370547dc806008017e10522f480907ca804001e0800e1d001210803a089ac5700003c819808367e70000e4816849910400420800b510075d880ba08010f102628c800859f05c000a06570000200800b9b11b340804e1b37340006,
  0x8cc99b00003880064c2d64002408006238833c4801e0f0838003ca82da000247a3b180052080061104ee7c804803132c037e0801979023fb8818c064710018c027d08003608000830f9e1c806c080015b080032b012a450020233ef4005408007739631fc80240899c89000034804e0800757144508802a08149b7002174808a1284400006080025700db0480184f2f5c003008009eb08a8a480160ceda80012080ab890085d4805a0b36a000540801169003a38801a080091d002044808e047c880008263ba8000a036c54000c0203ac001a080430f01052886fa080427d008bbc8062080028d03fa008010080007f0a11608014085a080072444374000a080003b08001c929afc1002a0800a490018fc801a080017561410880a00a62480050080017f01f388801ed6665400220800a31050778802c083ce7700008080226bd44400240669840020469c040034,
  0x181fbc0014411b84008808023c5040e84804ac93e30008808001913658808014044ae801020801ad7008ce480640804ce7015c24800e0258b0004c9f8bc8011408000971d193081400802089000a10803ab2b24c000804eb24002a96f058001c2644e0003e217f24002403b69c001e081b1790005e0804808005bf0c4310803408016b500121880140800d8b00b200804e0a14dc000408008c3090c3c81260827f3500015083d8080051b0593a082780800f170cb450804603714c004403f5bc000a08000c71cc7b88042080824900069c80020801a05012d408040081363f0000c0802624406c000c03b8c40028080069d0a70f4801a08005950079b8801205cf2c00460800a130aed98801401d480000c08001f3029798800a0b6364000e1625c8000a9ea4d40008080080f001c7c8046085c2c70000488014080083f6555a08012080149f0161d4802a,
  0x328f4000408045f7035c94805453970c002a080004708001330e0d19001e254e44013a01ac08036a0801d7b0031a480c6080e6f3000168805a0801efd00e5ec8078065b44006e082368700020881d80d3188006009b0f410000188050080275f01bf28802409f55000100806085005eb080200e4f500006a83df4002406600400460800049081cf080240805077000348809608007c300378c802c080aa6b00034c803c0801e1300115480288a2f7c00f0039d5c002601dc30000608015bb0228a48018081f8ef000fa480a804246400fc15855401ea080064d006ee8808a080102b01c8cc8036490b18001282a2d4009805e8dc000608294670000c8801e0801169001dec800410acf40042b15670003e080011b17ffa4803001b274010808015c5004174805408080cb0002d480ba0d40180256080a7b10010d4804208004d5b9a6a8802a0808c5d000ce48054,
  0x262c3c007c080065b00b5d4801e08001cd44fce8806e080f88100013c80040907bc001a831a100028080ba7f001620802008bfb610000a08040080033b0056a0801401bf68001c089e80001ad4ff8c009608036e90201a0807c08002b301dc8880144fdc000084080010fac22088058080316d010c68810e0e6a54004409653c00900f343c056a080061f0361f0800a08000e31aee2480480801499004e54801408000b5025564800a080078b0072f08014324f98007059fa1800901468c8001808011390011e88002081391900016c801011234400500806b110006a48004270d740024080363b006a2c803e0246c8003c1f29700028036ea0006e080562f0042dc800a080008308000a701d4f10012080d0ab0003fc801eabccf0001e080004306cc3c805c0800fa1400e44806c08171e500125c80168ab47800420806a67003c0c80063e26f8005a0807b550019d4808c,
  0x801c55013d54802401fa8c00181432c400228ecb60009ea83cac003c0804a8f0022c4800a0d84c800440207500196d259940338080b9cb0006348070c5925c015e08001cd50606880820802ea503f8048032080013708001670886d1001208000dfae709c800a080cbb3005f888038649f48006a0806a4b00209480a2080106900273080060800bc306abb4809208095b9000980801eb1d3dc002402687c000c080030500ab1c800a031230001e0800239080025900bd8500965c7bb800020800cb31cb92c801c020964000c08242e700018c801a265660003c080242900bf68808e0b2104001e081bb1d00033080322683f400b49709e40214324d8c036608007613aaeb0810a0521fc0012679c780004080016f08001fd031e3100420279b4002a0800d79003f48802a08021b300e334803208005cf00ad80802412038800060e0d2c00043fda340074,
  0x8d63c0162080cedd000150801818dc200006080810d0097d480020803ebf000b9080220800aed400bcc8054028a1c00320859a7f000040800c5791a8000a0806427000384803e0429b8003408003ad029eb08050134290005401d5b8004208072110110d4801885234c0066098318500002880301cd818017e08000c11a2944833608019b10195608152080056500687480720828a8d0005688058aa431800620892c4000c406c64001003bf94001808006b9046f44806c08000ad08cab4802c08000c504f7b480b41cabdc00d866fcc40018080260f06b43480640e2fd4004408244450000c480c40800d4f005994802006737c010629d8a002fa03221400081b3e84002e01aac0001a19d51c00040801e4d041e5c80420802f2707c9808032045b0c001c08028ed009714803208f38000520800313287b8c80c2144aa8001e,
  0x800a7b002fe8805a934a1c004408076550042f4801c025c44000e080006b08001910274b9003a763464001208392cb0001b0801408099410002788028080368b0098e8800c0e7ae000b4066378010e08000df01faf484b2a4c1e800240842d3f000170802a09c81970000148040910e3c00501f693c007e08044f900eec0803a080461300309c800e4df9f0001035d9300018087f3c900006080240865c80002040dbc002808063d9001374800e0800d4f0015e8801c09e970009251a20401e6080327b004900806c080e3c50005a88046087780700018c8048081b57d0009b4805008679ed00016c806c0802d070728fc8006297d580064080098f1104c0801a0800ffd26ff8c801e060650000a5e4fc4002c08006bb00259c81d20815bef0000c0822a0803ca70098cc801808008a500285480c40800209034d1c801e04e348000c08247d30001e0803008029ab033480806e08d560700001c8088,
  0xb6b18014401c870001608016b502afb48044080014b02f98c80280822d51000084806c041ab400b406435c02fa0dc45801988b792800260800c7300a004802a08020ab02d988809a7351bc00b4080f95f000bc4800e0800167748f3080720809247004c3c802e047cd00014032ba8001689216400320843d3500020880040252f00096080016f19f344803608000c10320b8807a080f4a9004a9c805808220c0048080103907821c80148dfdc4001e779b6000fc077e88002a080ba41003d4c80822d075000140800bb7007898807e080429d00fab4808e080018d12f150805008008c3582a3080c6022664042672f208010e0808fc900019c809c080dd0f00072480527346a0004408004cf01dba8808e0800ad900666c80369982b00018660a2000320823be700088c802a08065a100507880ac752190003001b990000808022db001c608004,
  0x138edc001408008e9002c2c800a0803c6b01224080c03546c000bc5141c80016290d240014102854000a0800a81016260804849f9b00056245f140046182da8013a084234d000194804e089379f00002880220905940054210dd403ae0800d01001a40802a080283d02172c80020b4a95d00000880dc0c00f0001acb52dc003a0200e8002008015bb001dd880945f9d600138080015d080029500fff1002c08039af00216880040807a1b00a89080380720e0001221654400240811489001594800a0697e0009008021f103b1c0800286e8d4015a01cf9801760800f4d00180481f208006a307e0e880160800281028a04803808006fb02029c800c2cd13c000c0800a6301267c801e08001012e4570804c080affd00403880a219a6dc00320335f000340c6be8006208111830013fc808a080094d062930802208121b1001f7480067234e00044,
  0x9267c004808020ef03b7cc800c08009f70d394480120807603000870802602507c002e0800107039678802408003ad0785a080080839f590006d0804c08061c700b8f8806e10e544002e17afc00036080015b02f5d4803805aeec0058080fb2d00018c801a08003c758c900800408051a10151988018303a0800a883bff8002a0801381031dac80b409dde5d00000c80fc08047a500156c801221bd60002608005bf0776b481125481300230080b9d100b5f0802422de18000437188000368ba124005608139670000b880407d74f800020802add00701c8064080146b225aec8012080008b33e4a8805408549bf0001b0805c0894b1700003880420817ee100260c80a004160400c8080052715c6c480781eaec4001202f890004c080e72f00370880140292f001c00dc8f0023c3d89b80172062c7c000e0804fcf00bdb8800c0800fbb014320805a08189dd0003348058,
  0x80074f00d32080c6878cdc01340801c4b002eb48036080107900d880801232e40c0004131844001208013c3002910800810f5e0001c080013d080071300d219003e086316d000154808442ec1400d0080004908001f71f7c65024e1f9258015c080bfad0021b080dc0807993000b588024b319300050cfeb9000760ecd3c003c08002c500edcc8008080de3b0005b4804621edf000020e08040042048ae800880800827016038805a080074b003dec8008bb6d3c001208000e508002650fb811001e0b6fbc001c1800013815a6c801e080305b00132080060806b5f0004bc806e0290c8001008000c501a5688048848628008a08001cd01f6bc803097dafc00fe080db2300155880d2080c75700031c80ba594680059a180000dd93b4cc0940847740020080023300997480300e2cfc001224046000160800679a9ca04801819b72c00180e9604002084f3dc001c,
  0x80056505178080c22bc15c004008004b1050cc481ce05b920000808003011df21080060ca22eb0000048034094087b00003c80080800151016d6c8018080060d005eac808408007f7002804801803fcec00e8080383300666c80da08078dd00062080e2080189d000ef4801a080dd5300011880300b4b6d70000088040080f0cb0001f8809c0800e6b0010b08024080007f05af1880420802ccb000ce4807808072ef00c9cc80840800649031224803808001df057d6c802e11f4c0001808001b112a8f0809601cc74001e01a808003808039e5027e08801e0c9a9c3000004811e03a5c000200800c770092008160080038f0255c080140800355090c2880ba088e7e300008c804808001a50b1b2c830408068bd01d25c801443d85400f4080136731b14480ce08002f905ff60802e943e3c002c081eb5f000164800648eea000160802e39005e8c806e028468000a08098090005c4805a08003fd17cd9080060802c4102118c80060801319000df8806c,
  0x800aa904ad2880240802f7d076bb0804670b69c00087c4b64002a080032b02378080460d4e2c001e09a6c8001216026c00a40801e2b0092e48316080047f21ace08006dddc6c000c04563c002c0803d03005b34800409ab3c900000c80c815130c00e8083f31f0001a4802a04ab08001206eb2c00140802a1300058c80642d650401040800de703fb2480940802d1d00dc2c8020080098f1572dc803608030d1001e5880180c6ec800ac628ef0000c08014b700ff488002508094006a2a55800020080417700754080840816501000718822e2dea8c02e20800191019c588022080030101eb4c801208000f114d7b0803c080039703118880482b9728001e087594000e8374700052089183b0000b4809e080013daadb50806a18537c00063b94300032080486b003854805208001a3009bb880440800305008200801c0804a030072488020081895b001b588004,
  0x25434001e0801ab1040320800e3d010c000a3179100098cb77c0000401d688000c3184e0000c89f268003808823800060801dc5004834803a07f51800c60800067080006d4cc0d5000808003cb02ea0c800c0804d9b024964804610d8f80054047250006e08005fb2097ec80942ce0ec003208006850024e8801c08007c39d2c90800808511ab000080800a08393130005f4803c9ea93c000c080017f06e6048008081c85b0017a4802808d5ac00680d0e4c0016082b72100048080186653d001e6098664d00000c8248d4c5b400040f2acc00240808bdb009da4801e3ac78800380807c07000548804019c188007808114490001f88014af17e00034080031d05bd8880020c875cd000004801e3987380076b5082400a8080050900444c826c080022347b64c803608024cd0657c8803408001a308002590174f10014080bfd5005288804e080a529002d44802a,
  0x3df70002e48bcac0002080051b007fd080300564d00016044a84002a0801cb70319b0803201f91c00fc08053230008bc80100800d6900a8fc802c0854a5700007481140448cc00d0080605f02a324800e7699a800060805a85008d44802e94d91000307ec150003c08001df080021d01acb9007a08005650214b480608f10740070080374f01005c830c080766300798c81920819891001038808c29431000600800241107750805e080008b02eadc801208001910c8130806e033bcc002a0805383006ce080402000003d826a0806608047bf0005dc8002059230004804cac000302b7c60002808002e303cbd0803e02cb9c006c3c5f0c009603f8f0001c035b38004a057734002412f8cc001803a414000418ab6c0084080019964cecc802693ab500070531ab000d4088b52300009880b40800a6f15a70084f80809665000310809a,
  0x80050b0060188072080159b02f394804e08000bf019bd880420232ec003c01b324000608000df144720810ab5ec1c0082080067f6bb818804e096f8e3000024801e02b530005c080108706c6388052b7273c0032080011916c55082e0080048108004d50096310006080138b001c14801a08b6af10000508064080356500499881d408328001d608a19590000ec802209147fd000030800208183a1000cd48094080020b99bafc803c0806a3d00c81c8030039a440014556e8c001e08879800360800097080028315e3ed00240c452c008208151c3002df0800e089a7c000a22f440000808075f5004a30804e095f1270000148072033370004608001afa3241481e6080108500afc880c60802d3b04ffd4802c080064100aa8480300535ac0022053b50001408015c100ac788006434a2c00a8b5b4fc00181d3f540348080e4cd005af481a2103b780026080085d0bc6b48004080359900d7c48032,
  0x810d270028ec82401194b402a20806fcd0006d08040024ab00006080badd00036c80bc080103f3959e4801c08001e74707fc80080803e81000ac480be0802a13003a68800e02a40c000610ed400078127810002e9e1ce40026030d28002e08020fb000ffc803201f8080022080014b0268ec801e8354b8002408006c5002ca080a408047a50125d8804c0809fa3000240802c08f8e8003012824800720801bef00097c802e0b5248005008c427700002881da3eb13c04686ab194003a08000494ad5d08026047f0c000a622c500006080066506cef480068e0f08004a08046a9031ec4803c08092bf0059a48042104848001e43e4b4003a08064f9007b7880240800359009f3080320227e4004c2ad80c001208002810088b0801e09e0bd700000c80a40aad2c0006081268f000e80807c08000614c76288024d173c00006080587b0029648006,
  0x83fb8400c404d85c01440809de700020483201e554c002a0800d8102f710805e080185500093c8026080fcfb0003f8800c9d6eb0006008125ad000910801c080007102daf8809008008415e5fa881020942bc700003c801e08000b3057fa8802005984800460809c110003b4806e0808ac70099d0817e5c5f140032080017510d6b08058db10e000961a26bc01560809feb000678804a0802b5500070c8006c5e118005408018d700d640812608050a10363c4801e080727f000328800a03e484009e19a48800a0035a48002c08052810061f08036025b8c0046027978002c31220000123cd46c000c02d1fc000c0996bc007808001f31448ec80a6080062f0031b08018226ec0002c08048ef0005388016080be8b004bb48066080001118def080fc0734b800742788f000be0800cf704f95c8008043c0c0016134a48006220000072043ac8010,
  0x80120d019fa8804c08081a7000270801e02b98c00064f765800b697e23c0064080357d000b3480ec080b4bf000cc4802208004b1004518802001ebd8003c08006f7006c40802223a9fc00740801fe1001264806a0800449415140800c9370680056080223900d724802a0800c77001298803ab3670c004a080b6e3001be0800a035f6400b00805dc70039ac80ca08002ab6246488002080b495004ebc802a0800a3900d4c0808a0fda6c008a08000613657688052080189b0074ac80020800551014b3082582528c00244050148000e081bb2d0011ec801e0c1120002213efcc002a0800fb5007308811c3bdb9000be08d9cc005022d8fc00160800161190848800e08006ad0595348028080044f008f04804e0800617069cc0800c084a675000318803008001b7080069d00a0f900320f4d74003a08005d1050730800e0bc2c1b000004807608002e71a4df880020802db501196c801208002ab9758c08006,
  0x805e3101b9e080180800d03001790800608016db088f04800a080202d0152708008080041b02aa00801808001e708006cd00f3d1003408003e5080040f005b0900aa0805c7d00a5448042641950005a11146c00962fe6d0030401a898000c1c9f50011618a47400240806011000f4c809c467294003c135124002438cb9c002292ade0007e080033b00828c807208020ef0009008014080019132bd788022394404001e982e180074080006548a2d0808a801f44002e109e0000a435642801ce01ab54006005880400522b2b2800140c4f30001c080009d1d9b3880a8080c1c3000c1880723cd70401107842dc00880801223049c8c806c080036d08c70c803c6b690400421d72a0002c031b68003408003730041a0800c081f75d000318806608018c705a66c810a080038f080052900e589003c523910006c252ae8005e0801a6b00261c801a,
  0x2507c8002208007c9008b8c803021f624004408000c108000e3023d75000432e284013201c170007239c7bc012e0804c6701b550800602cd940034080281b0200348026080fa7b000b90801e0800e59008f0c803a0ebec0003c080033d0134b88072082253100018c805a0801cb504bf90809857f50002168d2a2c01623b58b0002823bec0000608029e3001c2c800c080bee70007bc8014085b0910001cc800a0385e0008a6f8cc400480800d4f0129e480688c0b84001016038c003c100e3c002a042000001a08042b5014ad4803c04d6ec002849bd2c00b60801e01003f9880d008003b9013f0881224fbae4019c10da24000c0249fc0020080023302149c804e0803cdf0336b880ac08015830bbb9081aa0806053003ad480540d4e14024c080254b0107dc800636c7b000721ddb4c00020800329057e98800612488c001e,
  0x258f000140802ab9003ef88022080050900894c80ae08009a3086bf8805408000a7180c008006898b9c000c08017cb009894801e0bb9e00012049254000c23d8f4000c080c839002cdc8002082b97f0004e880f40846051000060861a12a3040030080e7910023cc8006225440001c01a2c8000208113b700178c801008073ab00021c80180ac08c001a080017f4e34008046081ae9d0001a480620800a319f68b08028029be000e04a2d200016656c94000645af380008357fe800840800209080025f0086b10004080195b0271088050b64e380004080008308000b30698a1005c0804c73000a28808e38850c000c1ca2d4001e08013d50ce178801a0800ceb00535c80120800dc9001b2080605083a0002801fd70008009c5f8f000010834608077a700a6a4804e54469800c208454730000f4805808000ef03d20c801408e128700001480904a8d4400640801f49014f94800e,
  0x801bd1009b28800e08000c508000f1456255006a080060d0becf881040f587002b0027f30007e024b04021808016f70015048016734d4800742b2070000c9f43b80066080032905b3e480521d35980008153098000a080034700b27480060800581004cf8801a08035b700bd5c806a080110b001b3080d408412450005a880582d1e78008608228a90005748018528034002e08001a308006cd0098a10042019f1400206e4874003408062fb0051b480d20a76d002d808000710382a080fc4d2f78004c02eb30007a8c5e44002e080001d0e15408024314478004402e9d000de287744001e2afb08001c096540001e08000e3b8569c8002020f0000c4a328e800c80835adf00048880ae081b3a10005e480401224b4000e080033502d590800c02e3a8004e1a545c005808041cb01a9dc8032080145925b95880c054f248001c,
  0x835f5d00007080ac09cca800260499dc00349a58040008080483d00961c801004e774008c08017d501b41c80ae08ab80500002080fa03785401880804a390030c481ea9c157800c608a1ddf000024802a0802a2508e1b8801201adb4001a884330011401ed78000409fa200002080424300114480040801229007e848018100003d080007f07cbe5000e0800d2d002d8880280800139080043f00da89001a082af79000acc807c1a90ac00420800407005a4880140800fa328c8e082200801da70931e081fa08005b300589c81f608001670738c08018080a12f0002108026082161d000094802e04afe800204096d8001e63bd3400706eaf8400200800a61102be480a6080025733ae00802a080044f16b60c803e08058a30063d0800a08008ad08fcf480440272d4003a080013d023be080c6083b5a50000cc801a05d46000120453c400129c2ea8004e2fa784002844036400a2,
  0x80771b00b144819c080061f0075848168065f4c00060802c69003b40802a080016f00dee4806608016ed0602a0805648316401c208002411cd7d080e80800a85430260803c205ff8001e50508c000e08100a30003508012140b24004808049ab001c64801c39609c00080802b8d00058c800c14dfa400788362f400100809b45008f64806e0eb1b0002e17787c002417cdfc004e08c0c350000308258080170f000de080de08001753f4fbc82ac36960c000e08006790037108066080114700bcfc800402505c0008080039706e72c80460800029100ec0800202128400420803aa905caf88054023ad00100080015d013bf0811c080ad81004a688028200808005015956800360a9774002e87066000260a381c0030093b8400160803d73027af8803009dff8000293f86c0006019e6800601a08b800a80a34dbb000008803c,
  0x8b6db50000ac8046080009d080013d07590100060648840012d22b50001408005d100900880ba2a544c001e08002e702ade88024b1fad0000a0802519006054802077e114004e3cab4000289948f000660801d69001df480082adb7c006c49a1dc005205011800860b5a74003cc0cc5c005456e01c009c331e4c00f008001cd0422ec81000800cf1003f84831a02da60025808000c70d81708006097c34002206db60000e110a8c000c0803e05000604805e210c900008096b60006a1899cc005411328c00a8080065501cb9c802c08041330035ec80067b18d000400800cfb013c50806c080062bc5c9588020080475d002728800a2c328c004208009d901914080120ab673500000c8078083ecc500036c809608000e901ce00803c2f2ff8002c0804325000970800a72453c004808013ff013c44817681a7600066,
  0x3945c003c15e43c003208007550133888018082a113000908800c08005cb072880804e0802b33025c04802208086b3001da08026086bbaf00008c801c080062b15a854801808360850001748030080cf1900830480020801619097f78801608058270002c480240a53fc0012080068305fd3080849d6ae8012008008e101738880fe0671e4001c080c9d900030c837e02bb180150a31628020c3accc00040084ab790000c08014465248002e0800d3f0073ec804404486c000a08002f50bc2e0801414d938001c08015f70614408026080efb30022f480881aafb40032080d715002f00804e04d08c00960801945129688800a08008530026f480240801aad0051b4800e08001b7009f4080060804a230054bc802a054e20004008000a70436e08198081434b00027084b6b33ed4000208007db51a54080dc249708001e08000530800061200bd5006e01b71000181a974000400726c0001a,
  0x8000a703c2f0801c080000b853c9880360804f91000c3c800e93b3b000ac08063b3001338802028a338000c08da693000080805e08087c7003234801a0322100028080118101cbc0806c6373c803e03582080046095394700000c803208006ad0bedd880b8214d58003e080098505f4c480220484c800b002eb58005808004fd018438802408003a9076fb08056058a84008a545450000c0800aab0175488016732f3c00c8080375d000f348070080006508000b3029725001209d8caf00001880420a3d640002458cb0002a0a8b14000a0864d8d0000488006044f040072080065b007cf8802641d3a400160807e6b0072c08048082eec1000090800808024af02d760805a080a2310007b4802a080047f006ae882c212e90400da080112d013820805208000c104b3848014255f1c004e0801fe70c720881e609e18c01c8080001d08004090ef7f500340813a17000b94800808003d100526c8040,
  0x8023c504dfb4801e027cc8000c080038f44d5908102bdd7a40034080006510179c8002081fd030001008060035ec0002a080374900071c802208045bb0211c886620852c6900011c804001bf54007e08020510835c88024080062b54d8608018296e50000e08bf6e700001c802a080015b08001a300d581006c081aec9000328800a082b7ad00045c8006180558000e58bff4001c046e9c003c0524f4003c09c6e4001208001df6d4d60800e17432c004e01f748000c08005f300515080125dfd7c003c0809fe5001c34803ca96b04000a081df9900025880aa0989c670000148118080014b947c1c8002080010f080051100fb21001cb088a8010e17a264067a08259e10006f8805a08008ef0140848036028c88001e080cd9700115c8016080b07b00063080087892c0002808c3035000030800c2cee18002651da3c000a08018fd000d3880b6086549700004c800a0844f0f0001388044,
  0x810bbf000b58808008003fd3504e8802408004492f4850800a080359b00042c802c05caec02be0801ec5002098827a08036e9051fe48002080b87500055080220801b0505550c801e0800b474e585080b40804243009138804a08000d3047834801008003710473f480600579540026052598001008029ab057bb880360ee1ac000e0800107052100808208000f10eca0c808a08005f31622b88002081037f00013c80280241d4006208004e1055730805e0800e750145ec802616f438000601c324002e4469a000da080e1710025cc809c0dc1d4004661f3080006080062f0029dc80360804339049ad0846e232d4c0116085a48000411dea0006208010c9012be4804c08206350014f4804236378000e018b540009008021d704a3e0804e021944001608005d5003348800608027c10040448006080121d1502408038080c7bd00127080540801e2f038fc8801e01f9c40006099520004e,
  0x8048470316d4804e08000b5016e3080260800683080079d002ced002a2fc1b0001658548c0026110a88004c080588d0125a080680ab1f000a002523001400801981000bb081c003723002ba08b06b300001c811a08003590795b880360800acf002824805e080037108a60080182119b00020144cb00004071bc8000c0bf13000120808c170002648018081604b000e6480320850f5d000148802408009493aacb0802a08019990233d4803c0dc064001c87f0cc005a0802a5501f3f880860808b2100020c80160805fbd00a68080240800d811227a880bc02914001d2cfb094001806062400720801ac90011b8821010000951b5b988090080585d0032888168080009708005ab044a19003238b07c003608702cb000068802a0809a13005dac8036080526100cdd8800435d060006838ec90009604afcc01321d0900002a080684d000b2c80460809095001c20802a2f2314002a,
  0x32aec001e2ec9480024094bc0900001080220804d0f0222b480380ffb6c02528aee78000c34c700002808010bb009c30809c080015b337f98800e05fe84003a080074f00d848805cb1407000940803e8700289880f2083bea900007c811208010c102c700801a0802ba909692c800a08000a72ee5b880ba02b23c00080814107000224800408713890000fc806604d0a0000e060d54006485b00c005c080033b0055dc80ae080059329e9a880181a2df8007c08000472f304080c60c1ee400440800a8500b06c845c6ca774001008f052700003c803201b1700012080bd8f0036bc802e080040f018db0805a080848300fe64801a342ad800de715c0c00102506ec0038080db6b00037c808808011c5474bf4801821888c0006080011b09c9f08036080078b006d4480140d41bc00220801d2301f458805a02e4f4006009e28d900000c8012080f5fb000180802a,
  0x4a0824002808001bb08002a100daf5008616088800ca8f627400420801e2b041a00800e2b85b4018a0800fad0eb170801a07fa5c02e202f9f8001c08022e1008ca08030b36f40002c360e080016080673701e51c80064a1e1000080800305016fa0800408099af005b08802008016e11d2b88801c080021d0c37e080240800047080037305b969004208009f703c5c4803008000c149b7bc8024bc162400a403d984004e080002f09008880182e7a880058080149908f6e8802a117414001e080052917da98802608014d502162c801e5cd49000d008000670d42b08198080011b01650081dc080661d0003b8800a080247900f78c80124d1ff0006e0807dd5000274803c0951e0b000034802a0806b75000568817808007459dd208804803433802125a71b4002a167ed0002e0749dc00360800d0310ba68800e211e8c000a127548002008009c700c698804edc2c440054,
  0x332814002c114a6c00760675480014080002b100f40800a082ce15000654806e0a48d0001631cb9c00aa23aa100070080357d03a410815e080c895003bcc80ee0800985630b58819202132401fa03afc0003a080082903141c8038b9f4a4005e115fe0005003530000280cfff0002c4e2c68008201fca4002a08000a708003010549010018035fd00002dc08ac00ae142f1000120785440010080aa590013bc800608002a501ec6080c206033400045714f40084809b8c009e0801675000df0800c8d7648007e0802a5f096f8c812c0f2ef401a80a6329100000c807e562f9800680824c8001e059c9c003a1230780008b64b080048049e3800d20808f9900120480481b38b4024008003cb015554801c137c1c000c08020c500542480181959fc000e083006d000188805a,
  0x80307902d5b88006124c4400181ef72c00380802f05049fc4803c12ae14004cbef53c007a0808341013d4881680333b8003c47b61001f2080028100652c80340a4ebc0096478938002a0858c3900006c8006455088001e14661c003e0969cb70000208052080401b001104806008c499300003c8018c8fe5c004e12333000780800599059e808030080002b08b56080080801d89163d30807e0800b6500f0f4801e080008b080061f03f809001004d8c8000c03e16000249fba180074081c4330012d080308887f0004c572388001e4d0214001a09fd10100000880782a17f800c406b670013a0315dc047e084db730002a0805003b780000a1502dc002603d06000820e6f1c002608005030037f0804808055c9000d4080fa03213c004e0800119024bd0801e08003d1254f7c803252639000300562d00082,
  0x10a634006e1404c8000a08004bd11d60c8026021778000a16ad3c004a021350005e0801df5015d14804a080245f015140802e08064f70006fc804a0710b0006c6fbbe8000a080022302e89c805c080ed9500532c80420804d9b000328817403b9c0003608034190004548040aed014004a08008ef0065c08010499860003c08011471efcd8808c01e490036c080aced00126880d6085467f000054800c2800005899de4804e699d98003c08000e908002870a356100060812e470003b48056348b680022a8d26c007e93cdf8001e9570cc000e08e6435000010804e0800cf17ec61c800a356be00080129760001e0806b05007c4c800a1a5d10001e68ba640030c3c144002408022c004e08185690002108014080051b195ea88034080eb61004980807e0805471020b5c803c0575940002080a59700cf3880be041d9c00b40f71dc007e,
  0xcaadc000aa20e8ac021c0234a401d4080074b3fa3b48046080014b103f80829017816000100800e1d0077408026217ef400580819c250000b48012060660000c0d48c80014080726700a460805e081a8090001d4801208001b1073e00803c0800653045d988056080bcf300029c802a0807d1d00ad98801608043e101035c800808027a70520e4802808011f50016bc807a0254d8006008012bf05b6e880be10db5c00ae118c500288080351d000d2080ea80a414002433516c001810b90c000e01c0a8007e08271a90004b4801e5b6f40001804b1300060080625f0015b082680800493269d00800e084d55100004c805a082aedd0006d080124929340030080763f006be4801e0808f83012bb080220801cc910f5fc804408500d100028c80605ac43c0072059500000a1af814001208001f7082ed88014312d6000ac08000ef02548882880801aa700151880a2,
  0xacd94400100801c4b0a6fbc800e11969800660402bc003601b190007c08011810b86688008103fd8000c66f130000c080074548fad8800405a570001a080244d04ed9c8022024be8002a08057e5003d2c8020ca438c008e4944a8002408002dd219c608002080fc730045d48012a49db8006408408a10000f08026080265900086c800602dc6800d87f848801606d291803a8080227f00169881d01bdef80070081489f0022c8802c024c400060080052760940080068fcc44001c08000530da1e480060c831000540800c73002dd8803207d0bc0022183d2000205a14e0001c0808d0d000af8808a0800b1b04fe0c8002046d30000c10ca38003c080010d08001151261410076028464003203d9d0001c08003b908590880180800133b90238801213206c00d402410c0006080a76f000b9080720387c40046,
  0x8008c32679188074080074b00cfd080c627e8ac000a080008b08000e30dc891000619cc440018080157d0058448092080240b00ab70804c0533b80068c79708000605e894004e08002d7477280801688ab4400140800ae70059ec803608029d50359c080f674548c00220800ec300231080500800dff004430818c08022a3000d488390080f69b002de88156080ee73001e7c80127014c8001c0a61d000c8dbbd20002803b010000c01ab3800020ed3ac00400806cc70002dc805c0800493243d948036b430d0000403e748000608005b30027fc804e080293f000ae0801208230e90003fc8050132dc4001223fa38002a080645d0013c480a0083e14700003c804e1484b8002491bc00031208005f300585c837a024fb800640fae6000020803445067954803052fbd4002a080201b001898802a08002930340fc801e0810399001b8880360800c2f0f487c8054,
  0x800edb003d7480560802795001180800408000e90307f880aa080016733f8bc8022080684d0043e080661287fc000201bbf000640805029000a3881820803e2f00055c84500805cbf00037c801c0804f85026e448032081f2950000c880960803d850037dc800401adfc0054080169f001104805c9a97b4000442e27400180813913000444801e08002a5854100800c080179522cc9880aa10066c004eb437d800340800e8f240db0802054e830003c2545a8006c0803ffd00190080184c4e300058b645a00030080189b0279c08012081a785000d2c8024b9d33c0056a3c118003a08037490253a4808c0802db301be4480880801cb700342c80264541c0003408009231a9328801a19c8640084080c86b00020c81540800b111ab32c854627b7180032082063b0000c480100800b6500669c801e30373800240800257017fa0800e0349e400661fe2f8003c08000610467808004,
  0x457b0001e0800a49007fd480208f8afc0006141ce80054135b60000602f06c000a0882c00020081a0a500010080a0080101f1209c080120a878c000e08003d16bdb8080720803daf002704809601aa7001720804be30034ec8188a7ae54010c080521503368480680808c53002984804c080082700aa048168208eb40048a14b04007a026858010e08078770006ec80fc080561500f29c80240b2534001e195b90001608112250016d4804e250788000224b8fc000a08add830000308030080001f21e0d0807207e51c000e0772f00004128ad800c808080950178788058085b97500007881b808018d100147881f208009f7058bd4807e0f82d8009a2b12140042080004f080006d05c88100120801b2500e51480420b6ce800507b23f8001608667db00003c8018047f6400121373b80096750b6400d41c241c00dc,
  0x8033ad003acc800c080a5a9007b5c80180831b3100073c8030181094004e080c45700165880300800d030116f8802205e41c00742dfefc000608002330df2d0800a063c3c003208001eb90a0488136354b0400b408013690793a4824ec7e0c801f002a91800321c3aa40036080132d019c488018081be2d00023880b40801f490011208006151424000a080080f050e808026dc8cec00880391ec001a15bdb0003008138230001108028080beb70005408012080094f14a654800c0801e2b0098dc800c90b844000e08016250b4c5080460800f25002124802a0647d0000208027ef0057ac802ad33258022e04b37400520804adb013cc88206080061100c05c801e134150008291016400022667c8004008001fd029f5880c0081a251002148800e08214cd000074806408007cf00222c81f87bda94001ec45198001a09fab4002408000a79ef96c8016,
  0x80010d0ca104803008004cf93bf34800e0802cdb02b7c080120800b03069d94803008026cb001054801c0800c072e66bc803608072e30011b8868c85ac8000063e4a840010021e9400182614ec001e24b98800180368e8005c0800049109000800c030a58000a25983c006087cf0c001a08040a90003e08022080006508000ad06696d00200805c870071fc8022080bff3006f4880560800aab90b29480360811d65000d00803c084dbc700009880b20600b40014085b5bb0001b480062227d000400800337039e10802408003133a861880360875f6b0000cc805c523e8c002442bfe4001e080b76d001180802228e83400ba0800209039dc88084080ea2f000cc0852408178d50002488016b7456c0018665f340014080037303692c8028040884004a21c9d000d2080021d1ee3b4805e080ace1008190805a0801645176dfc801204b16800360813625001f4480d808006df5412e48008,
  0x804aef0085f480363e64e0005e07fe840044027f74016c078d7400380253dc0288090b32500003481e001ca4400ac289524006608006d9013320800608000613f63cc802a080025f0800503006cc100320a8f3400769cf510001a081e9550000d4803008070cf0002b480160863d79000270808c08031670038f8801008002b3015b58802608017e9025d54800a0800c2f01000881083d3578002408236150008408006080760300023480860801f99071a5880e80de46800480be998024027a3c800025da084007808014bd00e3448040208aac000808498c002e092487900001880380801093177f58801808000c106a688803c08016a9001690802808007bb004f80815e15bca4000c16984c00540874340102082149f000100803008003290065e0804e08051490031cc806ac7965000c80801c2b0012e0801e71a9d40022080006d080023b03ea6100060804d9b005814806c,
  0xd9fd580018096966300001880600214380014c2e7b0005e0805e8500141c80086076c4001c4dbdac000e0817e37000350804c15832800ba082959900009c808a080283f0390f0805c080147103a4c8804c080041b6bfd008044d0fdd800100c3d680014096a2bd000010802206321c00360804e0b001f80801401ba48008a08002bd0b002c803a080259f0a011083360810b1300029482be0824ac1000a988008081bc91000f28802a0853563000034807e080295d002c98801e93bc740036080089f03116080780803079034510805810000350ab540801409132c7000028800401f890006e080c893001de4801008041f30007bc80140800287019d0c80900aba6c00100d44cc00020316e800580396480002409f04004e0807eeb001bf8800a080022d43efcc80080c1d84002e08000250d96c880300984d8000808001eb1b79e8801e08e1ab1000014807008032d102e6a48020,
  0x5c7d000d82ad340007e1d966c013e2152a8004e22f90c001608016f900a800805608049370030f4807c4714d400062350b0002a1000013080006b8417650030ce32bc005c02d01400040800b15002424800e080116300194080be02ee240054082d65b00006c803008002593144e4801e0803e2f01fe00802c08038990006c88180027ce802c20a843fb00000c8092080028106b80081ec01f95801242db0a0001408520a9000058801c0801a35028f8080380801693225a90802a080042d014014805e0800097210000804a03100c003c08023c90009f48010081cba70000e4805408001150800337020c7d00362991c0000608040f900267c802a08011a71a14e0800c085c68001ac4da440054081dc4b0000ec806409cec400ec0fd01c009c0804be50006c480180804459001cc48348080108533466c81386c6f4c005e080065511a8e8805a080092f02ea1c80f6ccb4d80030,
  0x5407c009a080021d0108c08056062c240036297ce800840801d9902ba208018080914f00245081f8afa48000420ef47c0130080031300be748036ce82f0006e084281700004c809c0801db7048d7c801e08033b9054e6083240800f531545e880160800da300e6c48030afbec4001e08000df08001eb0ada91001201d1b4002a03859800325ba15c000c36aa3c000a1572a800b4080139f0748e080303ace0000080807fc30135b081480800095026be08038081c5dd0001108022080a70f001584807a08251e90011a8801608018eb1081a4800803f674010e080030509fa6080cc080040909806882c4080ef9f000ac0804608000e50152c480129b073000123e0ed4001a137c78005a0800f291fce5c806405921400540294e4003e0270380028080250100223880140744a00016080042700ec4c8006080080f8dda28801e0ac197700000c8084080812f000a8c825a,
  0xc369640018080cbd500028c809c08002650374ec802a6dd42000e808001852a2f70809e0971d4009642d5c8004c1f5c300158264a60015c083d55f00020881800800223390a4880401756c80018080082700256880800800d3f002be8807c08003477210808018352290007241b4340066080564d002a60800812ac30002e0801357008a24802a08000f1105ae080360802dc708a5f48006081257d000708800e4edf6c001e08008dd43f93080ae080cc0d0075ec80281af3f40188080bd67006e8c800a283d40006808020ed008410803c086ee9f00014880e28832cc000814c89c00227c13a00096165054000c11f3ac00560a5910000a080047f00e484803c08024d9003cb48066acbca8000608002690432fc80c8024c8c0028080152500375c800c22a2a4003c08010f10232bc806208004c10038a8806002aa8800a8080748d007fe8802a,
  0x971ea8002e08004250e5794800c08002954cc584805a08005659a5420805001e280001678b91c008a08001c901464080120314c4010e080326f038d0080a2080043f00d3a4800208345650003f88024080189b0019108016150e64003208010a5037d2080300801915004a80801e0801087002bf48004437d240006081ad05000750805403c2e800321885b4003a0802a2f003930825203018c02f40fe574023a0802db5010d1080024172bc00100900e4001a0ad044f000008809a034974006e080a56d00018880429590e40030037ccc002805d93c001a14cd20002a080146b000ba480280801fe70017348026037010000c080368b00ce6880160800821020b44803c03114c002608007db0c2b788022080057737a7cc80600800ffb00704480020800623013d20801e08b4f0b0000a4802408031d500fc8c816e0800f0b001280807e2c1dfc0046bde0e8006e,
  0x13169c002a08047510037a080520800167191a3c8050080004f08001152760c5015052b2bc0036080051b05e7b081008d2d30002a08003e5042b1c802c048914006c08030850089b48154088e811000114801e0f68e8002608024dd10dd4481980804e2b002e84814408004cf21b714802e080610f0035888018113388004e0806dcd000b7c805408097b700e94c80fe0813f0300092881320803023005224802805f7fc00240804e17000744805a02dac80062083a8e300004480540b54fc00588559e4012e03c4d000660800949004ab480303da24c000a01da300066080653f01f01480060800259244578802a080146f057c3c806002cc1c0006080008b0800191022789001a080fda90019b4805e082aa19000468802403b4c000ae45006c001e08000d3080026b01f4e900240800dd50664e080180801c2d047070806c0800b15175fc8800c080d069000240804e080813b001e6c801e0830c29000558804408016b5007760800c,
  0x59d59c000a08010fd02764880b00251780004239640005030fd6000124709b40036080007f08003b3020bf100361f2a94000a3abf90003c5948880018080021d06c3788032080031d021e54802414768c00e209541802300596d8004c0800c2f3de78080a80806c9b0054308270077850006e080452b02fc5c808a080044f0060e0801e0301c4000c080f5cf003ae4802e1fda9000480804a570005a080aa0846c3300010480c027df340066cd47800018080134300fc708034080ffa9002328802608011f500964480280808fb900cb64800c0800a9f57c024803c08030d700a79480660992d001200800035046d70c06284e8840334099aaef000024803c0802683008f7c800c31a93400020847cd70001f080340800283018a088006080473500fd5c80360802ccb00135080440800611026a68801e08173d5000f7c800c080219700c17c80dc0a0f51500000c80062f3550009e,
  0xdb4ca400c808009ef0031fc8010daf574001e080a355000f48803801f2c80042080116900ae74805a08003d7008020805e080100f26a8dc8108080016f01c3d480202cb6cc001c080246b0b13e480184e651c0062215f4800221525ec0038080047f3588ec808408007cf01d8c4804808023b1001474804c051e640066080d6e10002b880960809d5500a6bc80bc58ca140112080c10900045080140811bc7000418801c14a93000a2080193300261c8024080120d000ec4801817b8cc00240800359008a0c806e1d1730001e08000a33550fc800c08b2e2500004c814208006c50d954881fa763b44005e08003a118f0a880720804c1b008fc4801838a5dc000208044a10034f0801c081b2c50000a88002909e540060048c4c0052d3857001107c421002c41c0d48007008042dd0121f8806834e30800340800d8d0d33b08002080160f003134806a65ec98000e,
  0x820d6b0013f8802a01da3c001a08009a90e46108016040adc00086b8b2c02a6080188f0246288240a3f508007e0f1874003a874d880018b4a9f8005a083dffd000324800c080d9d3000a2c803c5267340030065a3c001408a86fd000034802a22bb08001008027d1000e88818002d798004a01b7cc00181fe8bc004c0a1634008c09a7e4006409723d3000024800c0832e07000474803c085419f0000b480685995f400120800bc302f498802e0800a970136d4809608008270064e083620654d4021a080384701a32880063d43c400023b6438002a080156702887c8006b560e800180802e6f0280a8801e2c85640084088207b00009480a0374e8c019a0d1870000408001c908002ab01ff99000203875c003c08030fd0220c48028081d07b001be48030870354001808010af236c1c804e0800049338f1080ea08220030001d480e4,
  0x811659000568806408004c70d1160805c08006c50f3c28803c057cb001084f9d6000540808d79002c68800c08024fb00bfe080d20f5cbc002201c6f800781b81a800440216800064132cd8003802cb5800360807b7700451c804c08002d70083ac800c4ae944001e080051b006db0810e03bb8c004e0298c800201a84480096045e5c002808058bd001374813a0805921000478801e01a14c002e08317ed0000f080aa0800bfb02033c8172080017b00ddb8818608019a90012fc80b44259640020290a1c00480800a3122c18480b2080040782f0b0805c0803fdd0083388030080016705a518802e081763900273c80361599f001dc080243d051538800a08077b90002f4801401f27c006a0809e33002568806809e3f8002e0807cf700168c804a08006a1012b78804c0815a43002bb0801a08053fb000c1c80180350a400123aaa58000a085c3950000fc810e,
  0x5418c002a09342d30000188066083cf070001ec80bc0800b3f0014cc80160800119026dd880243f0fc000260804fd9013b2c80be18cd6800240800469843270801a08ca3d300001480180803d9d001ffc80ba0800eb7003458802ade23540012072920002a08184e700013480d801f15c02b60806fd70003f0803c080025908005d100775902be080033b644a84807e0804ed7009600803c0800067033a6880140713e0000c0892681000038802a9f0544001c793b0c00420808717001908800e08025d90087d4801e0801ab103f86080128691740012d0a8e8002408102f50019d0801e0a4ec4002e08005570081d8800e01af6c003625f2d0000a0806a7b016d34805008003050163f4800608009eb03eed0805417a6280004080017b08004d5009e4100ec13c2f8002403a42000120800b65bd6ff4801e086805d000040804208107d1000bb481d8484eb401760802f5105156081300801ba700b640808c,
  0x3d3940006080024b0aa020806008007ed001ee0804e080804b0016248034080510b000e0480bc08055e700052c80102ec10400920800871003ee0805e12ec3402e806123c0006290c5800140815115002ea0800c080493d005cf8801808489df00005880302219f8008a07b0340028044a0c002c08044530035b4804608447bb0003f0806c92872802880800059080006d2edf8900b4080008903a020802a16fc5c005608001073c9aa0801801d4d0002a0b7604001e07dea0009c41246800521365fc009e0800d21077768806c080044f0257508126080c15b000254802437c82c0066743650001c08001bb049ab8801e0800fad002b4480660800137060090817499c408006c132bd0019e10000953f4bcc80120800b1107833080140801633009388809c08007f7002d708190080a2b30001b080ec080064d503348800628387c001e0806a4b000370805208002dd01ffec8030,
  0x8000e502daa8814a08186590004cc82080801b83183e1c805a1f5ba000080808fb30001908016c364a40008080088300ab2c804601fc98000208001eb0318c4800a0800481b63490800208004c1778714803008005e70050e4802e0803f7d007b9080f65c2f5c007e046a2800803df0d800a20801c0900517c805a086fd5500005080046943c80018064d88003208022db13e9a48028096745f000024800608007bb002e08809c08002ab01086080680e63f0009408219a70000d8819a0894140058080004908002c5060b1d002c08027d100103c801008000e908019c83ce0201b000100800071094e30800e0826b9300040c80900808c3b0023e4800a081013b0049808114080158f00127881022a8bd4004408006bb0440d4801e106f3000780804a1d0145a0800a052a1c002008015b500523c801e032a10000c080ab190065d88006080464301aaf4803c8021a4000c0806d0d00de4c803008000a71f12248048,
  0x800abd5fc76080122fc21400187fb90c00120800035046758800808005274c7ba88036d00a3c0006044ea0000a07fb3c002c21e5dc000c14653c00300800557134a94800a080bdb30043c8813eaecedc00e610000a31f86a0800c080036d2415c880b2080975100b8ec8098029ef40082081fde300015080625c245c000c082eefb00010c808e08007cd002028820c082f12b00016081d80a34d000ea080195b0021548006080019908001e705127100500802c4106dc90803016775000040800b7b0fd7888002080015d03000480b8080048b012a4480180800b93736e6c803e080024b0153c8810c0f4d70000608826b700002480020800c0b7a51c0802207170c001a230a2800040824e750000c08018080022d1dcc10800208028970021ac800a080006b0a78c8806202d65c007e08054df00375880420802e97000b2c803a9b7cc0002c212d6800660804bf7002944817a1000bb90020388258,
  0x80025708002690212b90030ad371800242cd570001409e0e9b0000088006067f1c001803ffa4002208002770090788032151da40046494838001a048e8c007c0f599400261cb880006602707c008e1669c800a808489cd00037881f208705c70000b4819e080004f65cc58820cb01910001608019c7001be4806808008ef00cd948030084c6f90000348048a03e1400b8befaac00500800371c58ea480821290f0000e01ee8c001e08018b900113880483c12f8002405b9a0004632b2fc000c11325c003e199ac000601d740000d0080074b3ac920802a08077c500120c8012080f49900091880564fd6bc00f602cfb00022028d6400120800199098388802a3bdf24004e2f8008005c08180e5000ec0801208636f70000bc8250179a0c015c02550c0152080079f0128e08258ca14d00028,
  0xa0478d00000c805408023d500192c802a4abde800080800035080008b0b8199002e08007270343ec800e081ade3000bf08022080dc9900107481dc5108bc004614be18048c080004908001334265110006080056520c7b48020080151f007c2480480802b99049dfc802a04a4a0004202d24400542c0cfc00e2080003d0ef1f0804408000830a58f880240979f3300002080180801d35023650800a08001c9080c04800e08005fb01190080160a1e2c00b458a3640024080cb09000384800e0270080006080977f00786480766ad2b0000e0802543116bcc803008008bf011b348090081ca7b0000948024081027d000604804608000b3229b608018088b757000030802426f2c801bc0800b1b00723082a2082702300010c81ba08186970025f88066024474001a4a1e0800523bf22c0032080128f03acf0800c080230b002ac880b408001df0290b080480200200024080089fc102c88090080299b012da8808a0204ac0016,
  0x80035b008dd481e408039010233dc800c082db230003fc802607e7b800540800aed2126f0801208146030007e4805e080238301b3308074071db800964bf49c003c0804ce100af6480760cb5c8002a0803db500074480cc0808ab500113480180860ac000c164e8c00141d31ac001c6c117c0054080001f08004090dc23d0012080000741f208807a02057c0006080095f018ce88016557a6c003004d7e400a2082337d000438813408005a717716082f8080004904bb70803c08008db04c278802c08000c58a55a08024081907b000188804208082310004548006183e180018769088001c223aa000440800c1103e8788040080546b0009a88014081dd77000a90803a081a0cb0001bc806608006d3002190801803ff00000e08443290002fc800608004090093b881bc080f8ff002e60806408023290134888044020f300036085394b000314804c08100a5004e0c80320800cf70097b8805a08005e700f3348040,
  0x80003b080026517866900381d1de8000a0811bf10014dc800201feb0001008011ab051c90801e080006d0558e480500a7edc0048184ffc02da08000b5023cd0819e29634c000e70e8c8005e0800017333d8c807e080ecb9000ba0800c19e67800020821e6f0000f480064ba378000404a0d00056bcb34c001e080c917000568800a456f0c001a08028750047c0804c4ed42801a408061b50050a081340800b572a53d88006083247f00013c80060806989001360810808b1b0001208247d30000ac808a08000fb39a378803608021b50058cc8010080e2cd003444800c0806bbf00206480740c11cc00280802065007eb480e6069d10009c08018710030288216080035f007ccc802208001bb6a7f88804e01d04c00aa0836f410004d88034c0c45000060800071080013703e76d005a080218512add0806608768230001a48030082c32f000084802408005a701cc5c805a01ce78000e4453840204,
  0x1f788001e8d012c00ba085fab50001c8820051b288015ca406b00082111324000e08000e90105d080160834fc002c08003ad08927c804001b1ec001242eb6800660802881006834804808008f502e854819eda3550005608b994d0000348024080b9d1006374803c040c54000a1970d000020b1a4c0016080009508000ad9c79e100b008001c908458080180311300004156c4800020800a7500a9c4801e032c08009a0800269987d2c802646e508004caa8b900068080026508005f300f02102d03e1680017437bc28007206c9dc00101196c40024080007f087b7c80302825f4013208011392ff5c88006080a543002cc4802a10ce480074080033517b7c080548faf58003a07362c00360804b59001b1880242490f0001408082b500548880ca08189f50005ac801a189880009adce60c0002108ab80028,
  0x1e4048004c08002ddb7c660829c08003ad0800527009329003a06ea3c000c76ed2c001e080083f0aa7608012080161b0a7e2c8026084994500007080662846b4001e080092301308880180a8218003c06ca00000a111eac001e6a28100054086ec8000e93493400461b8220004e080010103366c803c081169f00210c80b408030d1023604803e080688700177880be0801f3906f2c480380803d6f01834c80c41144d400420800a6100a7d0803e08000890800239041b9d007e087bd8004809477e10000288064026ca0003608002d708003ad0257dd00f85abd64002a0cfbb000222142e40218080085f002644827008002f5009d848108080187d003a3c801c082cb1300056480de406ae800561c417400182fc134001008001250d779c802a08007c90093a88012403e84000c08050ed01e834804a08078970041088012080bb27009b5480340a61040086aab0a00004,
  0xea300001a080049d007cfc800c0800335022a7480041eeb44004e0800047080037716bf910042081fc4900009c802a03f048005a0824b330000b4800e0811117004ca8803a0800359006c6c8078730b0c003c0812c1f000e34801e431cd000560cf25401da530870007808000e5080010f022701009c037238027a08011e702af5480620383b000400e22f0001e08001e700752480440801c19001b5c803003ca3c01ccbffd24002001f024001c033edc002634b0b0001008008332fbef0808a08001af00daf4800808000490800059445625002a08001c1080022d008e79006a46afac003e0800f5300fd488046082753f0000b4800e3e9f80002e12591c000208d6a0002808030d704abb0806c08006d30057a8805c0803c8900ff408046065ebc01d6080564d008fc8827c10ff700028080451104e240800c7f50a8000e08006fb121afc80a02ae8d4001a08000bf205fa88030,
  0x19ca1000183c6000002608000a3057a1c804608007558e807880480801da50145088012087279300003c80180800a81004df48036080004308001df068fb901d0080263f0006f8810e05595400ba080831b001648840201d06c001017befc003e031028003408002cf0056a0800e0800fa100277c800a08050e301bed08006049efc0024043d640002080157d2cbee8801008004cd5e02a88018094f080012995dcc0002d798a0000c42b678007e08013c30306ec804608005771b7b008018081f867000090803801dba00040080194907ede0804e0961bc00440802e6f0087dc80160820f83000090804208010bb0054548194080550d000fd4814803ed3c006e08028c101812883fcbd6c8001380803d03000710800a08009431fe954801a081565900315880c42badc000325b8cbc003c0801a51001c3c802e498f1800440820a5500058080160800bfb001734801808039bb0003e48012,
  0x4af940056065b58025c082e3a30001b08014202928003008197690008d8804ca585b0003e0815fd90005b480c0179d34003a0803c71016f808138951ed000780800ceb088b60811a08358e10000fc8072032e98004a2d2d94006a08006479e3a60804a08015910060c48006043900003c080015b080023b01cb9900349218a000147c02b8003608001fd110b4c80ae90ebf000de080b0e90044d4829e080038f0060188050a6e898002a0ff824000c2e72940042c178e80070067a28000c0635d000b008000b301c390800c214808002408024290791f0801e08580090000ac80160800025088608800e6f5b9c0004080267b063abc806e1e79e800040805897000480800c082b7f9000108805a9e9a9c005608001eb01862880540c8da000f408010030eac78801a0808065001d2c80cc1275ec006608012b3111b60800a08c9bef00003c804e,
  0x8001f300a028800c08004b10197b081480800b110100e0806c080358f007ba8800e092bcc000608046c90041608004080006708002e70ecf89000208010874ac42c800a1f3680006e080005911f11c806008006070065a4809017c4a401780801145001e3c809e0801c7300cc9880ba082723f0000ac803c0801ef70018f480b8080009704929c803c0809bcb000b1c80600806db7000444801e080059f0678d8803c080754d005f70805a9d062c001e08001010800139021f6100540802831001ed880420ac310b00000c804a40b4a000420800805131f2c809c0807e6100229c804801cb4400c60805c770005c8800a08001510133bc804405eb4c004027b5bc004205fb08007408035170109c08244764b080006044a84000c0aaf94001e0801f9709a4588074697ff000181bd540002402f0c8002208007797bbc94802a0805b2b00ada080260b42b4003a08000670cc4208062080028303f40c807208010bb0317788142,
  0x7423ac001c08001997632fc802a03136800f87a7f88005a08000611499fc80a00c885c00960800133080033d018a390192257d240002082b8e3000110807e080184d03fe6c8054080013302cfa480244e7d84021a2df090005a082cd83000174801801c59c006e3db7d000b208000830c4c5c800202afc8001008070ed000d08802a08000a304007480180805a5b0011648042080102101e960804808000fb220410802003a870001c0801529003f188074033d3002340601e80046087abf100002480140800dd302e59480242fb4cc00909a660c002820a444001a09c328004810aa68001612921c00240806377006954802a8a8e500012b105c400780824f9b0009b48098080057704d4f48058080322903c84c81ee08000e9a37a4081b4d1b278008408028d9003930805c0804f3f00ebb880164988dc004208003a102e9c88018080095f0079088038,
  0xcb0c680034970dd0001808001fd080022d00c0c1016e08001cf643fa4823a084a59d000030803001f5f0004408eaa80018080233303aee880304e7718003c0801cb7022280803008003350c58a0815608012df005d94827408c0dc0002080063d023c98801008005b3020ad880320800d0100e6e4805208001610376e080020800bc3024a248070084e68b000054801a080615b028a78801208022850012048004375e7c00da080040f005ac880180808981002f4880061a9a6400340806409002394801a0802ba9013cd0807e0801a8901f844801e12629800222a9b4c007a3e0da0000cd30fd8001613476c0026470d50000c08016d902d368800add71bc004a19829000c0034fd000044ee568008c080067f175b5080820800853009dec80500826e7300052480ee71b89000260804c2d00986c8012080a8a90001c080d8bb6d500046080303b05be248036082a8b100058880c2,
  0x801997001ddc802c69dce4001008091850047c48024080575f0006cc803c2f98740072080b5010077a08008787f90002408017b3006b988028042be8003811330800360800313005074801e0800355005fe081e667e50c03120808495007f308018080006102b00080220800577008d3c80063c2550001406e18800d20836d4300004c821c08004e1681f7c800a080b01b000c488006080045d00ffb4801e08038e301f950803608019930c879c80a8ad2b3c003208018850011b080164f4e140012083495d00006080060800c615841cc801e4227480002080340f000fdc8064083f3a100003c802a0805b8700cf18800221b0cc00100802c0f0018248032085011f000230806c02324800400800fe9001c68808408019810068d0804e08008e1021c84804e05ed5800b608000290cb84c802e0ca6b0000c08001f70800257064b19001805d738003c01f410004a05efdc0052089b48b0000788020,
  0x80020900fd20802a07a334001a080005908001d3033789001e0801d0905a4648006080089b008230806a081715f00099c805a08007b550854880540800be123bf2080380b99b001a40887f1300002883c00800f6b0496d8801608047dd00564c801a08000a30800191039bd90016080070902e89c806e080011b09d6c08054357c8800640499b0003008005d115f3f0808a0805815009aec80720805bfd0098b8801e0800aab003d5c80364271d0000c0800ffb5a9df8800e24f1dc00ba08021b5019c588066573b140024080181306754c812c080299b03cc4c807e08623b7000040804608027b900360c8042537e10001208004b11bba24801e02e710000e083c8e900038c802e0800e27009eb88050a30f18004c08001f700bbe080ae08b0a400e00d5a6c02380700bc01e80622c4009a0443100030080004708003b30a0d71000e08031a901078c807810fc3c0022080064d04482080861c9934004cb42a540060,
  0x80230b000948801e08008ad2ece2480600800a7521b6dc804e1c35300188731c2001c6080d97900042c80da080392f006160800a080f7690001d480240372b4004202e140002408026c903a098802a080059f050a84801a0da510003650230400060800f950055e8804208031730155b480280800293cb53d4802c0afd14001e0801d390008508052080009708000a703096d003244f048000a086f73700003c800c02fc3400b60f1cd0007207f5dc00ac08021af0006cc812008b5b2f000054812c08092bf003864810425b784002e79009800620810bbb00109481561107f8012cae0f7000b80813000038938dd0004c0805eb701dad8802a080402b0112148038080153d01f1848084d6e8cc001c080a97f00141c802a080098f2d2ee08044080050b01b388801e081ed210000d48016080c5fb0002d0804808000df080010d0515a1000c08017ff02317880a80801d750b2308801e051e94004e,
  0x74c814005a27a4d000204b6df0000408100a30006488002081181b00148c805208088eb001d408030080004f87f960802a209fdc001208011590558488012082a815000264801a0961b4b000010801008661e70000f0804808018130467a0804e080033d006dec800c080092334d0948024463d340018080185500e6f4802a0c2d60003608001a30800683014bbd002c0800581012e2480a608001cf080028100b3d100b409f64802820801e4918b58c80ae080014b12cd088080080026b080031300e729001c02c3d001a408002937df9888156956d3c00020a56980028021708003202543c0072080063d6b86c0801853431000100800c73002f70805602c4940042080e71700014080900bf1e000580292b0005601ccac00240800283005aec8012512258004e08005c9041d34806c08979450000c481ce041258009001b538005e0202d4002a080006d45823880aa01d4d4005e,
  0x8d5c8b000014803c0800833080d04825c418cec01b203d57001ea0802b31000714801e08010a50382e0803c08021d70b4888800e99449c003c0802173000b0c805a17f4200096080010d0143cc8082031ad0003809b740001802c0f0002403e10800a205a8fc005e2339880006c598ec000e080018d479ce0803005854000120804633002f4480280800eef185f4c801e08013f32177d0807a0802047005b0c802e0c7a40007a4dc86c000c080136707714c806408001af08001c9037be5001e0800347010a70801208010c9000dd4803608022ed0059a080080802d4900191080123ad7ac012c080494500878c80d24db61000fc6a9f480058036ee800620d597c04ec0800e87003a64807201bfb8009c080cac9007af080460800fbb002ba4800c080223100cc9c801e0800dc72fa7b0802a08007616bb74c801e0802a01000720800204064c001008052130169a4800c,
  0x800d2100d1e88048080049301c18880140806b2d00bdb0829e9098f4005012712c01ec0800b9b004e1480128bfd08002a0800ce5005e0c8016045c48006c375ba00002120824002e01e00000726ba54c00440839263000094803a70f6200030080010704ddc080680801597003af0800a3d602c003e01dd20003a0800c2f0221f4803008000c708001df019e9d00360994e0004a080a3b7006d0c849c0654fc000e08011fb000d288034104f10003c080036d00b058809608003f11070dc800608009e310e1e080500800943a9fd80803608642a90000c4803a080025900d0e0809ec06fac00a2036da0000608000c108000fb198bb500be075048000204dd14004008160570001ec80080800b0301dcbc800a319fb000120800a6f00abcc801e0806be100e1f0805c27dc78000a08000bf080031d026a9d0014088a71b00007480160f9990000608001d3080035501278d004a843d100006,
  0x48c2c0024080be6f002984801e0369f80016572d6c004487f634020a0868fb90000a080b2033da40020080336b0072c4800c08002392da12480ba0802ea30111b080421e09d401e0083a19900059c802475286c001608003cb00f0a8800c61c6e0000e15279400181f442c001c089814012c0801dc5021264800c4a7f3c008009571a7000014801c0dcb3c002a020760005c080023375a628801c08000d308000e919c3510084080042739c048801218098400801397cc0376080fc4f000108800e475d5c0010593f4c0068080006b12629c800407032c004216c80000020801c730193fc80162f0eb000c80824c00078080dae7000350801c0802ccb006798800208007d300fa348094080051b003624809802d12401ea08003b901c6f88006d1ae64001406f58400220802c6903dd708020080002508001071021f1007e086d2eb0000648076,
  0x9825540008080035500452c801608058df0152b8803608003730f3dd4800659b020004a0803341054ea4800437e51c003008f7b40032080000d2710008022035b8c001a0800f4f180a88800a7667f40032080103f002030801c176928003205f63c000608005bf1b4a9880107767a8000eda9fa40024456bcc003a0802d1d000cf0807814868000060945c6100002480e408032770017048030080a5e9000474800e0800a390d8830803a080076d15f51c805a080006b09b23880b00800089020a28802a10000133e8bf4817e0800d0300817882f008016f904221880a0080335f043278808608003df00b26480fa118f680038219808002408008efd5db80801c0453780020167948000408066950015008014080074b0080c88040080078b0a483880ae0866cd9000084801a08006a319b098801001e91800600801697005c58800c533430001e080132d0243b4800201f0d00012,
  0x89c28f0000a880364b75fc003c0c9c9c001e04dc28005c7ff8a00054080e58b00770880be49c41c0008088df3500001c802a0b5d980064055170007203e24400a4034234000a08003f10092108050080e77f003770811e52dc7c0252080062b63c510803808034d3000a608078384ef0005208008bd00891c833632946000960803059065c04800209b2513000010800a080150b05e464801e08004190a12e08008092c5000480800e870047008060080e0b90001408016093af7d00000c80440800bb700a8d480121a2fa80022058374006e4eede8003c093f5000520800dc906b6dc805a080023b4e15488050080044f0aff18804c080eb810003c0803e034ba40012080146b0083e0800cb69098003a08000c502970c800297235000300800a750018b08076080045506801c8090080162500bb8c80c8034acc013c080006119212c834408470b100032c8280,
  0x8002f500c530801c080412100037880420800175089664801e08003ad346e48800608000e3080021d040d1d0066080271901ad00802001da40001c069738001e03e7e4003c01d8a400da0801639001ea08426080022303770c8010580b3c003c2e923c0096080273702e2f0802a080175d0bd2f48026da1ad000102e11f0003007ae50007808001cd080023b02340100080da93000160806ee300d98c803099bfc4000e57768800ae22d1a40028080015b01599c804208000a30800277030e29009e068c8c00b2080251904e9a88020850c8800fc1e8ec0009a3b1b1c00142a4d3c00e8081058f003d2c800801f4ec0366daff080022080504701d64c80086949ac00305301ac00240829e3f000c2c800a06172800088693d8003ac79b9c003c0800a61019794804e080f6cb00057080720805f95024654804e0812f010000f0802a02bbfc00a2,
  0x800e9502cd00804808003c7b9d390801e08006f1016e548020978b9c0138a49c240460082ae8f0000cc807e08007c343f0f8800e0261bc0004082536300024c802a0220b00018407fa0002c0800971004a18801e09afc4500001c8034080090712ba9c8066080187106712880f04f40880066098707b00000c80240800059080010f0d2ec500487c790400200800ae50071b48022035b50005c080038f0480f8801608001a301c86c805608029c30439c0801809ef25900001080160813f03000144806c0810123002b74805042dacc00480800e8f00facc8060080f72d00602c808a080025100a1f8816241a40c03f007a65c010e2cdb9801440803455000ec080ae0803209000e6c80100800b2d2694e4806c11ccdc002608008f964d660801c0934dbb0000188014085836900004080282363700038080077300418080060805449010b1c80343b906400123528480018232818002408019db000c308050,
  0x752c0400ea080008915fb4080784188f00018648420006608001671b36cc8032080015d080017f030891002208036af00b40c80600800b9902d5dc821e0803d1902e910802e080ed950065948006080c065001c08801e04c95c0008080060daacfec800a08001bb0800503013d290024039a20005008777910000808042080796701642480363b4170004605dc84021208031b1081e6080160800329099f0c803e08002dd0067a88028655a88003c08015430471f08048080258d0020a0801a08070e501bb84800a08000c501ace88014080040f005d70819e08002c502da9c80e2080028d034ad0800e87531400ae01c588002a080c81d0045c4805e08006cd05e758806c04509001460800bdd00d67c80de08001670800259031809001602e4c40038117b9c01081541fc001605625000366bada40042030600001a081cf37001004804618c54000a208000df05cd84800208028d500623880180e81f80064,
  0x26d87c0006d3d38800120800407415d1c801208000a308000b52387a10080080003505b4e08018028810006a7698e4003c09fd74006816daac0024080722500043480047f8e04005012d0e4001208010c90a6cc080307b4ca00090080d567007840849e3fddd40054080116900348480180955540016080033d1efa80805a08001fd361be4800808006f100351480282d6c54001e0801aa70014d0808a0da64c000c0801039041bd480080704a400340801549203b8c803e096d36f000010804c1ff3380096080550d019bcc803c080022d00756c800808008db02df3480102689bc005a0828e6100021080ec0aafc800700805903000d08800c3947a0001e08205af000804801a02b250000a0883cc30000b4804a1058c800ba16cd6c000408005650099cc8092a776c800120801b9d0042ec80a606ab78004e705ffc003008000f11f019480b4,
  0xa287001140800c919444788012732aa400780800095080014b05651500d20800b5100261080200800e09067a50803007b2b0002e16dacc0002698a70002ab347f40078136c24003008005d5080061100670d00be2492d000a4dbaa780018024c58001809c7e6d00000880a2072214004e6d577802080224b8007a0809ac7001c04810208002cf18716080249a737801ea08016af00519c800c08000670800281033a2d009001b21c004a03476800280801237004008800239b3cc0030080004708000bf60e39d000408d2977000054803c0a6d79900000c802a0af2f0001a0803139000c44801c50ef8c005408327eb00009c84c22a98880036083990b000054804ac2cb28000c080ee67001b80801e07c11400c00801537136cf480060800c5b31ec38802208003d71d355c8062611930005808000c508002d707ce01004a08039ef01ebfc803008bd55d00001480b408220c100049c8058,
  0x50de1000180804f25000a2080662692ec0002080118d00e030800a080eec10057b4805a08013af0014e880480942d8003c0204c00062080220f0032cc803a0815bd1001e7880d401c7e0003a02db7c006604bba00092080078d00e9248220063b9402ee17ac60008a05a744002c087bd4000a030120007e7b9e04001286b2c000aa2ffe1c0006032ba0000608003a9da79c4803408345eb000054801a931508001010000177788488036080038f00a1948092080024b03e88880180ba638002e01ba8c003807caec005408000df08001b7051435004e6a8c08000c0c54700006080158300d96c8036084c9b7000038804608010870e1f9c804a0801ead06dce8804608044a50017c481a60800469326cc0802a083d7f900063480280801ff300096c80d23b4ca8013e0a1b44002c88e7b4002403cc1c00d6081abcf0011108180,
  0x8039410219a8803e0800679c825ac808a033338001c0800e1d0081f0803e08019ed0a75e4800c080d91b000644803a0eb93800540463e00032080047f007b44815c0ac844029e080014b041868807809f6a800420801a0300231c811071cf8c011208000c5015e708050085484b0000d08018083c689000400803408179e10007f8804a08311b300056c80cc9165bc0022080ced7003018806c0800a8500d2f08036080007f080024b0cc51d000e01ffa8002a217e74000a0800175080022d05fbe1001e0800fb30281048008080002f04fcdc80400800cf1008784807a08b9003000020818a1fe7a4004a0800d8d0061b8808a0c1a0c01fc6f513c01400801a8900145c803408013c305ee84802a03609000de2072340074080b467000a64801e08f4c49000050801e16a9a4001812acac00421905a0000404f728002608001eb080024b009add0066080029502ac40806008004bd2f4400809a080013d10bb4c801e,
  0x51dd44006c080dd390013ac806403fd1401500815a2100156c85420413980028080063d00fac8803270b8a4001e080204d1087b8805408009770027d0801006bfd0006e080162516fe0480340893c4d000114801e080019100b1f08002082dfa3000a9c80064478c0001c08027c101ad48800e080380b00b984800c12f10c012035278400660806f1f005b5880100803aa5034f088098080011b080023901eec9003c080017508da0080340202680042145cbc000204ec70002a081ba8700047c801008001df4172c4802c084ad55000464806c0a0b14003402db3400920800223080035500c76100540c623801e0d1844802a4084591d0000f0800e0815fa7000a7c808203a7d000720800f67153bac810401dfe4013c0800dc7005ff48068080916700178c800a54bbf80078ca1b6800180800a4906e68880140468800034080c1810042a8801a0800529012afc80160801bd700da588030,
  0x286dc00247945ac00240800a7f35055480d00811d4f0002048024a5b0c400180801591004cec808acf9720003614078400aa053120000602060c01a808005ab00c62480420800755604500809885c850015c080102b55f1188004080094fa461f0808a08634a90001bc80980800551002e3c846802192c00340800c5f03957c80063b1bb8003cbb75b00036080004f052fec801206df80000c2c6a48003608169e1000e1c801a1396b8000433b640002408045ad005d78802c0463a00084082b189000a28801c032760001a18869c00281366d400061619d0002008005cb110050803c3854380034038550003c368478006e12f7f4003c02690c001c0802345038db480242e968c002408377b30004a4802408000adabf75c803e080184300b758800c081b82f001e40801008000c1342f608018088bf00092,
  0x24de000060803a1f000474809055ca4c0036080413f04471885846ea6400046050064004e1530480024080dda1004e90802408009a38013a880080801613239a988084031010003612ba340010067ee400aa0800c5f0066d0804608020e312249c80300f4df4003e024f680004080259f02cfa08012080741b0063548032080092b740998800c086b3ef0001008046083877d0001448032080251300e5f0805a08057d30002d480242c1f14005408083e70052c4802e067890008c1288880012080bac1000134807005e7040072094ae9f00003080fe0807277009bd4801803aeec000a0ac47000140805d13018b08802825f518011a0802fd100054c843408027ef0103c480300806b9f000a2480182ddb34001e181970001049ee10003e357ab4002a0d4200001c1b9a680032b1d6f4004e080032b279988800401c7400032,
  0x806c550003f8804c080002f05f370803c0801a6907df2880c860042800be08002bd02259c802c080045505d04c8360080067900cac4804608a69250000d8802c0801b3b000850801c08005b300f618800208018c109155c80120800b110c94f0805208018b3000b4c802608020fb002300807c024bb8004e08004fd00536480740806065007e6482140813edd0000b480080803bff00089c802836d41c00020c69080022080134500dbfc80060c6e580026082ed3b0003ec83aca3a16c010a080046903e510803a84e31c000808085d3000244800acf361800120817581000bdc805c79f84c006408ef44005c033c14001e08aea19000040814a080025f2779fc80c00801ba7002f9c80180800337010b7c8010485e14001a23f758007c09af50001a3026cc0016080049d027c308024177a98002003630800160801a3f0d64048006155df000140805df1013c4880c008061910099e88004,
  0x1a7cb400f8330604005410ea34006a0800fb5003af880d20838bf7000114802438184c000808846e90000a4805a080044300dd78803c079e20012408164a70000a8800e207e140034080005908000650acd6500e429e95c01c40806ef30084bc80b80803ba50004a48008080836f002c14801c02ac24001808012c103165c803209d8b8000a0800a2116e354800e080158300b39880060800f29001664807806f13c001e0807835001f708088b2bd800102049ecc000201fb5801ae08007db00486c80e40800aab049a64806055814400620809b35001c1080160803b2d0004bc801414728c00460243900014082824d000d188018034718003c080309105e1608034080014b050d4880180804e0b01a0e880da4167440096075808017e0861e4002c0de584000403c95400128a8298000808005110104f880429f82fc00720379f00024,
  0x10000b54137f8801008000df1094e8807270b0b4010413853c00280951ecb000024809c080004708000a32cc7b5000208000610efb008004080775f003498806255324c0042080c5770003d080600c095000e2081ad190000b481260809bdd0067e082840800a8b0031e88004aaf13000080807be90008c0800c0d40c80016081d1e300015c80440801a7b000a048030081516d00024480a221f5300030c6949000a20801e950359248016091680007e08004199306fc82ba334450002241a5c40008080eac70037b48012057988002892d618003e080050b1300c4801e08002e7dccd5080280800065c8eec08018080008915b3d0805a2c7fe400740905ec00225e97d00012219114007a080076d0414b881b408006f196f87081b20806f3d0157cc80880800833002c4c8030080170900794480188b3c5c00aa4ace4800100817c5d000cd8801408005cf44be1080040800e710f13c8808a,
  0x800623c10d9c812a08002c5080044900fc310210114390011c1f0aa800302d9b7800280a8f480066143a240026080492b02d050803003b4b00010080020b08002d7009f3100180ad940011402f088001e08118e5000c0c80aa05c4c801140886ae30000a08048080d5fb0047308052290b74001e08b7d070000308032080457f03c46480240801b2f153a4c80c028825c00160870e190000d88006080bc8f00056480120800d0302c02880480e21580020080029305c708800c08013ff00740080360c0664000408004cd02a90c80440945d4b0000148096080091d014fc881e00802f2909d648823a0a50dc01d802cf1c00060800a990031c8807e0843a1d000264802608007c9003be0804602c7fc00b008012370019ac800a0802d4900ace08024aff3c80026bcf7bc006608000fb08002ab011ec100e20800305080048b00e7cd004a0b3368004608007cd9ca1048038618fdc0012080166f000cb88018,
  0xc1ccc002a2412e0005a6a94a4003c080927d000b0c823a35f000003a4b6a7400ec080069da9003480067c653801e608016bd2f5c2481ec4c5f8c008408002a503f4f4800a02335800180803ee7013158801470ebf0005208003f102117480129a9f6800182835d80038080830b0101d8800a0802e97001584800c080081500477c801e3f174000089b52b00016080035f1679ac80c6338d1800020800e6b05aba4805e0800e1716cea880d808094a5001158800827833800e20800dd502481c81da0801ff3001500811c0800edb000f5880a008006490258d88104080683b000680802a0389d401e6080007f08002e3087e61001c0801a93000b2880020801aad000adc803a02d510004808006a10302a080300886be50000c0800208e7ec003c1b6ebc0048080046916577c802e05c598006608029e3044304801e0a18b000081a7a40001617af840098,
  0x8006cd055be4803c08003fb00a8cc800808103bb00017c80480802831006794802a0800101296ec0807c5ff62801ec15b670033e080023b00aa8c8102040df001140895de5000058800603794c001605d21000143677d800586757c8000e1ac59c000a01c69800600800a57002f5880180805383000a68801a08007f701ad748030039d94005e08016e101c1e8800808005810397d880480806c650181588028764958003e08037df04c6fc805e08d5a001c2080358d04067481b01baa1c02ac0802ecd006c9c801407627400760805cd7006750802011e3d00082043a04000802c69c001e08012cd3784c08060080028d0e5400800a14e824004a080277f0080d8800c080041940a14080a8113ef0001611d504000e08030bf001c28800c0800071129fd0807c8199180036080006b08001c1213bf500060803a5b0048608078080017b020bb0801808000950c27008086,
  0x3f970006a080085f21e1548092080035512d83880160801e2f138aec8074080082702532480640807bb30014348036080acf9003b70803208028d905960c806a0803c3500094880240800bb9007a10806208031b100a2a4812a0c2da80072080043f033f9c8042577bf0015c08004c701dfb880b60bd5240090b74a84006c083b2c30000c480a00800e2f0363248032080044f0e4130804608000b5080023b01c3d5001e0801ec1005568802008be05d0000688040080016f025c68806e3b7e54032a08083d70021f88022080b08d001c448002080035b07cc10801e8c5634000605a988003c0805e0d00433080be080102b006054807a08935b1000080801c080035902983880543103200018022ad00054082e1ef0008b8812865f3c8017408009490b90f08028080371b03b4c0803c22abc800180801279003258800ebf07f4001008002936672e4801408007b500bee480720800e8703913080460808c53000a44808405e0ec0048,
  0x3adba4005c510bbc004803bf5c0012080031d00ed0880040800d2d04deb080080800049080004f16714100764162d400a808001b1043af4807a08004eb004970800a130ca4000c0809ab700d16481d60c5d0800b208000714731b4801e14fe3800361cf7f4006808019b50040f4802a0931e8007808144850001188030d5b8e8002408038a70004d080a00de4b00018080e43b00588080501126600250084586f0003c08108080015d02871080185ac000002426b00800443af370002a1aa8b4002891b2f40060082cafd0003fc800808280150000bc80ba082d63d00015880548c50600010080044305b08080f608007cd36ebec80b685da98003008454b70000c881a848aae8008a35f70c00983b4244001201a35000280804045000fc080200d108000100801d7b09f060807a0800167029ce4804e0758f000ae02219c0162,
  0x800329a6c9d0800408013571fe4c880500843c2d00018880d0341e6800320800101080013903d7a500780806fbb00b68c8282080062f330370802e0800167244a6480449a88d400360863e810002008300ae88000094080564d02314880fc08018f503e760801808001d3035e5080600800137b32b30808408001c902209880083d16980036080059f013ec48004080c00500059480666f97f8004e02bbb400200808eff0020e4807c1e383400960801c13003738803208149050000bc804e100003d7b97b8c02e08003733ad31c809808966a700008c80820b83f8000e08257410010dc80107eb88c00840826eed000084803e0804f8702810880540e8220000a090eafd000054807a0800b3f01ec0880e808b432300004883c60800c4105e13482540803d9702ad4c800608ddfe700002880280808d2300a938801e08000df029f7c80028a2f38000a59076c002a08567a1000090809e597044000a0800515007d4080740800727cb1e08800a,
  0x80217d0090c0822e0804fdb008fac804a0603d000b21179e4003808e0540060080790101501c80903ef26c000a08016070061c8815e5988f4003408006cd03fffc804a08016e10049f0803c112f58007e01b8b4000c080013d1557a4803c27406c001608106430002a080180800a3d01b1508038429200001820eb50002a54fe0c0036080005908001e70c2ad1006c08059f3001e6880060f056c00240ad56c00280800611008d9c80300804c2d000aa48024088d1ed00009c808670732000a808011150ae83080fa5bf374027607e9f0002c08111eb0000f880403481f800020803f5f03ef448046056fb800a4080077903470081480803d2100273081a41cef48012c08065a500d8f08006080425b04772480020847fff000140802208039dd00f204802619ed900016080092f27fdd4804a0802d1f027b90800c0876027000028801e39137c003612e9300060,
  0x8016e5005700803c40fc98001e0801aab13a07c801208368c5000078800808009c70e72688004486a5000023a175c00120abaa8001c080267b00177080142741d8001608009ef006b04805a080021d0299b88012821784001810aa0c00360800d0f00f8b8800e1328b4000a30916800320b8467f0000048210193034001c08000e518bdcc80060867c070000308018ac26c00072036c24000c0800883001fec804e2452c800245fcfa0000e0809b17001fe4801e08111b3000178834e6f5d2c01ec08036cd05a79480221aff70007e08030fd029004806808004b109cfec801e1b7c880054081702d001b208004031278000c08000fb03d500803c831588001a26a99401180800029097f2c801e08006230f5a78805008006a17db0b880040809ff500174080320dc934000608026cb01bdf080160627fc000c080bae30001bc80120e27880294,
  0x80020b00c580814e6c72b4001e27f888002c9a4f3000180930e4f000020803a080e833002d3c80365afcc0003004e1e00008080002f317f90804e080139100347c80420800209007bd080060800611b8b17c800a080368b00753080a40800989206e78803a08005b3009354803008023ef01386c803201fdb0004608030a9012c3c8036080063d1846c8811c08001a5012ce0828c080011903acc8829c0800dc916d09082048ba1e8003a08548f900006c80740800eb1013624801e08000b301c5d0802a02894c00160801b9d000d50802008002b3093e30800a0800035080004f143f4d0038084190300010480162f8980001e5012c4000c8acc540042080009d10f8d8801e109bcc000e083084d000130801e0a34a400040801a2301df94803608069290013e080f808009eb00d1b0804630ab24006219e76001560870493000064816c03d52402ae280000579868080ae5e9fdc02520bc6800040,
  0x20cc88003208e740300003480060f1b9800043945f0002abdb4240066080f731001c508006080047f00b0c48002064fa000826ce6ac00020800287007b68801608b5e6b000084802c4027dc015a0800de71b94e080064d4b1c022e080015d08004e100d939002008001fd0253788034969d5003cc08093ef00b1488068a4d1d8003c0800e3b0e50308004410b98002650512c003c4af3bc000c5a50cc004874c5dc0022c8734800363222e40014b339b4001c0b43fc003c08002f9da030480680203e400043352ec0114080014b08002390135850024cf5634005009887a7000014803608062dd003fe08010080001f08000e3081241004a79f7440196080238f042180803619b00c01c83e072400cc1d2c14001406d8040004176eec001a4089880042031d6c00900810ab9000e54807e08c34800b4,
  0x8005dba9ae70803424979800200833c01000698802e5ffba4000c05949c00441bfbfc00120a64a800c408001b1b2d6a080261818bc02fe080258d100b48836015a78800080800fd104f498805408115430007a0801c62032800b60803565068d64801e09be40001c08014d5004ea88014083e08300056080a00800bdd5bb66080147b3938003439bd30000e080b30300101c800c297afc00300800c6d0b293c80540448dc005208005c902d5d0801e0b12640044080050bacbc34809c08069e500029c806432f3dc000617e560005a080009708a1bc801a0801ac90b6dc88018080f02f00056880223cefdc01fa28f390059e3562bc00300805171000a8c802001d804000604f55800481a46680022080031300caa480420802d43013fb0804a0c44d40010083a74500012c805c08277b5000074801204a24000180800095080014b0c40310004,
  0x8053ef030be4801c1c247400620803af3016d3080169548f4002c2fd91c002e0801d99004bf0804e0a4cc4300000c80e02aadec04da0800f5b00196080ee0800083160b6c8002bf7680001008001d3080025707e3610084278538003e0801d3f0018f4805e080142f0019e08084642198006809f9853000008801072ca68000c0800cf100d710800608014cb003114800c08003550277a4803c0802f410601bc806e0812b81000c58802a0aaf2c000a0803853000510801208275170000b480320805689000988807806bfa8002859797800d20802abb027ccc8008080023308002e30197b5002a0816c390000a08058a65ff0002c0974d8015c080014b090a608360080394d01d320814a2e6c0c006ca936f400520801979011a90808c080307d0006e8802208484250000cc808c07b1940010080035b0133d4801a0398c8000a028e9c000cd760940030080013d08fc6480a208ab280044,
  0x6c4dac0060080ffc7004344800c085f7970000e4808002975c00a80388340162080204d058490800a03fec4005a46a92800146923600012047414005e0802ccf016b008012080d20d00095480480800c0b0aaed480ae027d50007e080524500795c80aa150160015403382800540292b0001831d5e000921c4c2c001608092ab0044708048081084300054080440db7b80064080010d08d8108012080082100a41c800c080071f01d9ac802a08012d1097aa0800808001750200308016080044508005d500540d004208042cb001ce08048089a8910000f0804a08005e705671c813e0803b71022f008370080127d459d20800c084aecd0002b8803008017270252788002080079f00bc6c80360800209307f58800c080062b01342080180802735001d9081021a73d4006c64864c0052080177b0015308128182420001e16274c002a189250002808026ef004ec08072129b7c0008,
  0x80094d03dab88026420adc000c080187f03532c8064080011b3c66e48026080009d0483b08004069b28022408001f7461cc080120386ec000c080e2d900058c801671245800bc08018b30074e0837008005b3cbac0080a2d705740026100003d9e95308004b089c8003c08000e9b9601080aa173bc40178080074508fdcc8036028d40004a0b989400100a628c700000c80180a7484000e71be40001205637400160800eed0200708056080243d00311c8042326240000408125cb003288801e60c50400200827947000ba4802208006f7002448812667c73401a6080531d00046081ec01cca800a208027a7003394800a08047e10010b0801a08002e3051c34812008008ef4ac07480160800fad041af0800c048ee8004408014330ccbf0800a2caeac002aaf44d80014d2b2a0001e194f8c0016080b7cb000888801808341800020800d3f03b7a48004,
  0x80006d0800167622e01001401ef980024080093511d79080603e07b0001c062ad80002362cd400403f1f2c00060801d7d0027d88174b075a0007e22bb3402f40681e400aa0800a3946a878802e053afc000e17f150002408018e5097018800a080013d01c23c802a08001fd00b640802a08007570086648038080096b0bec6c805e08581750000c080e40804be3006498807431b5900048b257000112080010f080023300e82d015e0808e1f0003a0803008004bd0052c0800a0800335351b1c80021d8d0800040800295031fe0802c080a87d001d688070080d50d008898834e0800aed049aac8032086157700002880540801d39000a40802e080024b8fc9c480320320000030bb1fe000547d4f68004802d718007809e978005a0e7854001232d6e0002e03abcc0020080fb2d00409c8040081082f00075c80182483f4003837cb2c0022041a60000c,
  0x3ef800012080327b0022cc8004051474007e4a2ea800241ea6b0005608065a5000dfc8012081a8d90002c0803c0e5828000a08117310022448006080013d1b80b880620800b15028ef4803c56b84c003008005094a52a48030080685d000e4480ae080373f00dd50824608319c700022483780d18fc00460680b80006080067f004914805008000b302a1c4800420ff7c003c0804f25000b34807808003479a55dc806c080016107a364804a0800c9d82aec080360806ac9009aac8028080042d01374c8024080015b08001af1011cd004e08008f90074a080c608040610008348026080475d000d88806408008e907d880801a080468d00b0ec801805686400060801d7b078430803608000ef342cd4800a038b50007e080bedb000c3c806c02d534001e04c980000c05b8a8001a081f2bf000a64800a0800cb50bdf60804e080d6af0017048096080037705974880660d616400080800d012bb24480720800985005278804c,
  0x4202d0006008036e9037d10802408078590003d880bc080051b003c10803c080122901ef38801601bf3c001a08039b3001bf8800c0800d850e9740804e08001f70516bc813038a2dc018c08003a90074048072080040906c73880e614411c01120802ec104b7c8806001d9b800381be1f8001e041104005e080309102d390800e080028108002dd006585000c15d13c000a080436901b0a880120805dc7001404800cc1ec9c00120804b13002088804a0805b3d000b9c804e083e33900011881cc067d40005c1d48380028d3b94800081258b8003604339c00b80800b994d109c800e0800e2104dc3080242ab848005208001c909f024806e080404502c9988004080766f000360803c07ea9803660802419036dd481808a2bd401da028e180008080079d694628803c0392600052080100302366480240800be9001b0c802402b89c000e080006d0328f08034080016701cae88014,
  0x8b500018c0801b23001458800c080068500f690800846d2c0007e0e9fb4003c0801fd3002bcc8094080986f00062480380800a6322ebb4804021137400080800d4f017e6c80a2025ca000280802a6b002d3080f67c85340252cf780000604c77c0002a0839e11000654803e0809c97000c5080a2075d54004608031ff073c20805008012b325ac008024080004904ca18800c08000670315e0801e07468c000611af980022080006d07d43c80120843f0007208050290008c4806208018a700c158806c08002dd0a1bd080180800c1100c140804e455e4c002404aeb4002408013bb04d3a4805a0b6ba000363bcc9c0084080245f00067c831e08008dd0087b080660805cdd00049c806c0811461000184800a14e4b800245049f000780800907a32e408030080130702c5e08014080f5b1000ad8807601e99c005c0b105c00060800241026578814e0800cb3033a5c801e,
  0x9255c0002080326b00082080721953a40036080be21005f30809008003b3cba470802408103390000f880180801025026a38800a02886c00120800a63007bc0809801ce10004e08c4740036080015d01b608800401f800002a0800043080004f26d7d5006c07e7a400ce0808563015d288036080100f001994805208065b90118c8802a9284dc00660813d33000108800e080002b08001850ddbf5007e0c1df00258080227f00074081500d7aa00022057b94000e080006d08000e5559941000608052e50020548010080014b080018d010915008619ca3800220803b710007148006081afe7001de880b006c2c800400801bef001ea880080807a270169e880d0080034768959880a804726801740800a99c8aa5080a808082df012420800cb096b80062080210d00d4fc8046260568011a46187400620806ccb000340800c083785b000398805876981800200800295b6a5f8810208005fb00322c802e55b078006c,
  0x847660002a080085f1bb4d4800a787e7800144c1b10002406dd08005a0800bb70c6d5480b25d759001d00839edd000170801008005170800955003211000c0853fe700007880540812f7900021080740805fe7004e9880360802c87000ed4808808004e18f33c4800c08bffe700002480aa0800e870054e080de08004ff0046f4802404036c00940801f4b17e9d48110080d15700105480a008005d5ca9b6c8020080191b0b5bac800c08086a5000e5480640814b390022bc802c744f2c009c08a31ed0000448042080010f01b760801808018ad19e850802e08036050013ec803c107cdc000e03bb40005e08021af00467480900821ed700069c803c08024d90150b4800208090fd0013a8800408a131b000060809c09ca980078080058101432880080813bbf000e4880160c2c34002609e9b47000010804c0800869005268813208008e12e0ddc81980966fc004462285c003408096a1001d7c81ec569b44028408a50a90000d48028,
  0x8045e300064c806c034f1c009a021cc0001a33d90c00b40800067108c2c808401efac023a0b3bd8008408002091efc20803004ec40003a082411f0000b4800c056d6c0008105e8c000a0c6ed0003008000a308001330165f10066080007f0503348048abc2c4000c08007bb07a52c805a0800191019338804208004cf005f648008080082101fe5c806a09d560005408008f9020ef8814608003470b50dc8108081654100010c806a01a628000608001a300a71c800c0800a7b021c6c8006090b5f9000018802408005b3012210801e373bb400c616a5680026080004904513c80120d119800600801b4f0027b880ee040a64000838647c000a04972800b40b24d0004e0800971009c3c80b62272480072619c2400dc08004450236c4828e036bd00066cf45cc005a0692d0008a08008150f3e6480aa01cdf8003c080217d023e908018,
  0x800e8f007cdc8016060db0005008002f56e1e50800c08003d1041e78800c08002f9008800801c0801159000fa88006080172300e184801a04d42800120802485014594809408006d327b76c8068080011508001cd1062bd006a080076d012e58800e3c460c003a080035f005c8880484813f800260805957009d0c802a080149f016c58802408001856964f080c01cfdb0003a08043af0024cc808408008bd004c8c802408039af01b1a4805c04612c00d208003a101d51082b00800d013c49b081a08e82f000a0665b50015e08001850128fc80180802c59003794800c18552400460800aa980c280801e080051700704480140ef3bc000a0800053890e6880020ced8c0046080059f0031f88012b168040036050bf8007832e57800440801387379550811408000c1012ad8802201e86400b4080215f02c91c808c145aa401ae072918000c02b7700014080038b08b928803c080722f00df908012,
  0x802c23004f308022083b10b0001d480840688ec0014cd17ec0096080021d2511d080460eb29c020c046bdc020402ee44045c08202d500008c800405db1c002c08010a32ded34800402346c001208011f5001a40800c0a186800120800dcd00486c801808170bf00009c80060f53e800260757640004bb3b0c00022ab3f0000409c3a4d000018805408000ad0800355070ec100080802203008ed0800a08008833c3c3c802acb7c78000207e4ac00120800eb9007ba0800a0803ed70465fc801e0857331000030800673be1c0048080001d08001b10b54650020028e7c004e0801cb500da48801c112e60002415f91800d806ff18004e09965400961df3a000420c92c401b6080028108009590065110006103734041422152c006e21c220004808030c70004d080601085b0000c02bc180006085d77f0000d480424307f80036,
  0x1371c40090080273500130c800c113444000a0800bf50060c0804a08006cd02215c801e2dae7000c40a5a0800240805c6f009f60813a34d93c002803975c0018080116900216c800208621c5000118805e0575f40026021760003008cb4004ba080332f07fecc800808004d501a5fc8048080016794a0d480760803bc30096c0801808003df0080108062080103d0055b4800409374400242202cc005a0804325000438804a361cfc000604724801127c9a94002608018670046d8800a0835e4b00035480980371e4001208020b1001b70829e0802209000804803ca1f9040012677a78004a1ed2a4000a0b8e3000743df4780018080118d4235f88006023ce40004067be4000e080009d052e38800c0800c91058930800a228fe4001208023c502f92880780802beb04372880563bfa2c00c40f80ac0014082aa190006a4804e,
  0x7baab800440235000046d47eac001801f29c001a030e300048088f08700008080120800d3d0059ec805811739c007a0804021021cc881fc1d4540005c4b098801b608293d10003f480060800b47002b90802202184c009c1677240006092478002c0807d7700061080400800f0d1c7a3080680800515573fe0801c01fd88003c01e0f0006c080015b038958802a0800b15056e8c80800800419aa8ae4812408007eb11d474805c080051b0034248028142644000688462800180803551046248805c157c40003c0800d2100e758803a56e56c052e0800bb90d0fc8801a755a5c005a0a0e50001829a3a0007e0800bfb02faf4800a08007d323115080380ac4e000ca030f54000c0801a5100591c800830d46c0046268fc800122cb6a40054405ad4001a13508800160803383000da4803c77760c0074,
  0x80280d0542a482080c77f4002009fcac002402f8ac0078080949f00022c801608062a500f0f0803008145ed000750800c08004c72d5d4880320802881001edc80360803ee700825880540800cb3486880803c080236b06e1e88046081120d0002dc806e08007270097a0813c08006ad5f51888044072c200012b82f040022066f1800420740040062080119b0053b08016080003d21a8cc804e080316d00fa38803e06d84400ae080545f0116908042080015b543b84802a080202900f958802408066010007108028343c2000180804121036e1080140800e9502c9d880286741a8004811ef0800780800a310054a880a40807baf0018508100853170001a080dca90004c4803099529c02a00821d8d000eec821609421000226bbbfc00ba48b5c8006c080095fa7c160800229f6ec002808006f1002784803612a5600068144430002e0800d2b0fe2d48018080040f00bebc801e,
  0x814c9b002628802408005d100474080781a919001080812733003cc0800e08023530232dc8010081eebd0002dc800e0812f8f003038802e080018d0937d480140800b1b124c6480045edb74000e4f084000b2080008b080010d033b950026080259d0035b080102b5bd0007e3bb26c003026b8b4003832f3e40006361ca800480800a673ac798800c080002f27bfb080240814ea3002eb8804e0800f170639ec8006b56b80005402f4c8002413e41000d808008c303f160800408061b5000d0881ca8ce5f400c408059f50006fc8086ba4390008a08002f529066c826e1026c0003e08018c1005abc80725dfe2000100800a9300ad40809c080003b0800043093829002c0801a03061750801e0804ffd0004648036420c580022080176300777c80140807fed00649c8058080058f031c2c8044248f84000a0801727005a90806008001b70eb890800e03a8d400160354a8002a0809203001e5481e8,
  0x6c5d80030080a715005b888016155f6400ba08004cf148bd8820a080cab500168c802a080028d125220800e0e981c00360834f570001e8804e0fdf340012080319f0023a880ae59aacc001239f788002208ddbc001a0801d5d001ea0803008008690f81808004bb9c38003e33c5b4004e0800ed562722080e408003ad0af348801e0802fb3009394823e080071f0674a0801a0800f070131b48172080479900b29880325a4664002a1c2b50004c0801bd1003b28803ea73294013806b9ec001e08024cd0078b0802408002f9080037301db19002808308ad0008b8803c081949f000540800e1edd5c004c05a6fc00cc0808db501077c803c0418a4006e092653b00002080341fca88001208018c70edc54801e08006f1208ba880380d5898001802882800b2080068316bffc8018080215b0091a48342080fcb5001ce080ea0a965c00389a4bfc004c9938f4001e,
  0xd866d4008227024003540801b7f035b0881b607eb1c00140811ccb0046dc8072080011b226160805a0801a87005c9c801808fe3c004602ead0003c315cd8000e06068c001637371000c827a2a0001208001cd009224804e062b60007c14c2980014080020b19f7008030027f200006162b8400dc0759e40056080059500d19080580801085002e8080443a83880012080188502774c80180800c1100658c80162f5278002408001250aec908072080116f05901c8030080947b008e5c801a1ff02800180802f750350d880a808001371921488046b2f7640014094e757000014801208012b50497e0802e08d924001405f72c001c0b811c00020e5160002808888ef00003080082a0740004e01ff5400960827d790000c8806608008ad002b6c80582ff3dc0080025fb400240ea34c001c903c3c007a,
  0x1d1e80030a31a28002a170f8c009c3b63fc002a036758006a1b9ffc007408ead8700004480060800dbd008fc0806408007f78c52a8801824aa58004a080017504bafc8042ca15f002ca080258d00d9fc80223a9d5800ba0605ac0050081e44f0012c4805a0800115519c10839001cd90002a022874002e4335c00024066f48003608016db00126c801803d5e40020081d61d0000ec8006083143b00005080162b98cc003c080039773212c807a080759d001eb8800606e104001c62cbec0018080035b0091d4808008003cb2e86648022077ac00284027d88002e082f7ef00011480508031140022082963b0001088056100d8c000a08010510295c880320b92ac002225f950004801e780008408009711a4978801408f96890000108042080164f003bbc802e08d330001408001d300c5488028053f58001a,
  0xb9f10000e6d78f40034077b4400b40801e6d11597481520ffd40001c080b263007ff8803e40bf5c00de08e713900001080280264000230083ba0002e04cfa4000e1335e800580821b0f0012a880020800c070018f4803a08000350800061c2160100660804aed0076ec8056123d88005a04400c00820cec70001e0596dc00080819e2f0000ac806416d82c001a08026f5018a7880100801d350072d88044ca64200064357f480020076e580064080004394269083ea351c84000608002ab080047f00c45100180811cf90003008044080472f0067e88004080100f046ad0800e027134000c40f7540028080a6c100227480440821bc50002b4806608001670dc7f8807c08af600054080535d0048d8801a645634006008003b90045c4803c083228100008c8046062700003e0818b93001604802a610d90005e0800305b193fc805408008150139448002,
  0x247700036080375d01dce480100800c9d2df12c801e080223100b7488138903d0800e601b3bc01983d8bb4004610000591eb130803203f7dc003608001a30476e0818a08013670a527c800c08005db04976480660ac39800060336240104080003508004450be04d015408000a3649134802a08032cf00b928800e81a06c0030080143309560c800a37f788003e1f45240046080184d008a00803804849000720801a690015c4804c082150f00012c803228f91002e62b79ac002a067ef0002c08034e1011d98800cdcda200090c980000040081c8e90001808074032c4800e40f2db00076038ff400786192fc002619379800343b0c40002c03cf6800540829fe90001c0805ec613d400022d4e80002251347400420800e9b00892880300ba3180188adada800421772bc001c08100e1003bf4801e,
  0x427c44000216c11800583a6ff800141d963001fc27283800ea08b62e100009c82de6ea9c8001808065a1003e6880848a81500024cab4a800160cd29c00300dc44c001e0800259c5b2008018087984d0000308042080013702e11c800801b8e400420263a8001c080002908000836e448100502f97a0001c0800397025b4880780801b730e64d8803606383400d208044510003d8803608020ef000cb480060814129003990801808000ad08002dd01d401001e08088430023c4800e08c534d00003880580beb18002c155d2000d65cdffc042008006a3006bc4801a142a80008203861c000c0805c390002dc805c081a32d0001ac81e403c15c004208541df0002a0801a08000670800593025c250082081276100016880200ba30800066b83cc00280800ef9001aac800608083e9001380802c0ab72800103f23b8003861091800ae0804e79001a448006,
  0x80d83700010c80040800e4b00e9f48002af017800d6025ca400c0081da9d000f3c802a080a5e9000858806e02a67400420809805003b688010082e47700013880449b333002e008540c70001b08096243f0c001aa08b50018c08001b1080022d040c1901060804783028ddc8002080275301bbd8801008044db0013388032199844003c08002ab3fb11480663a6fa0008e7305e4001208004bd00a0e0802608162c7001004805e20d3a800120651cc0020544b6400d262c8f000220730d400560800e210022a080240802e9700084883c4080026509bb5080ba08004c719763480020800be104dd98803402c1300006080076d18969c8036536ec80050080138704bd1881480876d800ec080082100385080ba19c784002e0824a49000960802a080042d0392ac8002a71a78002495a4c00076027f3c0020080445900161c800c08012df00f19c801c3249fc000c,
  0x1cd08002e12dcbc005c93abac007009404400c608012df25e2e8817008003e51f89c88036080479900040c805205ffe8000809ff58004c08e06d5000060801e45c0e4001a0858931000250807808456d10000808046ad921400140293840022080026502371880320814ac100070480040801bd700156c80321c67f800060507c4002a08016690030e8805808029ab0043688060099798037ad5004402ec0801ad5006e1c800608989cf00003080240aadd8006c080364d00309080021df69c004008004b1072b948038080b58d00028c80040833325000054801808006df00c21c808c080eab300199480126588f800b208003df0046a4800208211b7001220800c083948003a08015832b6d9480080860a1b0000448004087cc51000024805001add4000c082c4710004fc8010a72344005a0ba27000200801741002b308010081b679000210809c0800cf700ded8804a,
  0x8000a7018d4480a20810c330014d0807a779134000a0802a83056628803c0818125000210800601d22c000208010f3011d40801e06dbac00425800002920ff8c01e04870c009008004bd005dc480240801a2d0050e4801e08023f9000b608010080084100ae0082480804eaf006830806a080006d02d06c800808011c50017bc80600832bb50005a4802a23d958003c080580300050080d61351740012081b4d9000270803008002410807f081ec7104d801ac9b46a0005a080198108c03c80180893d4500001c801c080008908000bf042a1500120800ceb0394e08048183bd0002608709d9000154808e01f2a8009269a19c0082080175d009840810801bbd00020080090713f7b0805401ddb800422841bc002208000fb0800709010081001a0853deb0002548112080510b0152b88408080055d080059f0063d90008080438d02d5988004155a00003203c0d400760af9b00032080b1b90003ac800c03b47c001e,
  0x81f2a1000e28805c058fc0001e08002d70a300c8070080032b050d248002080012508006bb01d3e1005e08004cd00507c808c08001f72f458c80480801b2300215c802a08023290006c8800601d3b40034080467b000654804a80dca00036080143b023fec8060080277f00091c814a08335ab000160800602fb0c00160800151470538801e088adc0048822ffc008c0800fef06ed14811e081c23b000618803608000a3dc794c8078085c05f00027c805a08032cb0111788114080002f080007106a3b1022e069534005a100001f35a300805008004c7080052f008421010804a0f00012080511700418c801c0aa30400540800959b9d6fc800808077ad0008d480780801655025f1c80227485a802100634f8001408014710155c0803008000c108004ff01f361001e08317fb0004c4805e03bd1800080800be90029a880340854f61000030803205822c003c0bd1b3d000004807cb5b4d40036080071f00ae9081f40805d4f00041881d21e88ec0048,
  0x80023905a214802e08000430355208012080102103ecf4802a080d1710001688014069c8000581ebf1000182a4f2000080821e89000190806c0801511280ec8809a592df4001201da6000441a06d80136080c97d0054b481dc0800251c85cc4827c080110b00ce54802208005b32729b880500800f670015f8804608011590068f4804e08003a90075f080240800059291c48803e0c37e400a00804dfb012f0c8066080028708003c701566100084240f00084080114700d328800a08013ff27198c804409480400160805a7f02d900804e087386d00003c80d40630f4001208004cd1f9f788120080006b04b63880100dd5c8003c08d840027c0800647004c6880cc080c3850026d08006624e0400ae080191b0220c8802c0800935738b90804064f6500008089aa810000a0801608861a1000054807453774c00405620ec006e0800823018c5080c47b7d280018034f68003c080302300ffc08024,
  0x800ce3006b08801c03fc9000540800859014b08803e176c3c011401a3ec002a08010690295308094080098901d538802a2d798c00380801faf037804800c080821f00490c80540f7ebc00281c8c3c008601f468000c0805e2b005ff0811abfba3c019c9cd9140056080010d05db3882ac103ea0002408060df012728800a0800c5f0945fc805a080105100af508032080bfa1000c94800a100006b0888d8807a16bf2c0046035928003e101b6c001008cfdc0066126e10013463f71800ca08000c70800161023b8d00320801c091ac170801c0810aff0047b880189bfd78005608086c50029cc801c385d7c002c083c6df00010c80460803ee7050a6080245ce908000e0f82e401ea3d018802cc082a6fb000070816208b3ac001e0803167008f50802e4e3bdc00aa0801867007d6080cc3c5fa80016553d4c00060b1030004a,
  0x8013eb0efd1880680800065036388855601de140012080236b027318800608019b102232c804a04d818006c6fcac000460843ed30000b4801208000e3015690802c0b46980010028878004839910800180802275114d98801a024554001803d384000a080336b004020801a08016af00139c801c080059f003b7c80020365b0001c7936380104080234500dc10804608005cb36d62c8092080031d011980802808021970098108008292ea00052080078d004b9c801418c31c00c408c5c4500003c802608016390fea80802a0800e2f00440c804608006f1004ce0800808028df000f7080be01a1b4001e03295800661dbf8c008a08141a3002e388018207a08006c08007c97f57b080200802af10049f080106758d00072080026500a2b480b00843f4b0001b480640803413000a2c81621800017b3e2c0822e01dc040144094e7ab000024803608003fb00f93080980800653003d40803c,
  0x800a130048588022080031d0094bc80c60800fad0c04f881b8d9a1c8015a08032d1000b64803808011fb0a1bf4801c6b319c004491e8e400460800167072fd8800e0803ebf0005e4807c0321b4006e0800a9320ab7880e20cbc4c00b40801aff0073d4811609010d10000108060097fd0004c1de2a8002c29c3600048294f5000121f799c0046068b2000381ba6d0009a080028d302b5c80723b1c1802d008ddfe900004880022ac29c008a08001eb01a2a08052cbd7ec003266cc98003c08003df01e3e080220801b7312ab5480b60800cb516ee5080401ddab00054044208006e080007f080040f03211d00285db3f4004a0238180030080f377000488805a515504019c177864000c03e07c001a080cbdd000f5080180800757039100808227e04c00620800fe900ef18800c09a760001c0801de101b0d8800608654fb0000cc8042,
  0x20f58001e83b83c00d401b484024003805c00100800a9328d0c4805403a9d40096083a6c10002a0803e0bacd400120380c00022080267b023cf48038080359b00115c809a3dd29800200801cc90053f88040080003b08001751ea2d900540329d00026028604001c43286400780803d1b00f18c801e08000a70372c08014475688001e04bed4001008018eb00dd3480600800bc302466c800c0803acd01ec0c80b60807d63009ae8807838cca802f403bba001a43c1ec801920801e01018a3c803a080013700ce4080480806cc70009f0800802c060001c022008003c18ff90004808004d5005fa0804e04a4cc0042182940003008021dd056520805c4be6d80022094af9d00000c802c08001b711f34480100e598c00060800407326160800e0800af1005044802e088082d000138803c08007ed00edf08044080a32b0073e880280801433000e588008,
  0x80055134298480d20802e790017e880080804bb501458880480292e8003c23fc80003a1153bc004a0800347027cf8800a08034d3000abc801205604000fc54d098006661e83400060800397845c10804e726aa4015e08004190800649005699011e08d45c044c08000531f4354804e0535b80060080269f00e8b8802801f308002a08008231fea8c802608002930207e8803603da44002a077c48006a080038b04833c800e080076d1a6068805a0802d7100a1848064339dbc0026080103f2c9a80800c080093521a078800a0d7bd4001208378fd00015080060eedc4000c0d08cc000208009c7013708804215b084002a0800c89019eb0805808025f700198080180802e97019c5080660320c400300800cfb0182c4805c0f96d4022e08002330233908030080564b00ccb0800a0800dc7008fac809608000d3089a308020050a10002e06c54c004a08236d50001c08184,
  0x14ea280026080059900be3c8076080340f007c208002080004905de4480b408011ab12af3480460808c53002f58805a08005297ccc5c8002079b1000a85bdce00156081409300248c809c69febc003c080402100188c806a0800577013cb08072084950b00024c8056301360006a0800b3f001fa48030627b3400780805b4b0013a4817c0df58c027a0288f00008080015b02bac08046ce62ec009e080065b02cdb88052084339d00012c800c08013d90048fc8012080c7a50009d8803c11ac6000621ea93400a00bd5dc0002257a88001204d11400040fd734000c08004c1219c84801a080046900fe608040080080f0e0d60802604df0c0078080062b0044cc806608d03800dc0518a000bc04a468024c08003770adcf082700803c89001ab080a80800065050020801c0800923437bc88002080109304c034801610ea0800420411540018065e5c0024,
  0x181488003e080298f000c3480300e3ef40016d302000006092e1c100000c8072d2fdb00012080025f007fbc803c07a79c009008020ab00177c805a37b120005008001eb080020903a601002808023a70207908026080279b00199c8084080002908000c70c3f2d006a163578008a080041b1e2e8c80680ed68c002e08000b345b2c8800208002690ab7fc8004080412100e37c80265d7d5000a208017b90234148022080e1430065e88060080044f02086880060801337000d5c8054080295d01bfcc803c080246b000dec80260801c2d0726b0807e07db6c00240ce2dc003aba2898008c2c2ca000940800ae52a0eb8806c6fe9a003620cbf14010201fe6802866707940068080194501ddf4801c02f814003e2c03180030080052700c878800c080006d029890803408013d50188b8800e080637f000df4802204669800240813927001380800208001a5080035f00c4cd000408010f11d385c804e,
  0x807d3f001588828c080233500b310800219b67c004608280930000c0802abed6f400301ccb0c00563a11e0002abb3154000a080058100d638801e08043f9005c1c802a6d53d80026080acbd004f4c80660800071186310800c09f872b000008800a1e3a8c00900800a7b11292c800c0802069052bfc80200c11679000004801649d880001e42d0d400a8080050b61b7ec8026036da801de0815b330002048356080107300ed40800c087177f0000e88010,
]

theorem S0 : RSFrame.seg 52999847000000 52999847996216 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500151450004015554415541055514411555551401551555554555451515551555450555555555551555455555554551555555555451555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555551551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999846991808 0x0 D0 9238 = true := by decide +kernel

theorem F : RSFrame.finOK 52999847000000 52999848000000 52999847996216 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500151450004015554415541055514411555551401551555554555451515551555450555555555551555455555554551555555555451555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555551551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999847 * 1000000 ≤ n → n < 52999848 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999847000000 52999846991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999847 <= b) (hhi : b < 52999848) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999847 52999848 RSData.cov b hb hlo hhi
