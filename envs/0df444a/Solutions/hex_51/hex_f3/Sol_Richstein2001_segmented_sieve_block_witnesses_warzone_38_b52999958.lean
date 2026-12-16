-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999958
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:20:04.052965+00:00
-- url     : https://prove2.me/submissions/7666d0ab-7ab5-43ec-b6cb-65059a10fe26

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999958. Every even n in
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
  0x2e90fc007609c494b00001880c80805fb300c778802e025524003608246b50007b0803202609c002808013df1775c480f8082044900026c8022033bb8005408006bb850560811079e500001e096c1c0054080616f01fb8c8046574830006e08007610435ec802275d65007aa564744000c0863f4000808004e10165bc804e0800df303c9e8801e09c2d0100001c80066e29f0002e0801127001cd48102080150b0413d080180800101145980800c0c5208002605821c000a813d68001203aaac000e08006490038c8805a0801eef00a13c8022080056500297080020800ae7009f4c800a081a42b000258802606d00400520800cb30817688072080074b01da6c806026073c000208010510045a080160800a1f0030cc806e08000e903fc88802809925800364e0b34002c57e674003c080dd17000e848058145dac00140811359000154806608008416cbf1895f8,
  0x154590015608060ad00092480e013dc2c002408000c103dc34801e080002908000591a1b21005402f5d800960800269026f44800608001eb1f0180807c082f5150001088008131cd8000a91a73c003008003f100e04c80660dfab8008a08031430056f480020807a150011e0810e10000c50693a48318080024ba4974c812c02230c001cbab43c001404de64002e08005570252c0802a08008c3221064802a0800f950b08988012024c8400120e6610007a0956301000014801602a15000300800a6f26ccd08068280a800012033b84003c6ff0ac001c08025bd000b04804e940d1000500826f8d0001d0808436cce803fa080016707f104805a030cc0000601a364004a0802eb70319a0842605debc004e0801f9d0044c8806008044ab000bd880283a68d8001208100fd0002dc800c080026b04b66c8102228b88003c0800b15003db080068dfce40038,
  0x159b1c003665ed100014080041b005df882e20801795007e048334153eac002a06e74800060329ac00322a21e8004ca963e000d803309000c24fda8c00640800cbb0203f4805602e6a800221b807c00e40600fc00140800da300ce148042d9b640002a027704004e080078b00281080cc08001370d6be880b208007cd15fb1c8030080069d003a4483022b2610005208002811fc7dc800c080080f003f9c805c085aca100005c80aecae1a0006a080033b02e524829a277068002a08009f506e64c820a08021f5016b3080cc08008e9190cc8800e59384c002a0801dd7000c98806a01e8ac0008075e9c00220800259642f00801a666f6400602cac7400128bbe680006459d640066080254f048850800c2e3be800d23c0784003408010b1001c748384c618b4003028c43401100800373005a44818a,
  0x494d0000e1bcb24002e04e5e800200297b8005a6d235c076e0800fb5006b388006550c1c001c37efe4000208004a9004880800a08301c30001a4802a083f3c10000a8806293461c00041367ac003679b7e0000c08059f50009d8800e080af8b0002848022d6915800680800305011068803a08003e5116994801808944630000248068ad19bc00241268cc001e0800f7f0078e08076080307100057c8048093654d00002480060807859000618800cab6c0000aa080038b1aa58c810e08023c5008f5082c808002ab02370082400800b9b0016808398094f70001219892c000a08497a10001c8802c08389a10001c0802808037f3000450806248a3b4007208026f5001df8805e08077a7011e4480020645280022083a7a10001ec801e04276800124677cc00260801237175b38801c088c68f000060803808008ad0029f08060a86b50001808000e508001c10c51810022,
  0x801337211c18801c0c2b80009004b120033e151f8400780851403000044806c0842b9f00008c80a008002a101d2a4801803795c0008084e0590002a4804c699ffc000c08024050d8dec804a1041f80076081d36b000174801208002e70bb3c880e44ce180000253bc04000403012c004e18eb0800b027d2c8005208000e302c22c805a1a05e0015879ba90067831b280001c030d98007e0286bc00600800b030066e4805a080474d019fc8800c0612c0002a0347dc001a0804c0f023578800a0889c9500012c803e0495f80088479a1800060801993000aa4804e080038f01689080080801c09000aa08030037880002e19293c00080801733006974803a1071600048086c6b900015080020bacb290000048064096d44006008019ab00d8548104080287502ec8480660801e4f0212b08058080003d0744008048067cb00030,
  0x806241000278801c0800e8f011130804e08002590107ac801412d78401da809758009a0801807078bc480aad6481000ca080058f05283c800e09371dd0000208046607104002c3937f4000a0802a1d000768803608a6f7b000054808a094f9800c80800d0100d22880724ac4c40496080535d010fc880182fe2d8000c4fecc000180800f0b00bfd0803636906c000c1c10340050080285b000904810808003cb007c6481620db02800de08a9a40036080143300473080c0080110b02a5308082080176300bd9c8032082ab5f000b18800a0fbf040054080013305130c806808032b30018bc80284bac8c000608030bf042ba080180800f17015e1080608d7470004e080b76d000804802a080056500aa4080060802f2701fb6c8032027290007808000fb080026b097d61001c08031db04def881081b29280182022f1c031258d150001c08001c1019b788044080041b0140f0803c,
  0x3ccd402d039a8040436080276d001e60800c0c2fb8003c043770001208017d50077f48008084f519000154804e08002ab078ec0806608009fd95edcc80640802ecd013e84806c0bbb54002a080003507cb00803c2aba480014081e71b000aa0812c0803517005618801211d81400042fd2c400ba08029050724f880482de538002a081dfc30005f4803208018a7025de080f0080305b0871c0836608038e1004ce48322080042d003630805a08005ab080071300291d0086029570000a0801471000c24805408445850002f4800ca26d1400300800f3114f2ec804e0800fa102fb20800e080b4350003948012027aa0001c080006503c8e8803c08089090015908062080026900f7dc802202ed2801e808001cfc7bf28811a4e3a4c00102a25140020080046305062c801e080d103001658802a0801b37043384800c04f474001c0800cfb005574809c0801aad003984801802115c001208343f90007f88068,
  0x800d8700ca5c802047a874000a080001d080025722657900020818e1d0000d4803408001c104e7bc8054064f5c000c082c29300012c80203dd14400880421ec00720826c810007388042080d489005e5c80d8080100f00a9bc8024084891100038480200802543026774801e8aece000120801e9501ccb48040080008317fb8c80680802e1f04af3c80360801f0110d44080ca08021b5017e5c800e05ea9000c401c0c8003c024ab006260800fb50012f480160800593002aa8802604e7940040033ccc0002080d945000548806a0801ea100882c80200800623012ba4800c0db32c005e080003b99ac20810e0881f3b000024807e080011b32491880c6081f3bb00018c8098602aa4002e3453f00014a83fb80030080202d05cc788018953348005a050c5c002e1a275801740800065029b8080082551300046080486d0004d480020800101083860806435455801580800329388d68801e,
  0xb645580018080146b00154880020800dc90ca864805a06f130005a08029d500062c801c080657100096c802001c0fc00481f08f400100801273073224803601ba38005602242c0078086311500003480ba08015d7001a488010082c567000078801e08054f7000a8c803e5dfa60002a05acc400760802c4101686084340dc4180010243378037a08023dd04c4cc801e080faab0003b8811e7a28e4000816dbe40064080280d00ef7c800c080015d016404802a171048002a08011a1025ac4801247b2900008041d20012c080a76f000d48801e03e4a4000a080668900ca08805c02a5000012080a7ed00238c8070080089b002e44808a042108003e02187400060b97a003240aecadb00000880120a918c0096080018d021fe880ac1427d0001a254c3c050e0800b11005ca0816e082bc450000cc800220fbc0001e4d911c001c,
  0x3e56800242bd97000b44a9e68029c2680300088080006508001750291010038bb27d000940800dc96caf68805008003fd0072f880160801ad70d3b3c8302083e2c30006588046c9dc140042080007113c9c880fc0801115007b90800216e4f40072665a880022036b4c00de13267800f612762c00141d6a8c00960805a5b01a978802a0800ad9009b6c802a08005d1057d408072b2225c0090230e8401785a9654001e0299100068080740007628620c02b404000c00460807e710008a0802a095c340008088fb1b0000748150239edc00420bfdb8001e4e4354001c08016071ddffc804e08008dd16ca88813e03a7f4025a080112d03da688034701b50002a052b3c0042084a75500043880080835dfb000178805208037d5000d5c80ea08098fb000bd0825808000a308001df1ccfe101b6146d3c005c02e4ec0082,
  0x298bb001a829d5a0022a01b944001c082a3c70000b4800e3ed45800107b60d8013e21ffe40054080026b080041b01542d033c03078c00189a2f2400560811f8900082080180302300028107b20003c080008b080023b0ef929007419d20000540857e8700009880ea0804a89029a3480220800d81037d40802628b5a400b20801763001a7080381870a000060801ef700cea48064ccd38c005c145ffc00305c3e24000a0800137023be0821c1611d8014caebcb0001614565c001a08006a1081b50804eb2d134012406a7ac015e0a40b0013e080159130c50c8142080337301c4d0804408009eb0022b8800603deec000a06a1b800180800761004f98809005c68800440800edb0027108102080035b00bb7c80dc080214f004f148014151924000c0d00ac001e5307c80004080224f00075080962381f40036,
  0x80384000c08009c70037e4804203f2000004080425300e658801e19c2b400360c5f10005a080375d000954801808000fb08004fd010ddd000c08008cb00e9f4802c080bd8f00154c867808085db01037c8022080063d03091880060800185515a9c801e63438000121e1b3c00423c0e280006b36ebc001a6042580004085a955000150800608018350e75f48014628e6400360909b0000601a4dc00161ec40800e60817c401b60800685004d8080ca080011908002390d5cfd01280c65bc000c08000e308008e1011fbd007c08006f7016f748056033860001e53076400180808fad00f91c802e020328005acfb55c000c0800b9b087a448084080082901ef848080080f6ad000634804e089eb73000028802a96322c00122a2bf0005e0802f4d001a34803c084234000859c4c400461205a000aa32c68c0016059be000f805365000c0,
  0xa12f5c000c21d61400980856fff00003480580800ed1233d24804408002ef02bdcc802a025138001208030d101717480460273a8001e126bdc002608000f10563e082320f846c00480801271007944801a0867235000068805eae6414002002225c00040803ba70055ec801aaf5f8000541699e8000c08079a30017c080402a26400008083167500017080700800419014d908080080041b0740f080be3933e4023c2befa400d801e15400a00887c4700003c806224e36800480800097072218807c03c4e0000608004d52a61ec802a01d7c0009c08352850000d8806e0812e870006ec80be080118100927080320804339002174802a0800373071318807204102404480805fa100daac80140447dc001e0cc2e00022080067f00383480120804b4301c0388038081c47700065880c0080832d01515880040801d4b011640805601b2ec00ee0800e27002c58800e,
  0x806fb500d9b4800a08082250017a0803e07810c001c0800ce30c57fc80bc080062f00409c80be080064901b8288014080125300361080161b4e8400080800fd3370c6c807089bb5401b83d9bd401480840aff00003c8144080080f005cdc80aa080821f008d5881a40801f75005650825c0f3af8001422fbb001180800f59001bc0811423608800061b2c7c005a08012df009768800c3336c0000277e094000a08001df0bafd8802608079af000d6c80120808f690007a8803c08013eb016e40801e08002659018ac80540c1150b000004800a081a44f000b88800e08086c50006c480160800469021c008062080011b018974808e08001196f0ea080c80333b000460a03d4006e0461180130080010d0cd18882180800c5b08eaa880185cf85804d210f344006e08000ad08002ab029de9001e040604009a0800515004ed880121d45ac005415c5f4003808007550bc41c801208192af0002c88016,
  0x80748d00210c8002026578006a0804c33001a4c80920630d0018c08967f700002881de080021d07c104850608f290006c08006851cef38807e380104000403ff3c000c08002bd137bd4803608002870059708006443244007e0848f41000078805c0570b0007025d8b000060551f400260808423000d58807e08002cf07985c80100801bd700b4b4800c0800355356d3c808c01d084002a0801145058e8880ae0499b4007001b68400200800dcd24374c805803951c000c087d5c700006c803c0800bcf022584804208001cd0399a8800c08071e1018d80803c075828005408004bd013da0823008001f300d900830043bd00004e0802593006fa4810e04dcd801d419612000102b7580002481f588000c0802b550047a0801e080075500c2348078030684006c34b804000c0802ae307716c806008002ab1110e4802a46041000120801d3f0013d4802c,
  0x803feb00d62483ca0800be9025a588018080107b1b1b48801a6eec7c005205ff1000a2b88dec002608001d300b000802e0800af30f5c3480321961c0001008013670f9720806c0800577003cd8808c08006cd0222d0801208003b907966c803c08040a3001144803c0800c0b0e12e48018702cd400040803cf70036548068037e640012bf97d0001608bac310000548056080cfcd0013b8830c080028d02540082d63532e4001c165e94030207e938001c08019db00726080080ed59000060801ec7005cfc802e08007c900bb088012080067f670fec80180802f7504cecc803e080363b0033588046100007f3c159c805408006fb0117548036080e695000228805c0803ae5008440801c02fcb8000c89e9b00038584f80000a085fd9700003c804e08001d30201308006222a74009e061268004e654334001c34659c0006028d58000633f5f400500be76c0028,
  0x8865130000b4803264f52800222441c400080c84777000004825e0801e0b0038f880040800493006c9084b0077f70001202045400360e8b60000608094670050dc8078080082717163c802603a6b8000c86fec00028080021d0daf70803208534430000dc80160800ae7086d60808a5b83e400200422a400300800d8701b6ac80340800b2d002c3480aa08002c5007c70806cbe908800041a2e9000560812a630013c4807608000c1081b8880600800ac10068e88008246488002a0804813000b84803a4ab1a0008a0802cb7005ba4803607a9a0002408070bb0005288054171ff000080804a8100106080161e789c00240801f390a71fc80201c2734003c1bf2fc00c00237d402160800cb301442881b41bb220005a353e2c001265cf88001e07c8fc001e020bb0004204dd0c0006080025f13464080080804ccd0023908102,
  0x80042d004a2c80061147c000160800679008ff480320d387000280bb7a000b008064c7012080800c0d0d180058211a580338080017f080030101d2e901563cef5c03160802f830008d0804a1000043052f348162059788000608005db4f9d2480640c3a5c003e8dc2c8003408002ef00b82080300801145000f00804e080b7950020ac808c080854f000b3c807c080841100093c80300800151018204800201a230001208002e70f67ac800a07e2e8000e3f944c00580ab36c048e2325700096080146b0b851c80480b4dac000a080014b13b000803010a160000c08010a30035e88054066ba00036080060d00a4f48096081bff70015d8803845a5f80078d00a7801080801139011c08814419e7f00030080078b04ca90803a080510b02a2f48014347fcc0040080345705199c800c080f21b0031a4801e4fb1800006080187100648c801208001b100975080a2,
  0x800565018740805a080102b0038a4823a0800b9900e9488228080010d01cec880600226180222080025900c73480360854af300003880ac080008331dd0080c0080004f08928080660715a400540809b930001ec80060801ae3112800801402471800362184940028080010119656c801a0800aab003538808806cd68006e029edc000a1043e80018096c01900001880bc0800407003740802e536d9c00360800f4351d4b8800c0800a391148a08024080015b6cec88800208010a3010ae4807089724c00140835a4f0001c4805e080ffa7000150800c380dd8005a0803c4f005424800203308000a60811b670018b480d20803551000b708248080011501880080ac0540480144080013902dde0823a08002091316dc803608006170246c080a8080280d01df10800c50dfa8002a32d18c00a8080120d000cb48008080051b00b5f4817a080067f0076f0807803c44000060800fad00915480a80814a13002bf4800c,
  0x84fba30000548038080ea430009f4801208009eb02f858801c08000bf080010d040561000e08006d909aacc8042080021d0a64008004080031d006c78802408010fd01eff080984cb3800106080ce4d00552c83c60807a65000ac8802608028db036674817e0800047165c6080140e3c38001239a5ec005218a29000120de6540018080016f08001c102c46d006e098d8000100800bc319e9608020052760002808327e30000f0802c08004a34a8358805406a990005402c138008e0afb9c02a81aa72401080812eed001c6c8466080150506be2081bc058b78002093a378001608313d300045c8056085a1c9000070800408001150406388030045c1800620830bb100004c800a1a88900038080115f000d60804e531724001208088030006e080520e3a24003208023f90007e8803a08016c301b15c801ea247e800206dcdf8001c0cbf7000ae046d1c000e0804fff00483880fc,
  0x801549000b80804c080166902a6d88044057e20006493d21800ba080016708003550311ad002a1d4390010e59e6ec000e02cac801f0080062b01ee8881e80800e0901304880dc08003b9022e90807a0818b5900026c801208105850002488040d92eb801160809eb300975481180806e8900029480f8042ed4002401ce74000a080032b063b70801808000299d55408036080031d080033702418d00143da68400c4084b13700006c811c0804db3000f7c80601e1a5c018a12e658003008000719e4558801414e150008e271b9c008407c8cc01402435bc00420800ffd06ec08803408000c10a5d8081dc08031d5004e0880480802dd3018c68801e080063d5a1504805809d77c00cc21df7400304dfb5c004e080112d14bf98803e1594c4016006783c00120803f41019b1880d2080040900d1c4804403a85c002a080e1e50001188168647a0802b608009c705160c8018,
  0x595f00030154450002408000b504539880040800293007ce0800c0204780050028328009a61359c00d4024c3401de37d13000181d68e000b60801fb5002b9480c4080f11b002d3c80d4084a29700012480a22dc200021a021c24009e05ce900094d98468000e057bec002e204e1000180801b7f00cb40804e080085d096c6c805a0806191001950810e080004308000654100dd0020082db530000d48016080f8e700079880440802cad00112080300804e5300320080360812cbf0007fc8172448230008a0820039000084801a01ee080354203b400186085df7900017c81608a1734000c080b06900027c803c1b897c0032080a535000400800a0807e7d0105fc800e29dc7000be080099b01d82c80a408064f1001a3c804876b154003c468044007c080059905c43c803608035a10026a0807e0c8c3400d808008db036e1c81340800d2142b7bc8006,
  0x80015d74470880440b42e0000c082737d000118803035b5680016523adc00720800fa3003cd880f612a85400ea0e72b8000ea7a91400d20838e3d0000588052755a6c01ac0267a400e20ac4e8006c0808e69000e40801e0801a6b0013d48008036a4c0040120f9c00260b687df00000880845bae600024d43078004e08e1b40010064494003218b678000a6bace400545bcb3c000e51c3200058080157d262b9080d2058e6c002c080025f08002a104cf95031e08001c90800259059a69005808029e9006a68802009c08800160803c17000cb4800e08a19bd000040848c1fd63800664660fc000a0805cd70004688036025b9c001801cb0c005a2b3878005aabcc84010208000478ec740c05a0805a3b01d0c4808008d7dc002267f03800067b16bc002c1ad88c000608164050022188024,
  0x8012d1116d7080cc058058015a8252f4019408008ef01c774807008052db01a784809608002653aef3080360803d970007d4816e2edf8800c008a9d8013408000fb04ef2081680275b0001842be600024021ea8001c08004b16b6760807233870c007403367c000c01cbec00180803c11010d44802208068c50002b88036073704006201f838001c083be000e608048190011a4837e084fccf0003888046080135d08b6a4800808ea02500001480642f0f1c0066080f2570006488014bb7b40001c08013ed01a1a8806c373ef0003e062d2c004854406c00520802c39002880822403a25800fa08018fd0110c4801e25b0d800020838ac00e2113640006c08000d3080013302dfa900180802b3f0778c880200879c330000388012080a6030029148006054ba800407164d8002a1fe0540096a13d78003806f15802f8,
  0x80b2f90003788020080175d0da138806408502970002d0806e08000c108001d31d464d001e05048800400800049108a688036080223100243c803208075eb0001e8800c080aee5000190801808000e3080016f070d61001c10e1c800aa080006d03227c80340df56c003c093ad40072080b1f100a770801e0828ca9000aa48054569de40078080238300597c802a08001d35b9818801a06a9dc0004257184018c07d514041402625c05400804a870010d4800608004a927f1e0800605cf1c000e0f8f780040109d8800027ee104000c0813f25000ca4801e08058c10002e080121cce7400049f77040006080060704c51880080853431000038800455ce30001a35ec0c000a080289700ad88805c081023d000b90804e08009f50080bc8046482e0800540800665c23ac08074080292100074880de080092b00b0cc801c08741f70000e4801a0337d00072081ce89000f4c80161a2f200068,
  0x80178d1d968c802e707cb80008080a3e7000298807e080275301fe9480460802ed30009c0804412ebd800065afbb4007804465c00460800e4b416190805408007f7ae60d8803c8b01d000020802c3500844c809a080c5c3003768804808028d50125e8804812d2a801e8080552b005758805443924002d408006530a150882cc08009d9008380805e22d2a4004a4278b000ba728b7c002402a2bc003a0803aa5000600801a08003018f3f248010295f7400180812d61000174800c31d79c00d208000530300c0808008025cf00a7c080040828c6f0003a880d4080017b011ff0803a08003c7443ed480242e392c005a080070900c2a080380801d53007250819608000112cb71c80da6f9a1005a49d9ea8001a080481d00055c8018080029500b764803c08009351a6cbc8088080295d000684807806189c002a8b8a080002084def70000ec8084084ebd700005c80122ec4480088,
  0x8011a51fd94c800e0818af3000e08805208066eb00318c80ea080608500b340805015db2000280801f4b0041d081e608c16c017012dda400c6080c101009ad8809a21c414006e019f5801200800c9100fea8800c82d6f0001008073bd0004b080300800ae7003270806001c5900146bb0ae401b6588d180048213bf8002810000e3188aa8801e57ee8c006631f950004e0802c9300173481a6080119b005e588268080003b08003fd0658990072080019900df74805a08012af2f0340801a01c4fc000a080ba7d0001f8802a08000ef2e2cb480180aa601700000c80865aa3d80016b4c3b400200c5d4c002e08001cf3c07e08042024aec01340802c41001b64821009e8cc01c00802d7101c2e48056100000d0800067552b09005408004cf0119c0800c179c3800280800dfd02b54880680443a8002e080028753eb848020080063d0efcbc8066081381d0000e080e2042fcc0194,
  0xb19e34004208005d5008598800c08005950139b08002080050b00befc8018080017517b7fc800c0804f7b0010cc805805c6dc003c085582900014480c222e8780042081a4c700091c8052081e0310002d0800e307bd4001e0a49c8003008002dd0800463012449000a0817d9700044480ec03c8cc01320b95880082085025b0000fc80900800df34851b4805c0b7854014454866c0012080014b9baa60803a08045f500bf0480181f1d0c009e0dd800007ebfac1c006a037890006208005e7019aec808a029108014405f2f002d40800c410013988024178e6000960802cff002a5480260816375000148800a17ed4c004e0800a8b12e148800208008bf298afc8010688a7c001e08069b500022880ba0800419004b84834e0804f19008868800c08055fd01497080140ad37800de03ecb4001e02ea50000a08000c50800653014575000808003b303815c8006080144d0aaba08046,
  0x809c01001a40806e79ba6c00120914c000420b6e4c0010080b28b0001a4806208030cb047f48800408c970004e08013df00a08c80840ee6d4001e0800f4d001ad0805a02409c00140fddec00241277a4000c02056c000a080411100726080680ce650003aa1970c008c1453f400d808058f100728c80ac077664028e08003f11d03a0844a098724700000c802408006d9004c4480ec0854a2100002c800625a8a000180814ea50012b0802e08000df018984803c080d6030022748030330c9c0068a886cc001e080035f09a0708012080018d00c36480188e960c012a0801b55005f5880d829d0a8002c3ebe40001e0800a9900a1fc801e282d8800a20e8c94001e097bc8000408001eb0426c0803608e1bb9000054801a080033d0615e080d6aa7b640056080d97300027880280808e5100067880c20806485000c5c80ca068b20041a,
  0x80669b005848804ea78714017841e76400aa055dc80004ad4090002a0804b43001eb480260814705000c1080dc080032913096883980811e2b003a2880fc080040710829080360cd4540010032b2c000c0436ec0056080121d0049a0800c08009f700a20880d6080463900414c8030022af4005ad3b168002a08026c301b00c802c08005090037ac808401f5f400220801541001bf08006080013dc9aa0480265467e80156abeec401060800b1b009c00802a09231c00c2082ec4b000268820a080bb090020bc805e080416b00073880540800527007770800c080015d0139988080085348003c0c51a0008808002930146d080a808002d702514080420803f8b000a44800208012af004b28805408058f900083080063c51a4001e030d1800543282e00028034e3000542ca07803ea08002ef080046900729d0458ba14ec0028089f05300002480201e0d6c006a,
  0x801d63161374802e1a51b800901210c800a2024b94000c080850d00023480560820c2f0015d08082ab6ad4002a06439800500611980064080155f002df08002536df4003435346c006e0847fa50000e880760803e29022c5c80660598b0000808002776ba46080103105000078100017506b55080145a46d80004080092f003d208078080009503cc90802a08002dd00564c80ba0800b9b035fe8802c237c5002c20801aa7000dd4805a6e3d18000e082255f000ecc817808349210007bc801808000e909fec48054080d7cb0031a4805a08000a708002f50dec01007835c130002c16ac18035202d54c004e0803d85001ba8805c08006bb005d40814a080094f03a66c8012048f58000a0800b03032154807a084500008a08036f70087148018cfcf44002e40c0e0001e02d1a401a608005030800829003d49000a0c3fe4002a100000b266fd080540800cb5002e988098,
  0x1620700030080068300a7308016a455cc009e08004630501b880e41f5080011e08001cf080050b014bed00e04e7e2c001008001c908008a500aee5009c08011fb00f0b4806e0243b0001c04b6d8000e0ec33c002a070a48000a12353400960800e5d00268880440800cbb59bae080a008000a701dca0833c029298026a0802e07000ccc803e0869da9000028802a08004a304b2b48012080283f008de0805e08012d100ea6c8038030034002a0801d75007660800a33e5d40060373ddc006e60a390006a080028302c6f4800e02ce400004a50c48002a08032590009cc803008005cf002f4c8038077fd400240ded54009008006470063a4807201d338028208001e704adc4814403adb40144080397d04a6cc8010080102100312c807808003fdd461fc800606703801462ecad401fe08001f3080028102f031001c04c788000e1497dc000c0d11740018,
  0x802d43003360800e094c04008e08003d10adc28806c080018511c730804a0803b53002c2c844e08005bf0099608008082b2d9000710801e0cd1ec02be06d01800ba080177704f93480280801dd700648c801201c95000389a0cc000547f5d88000608005150030dc80ba08016e1001ec88064afb45000085ea440008eafcbfc00148053f4001c100002bb0783480904291ec001208004b1009d80804a0803b710004ac80940800425008514801e0801a350111a88056080310900379481ae0802291002e8081800800d013a2a8084e008003ad080067f008ac10018132ed0006e0801f99043c048046080c2cf000f188092c6ad2c00302a7534005208016f72463008008731a7000840800a630fee488058080035f007578810827dbd8000208359cf0000c4800408007b500d0bc800608002d700b5b0801e50d27c0008080da7b0005a4800601e3080006533a34001e080766f001af08030,
  0x800e170855348022bb4958003c0806023007aa0807208089110033248002734998000a081b3e90000b48018080074502cc64804e08008270356e8801a3dadd400cc049a540016612960007808000e908001510331b1008aab9e7c017072dea4006c61b1e4001e880708000a064e54008408036050157d48044080049301738c805e08010390fb2c88048080b9a1000558809c080002f08000c716f801000208182c00280801a2d0008dc802a04cbd8005a0805c1d0002c482c4080003b0fd16482c6080010f08003ad00ec5100c4080ecbf001fc880062d513c001a06bcd80066080376100a9f4800c62e534009c0804e1d03776c8076333e40012e0940fc001c0b3f7c00420800a61001ae88014078980004e08004430d13a4804608021c71397b8802a8174f4004a0916d0000608021a1008bf4802e02f5f8011a08093950009e480389170cc0010056a3c00d2,
  0x801e070204e880100fb748006c080010708001a51f8cf1002a5b47e400140800bcb0063c4804808024670015bc803c1d30ec0034080a7ed004fa48062c83c80004c080fa3f0014b8804a408494000a08018490084c08038269890005a05596c019208000f10800107520d7901ec0807c8b001160823a01e97c02220701d800fc08006df003d9080780800c7707418080340800a3100298880780263280030080015100b928801201bfb400060801bd71bf588803009f98fd0000188024080326300d050804811ca60002a08054710006e48044096aae50000148004082293300006c801208002cf129048806067de0800600a7c58001a0804717021994809075b72c001808000830532c48004080050b003e648006080195b0069c0802a01f9140054080ac15003c5480720c61e000363faca400b0d64ef4016e40769802880587480444080050b05cc20801008001df00e1008032,
  0x26358000c0800a1f002f40808c08024df045bd88118080042d0800623006709005a07db74001a3430f0007c849678004e081ce47000e7c80e6080406d0013308078a2e440003408091bd000be8806008028bb0019c8848608207670000fc807402041400226c3f6000148844e8001801a7f8003a0e3f1c00480800e27019a34810e080d5c1000558804404d4e0000c080d0bd00627880e4080085184490080541b863801540349b0017a9424d400080800ce502a40480a208115ff001a38801204888c00460800b230266888002080c2b300731c808808000e9027264800208232a50000a080180801fa5000b30800402aca8000e2eaa9400101dc13c006e0801c19005510800a082bba300009c800273b608001edb769402620800bb901c54881d408ec96f0000308114da36e8024e080265300d3dc801c02b9ec007e020da800020655f40036,
  0x805e070280ec8074080161321f2d4801045377400960846001000078801208150730008f4806008005cf524bec8026080071f0027588148bd6618018808243b300092882a012deb80454020b80006061d940000c07b408003c713c700018080003d3441008018812d30006614319c0002080049d07ca00806c092e73b0000288004080028d06c8a0801a4b2224001c0984fc0060069eac000608025190f8e0880020cf49c000a080009708000fb0aa6710002080438d006e74801807b29c0070080594d006aa4801802220c00120802861000dc88042030d8c002c3b178400ee080353b02cf10804e082889b00009c8020080041904e0d4801c08003df00587480b02a073c009c087e32b0000dc815401cee400f20800c9d05c848819608b1ea700005481a0037da4019e1185d0000cbdf7b8001205aacc001601d538002a16a3ac001e,
  0x1f0c0002a080065559f2cc80a08cdda40066080e2190003608030080071f285f00806811009000940382c8037a02b1b4044e0814363000228809c080024186f4c0800c08025cd0795a8802a08044db03368480747be3b40076548400000c0227b8001e08076b5004c2c800808003b3053d64802e080079d028440809208001df08ce4c803c0801b910ed56c800a0801ca5000ff08062bfa59c000c08387c700008c801c0802669008acc802a694b780044080032b004d20803608000e517033c803c080538700040c801c439e3c021208001bb5b50e0879e0800fb50092cc808a082678b0000708018087620000a3c90fc000616074000025790f4000a11866800020808e73000a6c80161e98e8005a080065501e75c80300476c4006c6c35f4003e0805e2d002390805a0340f4004c0800da31eec34809c080db550001748024080019904e3cc804a080eb850031d08022,
  0x6a328c003c147ff400540802c8700167c80dc08010930a83fc8020080266f006c34803408531400020816b7d0014908010080040f54b3708002084db8d000044809c0800209080044f01a59d00ac08000530c5184804a141bd8008208099d700105c8038080bbcf000d3481ba380b2001101079000378080f89f0048b0825e080074502e18480de0808bff00066880405f75880006080010100e7cc80081066e4000a0802e25000e28800c080007f06d83080120260c4005408130eb0002c480140804b0d0032fc801608005a724c7b0800652803c0054082a69100006c80180802c69003f3c80780802a8902db64823c24809c019e2500780012022ce4000a0800f95003b70806e031804001c0800bf500d944802a0800ef904f908800c03b61000120802345110ff480740800e2f02c50c80160808b57011418800c08200950011a0803c08007ed00e3e88026080336b005cbc803a080a34900c9a8800608002ab007d1c800e,
  0x630ee80068080458f0130588030bcd2080142046a9402e8094d02900000c8554081a9570001c4808e31ff800014040ac8000608020270413d4800c0814add00010c80120800151d65970803a08021b50011ac803208066b9000248803c128140008e080359b0008ac806c074f1c0002080111503afe88028080038f00502880320800a9f001ff48034161964001a5d9bd800660bd04c008e08068390050d0800c080078b0884e880680333b8005a080a4c3007f0c806a13f4a000300ab840002410ca88003c08000113a9200801844643000c0088322700009084d403ee68021626ed0400b408038c5005f94804a0802f4501538080220805399013dc4802008002a5005e0c80ea0802141000bc8800c080395b00bf90801e0810e8f0008d4800401f17c0012082f9e70000a88026050f3c005816299c003e0893f0003c08039bb005f78801e08005fb6277948054,
  0x2164d40062080259f0015f88004088161300003080980800af3090440813e10183400c60800a81036c68805803ce58003802f3a8022e0803e1d0029e48006d2c25000de08003f50259f4803a0800b2325f2008014080015b04766880100847ea30004988026af153400100803a1f007c8c800c081e83300021c805a080002f12048080c004350001400800083024280801c0810421000f7886840800b2d0123c0800c0809b8d002238801e0212dc004807923c001212f7c80002080b5ab00895c802e0800133021f78802a05562c007808023c502385c802a0800089c810c080140806f2f0116f880460908331000024802608080650024408016080bacb00aaf48050080e80f0009348030080016101a39c80541d9434002423d64c000a0800b1b004fb08050080078d0d9b70803a085980f00009c801808ade2d000054808a06a338000c08001cf1c91a080080840f6900041080180801e0102ff608042307b2c000a,
  0x87682300011480200bf834004c03ef1c003e0a4018009613fc3c003486e5b4005a08018850233a0800814c450002a1914bc0030258464004211589800280811cbd00010880180bc898006e083b58500011c802808000671763ac80ba080543b00d668802a3b93f4005001c624006408000b30800167019e9d00ea0800101010f08801e163ddc011c3014ec03880812121000444845c209b8c000208003c73b4f988070080013d08c9e8800245247c003c0b2ef4004c08007cf0272f4800e08003710353f880040800e3b0a37d0803e080076d06ce44802a257f80004605052c005006ead4000a01df40001a08004bd023a5c801003e754006808011a51c382c805e075f600002080348100069480540ae0a400240bc0b400781d534c000a0366d8001a48646c007824cdf401ea0800eb908c910805a,
  0x8005cf046ca0802416ed48001808122e70000e8802e139e9c0146050900014408060bf006da8807e085e0400240803eef01c78c8028099da40102080a099009de0800c080082300502880aa0324c4000c08284e10000d4803497923c01080a624db00000c800208000352809608004080023b0082388012a06854001a03e980002805829000240800a85455478829c02ed50028c4dae5801b61138ec008408001a500929480aa025250002418e4f8000408009f500fd80808008003cb00908080ee08001bb0251ac804e0800acf06a548806883dfb800305f3368001609dc04b00000c80080f6f7c00ae0dc240000608000df080031d098c9d0022080a1410066f0803007a9100074552d58000a080b6570007ec802008001d300a8ac811232caf0004208002a10241bc803e0481d0013208022250033bc86900c5014005208006233367388066,
  0x80268102bcb0801a0800b930f6acc816c08000e334beac828808015370038ac80080802773001414808e0ad74800f008295d3000138801ad5afcc00100801aad02982c805010fd8c0046184d58006008007510145c8827e3dd64400ea080016108001c106cec9015a0806ac9020c7c80420743a0001845c8d000243fc6a8000e0802b13006f3480668c5780000c039388008e08101a5000c2481700804b590009ac81028fb9e8016c08003a900b0d081521d7ea4005857867c000e080158f004720809003be00002208000a703360c802a08015d701f698806038c77800860927ec003a0f5e680006b81694000e08009eb00710080be09f1fb300000c817008022f7001fcc80820800167012de0809e08302570002a48064080023b14178c8024068fac000e02b0d800060811ec9000784805808005d500b6dc809c026cc40164d697a402e008007c905292c812e,
  0x801633000c308008080018500eb60801e0808189001de480040801d1b014bec806c09d56c0026080ee49006218800c02c420003a0816ab100195c807e081c11d0007b08092080a3a5003994801c0802b5501c20c801a025fa000880800035044d9081020800925007584813a025078005a2e6c7c00b208002391647c0800c080069d08007c9003349004208006df020b7480984d563400e80aeec4000cda96f4004e080022d7fb0f0823c3c52b801da0277dc00fc5dae1c00220809185000858800e41f804002e0390f0005a08000c708002b301db2d00120809ab700a998800636c38400b608000590616c080ca0800377018fe4809c0845c40086080013342b52880b4080035f08003d7018c81013808600730000d0812a08028210058a48044082cf350009748016080060d39dbd8807e080026916f35c802a27ee08005c08002510fb000800a0c0da4000809f6097000014809677f510008208020ab0010a480ae,
  0x43a49c016408c8e6900002c80240800097028db4813e080ae67000c50839a599cac0102080061f05d6a8821008016c324a2488030082ab35000198803c097740001e19836c00988afc8c0012114d70000609f1fc000408021dd0176ac8020a6732c0030cb3ecc00ac080008b02475c800e0260a800be0805c4b0007748018081eb510009cc80500ae4c40028080002b061a3481bc037e0c02460800f95197b0880ea0802a550006e4803833ccbc003608000c703bbe8801e1d9f1400069f0a90004c24dc68005c082ae4700016080de0cb6ce5000004807e53ed7801d41f4ec0001e0e785c007e0ac0681000008801c053fd0001224192c006c249da40066080c1bd008778804803ebf8001a08021d706143c805208034450754e0801832e9b000d80800fd326fac08488081f693000230801c1b0048002c3961a00058,
  0x8f801800a029ddf801f202a414055408008a5118094800c02c75c001c0802443079bb4804879317c00124660f8001e082fe0f0002ac800804e28c003006899c004c0801d4b011cf4816802c4b4000608006d30bd2b88002080157f002f24803c12af94002a0a7b003000008804208001cf2fb2148018080063d006044802e08011690044e88014080277f0016d08034080b8750088f8807467762005a0080293f0078e0802a08009d900d78c800a08002bd49f8188066034e6c000608020ff0011a08068080a80b001850801e0e88bc001608005bf6de0a8801e38d4bc001853ac6c0048080161b016b84803608002a185d2808096093beed00000c8182080144d0aedd0809a0819aef00078c806c02e164003c0509340026080074f002a80800a080111502d834801208011d100e298800e08002efaa6da4802438a32c008e08030e501204880440658c0001e0803995002c6c8004,
  0x8003fd01799480304cde4403e002fbfc023e08007c3176b8080600801549000b4080200838a73000080801c08013ff000e88809851f958005a01c67c001613537800300800e3b01a9b8800c1509c0001a4fcd740028c7f86c0002080026925ee9880580803daf0106f8800803f7a8000c080102502e9a0813608000f12399ac805412273c000e7b48d000100910bf900003081f20802d7104ad8481a427a97402f46cb01c007e0800035046200801808c937f000090807a1b6b74003c2c2054003608024f70945c880280800e71005508800e23c23400421d3f48000426fd000074375bd8002408021590111708022081101500042c80262d02c0003a08046f9045dbc803616866001d00800af12c8f408054082fcc5000358801e07c41400160807f31002b5080300807cf70005d080140c33b8002a080259d007a8c8028080061100e3c480ce,
  0x80051b835b60801208022b700092480120ad20800060802eb7000624808a084239d000318805a0803aeb02a48c804208000e301da00801a0c6255900000480189e9704003412b574001808002d701806c800e080da510005a8808802f2980044080098f082670800608520bb00002c80420800d0103a9c0804008013d903f9c080785fef500032080a3b7000ddc80360800e95050f808058812c7000c208002b369286c831e08ea8a5000010834eda13ac009a0801f7b001ec080300f5be000300801aff00d680803221259c000a080803f00a12880869baf7c0070080025101c1348006080142f06b6708054080020b306468810a2685a4002a0800443253600802e03b4b4004a08000bf08005d10359f1001c4f8eb8015e0b831c00724a1d28000a08044d7000e04800801b32c003408009350028bc8072024b880042080005908000adaeca15001803c63c002a0c06c0003c080183b03fc788096,
  0x8000e9080024103723d000803a7e4000a0800503007f50809619833c000208946d90001008036080011902578480166122b80048080006b71f538803203e9fc00a60808a23007ae881ce080032b00963c8002080f780082080020900f7ec830e240d180046093b1c001a08005ab1cfd18806c08061c9012bf082ee080800300097c800616d218000448d020003c869f28001e9da7cc000cdbcb1c001e08006f703d6088036080100311e77c80fe080cde50006b0800a080664d01f1ac801e04e5a00042b9a00c007408004c704bcbc80360211a8006a0d4db4000808070f9006ea480420801777001960802201a8a4006008247a300006c80260802f51006eb0800604351400160800269008d18811c08000c104dae0800a2184cc001e19da90021008001c908eb30801456003805ee2dd214002a08012b3066998804c080ca9d000240800ea2782c0082,
  0x9d9dc1000014806408000df071afc80c21b723800041b29a00056080022d3df21480b809381c01920ab72004ce0800b99003534810204554000380801f0d0051508054080db67000aa8801608000ef02252481d0080015d080025f00e05500060800c25084cb08016162c3c0080247a0c0028080001f0f4c2c8012261870002c0804bb3001078804232806c002407407400ba03540800040806253009810804e1a673c003c08025b100543c807e08000470aea80800208047dd0111ac801806653c0022080013d080033b00cbb9001a080712100bef4806a0800c2f00ff00800e0b9434014a1861100094080093526dc188092035894033a08004d5047f70844c027638006c0800d8500d4608010080b0ed00c600807808011ab082b30807a08161a50000dc801808182510012f4801208008710023d880520804fa90393cc800e080ab5b005ba880540825b050000e0802a08019db0e6ecc80600802fed0404d4807c,
  0x801a210263a08042080991700825c8006a031d0008c662ac80018080044933171882fa0810967001504802a021880004c2b8468001e08000ad080010102190d002c41ece4003a0c4c20016208006c502a5c480c806ba5c02344c573c0312084887700020080640fbe980026080020901bf04802808060bb000edc80140800bf500ab4c8052081e3b9000090801808005ad0092a0802a0867f6d00003c8030abacec000c080085f0320dc80660810933000198803008000c1d10e9880320800eb1223724801833592c005e082c0090006d880540808759000c908006083b52d0000cc80060d9cf80134282b500046076dac0012309a8000020255340106236df0004a6d0edc000a08020c505f448802408001670c6780803c02af78001208007370224f4800609ad88002a0529a4000e0800fe901b65880460803a6300f48c80180811a1f0000cc8036509dc00026,
  0x1dcf0001820cda0000c0800d4f003cc8805a1627cc005e08b38f1000018828a01a984010c08040df03522c80121afec8000c0818ee90018308038080094d0041c080460803023005dcc80369ff018001e0801369013eb48122080303b000bd8812c0825e43000110835808013671088408020089a80008445e948000a646fd4005c06d744005486acac0034080a81d005ba4801e08003b908a2a0801808000f1164eb0801e0800493003b7c807e0801ab91bf1988098514d6802140800c8332aa2080060802dc70073148050b62ed4001c0625ec002a01f428006e080665b0126c4803408321b500023480200803d3702c6d480d80aca6c0054080064902e274803c07fd74006408017cb0791ac8164080618700187480520800cfb4f5d2080c008017f305eda0817008001c900c9808010080007f069360802c080dd69000e08819008000530cf16880c6080041b18aefc80c80800d0102c7f48016,
  0x804c0d001838823a08002231934e480480eb69c001e0800db7029188803c08a380b000020800a0801ee30017c4800803684400662455d000460800aa90018e480060809007000df880b6080dc0d001a5480481c77d4017a0800a1f1b18688028626da8004808099490005b8803c21e3700012055794008a0809829006dc880060800373004ee4801e080bd4f00a110803c08000e302026880127e0024003208009d9008ff0801210bdb4000a08016a901ef78801208123190000cc802c0801e1700bec480c408126f70002c4801825eb7c00c0080109d018c84818602209800f05bba3802ac080496d01b2a0808c1acdc8009c154d90001008008c3134d9080300804c990007b08018773a6000560bc5b4007e08071950169588028080064d0029e8805408064f70017408036080018d019dc4813802105401bc3aa16c003e378250004e0c015400181b55ac002a,
  0xa2b25c006e1000043086d988006446ec4001608004b10843f08012080316d00525c80063be8c00024080bff30003488020081132700027880420803dcf000a9c80460201d8000c427e30005c080f679004ca880240800139048370800a095b59d00000c808421bcf4008c19120c0034093a60300000c8030080015109a34480c20925d000f01b4eb0025c233e9800b02a29c8044808000a708003e5016e1900cc0f831000920802f1106ad9c803408001f3007fa480140801c55015dfc80ac2c3ebc000605eb78003c09e8e00014080833f002918800c084fb4f000220801616f25400da294940001e08018d7039f2c802a0827be3000070804608052c702e344801a080d8e9003a7080ae0829fff00007c806c08b8fcf00001c80480ebd6c00180800e4b0031f4802808000c502becc80540800653089fdc80967bfaf800662bb4a4001e0802629003f9080e64335bc04b6,
  0x93ca0004e081453900067c800c045b5400067c6ba000228f25e40024080006d04a2bc800e04b8f8007619f5b40018080d42f002d0c8518080c4a50044cc8006080af13000160800a0d6d4c0012080103f106128801408008e13fb300800608165650030ec834208034bb00101080a60496a400861e2bb8002a1d2db400640245640068080d10300259c804621e520003e080f8ef0008fc80161663380066083e0bd000234803635cac00018095054100003080c80800ae516ea008082080735b002304800208035b7043a18809a0250a4002a08274150002d0805a0807f1300daac811c3770cc00a6080070915f4c88048083fc970000d880b008000f1056348802a08b835100001480ea0800fd30030e080a608070c301acac8050025b3400b80800bf500293487b208095bd008c60805402b9e80004080d687000270802a03507c0024083b00300030c8012080023312e9d08036,
  0x80152530940880060801b6b060504805a0801e3d004c68805008001010e06c8801c08001af00b280806608002a5667d1c804e080050b10b3a880205c7cb8028e06b5dc012a8a373801a609b204004c080008908004930413ad03145aabac000c080084174eb2c80400a08b4003874d344004015b22c00540202d4011408089f50006fc805030c2240036b3f16800160805a29000bf4809e080037301b1d0802808025130ef34080060800713002f0480f8080041b01a26c802803b73c005017cb2400068ee118003c0802597002bd080fc1ca408035206212400120802fe70008108006080019134fc8c800808003b933bfa480ac093b7390000248030080377501cf2c800c08001f7144dd4804208019ed01086080c608b9143000024842036ce34000608000e30217c8800e08008710732ec801e0df1f000240800dff0639e8801c04c410003e0954e17000014802808000e9080013906444d0002,
  0x8058d300162c80ce0a5534f00000881a8080009703ae4883f80802b690028d880300827617000688802808017ff0087d8801a080040f0695ec80100805f99002cf4807e0801813005f2880140800029080006b4138410012080312d000584807e07cfa000a0045ea0000e0800133046bac8016080107303c708801408fdfc7000050808a0843c99000134809a080ab0b000738803c08009770152108056080b21f0046f4801608000290800119d09a59000e3071440030546494004c085100500027c801e08002d70343688114022da000ba08003c7110db4867a1eac180004080fc29000570801208001b147700c8066080122b00d380802a9263f4001a080024133e66880d2080fc730060f4803c08124970030d4803004f57c002a0a1518001e080008959f34480ae01a570015a080e2c900030c8008594a7c00040241d4002608006d975f148803a0f4be4003208016090022a080180800dd3007430803408005030084d8802c0803bf5009370804c,
  0x230c4003608023ad0075c08006bc162406e0084126f0001dc80300424f4002e080095500970880f2080606b0033f4800a080128f0729c0806608002b3014484806e10ebf800a80689480046082387b000654810e080f6cb0010e0801e068ed4000c313d1c0026081b5c5001b808004044298003201fc6c004ebb5b18006c1158a0008e080279d00a914802a08048590214b0806008006170847b0800e062b7c003a081d60b00102080200dca6000120803f65001424800a50ed88029a080157d1137b4801a0800cb3409f00801208055ed00b774801045831c00321d69a8007e0801079000fc4803c0803091006c44806008000f10aee5c805e01a3b800080800373070ec880420800755bd6db4804222387000180802ae3000560802226ff0400322504380028020958003e0eb24c001208d3591000038801e046dbc00580800d8d00c60c806c,
  0xcca9400101f7904000e080023b02461080460243b400320811de5001fc08034080099b3428588008080015b088bb880ea08360d900004c80c4056fac026c0888c2d00001c82520801d95171cb0801208010030143fc801c0e0cdc003e080018d08002090d0e090082080005308000bf0558fd003e080d711005d3880243eb01000a20800c9101de84808e0b88f000e408002bd00886880de08003f15a8784801e03609001160803dbb001edc802291b3c000240800af10a75f88036069f9c00420800151049908804456f000002a083dc8700006482fa096cc801c8080e95f0004188088d005780026287d2c008808013eb00ddc4803e0805d4100ab408198a85f9000ae0809805002164800c0801b310031e4800408061ff00bb5c80380912b1300001c800a0800a81006990800e080050b00860c804c0804e370021b480c67df3d0004e08003e50041dc803026d27c00a208001cf017d9080200d48d00052,
  0x884ee700015c803053c1cc040a0802ec100568080040293e8000e07b77c00340351e400c208034ff000770801e0802543006164801e08048310003c880b88490d80014c282a000162e63ec00300815ac300237c806006c72c003e156a58003c0800419026de080160801a891dc9f48060080b4b5005f0483d82e03bc00260803623008188800c08042dd002d20800a0800259209e4480061659000014c5a2c8005e3d677c007e080046329eda080541840c803ae28dd84001403c6d400421e50500036080501b003634808a1a9770010e080098f1e38d4800630924800060800e5d0049248072080122b002348808829fd180024874380008c79d7b8002a061c1c003a080015b01ad608120085cc59000060800c08010fd2bafe880b6038a5c0028513144017008010af00e7f48016054a80009c08b0719000018806e,
  0x80048b0ef0dc80304a1bf400a831343401320801df5181c98805a0800b992338bc801a08001cf079f40806c06395800840687e0003c039e18016c03ef10018e0800d2d0016f480301200ac000c26d05c0016af6230005a2a0174003601bcf000143ffe48000608003b900eda4801e0d36c000d00804a3900102081ac03ad180318080041b0800599004869002a34bd24009c08ff5c001c102294001e080074f01ba38800c713b80001e488ba4002c0550cc001c080119b15c24c80b608006fd0abd18806a04ac0400660840a1b000138807ab629e4008208015830045f080320e233c002248961800180355c800660801c13003bac802c087e3c02c208002e70076b0801a0802803089a94801e080095900d0c0801608022e50a22dc802408016eb13fa7c803e080281300ca30816604f62c006edb3248009a,
  0x8003df080048b0039c1001a094dde100001480520800329247008814609254e500001c80840803a5b001f7c82eed25cf800643194d000260816a5f002fd4807e0dff88006a08003ad2221bc80324489f0000a54a0ec00121126f800140ee8d000065dd92400220800a57044b80807808009e30068d080a20b19cc00320808d85003c28805408083a7003640807c08000bf23bfc8813a0819583000094807e0800c91001ee880e850e8a8004802254800260dac3c0016080005908000ad08a301012803875005e208c4eb500001c805e0807f6101701080180cba00001228fe24005a07b4f80044080b32d0010a08036084ea790000f4808a08009eb8ebca08004080259d000b28801a0995fc005a2c489000a001d5b0014408045d900a518800e0804d4100074c804809de04001c080033b03f1a4801804878c011408acff700002480ea08001a308001c902bc0900ce101bdc0040,
  0x1f679400660801d750169f8803204b61402f8cbd47402a80801ddb001aec809c080acaf000c9480720800fbb0071c8801282b5fc00460800bcb196e488066c79c5c00bc84bf74001208094690006e0801813ed10004e1f7164003c08016bd046ad48028080039723ea7c805a2937a80102c7833c001e4faad8010828555800621f46bc004e0800653005c0880220800dbd62ec1480262375980012021b7400340804be500432c818c082d35900015c803e0800c07002c3881c008012cd06c5888344080058f005a10807c0e2638001842eb98000c080138704b4508056080325901840c80460805e730007f88020080020b14b5f8800a048f9c0012080234500b400808608196b700089c804e0800119b75438801c080006503c96080480800fd93906f08056211ba4000c0800edb01f57c80640827c2b00099c80c21000043228c8080d808005ab030d9082f808006d3002ee08090,
  0x2a32e00010080028716da00802c08051c100161880600800083080022d0aef89005a0fd444001808005573ad85480361db9180036089f31f0000f480160800425027900801808000f102163080680ce200004c8b348803480808ad10002288068029128004e0801d71000ba480127128c80024080089b1f6f008030080018d08002410aaea1003a08000c102c934801e08011a5000e10800e0887bf500009480a6419268007a0812689000134806609665804542245e0009e0800f5b00169481020828d510002e080160810cd300164480122f469000380800acf001960809a08009774cee6480843f537c00900800b231d80148092080061f00e42080460806cc7019c4481b208008c322e5f0804008016a9279690803c1cca5800540805efd002370803847f1e00090080a469001580801e080a745002bcc8028080026501b1448002027430003009996db00001080580677a0000e080177b00ebfc80e408047fb01344480dc,
  0x47fe2c0008094ad4004e08001eb0800269040aa90028055cc8002c0800c9d3cf1f080127f1d7c0034188d0c00300d571400bc08722f300002c8088052df402e2080007f96d75881680800ab5016e788050081b4690009b8801032671800240800e5d16980080860803db5032eb4802a2ddca0028e15231402380eeaf4000613402800200747e8000c062210003408023c50122b8805a276abc0018244dc40032080131901c900802a080258d0d712c803036d3f4000a08008e11e3798809808038470006b8801208014e7015214805e080492b0098288042080594b00b244805a0806409000db080380801997000e80802e080c8dd0030fc80b40aaeec0122081e527000398801209439401c6080016f02653881383b02c80026080042d003a7c80160ef0a002d60809a9d0005dc8378296b8c00180b88cc0014745ae4004e0801fbb0043d08018,
  0x80595700031880680770480016080191b0dbe04801e0800b5d0021f0800808006d9013780800c032f080028059fb80006080047f00c24c80fe606110005e6121a4001a088ca0005a0822913000b9c80d00a7988900000c803cd85c1c008c084a42900005c8052080028d028db8802c4e6040000402431800808930c800280ad5980014065cc000de1111dc07ae2c81b8000608079d5012f3c804e0800035080004999300100300655e0002c100002f1f6588801019d68800440534a0005e0811c3b0002dc803809c484003c0800133019cac80700800e5700ede480681a171c004c080098f003804805a080072702b200802c0b0008000a0bdcb4004e08ed6790000188024279510001459598800040800199019980800c0adaa8003835ce88000c080025101b320803a03d734001401f48c00340833edd00024c803c,
  0x96736b0000248012080b9d1003b1080361d1fcc002409315c000c206b2c00141bc4dc003a0809199000708804e080007f17dccc803617df60004e0493a40048080385f00135c8038086c30b0001dc807e080163d0e1068810e13530401080800dc9001334800a2f13480024081081100048082421053440030082be430002448028080211308046c804408584ab00010c804c09543c70000248036972e40004208003a108445c801e0800251dc560082b80800773010b3081e002e59000c808002ab06d2408034081c7b7000b2880488a2598002408002ef2b0200805aa76cdc007a157798005a0800d0320d0bc803409cdd4008a084eb9b0000d8800231cd1400180d5eec005ab68c40004808006cd0a99708036080042d0083e4807e45f7b800941c3da0008c080047f0204c880ac080001d080004376f891003e08069b300331c806a0b742001e2205e7c04ea,
  0x6e9180006065b9400b201f758001a08025f70059fc810222531000e24385c400380855e6700002c803c080158f07fde48216081d50f0014f8858e08003b97a1304807c080060d1a47a480567430d800221a6484001a05b040001208000590bfa8c805e4ef8a0001208002f901bc9c801e08000e506ae0080a86ad4f0003608009a3601734801208068ff002ee080502e4780006611f3cc00c00800a131d99d4802208021590858f080200801445359f30803a080159702151c8036083428900009080140800f2501bd888010080019908002c50124c9000603033c00060803121004fb0803c030f48004e0803bad058fbc810e01d7c000c00800137a493408050080098921e8a08018082112b000250803608161a100012480186a483c000a069840003e08009053fcd7c80dc5d33cc00b40804735001f8c8440080969d000184821c0804c1b03b464807e11dfd0004808195070000a08016,
  0x80094f0aec1480a0ae518401a608089ff0002f882c808003590288d8803e8b17d40004080049308004cf00a945005008261fd0003c4801e0801aff0008d8801e0800071718ea48018ddd52c000c080a52900190c805a0e3860000a080800300033c801a08001ebc3be28807c08040f70004e0802c0522e8000c08020b9013790806608031b101030c80fa080040f013710808004ed9000407e5eb0000682fb5400a8422f04000c080051500c9cc80a8080125f02451c800208027d102997880460800407097fa481ac0f63f4015404d94c001a080025100a628804c0800b03007ad0801808000a308002331484a1005a08003135e00bc801420e5bc0078085c50f00005c8150080069d1683348474080043f14bc3480641bd8840012080067f0fc960808c0bb2980010080675b0087488060080152b009b2880180801421038a48803c080d2830009008026303c8c0034025dac001801d3c4002a1933680068,
  0x5c9a800840800a610046a080b81abd70001208210b9000204801e0763b0005608022750061c4801804de34001c07a3dc004e080007f06d0e0804a0800407015d3c801e98c63000be032fac008441493c0314081116d0006ec802a080554f01e590801808001eb0345208016080669b000a14804e084d08001a116e7c004e0800a81001778801008009d90193f8802a08002230f42cc827834370c0138718684004608122350041888018a01cb8005618758c00420a03e8008ed094c4006208023d5041f78807275cd3c00040801ec100a13480661d1c30004e04c71c00320800e8f001af080e20800e350fda9480500bf2c4002208450590001c8800208074890026fc80dc0bd98400c61b060001b00268e0024e019e4c007008000e50157ec800801e01400540804d05007d6c8088080f0f7005d0c802608013ff172fd0801e,
  0x8007090379b0815608020e3052a7c800877d88c00548b330c000408000670a253480480800277b50914805c164c3c006605c0f0005808002410a11c0813208003712427fc80740423dc003647f9180004159480005c0801a690282b8801e25603c0126080080f001dc0854c08001b700dad880240802831001ae0804608004eb00a35c805008bc5e100001480040800e8f0987848006080357b030a20803c50f3e80050080193300a078800c081285d000c108010076b900036380d840032080013d08006c500f4010088c0e970000208008bd071b4c80961c534000761019c4000206ca70004e0fc5cc000c08059f30012ac804017439c005a08005cf04e07880860800a7f00df94800c08271c90000dc805e024df8003601c31401f8081c265000174861e089444d000030800e028e7c0012ddfd1000180802b3f0044008018083f53b0001d080541d58e80060,
  0x48ed7801e0036a0800382a08c8001670116c0084b82a140024029004001e085896f0000f080026212ec0046080092b0224a08020ae98200054135a48001e2f79f400420f4258000408006f700a110800611166c000e080e575005888803c2e07b0000c08001f3a398c88030080222b000d28803c08008e10f72e080c4078c18018208001cf75e75c805a08000ef11c9208040054ea0078e08029e3001c4c80220803275014f40800859623000220803fad0245ac800608000c501da60802a09053400480802d0704e6cc807e097e00001208010fd0040d4805607b1700036289094001e18f89800400800e87006228801208008f541beb48002080015b23e8e0800c0800c9d34f1c88022081468d0000cc804808cae4300003c808a080035f0226e0801a0800de5016d6c802e303090001808009e3002ca0801e09a5f6900000c804a1b1f100070,
  0x216e0005a334fc4016c0804f6d02aaec837a0a522001fc081e3a9000618804e151efc002c50402c000602f8b8002808007d31c4358801a0800ae503791c80280800119080061f01bd7500440800283006314801008072070016ec804a07abd80024116a50005ac98564004208118a3000128801e080487900269c806c080359b000d94802a08032cb000530800a0c3144008a08b386d00004880b60801eef0a34ec82202b902c008c60d45400160800ae71259588062a561f40004042a14001208069e5018b28803e7ef8fc0016070b000042066d8c004a080010121c808807c02e23002941399c802042267400044384788007008c16090000a880e6c204a4001c08009d908601c807a0801b83003260801801b47000fc0af258003c080027702c740804008001b700fe40800608054d10004748008089570d00002c80fc0805bfd000e24818a,
  0x4abce400162724d8003008107e70001688044a47a60001e086fdff00004480d208000590784008174021ae8036a0b085c00e60802681006d5880400800d031f9d58800e0822a1d00009480520874c8001213083c00780817fdd00063c8002080011b25f52080240801fb506d49880580eb8d8002012efa800487d9db801b008f0fbb00005880780891d9f0000f8801208003f5485e6c80ac1cb15c00060800407147a80804824291000bc0a6b5800228100b4008a553920001408025970f3e18802e0800443009a2c8054579594014c0801279053f44800a08006a3012fa88422c912940082160e000038080587b000b508010952e30004e6d60bc002609085530000288004027a8001320f326400b40802b2706e9c4804419a3ec004608001a507ae208060080063d004b60806e5fc62c0042d0c280002808001fd16c0b08008,
  0x80010d08002a5027aed000c0a9c5c00980805fe700046c8024080009508000ef01ce4500b2080008b08000a3c6d9f9000c080788b001b308090080edfb0002708018785160000662742c001808000670499a4801803179400ba861480002c086776f00017880fa080229d00270c801e08008ad0090a88008661c780102080335f02606c820e08d2d91000018830c0806f8301b6908158080281b0d2e00804687fbc40018080121f02c60480300297840012080669700084080680809c2b00d150803008d90370000508018261620002e08000290e63ac806e08013f3009998801e080011b21320c8072c16a98008a11a9bc0264080001708002f57a12850010156594007a080033704a9d8809c081160300062080820802ae30639cc80b439e0c400b6080205f140d9880ee08000f1017454803808589c90000ac803a8b7238001a02d644007c0804a1d00078c826a080007f08000df0a93f9000e1c9f34002e080011b080013902fa310066456cfc0008,
  0x80a0f3000570803c08043b50036a88026080d06f0003ac801e01e230000c080f76900030880520800577008d6c805039b26c0030185854000c0447d400180805903003404801e030e900024047758002402fda00030080d4f5000200817208015832932d4804a0800a3d00f90880e808006fb00532880562eac84001e0994300046082662f000ec4801ed8844800180efe3800780be60800e00827545000e78819e264d24031e0d70f00234080187f0075b8804e3a472c0028080033d574cbc80240800e5d001c148060081210f0008c48072081e209000f30803e0804bad016814801c08000b308001c111eb9d002a088628d00007880800c07a80048170a9800640801a6900a050807a0695bc00e202422800540fd3b0007e081c7390000fc800c08066eb001644801e080006d0800119036f610030080083322e900804a080032b004c4c801eb16d10001630a8fc0024,
  0x2f41c00040b148c00320652280090080b76d002708804208028bb0121cc80160802c87005c588020080199715e6d8801e08165b5001894837808016f71e90c485220801ab10d24188010081d50d000258801e08000ef00fdd480120c4a58001804624800080803b0300336880460800fa702a8dc806608007d310d0a0802483c628003c02ade0005008001b700ebc0806a0800ef90b301c8006080da7d0001e08008058310000a080134501788c80241bd19400080f2894004c0813069000f5480b608000f10406a08016080085d38037c80780800dd50505bc802082b274005809b957500000c8006080142f0247088014030e60003408001bb51b5f8803c080112d0d9bc0800e02a1240022082943b000120803c26188800ae08048e5015c9c8008161ee40058080078b0023ac818003d1f40246129240006820f150002e08276b500039c807e080004f080035f0edaf9023a08000b598a42c82fa,
  0x80955d0005508072080214f11adf4801e0648d0005e0810dc5003a2c807a08003ad0067c0811a3ac5bc001eb8183006f6080009703632c8004080c2cf00018c8006080038f15b8b0801808003e5005a60806e08013af003b8480061537d800b20800ad97bd80c800608040b1001188801806a5a80002a038ec001055b84c007217cc70005a080e8eb000e3480a810032c001402a6a4001002d174002a0200d00014053ea800a8080321d0038d88040390228007408201b30003508082080b37d00858c823608001a5080042501e7a1006c08047b1012338815a2852040354092033d00003c80c608002d70f3720802a25d0dc0012092358002c08041f9012a30801e0b81bb700000480420804c01021e5080662a187c000408002090bad14805ab247a8002604ffac007863f8ec00460803419020e8080740800eed0c0f6880100813099000408809e08032f3001e34800c,
  0x536b0013e98471c037207e310001213350400f480bc14000208007bb0028c080100801d230090608002081c0e100061c838408002f508007f7004f95017408004490035b4805e08039b30012f0802a080016f02646c8018ccb5ec003608012bf01728080186123f00030085cd2f0000f0802a0800119080051500f6b5000c211974003608098a70031688002044ffc000a080443f027600806e080283f011b34803a08000fb63c3f080360805ffb003d44801eaa69880066060da400240808cf3001824800ebf7ff80006647d64001c08032590027e4801408003df45b2b4801608015370353408836034874000634f3180066080014b071584801c0800f95002a9c80c00d5a5c000c229d1c0006c4bba000600800481052320801a0800c770107d48012393ef8000a080594d001974800278ccb00048080003508000470a0761001c080022d0075a8803c0800665002490804e08011f5091d4c8002,
  0x88795c006c0805989027c0480ae1d557000300803c5b001690802a0801db70189ec80060aae100046098d3c0002080064705998080820802c690121a4804201bbb80018080e2d900064880420801aff0423cc8036a28b0800140dfc70006c08035a1000848807052aa78004e08003df1b3ce4806e0819e0d000280801e0801d750216ec80520805f35000f60809819cdb0002803996001760286dc00160816781000168812208000491ee7a482aa080036d118ef084f218c42c002c0442fc00060804eb30015f88048a585e8003c0800a21bf842080160803b53001b0c8074080006d080033b0ac37d00520b4348001e08000a7080032b05fdfd00140254cc000c79aef4001632ff4000600800017080009d164401005c080586f01d278801c340710001e0654b400260801bc50fdbb8802408000c7080015b08954100b20804df9004c5c805c080521302099c801e055888005e01ba8c003e,
  0x1decb400d0080018502082c80aa01dc60000c080f0770007588004080e16d000540804a10208c007e853bb0006a08025ab025f4480662a82b000ba51e274011c0bc26c003a0555f0000e08058ff0004fc802408006d9003214801804240c00fa0833125000498804208001b700e5ec8252054cc00026a5e6e405880802a970141ac800608008ef04f388803630403c000a069dc8000248fecc000ad7514000147b56d800d008004cdaf13b880422ef85400300800ae7008dfc80084f3bac004608001e702e158800206f3dc005805b55400322305a0000c029558001c08114490000f080664601340030c730bc002a08002cf005c10800c08390bf00004880aa0890c4700007481b61aeeb8017e92469c03c80bc1f4001001f1040228080f8e70005648012080035b1a90b8800c08001850afc80803e,
  0x8003551b8e2c801a0812fcd0018388084080121f04d6f0802808007f70095a0802a08003a9529aac8018059f64005408025cd0049bc801e08000b30800623021b29005a8aa86c007a0801b230034f080ae098d0400ac09db84018e080019908003c702a681009a991764001a080004f14b028804c0310800416080020b039f4480c008038d500046c804c0a59e4007201b138005a080609d00375c802a0800c9d0169b0808008056b1002c30804c08946df000018803c078e4000200803cc701ea0080120d4a040010080016f01a55c8012080cde50002e88006080b2fd000f24802a7ee5c80032080c3d3007d8c8058080009501b56480180801af30028a4801e07df88003e08015f70039d480180800b990753ac802e0800dc917a2d08026675be400300805db90013c4801c059a0c027c08016750d086c809c0256d4006208018670701f88006080178d0041d4812caddf440004a62e4c010434ca840048,
  0x8006d3015f88807008001b706c7c8802ab323bc0066089bc80006080142103a32c805409d21ef00000c80240800c6d00137480300804f1902e974802c0f9584005808663b300003c807815a3ec01ac034aa4037e65cc8000160821ae5000b94809203d6d00016080138b00261c803c08000b508004090275ad001208001250a354880181cfed8001802ce08000e0801afb0f011c801e08033ad00263080060931040052080007f08001670267010018af71300030100001ddc94108134026f98001e08003adbb1854809a080163929f0888060038dd80110080016101b60880103101b8001e0a7b140002083ad3f0002f8807c0814f53001ce0800e080259d008d3480d2080017b00f7a080220801a21000a448098080b5ff00092c859e0803f79024ff080aa02caf4001e075aa0006c08005db412f5880040804faf028680800e196e9400880800035080038f0e820d005608007db00d9588040c92298001e,
  0x288fbc04d208071150005b880a208eb8af00003c802a08001b70731d0800643f644001a98a6d0003008038cf004ff08006723b74002e081a0a7000948807e04b1a4006e0800c9503e7b0801e080227f016d148052247290006201ce1c001807c97c004208017cb0084f8802808005f305a43880260806e0300a0e4800a0804783040ba8801473666000600801e4d00cbe080b2080040f08005b300876d02880800f25002c4c80840801393004f5c80120800133080013d014a0100200800043095140800601c20400784fa6e4000a2dd5f0000201b9a4002a2852680024080149f005770800c0806673000b68811a0806901007d2c850801fdc4000e06e218008a08026810009ac80100800709004a04807a08005b30c48b08016080052908007550056650024080004f08001a54733dd006e08000c108001b10adae1000a0807e29000534800608000b5036c008032b0df4400609b6eb4009014d9d40222085f06b00011880a8,
  0x8025730af978800a080f067003bdc802408003ad080055d00ca75001e0800dab00a1108170090df00082080686301095c802a080205f02c68880b06a2728005e08014b101299c805a02be780024080000b08000c7200b21000e465304003601ce880072043ab401484c5b1c020c0814d3700023c805a08011e7004618803a27b5ec0060172d0403b00ede84000606d0a8001602e824003c080127d0156e48036081458d0003d8800808245e1000328802402791000361ec0d4001c10efb400780d401c00260a561000100801c2b002f1080d20800a97001b24800e09912f3000010805a0fdc84001e080109300266080e208007570678b4809277e8b80018081f5e3000088801804f7780028114a9800240800377287280802c0c34280036080062b0f80ec81d8377cdc01320812c77001608808c99e17000160802da10094448038089607f00002c8024,
  0x3b058001a08005d512f86c801e8c0b28000663604400940800d7905ad4480a8113ba4043a0800db70011e0838e080274d002b44800608009e3363c18801e464bd4005a080061104f008809643d40c002c023e6c001608008530103c8802c0800821260600802808000c50167708020080793900023080720c46240036080264b02b4208018080122b0012b080708a67b00078082caad000ba0803008004b12ffac080020464d4002e080cf5f000960800e080a26b00037c804e21963801f2a99b4c007815944c01600801f7b0195e4806c082678b000294805408164ed0001bc801408004e101df6c801e73b9d00018080002508004270e770100840f16a8000a080ccd100137480d257c240010808335e300015080ae1693bc001a08015cd006560804c0802a1d0136c880cc08000e908001070e1b71017a080571f014acc807a4f2cb800e20800313057d14821e2eff88004e053a5c0012,
  0x272c00036279b8c008a08001a50463c080720807e2f000254806a08007cf003f4881ce08046a900216c80021cfbc800d2080fe4b0001dc803050c02c03fa02af30000208a5cc001608003c708724080301b59a0000671fb8c00f6429a6800566f096400300459940046080dd69000510807408127bd0000f8801e0801f0f02bf94802211bf08000227abdc003604c04801e40809ca300a4d0825a03bdbc00363577f0001e0800e9501c5148010080045d33345c8008080121f0069c4804c0800503b8a88c800e94853000043c5a480078080e4c700022882d201bc9401a20800d0f2006d08026740b1c001c03365400509b535400281150a4000608a61b90000308042088ebe50000b480d4080016701819c808a0800e59243f10803c080055769dc288016080013700c3e480269bf6e00084d77a18001608066470057848012,
  0x800b8d00245080c008183b300055080721c4b1c00f6031e20002285b7440008080f8d1004a2c80781cebec00460f4350000c08014b700ffa88030704e08005a0d57bc0006080625f003e28803c0eda200024080496d00b088801e0295140024080076d70e32480320982100028080b8cd0005a0800808089110052108016535fd40078080495501910480326afa900018080064d059620806a0800e6b0c34ec805c029fb400640549cc024c0802a01001a7c82ac08461b70003b482e208002cf00a60880600809a4f0031c8800e08006a1005674801208247af00020880121857140024b3e5c40072080545f0009988016080782b0041dc8062065a58009a08708ad00009c803808025ab000cec8066be08e8001808005a706eee880040808e9100093080480800a85002b20804a0843a1d0001e48018080660700029c8034780ce4001405a85c00760994200050,
  0x1b7ba4009c080037102ce0c80b2097a77b00001880f208000c18f84b480ca080016f01d700800c0b3a1800060801e13002724803e08005770086e0800c6a13d8002e2adc44000208000e301a3f8802a059b24005a08031ed006be0809c080010f00fa7880720827e090003ec8640c9c18c0014080317f0010648004052efc004aa9978000d0080017f08006df0131a1006804aef0006a063e340014100003b5e3abc80820804561019050806c080069d1ffb18813a04204400100802b9902307c805a13635000020802527000b54801208001fd080076d008a890016082139d0007bc800208308f3000238802808016e50b8fc880122bcdac0044042fac00040a308c0062080cf3b0027b08034080147100a698800808009c7002698800a30fcb400122ab22000ba134784009ed86d7004ec4e9b0801f00363780098080fd55005618800a08008db09b8d480200376fc0042,
  0x84b98c00186b1964004208076df0048b080340863b15000078811a08009890759248048080151f003ce484640adc2c0046088396b00003080361ede840032769880003c08033a10059c880161d7f0c00300816840008a48f1c003a08002e7036af881642c7c5000ea080035b13264c809605bc9000460800a751947fc80200800053ac8ba4801c0d817400b6081ec730008c0809a25e6fc001e084aba30003908024080062f422e0880140800119023320806408611a100007880020c39dc01c805749c0088094c0c300000c800618b208000e3864740094081421900162c80120807d5900690080660800b650016d4833602f208005a443d6c01bc0800cc704731c804808001b101386c803605892000360810b79000f6c801a08004bd006a00803008000c10199a080a80915151000050801e0394cc0096080002905c0a8807219b40400220810c1f0032408056,
  0x80026b01ed14800c94524c0026cdc900003a080581501cb9c804ad6c288001e0819a930001fc82040918bb9000014834c08040670084b4805435b914002a08013f3123ea0803e1da404000608049e500189880065e85d4003a034f68005a0800c9d00b0c4808a271b90002c08022091180488396024bcc00520bcb98004208003b3062cdc800e08575150001a8801c082d63d00045080500800a31001e1080100803aeb003d50803e08001e7007ef4802a0800e710054408010085b33f000060810824021000063f76bc004241c400004e0800d550011c481646c98ec01321e176800c40339f0017c0800827001d388036020af4004c08f7b9500003c800c300c6c00420800425080052700580900f208007cf01723c80ac080055d01cc44800c080166f0027fc803887247c000ac3474000140800a494051288216080eb070040cc805e080481302109081ce29d9840008,
  0x8000a7303b40800e084e61700007c80100801f97003d74802435bcec004203b35801d00840969000218804c0800b57088e00813e0804d81005544837e0896fb50000488006080149f0018fc8048100018d01287c80c8080034700a92480480c6f6400283bbca4005cc97a74001208001f300c16080c608149cf00148c8004178b0c006c09daac007e08011ab0292f88032a166740096031d18005a0c6614000401f83c0050089beff00002c808e080003d08000c5c51091002c0813c0f000c2881c806e5e800721374a4000c01f7840022080009508000fb16309900a408013f90041c08190080155f00ebe081941350f800640807a05000210825808004d510470080b0080040f0a2a60819e080b91b00087480062510a8006603b59c000408000830800097a7e62d005a081c30001e01fa4c003c08074e700840c80600805deb000474800e5326c00082080e40b0009e480360802363027cf08036,
  0xa7b30c006a080040704155080f211cb9400fa6b09e800560800d8705f92c823e779b5000120801393000c6c802a5438e80002080a4ff00061c80f408002dd07f95c8020080039704020480121e88d8000c080cbd1000550800c0ab578002a0ae04400600808b57000fdc80de30762801a4031d00010c08001913e2d58811602fd7400220801c19011e3880a8080782500a578801801b318002c0801a11000c208034601b4800fc026940012e08028ed001fe48154080109d01e504842208013ed03579880460a2768d00000c801408008cb5ff8b4806a080032b0095d0805c027128001e0806e7500238c802203190800360800115175e84801402947400840805cd100869c80e4081a305001a9c802a084c661000280803008002c504ec2080280800bfb0152d080c02841f000d20800745517a3480860803f3702ab608042080021d00ec5480040803e5700acec80e00695cc000a,
  0x1e13d4001808003b3137c7c803c09f5ac00060452d000722664e4009e080094f007d50804e5952c401800802d4900377c807e0ea0080004052230004e080020900c33c8026080010708002b3077f79002e08070ab010f5c81640393dc031804e404004608001395747588002083a9e500029c80a60801591134a488090080107b128148807208162a3000204800605fec8004e080768b00123c802008006a1009ae480040805f4700fbac80480800d851ae4c4804e0800a8101ed6880a41faff000060a417c02404366e400900b7bd4000a08028bb003090800c020d78000e5bf8340022080029507273880249d52700060a1abd0000e073f0c00c4080510b023ba4803e0a61f0023208028d500399c80360818b15000cc0809c1a0b6800240b5a400012252dd4003c0831e4f00008480b40816ef500054c80380eb2740088080683b009bdc802c,
  0x1ef2c005a08012d1393b3080600356f00072081b98f00025c805a0801eef00bed880dc0a1a000038080050900f7908090080040f2803f0804808003d7003a60801e5b68040030690fac0058080364d078294805a14c76001a40800cfb0f9b2887020800223012e04801e08032170049c8806008000830b8128801408033f101ddd0801c0808da7000408801e080374505f79c807408000c11e2a04803608002930579f880222155bc00ce0800f29007448801804b0680066c239e400780678bc0054080070909e0ec802208000c508000c704c65100480800f250515a0805608051e301a5f480123055900022080565f00054c800c0f797400120440d0003208dbc9100002c81fe080080f0ad9f0824c0b33f802100805c5101d6f8818008002d70e70e8815c095ec0001608a5f4000c0f23c4003c080157f00cc6c801e08037f701b168801e0c85ec00180388a4000c4b3bc40030,
  0xb5717c000a081aeab001a70803c080871d004398801e0819b670004a4802a0801f4901afe88026080021d008d5c81fe1ee00003360804337000b44816e0a101800340cbb50003c080050900fc488060134118015e0810da70005cc804c080675100e0948018080038fb66a3c803808511af00007c80900801d3500649c801808020ff001034800a023f4000060812a2d0026dc8084080db170006548030b0b95c000c03465c002a080017b0167a08026080004f0e48a480720803455001990801c86f7a800a8080080f008e0880c208383530001248058082af79000c24806cc18c0c002a485538021e085dff50000a483644ad8ac000c0ad81400065d3ea00030080c6b9001d4080780bd2700054d8ad5801143c79800086090bdf300001c802e0496680014133e500048d39820001e16eeb4000a5bb3f000a40809397001ee880ea8240a40018,
  0x41f82801540800f9512cf30800c084fb67000258801e080085900297c800e09281b30000408036162afc00280800d8105f2d48020080af130001cc8064080a3f100137480780801655102174800e08016ed004210809681b36c001e081adf50000b8800408031b1001b0080660814521002ea480202fa1f4001609c811f00001880ec178bd00078695f0000b80800d85002d3081521a45cc01562ca1400100080108700c6c0843a080031d00b34480460810bd70024c08006081c9c0014080a7ab00029c805408c149300005c803a0800071034e908018042fc000300800871001e60806c08001015db808802a0212ac0008aa76d40070174984002a0802345000b10801208038470018cc8030080178d0099fc80aa5c4ba8014a080010d00f85c80ae0807d7500240880222b161c006608010f336cb58801e08004e1953e2c800806bbf400ea08002ab08002cf028a1900840804c4b0020f0807c08007c9096378804a,
  0xc33c10003c087598001c08000c73cd08080060800e172cf67c808c77456c0054080421f003ca480300800761004c7c801e08002dd08007e100561900280302280050080006b02fa58803608006830ff6bc804c08009ad004efc802c7e975400888b7e140002080753b0003c8813c1ec0c00066080e19700029481880326b400280808a0b003abc8030080040708550c800808d7f3900001c8048030764001e0800209412aa881680859dbb000118821027d538035e0807ca30006cc80b64c544000a0082d66500018080120800a7f024324806808001991e87f4801c17d59401161762b8007c43965000081ca2600034080169f00652880080dde88003408001df0084c080e4ba6f18001e080163d0033fc80420808ce3005778800c02dd20004a47a2cc0108245c4400de080085d0a4ec0804e1dd28c00a613edf8048c0a38c001ce3096840026,
  0x80375d072d4c80640800fa70039fc802c08084250022dc806c08010af058cb4804e0d406800187353f80028110958001e0824b470007a4803c01f94400560802b8d05105880460801237007c14814608000a70243208058080891b002bb0842c0800d0300610881ca0801693000b5c8220061f5c00300803d7501352480086aa6cc00b402d994000c08001c906b6d4800c02a8cc002a0bc43800220b1fb400600801d750146dc8018080085f00e6c4802c0800b7b1e5eb480828753b8004208001af992de4801a08000490800241034821001e08085f9009c4c8010031074004e8b1bf800200802353004718802a0e51ec001003033c0086126b18006a0f9c24005a0e03a0019a09fcdc002a08062db0007a8805208001a30800347042bdd0006080457d015ac8802c08000a72c12f0817e08004bd37d25c8054080043fcaea4484b60800829242dc080b403b208000608fbd3b00003c800e,
  0xf1660009a08001fd0b22e4801208002d7d91e08808c3f15b00234318ea801fc0800943024030821801f6a00172080141b003fcc8096080075708008410026d1009008502150000908030292890000e0b150c0088081f1390000b48102269820000c0800dff0385688020080be93002bd880060814db300041c802a0802e9d0020f8801c0803a27001710800e0801da50011fc804651ba48001424ca600016080061701b7bc804a0802947084ca081b0433b4000820800bcb01368c81340a79bc020edb16c800322fc97400fa01a4600008080a759005890819c080009d080047f026f2902f6080a3a90003dc80a20809c8004c033db0000e08004a90141448028187e0c0054080568f006a5c801e0801b73010f8080140800c3100aee88040af5fa800505230b8000a5fdce4005a080ae6b00099080240761b800840801aff0587a0803e0803f8b0066c4825008004fd4130c4802c,
  0x878949000028804e0800335b0fd64804608001d3019710806e25f0dc00a0080562f030b04800208003010054b0809a0b8d7c0014080052906509c843c08009f7002ebc8180031644003c0b3cc400081f4384000cc7e224003a08007610502f88026385b7400ae08142810002c08024106e28006698a1ac000a080261501a5688030073a58000c228120010eb0dbdc006804ff3c00400906e400420801a111017f081b608062a5000a4482f408034f1002034802c0800b2904300480e808e19400563b0498002a0890cf500002c80600800bb940723c800a0834dbd0004e0800203dcac001e030f20000c165808000c0802501022730801008016930069f080d2080083f634944803e08224a50004f0804c0801dc500085880e60949383000034803408000fb017cdc804a0804ad5007ff0801e080665b006424802408b4bff0000148028088304b00003c80fe080215b07d3808090,
  0x2dbab0001608177b3000444801aaf159000480b14c0002a080a0bd008c54831e0809463000310801208003cb00b4dc801608040a300132080240a8df8003e08002b3006af4807634a07000c0080009708000f1226d7100484841a00032080024b02c78c8048044c0c0024085ebc004008008ad0045e48006080dbaf006d38803c7ce6600050080d643000140800c080c4a5001528807822d84804ec1008e002320800c5b01689c8150082f5070001a4806207d858003c0b08a0001075ea000008b7c8500012080008b05b7848046080587b005640802a1256ac012208001c1044198800a0f7734003c0d88ac003c6ca7c4002679bc38003c0803a63002c60800a08000b508001f70b7085000210b8f8002e0f4404003e12b330001e080023902f8b48022141e10009202330c00903f818c01980801d53002bc481ea080001712e7a88008,
  0x2248800142af23000880800ae52b482084b026850000da08019fd0023cc80420800d4f008c38805247f964009033a9ec000808071c0166020238005a05472c0008061654000a033990000c0801d69004a88800208007bb00b99c8028562164001a0801c1300487080f008002771300d0801e545f44001e03b45800360801af3000bb480d22f927800a8080003d080006107d07900185e92680006144efc000c401e3c002a080067907a330804c08000c501e168806c08f6a3d000060802c0810e8f0005f88030824c6800820801a171cbaec80e40823e2d0000cc812c080060d00ef7c80a208000710297c0800e080046904f4e4807e0312b8007c0897579000030812608000590eba048032025f000010080085d003120800e080d0a30030448046080051100e2c880e608088f3004234802a08005170df228805249cbfc04440380dc008c08033b9053e848012,
  0x91b6a30000108036088430700001c800a7bc8100032080e7fb0005fc80461131c00026075f440030080086900c0ac825008092c500e8bc80480801d7b004314806605a13800320800d2b0046cc806404e0e400301a570404b6b6ece000062599ec0146083c5a10002a8801c080003d0480f08020080009d0800469057cb100ac08085eb0012d880243ee7d0007e0800125015fb480500457240018042e6c001854a8d4000c13455400460e21100006080006724138c8062083064f000080803c08000a3062038816c08002c54d90d080aa01c04c001608b38d3000030801808003550094808024080d0cd0001f8801e081e1bb000084801a08020ff00c5f88012081e6370018948078080962f000b3c800c080da400d60b09d0004405004800a6083274002c1209a40024080521900c104806a0398b80030081d4ef0001088008458af8008e0f2eec0042,
  0x10700400740800067b3950c805415104c00600575e400161b01f800240800071887d60800201a6e4008210ab080030066138021204f66c04da08290650000a0802208018d70035f4802408009eb0844a480302b116c000208002dd24d1f08052080085954d2848032080018d00a408806a08c870b0000548066080011508005270271c9006208005990f5c2c8088080094901302c8042080007103c0f08086021154001065a32400680848d0700045480a021fbdc000e1a9a8800420467fc00d8080f21d001d748096a91ca8003401a730000c837df800240800047080010f8dc1b100500800ffb04439080340805dd3002c5882c408011e7015ae080726d8cb400ec080065b77d10c80ca5656b002360803ab7001684809c529dd4007c0841f890001ec81507aae3400c2071b90002a0812a4007c027c0c0038081183d0008fc800c08006d30067e48006,
  0x802065033b6c806c07dfcc00540c323c0006150f98000408030790423f0809e081a97500024480dc0802b55000fb48014036bb401d40800f0b3818fc8034080006b10cf5c801e080017f08001f30db76900f2047884006a27615000200800035080023b24167100761cd9040032032cc00108643e1003820875ae50000b4803607f8c0006c9c4f6800b65da4fc00be8a30000042080004908001af0466a500320807e01004cb88072080a8970010dc8006094cbf9000028803408000bf014040800c08002d70599b8800808050c902bd98800a082c2c00602ff57402a201da80026282aa54003805d0140112144468010a0800647057eb4806a12bac00014737b88002408003a1106df0800c3d068800ac0815443001ce080725e4de401040801e4d19df8c819c082e6e50000b4800e0800277d8d760801808000e500fc10800c0800a3d015298802a0809ab70019fc8070,
  0xe1ee40048080009d08000ad01ee25008a0809c6500302880402fe4580096080c92f0006b4818e080161b002710827a2fcd0c0008877dd4001e080b4bf0002f0804e0349cc0414ba8eb400b408086750033c480f6389ac800343d857000240840e77000318801e0c50c4002a082f9e90004388008081690f0001488028080babf0030d8801e0800259d071e48020080fe1d0017fc80125d21580010402708002408019930915f0802c156758001201c60c0208aaedac015608857800740800101028550801c100000b6a64588014a084f0002e08109b700018c802c21632c00700800e21001af484bc41592c001208007c33fcf00800e082094b000ae48090696c640064080b7d1000c54801e0800aa9077ac0805024b4a0008208169c009c080259d00132c800e080bdb3002a9880180800b9902f60880241f52b00046302b1400020d00c0001e,
  0x44db0002808013ed07ce00804e4471a4003008058b500045c800c2cc3c400200803455002384804c2cc72400320800815005ed0806a08004ff00b60480b40801981037dc480720800823031050800c1b523800200804c7300081880340803ae503d6b080ae827cf400c80af784000c081d873001414806cb22d6c005a3cdf40000a045684007208b780b00001880300266880030669df8000c08003fb010d10801e04374c0012080096b004410802419b198001e08003d108005f30091ed0402020508006e080008911e2d4802202d6d8001213305c0020071d440022080232f01b5408180c699c0003c3b6268001a088bb8f000044801e0891c80024070af0005e08a7bc00728c2f5000060804c010064d4800e082cc5d00014880880f6df800ae0800b510018e4806008003d7043cbc80b4072f5400860284480006,
  0x805a9d0093708088081164500378080500339e0001608000290a97f4c02c0800095080013305a215003c08050d500875c80240800047080022306cdcd001e026b60001601cfbc005a080007f08000e3071281003c0800095087ee8805c67fe500042084328f0001cc806408b7b6300003c801e026c28006c26a5d002ea0801619003e3c815c080c01900025484ce0802f7503b2e880e4080009725990080180836fd9000650804608001370383dc803033db84000c0800029058344801e803f7000600802a8901419080aa01fcfc0058087f03100015c800601b2400008080bee70001f0800c08111d3004b98803a08023830222b4807a0801a89001eb08004d8a1880060080326b0858d88038042d8801de044c7c00740800ffb10927c8058080002b8ba634802a0fdb90000637977c005a0dabb0009e06dc9c000a080a699000cc083f80265f001c80801b9d00a64080b4080253d001888807208a2f3100001c8012,
  0x8032c903f8e88012086389b000174803c080546b00096c8030046104005402312401dc0803b9f018b3c800c3bd8ec00660800869031c2880607808980226080041b342a748450080042d00627c80300806871010efc8050060904000a08070630051d880240821329000090800602ccac002c16f784000608030550004a0801e0808c3b0005d4800608016150b565880ae69d0b400ea1b0cc80028433c3800a2083e41f0000b4800c0801343000cfc80020811f59002df88012080c3ef00013c802408001c908003f5016d85000608000e908d9408072080a70f007f64802a080f3d1001a68808e6b33c401e80907e9700001481d40805d790007f481ce02573802ce05d894000c08001a3009f9c80666c5988000808003710ddb58802a080d1b1002dc48016080050b0032b8801a08097390001cc805212ccf00006080092b00500480a208002ab09132080960576fc0018081fbd30000e480cc08013ff004bcc800e,
  0xc3983c00060805b2b0003d0806c028e98000c088f27f0000808006cbf4bc00280800035053fac806c080fb4700014481a4080ebed000354809c0800bcb00b664801e05637000921dc464009601c340003c08f3a4b00002880186a200800600801b6b00a988816c01e300000e08009a34b0a4c80ba08002cf04cb1080dc1e3888008c08151c30000e08042080082100242c819e08220ed0005608108ccb2f0010008008bf014a308026088a5bf00002c800a13f170001e0faaac001a080187f0856008040080076d00408080780c22b0007409be58006a08194f500011480060800295080040900bfb90200027b9800f6080068301620480540314bc022e388b28004808178210012b880165faf84001a0800a8b0025a880044fdfa0002c03209800280802b9701ad78801e59b7340042080045d00bda880060f362400362f4300001808002e749ef90809c,
  0x80024b01c22480020399b800280801369037398800208000d35488f48006084084d0005a8814408051f7002e10807808017b929708080340834967000198800e06066400d6080010d938c708002326074007c08005e700f324805a0c6c60001808094a500d230810e080922f0005f485307e23a4008e080082302ac48802a021e4c0038080f7bd001cac821cc565fc0144086cf6500005c806c152b540024182d2c000a07c620000c01c188001e08001bb02b14c801874ab0400060224700036082301b0003cc80380808af100328c800c05590c003408000bf01a3f481040804bad000cac81022e478801de2be1d4004808068170002f48006080005305d15080b408584800f00815691001de8802a20a1d400fc113f34013e0800f2905dfc082640328f8000c2863200056080076d9df10c80480368b40028133d4c00800800107315ed4806c,
  0x801ebb000ae08038077a5000040806dc3000b28802619aa8c00540220ac004604504800540dba8000180c23100150081352300105083540801aad00a398815c07557001380804b25001c2080081c96f000060e462c00180800161047e9c803408080bd00021c80aa301ee80004080033b08fa9080600801d39000870803208965c00040854aa90002f480449a189401fe0866b950001a0803a080d5400180801147002844802c0800bcb008d5c8006080098512d3e88064080c5d7004f5080ba755f1c00f2492ad800700832e39000798800e080055700fd3c80cc062f6c0102080099ba922208018085e6310000b080941dac48003c59bcb000d8080048101542081b008059e30007808062080163900101c82aa08003b3005208813414e400001e080159100317c8042159d40011808000b3340ef0803c06dcf8005608035bf008bc4805409b87c00f4,
  0x203324006a482fb8001e080020b080087100a4f50048cb46fc0054080481900660c80740800b1b07321c80969b474003640800b9313075881c40e9890022e815fa4006a23f1c000260800d21003044801c315f24000e3e02a0004008003df02f6a0801808007d301401080500485b000280800101209a008084080051b003258801808001510ddbc8807808003051b9dc880361a9c04008c080092f0343c480160800bc300a2d8800e0d041400240800be1003c44808813115400020e22d000285b58a00014081d20f0000888042093301b00003480ba0800e6b01d84083826ef5a40602146978007c080d085000fc080420801675002ea4800208000bf080060702a909001e08020fb0198f4800c04e17c00220803bcb00156080020fe164000a087780f0000788020080055d06de28800c076c9000a608005110d12a480480800527007b24800c080009d08000bf252c3d0024046f8c002a,
  0x2a714000808052db00b1a4801c08004d500945c803008116ab000174805008002871a176481c804c3dc0528085d77b0000bc803601fa6000280800d8b00b91080360ed744002a752e500024080540d003318803c080020b00d6b0801408001df08001eb00e67900340802f6f010b00800c080151f002a4880560d4b840120080090704756c80280803ad5047a6c808c0361340010080044f01c80c80bc0800313006034803a082f8d3000348801e08012794495448072271ab80006080628d01b1d4803008022f7002a3c8018cc01bc00560807993000620805a02ab2c0028080006b11688c804208000fb035b08800608041650006548008096791500001c806403c90c002a08b560006e01ad4c00640814d5300119480c2086775300003880a6bf74bc008aa072c800680b052801ba0801727069f84802cd513b4000c3ea454000408022b701e4a4800e075b00004c80d4f80026,
  0x6fa3d4001e7623a800180852f630000a8803c08005d100b460801e0800eb125950c801a1a6a10002812b5200036080009d0b3964802a08008bd0041a08012285d14006e081b2e9001be081e408f6e9500001881d469843000d20800be100648c801283e0f8003e0282bc00160800e090018008006092776300002480064565e8005a0c690c044a08aff250000608002080425b006884801e031220001232da7c003c080028112e5fc80461e06a800a806a06800aeb54ea40026ade4c0000a080065b015d2c800808f671f000014803c38cb240012028e80007e18d3ac007e1af018000c166510002a1595cc001e080309100062080362841bc01a83fc11400b6084df51000278804e03448c0012077038001210645c007e6fbfd8007cbf6ca0006008002cf19a52080620813ea10011d48034,
  0x1d02d4009c0242c4000e0aab66b000008805a0850e4003c080059503d3e4800a08027550045a8800e080ad5d0006dc804e0804c33000aa080400997e0018608003f10c7a34844a1362c0036c0828cf70002b8803e080011900d96c801202f1580040422fb8000c080285b000990801404a9c8001808052e5000508810006160800141899b0001e29879c00109e28fc000279c1300058354120004408081a70020c8800c080007106f40080121430ec0054080254f00d4fc804e08005fb0a8ea8813057c978000808082250083a88010142308010834cf9800c6082a7df000c6c80b6080005308003df032301033004e820027c080ac7f002ba880ba08009d9159f8c817a088e5af000040819e0803e0f0014e4801c06255c001e081069f000e10801e05c79c000e08035e70043d8803a08012df004404803801f3dc0028a025ac005a1891500006,
  0x12636c003002528400420800ac1042738803036217800122656ec00a8083111d0001bc800e45428800120801c8d01d18c8012080204d0157608046080c81d0001d4803c08004b12849f4801a0800b9303da38801e0704b40022024d0800320821b3900021480060801d5d1a5d9880220830d1f00008480c20801acf004d908082080041b95d57c80023dce88001e08017b9068fb4802214e7e8002a06b544004808023ad00dd1c80140804133001aec80ca08002b3008d4881200986fe3000018803e0809215000c4c8046080001708000670e580100c80c04f0002e080035b06050480c602779801e208009a9238534800c08013f300133480b20800241080043f00d459000e08686030001b4802812a6a402d803ed5c00faaf4aa800c801e778000c0803d9d000ef0816e587fb4004617b8a8000c0800449004530801e020e8c005c0802ba90156ac800a20c1480056080684b003e6c8058,
  0x341664002a037230001e1d1a140026b15ca800100315a80060456f78003e0c988b7000004803a0532c80086080b3cb002b24816e08011c30666708004082c68f00013880248da0e0003608015430097d481c20800d8d138690815c08ba5800061a6604003608001df2ad200802001b4c0003a0800a57da26d4803c073284014c08001a500e3b480be0805aa90063c08404038278004e080664700094c80180801a030043dc80120800f6726b5988010582108000eac0b7c002e0800a81003e10805a2e03a4002a081f759000078805408024cd0db4808008080132d027f70800a08020ed000b4c802608f7e3500005080300a3550000a0aca7c002c14a9f4003a9e7c30006814c5000004062b98003808f678007e08009710bfb6c802a020b78006608a664002837325400fe082d8170001a080d208004c160cdfc8700,
  0x803f0b0073e08006101034003208937130000d080843363c802380800751006df8817610f1ec003c08000a3080055d02a8750016083a9b10001088006086e12b00003c80e00800dc903c404804e08014e700b0008118100890006201b1840072039ae8007604f79401160801319036b50803a08007d301cb6c808408078a100029480120808c53000b70801801c140005608a4b9f00001c801e08001a300aaa88096080099b017aa4802e01d6d0002c0842a690004188034080150b053430869008014b10020d08002082bed3000074801c082a6d300056480de080010f071bc88014080028d0409f080061b8284008e080068306f5b8801408001bb159280800c024208000608406e70000948024081cb4300185c8072080421900b410802808032ed001f208068080e005004570800a080963b00474c807e0800b4749b00080e60e34bc009a09f90000300828c610005a0800c08b5a8001e02ea64000603e640001e,
  0x6e760c00022346e0003c0804ecd00d918800631e074000a0863f77000138802009c928001c0801237223b308002080138102ed9c803005cc4400487d7d3c000408015d70232a48074080003d37175c800a12ec8800b61cec1c0058080017508002f5042c0d007a080026b0b160880e2097c96b00000c8072c19aa001867ee27400982b74f40012080034700ce8084120cc57c004208002b3c87468800c0808a4f000fc08122781dbc00481cb6ac004c173d9c001e08001150314e88020080078b00c298801c4d0b20006661ed14002008001cf72a73c804208011a505a190800a08000c509450c800e1bee6000540808735000598803c7b1f40008e609ec40002047120001c0800cb3004c688078069078000e40a944002e3c8700004ab43e2c021a08008e90837a88092085cd6b0000a480180816235000134803a080002908000f14803f10048,
  0x2a73800ae0257ac0006096a500012080c317004e9c804a080051703939880580f65b80080080085f007d48805a0232b4000c08017f3031bdc8090082d2c005e080011500cf0080cc088369300010880120800a99009204801e080562f000438804e04188c000204d0f8011a23f1d403b4080c1bd001b94814408069490010e4812672eed800f0082e8f5000818800a0d0adc0024080124100a3448006beb810003e08001d3080045500bbfd0028080cb290002f480141ae214004605943000e4080021d00d0988018080028166fee880300804fcf004668804808000d30d07b88006080123102dec480a80da1b4002008003b9009a4c80ca0a1448014c30c3800006080010d019a3c808e08006f100dc3881a408016c32341b0812c0286080288082a1e7000708808612874c0040b58e6403561d32d000480801b2f137e60801208099af0001ac804604653000c6,
  0x87beb30000d082a60217dc000408008ad190eb48030080007f080018d0d29e500240c0534002a045d80003c029bf8001808013191a28a880302713c8001e21018c007e08000611317c080e60800d69003f9480880803b8102d80483aa06ddf000be2644440020080045d151acc80c408003370a38cc8012107028000215f284000408006cd010c4480380800d7900f2e4805804560c00500800a61611a8c804208019a903ef38800a08022910162e4801808147a1003a74800604c188005a08013ed1eaca4801217db1000120806f5300378c80185788a4001208007eb003e88807e08122890007d4804807d2440018080904f001ca480080800b0312d7e4801c6caee4009e0800dcd703c288052080f8b7001a0480780803d030044ac805c0e0284015a083f17500004880e6224a44006a08004090184c8802c0c8680005a6f409c00be904e90000608000c1c0506481e6,
  0x726f0002677e58c003c08015290089ec80660804339056180800a0800821008b748048080143b00e814801a0800e27301a18800408000b303762080060a0a4c001408006d3008b6480241e992c002e080038f11dac88030199f080032080179f0023fc8082080043f2eb9008098080002f07283080960802a650675ac814a08108c7005870802208092cb00543c806e76ac30003c0801c09004478802ebfe26c00de089c7c3000060804408001012e1cd8801c0f3f600108383eb000800819c4500023083521543d40090042abc002c08029bf0035bc803c0d374400820854e170001c8802c06d2200390080354100ff8080e40d2ae8004e093e7c7000014801608003d70041d0803e08034a500746c809a08009a92418c0804808058df0013b08002085c59d000094804651d6e0007811d33000240800647007248803205ad1c00a2080013d393140806c080631d002218807e1aa65c004e,
  0x80103f037b90808005fef000a60486b400e008714c005a0897a1b0000b080180800727003be0802e0800c95002244800c08023c50032dc801e0800685006db0801e01caac00367beb68001a02ff440034080029505e9448024099a8c063c07530c028e7f8db0000202ffbc00642928cc000201f8400030081ac29000820802a2c939c002408008830515d480660b47580022080024b0594cc80a810662c008c080215b00275c800a5584c8001a0bacf40018701adc000c084290b00007c8010080563f012354802608018eb000f1080047f7508002a2e2e34005a080015d00c8408060080033d018d8080020d51940064080167501341c8056080191b00b2d8803408025190094208368061c3005b00800e5705df90804ab10d9c005808001199b4f9c808c0821ee1000154800a08000ad0a2300806208001fd009dc4800a087888000c,
  0xa93824000c080bb1f0009fc804208002653fc0008014080013d08001cd00f489002836337800140800d6914d3e0800c085f88000612eccc0006126a30004c08019b1092bf880ae08008db00444c80780803ea1033f3c805420e254001e0804229002c588042080013d3c6b3482180d2974014a7eb8a00012db853c00180815155000214804c0729cc007402016401b608001850eb52082e2080580d00637480a20826eaf000248805a082853d000184801008359c3000324800c08004fd480d1480686b6e4c001c080f8ab000354803208060d9000f80803a833f4c000c080d3eb00080481020804cf1001770804a054e4400220f3df8003809e43800040806ee9007fe0801803eaf0000c08011ab00b2f8801208289db000e1c809e5b484805da04cd1c00383547f40096080215f001ca881860fbc1400285ac4bc001e080027714709080080800ab500c1008058,
  0x808c17003db8805808cfe800665723940048419ff4001a08028810009688028081d70b0006d881be0808867005524800608a5e3f0000508036080b39300840480040804d2901155c80c008007450aa5148020080049301f084801e08a32f700002080121ca0fc000a080010d0789d8803c0960f000c8c740200022080026b0091a480a80648e4006e04927002c406eb1800b808000e5033b88814408068870075f0809608eaf9b00002480841cc8fc00680802a730209e4804208006f70323488016036924002627f3d00324065ee800b408008ad060b00802e08042d300cabc803e080648d002df88010080065bc0eb98800608034d300057c801e0aca4000180800469004890806008003e5193ad080063bc8740054195abc001408008f901cce480040c36fc009810000130800035b07c1500525e09680012080010f01f20c800265f170013c032e0801fe1d1bc40270,
  0x80817d0002408020080014b27070080580b5fb0007408709c9000058809c081908b000b3080b8080292301c8c081283c457000c40800e7d00949881ac08009eb0024d08016083bbbb00003c8050393d8400040505bc007e0c594000cc4b2118005a0801a17005e4480320b141000d00804db1011b5080262a117400de08034370005988024080211303652080160801e010cf594800c080443f00a4f481a0021224011e0812c13000360823a7af19c005047dd64001e0ffe900006080300d007c9c8052080006d02cfa0804408000a70b7bd880de251c6c008a08010850057f8800408000d304080080440802cad0038a8815c01c0c00064d66578002a913254022e02839801160809d31000904800408049030037748030ad9a6c00261f7a2800280800eb7003a68800e115aec00c61189100108a035e000d008348d10000c080d2080298300482480da,
  0x2f2bb400180800edb012b94803608000c185b0008036082688700027c80089a01b4006c0804f81028d14802843d19c003e08001eb01fea0807208000c108000e30234f5004208007cd005e888028080051b0bf56880026db574006c08ad9e7000064801e27cb30000a08066b5003f84802c08038c500214c806a151e9000e4080050b08008bd00394900020801a2d014cbc80a2080010f01514081200803925019280801c413ce8009208174d100019c80fa08712630000908024087708001e080063d0056f480f82e7e9c053402194400be086af75000168800e8b0604005e080002f080011b088201002a08003472db25c8012d95f18000c0365100026118b44003608005fb08007790042290028cd33f8002a14fdcc00124d34f000600805a4d011430801e0800d2d021fb480061e7d8800ae35982c005411739c001408006f714705c800a0803c5b02de58801e0805cc90285cc800c0802e9702f25c808a,
  0x82100d000918800c08509d7000030800608422ad00012c8026027fe80004080017f48ba30800808043f90060e08076022cbc0002033310001c08019cf004548809210407401080453c4049c24474c01be2722300144081264100090880840b7ac0008223481c0008072c940016080013308007790151810030106920006608014cb008b7480200801369004ae4813e0f0488001e09a003900001480041fa334006808009896d1b848010074c040056088998900002880120313ac00520800acf5aa410800c080152b23b098804208004b10329948006080040f1330c880060800773009dbc803e09a040004608aee6f000024802a43b8a002a808015830028d082f8080004f46fce081e8529e70006a0800e6b0037a48066080e327000870803c28b1f800020800397353f5c806608039eb0421888006080247f002ecc80460806b93014af0802c080006b0269188006067dcc0028,
  0x80505300d1c8802808025e10025c880b6080440b00134c80540cd024001e080076d019328805408004e1007fc0801e0fc074000a0a9cb0002008057230020308016080015108001bb019e850012080044500906080300802c1700768080c00802bf90870008338080032b009a70803a08000e908003ad02b9a500c8080b69b001a148024206d74005201a22000080808e79002db080280e37c00084604b1802340e7150002c08013450034e88010261ca800420800f43017afc8044085cb130001c4800c08012fd002f6c80180800eb9054c1480060815aed001658803c0806a690219808078090ab6d00005080ca080729b0003248024088d83500008480181b5304002a06807000860804c0f0011d480c0080230b00a3ac85440800dff0472ec824802462c00420312e800460807be9003e4c8038086929f0001948024080266f00724c8084080446f0224cc8094080162500155480d20801e890020d0807203945c000e082b3250000d08004,
  0x8000e90286bc80440a0b740046239e50001e4028f400020a3910001e01d044001808017b3001cc480180285bc005808001f3019f14800e223d18003c2c6210001c1aa738016807cf98005a05406c0260d15574049c0819b23000c6c801815f2f40078082718d00011480380945ceb000014804e08001a334211080660894a15000104800a08001df01df10800c087e58001aaf550c002e9e1f780038080004f1af248806424c750000e080808f00057480123f8530002a080062b0625e480a0080094d00275480441cd62400161395780006020634000e08000c76a53e0804208001e7017fd480a20800151a868c8805217f0dc004e6b4be8004e086ed970001a480723adda8019e080be5d0085bc82fa616458028210000430378e4819a0f23b0004e6a066c008e08382bd0001f8801a080877f007d0c801e,
  0x80207d039794800c041ad4004c0814da30000b480020802717021758801203b86c001c10d3040108080004908000fb64a755001a0327b800d6d908540020080378d04ddd480420419d8001e03e134008a080149f2381c880660b7e4400223dff3800720800b47059cdc82b408002650ae40c827a96a8a800aa0b2a3c001c0807057000534801e0802987007380805a0c4c8c0038ad383400060d379000720801f91001c54803c0800a7b006a3c801e0802b3f052928804608006b90050ac8038141ea40088b499fc0066080377f00b6a08014365d980016086679f00002480ba8c04d801a608003b300d3e4811e080016700fbd0801a834dcc00820814f570002288008080009d01dd8880e2080080f012c9c811a080034720b4d0842eadb9fc009a08000c50800233021541000e080fd2b000ff4802a56d65000300b6fb0002e0806db7000abc805a0800a7503cba0801e,
  0x80032908003350089f5017c08006bb04d78c816e620a28013208001c1094f9c80880800a3d0063248252080103d012ab080540dff38000e085494f0001c4801e0812c710040f0801e080002f298034804c285444002a054c18000803993801141768100058216180003e0257cc010c0800bcb62522480420901b6d000048801e080071304fdf4800c080055d00cef4802c1776bc00b80800115046134802a020328020a08399250005f481e20323e0007e096a7c1000014801e0802e790178b8806601e2ec001e08056330267e081200896bfb0000a0801e192bd4017e08002875f8ed88002080548f0002a4808208008830609608080081cbe30002e080300802897027b00803a08035330044dc8060076134002c25b8e400ca10000a72d58208030080006d08000b3078a810228ccc8100026c1cacc00420920ea5000020801c08025f906b598808a0801af300d05c8168080259301fd4c812207b200002a,
  0x1ea2c0018ce9844001808001bb054fb4801e080055d003c908048100003b057060800608204fb00021c80c808029d70226dc8016297ee8002408003590800445017011001e080026b0800617009f55005a05c2e0005a02a5ac002a4db458005c08137e700022080e80802ba900d950809e08039bb03a04c80962e79d8022e02dd8404e605024000900681e0000c50d908008e092c5b700000c80780c0f9c002633bb7000040800b3f003198805a0b355c0026024058007608007b507b3cc804e48f360000608024fb04a154801e08005090329e8801abd0ac4000c080229f001664806c08013af002cec801608011270027a8802a154bb40042080002508004270b3d31007824fcc0003e50629c002e020cb8000c0853edb0000f0807813cc20001e080151100af8c803c0a152c006c0816465001e8480d808059e30002ac8012080beb50063008134080134f012958808e,
  0x402a800aa080625300217c801229f090002804c4a000c0d0c4a0000803a75000a8080327500f6808028020370002c125d880034080043f7dc4f080300802bf3003e108230dc5d900538080049d1ea5c0803c08d956d000018805082f198001e0dd344005e0800b2d0058b081c8080207d0176a0802a08000a724075c803204dd28002257e19c00500800191080021d04ab2500100801f750070bc801e025008003606369c001a08012b51cde7880180801993005788803c088ac2b0000e08046080018d08002230ce88d000e080243d01278880660803c7100323c80ea0d9e38007208010f31e02cc80881722cc008605edd804bc0a712000ca080116f006c54818849166c004008028f7000f6c80c0080215b01359c8002085d4db000058808e01e2ac00600805d6d008124802c080082711d614803008036e300464c802402dbd400701bc81c000c08000df080029301026d000c,
  0x808477003f88800a03c714003804b67c00120ee6d0000408012b9002d18803c0800017080001fb348d1022456a06801bc02bb700010080021d01b7b0801840710000720852b1300027c802c0801aad05f68c8010080bb6100081c800c02745c005a0801e2500133880505c1f9800400803037007cc880560ab8ec001e080011918fa10800a0545c400840a30140048183b7c005401c5540018080429700044480440802ff9061ea4804608d274f0000788134080f6cb005650806408006ad6c4608800c0806817000ff0803e04c60400100d7c7c000e837148000c0822d6b0001608028b781f001ac08427df000458823208019970900848338b635f400041dc0c400128a80b8005a6c5fac0018081a43d00057c801a08002390713e0800c1ccb280016080083302721c802c3fdae40078059c9c0024080087182766c80820800e090260288030,
  0x541cdc0010080059900582c800608085510001e08054080031d004ba88030080092b289698808408001a52b5e10801e080078b05c76c807880c1b4004e08001190190f8801a08006b904c084804015c6fc0008080220307aabc803408004a3013f5c804202b75800cc0800af3871b00801a082728300064480640226440180080012504137c807a201b9002fe07443c023c0806b930074148174025e7400940800e5d0d188c81461931000048080085d003a70804609eebc006e01d3f800400807e2f00b208802c880870000c049d1800160800eb11b10ec80260844509000460800a0801475049c8c801227d0380002080da5f0002448064080006b02cfc48014080e053000154803009efcc002ebbd088000602f72400720527b8003c0a2870009c0800c2f033018838c080fc29001600838a29d7dc0010080430701f4dc80182cab04000808006d3193f3c802a,
  0x801d7d147c4880140e8c30002418dfb800480806c59002878801c08000290800745066601006e06fca40054080758b00065c81fe04828001500800e4b064a6080a208013df01c3048082080a28900859880182a8dd80012d036d4001e08012df002838842e08004452653fc821408004c70113c4804a08000e9013390800c0911187000028801c0800f5b0035a08060305460004205a99c00120804801001b7880020800133027ed48022055dd0003206c4b4002e080006d05f37080661ae0d40024081ca51000984804808041ef00d32c800e063c500010080003d080017f0f0a5100324dce84001e0800eb100c2b080ae04ed9c002e134d1800660847df7000054808408009d97334c480540800e7d027444808608019970506b081320800e21016a0c82a0509aec0216080046306bae0807e080472f001acc8360080018d08004270293d50006080076d089738800a0b4b7c001e084f59d00034880120802921002064808c,
  0x1f6d800e4086830001608c31c00480800ad908f604801208000a70817b080bc891458003a08004a38951c4802c05789c019cc0897c008a0801d350008408512be42cc003c0800dc9008b2480660800e1d001148801c08001e73f51608018080025f1316d08006080803f0007bc8012519fc0010a050ad4008808006f100371480080806d930003a480060801e89000b80803608061570091cc805208004090d2a508044b86418003c08000e51ea310809a48a6740084b7d08c002602f8d80016082e5a30002648042844e78039c08004b15b200080f80441500016155b1400184894d40036c3055800261181a4005e080116f0015c0817660013c01ae0805d67002088819e81717c00383fc5fc0010085b8d1000234803808010af37c3dc804e08033a302092080605b0fa00042080201d001784801c08498b500024c801833d554001e,
  0x201b4006c081495f00077480fc080b3270048fc806c067dc400383c17a400d683a6c002060804d8d00c09484c2048d7000660801115003c148058080161b000f548038080266904cd14801e09ffea70000088060191d8800180b53c5300000880221dee24002a08051df000780800c08016d31245d8809e08030fd096c448004088fc8900009c80320800f6700e0c081c8085e5e90000508018152500002802c8b0000602bd7c000c0800f4f0fbc7c80de2e82d000080838431000040802408029750599c8837208006bb003afc802808005db00308480785a120c000ea0a278004c080008b027420807a76ecbc01ec100003b366a1c81e008e834000a0a95000036082aac0060054b4c007e328cc8003e0802acd01169c806c08045a3000514812a0803821006f30806616b35400080802ec300bf1480060b5528002203cb64007e08009fd001de88008,
  0x80b5fd004a28800e08001070d1fe4802a080a469001ca8801e0801cb7062884803aa8e598013408005d17e5a4082c4091558016c080019900f360808a11ddd400186694ec00140e3ad40028094631b00000c800608134830025f8801e08130270033cc82660b1e5000123fe494006008015c10477648196080028704f80080c608018fd1029cc802014feac0082c682b0003008018d90305d08032d53664002e57f810001a43a9e40018080068300a4b480160800f95241080803c08003d1325de88050042338002805abb80104060130025c0800101080014b020c59039c01a160007e0800d5500b424801a08004430149b0800c08039bf036c08801c0806305015360800e8c743c005a4beef0003c72cb48006c0803dc905f380801e0c3f34000c0823a8f00019480120822b4f000148800c080135d05f45080220802bf9000eac800217d568005a3050fc00b8,
  0x3cd3a40068080095900751480a8081348100031c801208000a70318f8800aa3cb5400500538cc00281241ac000c0800377034f74800808068ef001a2c803a0b518800560800c91159b6c801e0803659000f20801808003a9006010803c092b28001e09af1c005e7fed800096080d48d00011480c80cc43c044210e84001100a15a000b80809c35000c90820408071db0003d880080802a550013a880061b5dc400160800949213ae08020730720002a0894873000044804e2d05b0007e081617100061c8040341b1400020800805003df0801c08a1c800f608017cb005ed4802060b7ec000a02bae80018080094d04096880560b15e4003a0ed708006608001b705f3ac805c0800737002eac813204480001b4796a8800060d05fc006c0813e6d000a2c801a60e0800058c097b0000214b45401aa1676c80058,
  0x8024050032c08028400110007e080079d006d8c8020a303cc00940c5ba4005c080172700ee0c806c081f55300021480343f1614004e08623cf000228802c08002e3036f2081aa080065b006d84850a080004f0dda288006080ba65000274805812cb94004242c858000c2437e0005008005ab461a40803a01a58c001a0806803008d888058080c27d00037880560801c0902d944800608000fb080010d00ef31002808008692939a0807208036e300399c807e0804f67030780808a08006491f1a0c8012080184d0009d880e0c5e4f80012080d82b003cd4803a08004a9006090806e0803cdd02aa94802a2d14c0008e08001379fb6948018080277f00105c80661000043b69ec8804e059ae4000c0800b47003e94808008005c9074fbc8010152a2400780807e290129cc804208194570001e080782a8730009008024c50358b083e4082d21b00007883b4c2d2a0007a08034d30114f480220800347016278804e38661c0030,
  0x889c2d0000f080260805a0d02554c80282b971c00380805315012c34807c0803a03002964800202a14803a2080006146b784830a0800de70ed6308048858ea0002008011152aaa60800608314030000f4809c2faf8c00122004080058080001d08001df27607900b44a68200002020a8c000a08010f3023868815e1b5eb4003a080f001000bb8805c6371e000529716dc00060802cff01b21080200c53900034081ad230011e880560889c8f000064800a080024b015f1880180810ec1001b488038036c6800b8bdcca8009c080001708000250bb0810030080090537db20816a080cb050003ac826e082486300027083360666240014573ff4001254dce80024099a100006080c2210033d4804e0841435000148804c08000e901fad0804802ca600044080aa4d000478800a092a77b00000c8020080077900c2ec802a080598903037080e408001370183f8813008006df0229c8804208041f300d5fc8002,
  0x83da30006a0b823c001e07e3000042093349300003c803202b7c8002a03750400700bb82400240800593016ddc807a11a0c800301a57980214081165f00042081fa080f0e9002e3c8034080221b02a594802608009431782688054080f90003408082330041e8803c08007453fd11080740800af106d2b880c608089b30024ac82b80806e1700064c8006976300001c021378002436e280005a8f895c001a08000b308004c702be59008205175c002a0804e8b001ec08078055110006613226400721ca6a00038080158f000bb0804c06e6b8029461071001da08003f11e843c80b008001cf21ebfc801808003d733fd3480120d587800a0023dd8003c080032909c0f0801208008ef0a39bc815e0800fa701fe508070a1b6b00008080003b08005f3047181008416a5b8010008025cd000f488074080f8ab0034f0804208099910013c4803ad554480084,
  0x2795c001808009ad524534805e0803bc303652880240800dc9176160805608002b311c4d480d2ce9e1000ac0802c090019f8806ca42fe0006e08012b904f13c816c0491ac01c80aec5400bc078374000a135210004a080473500041c80061115500016178824001e0800b993786d8803e083174000c08051a100333481300801d2105e40483a2165ed00038080055d0078e0800608df7b30000148082080616f00a41080de0800df3007c2c80020800883020d7080420ad6240048080028d1a07ec804808005fb01e5848060080632f00053c8016080098901bcc08098bb1b300064080281f004a5880ba0800fad00369c83ae0577c800560800ddb0c8204800c6a82a40064021b4c00080810d2300010c802a46e998005a080034700a9c4809008c464002408006d903a46c826e08006fd0029d0815e080038b096c64804c0804db1015ce4812608000a703855080620808f5900391c804e,
  0x1b07000fc063ea800580802069024c18808cadf650002a01d29c00f60401f0042601f2040006036d180270023c68004604ccbc00600800125080035f03935500500800281005e04801608016ed03f2a0802a121f5c00740800e3b01207c800a08260450003f080360801fe7003ce4804808061930082ec801e08ce02f000018801e048474001835e1640042140b0800120801087006fe480146d625c007002517c0042136fc8007808003b3034d28809079e6a800540802e25000540801a08fad9b00002c802e08009850946b080320813711003fd4800a0800a67100ba8800e53f35c00280800047385c44807e429690014a080067f0d677c81023e49a80048081fe61000528816208002f501509c8170373474003008007c929c5348054080051700c5ec801c2b548c003e2a49a8007805fe5803c40345f0001802c2200026,
  0x84aa4f0001a481da080017b00dec0800804ad10046c700938006208b9d5f00005c8052080010f2e1bb0807408012410045888154080018d3c6ae080660800b9b0019ec80480801b83003324800e0b3dc800460800b650026f4802a32926800b6080c9bf000274800a1493880008249c0800360818c230019948054080026904e274800c0804b430038cc803618eba0002208013931a94cc803e0470e0008a0c66b5b000004801e02f2f0001606eba401f208025b1015fc082bea67b7404e00800d1337055480980801ead02c09c8018080075700212c801281d00000120804d510005b4800a0c0eb80018d3309800240843eaf0000f0805c080065b0bda48800a0819eb300041480240800a572f37b4802406a3bc001a196f40001804f730000a0ae3240062080010100f95880dc91a700001436aac80024080061105b550800c080026907c8088070220de80014,
  0x7d6c800220c441c006608000a705a70880140807f4300799080408c1d50003c0805cc90012d8801e080159109a3ec803c05133c0006080667d002f58806e03f32c003003a03c002a080010da684488070a56378002a0801c2d003fb4801819aa84008c08134ef000404811a11fa080016359ed4000808008590074a48036080004f03ca308018080018d0800301009a01010010000e50c3c00803808016f905dd908160329c700024082763d000888802a475914002a0470a000061820dc008c140f54027c052414034802044c01b601c9e800100766680014082ef7f000080805402c9a80058244fc8003007dbc800c86e3338006a080d28b001bfc8024020d3c006e08002e33e7c4080220800013d56d2cc0080800f1700181c803c3a0d8c0012085209d0000508034080071f002fe8803c1eb850000608006f18c9d848138,
  0x809fb30056c8803408008f900bee08030063cc0003e68e894002208000350800493054901004811625000ae08002e302d86480ae0804b0d0093188024170c10001e023274000865fabc00160800dd30059e8805408002654e7d1080560800359024f34806a0803acd000a50803e08003ad006674801e0500f8000a2910cc006608001910c241880260800a75083aac805208075fb006eb8818245e3cc002215570001e008000590800115104ac1019e092fe9300000c840207b600006e070b040010080546b003cb4800237d900000c09b998003ccfead000180807c07015c40809a080092f02b35c801ed36410000c0800e21066018801208001d301497c805c07d4440012080195b000aa8806008000e310d9f8803634a45c0012215188000a0808891001cd4817c10000430715fc80540800293080044900705503e802397c0024081a9a70001a4801e08001cd0d6ce0801897a5500014,
  0xb897c021a080070900cbd0803808000fb0b9a40800608013930245d48022080012501719081e60249fc005a165c9000c278a81c004008091f30010d48062080024b00e998804e080e8eb0050a48016080014b031ce0800205bbec007008036f70021cc802c029e0400720806f3d002ec0807e039dfc004208056f3002140806c01d7e80010080bd5f00079880743615e0004203a28c003a08001b700dd288230aa3dc8004808001070e3a08801608c15e50000848030080025100738c8018037e0c008cc3b084003008013190080e483a80b46c40336080060d0376b880a80806df700120880a208018d102ad648022080259d001710800808058df0012a0801c064a28006c185d90000c1e84a8003c02fd000072261e040012080023900b7d8801e0217a400245aa41c0024655d1c006e0800c83002b1080c608033a1000f34800a08001a308002230237f10014,
  0x801ca5018c0c802c080022303658c80360882f930000388088265158005c08012fd01658080520828b0d0000cc806e08350f5000700801c0ecdd8006808013df008168804208002e308004190174bd000c04af140034081e24100053480801f9814004808007cd072b6c805a0f65500004062ad8000609e2bc0012201b280066098c64003c08001913ac38c8056030ae80012080ce7d0002cc81780dd66402ae09fa88000c08000b301a200808858b750000e0501ec006a0300000032083097900016c845008004a300c88480f65163b00022100b3c0030be59240068080920300913480040800097b8c0ec80420821383000f9080380803e630582a0800a0800db7099534802a0800a852e5168806c08042970023a0803c2224c800200a6fa8000a080007108000a303ce6500120257100020080471700085080584f1280006207ac140010310e3c035c,
  0x8003ad07f710804a4d1a54004608014991afaf0808637ce1c018a594f3000500804997006bf0802a080015d08001910118350012080024b9fd61880063ef38400ca026e08002c0802263000ac0802205a2f400b0133ba400ae08003c708ce40808e080004708003b9125fad01e20668600186080041b50a964822c080042d0d614c8018080addb00060c806c0800f6b0026ac800e080015b00b43880465666f400386ddddc00900b956c002e080004f080007f105ae1001810fbf0001402a21800e2100b6c00c60811f510004f880380807ded000238800a01c92c00780a6dc9700000c806c08000df0211d4805c0800ec30040348060080049d042e8c80040800cbb07bc548038080183b0015f480960228d000de056b4c00e8080570701887c846808129d300143482c4080033708004c101485d005c16aaac0010348e94008c7fc15c0018d99f1c00060801091005ec080a208000a70aafb480b8,
  0x6d74c028a36d9f0005a145f4c002a08734d100002880760423b40032080405d004d688034,
]

theorem S0 : RSFrame.seg 52999958000000 52999958998006 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500104510004044140445000055144400505515105154145145455004145141144515555155155545155451154155555515455555415545115505105155555554555545145515155545554555541555555555551545115155554515555145505555545155515555555555555515455145555545555455545555555555155154555555514545555555545515155555515555555555555555555555555545555555555555155555555555555555555555555555555545555555555555555555555555555555555555555555555555155555155555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555545555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999957991808 0x0 D0 7602 = true := by decide +kernel

theorem F : RSFrame.finOK 52999958000000 52999959000000 52999958998006 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500104510004044140445000055144400505515105154145145455004145141144515555155155545155451154155555515455555415545115505105155555554555545145515155545554555541555555555551545115155554515555145505555545155515555555555555515455145555545555455545555555555155154555555514545555555545515155555515555555555555555555555555545555555555555155555555555555555555555555555555545555555555555555555555555555555555555555555555555155555155555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555545555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999958 * 1000000 ≤ n → n < 52999959 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999958000000 52999957991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999958 <= b) (hhi : b < 52999959) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999958 52999959 RSData.cov b hb hlo hhi
