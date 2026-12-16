-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999880
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:11:28.346487+00:00
-- url     : https://prove2.me/submissions/c6fa15c3-0dce-4e48-90ed-835978e40fd4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999880. Every even n in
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
  0x8006490047a4806608002f50155a880f00801e01045f6883521875e4005608008bf00cb6880a6096684000808019b500565c8042080e8e1000d888066080015d191edc801c08079930011f4803e08013ed0013d880642c88f0008402a5b8010208009fd00210c802c080566b0071ec804c0822ef500012c801204773000840800139024798800e08009a3001a84808a08700b100014881f00986b80284080019134d57082b008000f1080016f216e71011ca517a8006a0807ba900111c80500435bc000408004452d3c6c800608037ab0011d080268e5fa40046161bf8000e080dd89002d7480d80801bbf00082c800a080103d008fb8802a08000c508001cf0277a50044a16554002201e9a8008c080521b011e00806a7a7a5c00020802195009e98802a04b2cc002a08042e30551808018bb80b0002208002a1080037101c825001203d338005008013df026bd8804e2c5d3c0100080017f03d224802c080008308000e3036635162e,
  0x4561f8006c729240000608012b322d7fc802a080006d08004190cd32100a80800e4b01e3f080604235d0002401aa18009608000bf08001f701692d02600e3f9c027a0800bcf001c0881160852fc30002bc802208005d108cd78801808020b912be688002080135d052f6c80160769c80008080095f01722880120800cbb022ef48064081012f000354801a08014990493288096611cec0012d8fe6800100ca7b8002a08043570006cc80361410d800060800c2f01665c805c0800a610018ac81b4d4033402fa08012794417688036080316d029e44800806ec840010b0ca6c003c081a77d000144808c0803dab0016f4801008004eb004cd4808603668002c808000b5080022d02535101980800c2501f7408002080011b05837c8022508938003208000a303d064801e7b5b78006008050e300b8d8801c08067190061208014080aeb90066b8802a1ce044000c1f57cc002808010850fd61480324c22080012,
  0xa4c0c002e081345d0002e880140800259202ae080040804d8d00199880b6080059515001c80040818f9b00276c8050094d6c0052080006508000953971a1000e080460300d6e480f603905801da02c89c000a080008b0210f08030099030002a080128f2514b480867854d0001ed663dc00341b03b400d409523c00ee08009e30316c880aac2d92c022e0800905001d1881004732c8006008429a700025880264efb8c00be080cdd90041108054080e5cf000a6880421f851c01400be784009c08002512337d481e015b4c4003c055edc001ecc1fd8001008000610dd478806c080020913662080022af79c00400269ac0060080112d06a824806e282d0000040803b89000d38806c08220df000120801208024a104e00c80c8080032b01ba94801608012b52241c08048088b423000030808c08039230015f8801208104bf000bfc806c19abf401b00d921c0052,
  0x3d7c1000b6053a4c00d6080dd6f004a58809c051a80002408342d90002588044513d90000a08002ab02427c800c08002876ce01c8054264ccc00240802911008a8480200914d401d20802e6f003db0803c0800f0d0667688510082504f0000d8809c0800139085b6080b4cb87e8002a8e4c7c0012080007f0800511024901003208014e7003994800a05b6f8004a2e4d64000608002652f3e8880280806b950209b880a425dd500024080e8af0001b8800a0801871006aa4802c0b0d7c00240805e490005b4800408011a700c48c80ec597e14007608005810099d88048140e38000804cd98004206985400120219400006081314d00278c802e46a388004201bf6c00e00345c403160801d711ac9b880f62913b403b001f6fc0208080015104869c80263ac240003c02e868003408020e304e120800608087a9011814806e080028736bc08802a,
  0x8019310e3b4880300808851000e48805e22b1bc02ae0800fad061b8082e80802903047c90803a5c9c34001805bc8c002c131c5c0054112294000ad2199800066a7544000c0833c400140801b3100332c80760804e19002340800cb5fe78002a46461c002002827c005e0803a15038a48803e081ad4900010481420ffd68002a0800ab502e0bc80260802fe70005d880160ccfe400c60803fbf02d6008008080570002808002ab5b78e080300825e410000c0802434d6e800ea08000fb0248648002064960003604bf7c00043a2b34015e08038990022708054b7b2480106057c0c045251213801ce080034701f1fc8084080cff1005c8c80900a5afc0016080153d03aea880360825a450006fc803c1de254001297326000120587dc002608004cf00353080480807f4b000aa0801e080015d2284f4805208000c708003f503d7410078,
  0x80039700e28c802c486b54004e0573a000ae13109c0022080a29b000300803803e9b0000408257b3000a3880246261c00012080036d080043f0123b5002604fab0002a080033d0064ac80100801327027bc4805c075c740012080088309b080807008008f9924d2080324fc0cc004808225c004e080030100cfd080a014d93001ac109a18003c08037a9000d008060080011b48b14080dc810e28006e080871f0004fc8298080058f3ce07c833e0815d1b000800802ac7c00400b202f9280002080277706b0bc80180947bc003c0371ec000a08007eb386b688096049e84003c1b963c001808001bb029184804802655c002c03edec015c02809400ac08001c9036c8480240811fff00021c80780883a4700003c8026080026b2c9c4880060807a5f00560c80220800b1b30b89880e60f19040046080031325b6f080240a7dd800c843efc80060,
  0x800c25075eb880025a88c400a8080094f0b0aa4800a08025bd001d108044054908000a08003f5016dc4803e0946ac100002880040800ce317e7d0807463b34800400801127002e9880c6080031d2e620c81c42bbaf4009a08002c50a4a00807a660b84009a08000ad0d972880540802629003ff080aa0806d0f00494c805e17592002be08000bf093e4c818208b5abf0000a0815608fcac700002c80101aefbc0006080040f01e198800668c07c0036080582b00e0708044cd8848001610317c00f608000bf08002330b8fb10072094fe0d0000248032935948001e3eab14001c080064d00c54c800807a044003008011a701be4480100b5ecc000631ef48000875989800060801ff3002674803008001c9a3d87c8030080114700835482da0817a0100016880cc1b86d000920800d010786048502080009508000c703b1a9006208002930771dc800c08013bb00ca4c802a080089b002cf8801e2dc4940004,
  0x80ab01000b888068080458f0008c8803c0813f6100029080460801ba702cbec807a080382104aa1080a808010a50ac70080160847c7d00003c803c080014b00da348044080413301c79c802a0800133010b8080d008003d1076aa08024a911780092045074033405d084021e08000612669b081000800a3900b8508014080058f04d9c8802a02b55c00120801a2100bc9080824a5734006001d7e400962400c00030080574d0007208084194388019a082308f00013480b20808ac7001140803e08059f50058f4801e01ce28001e09623c000ad72bd800600800fd1001d8880140802861000d70800a08024790010a4805003884c009a0639a800320804b3b0347cc80941dbecc0098080045d00c12482885f4584005886f13c003e080037722da10814a080431f0016c480dcb8e684045c0803fe9042f2480206a8f4c000a08b4a81000078800e88972c00904122140052,
  0x49d99c00360816a5100018880340800a6f10f290802c0621c800de081e18500175c803a080002510a418804808000290e7f18803e2dea6400a208005e7031118802808096c10015d8804408003b90800611004ee100240871021000058802805f598000c0806ae1000690805008061390025d0801c6d0ea8007e081954029c169b2c03a2c67ca0003a08001e700f7bc8036326ac00134080305b00a0e880580858285000078802c27bed0003a0982140006080184304a0d0804a020c0c0012080e369000c588040640b7800141e0c1000242b9328005483d680000408025f7009a6880a21380e4003603988800380825d3f0003e8805a066a6c00dc05b6bc000c0809dc3000d1480021df8f000220831841000774842008181030002048210080010f02b884808a428e9800260800419004a0c80d25fab0800060785bc00780829fe10009bc800a,
  0x1b434002874baac000608afce500007880440805cc301de10802409bd45300000880d61c856400c23cb588007e0800d87006db480462c7c90004205900400d81c992c000e0af4e001d20d71cc00de080004306600080a20800bc3a8570c814648d730000a0c9c0c003c08d732900003c802c0802ccf05dff4803008476c500025481ce08013930fe110824c080169f0026c8803a080020b2b6a4c80aa0800e9b0631f080dc5c1408006829a038004209fdec30000148022080023b084420805601aeb4000c082c7b9000074800a07c668000c080067918e1f080124f60ec005c080038b0436cc806a0802ac5000f00800e7e6694006a0800071029310806602715c007e08045f500db18811c0420b0046008020ab16dbb0817a07f65c002a0806a370013988030251598000e08108a70008548004080153d0171b480320800fa3024920817403ba38008a,
  0x151d900054020fc800de080bbb10010cc80fc0800a97002a5c8058080244d03465c801e08000ad08001910ba3d9001809f9aad00001880540809725000630801e080189d0221ac8050080b3c004c0800047080015b05bd7d00ea08014d500b028809209a82c0132080003b276dc080c00801253004540857603c9c4001e06d8f800580233880018089e22b000018800208001e70919cc80102b24ec000c7cb594005608c1700024cbbb88008208037c900063c804208003ad008700802a0800ceb003b04801e0800a1f0090908006232a3400500800fb300e71c802a08005651a76b0806408007511aad38800e08001612abfb480400805c8900690c801e052bf00138080ad65001c2081440801e01038c28808ca1fb400118080017530c75080b07a17f000f008006235e885084185c83e000360801ab91f5e9480020f3bf000066d89f400462a39d8002c0c6c40002202643c0074,
  0x12869402e408018d1002a1c80180508f40022080def50001c8801e080420500428480060802405041a9080da062be40024031e2c001e04faa80036080046905e70c8006080008b0616008040068e80004847a0f0001844c040000208000c5016c2480520847177000318803c080013d034fe0800208009fd001eac802e0bd2400020039b00004e0449e4000a08009072717d080200801b251322f0803408000c510bf48809c0803215002fd080720a061401800825055000f8480e6081329700094081604f740000023547e4003018dabc003a0b8b18048e0969f4001061f56c00325bdee800340807fcd00696080200807f190020608054080103f013d68801008005c9003d38804e0807f15006e1c8032080b5ed000148800c080d2c7000b0080b4347468002e99f2dc00020298480052083cf4d0002dc801408010e70a0d24800a0742f80014,
  0x767b00156047bb401663eaf48006c0800047376fe080180801a170d8b10803208002090aecd480180808a5b001094800a0c3b2800b00809c97000f88800603c2e40040080042700dc2c801ad20898000c080031d005830802e2934e4000c080116900486c8008065ccc01500be62401e49f2a3c02340803707025be4829a0928c63000018800237ab04001e080010d011d28803602272400ba08005f30179088064082625d0005a08014081a6b300048880460399cc019e08000250e9af0804a081df99000094805a0240c800040802dc7099060808c08000590714b8802a1e35bc006a0800f7f457860806c080021d489b28800208ac8c00ae0801843002f68807679d2bc001e95b2c0001408003c702d7b880060808491004744802a083ea7f0000c8806c08020270015a080163f97ec000e0804739016df8803c020ba0014a0802fdb04308483d20ab3ad7000008821a,
  0x800a6f57c618800808002dd25a78880229d17e40014ac7e3c00be08003fd0087c0801a080048b01bc4c80128034f80016080b33f0004ec803e396140000a507924006c0800eed00efc48032080022303c9b0804e0800dff229c248034086622100021c80140803be303d694801c080f51700458482a8092bcc0054086054001208004d50e1b90801e080009d03eabc80400994c2900000c80547dfacc00c0080686b0003fc81341ca35c011e0801583019f388240080009711c718802c080217308d190803c080334700a5b8804208f7a3b000014800c08d424f00001c804808a77c0054114f4c005201b120002a33455400300802ff5011724800c08046e50072b480263b4598000c0715d0001e0801bbf02657c804c0809b77001aac834e0804a8f000300805608002ef080062b00cae5001e2f096800be5bfe3c0054080ecf300045c80088ae6ec000c0800ed10027ac806c0b620401c2,
  0xd0ab2c00560800f53001018800a02ae04017416a7b40026080585d019730804608005f300acbc800e12a348000a9d593c000e2162d800249107f00010080031d55b630801e08004bd012264803608009430095e881b808015c1006ea882ac0800097080015d3e824101cc08032cb090558828a034f64004c03489c00320804229005818806a2d783c002a0324900122022ebc001e01c4f0004608010af1fa3dc8066dced38003c1c2ea00006080e8ed0005dc8014080769f00c27480520803379089d4880a2080007103789c8078d4c094001401eb44005e082655500009080060804dc9001e9c807808008710fbe2c80065be708002c09a93000101000047231db080127dddbc00320ac2b80006d302c4000a08045770005888024083888b0003c080500800dab011260804e0800851002cbc80ea847ed003580804789005d0082b20811cc5000da48072,
  0x80052f021b648038080110500232480181036f4011a080008b070a808054081cd290013e8800445345000020824fe300067c8028089c1690000b4804408021c100459480ac59a204039803ac6401e48cef4401800ad2a4100000c801a8d4c10003c0815ec5002c0880180800ab505300880641c8000002a08002ef00639c80080c9e8750000048072080038f0088d8800c175b200004b011380092086d2c0030174b2c006a01adc0001a08148df0003ec800a0800a6100cac88044085d78d0000b081420802da902e67482300e465c00d208069650038f880220801c8b0020f48024080490301c25480800800ae70cf61c80425051080016080f2810006cc80b60439c000e23d0ca4007a481778001e0804f25000c4480840803df30007ac80060216f80052080076d0463d4806c0762cc01a6080576100055080580800aa9018e40807e08005770311ac807408001991268bc807c,
  0x80010f4409c08046ce89bc00060804ad5002598829c2c8c300028503760000c08003590caf68803208016bd00a6c4802e0ec658004a080ad53000674807c02fa8402460834f0008c080914f0002a8812c080006d080037105474100b4377698028c0800281006840801a607ae4004207fdd8002e0801d3f00d854801e0802e7904c1d08050081eeef0002308052a483a4003e0684b0001003a4d0000c08000bf058d288038080049d6b1218801808011d13290f880d8081174f0000e8805a31596400843049cc0076108300003c0804ac302182882040d5a80019a06937400720808329001e0881603d38a8020a0b68ec015608001cf008478801a0805fe30019b4801c065544000e519fe000c0080033b3bd5608018637af0002809a320005a0802cef00555c80721c2228001a087b5c0072080015d3368b08012086174d000064801c,
  0x94fe4900000c804a0800dbd002ab8804803ab380078042158009a133e84013a0801085052f0081440801acf02432880ee79188c002a1ed78802b40331a00082792c8400b408001990126fc801893bcf400f0083344300093c801a08051b9006af0820e08007550303548030080602f02601c80060fb5080038236248003a0800617003b048002080179b07c9c0802ab7ea34000c0809d31000b6c80c6080146b0afaf8812aa046dc000802ab9c00b8067adc003c5dd76400500802a4f0086d4810e080078b2720c08034080014b1296a880240800761278df0817c028a780004080391d00ff9080443aeea8002a521054001808066610085548286082cc0300028882b808003f5017e088054080123729682080680800251206bf0800a081242d000444804a020d88003408009c7002a00801e080003508001fd4b3a15002c02bd1400340cb8a40020260a940042,
  0x1fb0800720800bc3005eac800608011390409e8801e080002f83d0ec80540800139016acc8012080099b001d20803aa756d40098026044010c7fa184028ed44ee8001a3fa2dc012a080006d08001f30471c1003e04fccc00120803cdd0072a08054081d7470008f8802e30015c016a02f87800b45fc12000480a4b3dd000010801e0801f4900118c800a08000c70ba600800c66682800360803c4f002fac80a4043304002a13162000d2089eac004c2ebd8c000c0805a2f03066c8048186a5c017c08003b9082e3481b4080819b010dc4833c93d9d401da08ab4f1000030804408001b7014d98803008008c344c2e8802208002cf4dc85c801408002d7106ce4801e08004ff009aa0801608001cd0aa5bc80ae080258d0010f8803c0a39e00014080014b080016f0404d900240ef5f00100080004908000f129a81100fc08211070000a8801a3230cc0078408884002a080028d0587008022,
  0x8005fb00cf248078380fac00240810d230000e48018080943f0108cc80b408787a9000024800e080a6e70028a8801015e3b8001a080543700c7848004080811900dd648032081bff7000cc8804208014331e5be480543a9b74001696a140008c9a391801024fd62c002a02deb00058080040f0250e0803c0800427003fa8800205d64c03f447bc8c03000801f7b0d974c8036562bf00042082ab3b00021c809e8000b0001e08004ff02640480060807e2b000a58801c16ecf000380b746000ca01f914011a080277f001b7880f001d4180008024d88002a06637c00301b6ebc00900833d3900043c803a080f1e7000660803854d550001602a42c0018080044f027e4c823a10b2a0002c080433900da18805a08039fb001384800c52ad64000c080357b00976c804202c6e0003cd5b518000a080881b006834802a08105670003c08014,
  0x8005b303d608800c08005e7506df080080807c690015408016176b44006e0838d250000688034035790003608223e700072c8042531120002608029ed0c465480e40800b7b3a4ddc80520800761002838810e08005c93eca6c860008085ff0003b4802436b3c400422f5440000e080016f00aa9c811208004fd1f0b0080741e55d800580800cb303994880440e75e000540801619002ba880103ba768012e4be2940010080ef71000444802c01ff2400120263e0005401a28800245688d00012561c44008e08000bf017250802a83e254003e02bba0003a080016f0c86c480061046a0003e11a47c00f40800233080028d0072cd03c0082e0bb00006c80da20a18800a20800d8d00f82c809a01a7f0008411a9180086080a76f00021481360803df300a35080180800b7b012c60800e0830a4f00007c8024683d2c007c02820c00260807a2700a528803a,
  0x804919006a448008971f4400a041652c00900800337012fb48036b15a00002c08009f5017af881380a57755000008800608006470ea25481ba080a5610036a8806208047cb0011bc82a00800d850015d480420803f670029f0837e080060d0072bc80763aac280044080016f06cf408034a2415800500805e21000398800408153c5000150800e081743700104c80100800d690cccb4801208041f90049b080060800f0d011fac8048080006d15804c80120803d3304f1d08002407a2c002808d177d00003c801e080560b001e0080960667ec00cc04e7ec0068ca0f9c0082080135d006a088014080109301c640822817b970003408005fb003bb881e808017ff00af28817e2c4abc000c1092540018080011500edcc830202a43000660801c4f00de9480482446fc004221c0b000520801ba7014244800e087bb0006a08015410110948014080cae50004248048414d6400060852c7f00033880e8,
  0x1fec0001a08000ef080011b1a3fe5004c08bd040018086f8570000248024082c69f00018c808c0800eb91fe3c485640800d13008c7481bc08189bf000214800408016f700bb14800ca150ec004a0809caf007ff08022080028d01e4bc800608006cd00af2080061210140012080009d08000d33032d1000202383c005e0800335009e10800c590628002008007eb3272c880060874cd10000d480ac03de3c0018080023b01b7a480060816abf00043880a20813a8f00072c8060069264000e1f45a8001609c494b00000c80300802417019fd4808c572b0c004606175800060812cdf0009fc813a0376e8009408004434fe840817c086d4bd00020882f8083058f0004388296a4093c0058020cc40090459f6c00e4479f3400420802359002370803808001991d3f608004080127d01be888050080f499004ef88034080028d080037102dc3100080800f7f033b00801673d3f400140aa5dc0030666cac00b8,
  0x9a2f9c00440805cf9003f7c80100af2fc012c3c9654000e39b678002a081439f001ec4806a080076d01c020806c0824d61000138807a1a87cc001208029ab000650801609728400cc0a2e94001801d97c001404627c00240a3b340018529eac001e0aa4a0000c0820d2b0001b88094080008b0af26080420802c2f000a2c81f4082600f000184806c0809b45003eec804c0801849002bec804a12f170002a080d44b005dec80eeaa4a8000c0080bee50048008116080020901a08481e01d62b40034577e5400920808d85000208804606750c00ea085d1870000d880141d3600005e080230301b564807e01ac8800ea048a7401040df634007234b65800780800611004328806434b21000201f3550000602ca740040080048b0ec6ac80a814a57c004e0800c5b0065b8804a027d9c013e080440b0003b88064,
  0x2220400b26e8248019208001610218f4804e080058f00a248838a020424027c080857b0035ac808a578ef8011411934000140d87a8004c08002870843008014080366b026c78804804862800580808909005b688014080025f00ded08012d5202c001608000672c8da080180807f31002cd080140264380018d3c6a8003c46246000180c22f0008408001154043388196080366100a2e482ee08001b120fee080d4080144d000b9881fc080729b01374081b0620d600008092ef0001604cca40056081dd37000b38800601c2ac003a08004811558988066090ad4000e02f6f0000a0814c590036cc80b412164400320803aeb0004908024027a28003060b3d80070089babb000048800e0ce0f37000004803401a70c000201bce0003005b040006c081d8b5000c38820ed143fc03da6910b8001208004815e345c8088,
  0x7954ec00120808d9b0043e0803c5776f800140d13000010080003d568320801e08057d100ae5480180251f40024083b5570003e4804229ed8800081f6d0800a881210800180e5078000a0805f470091d48036081b5ef0001f880680a0fa8004e01cad4001c08b8cbb000054800c083c3b500003c80200800c830239b4802e022d40002a0800853030624803c660fe4001e080132d003c7880840949cc9000030801a111bbc00e808008050066e481e208005e701494880100851ecf000228800c1385d0005430ee38013e08012bf05223c84880800f29001bec8024082d80b00005c80160806661001ab881705310b8000408000bf080021d0d1ee1001a1a830400100806dc100222c800e130df0000c3b5588001e08012df001234802819934400a80806d7f000234801819368c000608069f7000300808c29f6c8002a0d3b9400400c60b40074,
  0x80b8bd009e788006082edb900014c800a4c5eb80014082bb9b0001d0800a08005ab00aa4c803802339c000608006070175c0800408d864d000018803008007c306403880380800139022a688034080001f6cc000803c1f2e58004e03a16400240800071244e0c820c0833497000784825e10000471ad7d0804c0802d490228a8804407dc5000520800281520a1c80260596c0004008001c908002a501dac100ec0824c530000688430923da8000c080661d00189080421d859c00601faa3c000808026f50e1454801e1ebce0001008006d32a0240800c081fc190009d8801473690000b2083567100006c80240805fc5005bd48006ad0b380050080cb9f0025a8801275bdc400043976a4000c04c32c001402a35c0022091458004a080d9790003748084066ca403ba77bd3804620817e8b00044c80e411b39c00220802029030ac8800c0800df303300080060809fe50033548018,
  0x8000df025a3080a80819061000940800406988800020822a530001e4801c021d5c006685119001200c033001920801183000fcc823a0800ad9001488801a2a19e400180816d3300032c803003314c00940800eb10b1e7c80020802681000b78809608003a900772c806a0801145000d38801410000593222408006080050b0160248010c14f1c0008080826f00a42c81920800295006c2082e6080008b080025910a5d5003208005770032908030025fd0000408022a30015a88006080095f021804807aa08f28002408030d10349008040529380002408423410001088002021cdc002a0800469120260802e08013f3001a1c8042080871d00150081161fb2b4009c080ad810018d480b4080058f9b009c80700ff3fc000208000c72f4f5080120800427134ffc800a0803e57013e488030082a52d000558805a08020a100e00480d208049970011a08108080028701c350802608020ab000e9c834832eb14035e1367280050,
  0x50e4c007002dd8c002a083b0990000488078084690f00022880064ec384000e31a35000060804d81001b1c808e0800065080035f0351a900240800e1700ad40805a08120f5001fec80180800f67036e4c806c925a7c000241878000280837ce100021080120801afb0e05ec8090124a340042080024b006888802a080006704bdec803803baac000405d7d400420801505001ff880a40d13b000760be2e40054063c3c0008080a81d00884c803a0804e5f00034883204d6ae8019019930802c0a58cd801ae0956940014dd867c001c08007db004d348026033770001c0aefa8003e080669b000dfc807808000e308004b101b6d50154080026b014ba4802008015c5000e3c80244de594005e0820545000840803e0c0459900000480043eedac00e60a34cd9000010807e82199c007c0800755146c4c801408e2b2f00004c80100827c83000f54801a3aa9800078,
  0x109d6c00a8080232901b9a48388417a1401e80965ba500002c82b0081e97f0005dc802a0800b23bbaaf08044080139d009e48802208011c30010ec801e029e380024080031d011ee0800808008710fafd0802a0804f81010a54803413b9cc001e025a8800a824664800081c413800180800bdd003ab880600805897000428800a08092f300645c804819da0c00a8082668f00032481b2088daf7000130809c0801e0106a688805e9a80fc00b008205ab0000bc802a08ac7cb0000288030080074fb5a66880907064d800a801a5180390bb445800643df290001a080030100dfb4800c080a6bb0002bc800a813210002a46f92c00480939af3000024805413110c002c080eaeb00016c806403d8e400425ff1c0000208272390003d4800408001df00b6048036080005902b878800c176790001e081647100021c806602d2e8027e08000bf09301c82520804eb300c4488006,
  0x4908c006608042b502dc60806c0fe208001208017ff0053ac8054c2589c001a02438800160a0cac500000c803c0800de51b633c829a08045bb00bcd0803e22bc4400a20800923043f70801e08395fb0003bc80520352b0001408181430004b8800a08006f100408c8032080001d080031d0c89f10004089ad390000d8801803ff180062080030100b84c80c022d02c0046023928010a1db354006408003d1010bcc840a0800f0700bc3880b2539ea40026080089b115528800c080044500cfd0800c037f88002a0800b4704042c80a008000a3080016701d3f5000e3af5b8022c0bb1d0001a0523640022080010d55c66880360806cf5015cb480560801da501ce40807c9a41a8001808a0d8002a08001d36ff9248006adfb38000c08000a306aaa0803808007bb005d1080fa5bcfec002c3a4104000c586c940012080006508000c102e9590030080add500b5b8804008006c517fa7880da,
  0x370c8004ea805940050a60c94006a080cd57001488809c0609f0043a0832e7f00013c804808001990c044c8012083348002e0804a410010ec803e0801efd11ff308052081d8f90005f48066080007105a90080260801445011d7c8006080cc190001d8809c02d1d0011244741402a009360c003e01e25000163704ac00ba01fb30004e0673ec002a08000c1042900802a08043330242048008045b8c0036080069d1395b0806c0800da30010888076ad799c000e080263b0058f080360801ea10009948024343574000611cbf0002a080079d07ea9480880811f87001134807e0802351012810805409d2c8100001880f61076f400441b71bc00e208066410008108014085d049000148802401f0a000600800527140e60800c042868031e0801d8701408c821608311bf00052080f6080003b08004d50f409d003a08163f7000540806008098a7001380801a4a63fc0070,
  0xc391800725d3abc0014081fde300179c8030391e94006c6af06c0016080044302f5f880129ab6e400320800cf74860e080040813ddb00079880fc0801b31007aa0805602fbac002808001c121f4bc806c08010034caa0c8084080011502cfc4800c0814b49000fe4806c080ce47000384808a080003b080010103fe4100660802ba900819c806802251c0030739a6c054c1100ec000408002c56b301c80300804c5702c2a480bc1ff5d40004123d5c004e08338d10004388030591fa8006608845ed00003c8020506a340010080e17100033c803e080105127be608078020e9003cc0802195009148800a0801cb702837480020685000040080024b2b338080062a25d4004e169b48004e080c0110018248002053648005a0800407007f7c802e0800151023e98801a245b7c002e08221e900016880180671280006075b34006c080ac090006b4804a163970001c,
  0x80001321e5f880440802d49033880802a0800407dc4e3481b00800e9b0015c480460803ad5010bc080840800a670023e88006527574001492e03c0048052234024c4c0d24009608036e305a5508034080060d3cc4988014080166f00c9a080880800ffd004d70801808845b3000060808401ad7804a0021a280006045a0c001c080329f006d2c804804152c005408008052047748024080467f00291c806002c3940054080123108187c800608560b90001e080aa08011592ef39c815c01bf8c01080800209138b2480460800025091908c06e0800f7f0090bc800608069a3001a30802aac6124001699639000de085e46f0000cc80aa3a7cc00036080215b0105448022114210004e7ae554000208016f90047b0821c034f7800b2080132701e03c801208017bf00ce70800c082955b000258802a08350710005c4808a0a2b7001880278e002f40800397080045500a539016e6f599c0022,
  0x8093dd0048f880224c1e1400266afee80012080074f3fed148034080489b00fb34801e080025f520aa080442353e800ac02b44000080800b8d004150810e2ff92c000c0803edb000af4803a08000e50772688026080bf89006fbc80240800dc933229c800601de4800163be80c00c6100002f11e950800c080006d04c57880321dc44c0052150ed0004a086c275000134809a080005904fdb8806c08000e9133cb080a208008bd00219c80080804dcf00466480d60800db7027630800eb16a7c005e08011ab001d58800c045c0000a8068d90001e25c3d4000cb0760c005a03c7980026151624037608020e3010470803657522c023cddea4400540800e712a6c04801017688c000e0801247000ea8804607d91c00020800bfb6a21888036081544002e82a55000a208007b50137ac801417ae5c00641487f40060cdd10c002a,
  0x8006f103265880380803a31001d48801808001f7080071f0092a9009602d9ac0070081539100308480020809f77000e6880104d1af8002a029acc00301d58540066080fc4f00025880080ab098b000008802a080063d13f5c480fc4acb540066080749b00188080224193ac026602969000340800373017bf880aa0ddda4001c080135d26388c8024080059346f5cc80202bbc2c00040800907004e9c8006080a0610001e080722c79e401d4080176300633c824009597c001a032b6000240800137149ee880220955a83000024800e0800199444c98803408005bf83a27080260802635000c7c804c080130d011bec801a080013d080016700cc89001808009a902100880040800337141e40802008003f100fa00801c08003d1169a5880aa08167110001fc8018080277f0833548012080010d0ed620817e0805fbd003834803c1b66fc00060df86000c2ae468400c4024f240506564da800240800e0900514081a4,
  0x8010875859008126080147105352c8084768624003c0800971014a9c801816e654005008014210023cc80042201f40060081f127000dbc802c08076f101244c800603a37800240a610ad00001080240800db73a0a988018082396b0002c880067662f4003605da00031e23851c046286ad000088081689d00087080443774f8000a3f58d40018080064daa0b14803820d73c005408001bb00820480100327fc00180801e2f001b3c801a080a4230078b880540805f95005ea0815c080246b00c69880ae07c9dc009a08000a70174d8800c01d880002a08004fd004b24802a3db8880012080043f00d2e4803211e850002e25cbfc002a08001b7128d608018085a73d000270805a3fa9ec004e080003d04c920801a08035dd004e2c80dc080abdd00087c80b00beb74005e2e165800c008000c50431e88548080030100a1a8803a084d38300003c803c080067997e0b48012,
  0x68ec800012145e3c0084bc793c002608014d5001028800a082f44700057c80380533840052c0f8a000181b88b000060800e8f011c4c803c083ca3300003c801e080444b0015908026080962f0007c4802208007cd003ae08008080ab9d001c70803a080206300849c8024080bfd5000d14803002a4bc0080080539f0007e480ae0c387802e80b5a3cb00000880480802e5702ab98802208009ef00276c801a08043ed03430080161694c40024080017b2fd42c803609a86000d809057002b89ba30000680508100016080155f00f6cc8098052bf4001c084a9bd0000b482a208017330d98e88120080b311000268800a0801a6b000894801411d7cc006c027fc4005208007f701b960802617c1f4002a080b893000a4080344157e80062080521900caf48010082549300015c80145ca00400ea0a6f58000602d8ec002e08c93df00003080e40ae4080024,
  0x5a079400160822585000108802408194990000c0807e0802f7501ccec8060084ea0900003c80680420ec00a8db3c6402c8328e3c001a01aae000700800d2d05e14080080a3d900012377a5c023e080003515e3d083b4080033b032b68803e27b174000608022f701e1608016037dac00140801d7500a6f4802a028a08000a080095508e8cc802a085c13100015080560804e8b037dd48036080037100f538800a0802f09000bc4800e5b6bb80034080287500b22080302902800024080079d00661880740889f000343ee488000c26fb50005a0800c8901913480260f851000660800a6f0889e4801c01f80c00021ee34801364c7ae400742374f40252833f5000a84faf8005c4082dd3f0000e880049d3cb00024080060758c7e880180804dd70358f8802602c2cc006c551084001e068648002a0803f4104d3b48022,
  0x8007b52b608080020805c2900571c802a088258006c0821a79000af0802a080095fd0cc54805802691c001408028bd01d52480820800481128220800230eaf4005208095b901072880960800af1050034827607326000683ea3d0006a0800e4b185454800e7271e0002a08004190269e48012b6be88001e08001a5067aa480dc073d7c000208003730050f0800a08001f706de84811c080413b00293c8012233b400010096ba0002a0803199008214808608003cb0055c081e6082f1eb0002448046080235908c988810e34eaa4003609732000aa08001150304f480723894680024080038b118e20801e081b66d0004f482b203e8c000ee08006530365f48198080020b016a1c802c6453f4003007193c0028101acc00245c8254004201e0600038080005902e9f0801e080076d1cb7548048db89740232080753b003cc0801a09fd1c00d00800269026664805c,
  0x80004708000e904054d00520818f6b00024080061cc0ec00321f4f3000d208002dd007174800c705c4c00160800a9705bed8802091cf4800182421c8000602db0c00a83124cc001e0800c7703cb608336080021d00a73c82400818929000154800c2cae54003a082ac6b000078802c40bc5000100800133b6e3b0800e080220f002d4480900614fc002e0800e5700202880062aa92c00960805c1d024360805408004a37015c8804e088e55f00002480a80803749009dbc80a8080790700105c807a08010c1000ed881ba086490f0000fc808a38e140000208005951658a4803a08002ef0325c880c6030b7c02d60800061080007f03879102164da3cc001808005994a4a748050086b3e90001b48006080043f04bb08801604b3fc00a4be0b94007e08010a3087b688084080c4f1003710802404c358000608308710000948054022acc002208034450127b0800c28b2b8018c080320909bfa08210,
  0x8024cb0124e48054080026500847c809409ab5e500000c808a578be000900800f3101ddc0801a0800551006eb48030502f84009a0802881000a68801a0801eef00f64c80ac23b284005a071a4803840807bc70002d081b609bc95b00000c815e0d79980016080099b00b61c8044147bcc0024081e0c50000ac802209e283f0000188068103bf8000604b00400180804e35000a7c817402faac000a08008db00cfc080380805639000730805405b318004203d16c001c08001f74abf5c800608005990070208038080d9a5002f30804609036c016201afa0009cb66958000e0801dc5048e24800608005cf0067c0805e08016450037bc80bc0802bfd015d6480600e74c4022608003e5040500800e04b95c03825a2b20003c0806607025c38803e0801da7000d6c805208009850392b8805a032b5c000e0806c670020388024092cb00012890e4c00ba450a78011a,
  0x1616d8006c0800cb30fc0b0804008001cd1611308060085245d000030803829dd4002b03cbfa0002612b86c016805781402080801c8b0160bc80800804789001a7480cc085d75d00002c82b008abb6300003c804e08000ad08001753a27e1001406c41800040803eff00aef0802a080a829000174802402385c00080807ded0043f4804608001c100ac38805608055b7004bf4802208227fb0006d8800c08011d7005cd080200812bbd003a3080060c03c400c0b86564001e1c0d68004817e02800a00800fd90041b88084068310006206d01c006a039138005450a810000c1609f8000808016e5001648802a080425b004324807618991803f02e132800e008046430026c880189256d801aad1f12c026a0402d000ca0817d2f000714801208030710004f88014079190003a080004708003971aaedd00182cc6640060080238300f654800e0b45300006,
  0x80da9f0001e4804208006d3b3e0c0803606d28c04a2080049d007710825808073030005a080487bda70001a08038d7008bfc80240250fc0036362e180010301278005a08137110009cc8018080363101857c8090080275f0196ec8006822fd8005c7d6e00001e02150c005408775d900004c804e080011b39458080342ae3e801140801e2f0791d0800c0803191006ca8804228b4ec002a080b2c300690080720255cc00a49b5afc000c0ba82400d6080081501eed080746f119806fc38dc100004080069d003978803e1a662400222af1c800029e366c00b2080004908000c10ccc010054080045d0c0bb8806617814c00cc03201c002a060ae0004a08020ab002e4c80120ad44ef000008802e08021dd001704806804a42c0016080020900e0d0802c08175f90003c8807e078b9c001c08027c103156c805a026df0003808024fb00f560800c,
  0x80009d0336408132080a223006194805208024b5001ed8808ad1dfe4004a039a9002e803a64000e218681c000608005ab3e11b08030093330007803de6000ec0800269080040700d2b900040800b5715f6c08048080451100bc70801e08000e30800119059e5d000c080a3310003b4800c157fa4001808003f5132e4c802a05b2c0003e080e00300640c80780806e77007964844a072ec000580318f0009008003b35c1e108002080085d05702c8006119720003a0a664e500000c800e03df1001a48c3b78023a0869331000034800a0800257080028d03030100320824b810001e4801c70989c0096106f080012080065b033474802a6e2440002a7df0ac002403cf840054daadbc00380d57e4002e164f7000a40807ebb0006c880b8083efc30001388024a1b3b0005c1209f80016080029500690c8024091d59500002480840801bf700191480720c418800aa,
  0x8066950121a480b6080010116a398820e0800be1008c64844c080108500e894800a0800a970020d0800231a35400420846b350000688052022ca400621ed0a00048338fb0001e02b3cc0048356324000a63fc300128126460002808000470800095048511000e01c57c0058752e5c005409a5d5300000c800891b0dc002e08069df000930800c0a49e8009008001331d0a48802c03b620003408001cf71d4c8805a080092f0248c480620800653aeee408090080217300eea081c00819c5b0001e081a606ba5c02d02d743c000a6874e000060805ad300c81c805022a8c400460329e8003c142a700018080205f01d1c0800230e9fc007e631dc0000a08009f502ccf480123db76800f091e258005c0800287008110818403043800c8080112702b7688004c56790007e6a45bc003e08130cf0000c8807808026830080988054,
  0x21a430003c08000df059a38801c080692f001aa0805c04bb680016044514005a2e90380030080bab50002588050080033500638880580800167033588800e38c2ac0042080332f064b8880049c1a7000a2080508303a9ec808a080ca8d00166880140c8ab001f2d9ddac000ab34c7800180db37800a808000c7a97598806c0800b9b01cf20802cd0d4f804b4601c20020a05841c00140e0164001808225b900007c801808009eb00203c80ba08031390060d08004080095920680880240800a3100a44080620801421000b6c8046080452b001d70811a5b6f2c020608009d9001af0800a084839700009c801a608558000c0f1630000420ec0800080809df1006188801c080000d080032b25800100680860b4b0000d080360810ab7000b0c803c0801583021c44806008007c90b51a480283cf5f4008a080a72d001a28809e0800679027ac4808e1a6a9000260804d8d008fd48160,
  0x6cd91c018c212474005203787800d41ca990006c2aa49801680832d130000588244080db1d0019e0808c0847cab000158803408000b501d5e08042080f5fb000c6c8008080443b000f04802a0800a1f0cbcc8800a08040b1005064800c2e808400740802a1d002f3c80101870bc00782939f4001e0800427d9a598809c080008302c2e0808c08001b101db7883f015e468007e0801ad500dd9c800408400570002dc800c1a160c000c1035b40008080059fc217e4803477625c004204c8480036080109104a61c801208009a3090ee8800808002ab950f7880460800851022d6480201666c4009a0801b59015468804e0802573009c3c800208044c90083d881d4080480b007570816e080111501799c842008001bb08001e70235fd0004045924000c08008bd2a9fcc8014080014b022f9c80040986a2100000c801e080019103a60880240800d2101572080780801567110c1080625d130401aa0826d890009c88024,
  0x6af2340444080030505ed24801004fadc007408007cf00d394801808000df3cc934802e038730000608004e10b2d04801208137990019e0803c33e59800320232f4001e54708800b40803263000b6080180992a9300001080340800be1001f3880240800a2111d7808014031768015c0d74a00088080161300c8d0800673655400c29e1e0000361b554c005e0800869016548809cb3bda0004808008f94ace50808a0800167046c5c802c0802cb700ae34839608004d52b7fc8805a08029d5001c84805e133458001e080108503f4ec80060802abb069b4080c8063a1000b229451c002a29f56800b42e3fb0000c3c307800660800f472a2fdc800e0802195013bb080462b3a9400b008021c10096d4818c0802089029c5c814810ce3c001401c84c0018080075517bd3c8010083a4590006e4800c080102b004e8480a2080303b046bd880120800d8100d2b48068,
  0x46088c007c4286ac00420208f8009001dfb803c6080017f0e166c82162be2d001bc0f1b1800a242d98c003808010250f9bb4803008007c9158c3c80a085a0c4001813d124006c71d84c000e08000678f4e00800637c72400180cc6940012080016122e560808e08116a1000c3c80b408c8e2500002480ce03f98000540bc288003013f10800244f0b1000d80803b2d02848080061fae64004608076690160f882f60802e39000c6480600ad2ac02c20ffe8802c0020758001c12e4000024022fc8002c090be0002a0807a27009f048004034aac0054021fcc005090346c002e1972e0006e04b854001e08009f71102b88024d5b80000280320700012062b5c00320803c8500af588070080060701cb4880380c1c7800cc02b1c0019625f5e401f4,
  0x6aaaf0001204c224004808032a7093f9c8150080b3110015cc813a0b798803e854ec580176080cfc0016087000003e08fd8c00160803d33003f1880060585fc0014055c94001e0800cfb004df8800a0800557052314804408079b100104c809a080ba79004788803808000fb08003730130b900040b74e00092716f140022437478001208000e904be4c807808127010001a48012529200002a0800115066b34804408015f7003e54803608004490034b88070115b780122033dfc00460800a130597d8812808355f30004d886845b49f0008485ea580028133968001e08011fb0167c480082f52440018047bdc002e171780005a94572c001808001c108006a3010efd00d2083a8bf0005b8805c084498300004080300806f7d00fb60807e080189d07c30c804008671e9000024809609aa5800142532b0001611445c00320c2780001e,
  0x5bfd000247fe238012c92387003180800eb7003520800c0803c0d0004b880b2080567500030c803608000c51bbc888032080667300064c848c71e05400400800e9500318c8002299b8800900803335016c588022080093502652c807808434050000e4803c080a0fd0021b48012080003521e6e8801e0800923001eb4807a03eb18001008153e30001f8801e24e1e4000e0800f7f097f60801c08000c7080064101ed990018031518003207964c01d20807a9300087080540811a1d000138810a0739c40120082dc31000394858c080032b1b9d2c800e28ca0000063255d4001e34ed1800dc080195b00a800800c0807db700d1888030030dc800600805b25010b788012080048153496c803e8433f80006080552b00358480340834e1f000054802606c9580018080004703d6b880042fd81000500800b030896f0806008001d31b9e9080f60a60f400222c5b600056080094f080cb48022,
  0x2675880036080052f078954809013e6cc00420800883002d18803c0800b930057f0801e0581ac00660807c310017e880a4061700002e080b5df0010a4803006ec7c000e0800a570036b8801e0609940034084748b00009c804e359298001a08004b108006530058c500540804577007f0480240804f25000e148046080275f00db18804a2709ec005a01bb50044a080092f00382c8004080006508000ef0c566500240801b2502010c80120801b050033d88002095787d000014802a0810e470004308058081092b0001e0801423c64801a823f808047c0800a3d003730802808003010b64608006d68b64002a080008308001b706cfc1001836c4b0000e09033400340f4074000e08005d14f27d080640800eb9006af88012080236b0037a480080800aed0169f4800c651e140006080f7a50001f080400800dc700b0d080bc08021af000a28803401d670001e046bb400d208001c9084270802603e74c002a,
  0xff870002a080d82b00039c8132080010102ce688308080072700a0a8801008001cf02140880180800a1f0151388008080014b01799880ba09a1b2100001c80421f9250000a071b44004e2ebf600014085f4d10000688102224da40040542a0c0024080010119bb1c820c69557c006a10003b90aaa0080e608005111180b48084b53bf40012089e8d3000028801c080122b0145b0810e3a6014000e082b1210000b88006080025f06062c81ba0801e2b0ce3888026bcb7bc000a036918003201a24c00960fd6a80112080011b021e34806c08000970800409017a8501380c0edc0038080d11700087480cc58ba84007008002ab19edd4805a36b6a0000e0276bc000614ba98002e08003a910a8ec81040811b6700132481da08c8b3f0000208556210f84002a0802e390013e08008080150b0f52308018082a2090001a080221fe444000e0800233bed9c0800a084bf01000174802a,
  0x1294b0001a0801e1300373c801e080003d270380800408001e70188e88062082a66700037480e80804d83004494807208003f1003900853607337c00241e65ec0006022fc000240800f431619f8800c55f2e0004608012cd000fcc808c08077e100452c808a0801c4f00435880162cc8440050096ad8f00001c80420800503528d78801608649a300003c80aa086813d000028801c08003b300a86080420801d350009e480500801b0508c11480a001b20401204200fc00060811e930030f0807808006410f6480807e09dcbc007408006cd02a40481680908d33000014826e01e810014008003e504c370800a0800581002ed4800608001612dd17080680830d69000080801663cfe4002c0809355001a8c8022b1c0a80008080008908000b50aa2a900903e142801b6080066502034480de04fc6000900800301283dc0801e08015430ee30c819c080144511196c8048036ef4002a955368001e0803f650019ec807e,
  0x813d570019208032d99cb401000818181000b0480c8087688f00008c80360806f4d000f408072080010101157c804c08193e70004148030080044302327480b008011f50026e4809010004c01ec08007c309551c80640801ca318d374803008002ab00620480e408008db0048e4800808085a90016f48022065958000808015f702177880521217c400080801f9912a30481260802a1300177883b235e47c02a2080440b016a90801c08b60e100001880080b97580004085cee1000240805a0808d5b0075b4801e07e7b0001e0800251199c4480620804c7f0063508046080188f0444fc805a08cefff000030808408006f10553c8808008010e7072bf8806caf41500046048a44001208000e5037200801808441d9000210800204192c009c0800f7f02164c80184dc53c002e080177b070968805a08022e50015cc808a023340000208015670a805c809603d4f0004614e1dc0174033114003c3867cc011a,
  0x80d0ff000124806a080292105ffa0800213f3f4002808024c500453c8002080452b04f9288028080013d01d3e8800e162dfc00220803805015ca8804e2800007ce124c812626019000fe080f787000fd4814a08267ef0004a085880801271001c9080a808050d50004c0801e091302900001c800a0800c950050d08056082bbd900005c807205a4a000880801f39001d7080200800641017a7080180829f690001608072081fed100056c8004114c2400422e1010001e0e4b94003c0800859006ad480060800d8b05607080080800377a09de0800c41b8e8003a0805c0f024a74805a856da000a808000c11c13d0805408002ab08003b301e55900120804339004884805a08005110bf1f080a808014bd0a44c080c0089ce8d0000c0825a0822ed70000f4829e38475000800805e2b000ef08078080008b08000973b3b610084242b580004080014b260010801808379450000608056026a2c00187054c4003402c9c40006a641900018,
  0xda67c001a60f6a9c008a1c8020049e0803a2700266c806a16a490004808004c70138c08084056bc800aa50f86c0010080463300fa8c805c080891b00191c81de0801105004fb080148b62f8001e3570dc00180c016400ba04b118001608002dd00f51c808416efb40012080f4bd0005d0800808002412db4a080ae185a1400423000002080002b982499400a0ef13c004a080f1e7003418800425ec30001e8f8e0c000e563a9800be08000c5098ebc82c4080083300954c801406dccc002a080152b01c2e880124ce49c001c0a725c007807da8400b408006c50bf81480020800cb501b94080301672a0001008006b90093c080784a9550004a0802e0d00146c80d808043bd001d0c83301f69f401720808eff000e8880e0080062f00263880288c21280006080064d078ec4800c08001014dc30480ba08051470008a080240800377010d588032,
  0x610c24004008148a30003e480380f4e340036080c697001580802406fc9800a80801733149a2880a00800511285138802408001750232e0801e080fd7b0002048012080a55b009f00800808004cf003430800c6587480034361a100008355420004608020ed01fc2c80840807dcb00114c803cc18834001808009a900633c80320357400066083c851000104805a080319900a3c0803c080035f0686c8820a97b37c006617771800760e4ccc00380804f850003bc80c402202c0392cce260023a283c0401cc080305b07f43480242f3e8c00120801f9900b418801e01c4c4001a08044ab008a8880040c435000063835140020242534003608055ed001bc88010afdd18001208001f3009f0c803e69840800222762c4004e0800b7b2a319880060801f51013584803e0f05f0001c083d8230000d88066080004f080044f0ac5e5000e0812ca10015708058,
  0x802ba300343880326e256400760a0c0800e01b134800721e86cc00849fbb0400160b31c0004e37c9a400de171d3800a8080c17900115882281055e803de080017b00a074c06e091641d000010808412852800ae02066c00065158c00078080bc83004550802204b0cc00026fe39800220800ed5003c5480060804d8100ff78800e9f2d8c0010080005307dfdc80de026940003209779c00ba023038000c0800061080047f0327d1001224e29c0036080005908000a7065d410030080015b08002d700b721001c093108003c2812b0002c08cb76100008880a8080254300156880460800c2f3e655c80360802e1f0a39b080bc01e688009408003350818d081b62844b406ae08002d7060e58800260b1d4002a0ff4d0001eada5ec000a08000251b0d80800c5465b800500e6638005451f0a0006a1153a40038,
  0x1984d000a208b97bb00001c8048022cfc00a608009a90020d0806208001d302332c807e05255000b8080008921f72080de0802135001f2c8036080262901eee8803808783050000288004aff440004408055c9000a48804cb105a0022808000ad08000c70fd2f100e035da30009c080036d35e7d880040801867000b1080ec275c1800ac116d60000c0805a3b00112880bc08008db00931080ca08003590ed48c802433a2fc000802b1bc009a2bb0f000144b4a080010170b980110080e6f30001b880a20803c01000b9c821a0865b0005c0801d89012f8881c829dcf802801471f80038083bd8b00006880b81603f8001408001c11bdcc0806a4a76b40056082c729000140800a0802ac500b16c805c0880b1300002c80460801c1301018880060805e45004dac80ea085c68009e0800d131ae1a4811808070ab01b8dc80323f6218009a0804eb3000684804a080062f00c7f08004,
  0x6f42404800806b59000454850a2d60500004099ec97000018803c0800f0b0093f0806801d84000063848ec002208019490015f08012027114003605be60003c08013eb01d2f8803c1003500030b8bc900012080064700693c800c08087770002f48012080c575001ef0804408090b9001048802a162394005808026dd06decc8006080460900d1e8803608000d30624cc800208340ed0003e8801e098bfc0004251f1c00546d3c8c00960800e35006510804808062530159008224080047f00cb08805e08500770000fc803e080094d041180804c135c1800980dc1c8001c4f3f80013e08a5f404f808199030000b4803608addc500004880086c8378001208001e700cf44808a49652000160606e4000e08002e79df688800602bc6400124d0d880054080ae490010c0803408064430059b880c80b746ad000008816c030030001e080b57300141c8002,
  0x808803014bd0802a0cf1fc002a08ee38000a01d49c000608407c90001c880200949dd30000288058080124701129880b00804541001378812a0f1adc000805314c0036080b4bf0021c88058083bc7b0001f880020ab4cc001802d23c000604eb6800240509b0002a15aebc018608e8fa50000108016080028d04b2348006080059f004128802c0800d3d00d180806a080004308000ef11c13d000e0938013000010804c0800af1778788803008058bd0185e8820c198280003008009eb002120c2e608069b5001b548312080009d065010801e0800af30da4cc8006080081500565880a80807219001188809c0800125052320802a13f344004ac69f8800183096c8002a0800161029dec801e4d9ba80004080047f434730800815c6a0001008003d702c58080200800b5d003340805208004d51035548038080139d000ddc8034024cfc000265bc40005208036cd00078c801408008dd048de480a8,
  0x80085f09450c80183774fc0062098ef001c008000df02e59080aa08007cd04e5d480b4080079d00215c801c0800f2900357c8290081f29500191c804c0804577008034802608029c3002a388006080a2d70041cc80222b735800020802e85044764805803af44028a0801345062aa08048080026b011990800402e12800440802ac5003640801008004e1037260802c072e3800700800e09002d18801403614000a0080004312f180803c06523800780800c110026b8803605331c00240800c830019d480303b037c002a08005813327308012081027d0008f480080800c0b0018ec80c0081ce9700007c801c080097107199480860800cb5673858801008004d502f9b880440806157023bd080a634fc14051c080009501c80c838a080af27002028800608080f500042c800e08016e1001970801808001df150f20801e087c88900003480100801faf0bbd348042031140004408070f9005c1880d81c4f780018080062f0268488024,
  0x8005c900288c80806f77e4000a082308d0005888072054b1c00780803fad01a97c801210e78000129036e4001410018c00ca080007f01cf20802c0807beb01881880a008008f51842488038083a6801e40801583048870809008005575fa090801808001af0acc80817a08070c300056480da07ad0800180ab28a5000008800602e7bc00c40801dc5027474800e08be3a5000098801e08000953d663c802402d8e4004e78e0c800b20804b1f0048e484260804dfb00145880b48655c0018608020290097d48008195ba4001e0955edf00002880540359c00006080279d0d5bec800c0232c4003a80fe0800021990ac009c0808717004e04803c088248900002c802a0858e00012219b3c002a485d2800220417cc00502d9e6c001e080098f781d088054080006708000e924cee1001e9de6f400240800dd500325c80461f62f000cc08138230033a8802a,
  0x8f0b40016061ec0000e080028d01bdfc8048080e1bb00010480660800d8104911880e408000251b7600803476768800260d4c2400d06cb46c002c0adfcc002e080b32d00094881f808017f302d048828203a4dc02e419dbdc001e080030154e00080180804d2f010b1080480800053080018d02fbc1001e0801003251df4803008001af015ecc805207da0000261c484c014e4573f800380a5498900000880703275580002100002918bb9c801c26ff34001808086ef000b9480260802e970033108028080059f02a0c0806207655c0036138470002401d21800181a2d08002e08008530c1854812608008f9070ef08090081c48900093080020803fd300157c82d458a5ec00aa080004f080015d03b6b1000408038cf00e328811008ea74b000028866c01df90003c0e0d38005409c550000c080059303bd58800a191a54000c08000e908002bd0b7985001a08036310007888016,
  0x898b4b0000bc80060805297000cb88042080f4c30002ec805808251e70005ac8026080e6570006b880300815daf000388801e039754002a0e8b9800361a0e24001c0225540038080b61b0008bc8006cdd2a80040080cbc3003dc880540802a6b00072080380787100052080060d01020c80200809a4f000a848046080004912528080d8099db0011c08067bd005e188024080690b0063d080a20800abd00c81480dc0800d1f005064832c08011a5000d3c8424081a17d0010d4803005c1fc002608004bd004b68803c25b0b000b8080374502a1e0802608008cbc5e3c48022616290003804a560001608001cd08c8a4801208751150000f08054062c580008068018005a080015d080018501b525002808004cd1027bc80620cf8500028080006b0800161468c010066080037708003b3004825008049bac400c00598340012080055d1021108012048a640082c5e1e8003e080ec690067ac805e080074b8097908062,
  0x8015f7000da480c0080abd3000b7c80de08002dd9bb08080e603b71c008e044e9802ae306664028808167930005bc80900b0714006608006c51c384080401542c0001e04c4f4001a1a5eb0003a08008c3006bf4800c0abad4000608a4fe90000788002029b64001608021e9000738803608002a10903248048080060700468c80fe0987679000010804e01dc74006608fa2b5000038805e05e55400060802aeb06c8a0803203213400c61be230002e080166f013d7c801801d61c00bc22f66401846284ac01b0021444000e0800c6d92a898801e0800dc902c7ec804c0800c5b0085d480261c9678006408057b5004200802c0800fd91c7a9880300801e2f13062880be080289f0161ac82960803037011320819c068a78008a080006708001c9034075004826e1f4007208004c73756608192080467f0004ec80bc080199302d2b480220800233b6a0008044080010f0800449024609002a,
  0x8017770033d880300800bcf00214880781c1bc8002a0848e1100024c8012cff1200032046924001e080067907a800815601bd1c001c0801b4701926c807a1094f800780e9f3800be08187ed0009e48300080008302349c80440d8a6c01c6981d9800740804159001e4080060801f1b005b24801008004a9b553248120031b5400060803d79008478804e1abe840236023cc00064080059302614880140822681000e9080241b1058000a08000d308d6848038093460900001480c0080031d32018c804c080529302c964801a080546b001af8802802071800743796000022032f7c024208000e50800515013b3902fa0802ea500f36480dc080201d000b34804e08108af002910803814068000240800377007c288006640d0c0022439458001a080273700d174802208020e7055b308054db8b68006e080625100fe3c809a08000b50bab28805a0800dcd015ce480206130840004,
  0x800c310066fc80780805539003c8480a209d914300001882c6089075d0001248010081de87000a14801e080b6630003c0803c0dd298002c080d9d3000170813208007ed0044d480040800d016f833480380ea2a400dc080100f001d4c802a0388c800080800463012b388046080ff650003fc814c080319f035d1c80c66da3f8033c022c300024080020b080063d0088890004064200001a080189b00919480062761400184080025f6be488812e0800d0f0021d4801608000e3080055d0207910030080094f005190805a3b48f40012080064100cfd8805a08003370075b481ce0800b930018d8804e0807efb0009b480900801f85000b1c801401b34c001e1ff4480010149328005c396110006c350de80018487778001c202470006682118400320261400148082855b0000f08062080122300316c82d00802173003c94807e110db00040259170009604fcec0098076a0c0106,
  0x615360008630683c001804cabc0052080001f073800838c0803bf50155c88046082e5d900090c80fc26a30c00860808a801e608a3d40150080e02700017c801202aad800420808003000404802e4c9a2800ae080055d00fc0c80240804c73007cec800c0aaa2400260801f91001ea0805a080015b08001eb04969d000c6f11ec00766a82b8004e080366d001584807e08005d10027f0801e08040450282b4800e080246b005368808208001cf08004cf00b13d0456668bf8000e080038f08005f30056150076080103f002580806809b1d410000108112080dd89000c54803208278b300050880060ff284000a0800c9d01bb288044080009d0b94808030080d721001220800c1f0dc8000a080a2230012b4801208000fbaea0b0806835300001c20807ce50027dc804eb7f0e0003c081ae99001468825e01f81c00b803fef40012080df1f00025880260803fbf00f7b4802e080002512ecd080740785c80016,
  0x2632800266399a4000c6d7134000a24eca00044134f78005a0800a6300808c80520800b990a698080240836f25000078803e03826c000a0807cdb0001c88084080202909b9a0801a080044fd3151c800a080016f0325c8805a08002d70138e4804801f59c00080805aa900215c80340801b051126ec802a0867b910001388012080024b06a4ac806c0802e7907e0cc806803f8b401a46d7bcc0616049ff8000808004938eb45880520993bf500000c80e408003b308007510050dd00120800551aab968803c030870002c040b98002e08046d500a1ac8078083daad00006c8038082d4390000d4802e08006fb0a0c808018754bf00024080003511b728802608006f1073c0c80ae080030110be6080120c7f4c000402b7f4015c0800acf009f6c801e20cac0001e0800fd1000e64801a08071db0004d08042080047fd3073c80127e2f78005a19d97400160800355015c78801e0807bb3014de48096,
  0x81c47700080481e208376550000a080d00800067022c808054080198100ee3880562a7dfc0018152a0400102192940072bcbe18001208896f300003c80080814065001f9c80228ebd8000a808086a5001950800c08007eb04f60880b03b2c28001e1687040048080193302bdcc8036080026500f8808028080019100d71080860801915004bd4805a08010bb1b85d0802e0803b890006b4845c38cafc037a168b1800960803a6d00044c80ea034dd8000408013f9013f208032084b9e900003480160800c8307e9f080300804339018ed0809008060d90003f080d401f208001205e43c002808000bf015e4c800c08175f9000eac8036083457f000150800e293a5c004c080025f676dac803e100015b01658080160b3364005037c82c0024636bbc002a080068521216880700472f800967becac080027093400040801591031b0c8060080047f051414802008021950008248016,
  0x328d18002a69727c013208004eb0095308042080005908004ff03e8250006083e8850000a0802808004cf14a2d0805a0800b57001824802a08025ab01a988825a2f672c03e2080e567000ed0806638f16c00203ae3ec006c035d7c0012034a680096084231700004480042f0e74003c08002b32d6f84802a08011a10025c880b0080179b030ea880300801af3152d28800a080004908001370c2e2d0002043b7000f03a8310000a124f440054080020b7b20ac809608000e50179e880120801fa5013d4c803c0a1fd9100000c808a0273a8015208002c5080044300ef15001860dc8401380de6ec00280800d811456ec804a0805c7d00f6b08004080011503d6988048080f72d0003d88074080006b08000d303d811000a4ece4c00361bbaf000260801381000e2c804e0855e801da0a6514021c023e6c0204028244007003f84c00783d977c003008003fb0269948018080034708005c90087850018,
  0x8024850d578c801201c3800036080052f1333ec801ac02de0009a0801139001f8c80021ceec80060042a18003a081f8400f00802653011934806e82d93802445304f00038410bc00024080083f00534880040800cb3022b9080500489b000d608020770513e48072080b7d100024080389f3d9000c0080022345f97080220800a7b1e8a6c80680800eef07642480528fd3d8004e4af91c00503257fc01c20805213001bb8802ed556040044079fac00ca1fa6a001b6156e9400f8086f1b500006483b80802a8b0ae5f4803c0800cfb018a14803e5ce820004c4adcd8000208002932172a480300804bf700100480a877fc3c002808007c90068948048080874700ad34801810cddc0062082580004e082252b0000dc801811a034007c4e4e3c0078080721700c564801a48c898009c0803e23016ee080042728080038,
  0x8043570053448010080001f09b394802608001b700860080100800185080e20804a7319d4002e080395b0005708156080035f07f13480803b8a9c005a0802f11000f1080de01cd2c03ac0bc3f40248198b8c019e33349000400814543000570800208003472c0974801805c97400520800e17001068800c0806a8d009b4080b6080050b0192f48024080ac8b007db480ac0a6c95f00000c8014021b8400120414380016080071f02d7748012165fa80018080474d000498801e08005d52323ec80262ef120003a08098090001a4803e0800aedbbcfd0805808111a30003c0803c080001fa561f8820c0803cc7000b5081f83d7240025008179290005a080901332000054080413b000738809608001158a1a1c8066080220f12d0e0800c132fd80092080444b007c1c81ce0800d3f018bc8805e0878fe5000054801208001eb00e86880064e24b400860dedd000302d0730001e0223e40028,
  0x800071083b38818c0801bbf015b4082ae08020510021a480a00ac2fb700000c806802152400360800989507b68800628c40c00160802fdd00b130809804ca80013c08678d3000048803c08004ff0045f080140d9928003408001a54f380080540f1db8005a080032b019b0c812c0800b9b2e15d4815e0803cdd027b90800601bb5c00040594b40030401cf400080332d4009008007e100bdac80109415740080080be8d00047c800ccbb5ec0030080c2030092d4807c0d18ec004402a364005a08228a90000a080a2a1b1bc028808009f52da58c82d008006df29ca5c80a00add5400080c5bf1500000480221000083027378801a081198900258480905edf54000a63c69000600808eeb004950805c0823c830003988004087bce5000030812608003472ea40c80060803871002b688036080019904aea48006118f200006026a0c004a080e243001ac08018081596b0006d080d2,
  0x43b34000a089c100068080051b280240800a08046c900d2fc80ae0ab3900024080468b044dd880060801bd103fd2c80300c0654006e57afc0001611f27401920800e1d01569080de2c6e5c03d808000358972c4800211e180008408000fb080023b01f959006601be2400760837cab0000c08014080038b02c7e88006279184001008003a999f1bc801a0803bc3013f8880dc0800125065b8081c4080de4d000ae8800c17d9e00054080c6f1006638807e0805deb000b148040080a05b0079d4800e093d23f000020801c080ba5300778880022bac0c005a46dd70008408e70830000688030187e58003c0802531050590801657186c002c0800f7f0016c480d220cff800346228c000201c8a00002e88a6dc0020050adc008e441ac80044088b405000140811808252b900087080082c2a80007e080003d2ae17c80d00806c97008574809e5e74c800e8,
  0x801a17001df080a6230ed4003208009c70325c080940800593052ea8817c14572000300800e9b00dfc08004080240b07888880da0800ac1171514801620467803b608008cb01954481960800977130ec08020083780001008003a1004860802c08000491b2a988016080284901446c803c08004a306ecf4801a0802fb3046af08076080008b34cb84803e0801cb5001838807c08054a90005d081b80458e000600800b9302aee0800408318c500019880061137e4003c080c5090001a4803c08013271050cc800818dd44001e0800655011b10801e0ed04c04f8cbc17c003c08d451900001480dc08002ef0d45bc800c82e41400a26c9ac8000e92464c01380800aed002bac80f008072fd0199c4801608000f10b0a008024080335f019b78809810d9980004081181b000180806008011153672c08050080025700f32080123c1894005a37ee38009a080006508000fb027595008408043e700f6fc802c17ae8c0048,
  0x83e0e300007480be080157d096330805a08022db00d53c810e080476f0290a0804818bf1000140622a8001808039a10029c88036106414001e445490000c06c66800280809d31000a08801e0805cbd0028ec80320806ef9011168802e01e29400206ccd1c00702bd97c00f89a9aa402b0080e53f00012c804e080006b022260802a09d47c000ec89b90004c1a4618002c0805a0d0032c0801215eedc00846cd7b400c6080032b36543883ea06fd54018c080676f000c1c809a080189b00ae18801e1295dc002c08003730c11bc800601f6d8000408020b9001bc0800e080387d001d2c800a0214b0003004a790001e0800377328ee4807208004090055b0809e416594011e01ab6801fa1ab4ec003a08145d90008d0802a0960a7d0000248024080021d52515c8030080005308005cf02cb2d001808242ef00045c800608499310002b8800e46d86c00f6,
  0x186bfc002e093fd80078c30648003c08002838ffa60801a081ea630003d4801208031b10009e8802208009ad015d5c80a808052db0031748018dc8b1c003808003350b4ab480120800259268b708004276f180014080092f003a00800c08008231ebf98809c0842b001f2080006702ee34809a40fde80006088cdc70000cc80200801a2f0026fc806c0800c9100bf24804606316800140230c002262c0c1c041c29b60c00b20800a81017bf880200801cc90009388028080283f0125e880365e3e0c00603641c4000e0801169076a0080400800607194580801801fe300098a6fde000103da40000260800a6136b05c801608c86a5000078800e0a8884004c4f8c24004e034158004a082c75f0006d4801e08071c3000a88804e60061c0246911ec000fc27eca802ac08510790000d0828601b36c0044080895700bf5c802e03b700004a,
  0x19e714006608026cb06b1308096044ae4002c080426100079c80040660b4005a0806d930148b080200800067080043f0ae2f1020e390a4400bc025bc4001647e230000e080022d1dd0748012099eb000d002e77000029af58c00d270a52803ae081878d00082c804e091021b000010802e0803ca700071480ba080928d005b80808a14d7ec006c0d2ec40084d2eab40024960fe4001e1d7588010e08024dd02d1bc800c08062ff001fa480f877044400608fe70c00060656a8000a08009a300d3a480840a1f2fb00000c818e09f56000306acb80002263e67c00140834eb900004c81ae08000710539e8800c0802c57012d2080560df87c000408005e700348c808a08002874bc8b8809c080346d002e20800e0800b93012a4c806041d9a40154339444039e0410e0000a12141c0056081289b00172080f49a3458004a,
  0x800355513e948060080023910b33c800e09e4700006032fb4001608041e700046880020b2edc00420e62d0003a0b481c040a0819bfb000628803c0254f0001608003292621648006303c48000e080025fb3161c8004080180702b4dc800602746800540218a0007a09eb8cf000014807c08000c101ee1c809e080009707be1883fc0813f55002ec080289da0700020080009d034f7080040804025000a38801e0a83b40036643b0000260e1f64007c0800b3f28c434800e2e5020000c0803bd700e218801e0800125080020900fc95002808079ff00e5748018081d03b0000cc803008071ef01305c81020800827bf67d880a208009075222dc807408000e908f0cc83f4157494008c0800a7501ca0c80340800b9b3147e4802408027530171b4813815fcfc000212eb88000c0802e390038008082080026b03cf24806cd27d0400204b8f74009c5f594c00d20547180016,
  0x80296f05751c800c0810505000114801e193fe00006082cbdb00050480540801ee30149048012080013d080018501cf9900980800d2b00d38880340806e890015308054080531500c708805c080637f016b7080dc08005cb0d162880f055cc38003c08001cf0f000080a4116008015c0800f9501dc0081b004016002740609a8005608005cf06589480ca08035a10035e8804e204a14005a0fcb88006008b47a90000188008083cc47000178817ac74f0c00180ea5cc00060825ea30006b880587fcf6800020809199006734805ec01428001a08020ef00ca6c802a604ab0017e0e1f2401e00db7740006080356f000bb8803c08000e5ae35d0801e080018d04518c801e0805585006a6881580e69a803d0080a331002d7880266875e4004c0801c33021b04801a0ccbf000168561340080080be07003df4800a01c89000620b9ac4000c0800713002e7c80f0058c640004,
  0x81be5d000cd8803828ab5800120800ce50303d4801603979800ae6c3e34002c080048b00c20c81421ba7d0003c09b9e8001208038d5052a4c804e191568001e080228501e1a4809e045fe0004616d2a4003c04de1400ba0815dbd001ed88684080cc910068a0801ea4abac004406c7b4003c08073ab0006a4800a08346c30000f080027fdedc00a60264c000509f0ee0000c304d780012080368f07c294802208002d70f7f208026d916ec001e1d6f780034080010d25377080380801a870587c080ac08004fd0533b88054088ec0005631dd14005e08d9c7b00001880da14ef94001e7d4ef8004c08002a5027a50808c08320b70000b88022038b8c006668d7f8002c283db001ec01ea7801ec1518200210080094f011a8080662cd55c011404b38c000c66169c00760a98d8002a,
  0x21e94004e0801459032778802408009590022e080060fd50c00b408015b52e1ea4813a0b573804720802069015624808a080160f003fc080480801de1000f908012161ebc003c081caf90004ec8012080010f0e1750800e0800e8700a9f4803008848c00180e8e44000a08014a102cd90800e08533a700002c800408047a50007ec807e08008410095d0806e5297740028093654008604c6d80016080690d002f04805a08000b301e1f8804a0839b3300052480de1abcd800a0308ce8002c082e8770003b080120800859002804800a0bc41800742a82f00276970d14055208053e9001ea0802205340c00442e09ac00281717ec005604379800727947d4000c0ea4f4001808009350153d480220325f8003caf9cb0001208006852aee8c802a030708005a3d323c002a08011450046b0803602319c00189150840006,
  0x4b9fc000805d6ec001208d62800344000003acc1508020081a6e700223082268fae7c03c8080082315953c806408005d530620480683da8cc001806dda400ea8d03c80048c8d6e8005e0830c3d0000fc81dcdcd02c0018080188f000c4c80642c364c00560801723119650804c08006830270d8800806ad18005408001370104c080340899fb9000018801e080277700153c80120800c110463088050080260f00add8801c08000173926a080301ae440002a16821c000208006bb093a88801233e62c005e080a40f0001988036080073700444c81bc080040fd71aec801a080071f1e2ab080360804db3016874804e51e708005a0801cf30073dc80ea08024d9020f608030080013d1e94008178080cc1d0079b0803203353c001008000bf4225a480420800ce50080e8801e02ced400181c81d400d211491800260800b3f13bcec801c080011907a4cc80300802fa5002d0c8048,
  0x116f1c000608000d30c9720801208030c7000ad4805413ba2c0048080091d00c00c804a09283000040800dbd003768804e0800fef487a4c802a0d12f800da08029830264bc8004c882cc003c4b423c00bcb5e314011808000a701860c803c58215c00200a70a400060800cb586585880641695900090753ab00176060764000408033a301b084802a0801b3b000918809208036b9000514803a0801567011e50801a080092f008edc80d6065f70061408268cd000928806408000e3bb9200806c021eb8000c5fbb90003808050290033e0809a318bc4000e083e76b000290809008015f70032b0800a1abf74000860430c001608044090278a0801e045a5c00080d7014006c025da4002a0800c730030988084080565f0070a080641a27b800aa080370100094480486f6bbc000a080314b00a560800e0800377059bfc80220800a210183c0805a,
  0x1e86c0003c08135fd000698810e817c9c00840804e9b00137c801208000a30184008088a80f30002a08002e700c6fc80620813483000e688070080008b61dd488018080058f156678801279ac04004e08001a5aae4e88012080526d00578480840da214001e08016450014a08008087cd2f000170807c0647b8001a02ec64003c08304ab00031c802a20a418008204a66400f8072cd4057c62167c003a0800d8719c1e8801e080222b00083480a8254d6c00660801609002b20800c08b87800aa08007610fd45c802a080944f000d6080649480a800386410680028080819d003c78800c080005902e380804410326800220819ba30000cc80920803103001130802808039af00474080c6179c04000211e270005208017cb015924802002ee1c002e0800be101f590800c0802fd1014ad880447c5b5002a00f937001ce4fbb4400240820bbd00044c8040,
  0x291054002a1eed30006e081bacd0001cc8052080010f0c10508006082980300006c805a0833edd0000908282082c941000294817a0832380192080005308001df02be6d0032080c767002990803608008f5001d1480b404300c000a0800655004278801425e020005a0e8f4c01f0744b04020c081b0770000a4800414e644002a08a03c3000078806e6ca714004e080425b0015a0804c0b36e80024080017526ca0080200800c2f0b85408012094ebe300001480d602fb5000c8080044f11c8a0807e08a766f00008c823e50bde800900849e770002888032085423f00004c809004a144002e13fd880054c4b9c0001208032b30350ac800208005db0a988880d024baa80020080a175000188809c07220000f6080c71b002294841a0639e000040cdc6800b408764e1000030805a080a09900108c800c0869ac001808008ad01c11c809e0803df30060f880162fc3f40026,
  0x203fc00ac0a754400c20534b0024008f1b001a4088d8390000c88070351a98001a08c802900002c80840678040070090e4c0012081742300106880a40800a9f002b40805e08b6789000024800c08003d70a10048002080274d017438803442e88000187c953000b613c69400160800f6b001398803209e1bc0064080009d0aaf34805c0801b7f00336480e2080038f00e01081042cb8e802a6690d9c00f60dbc70043e0206fc001c080026554993c804a1bb678000c08038530006b0802e082082100012c801874c4fc005419e93c00180804d0f00036c8006080599f006300802a08022bd00d14c802a10b2e8001a2722c4003408002ab08004eb0065f50032121cb800ca080235102edac803e0380c8013e080002f1c3b6480e40800a8b26841480220821893000840801e0f9b7c002404e78c005a080009504fd58804407610000be,
  0x854b8c001a4f2a180004080095f00bbe0805a080429d018fcc82a20a785e100000883d6080072709dcec800c8e8fcc0002080005908002d710ad210028080010f08001af169711005621cc1c0054081909300040c800402eb3c00841491b4002c080109127a1cc809c08004433097c480220801e17001f3880bc08006cd007ea0805803dd100020080055703943080a8565d6000a2080138b051ab480820807cd50140888024080134f0015308092080009508000df29db0d031e26f4b001485d20a000120800dff00377481100802e2500067c802208010bb019a88802c080103902e600802e1797e400b00861fdb00010481f608001d30346f8812e0414f4001c083abcd00009c803201f060007038f580005a08012c1009324801a0800aed186938800a242a8400d403af94001c129e04008c086466900008c809a35221800266eb204004c080160f0580448140077b0c016c080013908002810473950128,
  0x80008b08005ab01c38100260800ae70029b4802e2c4618000e08008410e473480a0080019901488c80d2104178001a04c27c004608086f500bbc8805042b7c8002e08001a510a03483fc080fadf000eac809e080024b020458802e2807f4007a080033d01c7788034081189d0006f0803814a7400010038a600018080031304b390801439bc68000a08001e7c6633c801e0804d80054080cab500399081a408006b90723d882d6080041901fb0c804208011590bef3880360800185140cf48014046fe4007ca7550c00060802d1f076bc080200203000030080180700cc20802405da58001e0804a0f00187c8028080b477001c148014087d30b00002c80b41719940064096b83900000c81f404819c00220c1f080014990ce0001608000bf0139d4807a0800af18ce000804c08001b708001fd02b2a9004a03e50400301f7944000c08006a301849c802a5a2818009c080011521e7b0809a,
  0x250400058080038b0112b0802002d79001600803e23001cb0801a01ad4c003a0533e8003208088ed002d5c802a080062b0181f0801817b900000a01b81c004208038e1008ef88008157e6800340800d79002c108018046bc0001208020b1000d1480b4080025fa5f2ac804208000df02f430807208044bf00060c80ba07ce7804aa052e0c02d6549768005603b4bc0018863c3c001e08001e7019cc0800620749c00a808010b1002fa48058339bf40168080b687000294800208004fd026e60804e080015b00feec800c62435c0006207fe0007208024dd002ec4804608006df014c7080ba5679cc000e0d46e0002e080440b003a44801a69f3100010020850009e0815a570002fc8054080134f08b0f4802a3f0718008227cf3c00680716bc01f80d6cc40066020768004c08001b709c27080e00800b030043908028,
  0x13336c0162080004903bb3080460449640272080336b019600802208000b5080022d025dad008c0800599115744819034e02401288cd22c001c37eb34000c080027701c71c80063dd088006c0800115040200802c2e5028001e08020a1005264804e2bff70000a080669500891c8020080155f00d484801c1a4b7c00500805399003c648022031320000e2e84cc00a2080083f1e460080c604e454004c080211300252c8026bf2970002e082231500027c805408011a500b6f480140b1554002e41c028001e0ac6cc500000c80fc080095f439a7c800e02d7d8012a1e969c0008138fbc00760844dd70001088024080023b32bf2080603a3fe00098080a001000b30801c080002f22c15880180783180054c26b2000a2080132d1f3434802008014e300c79485380801b3b000b1c806811fdd4004e0706c000820800287021f0c801408478df000244802a,
  0x8000e95e32c0814c080007103fa4883b460d340005e0801ebb0a34f48020208ed4004008019fd1c641c800607b9d800140823b490000b08018080249b0e19a080b82b761000b604655c001e0856d890000e880725aecb40024081b713000454804603e2500116158f3c014808003e50079a4803c474474002a08000ef1a023880260800af3002d8c804608157450000f080a8081b3dd00012084b60800fb300230480f60801433006e2880121334c4000e088d48009608064f1009fbc803c08001850800265042f35008208002cf006c6080080800fd10adc5080120a6604004208002bd00a6e880060800e8f00dffc80cc1d9d1c00220800029080012548e581006e020bb40016ad662800120258fc0074080e6cb00011c801808006c500568c804273c298005a08ac771000044801e080084119c0d8802e024f54007a326fa8004608009710020f4802a08020b91664288024043ad0000e,
  0x5fb14c00c610000070800095bd2f41000c088668003008009490038b88144925ec0010e08000f1052884806210d9e00012984914005480eff40006029d38038e0ad6c40306c2cee0001273a5bc0002a28098006c2cd7a0004808008bf944dd0801c081b3470001f8806c0804c15000b408050080266f0024e0801c10e4c8003e56c674000c0818b4003a08017630c666080320e117c00162bdf10005606a5dc0042080233302716080e4080a4ed0014d88060080003b05894886e203afd400020829861000070803a0e9a84004e080067f4a88c0803e06be0400160800191010e4880242ef2f00014404428000608003052ef994803c052c84001c0a6524002008012af2bd20480781c57f40006080008b080009509001100460809a1b001e3c804a0845a75000070804608025d900303c80800824f3d000e3c80a253a7400040,
  0x815a990000e880ee080450500047481c409b32c008205e80000440809445004ad8803a082036b0000fc80020841fbd0005008004081363f000a0880b0080152b002cd8826e08004c70044dc803063db0c03cc02ed340042080002b0b8140800e08000a702d1fc8012080044f0a2800801e0515cc000c080924000605d460001e0800d8d1ccfac80042773bc008a08004a3023118807ac094cc003a0800883001c20803042af80001a080158f063fa4802e5fbd10001248e0ac003835b61c00060801b550398508082077b1400bc08009e307dc1482be762e38008a06e0440420030c740028097186500000c809c0800a311b1b24805a9481f8001e0f0ce400020801b47004c5880340800e0901a460802c12bed8000608018370044bc8024251854004eb89fd800a625f50c005a0812dbb002688803c1e9120006808028db001df08022,
  0x1dc2c01a80576b400240491c4002c08dcdf9000034801e08008832f2e088022080a8c70005ac802c08017a50035cc80300831cdf000104801832193400880808fef0124448008080398300061c80400b1fb400b002a164002408004eb0039dc804208016f90014008034054eb8022e0800029287b5c80c6080018d135b10844413fe48004e08025130006e480420827b3300091880aa0800a9900787c8036080164f1b6898800408006f101ddc0800630d74c005a03cd80001a028acc0004438fcc000e08077c50028e880e4020260000c0821905000538806a085f9ed000234802c0800a9f001c7c802e082e3ed0000c082ac0800449007d5880560800f31026c84800a0800c610078d8800e0e380c00060800d790021808048080b7d30005f0808408015d7004688815601bd54006c080031d207ddc805808580cd00021c80180803af3046284801208020ed0086a080ce080002f080017f06ed15002a080346d000af08084,
  0x4b2c2400840812fb3002bf4802811d42c001e7f3ad00588080201b011dc080d2080010f080018501203d003205e288001e06de2c00361011d0003a668244000e080142f004180801e3a00e4004e0e77880084096291d000020807ca5b08801324f9c2c01640802db50013c4802a08001eb00b668809408002a1cd1400800c06dae8001a0294ac0022080105100def0807808003a16f1980803e0408c4000a02db70001a05d0d4036067eb8c00120803feb000518804605d48c001e08a95ad00003080200b8810005808010c903eca0801a2dcc5c005208029f3002328809e0806c910003448118186fcc035c08001eb6b61bc80be064f9800d804423800620815ec500025c802a0990c9100002080220afc8c002a080040f07aaa8802a19de2c00300a03d400200801ddb00e32c801c080002508000650fbf0500b6080af8b0005b080c6,
  0x37d0340338a86e14034c890e8c009008097c300f02480080802975000c948030104b240034080068501730480540806c67009a2c801e080074b15ac80810a08003d100463c8030912bbc00240c189db000004805a080312d006010800a128a3c0078083e35300005480141e437c0024080667300592480580f17c4005403f684001a3f7db0004808099af002a80807220a3f4004e080069d016c008442080026908004cf00849d00561c73f000822c3f7c000e0802d6100d630800a04353c00ce08016cf0238008078080109300577081c803b980004c06d12800687990b8005a080daf5004fb480120802665016ac0808208000d308001c1093e4d00120801241007ff8801e080035f080041b01235500800282f400340800dd30f4f7481da315540003c080521502cd18810e2af2f4000808004a3193a44802808706c003c0bcea4007e08000d308001671b21a900740236b00006,
  0x2adff0024608f5d2b00001c800cda2994007e081735f00127080645c24e8001e080018d00b07c8002754ca8001008000590775688006080187d003564801e080164f000fc0801e0804a8f02eb9c801204e120001208004a9007a9480d40e41fc00301ce74c013e08003fd3b769882e8082dc4d0002c880100291d800180801877051a988006080faed00015c800c08e7c4000c2c48c4008c08634c90000d480520800d0f5710e08186080042d51b5d483b6875ee8009408000593d74008006be5ef400140592fc0052332e08006e0b9adc003ab03b38008c08037450013408036080092509f134800c6b680c002e0800425017ca080980800b11076e50810e0800851009c74802e025f98007a080062b06007c801612fd08003e08011690023bc80580803b890020ac812e02bf100004080007108001a509d15900420804937000444802c180dac0036216f4000ee,
  0x592d040048ca9824001e7ba728002028bcb8004608006fb03df8c802a1ada68003c0800161d43c40801258473c001e080094d0026a0805c025bf8001c081c4a5001b90804408000d33590a8813608002776be0a4800c0808af50005ac805c080e2bb0002fc805881a2b40006080a1fb0001b0803208040db00207480820800557008bc881282d8528010c0804f190052e0809c082cfc30003a880b0080279b054ff8825e0820aa90001f480a008101ab0006cc80da0800dc7003028805408006fd00d67080283103e0007401b90800040a4fd0002409082ed000048812658125c0056088c5bb0000d080220730a4003207d908006008045770046e880d29c94e400400f2fc4004e087ca5700007880140802395001d6080040ca9f8001804f848005c080047f080063d0037f1008401efb8006a0800419003ec481ce119ce801f412bdd00144050d38009c,
  0x2b4918002208003a902388c802608040a9000a48808a05fe2400a8379ff4007c1a961c0006087f031000060807408023a7003fb88054080648d007bb0802e074bec003807d4c4001e0801d6900c50880040803103027cc0800e51aef4003c11311c0006080010f080020b0194210120b71ae000b2080474b04a6dc804e8380e0000e0801c2d002284809408001c911ad1480440800377019e94805401c8bc03ee16cf500020080007f08001610a3931001e080d70b000ab4803403566401ca10a6a800a842e2b8006008013570d99e880640938400006080014b127c44803004103400183b62a4005a1c9bf00078080004708002e7083a01006208e8d1500001481fe082d2e1000640803a080006b0f000c8020080b647000adc803002860c00700811b15000f3c803030f42c0086080320901b520800a0820dbb0010d4800c01c104000608016e10d08188012027d8c00f0,
  0x18c69c00ec0880c3b00004c808208022db032bc88018311088001e080215f012d7482000ac75c01020800a750289488012080028308003fb01061d003c357e9c001608001af0a28108030022830005405710800a808064090004f8802a0800905541a3481b608002770232c8800208000bfb95624801e08b60c90000388006082c2d5000064809429b23c0020080130d007b34805a2f869002949d73a801c208028df00204480dc08000c74afed4806208004c103354880a008010393d4da88002033c340048080665b0007dc805216ffb0000e7f487c004002231400841b0b4c001834b6cc025a08000250a467880340c9b4000248a5658005608d46c00a6080006502508080482180d0001a08059e900187c801809c4b8500001c800c0da5b402bc08079a30004d4839c019f44001a0801763080f3080420803ba501967c801c080ef4500011480381fb3ec0006,
  0xf5178002c521e00012a13338c013a0371d8007c08000a70dadc0802008029e308840080464bcd8c0050081dd8b001784801e08187490001b8810e080013913aaec807c0eb1dc0006080152534fd28801202706c0068183c04003008008210a5334804058dd6c009214c08003be080042d00e88c803208026b3044c2080040801459057168802a5a37d400444431ac008408012310a3cfc805808221d100006c81fe0803d3f009f48801a0800089080008b67742d012608034af03cef8831e24b1ac001e5357f0002a10d12c003a08002e3008ef8801824efe80090080025901ae08804203335400140df57c00280610ec001e1dd9c0000e23bb4c002208326bf0000608078d0545001d40ad0e8022e08015cd001344801e08007f70063f0802c07295800061af12c0060082a0890009d480281ed1340054275cdc0018,
  0xd7fa9000304f3530000e85f0e400c6a019a80006081814f00142c802a02de38002808045410106f8836e3aa05403a8187e04000408004ff00d35c8036029b6800065496540018080146b062ea48012080cd09000258805c082ee950000e080301628800052080011910b99c804808189d700192c801a0974c800401cf608004e0800b2d003b94801408005ad01626480780b910c3000004805a01c09001aa080b5ab00ad9c8010080f373000204805a0a894800540800925002a6080060802629001f74807e081e03b000078808c086b94b0001408016080559701e804809813c63c004609082800540800119339e708002c104bc005408021c70008bc80f4491ebc016e36b7c000e40801147003ac8805c0802f8101b2c082d44562b800540802287000bd0803808006d9227b0080540800ae713e4b8806003f358005222700400020803199028f10804c,
  0x8031d50240e48002085f6e3000118803c16be30004046f470001208083e700755480320aa94f300000880160800a5701d76c800608000f109b910801e0801bd700b9dc8002508bd0006c0855fb50002a880644319d001940f2e58005aa64cfc006002757400340706bc0024080e6ef00014480d808033fd003fb48054080026b07025480c07ecda400147027040186083f46f0002f8820a08001150d9ccc8028b9502c003c0800377006ad48032b3c9980264080b43d0078d080300801d39001f3080de08011f5156e8480460804aef006378802c08004690164b08004080017b080020b06e8c9003c06f3900032081bacf000f348012036538001608004fd05583c815c0806fcb00e7cc804804530c010e0941d73000018803c0812a00042080060d026e5c803c0803c65006d8c80ae081c50b000918800808007c9249fc8800a2ac36c004e08015410995588050117f9800e81829280084,
  0x8013f91110348016a605f000b40832653000048800206b18c003c08064930076c4801c5e316400aa08016bd04b7408136026cac00380f368c0004081a82b0001d4804e7704c000260801445004cac8018080e25700013c8006210b68002a5256ac001e0800f5b01b878802208007eb03399c80420803eb90538e0800c08a684100001880de73cadc022227d78802c408003ad9537c0812e08ff21d00001480160801b23003f78800c1033e0005a4d4fb4003c68445c008608063b30006c88090d29328006a081ada30006fc8024080481d01797c8008080015d035a7c802a08062d70025d880180801421001118818c0800e753a178080e41652480060063278000408007ed2f9df0804e5ee4bc00c60804ce101ad4880a408a17eb00008081560e7bcc011e04b708005407d1f001347b6208018c065bf0037e0503ec005821b8bc006c,
  0x80b950053a9722dc004872cf0c00603febec007e08003a110f9b0804208000e30cf60c80020800f4d0a8f58800614469400220440880014080c51b000170803403e80800aa0800ce5001d6c801e0882b17000088801e080b263000afc8028c0cb7c005020d944009a080630d0010c880020802a730d79248018ae92fc0030083f4690000a4806c2bd75c001e080026b0800277046691005a6f253400160800fb50074d080d4209e88029a0800425357dac8144080ff070003c4821c080455301972c80c408004491022dc812208012af0bb6e880160fae3c00a863171c003222b0c800160487a400ba03c978002a11970c0090246234001808b9d1f000084800ed93c18001e47920c001608000ef776220803053ed400050497ba000340923385000018825e080005908000e9103efd026c030df4017a08000c501e31080220820ce30006848008,
  0x76968006c854e8003720801f99068b2c800808146990007ac801207f14800047288e0005007a9c0009002146000061cbaf400040810337001a94800e080049d003950803a74034c000c19a22c00f20800119033800800a08066eb00d44c81b6080016f0bcb8081be026f74000a0800dcd04dd3080480800581b2c6e0802a08000f1034a4c8038081a94500016c812608000ad08003f5039e31006c08000b30800107028d9902dc080099b3ea34082fa1d1c34000a080163907ef48800e08008272dc62c800a0800a492ad5a880143073a0001008028c10045c08042080686900056480322d192800221c881c003c01a66400186b50a4000c08054b3007e54800e08c4e2f000038807202c31400164db098002a07aed4009c08c1811000024802015f4b40012080d2610002388028080a59d00028880a2080211301755c805a080595d002fd0800c0805c75002928807e550aac0306,
  0x8019c7187cf884c208030a3014b2c814a45579001680916e0017a080326b0013a480020809aff0001b8805a08035b701f3c4804e080205f08c4b880100817053000888801e0901a40026080035f022c70801208002e70475f4801e0822cfd0005508022080063d139524800e080017b153b30802a04edcc003a0809ff50040c88056089bcc007e080008908000a703c2810066080015d02914c80300800be1002134804e0804e0500da0880600fdc18001c08007cd0162c080200800acf04ec80800a0874125000024803c0b33dc00080813caf0022e48070289bfc00bc04e13c0192271d68000a081586900048c804a037f400034b4d8180012080035f0087e4807a2824400108080417702417081fe080061102a98c8274080c1810012b480c007edd400ce080642100dd9080e40e286800040f49e0001e080aa15003b1c8002080970f0020e08010b28900002a58ba2c001408010250a12048016,
  0x66b4cc008c080076d002f54824608001c908005e700e741004816759000520656dc009c080028300dd04805c08002bd01f60c807880fd14000a01a0e8002a66834c0008243d64007e080bac1000518800a43eef4000c12c294001e0800db774b710803008018df040cb0836899e62003c008004fd0051e0806408021d70b5f6880980803f67000698800a022ecc00025ffe30000408000c7019f38800c0800fa709bcd0802a082b0c000208001eb10ab88801c0800b150130208032087afa5000134803c0322540046080f2800068addac003e0800049247bb080340bd7080024080acf90018c0802408005d103292880180800e5d00ad288020081ad80022080da15002934804208002391557c080180801b590135f0805a0802c9f0b9a6c803208018d10016b8800408047c300dd10800c0800137bb537880180d6d28009208018ad0056a4800c3d52b400ac4d735400c6,
  0x34484000a080030100f3a8802a08029050012fc80320800e1d06c430803032f3b0002408013bb000c9880780805077001688805818d638000208018c703c0f4803c44fe7c003033c73400283c143400020800af300189880040803b9b001ad0804a2bdd8c0058846f8401868edfa002de0801cf9021f94809a162a50002c01d108002a10d6440022080016102c7c080060472bc006c19353c00028def98002413c4f0017a080010108001b70340650006038e30001019fb9000c2a9058c036008001d3c6034c80480801c09001cfc80480809c230001ac801603a6e0007e0800b030743c4802c080356f000494802e2ad050007808266e30003c0806c0800f6700442880ae0f6f84002408009e3001cec801816440c005c97e854002e08002f504b78082be081120d000b4c80488c603400320807c1b008ad0805a5a4c34007c,
  0x823b8500017c8018083395b00059c80b40801bf70084ac801c080f4a3001164802a7a1bd0008025bdf0004608001af107a9c803c0e92d4001a0800599012ab880240b7a1000460811509000b4c800608027770036d880022081e4006a040f80005408030df00670880600cb6e8002027477806f614006c01180801741000fcc8024080004725352480201044ec005e08767e70000a8801e292ecc007208a7551000018800eac496c001c49c17c0026080aed1002108808205ec14001402eabc00180801b65002e34810083b554004808000950779ac806e022c9000300a12851000010800ca2dca8001e0808a2300ffdc803a0384d8003e10000357ba46c8004230de4001a44bb50004808016ed013e808132080a5110050bc806a080083303ece882fc082a65b0003108124bb195800440801639063c8082c2080667d011bbc80240800bb720054480bc,
  0x10f41c00c82300cc02460800a9f0036288010080038f0065b8803c0805e2b00c03080960d8dec01761a2e68007208314c0048081c3ed00008c800a08116a10000f08008081ca530004008010080025f098820808a682c1400a80d9bfc006e08008a50105e0802a080c0ef000b8480100311c4000c080074f13419c80e007f0ac00f60800199018a888064080001f1591e0804e080006708000ef0cfccd0066080077300dae88378842238030c0803cdd0534f080ec01b0880012080e61d00032c803c0801d87087874803a06c0480014160c6000a81dced0000408021dd10def880602623080072496584002a0325b00012081032100015c8008080187700094c80c6086685900013080e8080030113d1c0803c3bf8f800689f854800120800c8302063c80420803457016190803c080100301bdd8845608008ad07a50c82bc08e8b6700005480ba08002e3043140803208031ed000c348024,
  0x8005e73dccc480100800455049adc80020a773800700807e0100310880d40801ae3000d1080780802635001b208028562ef000380800e2f0357a0803a080013d51dd04802a080259d068628802001e69800a802d3e80094080041b07f0e080b4241488068a081387d00072c801a0801fd300683080280800a1f073560803e08363470003ac8004049f440042510a68000c080b3e300084080021306ac0024023ec4003c08025cf000884800c0800b6f008114802408167cb0019cc800a0f3c48000cca7790001e080020b2a498c80303484d40054080326300be4480a209e92800cc08002bd0d9a1080380802b3d005f6080aeddb1bc0006081a8f70000b88012099b440024080006b0ee97c800a13c488003e097141f000014803c0959275000014802810f02c00200803e330005d4811e16da1800fe08d0dc00be080a3d50015c080980800d87003550805e0800035080003bcac31501f8,
  0x3218400360808717005748800c0d07a0005a0802b990011948068af9d3c001008008ad0cda64805a0800c9103fd68804e0803413004cec80145a019c000608125e70026f8805408018fd20005080a0861d500018080066500a3e080de03be2c006c30fe4c00060447c0003c0801241029bc88048073488005088ca98002202f694007e080035b0246a8806802e3e800ba0801e6d168514802a26b1c000100800ae59cb22081282acdf0002e080083f08e404806c0800773011f4c8018183564002aba94c800240809cc1001d108072080014b02e2b4854e24d690011e080757701047c803608000c545fa088002080178d00246481140800cc7005b548012089a0750000f8800c058fc00054059fc8000408010e7013f50801808009fd273060804e183d140062868000001008004690a84e080600804a03001860802c07ecf80004085c9290000c080c2,
  0x8047dd00d884804e08003e502a3f08026174bcc0024080d1b100014c802208002c503139880a40b75300024080b6590004288022a3028400082ae39c001cbf3c9400ec0ee58c001c3cc00c0278080121d00112c840e0800dab0c66e08028084a93f000150803e0809c11006944804c08007f70473c4804e0801945011d608006b606f400061065a8002608008ef0bf3fc8004081719d00015c809c08499450002ac805c0805a01002b34805a2de6f00004086e38000601e294002a080d2a70022988048342468002450c850001e54f90c00480803d6f01fe6c802a04503000121325c4006608003b300b3408014082c72b000388805808143c90002b8803009292800f008006a30c3d98802a08000c559463c800c4b4c44000608000830bc9d0807a080092b0330ec80100800e2f0012cc8032080ce8f004ca88016081711300029480620800c0b007cb881c2841f2403d0,
  0x804a5d00c414806608009710ba9f082f6081870d00089c830419c04400de08005a717298080600e94c0001a0801c8b01caa4802431d51c006c86c3bc002a08244f7000758801205725c000497a1b4001e0c1230001e08002ab10ef8480e6080dca9001738802470c4e00118081f271000150804a5c05b4002808118cf002c94803212ca48001c1a6a30001804ed80006c08001750165488020937c88004e12dad4003c19be7400f006b21c00580302dc002c459eec01860800883813fe0800ac0d914004408004c1079b7c847a08036d10009d0812601b494000a0809343000330800655b7bc00360802d4301b8e8800808010a3007238807008949f700001880063198b4008c08000531da62c8034080024b0800301012175004808061b5008d6c803061abd40078114234008c02f68400e4288d6c005e022200005a,
  0xb8534000a08005db3067c880240800aedb57280801e0810a2d004554804e080037308e60880f8080f035000668819e0e6bac017a055a38003a6219fc022a100004725934080b2036f54008a080085182d3b880800b46c80042088e36d0000bc809c081e64d0010f4802208046130043388030a8d458004e0800b890061bc8032031b280018080058108005a70043b900be07907400ea1f3878003cd9059000066fdd7c002c0811239001c4c804c08014b705393482f6082779300029880880800de577e218825e0801b3b1ed77c8104080006d03cd1c80060811e5d0001b880160801279002eec803e08096a9001280808a13ac3c0024080edf70001c4808407cb14017405d53c00060804831001e88804c0464700042080025f0241bc8020080017508004eb01ce5d00a80801f4b003c8c8034080445100054c804e023118000c0349200012080044f0682a4808a08000c708000e9050c29001417b3000082,
  0x80b6570006ec8052add978008081833801aa4e476c041a0804ce70049a0812c08005d100c848815008076f1000668804625f0bc00d257e478005008000472405188028588018000208008dd01cd44800a0804bcb022770800c08021f103cbe8805a08010253e028c800864784c003c22f96c006c136eec002a05e090000a083b0d100006c80484377b40054ab935400743e7464000a0367c8005a0254c400361a00280050286d98013c08d0a770000308530d7ae90000c03ffc800127817ec00520803127010cb0802401cf98000c0ae87000482ae940005408c0b8000c08003cb029400802605974400060800ddb00123880240801bef1630a0804e21007401da0ba41001360800d4f02f304808a1de2f000080b69800006080021d052a0c802408066cd0005b4807c080963b005724802c,
  0x8e25c00668fe7c8008a08004451b5624812a081dd970002d0812e06088c021408011ab1f634480c808029f30de0a480f00800b991b0a348172033ca800c80800061049678802e4eb84400320985801000028803c08009a9201250809a37d1cc00360823cf90011108054046188001a14677c0064083f8f3000054803e080015d01b71080d0093a5000aa1269ec0016080022301ec30805a08963790000b4804e01abe00056032d44007e08004a903da6880b408001bb01a1d081fe066634001c06dfa4006008349c002416d15400a27a04f00222080bd71005c7c81e651eb800042100010f011904800e88c120001008000c520ea4080a849d2b00042084bdc0042082db89000528801808d85800240800095018c90800204a11c004e02e270001808000f101d12080a80756d00016080044f00633c8014080062b0171048018,
  0x1c48f800720aa55c00120366f00062080971500138480060800053080015d037d01002e367914008408054f701a22c80080800ef900247c80be080002f080005939ce71005009b7d0026207353c002608008dd0019608022080373f00ef048006080e0f300369080480bb080000e08723bb0001dc8022080017b05f3a0805a08067130003b4800e08029c300461080700473d000720802b4b0cdac480ea02dd3800c608000710800089cfb5d502d20807603001cd8801c073b90006e08214d30011bc8052664650004405f3980004b8bfc0002608036cd04c804800c3b5c340102351ae800a2080891b000f7480ae5d3e080366023aa400a606be200030041940002608004d50c4e148052080259f001a7080440800f670086388028080009d080019102f5f9002a208824007a0aceb0000a080e01700023480360262b00018080001f1e84008060080108510c8c08002082744900008c800c,
  0x42732c007808006cd002ea4800c080186700feac806e080092f0049108084185de8007c0445b0002c08a11800120800175b334f481c604a3b80026080c44002aa8aaf80040025f380042080da290003e48024080015b0330cc801e04ede00140bc066000d61ec5f4029c080a06100cbe4801c7171a400620dcd8001a8232fb00012080e2190005dc801e082d94d0000f08008081bb6900134080460b019c0090080146f24522c803008001390aa6f4801406a874000a080011b017a4881b0653e08002013c8b80126024ddc005208006850075a880122a045c002c4235b4004c080048100480c800e524b78002a0bc17290000048154259b84006002547c002c080037105d07c801c08007790b86d4808c02c744001c080332b003624803e2e5ee0015c081ead3000d4882a608010e7018d4c825204c3e80010,
  0x27b33400aa0726c8000c09524590000208006080010d83348c806a082473100048080080808f7101087080300800be10025d080dc080159700241880181d6bf800120cb6040062219940003c1780180262080d88f00452480d474c414006c080098f0fb054833c0805945001894824644188000cc0800617005e4880600800b99352208801c08000a35548b080327824640022080153d19321880780507d800240801163016e30802aa2777c0020080036d03aa2c804c0805e390054b48024081006f000174800684693000020cdbbb900000480e2080003d21f2b8801808015c1006fd8808c0f7480012a0805b0100e75480ded812f00552080d06f000e348032080afcf001588800647a2fc001e08001257d9f6080780800737044cf0800c0800c1112f06880ac08000f12d4d40802c0800edb01ac38803408006f100e10080aa3d906400120800fbb03db98805e5d62dc000c8097840060,
  0x7eccc0001202094c017a08000ad08005930196690002081503d0001b482380806ca1000b7c8110373a14000608010a50018c8801e41117c000401dcdc005a080790100477080660a0d7c003c02313c0086053540008408015c52f91f8805e0852c7b0002f4824010acac01bc05739c00e4039804008c2cfc5c002e08001af604ba8801a12455c003608005cb003d28807008001fd009fd880e02237f8009408000c508005990139e100120804787002274801404801c003c080041bb909248040113094006208002b3017cf8833458adf000200814275002bf0804203d004001298c938003c0804c4b0008f0801808035770005e080660801393048424801c2cb13400f8080307d000c4482c80252e400840805d5502811c80687b7684004c08002c5b3c8bc8036061500000e30fd9400780802a13035a4c801c0803ae10042cc80540800ffb0279548024,
  0x83d2370005c480f22d9f6800ba95b474015c080199311e49c83060800aed00946080e8080064d013cb0800e080563f0016548040080003508003c708a9b500060804fcf004008801459c480004802b1b0003a28ce9c00a208049b50209b8800c08000c119692080020804f9100e47c801cc8115c008a01f1d001c40aef080078080e480034080002f05e3b080185667c000b0d66120001229d0a4022e0800cb3002c60805208010bb479e14809e1324000012029e7c007051140400540805cf902898c8014285124002409e45fd00001480340f56ac0098053ddc0058060654001e0755a000d803933000320802c5700886c82da08005d50c1ed88066081531d0007bc806808003730102ec814e0800b6504c9e0800c62ed28003c08000bf08001c90130b10050080098900f19080284b6ea0001e080013d00db248030da052c001a0854d7f0002b08028,
  0x834687000110807c061998005408071590080108006080004708000b305c64d0072082d4390002408074168aa8006608c26c00521a9d1800620814ee5001504805208000ef080014b2f70010044029e78024c3bb3a000220c9f24008a080013306871882642649c000ec81c9980024b55b600004022398004808003c704c8d8803e0801cc901db24807608001e701572080d208000490345e4802009c484900001c80120801dd7031c1880720804df9000614800a0802acd003ae0809008000f101698080200814a6d000640835e08b181500006c81a60806b050009c880760800c3106db6c800c08001a5060bac80382eebcc004e080262706d5b8801808421cd00003880480810d0f000148801c14c1f00020156370032401e5f800c408002d70082e0807812f150007e04aed4002608021950018f8802a5cb6240058092f57700000c803c0801d3f0022a480021b38980004080160f1db3e08012,
  0x8c3b9001bc08003a91561588042318964000408118ed0002f4801a0811480028996318001208015bb0029ac803c0800a63c4eb64803002c22c000e08013af06d9d0804c08e034b000078800c0800061100440802a080028d00728480067166a0003c08008db03f228806c0937acd000030803201c75400a608003adba00608006080041b84e8748018497874007e08003d1080050300e269003068cb38008c7c1170007cbf35f800780824269000d38800869c2d8004010342800800806cc70063b8803c08023530173c0802a0801ad701a71c803c080475d000afc807208003d70800443008fb101b408006df013a5882120fb35c0196249528039230388c004e4d1988006a0380dc0054140f040030788304002a0801ce100cee880420802e930098dc8020080f9310016e480180879b91000194800a7403a00080037c60002801f0b000080809800018,
  0x594e4002608001cd0c193080180793a0001808359470003d0802e06ae0c009008248630000cc800617f1780056b91914000a32b518003e0810fb50001c4802e08013370041d080186faaa0000c080cea70015a880060830acd0008ac8036445e90001e77715c00320800c11002fb0809c080151f0b6e188094aa04300302081a5ed001984802a0804eb500246880340c237000da020fbc031e087b3df0000e0815608016b50dee54801225d63000820eaa14001a0802b5500071880460acb9c001246e4680012046c440096390918002008001af01d63881e0083d3d90003c8801043e408001e080ab01006564800e01b8200082858e0400960801d950909f0801e05679c0012572790004e08030bf0011648020081956b001694809605ddb8001c4ff710003608035dd0059dc8062025120007c58d1d8044c,
  0x80166d0360b8802819d8c805fa180000d88a97c801a0a05100004ac4fe8000208032cb0004cc80185c297c009a0818f490000c080420800d81007c2c8002080eec10007a8801c08000b33436808006080003d056b8c805015fd6400a6080013d080040701ef79001801ef480014080154927a2b08018080068521d00080ca2cae3400141944ac004e0801669111808800c0800049080033d0ad571003408232690001c8800216d0bc002e0800a8531a628808602bf54006a080f607000ac8805a081199b001c5c8008080048100359c8082db8d60005008001a5088e80804008000654e180080440800347005258803001a3f800340806dc300069081100858a090001f0870e080750700376c800a024ba001040824ec50009088016080046305553c80320800223056f688082080023905cbd480260e11a8003c054a00003408013810e63e8800c080059500a380804e25fddc001808001918df81c806802d6340004,
  0x14016400ba0804b59009e3081440a434c70000088294069d40000a1fe054001a08869c300003880226cbd0c003c080028706078c803c0801e2b0fea54802a08093a70016508006071bec00669ff70800ba08d2db7000054809c044fdc01ac30599c0042080139d007db0805409f8180006080210d00302c804c08c5131000024804e84d188001e0b1dd400fc08004450051b4833822204c0006080808f00d74880060800a757ad42480300802f1102537c801602256001e02800005a19760c2a6080125f0b6c1c801a6ca5e000786ab2500046080047f07302c804433680c001e0801f850021e080840c3f080024080066500b270805a08002ef006b6c8084108b2c00463831d8005a08004c701e51c80960802b690037688002084cd890000c48006080061f04193880041cb930001ed85dfc00080802527075254806a04fa7000380800119080011b0182c1024c,
  0x624b8007003b178002a08007c901260c803c02b6a400420802fd1014c288006107484004407155400300645dc0012080402503fe90800a0fe25c002008003730a0dfc804e081c391000080802a080ca75004ed4807209eed800ea0cda740064080cc91006384801808010af00f324800c29dc6c0012052ec00098019f30004c01beb800de080089b03936c80322a0b7800c4498e1004d4083623300028882ee4661c4000e08149db0000b0800a06b6040042093025f0000188050461af8009a081d5b70001ec80f00800223080024b008cc5000208003cb064d2080047f5e88007e0326f400320db80800460800bc3025d64800e08001a3022430800608001af066454800c08136fd00034c804806ad5c004201f01800660800c2f03658c8042023cd8009c521a10005408003010c85e8803404ec0002240800373021cb880ea,
  0x46960007209007c00128a32d8021c0800493a7cf2081c090cea0003609402c007803cfcc001208002a100e460802603dc84001608089570009a880440800043080014b46bd61009608015d701f78480820802d4906b49080b4080273500ade880440801c27005680805413dd88004c105e40000c080041b0e797883e6070f4c005a044b28004607374c002a0800edb0dbdf8800c0d8ed000300800d3d1f8ab0801231c23c004a03c608000a080056508006df00305500500b80d710000048088080032b6e343c810e0802363001578803c0a5cc0003e080af3300b64480168b2438002408018b3069bd0802c08004e10c1a78802abd9c7400240800bf500607c802a2e2c08002ea1bd1c000c08000ad06318c803601b04800260809cbb00310c801c080127300e4fc80a2080189d0986a08066350694001a9c0d60032808007cd03201082de08001eb0a5a34834e,
  0x800985002ee0801808002c50253b0803802dc80000407d328002c080d62d00106080100800101028b0080500810bb30015a08090cd5bc000d6509c9401405e8ff40142078b70018c5c92980014048170001208002570071e4801e04c9d000240802a97000bc8808a7f384c03ead8a940002408011a107523880460809a2500b52c804e947790005a080078b03e1cc80020801a6b000c0880180b3004d000008801c0800a210319b08008080a387000320802a08019a9002714803a69a9380030080e8eb0002b8805c55a140030a4ad2f400f20800107010388805e080159b0e8e8481020811081000318802602d2440016545490005c06d77800280800bdd00961880560994e0f00001480345efc5c00f823de4400f408000f1026a6c80260800fd318379082920383c40044080214102c0cc800408bed4100005480380802ea5008e848064080118d0015848002,
  0x816cf30013bc80300800565029004806608001fd0216308074a3d2a8003604d56402920808e8d0007f883504a6ee80006a9ac2400120804193000638800c0800a57288310807608011a53d083c805008125c00280813adb00158480380803d1f00228480060b4e323000008805e131754010a13e0b80076b4d59c00140816f7f000c4c80105f8c2c000e1f1f680016052a04006e0832b5d0000d080640282780018081cc0d00082880240802441001170813e08dc1d700005482fa0800eb10ee6e08210080008302d180800c10000470f0cd8806208000df01f73c801c080011b032244800208001eb01602880240f77e00070db45c000620819f0300154c80a0081c60f00009c802408001df00df8c8068083ffdd00055480242d9584005e62baa0031a0c10c400160800cbb01104080260ee964000c4e1ab40054080033700ac54806a080af7f0004e0800604c914005a,
  0x23ed400240a4b5c002401fd04001e080496900084080080801b83037430801e080274d02392c802a0648a00010632b80002c08017e91dccf8807c08000a308001cf029611001a0a2cd4000a695328004a080e37d00023c80180800bcf00166480700801a6b00312c80244a19240014084c3190002e480722d0b30007e08000830795f482fa0c190000240a38e80004825b1000bc08011f5211bc8801e355a0c044a1bcab800540802c9f0bf5c080160801bf700810c80686877f4001e0805707004dc8806a080adcb0006e480300802443001cbc80500856915000074800a082d5db000060801208120e9001eb4802a0a9548000808005952f3ed8801801d668007c04ca10005602244400461b5748006c446820004206798c0024352044000677c298001e02538c00180808c47005ebc80e4221094000609181750000188036,
  0x9124800f805352800f608188750007fc8228c45a7c00d69c1770008008006c5009d708138038420001005370000300802f51042060803e0802429007d14801609674b5000018807a08239a50001ac8058080086903c2348006769fc8003601ec84002a080015b0154988050021158000408002c5046b60818c080276d00316880e00801b05000bc8819c0800c11004bf0817c0800b1187944881e404659000ae01cf8c0066080c29f000ac8805c080010d3a6a50802e080040738561480b63bb52800d00801e0b022cf8808408030df000b408032080006708003f507b55d001208037a900f62880040803df3053fd0809e086467b00026c801c0a923c00740800d0f330ab4807608005c91de6f8802015bd58001ecdd734005a73db48015a08015b501dd6c816208218dd0000c0813a01d8240406080079f8d03c080f6080006d06d89c8056030bd800487d08d8002a01c114001c,
  0x233f80034080006d1a856080324ee0bc00d0081069f0003b4800e0b7d0000160baa8c003c08018ad00719480420800a9f04f7b880301e7d8800140802923007eb0803c0807e2b003ad88018074c08003408a6c001d47b943800a246005c0252039270005a080134918e9648006080020b080067f006ff1001402ed0800b80e97a8003e0800e7500213480220804dcf0014b880321fc024001c0802be7045cfc80500801fd300122c80ba4eeab8002e080005908000ef0503f501b6080903700162081b008096a700084080e00a4e00000a47da14000e050cb0001e034c0c0006080214f008b18808208006b93154ec80840802aeb00378c831acf51b800600aaac8001222e6f4002e081badb0000d88038080035b024f68800c515d80005808003df00c030809e08005570382b480781860ec0028080f02f00282c806008026ef004734806c084f861000084802a,
  0x80244d01fab8800208e3c6900002c801c08c67c000e0803c65009670802808152f3002be080060800da3108bdc806801a12c000a0bd5700006252894005008011a700373c8064068a240018080d247000114804e0804e5f0012f08012080191503573c804808035c301fc8c8098234acc000a0bbcc8000602ee3c003c08009d93328a487d4080102b024d4480382dc88c00180a4e3c0036080011b01ce408052085733b00012c804e080220f005100802416be280038080015b046028807001a02800300800b295fe7b8807a1a842400461e6918001208b0e9700003c80ae0dfc68003003ad5800080819d210008488016080722500255c800608000710800097035ee1002c0800313047fd88052202f14002608006470ab1d8803c0da7e0005807aa3001d008002930be2b080c63cd04c02040803e770351d4801676bab0014c0800905002f4881900800f2935b6688128,
  0x1b8ef00370080d48300045081281f3c40007806ee1000ee17c70c001808000d3096204803008010af4a27348012062640003c0802ce900538880e00801517005c4881b4a19160005c0a679800707428480008080058101d0d8801cb7864000480d593000440809737001618800c080005908000e93bad31001654770400385b8aac00400238a4002008020a10060ec801c0834fab0006b4801e082c94b0000c0802a0805c770051848086080037101bd6080823edc8401bc081736b000ccc802008004a90b9d4c8040081604f000d8c80147f37fc004c080741b000edc804e080021d01d8c8804208003350bb41c82a279be80022608001b700f59480bc08003b91795948036064430024c08133d3002d58801c08004a90061808020183f400006c83a8c00060800d2d003a7880a00812d19000378801e08d2f400120285d8004e08014e30122dc808c0669040046,
  0x8d757f00006c818c0802363089e4481440800a2133905481b809f9bc00065db518001209cc14003c084892900004c80060800b3f002ab0802a056a7c007213f5280076080326f04458c80021adba8007c04d130000208003559127c4802208002c5141fd8822a080904f001d44801808195130020d4801c080134f0164f4806e636b90006437ba680048080010d080044301bb89000c08271090000c0801e0800a491762ec801a08df9eb00005080a8080120d23b480802e0c5c94007e046cf8007a0802dd30090048078085cbd300022c808408093010041cc8112080425b01d598811c0f13a0024008013bb07996080ea080021d006f4c804606b4000012083c3b900003c80080810b7d003f9480240820cc30000d480647ee724004e0801bc500afe0806c0801b83072d088054068520003007374000740624c8007c91dee000bc48dc58004e10c16c002418f44c014a,
  0x81627d0006dc802411b1e4002e080014b0270c0805a085d7d5000084804a0b6dc9100000880160800a7f0f5f6480a208087b300406880ba02ed04007208416e300039080420804801023e8c800c02b8cc001e08001a512e7d88126088c6330000fc806208f23f9000038800c08008270f62508058080037100f30080200eddc0000408723a900004880a40b89d000700803b2d05d4b080180a5f60005605f81c013e5c6998001206dfc4053404cec400702a7bfc001801aa240020080035f0053fc800408016f727975c803c080031d0dec6c8014db7154002403d7d400b837bc6c00120a0cc800b008021e905efa8800a086785300015c806608000bfaabd88803e082cfcf0000ec8006080e2c9000250802808007f74109408096085108300009c81ce0818580120080045502b848801a01b884000408000e3013c44806e08010af001b20804608066400a40805cc900539c822c,
  0xe40b4006010803c00b016fe9401f201fca8000c0c72d0003a08000b50799bc801e258ae000740be8f800160969240054aa199c001a027fb000b40800611986b88802a08779d7000134803a0245400054086b5070000488024102930003c0599e8000ea0a3cc00ba3a6df8016c08003a10233d080ae15720c004a0801e1700d90080d0080b269001c20805c39cc28018457e5e0003268252c0022080658f00154881160812095001b048576376720003608001cd15268c800602b4f8001c0800c8316db50802a0802dc500ae24801e080697100b220801e080011b02b7648044305504000a020478001404b260002408335b90003b88004080064101bc3080146ca4d8001e5ae414009a08001bb12cd0880780801e2f058758803808000bf080025117d71900a00804dc900da5880aa080153d000d04846201a90001ce,
  0x8004cd025f848070080004903519c80261755680048080128f001978801809ad98000401fb600020080919d000820800408010af414828800e08f865f00005c809a0af638005c080010708001af00f351003008003a910f1f0800a1e7e9c00120800251142c3880720808dd300234c800608008332b5138804808098050007c8801a080051108f12c800c100007f277f04801e8973d000cc08009f501d7f8836c08000f10ed80081dacfe6540490223974000608007e107faa0803c0800907016e78802a0ada8400360800ffb17e278802408005514fa2e0804a806d7c000408b2b77000084802a9e63d0001808008710c0d80803ca1a2b800060800dff1abcec80300faa1c0014080065b00337480040819d650000fc801e6aa5b000261f2a34002a0b54b00012080224f03a084801e032d7000460801727000f3c80020816c0f0022a0801c08003a9043ff880440982a0006a08007c93d086c8030,
  0x5133b0001608002cfa2273c80ae080018d276eb880d4080050b00a640800c99221800161a10fc00121df5c800660e7444004403de0400060838a19000098800a09507c001408001bb69ada480821a9c2800020800419006d24802a080b64700076081600800bf500666085d6027b7c03023beff0002202595c004208006c504ace8800608599210000e48006080022d05217080180802fcf020be080440801993004c7880064b2c140006048d40007e056af4001e080079f2a62c8801c023f7000a45924a8000c08000c105fb10801c01f308003eb33ec4001814e48c009008026650013dc801008107a1001adc800e0805c4b00a8d0801247b15c013e05507000540802ea500d52881480802345018a388014080016f844db0810c080a553008e38867e08003d70286a481380ffa5c007a080009d080062f02007900120805bf300421c800a100004730d8008056,
  0x8000b3080010f019801000e080013d00f7c4800c057fbc001801dbac00e2080ec1b001ab88072047c0400060812143001158803c080006108000837a82310020779630000c0800805001d08800408047ed0003908074080173308a488801c4cd9d0002008000d38ca4f0801c2e6d58002a59fa0c0014254bcc001c0801529018324800c0800a93051c248024ca13f4003067bc84002c5aa204006a0801d5d0122b8801817c3280030085cf5100007880c82fc8580076097fb1b00000c806608000497404008018080b9dd0048f08014080086900a558800a09cb34003677cbc8000c081d7bb0000f08012089052100005480ae0800cb9007e30802a0806863013ee480140800617004b1c8172080184300897082400800aa998b6b08258080008b01d10083020816f0f00042480300c793c002408008dd3a7194806a0801bd9001680805c085abf3000158807008005fb089b388026ba407c000c0800757006724808a,
  0x80057707934c800a0800c31a07ee0801e3e73e400140800745005f14803c0805d5b001d748040080163d003dd4804217fe8000120801bc501650c805a08388a50002888056081415500010c80be214c80006e08006fb005b34801e054f080100080003d08000679e392900ea240474000861eca4000a065610007408100ab005f98809615005c064008003f50fc6e480e609b822d0000108040080038b0159308020086a2770000d080068ac8fc0016041c880050080249b001e688034d4d9f000080a490000640f5c28008a0883ec0030080026b08bf4480380803cc7000d94800608059e3001838807c0802a0104ed5081260805a77004fbc801a073450001c020388005a0886ec002a33f15001580800a8b017fe0800c0801ecb01d0388004080010d0357c0801208075b9010b2480440806601002f448624080033b0800449013a8d01e003880c003402e854008608021b31435a8804c,
  0x809a75004038802a0801b6b0cc5dc810e080285100fd08800608001cd059ba480602a819c005011bdd40012dbe788006c06cc50001e08008f5004754809408006f7075cb48024063e4c000e044ba8000a04b39c012208003fd1b36d08478080080f0090c0809c080438b002fb8800208005db5b33948108081357d00020c8042080001323e15081260a573400a0088a9400b4cf7cbc00369fccf0003c080178d02fb68802a04095c000e080036d08003d1008fc9001c0802b9905e9b080060390b4005a08003f103477080320f45940022080605301b3a880066b307c00320800d1f00254880965b6334003608017e9005e00801e08c63c0058080038b0b924480309e4bdc00320a62ae3000010801009138810000308018080045d3b400082a201b26c03ac09ca44003008039bb03618c80080bb4b4000a080175d2b1fa080480801537000e10805a035a840014,
  0x318810006208015051fe7cc8006080551b004fc08004d39968001208000610277a480728dc4500042080353b00495c8062080a26b0007b8806605abcc012002778400ba169c58001c080007f048ed0816419b178000c080a3a90001908550973bf0000e1b8edc0078262ebc00060800841d714288016080009715636c8060099448300000c8002080026b00e6c8802208000fb025494801a0800eed032050800a08000b508004550260ad006eaebb40011a36d2ac000a0800c8301f188803008165010007f8802a0804483001d64801eda7558000c863eb0006c080bedb002ad88024080819d0097b0802014e790004e125d740048089fb8f0000648016147978000c0aec600044056668004e08000e501561c80de08072950002c0810c15cf48013a08e7755000044805e08036110010c880b6080201d002d8c82bc081a5af000a14822a0800d79014740801844afb00034,
  0x800727178ba88084085dfad000210800808008831f7f20802a081f7e10018d480460800e4b309fc0804208053f303228c807a239a88005808004b1c0a368812879398800ba23727400d0027504015e020638052201bd54001e923458001c16ddc00026080028d080038b01289d0064080041b0343ec801a0800f4700d6588076080217d003b04801208085d3003b88802a08003d70b5efc8032776510004c08001b10ca4888084080033505b3b08090031530008a0816e5b00078c800610a730001a038fd4000621a390001c080970d0002e88038151088000a097ae5900002480300816e170005f4803208514f100017080820801c2b056934803e10000835572f08036067ae4032e03c13803500800b5700c508801c0803fdd003d5080ea0947c5300002480e40802e9701028480623b585000720802485039584800631a0e0000c08000a726f7c8800a272874004808002590800685009a8d002a,
  0x8cc400012080093568b80c800e0800b2953bc008006084af2f0002e48018338b84004c0802581039e7c80aa0806dcd0114b8803ac80ff40018036ce4008a08001c947f220806c08025270832c880c808009eb2c89d885ec03b3a0001a0565cc00120945580018043448002a4c4a4c00760800bf5010cf88038080c9e3008d08800c0800a6101c9d0800c0914a0f000038800a0803bff01740c80c62d2238002aaafa540030079d4c008a08207610001b08050031a9000222f9fac002acb37d8001a0816ba90000dc8016174588007e0800b9900389481560a3e3000800800e3538287086b2080015b11069480c0085a0610002c4800830f52c006c0800fd10c0fbc800a0ae6f0002607cd0c007c08004a3004c7480480a78a4003208007bb10a3c8801e08001670800449033755001008000831bd53c8080131b4c000c0d1024001c08020e30208bc802a,
  0x808ee700a9888022081169f000144801a18f79000307b22f0004003e5b000140850de90001d8805a080cac900038c83ac2ffc94014c20f58404c002fc4c001408023ad0d5944802208042050004c880080809c7f00a2e8806001b8f8007c08008e1001e308030a0a3700062028754001608000251188c08050080150b0d7d20804009db60006c90b5f800062e9b84001405ba74002208017d5013d708008080f11b0062c08016080204d0263dc80121b2b500018080b60900114080380803d91055af0808a06604c004c0800e350109d48062080f99d0002e0803008007f7691b8080401f53000056082ba0500017c803c0818c35000884803612dd90049c080014b00cbb8850a03cd7400449e548c000603d1b000460f1a940020081381d0003d48084080142f03a50480060800ed50a5c7080060821b4000605c2d800220800185080025f00cd45008a,
  0x8252130006e8800a6f74f4002408069e300021c803e0800df3003d108010080107b07c050800608029d50012e480122bfaa00014045ce8001608002230145d4803c09d1b8900000c801408009fd40e22c8030083d4b300043480160428a000140800b5d0030b8802804921800420808b0d010fa480023d83e000480212b0005408000c709740880f07558a800240800cb531e2c0801c08149c500163880ba75750c0002222d1000520800067a5d524806e08017cb00725081fe08247c100031c8606080b5df006668807c696e70001805dae000200800a7b22412080540a91980022080062f016a7c805a066c00002a0804efb022b548008040d84000a08000c703ade8802a08005ab06e874803006d7c4004e0804e7903b35880a227fd2c005a059f4000420c657c002c080569b00079c804e080d393000b68801e0800239014e24806466f1d400660e6ce80008,
  0x803f91000bd48298a1cc7c00562865a0001c080011919ef488042080357b0024e48048083207b00012c8012080152b006210800205bb1c000a0800ed51ff428802a5b8da4000c08000470b8dc4801e080560f0011108006278544002a08023d50049508008080474d0008c0801e04f394000a022a10000e1b6d9401900800d79009ad4801a110a80007808f5bdf000050805802d7e00060083018b0002a0801a0800dfd033784802808006d303a94480aa0800a9777a268802a0806c050134248094080118135f64c800e0800da3001cd080760978cf900000c806e08000e308002a50612b9033c0802b6f002710837029b8f000960802221063204800e,
]

theorem S0 : RSFrame.seg 52999880000000 52999880998370 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100451044004111450011410015410505555455015541414555440550511555551455555551451455551541555554555555555555455555451555555555455555555555555555555555555455555555555555555555555555551455555555555555555555551555555555555555555551555555555551555555555555555555555555555555555455555551555555555555555555551555555551555555555555551555555555555551555555555555555555555555555555555555455555555555555555555555555555555555555555555555555455555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999879991808 0x0 D0 7630 = true := by decide +kernel

theorem F : RSFrame.finOK 52999880000000 52999881000000 52999880998370 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100451044004111450011410015410505555455015541414555440550511555551455555551451455551541555554555555555555455555451555555555455555555555555555555555555455555555555555555555555555551455555555555555555555551555555555555555555551555555555551555555555555555555555555555555555455555551555555555555555555551555555551555555555555551555555555555551555555555555555555555555555555555555455555555555555555555555555555555555555555555555555455555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999880 * 1000000 ≤ n → n < 52999881 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999880000000 52999879991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999880 <= b) (hhi : b < 52999881) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999880 52999881 RSData.cov b hb hlo hhi
