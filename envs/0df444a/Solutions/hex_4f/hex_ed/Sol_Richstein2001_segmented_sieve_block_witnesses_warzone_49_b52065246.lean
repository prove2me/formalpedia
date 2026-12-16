-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065246
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:43:31.15814+00:00
-- url     : https://prove2.me/submissions/75240e13-9712-44f9-a53e-130a05bf4f83

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065246. Every even n in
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
  0x8008514cca10807a2f1b9c003409210c00bc09ba8c002808065b9000c6c801e0b4c30000814ef00000603d81c001008005f3050064804a094cc00096180af4007c08025cf001b9c80422c8518001a088199b000154803a080ed3d000150804a8e3b740030080009708000f10d23ad00121151680060083cc8004e1f7b7c00c40804d8d00c8f4800c025b84004404affc035e085781d00007880fe08038b7000e2c82bc0aa65fb00000c807801fd3400da0803023032180808e094e571000024801e1b3a9800060807861002db480026fedf8002808003cb003df880300802231059e9880a208002f96ed45c8026134db80018080016f08005cb01728900180800f29020458800c0c2560000a080503f01f3ec805a1049880032759e8c0012284a70001e0d3d8400540bc9a5d000004808a019f280048080058101d348801008050450190f89638,
  0x2241c0012080007f08000fbb7edf100d20dc8fc00683c60ec00900c0a04003c0e78a4025805123c02ac0806e33000cc4812cd769bc00100802add005f3480cc0abbca700000c802ad4d5580132084e0bf00003c80480801f7500615c80081c6b6400460800a49097c98805a08001e70142bc8030080cfd100054c803803d3540060080004f08003d108a91d00460802b990c6048800e08047170422ec803a0800139080035b06d909001a02471c00ba080149f25f840806c13b6e800280800dfd0bed888050080218000a080d09f0062dc8044108bb4002208002090ee668803c08001371c64a08060682860002a0837f8d0004bc804804ebac003608e679d0000308006044e1400240800c5b6bbaac804a08056ad0032688010179d7800300213a8001e080cdd30008c480140800565004a8c809c08006b901f2448178083d10b0000b482d051c354046e08000df010aa0800e21e9ec000a,
  0x800eb93c9454810c099ae5500000c8048044e2c000608024f70017e88050080002f05b6a88004080ad5f000d50807401aab8001c08001df00d710804a08055ed00040c802aab2c3803702598a8004a040e2c00664ff4980016080bf3900771c801a566d38000c0801b410126b08016068e2c000614bde8003e091b90f000014805e08008713244808012cfc684004e04c2c0003e083533300004480583fc30c0026442b2801ce0800175a0d05c809602e18001260803a4b001544811e020508017c08013d901bd00808a056f9c000c4c1ddc00160801f67008aa8806601cefc0060080052900e5ec801e080004f03be208036081cdc30008f48012020430003c120d3800320800265011c4480120801105009bf0800c080037313cac8805203ae0c010e08045ad049c68800e08664330000ac8022534408002a082b84002408017a502916c8084,
  0x800c950fe72c8048080b579003dac803043d35c007808038c900076c801208162c70000d0800c0803ca7043be88018080136905e168802e080275f000834805010a9b4002a080b0fb000178811e43646402ac08002bd30699c8030080002b23501480200804b4900145c804291a0e0002202daec004e08001b11c6b008014040e98008409f53000de082665f00089c804e115598034e0801a4d049b8c81a4080114728bc0480044c5da40050d6813c0016080023b00c3c08024080038f2c99588072bac7d400146f6244001e085da2d00007080a80831d810000e080fa088976b00009c81ac17ca14000a4f6c800072089a3bb0000248036163770002a10e474005002132c008206c8b800260800a93003524801e0288d00064082410f00037880240868749000060814428b8b803fe08000611290bc808a08003f10246e8801e080abaf009fa4804c080092f27adac8014,
  0x8020e300190c80100de75c00ec08051b900e1dc801c08006ad0b43e480985f3c14001c15aadc019a303be002bc0800dd300211880420832bb500006c8062080265302d620801e080a00100cd4c80420262600004080b2c700af38806208005cf012494800ca9ddf400120803bcb000a788004092670002601dadc00de092468035808019490048a880f0244ed8009608018b30e5ca4801206f40800024ac3240012100001723a080804c080015b080017b04e5b900120344ac003039b55c005c960b7400666a47a0006c080158f03ecc88012021b24008e6207d803000c217802640808981004200805a08001b100dcbc802a1770d8005608025f704fbdc803644f420004e0ffe8c004c0be6ec002c8e784c000601aaf8000c08014450068b080541c7518018a2b734c000c0801feb000c6c800c08000e906b8a48008,
  0x8000f1014c948012080be090052b0802c5d5c18006c1ce440008a081ae5100202480820800eb1015b2882ae080848b0118c480ea0815fd9000da8804c0801139065160801a01ba6c003608018c104d0c084c20e567c0094081b49d000654802a080120d33aec08012080dcd300012c8018084ca89000174802408025cd0015548002166820003a08000d30c92348008030134002a0800b8d014e88802a2be49400302ae144003408005c907be34800c08006c5002fc480540525cc00aa04a0180096080842300ad9c8190043434010acce3c801e608002b32ed984822e0938f11000010812408001a30171d8806608009890064bc80d408730b100002c806c2f51240016085b900018044d60000e130bbc0078048b3c001c027dbc001e080841100c120803c0802a8300697880080805f65000f38805e4bd0bc028a04b45800a02b6b1800c04e1608000e,
  0x89dde700004880140f530000280800f4d18ca508002082ad850000d4801812d94c00ea07f2f8013e080159700fdac82fa0800e8f148d788102080e2bb00015480d007875c000c08117ad000b7c8012080c5c3000198800c1b8dc000723a1c1c005408004fd006dd4816a0244a000fa08981400201cf0e4004e084e87d000050804608010930c89c480f208016b50192e0800a08009a377b134800c04530c003c08016f90010bc806c0a31dc003808037f100f8548024b72cfc003053651c001c6134c4004a080db3b0001c080b8080275500e0d08002088504026434dd4c01d8030fb400500487fc007c01982401a4022e9c02fa08055850043808032080016f07619c8034080127900530480d40c814400183a5bfc0016109f50004408006c51c93d8804803c84800162284bc0048ac23cc001208045bb0023b88012,
  0x800b6f00584483e4608a240138080722501d454812008013df00120c82b408009e305496480ca08007db027f90806008001f7007170804a0814413000284801e08091f3010d0080402e9680000208024f50008d4805206f288005c0804f810057a0805a08004eb00e294805e0803191003bd0801408023c90756c880040801b59091f808008158dd000220800455004ddc80321d1a48005a081052f00013c801208013c30014b0803008004810f6130c02a080222100444480240989ec000c0385f4000a0802c59032a78806c7969b000d208009076a484480680800b8900fa348460080025704bb3481b0caf25400d208023dd0008888012d5e0ac00260802867002648803008090850006e880160b45dc013e081e3b9000cc08158030af00046085f25100009c804886ecd400ba08001c916cb008002080a93100023c80160b877000321f06b40018080006b03e8f4803c08000e31241b480b401ac2c009a,
  0x49e3000120a173c000609b76000e408005810d7ef8802a080590300072c80080867d6500005c801e056008002a0367ac0102160720002808059890085508020048f1000360800dd50339c4803608038ff000808800c0811545002ae08012082033300007480940802209125cdc801e0800c95640a2880ea080114700959480bc0bfa3d300000480120668c800304d1ce800040800d21007200814614b42c00600817c8f0002d487d407df5c005a08001193a66b8803c080263b001120800408003050070c880300a3278000c08006492e45e080120803635008b74803003e37c002002c2f400401beb14001a1fa2e8001608004d5d50cfc803c03764400144522dc006c01ab9400581e2574004a081a66300010080160802f6f0005f48050bb7ee4004c080ae61001eb4801408011d74082ec8064080016102187c801808112ed000a74800608009a927d7108036,
  0x75efdc001408056750045dc8054123454010073cc8c01d60800ed5029f6082447fd1a800120800b1b24c564806e08000e303bbe880340810ca300111080a804f3e0002a689d3c001208149d5000b58800278f094005a05e750001201b82c00100de80400021693d80058d4dee80042288b64005a508b0000081fb61000120808a5b001234808208000ef00fca880140801697000aa081567c32f401d4974adc02ac080676f01867480420800d5500a0f0805889994000360800ed103e5d4809209e13a3000010804046077000120800ffb004434801e08012af0101d0803214f21c002808013ff0923c4803c0800281109a648122080004914eba0821a081013b00339c803208026c90094a880660811d8300224c801e0801b2f002e408064080353b00133880b40801e25000ff0803e08010c900148481965866980326923464001008031c7000dd48096,
  0x84baa900016480340900b400540cdfec000c079fa4002c080089f34f8c4802e080033d02488880025e11bc001616a778009c08052a5036f60803008007550e82c080200453800046080015103ca8c801e080010d0245b8803260976c005e082124d000108804208002c57c1514804805f4cc001208000df0800335018f61017c08000e9013178801c08212a10007b081bc08007f70baca8862c0803e77012fa08042080065b0323448024080762d0030dc8018093c94004808427400040847d19000114804a080493d000db8809a080a7fb0002648002080031300b80080f008007c9047ce0800a09c0840068081070f000724806a085274d000228802411b7a000140800409019898803002cba800280801871016ed8802a08003b30be6a4801e080080501597880a209a35c007a0802fdd00308080d80807fcf00041083640b4498003e0801b4f040d44803008001390674b48054021b84002e080011908001752076190006,
  0x44fcc003a080020911856080449d53c8000c1447c00010080061f01b7208098080ab05000370801c08060cd008178802c1d46e000d0080e1430003c0808602881c001814f1140070023eec02c0080302300115c804011525400980807087009a4c800c2825a4001c0803afd000b7c824c0800db70269dc815e082b307000070800a08163610002c4800208114f5000848800c083620002406d29800ae3c6164004c080164f002d6c802408032f9045834805a0803335002cb880da4953ac003c0801147001a5c803a186618004a04102c004c0800b0300b34c8066080018599e8b0817c3e054802b86cad48038a038e7c006c080dfc7000544806a37b25800022897cc004e02b448004c0802e19050010805608bba9f00001480767c7aa800240800049080028d1fb6f10008081f759000580805a07f3fc0016052920004408123bf0005f8805a,
  0x8015c5004484800c0800d2b00197c8010081b94700093c804808415c00f8082f38f000284800a030a3800b0080181d000b4884420804b8503e22c80382eec44000a0800233007e908062b89d9c00160803aa9000780803e202f9400d803598c002415e4040006080004f0800083064f0100b209b0f4014c0801afb034b5c801e3c2af800523b1c8400c6080747b009948803608419750002ac80ea08010f10755e8802a1669bc0020080259f08be4c807608032ed000ac88242501c4c00780800281150754804632b698000c0297c0011a080065b05424c801a4501e8014e08009430061d4825a3f5ee8001c08005cf31b39080062dbdb400200211c4005a0a8250002a69d04c0070244b240032d62a880004080143b0b68b0807aa52fe400660dee3001d208006115d603c81fe0800fd3152cd0800c28d0e801b0080015d3427988002,
  0xb3d991000008801c20dcc0003247cf440010354534009808f634300001480de75e3f0001058329000200803109001090803a08007bb19455c80a401c7540012100001f08000c1155d11006ca5eb58008408038b7009d3080c0080332f005290808808071d100156080de053d5401c211efe0011030cf40001e75d7d4000c0800649432ea4805e0815a5b0003f08002080037100cd64803c053fd4001801f844006403afec0014080360700082c809a0800de50034e0803c08002f911f65880d8080092f007998806008003e51404d8818e1c522c038e080736100edc0803e0802ec300cbd4803a0a44900032084333f0000ec806a080fd0d0010f883b6145cdc00243e766400160da6e8001a0800527186a54802a080083f0091f080300800c2504ca308022080077902ccc480b696232000100802fa500708080141b924800040800ffb0011108044080ce65003e388012,
  0x800595006f48805612992c003a0800bb92bf8a8828402d0200106020a54023a171de00014080166d00d948803a08001cd0875f480140815b330026bc800605e6300016131f6400080855e05000134800a080023300c000804a087df8100001c809c08011690012748034081839700021c82fc7f1d44004c2372c4003e0800f6700934082f409ecd800280800dfd0013c8800c05ebf00102185c34000e02e87000dc4b1548003c08027a7000de08008c2fc900072080009d058144801c08009d9008b14801a0802b3d00a9c080180806e03007510802a0806449000844800605d2f00078083a4000841aa308001c080009717e80080c0083d66d000180800c080044f00da5880f002e2a8040e5504dc030208004550216688076083c52100003c800808142bb0022048004c05d84002608000b337aca88028059718005a0912e4000808002330b96148006,
  0x81ff3c002a053bc8001880e248002a080057706af2c8062080658f00031080041f831801500801e490021d8805cc0b750001e205a6c00040800c0707806c806e04ac30002801c8c0006c3b209800500819b3d000598817a092ad8d000014823a0808951000aa080520800aa988e60c803c42b8740042080018d2a0fc0800c0833217000078803e0821c830003c4800c6f9ed4000a597000012c0800265080028103b4d900240800bdd0952e081e2080062fcb0f9c82c8bda9bc001a02b6880018082e66300005880720809ce900ca64802808068d10006b48056049f2800cc217b70005e121a7c02f408055b7022f2c8038031ba40010085dc4f00003c802c08001f320b99c803016739c0016080026bb1cca8804a2c8eec001e08002d72a6f8880527f0224001e9011b8004808000e3080043f01d29901c4a0db9001c089f6d0006e08014b1005ef48016,
  0xc845c0286ae085800320c0bfc00d20320f00270080123700119080540801433005e188022032f94003840d6b40034080076d0a5ec480180801f9d007734800e08008210d32a0805e0801307006ffc800c080b70d0004d480260800bb70c3b00805207a24400ea08003b902b308800c08024430e3670800c0803d1f002268808408008155f87708056655e640274b73c3c020401c1dc001e2b777800120f0774007a0800aa90095e08010948540001e0800943006e64800e627e48009a0800647080074f003c6d005c08012af0571fc800a0800a63605568803273337c000c08006070bba5c8042218998005a1c6684007e088bca500005883dc0800b7b023b80806e081cc250000d4807e08018eb000cc8803c38fe3000600a1b2f1000010808203e40c00d218cf4800a40800b9901828081260eea8c016e360c2800460801e25000a2c808408ac4c900003c800c,
  0x58ee4003208018130160d0804608003e592a75c808a023a9000f60cc534000860ac9400769a6ed8000c080106909d7708020cd1930000612703c00160800d8d25f03880060a3169500000c8002763928000c080038b29d11080060801c0900662c809a08d330005a080011901b71480e608012c100de50801c8af9a80116080036d0067cc800c0800b65009b14814208030cb093270812e054184011e059ad802b402ed90003a0800761065a548050080783d0005b480d0082bdcb0000fc811008106c9000e24807c02460c0014080556700049480183564dc00161946a0003001ad0000cc14353800142261c0000a2d7674004e0ae6f0001808023c5000a20802422e048006213a4bc000608566810001e8804e08013692961f4805a023648001608001853ddc4c81ca080c6cb0083d880a03cfee8010a28ad4c0060,
  0x2d808002e080006571d9b4808c23e754002208003d101c59080360800b7b0ff71480181a3334000c3a1514001202722800601edb4800840801b650ce31080140adf48002ac68f840052729db0003006a710000c9b9ef800260829a3700013c8084080715f001c6c80c60823ec10000e8820e08085a3000f54833e080002b0c980082b805ef300112080010f021c24802a6e25a8001408000490384508048080a88f0009a0801e080064700d0b480820846fcf000060801a0800f5906c4c480520800641019fc8802a0a480f300000c800c080015b0b6754807e08000e9080015100f961000c080030100cfd880061a22e4003608059ff007bf08012080227f046794806e08079d5000730803408006df1a2668802a0800bcf0048848026081170d000608807e01f9f4002e05e6b0008c2980e80058080c7e1002cb880420800269008f64802c0b5ccc00c602fe40068808000df02c550804e,
  0x14f760004808000830479d080a805b3800050080d2000840800277028e2880123b003c004208004ff719650805e02a8c400120806c91005190805c02da48010c0801db719c08080a2080456100350481106290740004080179b00156c80480ff4ec000e7caeb800400800347024498834e0816d770000cc82de8054b00006abf064008a08084af00a5d0801208096d100a47480b2080354107e738806e0802d1d0007f4801e3f7070012486ecc8003e080061101fc1c801e1103300028041b800084474fa8007e08000e90cbafc805a080dac9004a88809ecd86a40016080121d00762080300808e2500300080140d6dd8004c3e7b40005603bbdc00180800e2f002adc805808000ad01bb1c868c02323c00640264cc00b6086d68b000028803a09402c9000024805a391ec0005428f098006e0804e1d017f7480160c0f900014,
  0x8082f1001418817294ceb4018023a4bc0002080135d0014f080360803cdf003284806a08002ab08bbf080a2080098f00609c80c00801e3d00b76c807407f9f4003408609970000fc80443113fc002209543fd000030800e0801a6b0026a4805208000ad0ec130800e080043f0040b48072155cf00006ca719400724025c000480800d130624d0801803c4000040044880024812a670008e0742ec001e0827827000e28803808087dd0002088064080085300f5a0806e16eacc00340984fc0038080999100040c802e08000b30a4fd0801a08010b12996cc8054d1bcac009c0805189002b0c807821fa84006408006fb14526c810e080241900fe88802c777ad00078057560005a08031d5000bbc80be163c50012c041ce802ea080016701bb5c804803e95c008ad0cbe00078080368b0045b08016080214f0056dc801408033a1004bbc806c378fac0052,
  0x8004b100c4c4802803a35c001e437928001a080142f0612f480123526c000a638b3440212080065509d4b08154080017f0204d880320ad91400100800f0b08f5a4801e08136c70005e88054186240000e025cf4003a080011501e2d080548dd8d800aa589084004e080044500c5788060080036d00ad68819e812a1c02280801a2300261481f0021d2c002c080016708002b300eb05006408612c70000e4804e080005902d090802009b8d0018408069b30008888092080013d3af654800c63b3fc001c08032750029dc80aa0800ad909652080365f31dc004e08043a50089f88004080a59d009b70801a08013c30096648070084420700005480980a0edc006002775400a23bb5f8000a0433440006081888003c1cd0d000380802e93001940805847ab70004808000290800265254101009608380d500009c8056080d7ad00057882ec0802b130017108006080022d13998c80e6,
  0x818cdf000ad4805409527400c27efd480046080232702202c809e318fd000166f5424009e080031d25ef68805a026e6c00be0800407029a1882128d609400a80805bb10107a48394701904007e04ac4000260801b4f02cfcc80100811a95000174804208013672b84508090050d3000182c4900002a080024b016134800813a14c002403e56400120830035000110801c08008ef007008804e24fef400e6ce9cb001aa0837beb000404804e08004eb2a202081020f36ec001808002a165e1fc802e08062ff0002d080180800e3525faa0802408039bf002aa881260cacd4005a6cfc180006d8570c00120880080018080b6d7006fd88024080063d053f10804a6b6e54003a080107b0091c880202bef88005208108c10000fc82b8d50f0c019a08000437fbf2082200800191255660801208010c92f289c800208028bd01ff288042080b1f500060480a8,
  0x8019150027e4803008003ad2adbfc801a0802f0b000818803c0801d8904211080e20800101014cac808608000a31ba880c0180800107019df0804c0809e3b0045a88096080139d00aa1c81b20802abb000e48802808001bb16c848809e0801f1b001324801e36d4e000340800b230524288024086d89b000030811c0800f251bdad883780804f3f0133a881860800a9701c444809a02f4a8001e0800a61115584800e080de77006a70800a292a1c0084288ad4007a0521600034054ca8002605cdc40016052b00001e0800d0f16071c801208002dd6cc7e080240801f7506f0788020080642b0002f8804e0dca5c001627a65000f808001b13366e08028085230010a3c560c028808007d3c4fc6c839408049c00ba08002f90481b0808019d99000660800b110054d480120805e8b0010608064080069d0c3f48801223f15400320879def000050803c080006d0748d88034043950004e06a02c0018,
  0x8003771b8b7c808e08c2a61000018803c08002e30b001080080800049052b2080161d280c01042ced740088281b14019e08f2a7f0000608006089c7c003804a0fc00f608021850020f881a808000590800377032d1904b6084cc7b00021c800c110f04006008008e9005e14800c080092b0fa53c803208005bf006ec8806c129cd0004cb87e6800c8048bc8000a08007bb01ef0c80260801f8500d2e8806402d900000c09299af00001880360801da7000984800e5e35a00070080032908004b1008881002c03576800183753f80076066b3400b4080010108019c803209d6c0003c080157d03e698804608012bf16be94803e080052f04a140813e080015d06d13c83c425718400380800089080040906ba1d005a0a043801d80800bc3010b7880383ba4a800c409c8d0000ec0541c0028080022309fe64805008323c00100242dc00323801e000220802afb0615248060,
  0x21a8400120a6eb8002a080004913d04480180806ceb00278c801002d99c008a0225900084391818002a4bdc44013401e76c055e145f10003a201b7c0062080055100c1e88030081fc990000b8816c339a2000060800be9001adc80020803e1100ec9080301ab7f00006026c5c000a080f7310001508006080064106dbb4800e080464504a108807c094206f000030807e10003df00e784801e0715680042080007f080049301ea15003c080238f01a4b4805c080954b0058b4803a080002f08003350a875100960805afd001fa480cc0800043498d1482ba081779500009884263aa51c01080563fc000a08002f5294588802022fcb80004113ee0004ec54a44007e04ddd8002aa39c74006608000ef010128801a02180c0004036b94004edb9ed00002080ce930007fc800a0807c190029288008080f5c9003458805a528d0c001c080159b0236c4805c,
  0x80d6e1002df08048080159100b100801eab69b4007808004a301a7b4803c4c4214000208001a30161d88022080637d01649480020aaf5001fe21974c005a1c8c200082122154002622d330002e080664100135c802c0800a7f001bf4802e0800647103200804408042f102edf88034080fd31000150801e0cbc1c007e7486c8004e08001af080055d00942d002a50d318000e87ba74006a08002d7c7d50880360bc70c001e080008b08003ad04ec91000e37109c0034080285d00290480503a1c540082080188f005f288522619c2c01d60804bbb0005688004080c37f0005d0803802014000425de31400520839a15000288808008029870a13d880be080002f29c3f4809081d34400540800e1d00e15480060879a8009e080035509d9348010080023901cca480540801c8b000dec80120803577018f60805c0806965000268808408001330a40e080124228e4006a08001c90113b8803e,
  0x80183b001470804408021a1005d2880120800f5b018d94801c0892ad70000fc80727f04e8000c08001fd072ed0801e0fd91401040815c790019f48510080337f00184c8030068e7c002a0801c330031d8804608020111226f4805c0806f1f0003748016256668000808001d3038cd8802e038844000611f730001e088254007808330fb00006c801e119bc8002c6427300070397470004e0803c0d01104c8054142aac003c04f974001e25a4d80008080051b5c4ce880220804109000aa4801823802c00242c985c001208131950013f8802a0801faf00537c80c658966800300803a03000708801808002811284188006132fcc0030080877f009cfc805a04fba8002c08003d100f620806008004a30060208010080018d3d05c08018080049d31e7b0806617712c0008101e6400fc0801253005b54828e0804243036fe083f0026b40001c080015b023028803c,
  0x2bf81401020808131001b50800c1896f800b20816cdf0000e48020028844014e0800c9100265881b008006fb103f3880a8080006b034ae880200800209080035b008229005a0801feb0085848070a18854004e0805e210003488002a04474006608031ff000ef8805808010af017538814c79228001f0848460018e080015b01cc4c801e026ba800a60800425935a84800e080768b000520801007d7c0006e084bf530000748006080008b08002e31082190048d92298000608004c7008254804008017b306f8f48024031fbc0006c22d28001a080070902257480340800c8902f91c806208008695a5cf8832a1d275c0054080a99300196c801c0cd86c008412c4440012a9b9a800a8080010108002f5099319012c3c2d00002a08b044000c0801cc900108c80140801b05000c04801e3a32d0001e081d60b000bec80100800773019cbc8044091e43900001c83e4080035b1aa8d4800408007db0412ec8006,
  0x80881b00f0cc82b808000671ddef4803e0393f8001608001c1134a9c800608007b5001fe08242080183b21e30c802e08001850fc000805a080037305682c81f2081a68000208001af08002a501e035007e142378000a3e6e4400aa130100009002b4e00028a01cd0001a08007ed0226b4800c07a324001208375590000a080660800191080068300d4fd0016080015b00fa08805601eadc012a059e680480086da8008408010730011a0801a080021d58838c80360801a8701c78080600ca340001808318010000d0803c02588800584ff128003c08035a1000c3080140b0f1800180811da1000628801c2da6200060107d6001042d26a80024a1e1b00076027054008420e2cc00540547740056084f495000068801808041f900102880524bb4b403cc1b2ba400a22fcd18008037cbf80058080016f078bb8804402fb600006,
  0x801f7500198c82d010b2c4032a080012501482080140804c5700a438801220b84c0042080534100fa308060081bb1d001130809a0800a1f40d1548050080061715740c803c08053ff00589c803a7f59f000920809dc30014848046043fe0001409c8277000008800a0849351000054802a08002e30a3a7080c6514d7c004a5f87b0001c0824cfb00061880c8080317f005258803a080015b43e24c801e08053f30004988092036bd4003604e358000a453c54004a0800f47204580801008a3600038080022d00fc50812612aed4041413b86c0150080927d0008a4809c0800b0300a98480040801025004d4c80742738a400180800f4305139480240c16fc0064025ca4000808020fb0012f4802e0805a5b020868803c060930000c08005172cc478808a080085105b08c81140800dc7075fcc8042080008b01e07880120810ba9000234800e0c539800ac08388450002a080500800049039c8080be,
  0x7836c001804040400a88990040098067ff4003c08009350026ec808808053fb00efac8258081057300312c8072080413b00090080020deb8c007e08000e308002830b3601001210c844000602e1b000d808005ab0118a08004045ac800080801c8103d5f8800a08074b1002cac80024ccff000581d01c0000c21cb58001408000fb26f300806c084a58b000148806408002f91f5d20807acc8f8c00f0039af4022e31715001b008034c9070610826a2d2e84004c08004090038948024154d1c00600828ccd0000b4802c23644c00886871bc0014584fbc008a0802287002e2880520852e2300003c808a08010c10048008074080222503bfa880a0c2f3b800cc2f25c0001e0800b510016748020082a28f00053c8018020764000408000fb0800151013b85005c0800277008fd4805a082aec30000a0802808013df18e7f0804e053fdc0158ca648c0058,
  0x7e504005408006d312e7b48012080035f140358800c0800cbb00aa708038282f80001c257b38016ea1613c017a080024b06edd880500800265024c5880e8080232f0097f8800e0228a40010021cfc0012080775f0007988008082a16f0001b883cc081ebc90013008082086348500005480d80800a39006b64809808010c900431c801c08003e50593dc8002245ae0000a081b7cd00012c80a40800815028c6480903d438c00ba08002f91585308030081c613000e3083ac0257280014080539f000d30800a089db3500009c80020803847001f78801e6e6984000a0a83a800241ec1200084080002f0a9c08801208001c1080028700a97500b4080016700a3d4c1b81c66640064025ecc01f808031c70028ec801e030858001402674000121de67c006628cc70007c08a68c70000188074080aee50030d0846003423000180e5f80004a08020ff02c1ac800c0804bbf0006748004,
  0x80018d080042d02ed61006c08109f7001f288048b79e68009a08063f5005e8c8120164a3c02d60802c0f000e288090081c8af0000a882cc1c2020019646d5bc00240860bab0000b4800e0823383000430809c90a588001c08006a10298e080ae01beac00380836721000044801801a8b4006608010f105af98801e0800f0b3bce1c804608034d3001bf0804e080163300a31480449298fc007276fcb80028080040f004608801a02425c0078081c433001d74801c08020b1004374802ad4ccb800360c5fdc00a8080133702f5ec80420829759000b88805608002330152bc815c08038dd000454828296da6004920807187000904801c08036590259ec804e0802c770134e8801213b36c00aa080067f004b7080c00800185015310800a509574002005bc94002a0355580018d9f1f8005a0b5b7c004208008c300a760802e08001eb22a7548012080011900f660800c08ce209000078805a,
  0x80118d19d9588008080090501274880a0081cc9d000e58800208000a7080010d0b8845001c0b5f4400500805f1100d5148046080370303aec080420e0dfc00120828fc1000918800208052c7000784808aa5698000580249f0003c080446f000618801e080219503cec4800c080006b07190480b008005770ce014800a06a650000208034af00193c802a080406100405881d20f16ec00b008001670139cc801e07581800100800377ac6458808408001d30ac9b0803008032a7000e10804808040f7007aa080620801cb501339480dc08509230001a486841c4ba401d002d47c001e08000c1080017f01da810012a413ac003c08000670800239114d2500ea08000a37d5670800658e29c000a082244b0002d0800e3a7704004e0800a7f8f36c8803c0800a6100a24080700825573000060800e080119b0064948048080170f09aa24801c102c6c000c0800265008a0c800e0803f41027f288004030e40003e59b4740040c7e4140092,
  0x8002a106e2cc8090080521500292480340800c5b47532c801e1e5c70004a08000b508000e91a79f500280800a93001bfc803e0800139014410805e080259300aca480060800595251598801e07af1c013e122df0005c1ee0380072067564005408f56b7000034807e275750002408008dd005438803a4b97bc003808425e10002fc805e2c3928003e09fc763000014803a041928049808005fb01a8f881da8cec74003e2a1a980070b4ffa8005a152364001208000e908001f305d2a1000c08012af26b6988050080181d1b44f8803c0877e9f0000d08060685cf0001802a2800012081ad5900049c800a0805f5d0048a8800e08032c900874480604aa3bc009008003d115b6548022080037301129880ae290a9c0020080298f036b8480180801de10275cc801e0801e6d0173008060080220305eac0805aabccf4002405425400701067dc015203a84007aa32974c003a,
  0xa2cf300006100004f080009704c6bd006c080eb5b000ad48068080034701a954803408003d702039480a81862c400080814e430001cc800408001cf0710f4801a080be210007588004025f5000aa080b68300664c815a0209b8000248f73c008a08003a9284a10810614c94c016e08027e304ab388342081890100041480082d8ad400ac2e221c003e08021f1074840803008000e308000f1032121003c03b5e80030029c9800361babec0012021a580082130aac000c0817e4300045c800e0800a3995e04080ea080dac9000554800611d7a000700800c0b51540080620804021000b9c80060417b00030109fd0009408001b7025b4880c808014a100287880a0080006d067458808608002bd028f7c803a080058f0073f881c81fe978069649653c001a3018580036083dbf700025c8006686a50000a0800053080043f0d8415004a08035b702ec18806401c0800032080095924ef5c8054,
  0x80004308001af2101e101943ec2d800b4100013702b15080ea0215bc00162103300062081430b0007548066325900000a0800713071acc80540800b8903a62c800c03422400120803be30568f8802a08001370847ec80541a6424002680dc4002a417e8a80182086a7f900016480240914835000014805e0c7950001e0800373579804819408016390e8084802a08003e501b23880340516f0001e18f93c00300801e6d155bbc805a08005ad1f680083f0080035b1aeb608086081f4930010dc8006db07280006080a079005e34803a08164800480404880038051c9800780b1f08000408002bd00b01080320800c0b02188c80280803b5f0003cc8038080283f001f7c8058080025f009e7c81280cd694025608029a704584081f202097c000e08013df12544080220800bf5002f64805408000251bd1c480083da84c01b60803661000ec881440b2ff000104039b00060,
  0x8013d9010e2080309e480000a201d444003a9ec4d802660800e590f9854800408038c90125dc80c808acabd00002c8036027d28000c08015830032e080040801aff02aa6880840801f9d007710805408222a7000108833c01eed002ae0801aa70022ac800a2163c0000e12d31c0030039f1c009a08974e9000090801a61bf5c0090082247100046c80ee0800709112e60811654effc001216e190000c08004cd3a860880a008003d1007b4880301210c8008c9bc240000abd5a0c003e08aafb300005080cc9fc93800040802f810012308042039e340044080058f014b64802e080011508002c503a4890042080025f02946c8092080060d07d78080fa080007f08001b7053c6500c001b0fc00302e96a4000e08013450cfdd084540800665002dd880d4080105108d940806a4bf99c001e0800191012ed0800203160c000c080cf4d0048dc80363930b80022081e1f100026480a2,
  0x800511523c48806c0815aeb00055080f008005f3059650870808cc8000224ddf6c003c07dc04006208008dd592c0080108932e0000c0813ddd000e88802c08d4100018048140000c0804513000a7880940801afb198600800608019ab00afbc80080fa2ec005808fb49d00003c804e083598d0000488038080431f02eac8804c08006f10636f0802608282b300009480340417e4000c080017b08003e500c7d5009c4ae134001808000670e85248024080011508001df04467d00fc0bb6d400d208071c901b73880e40800be90814b081a41b10c800f601b7440294080232700072c81f22813d0008a1997f4004403922c005a04c2a000600801a6b0111e0801004d940002c081d923000148805408001b10221c08084160508003c080004308004e10422c100520cbb14001a0807217002fd88016bf1f6c00082d38e40084080305900edbc802a08050d500c590802a9de1cc004e,
  0x35dfdc00120895d05000028809a20c43c002c0243ac00160801feb0568b0800e08141410009bc8004080103d000ef4807ecb95b001b8042da001c613674c000c2d6b1c000208029830177088048020cf80018678a2800c408094c3000bd080126ae45c00080804043028c948022098b08001a080005308000611c5c150004042dbc002608000a70800653018111001e1cd014002a5d22a0003608017c9000cf4800c080011b080025709057502d4080002509c6b4823a08007eb0939c0813a0815ddb001214800c027e84001608002a524d2a88050172858005808030cb0007f88008080017f084ec8801608004cd04cdc481b8080fb7d00044c8048453944003c093c9ed00002c80460643c800021d7b0c00280800b1501c89c807e76897800960a42a400e601e5f00040080024b3ea8108006080065303bcf4804a0d9ed0001c0800293012978807e96c4d4004a,
  0xc726fc0012083871d00054080124e0a5c000c0f1e84000806abbc00a2080a5e3000a90802408728110000e881260c15a4001c12bcf400200837c40060277d6c005208005170792c0812c9ae9a8000208001b7080052700974d00249bfabc000a1fb1f800500708680082084e86f0000e480562aad18036a63f4ec02f430bd540026062230003a96a44c001e146b8000140800463470d88803c08003d1709220801c0803119000738801e08164ad000234807808004fd1960748104080417700179c804603e0b8000208007bb0a2a1c80160804e0b029238801430c110000c08034970004588022028914020a072060000201a8fc0064081354d00041480845b167c001e040cb00012037e3c006208036af00f4d880281b988801a608a52dd00005c8424080e07100045c81500446dc00140800fa1054b548018,
  0x217000004080ed11003f78803005074800320809d270088e4802e0801ec700328880060e646c00960800455020460800e03941c0024ae94cc001060aa04002a0292f800141f31e0004c08012cd0b66288006019a1c009608000c101f9b0801a08ed563000064803426088c00204e829c001001da9c0002082fa3100007080f0664eb002a40800b6f0232c880e6084000900005c800c09e89db000014802a08098fb0002f0801c88795800187f27380030506f580024081da23000420814a100000b0800049944bbd0164080a4cb009d4c800601a108003c0801d41002080805214787c011a1cbd98004e08009f700d3748012080026508239880c808004a300a028803a18d1dc005c080d171001e1480180800a2101175c80302b48c40226049650008c8af83800d021be9801e817fd3803222ad62c00080801ad51882f48088,
  0x588000080306b0000ac0e6ad801161abf6c017e9e9e8000966c58bc002a03db0000680803cf704f4b0802a0800313071cb4802a0800679038458803408262630000608026081ed13001934801c0d32fc004a039ba8001e08037f301e19c805a080004903cba880825c273400ae0800515006cd8802a08000890b672481340800f4d3ceaa4863c080326b06b914806008001f7007e2c806c08005990033bc800408004c10054b4808408003f108007c9005a6d0014031684001c080101f02652c80aa080160f024ea8807601fcd40008082c7d90000748046080064d188220801e08637cd0001148020d1e124002a171a30000a021594002a08007cf242ad8812205e84c00880803b23017ebc8090080016708001cd0380ad004a0800ce57a132080844ac018003a19560c00ec03746c001c0dfaf40060080064106d3d48068071f3c000c08071cb00040c82da08a76a500004883bc,
  0x80021d02ffa080421a0d2400301d7ec4004a06002802ec0800301014af0814c080b0cb0002188024062c900112083e4d70000fc8012080022d00a488808404572000784a0a90000c0bbfc8000e1ba2d4001008040b1001aac803008000a30800493015c9d000808005cb0042a4802208005570d930880242daaa00050080001f08004070cc88103780cea7000dc08002653c118880b60800709007fe480b8081e7af000084801e22974000e6089198b00004480ae1fc0780174139b1000a8080c7d5000220804c077dd800b0aa9998001c080281b093db080540862e5100004880080800139080016f0675e9000408015d7029fd080065611d400480800de7004aac80800d2064008a2f0a4000280800239006ed080360347ac006208036f701784083ba211234004608845a50000c0800e080077302d3648016080e02d0027d88086080009502564c804001a6c4000c0800dcd074694802a,
  0x81cb73000c10801609d83c001208001f7166320804a0805cf902638480c60802543001540805804b5d000de3726fc0036080f02b000648801808011fb003eb88150080011b4ba5d88006080017b7f272c80780806e170003fc803008007b5057b1c801a080257300e848806a82fadc000208008293f899080ca0800bcf25422c8032af3bf8018a0800335013aac80140c31bbb000004808240f8d80014086c50004008002650196508048bf724000d8080010714cdf0833c050fe800901c951801680801b47008838800c080332f000ed08014080142f0021f8806c08006551e739080be3920dc00c838dddc00ca46f350003c0803001000498801e105114001a1bcad80030508358002a08ce1550000148030abf1f4003c08012292f620c80bad200f8003c1784b0023802412000d40842ad30000b880060296bc011a08027a70bbdd880700800083032148803c,
  0x1aa6640096045aa00024100001308000495048a900a0080535d0036d88170080f9410019d8802a04d77400301444f4005e08015f70023e88032080fe9500013c80ac080946d001dac803c9656c400300808e73006714806601a808011c0361d0000613e89c005e0a7ec8001a0800dbd002d2c824c0807b370051ec8366116d10004824a9c0005e08eae1d000054804a168590000c183478000a08ba7670000248054080006d03ff2480384825dc0028080082100fcb4800608002d7826950800c045468005a23061c0050a1aecc0016ba145800060e75f40018097ded500000c808ac0679800d408e2dd7000040805a080269f000a4c805e1fa370012c08012fd00235880a40fe870001604f76400060804c67000bb8800e0246d4000a73bc78001433cee005940800101077018800c03fc20000408016d303e1188014,
  0x80006d09ed94800a3cd440001e0802a8b0367d4802c55c91c0048089c0bf0000dc801611f130003001f1d00032080023b0184fc8030090d040124b3abdc011a69dbf00026060c34000a08000fb055410801e080230b057594808c08357c00160cb1f000260998dab000014801229948000280399f00002042cac00a0080017507128c801455f67c00a208005fb005a80805808253c70002d0801e0800151080089b00f4ed045008ff931000024801a081e87d0008c0800a43e48c004802fd2400140800a9304a6ec800608000df080016101613900ac6920d000440801345005d88804002e84802642f2a4000180808e7900ab308032100002fbba80c8090080666100130480960800a7b01042080120e7af4001608004492696108008da5480001206355c0042086c2c50000e8809cd4e360003608662ff00007c803a48c84000560800a2103d5bc8024,
  0x2c2f54005e080570b032f40804a081b82f00013c8018080f4450049dc802404378c007808186b30000c4801e08014b1008258801804980800300800bfb00fde8802a080250104c7ec81b008020ef00353c801c034bcc004e0801d7b17b0b0800e080046302baa4813c14ac6c002a2d4d28006201a194003a082746f000090800e019a74002e0802065010758806607f0bc006e080125300109082940800e4b06ecf881c0019e1800720800e8700126c804e3a8018003008011f500f6a88138080014b9d67288062109c7c000608966f5000058803008450370003f880068b52ec002233f408000208006b900af9480b4025fb4007c032e1400f008077a700d65c8234081052f0012e48014080065324c2248006084224b00006880181a2c18003c218f5000ee0801f1b00567c80360800493da1cd881ee031694028e13ed7000ac080059f6a7ce8810a390b0c0018,
  0x9414ec0048080011901dc54806608027b300e6b08030bba53000640802329000d98803008012c10053b8801e08007bb00825c815e080f1ed0069b081cc08000c501324880069b9f1c044608562b50001608024358858004215d2f4001650017800380800d8b0038788022080038b08007b5006445000849f084001c0800bcb0028ec800208ea68b0000288040055a580018075e58006e08039dd008404811808a213100005481ee3cfd9000280804339049e008056080027707de6480360824965000098804e08bfb01000014806601f480000a08001f71fc44c805cc4fbdc00b2080925700ce108002093d9400820806fa3001b4880060827d97000294811c0e8dec001e08025e1039a188178082204b001428814c0e9540001008006850066608074bd9ce80508080005302fc2880780809aff00019880062ca864002401da54001e7b1b18002c858eb0001808132e90001a08012,
  0x5c110004805164001c808016af02b07080b21f047c002a28507801fe0800c2f188f1c8230111dcc02a605a71000be0800185080021d0385ed002408002410800593008bd500080800481b80f84803c4bfcdc004c08009f507a1e4800608001bb00dfe08018080241700219080020c16c40028045e3400ae0809e2d006a8080684d48f00142080187d01c14c8030080709101614c800e080bfe10002b080640800029080030512a8790038b39ca800481abaa800666ffa1c002a084510900008880040805a110063c0804abfa2ec005a0814da300044882dc080195b06f7408300080005912094081ea080051103defc803811cfd4001602c3d00054496578001a08000a708004fd041d35005e833f580072076074002c8c76ec0060082335f0000d48048080a9eb0003ac8016100001f1f1400801e081350700078c802a080146b022b308012080b8eb00018c805608011830054a08016080006b3528fc8044,
  0x2591000283dbea0009e544d8c003403d5fc00300804c7902085c81200800d8700d2b4814a9cde48015c8ef110007ac09d4c010c0800dd53b2c8c80200823add000d34800c0efc1400f603734001ba080c211008afc800e0474b0006408079ab00082881be080148d01f39c80a20cc7480006111e0c00dc0800d010014048056034358000a05e194001e0800529032e6880540c7d40002008001c900be00805e02cd9c00264354e80042170a140028049f140072080038f0117c081a426506801e008c300700001881c2080bbcf00282c801a166a8000060805e490141bc805802b7ac006c61344c004a080025708007570097a9004008002e70098e88110080041908004bd004c19001c263880001a0516640046a6e840007e0a96140002a10440002a3288d40012085843b0000f8801208486dd0002bc802a,
  0x7ba29c007449d4bc000a3000003506b0080380800bf500643080128f3e8400a209ef7ed00000880fa08000ef08004a30151ed00cc04eb1c019e086d61b00006082940809feb0050b8800c1670a0001408003b901fda88022ac440c001e080266f002ec8800208006a10290cc80760816475000558801a1d1ca4004c08072950005dc80fe080ceb70059c08330080006708000c131eca1003c020828003002886800a0047988003809c19e9000008804008007370072a8800c4d5bc000140800b4779ae78807c100002b2d1b60815229cb3c02dc4c3edc012625d9980022b6c7240024034a7c00960806e9f0159c08018082ff23000330803eb23e4c001c08023590027fc807e08f7c030000608032223214011e096840001a08000ad0a742c803c0800281020b34801803368c001e0801091038b78804008069b5004d88805408000c7189f00809c0800679308cb88048150b5800a4,
  0x5fc08000a08029a1025a1c80441d560c0048c4edac002208089230008b8801a0801229005f14806c08039bf00628c832e05fca00002135ab406180803029000c14804c08007bb003174801e0750a800500802441019e88803a2607540002115300000a0800f7f00ede4800c0c51e400bc6ca5ac001e01aea0000a08001af033cfc800c0f04a400022436700054081ac0f0004e8802e1b8d9c002402538c000207c760003c0aac57d000008804e08024170a927c804808f7440016080035f04c650803007515000023b804c005e0813b790003f08048080018d0ad520802628d1ac002462180c01d2080254b000f7880e002aa18009c081e583000410824c918538014a4c50dc002e9ac9f80014080003b08000d309adc100100801fe70023a080aa63e87c0022080772d001bd8803c0b2f500024080055d0405d88066,
  0x28368001e08d9d4d000024801e05d5a00054180000793d7e8809e08006852ee76c803679c690034c0805f7b00031880140803cdd012230802e08022910028bc80240802501003714806876ca6c002e080000dcdaa00802a044f04000c08012730224dc802c081089d0019e4803c0528940054081ac290000a4801208006fd006388803066a6d8002a08cc101000064800c0839ee70001248016080081500b1008008080a05b001610806a080beb50075cc801e97b360002a0801aab00099c80c80388c4003408047e100132c85840804a1d00c41c80600800a85083234801c08004631d043c8032095f091000010800c10b328010c084c1b900030082d008040b70577e080c80801a8704ba108034197d780002080a5a300326c80060bd6b80052083898d00012c80320801fd31599b08028100000b1fe000800e088256100005c800a55d670003801d560000a08a592300003c804a2c79f8002208095ad000bdc803e,
  0x34ec400103d38e40012080337f060ab0801e0c7044003808001a304b404800a0b4750005476be88001e08003fb1c08b48056451cc0000608000b301d2f4802a0806629004c6081420813559003414817c08007ed36a8ac8118081479100039c801e0803edb025bd8800e58bd3c001608001078f34f0801e06246c000c082c4fb0003e4806c14913c008608001192da798804c08000f1019aa0800eb142f400061fffb80012235e04028c080aea700300c82c602f7b0006c0800e57008978801608014d50651e4801e08086c300285080082493a00034080033b00aa28802aa2f69c0020044e4c004230aa20003a2b641c0036080abc500024080f208056390007b4834e0801a210175c08052080af99000c3c803208168bb000308807008000b308006a301ebe9002c05540000461090740054325a1c00740816e2b001fc48004080015d06ff3c800c023ff40036,
  0x80249b00285c8062080080f1142c0806408000c10166988050714b48005208001c9044364804804ce0c001e80269800b40805d5b008400807212fbdc0068719af400343b7d14001a080be93000230807208035e70006948064080422f00d74c80620801ca5001fc080a837177004b0054a10008a0803703007e74800402b92c002acb2860003204232c003a080106904f0f8806e080033704bafc801c0801cb712a50c8090080118106f564814008068b10043fc80fa0804f2500036080080a65d0004c08268610002e88024877ef000180d6980008c08066cd000d5880041303e001a66276dc004008006c50cfc3c805408002cf005454800664f920000e0802ff500140c801c080027701d2a4803e687a3000300800fef5947f082440824b8d0000788014080038f075d00807c024f480054663de0025a5e2f2c00de0dab30010e08033d300928c80c0,
  0x807ed3001920801804d55002ea2563b401b608e1b87000010801628e0cc004eaaf1a8002a080074f00552c8006080085d01ebb880f00801bd9001518804a0a0f0c003c08399af00040c818c2f2fc4000a080009d019d70805a08016070a8b4c8110080083f0cae1c80be0800841015660805c100001108000c74822a9016e080051b00ad0c801e080064d01ad10801c202398003212736c0004081b6790007ec809e06fc7000a0080031343c65080360801b7300ae848014118bd4000401fc2c002a0800269086c4080cc0c8b080194080541100a58080660803bb90372bc805e1b18d8001208043330082d480420800295012bd0800c080018d51907880c8080036d09d91880280800d8500c64881160854d4015a08033f1000b5880ce08002f51e7fe4803608005110265d080b408041770324b88222084eb2d0001f480640803b7b00ac44803e08043af050a80804c080594b005058802c08005e7003bf0803a53316c000c,
  0x8042070213b48186080061100b7d8860008001330136c8800c0273000008080202d039350807808000a7060e0080220812f71000aa480380c04cc000c7133d4006010394c005e080059f1119188014025f100012080034705c1348022047b38000e0800ce5398e54801e0801b37023bd0800a08078e50077f4821ec2b780001608002efdb44ac8026095db5b00002880c614b024000c689c8c013608284d700007880a2080e1f7000e64818808568400a008013431a31fc80087498940066042fc802b2090915300001c815c0d50140016999b400024080139f001d88805443ae500012231684000608002e708007e1006f61000e0b8c6400100806869004644806803c94400600429bc02a408006070039fc811608003fb08004bd005361006ac1b7ec0006080002f1e600080085d1bd0001e0833e6b0007c4801208059f5000d7080162ea544005c08da0650000348046,
  0x8017cb00cd8483520e7258000817a4d80010337ba8005c08073210002308034ce28d8003c517b90000c4f4ce8003c193140000886437000b20800af30c61ec80203f1144003c0314b40006088cb8000c080249b068ab080940806b5f000af880fc08050350002d0806608345190001bc81c4080011b080036d01c45d00542deffc00c4080e6f300249c800e08006853d933080180f6280001e0d13140168035d1c01020d417001c60805c7500051c81461ede08001608000252bd334c14a08010a5000f48808408004e1005e5080e019f490000604d00c001208005770330a080340b8ff8004a0834fab00004c8022510de0000c42238800240800b1b4ab50080440bd4a800901feb480006311fa4002e0801367000c90809008000173065d080ec08010a300bf38815a080018d0800295068485003c08021b30ce07c8032098af80022,
  0x2f9c3c0052080035534b5d0802cc7236800700810097000528808044e6b8000a04b48c00420818041001e60804a0800e3b00edac80e20800cb3038d788026080a5770003ec8058080091d6526ec803204bd48005808046010159d8800c04b960001e44d5f4002a080004f27ba90803810c220001e08005172d0314805e0801945000d388002080079d009d9c801212a24000b208011c30049d480440801c3d0073ac805208004a3040bf0811cacb1280060080010f0f318880f029dda804508a5a5800d805c69801060801f51000984810e08040910011a081340801d4b0140c880300e1568003c080243d0009a0800a0800a750019d480240bfa24000e08005cf0331288010080217d05fbf8803c080125300141080240413e80032319e1c005808030e500315c807e08080f5008c58803808001e701533880be080028303f00c824e0800fa31780908054080d6c70002388324080017b0686c08042,
  0x99e0400062c332800f8089e8a500009880243deef00030d67890001208052c9001dec803c080153d004c7c80289b652c001e083138b000078817406bca0001a3c63dc008408001a309374c803a9c933000cc2731680462026f04001208000f108001370181b1002008030fd000970805e65535c00ec1a4a7c00b8021d4400380d993c00d8a54c54005a1e183800f0080395b001e2880be08118610004ec808c1288240004080a6e7000da4800e219a00001608048e50017348014266204009a0538f800360807fcd00087c803c827b14002a080006b02184080260804111025c0480deaae71800301f8a5800ba0414ac00820800397352fe0809c08008e1001e7880e00800dab04263880f60728bc023882319400b00801b2501bdfc81c00805c0501466481ec08007f700aaf480060eb8480008ce1ea80072,
  0x80d96d000e508064026388003208017c90055ac8028020604036c14ae7c001e4443c0050402a4c800623e7a2400900979f4001808192290001ac808809402c0008081f1590001b480160800223080418804a0267f4007008cf6400620a81a000461462bc0018083815500044480140ef8ac00120802a01001388803c01d42000dc08378ad00016880022285fc003c0403dc00a20802c9f0bb11880a0030d380044030d60004263208400f00c79ddf000004801008020b9002664805407c0d400020804327000370807809844001060800a9f0355bc80b008004690283e480d60801aad00bf588060083e8bd00004881c40c6f2000be2f74d4021208047bf00bcc0820a0835df700016480160867da100018080240800595014e3880080811eab000838804c080040f0e35b081ac4aa578000c0800d3f0026e0801c0bb308002a,
  0x96b5ac001607d028000e0c92b7d00000480180805e85000f04802202a8b8006e1a20cc0076091b90000e02008c009a080076dd1886080180a3350001a0800dd300289c80060801f7b007390802e080268f0026ac80de080229f002ec880260262dc000a080abdd0020588008080788b00b1c88028080118300c3a8807a080af8b000b2c8066080aba7000298804e082d673000154804e092c473000020827c1ed19802ce08001df00a65c80c6080000508000492d000101761a0ccc021c224c0c0030080008301e2cc801c08002d71d01b4803657c8b8000807331800100df48800420f5a0c0012382500001a3fade400165ba9a0004415c71800180868e0d00005880160800049080007108961d008a080621d002748800c3a8210002c0801e49008918805a082ffc0084d0a624008202fc88008aa636740006080245f004c988036127af4000e,
  0x81ff390012908012080040f03fa44803008000590fe1b4803e02e930005a081337900089c800a08014750044888038080044303b278800c25af80004e08010fd0fc424800608002090284c8802205960400320800e1d00a93080340372a80048080013d02b7b8800c06636000561074bc000c0a87c4003cd55b6c00060809d55004e38802408008532057f0800a08056170002f480620804cf1003f38802808011a700e83880b4080f0d9000600840e080021d00bb4481c4080027701799c8204b4c7f4003403c83400480801e2f0193748002081b22d0006c8801c0800a99002ca080ba09d9d4003e08002e7295310804870f5a000840c3ea8005e08001c128749c80368e1970004e02f5bc002a08027170022808062080a3ff00062c8016080010107c9b080e4029928000820cf7800a2472bec00fc40003c043003633c02a60802065140f70800c080024100e1a880c2,
  0x2f95e0008c0f5cf80138bf02b800b408000c1cdf7508028080014b010f2080080806485000910802808008cb1c0d40804808d4ff5000030803e6ee03400060801feb063cb8801c08003cb1f0b90806630f71401220800d2100bae0807006d20000c602fc4c003210cbb0000c1e8ca800943e0850000808003b301b8c080480801181000f5080180802ed30326008024085f911000028804008003f56b47388236080300d009a4c807c080047f080082100321d05ea16780000460de81c000c0ec784000c05589c001403dc9c007008003ad00a77c802408000c70484a48026075a48002a08015371527dc808431346c000c08019490390148030079c64008208b71d5000030804e0802c410024cc80080805a5b0110a4808201bde0000c9d4ec800184e3e88009e01d66c00880955d4021e5fb4f004d80ff1e00122080049306a5a481c6,
  0x8002e709aa80800c0665a80058082e2f1000a9880181ff75800620811339000514830405478c001433acdc000c02828c0022080138b00613880688cf728010653ab9400560d3c70001e0804903001e648018145f8400246d3454001808064a30015bc801808188270007ac80d668bb3000ec08012292c3b288144036d70026a026764001e0805827000c808004080004f08001cd032359006c080bd8f003d20804244facc001e08ece0007aa286cc00040800053074b148018080260f0062c4800c080b6b100021c800e0801ec1000980804002790001b008002dd08eda080de0800a8101362c8104b158ac01500800133080042d03406501ce08000899557e080ee01d7240006257418006c08040a300eb2080840844221000108802402ad500008080008b03a180806a084d509000054806e080290500a2708024105068005e19c71c0060096a140096,
  0x80275f0005e88080080230900b3d8803c08173f3000140801617b014003e0802d650037b880600802159116138805411b730000a083bc7d00005480680827037000fec80460228c00408080023b011df081d60800443047af480e43c464c01fe08003a900704080d8bb3f3000280800053080022304d341007408010910574b8803692920c00220434280036080100f00105c801a0875785000038802a0827b6f00008c800442d28400260319a0000a38619c004e081854d0000f080180801d95000a80801408277f7000088807e053df4000c5445c4004825940c005e08001eb03f1988390080ae8f00b65880f008001f700e9e8819292376c038a08021e9000e40800210000670426948018087bec900002c805801e00c006e251500001e075a040012080063d0bda6080160803b81023d6c80320a2b30001c1959d80018dada9800560513c40078080010700edbc80c6,
  0x2d3c0004e080980500045c80d208633e50001808002099055300001480160801ef7022590800608004090377f4804a08019ed1a6750808206d79400e6080028d07e0a080ee080023907a454800c080058f02a234802402f7e400141fb31c02d003ea640048050dac000a0800971046c08801e371a54006c08055630219fc8002080017506e320805808010b13dad30800c0853e07000078804e17e4ac000e08035c30007a080ac0ae5b8001408004092061a080603525a00034084ab5b0000a880800745b8000a237a44052a4b6250000c04548800b808fdbaf000018803608016b5063d8c815c024cfc0192080010f08001f30bdb41009c08001df2e8d3880380803571012448802e080d40500030c800cb69124008c0801a030404e4800c07f76c006008001510443cc80301be8cc0054226b34002e12a7d00006088f8d5000024801a323750001e039db4008e,
  0x80998500212c805408047cb0006dc81320801aa70287388060080f23b00017880100236b8002a0806fe9001a1c80260801709021b388064080040909c9f08108080006b080008b06e161012826b010003a0801bd7008364806e0800c25025700806a0800d01004fd48126037020001808122270025b0801401dfc804a403fd4000d6080038b12509480500800d2d02d89c800a080028719f7a080300af680001208120950044ac800822138c005e08032cb001410801a080035f00eecc802a06b5a8001808086d10030c88012119764003a080044367f5c0803c0803d03021a988008317678000a081359b0008dc8048081ed190000b482420802f2900227080b401a1e802828a495402705b604c010c08002b320cfdc800c04d1240032b0e250001c2e8d98003236467c000c1c9d84001e03e2c00004209cb8007808000f1044a18801e080406d00423c80600800ffb22a3348006,
  0x8016f90075b4800c080062b08007cf003fe5000808068c5000404802a081330f0001f080420800e21012d54800408002a50399fc801425760c004c0abcfc0080080543500034480520800e570c13e081860800c2502187c824c0800ef909a32c80020800cbb002918800c712a600070080f2ef0054008018638e50002c0800fd90132f8802a081f04b000194802802055c006209467000a819064000a808e9a17000010831008018d7004b30804e0821617000bf480620800b99031bb08048080006b1278208070080006718be8080120800be1550e24805008001eb118f3c8040080146f08df9c809c2f5314048c080006d08000d30553ed005020ed6c003608017a50072e080100800151123b40802c08036f7000928800408013490019e0801408074ab000368807e4ab324000c4ebca400400809cf1001134802692c528000c0800f4f008e40804e7614ec0006082462300047880060803401000734809608d7a0002208012df026acc808c,
  0x68970c005a08005fb00a65080065e5354002c08002515c5234801608001f30104a0808a0261e400fe0854ca100013081540801ec7010ae880020800c2f05a284800a0801f3901029080f002103000440893e8d000038801208005bf00bbe4804805975c0016c41928006c01b2d00024088e62d0000d880067bca5c0024080145900cd8c806c080044fb5e87c801e08042d3002640807a0800a1f309ea4803a080008b080010d1cb16900ae4fd85c04860b31f000c8086d5490000a0801c08010fd06589880062e73ac009e110aa0001e088401900002c8024bd9ae400780800463a962a4802a08005ab005e88808a08b714500007483180b25ac00580803fe900570c801a080675100deb0800a7e5afc005a081d0bd000948800e0800d81134d1c801002160c003823d14c00340800329004734807e3c8aa8002a9705540098080e129000224831c0801499000ffc82d0080c013000b948018,
  0x48bcc80040080022300adb8804a0800dbd00dbd4806a039540003001f3200042025074003209032800420804751005804801e081b515000098804c08001330c62a0803e0805e390009d480f0842a940028081136b00348c800602a0d8002a3debf4001201ed50003c0805a77000e28800e0800f4d33d01c806a080944f0041888014027ee000ca102bc400865d254003e408087b300bc4882d001a888001802a6c8001208004d500e764800a080004712987080b614fd44007c1d0994000e08001a301dcb080101066b0003608002ef0800397005acd001408af8c0088080078d03aeb480060801565000ae080140810079003398801c08001c1013bc0803c6940c8008a082a3fd0001a4801e080006b080017b37e49900020481dc001e028ee800340803cb5022a70800808002650749c0803c05b5e8001c98cf10007a02b5f400780801505017a7480c4,
  0x800b3fbbc880804678e31c001e0800acf5abb08800c52a2e0003e2c9b7c002e0800bf50083b8803c58d3100036080242908a66c8030080015100c9b4808408018b3187e9c8008c539d40016080f2ff005ac080780a02f0007e08073bd0017ac802a0800115080013d035401002408000f1097e18800e25ef4c0042ab09b80022080029313df6481200802717005514806808000d3080038f023bc5004e2140d800303a6808003a080009d153cfc80c0080191b237c24808a0835f950000c08150080348b009ea08044081183d0004a880640800d1f022ef0806001e510001808581cb000120803e19f91c050808b1ad3000024824208a61ef0000508012080aa6b0004848036244fc0000c2d5ab800d0080708d000f1880120282e4000208011ef0015a08094080002b08001a51a5d89002a08013df05cf6480300800d8500873c8012080037113faa080b0080051b05ea0080780802a55010af0809403259801b809f4ed900000880a8,
  0x80232900b40c80120f53e800300800cbb0163688006080074f024aec800e027e800016038cac0012080017500ca508056d2239c00c408554ef00003c800208d9f8001608016190b3ff480542000007244d94801e0f11e800860800d2b51fcc480be08037f300156080c005bb60006208006a105129c831603675002f40801381036dc881b0150e28003208002a5014b048012080011b5a59e08004025908001a0816997000184800c242c14001208011fb001a988028449178000e0b88fd5000004805208171f500013880722546ac002c0800bfb0073ac80d80da62c009c08015c50095bc8058080148d015aec81821631c0002408000970280a88040080011508b698807208069c500d17c8050ca5e8400a20a0d0f1000010804e0800aa955b5d483000801b4f0053d4802208002e30cbfd084880e5b40000a219a8c001e0873637000150801a1bbd7c001c08187c90002048002,
  0x23a5e800740801acf000890807e080159118233c80c4080172705c01c8008080344500f39480420539d8016e08005d5007c9c80b80801af3000f6c84a61db900002208218ed000084802a08004fd7fb4f88014082245d000140801c08434ff0003d88006019cec000e083f5b300016080245d2198000608003a908332480b8080097106824480420c3258013e03c2f4011c0800c110061b482262ea7a800840801b9d04929080061796ac003208000671ed2a080485e345000300803d9d0004108030106d90006a15a7c40036554d90001a080013902f84c806a7f825802de876d04027408060ad00039c80201950f4001e0810a4b0004a8800408040db00a0e080180800f4f0b4210805c0801f1b0086f8802ebacf0c00500805b8700664480e4913a3c0018086794f00016c801083cea4019a0ffa10018c028b580024082b6e5000410803a0804f2500f9fc8018,
  0xaff214009a08000df03f090800e08039dd01f894803c08211f7000164803c08011630020fc80125000002d3f27ac064080166f007d28801e04d5bc01b815278c05320ac87800140804bcb03d90080a802a6500024848108003008a1a8003408000e908004810166e1000808371530001f0806c023668011a1aa944008808005110a1d3c80360801e71004fc88020195c8800120f709c006c0801aa700116c8070080092b004cd4801208002770407b8c02a08004b10625748030085db7d00012c8036041238001803eb38003606360c00b4aa04fc022e08115090009d88090080083f856e1883ba080050b029d84800c071cdc006e0800329c740c0801c0815d630009a880200800b99192968800408004c102f4c080384a85d0004e08052e500106c8042080008b08004b1037511001c080004f0ce9888014029ff0001206c5d4003c0b066c003601ffe8003cd94290001c,
  0xc3c2e0002808109670001b08020082060b00043080580ea960007a080e915001c3c80220808f2d00040880ae080048b4e252c804e0803103000c3080a20f34d4004408005990463ac840e213868020e08008c3015984801a7e1eb800362adcdc003a080294701e1f8807e4a7c6c00860801e490055d081cc080417702b7e8800c3d61a00054b63ce8003803a838000a08006490422f480120800b9b122f108060080047f02a150805606e4ac001e0802ee705c34880060aa5b4005e2dc9600042043b0c001208304af0001088032dbd03c0066078fc801f89d68f805260cffb4007a0809de70001a8806c0888db10000408006082684003408004a34df97c80c6080080f354fc080ea0930a7b00000c80920313180040952a280002084f681000284801e5efbb8000a3bdb9400080802ed30008b4806a19e5700042d518b40014,
  0x356f24008e0800a810095a08080080a5df005e6080940800cfb0012788020024068005a0a107990000148058080012500e82c823a0800cb325542083cc12a4580084080042d362640800c0800dc7005b08802408181670001e0804ab36284002e08000b5080035b045ab100189a134000422909dc005008054370193fc803008002772edffc80480406dc0034080047f0098f48008144164001808018ad00721480061828d8005201f86c001429047400660800925001b208036035d64000603b198005e080285b000d74802c08057b500029c801e08118a90000e88046080a673002acc800805afdc0102080ef6b0010a880b408024b50bb930820a08002ef00913c80120481d800be1d0c3401f40809d3100190c813228ce50016eaeeaac014810484400200800acf1f41f4803a0801dc50254d0800c0844d4700007880084b8fa800224477ec0024080014b0a7fc4800e,
  0x8012b5048354800e092008005a08036af003adc8018080158f205f9c80100e463c01945100dc063c01d64400407567d400f8080006d65cfd4819e0802221003b48801c030a5000504d89f0001c7ac268003c0800043d6902080122e43dc0018081a0e700063c80020800709007e08804270fea4000408001cf08005cb008ab500080c9a065000004800a0804ea10009788012080063d21dc5c8012080032b532770800c080147104c608812008d80f1000048803e072704001c0803f5900045c800206f040000406bf880072080bdef000bc4809201f370029e051f0c04200800a6706defc804ec3fd080014a27b1000460801c99000da480188c8224015208005cb0059b08012085ac4300019c805a034748003402ab700026080234506ced480ba3035f000240800d2d02d75880ee080421f000444800c080006d08000c1588b9500120806fd70012f0804a08011833884cc8030,
  0x80123700245c82f408127d30001cc86e40807133000e44804c2980ec003008169c00180aab5c000c0806db700081c803626f28000020802f29002a94800a08000bf1898b8800e0802861000efc802e065310001408008293ab1788022080224f000b94801e08176d70009a8803608008cb004b9c8002090dc7b000028803408025cf000930807408017e1048fb8801e0904c400be1c41300054080079f0506e8800605e6740060cbe494006803f8b400060473800832080075102109c8030080057701046480540802c9f06c12c8078080006708000e52cf06500120ac200000808000a78f9170800c22ef5800300775d8001c04b0c0003c080091d0342a8803c08047290015f0801e08008e107fbcc810a0df6000006080e3fb00602c8016077568002408001bb02c2808038080031d018ef080041d881800061a8eb4004408002ab01181c802a08020c50712608012080609d0004cc8034,
  0x88e1b001680800425091860807e08016f9296184802c0802821000764801c01bd2c002a080006b080006d023581001a080024100dc648058087e66500002481864f68f0001a090fa9b00001c80580808aa30066cc805c06938c00580800cb3004314803208042000c6080112701c7b480f4082f44004202ce98001408000e32dcbc08084320638009c08b580002212a26c00d2721e78008c07d080054606f1c401c80834b19000734800a08016392d8df0800c08038d7031d588050084002b0001b880340802f0900513080425d822c00028228c80052081249700093c80240acc62700000c802a158cb8001e7786d400980909fd900002c808e0f8fa0001a0806e750020bc8046173d600008d8749000160800df3065a54804e08016bd012738802a08aa18f00003c800844026c002a0816897000230801c080048b80bae880204580f8019008019b503d158800e,
  0x8007791162448066080413f0223e08024b309e80332112b4401e60800cfb004f7880120801d710013dc8028080086901914c818e0800c8300165881e00801597001e28801e080016705ccec803a19a71800420808d910058bc80bc08002bd007d6c801e080238300ec3080be089ba4001e08543370000a880060800cf1031464800608001510973e0809e0812f4f00011c800c1aa6ec00120762b80028080bcd1008178802008060ad00ee28800408004fd228bd0801808008cb007aa082dc0800fe93498a880ba042c0c050a080008b080010115ebe100440800293080074b005ba9002aa2cbb4005a08001510f82f0802a080556301717c80160801d21137250801403585800280800f4f007248806008012fd000ca8808001c8580006bfd214001e11fb90003c314a0800dc0f426000b00800aeda9ba0081f6080028d009c9c800c0525840008080009703b3ec8042b3dc580046081c26d0001d48248080d289006754808e,
  0x820b3d00013080480ad6e0001c08872ff000048804ebfe35c009e2da850003c7e95d8002208016d302ba648042021ff000480800a57159f00802611ae0c00a001a604001442df54001e1f5bb0003617948c0016080486b0268c88054675bd0001408046c900c0c8804008490150003d880f20800935013b2c819608002f504a358813e0800dbd1a1ffc822a024bc8003497a2e0003808003e500893080700819f03000090804e0801b2f0169a4805c27b134007e0807f6d0005c080fa080cc9b00117c80420f9f18004e16356c003c083b7110005ac800608002690094c8810435e5a0001608008e91082048072080004704f7d0807eb38d6400020805ca7022390801208114c5001964801608009893b49c080ce0809f770007b4800a10fd7000c8140c000048082e8c1000050802835dea0002a08012b32595fc80080e351c001808003fb00d6b480d0,
  0x8004cf032400802c01b60800240639e0001c080199923da38801a0840d1500010c806a08008690380a0801e08024a10b2f748006d383a8003608002099e5a648032364108004e253bc40076080003d0800089080e81002a2baeec0062084b0fb000398825c285b7000a88c8c20002a08008bd002334801808005d15a2dfc802417832c007e0800bb728f0c884b008cea1700007881b0034ea8003e4f8fc400185de50c0018025b74002e08002a135b3e0806e080051100455c802408028ed00e3b48030305b6c0076170610006605309400600800167cecf1c80843e64e4000208001b7028a18806c080545f035fc0805808056750017108126080fb3f000b948020080bb43007ce48006080623b000ed880122d4304000c0806e93002ef4803006193400a01450a401921821a802a63840cc005a08005771f5dc8804a08000b305ef1c80a81518640192,
  0x500280014650770000c151268001c080004f2668808032080e2d300033480be0801aab001fe0810e0ceff400480802581018b1c80b69b63480190083ea310002b8874408006f100a7a08012084b6fd0000fc8092107d58000c080085f006b808016080d84d002a9c8014081a0fb00014c80100807b370051fc802a0235c80014135fb0001c08005e71a5db8801a2b6f94005a5fc9300012084f94500007c801c080067f004b3c80200804219000a6c804e0617d8002a081c019000584804cac71840050080139d002da4806a96f49800500823b800d8080021d3c444883de080080f00274c83f608001cd015a6080180800eef0199f080109992d0004408021fb000b9880a6131c34005608005f301a390801c062f88002a08032350068048018532b9c00ba0807c730002a08042080065377685c80541d8d4c0006027a38000e0294ac002e08009490087f08018,
  0x32eec000808d0640010080009d1bf9fc805a08007c357849080e008063c500a6d080420800503003cf48012030ab800340283e000720287ac00320806c2b0123f8802a08040df01ac0c801e0fbe78008a0801b59000b6c80460801f39004ba8802426e0e00090022500005c08361e7000488801c01c1d0000c031b78011688ec2c004c12a194072275cdd0000c1ac03800100804e1d000948803612ab6c004866df44000e0809a55002ba0808e067764002a0800ab500e0708026080037134a1ac816615ddb80086028c7c001e080d081000cb0801c080008b080017b1522c900482807b80050152ed8000c08001e7080038f018111000a08038d502145c801410d4ec0004080135d01beac800c0800013565b6c80200806871004214802802a744000c0801e17001e84804203abd8009008005d10069a8806807733800660829db90001f4800a,
  0x80283f000f6c80921231a8000a08a3b9500003c8054080375d020244801ac9e0c8008208018a7031c2c8002080351d00f3108012b560940016170040001a083b0db0002b4801012fec400681791c4006608007eb022510802a08003cb00450483520800083080010d0cbbc90104053830002808009ad11a18084860802ff9015cfc804a0a7ae00064082b56700028880421e378c00260269c80078082ba7d0000e8800a0809e5f00303c800c08128d7000e4c801401d77c001e08005e700444880b208009eb186fcc80324000002c072dac0660800295080056500a49d008406955400a25d7ef800100876d8d000168801807af28002c0b9d40000c05d688000c08018b302009080e84046400042484be4000ea7b760015a8b2b94001808062db000894813e02dcc00008080d50d0028f0806c3c596803101daaf8002008022b7005cc8838802df18002a,
  0x90f4b4001e0ebf90006608003fb0f8584803a080079d1c8ed080241c98a800120800cf1105ec480260480f80004080b50f0046b0803808017f302e180801208bc1fd00001c800a839a1800180800751003dc8801a1148e4002208001c11547a0817a0823ea300030c8198099603700000c805a080014b00c678836c080368b007b308038080166d2ac880800c080149f05c188804e08044f90060f4805a0c8708000a06516c0126080046316288880440800bfb0397f080480300a0005408000e9010df8802a0801ec10a73b4807832fd5c0046080e6c50037c880440802c2304bd608022080008bb05fbc814c0800f4f3222648004081594d0012e480681963cc00460cf96001f408472f100032880a00dfc0800c80802c1701b9e881a4082660015c08000ad080010d03bd0900640800137080015d03c5a1002a1a4504001a2fdbf8000c100001d5cf6c0803a0804ee9013a04807e080041b022350801a081ba1500042480b8,
  0x80028d09c000802c02bc58001e147e24002a0801b83000bd8806c080a2f70004c08058080109d0348f080980802a4f00116080302d140000760a269bb00000c801a08515c50000e0806c08008bf3e84c88010080002f3aa838c0060809509007d7c80540e547c00ea0800185095220856c08004eb00ae88816214e85c01d20800515810f6080185891d000440a5e48000603670c0070080029503b0c480720800e9b1cfe48801406bbd0005a04145c001008017c90430bc800ca5114c00560e8c7800a00b2308001408055510040d0808e11c1b40044087cbdd00010c8004080624b000ad480021469c00018082d55d0005908040c3309000060802803002004802a034ad0003e10000350a9cdc805a08015410e3d80808807fd100344080156501982883fc080079faf67b0801c08008150713e8802612005c001e0d8e50001208062ad00087480de080007f02e9f08012,
  0x124440000203dce401321dd958021c080302300f2208084084217f0000c88126080043f0102ec801008021850083048008229544017e0800161016da08012080006503a08c802a08009f57fd02880300800bc3003ac8800605ca3c003608008e10021f080202b8c70000a08011391471d4800e4724e000640800ae746d11881ca14d9d4011e0805ad30038e881da1f521c003e09094d5000058800a082051f00027c803805d6740058412a0400060801517000d38800e5502ec000a14920803da080046300d1fc800a0811f51001260803c08006cd0b8068808008018d7001e88805a0641e4006401cc5c000c1e4464004a0802ec3000a40802e157f14006e0801c55004118800a080da7d00063c803c1911fc00620209a8008e08001f30bd8c48132080016707a8c8805c08006f1032e00803a2540f40050108de4000402b35c006e01afa80004,
  0x8ecc8700004c800a0863a000380800773005db0801202e5340012365768001e08004a3003e6c8066489b6000700b0280001208aaeb1000084802a01a868004290d29c00c80805f9901e58c8004080004908002dd0a005d003608000bf0a1280801e037b84009808001c9080044f00ce550004163c2c010e0803167058410800e1a87fc00b43a23ec0466080191b01bd2081e6080268106822c80261d3f48002e0801a6b06ed9c80780800a57013224800608009711cf6b080260c482d100000480d632752800ba23013c005c35a3040018080132d000bec8006085390002a1ae324004208007ed002168801e01c36c00240803f3d000c74801c0800a13033ad48002aef938001c4ae500006e080075706bf84803008004450129bc80ae080095900bd5880300dae48000c08476bd000070800a32f22c02700825d6f00023480423cdab8006e0fab5c002e,
  0x1a9700152080c98f00178c80240914bef00001c800c550e4c00480800b7b94e46c80100807e050113ac807808005bf1502648072507d08010461c0a0000c080b2c3001a488054022a20000671eaec004c08008211145f4802c0800fa10478b480b2081cde900054080420dc59c000608ce215000030813408009c71454c88082020e7401020aadc00044080ea7100015884bc0341c001680801499000af080820800ed50b4e4c80726576780014857da000040d30f800503a3e58002801b6d8007408008f5807d00800a080204d0e9364807e58395000180800281c4e6c081945175c800b4089ba850000b0806a17df84004e080b82d002c4080023635fc004c080658d004434801208000e90800223038d0100180c5970001e0850e130000fc802618d73804240800067080010110e0010200258400015c0e6f78002808002e300c91880300538980032,
  0x3e4b4001a0801f9d0011d88084080371b000640803c0803653002d28808293fc9c000803b4f4003656c39800100800871050748803e08048790012d48016199080008408654c1000048801208002bd02283c801e0804f2501fe4880440c84b0003002a1300018080121f01ba00801c08008dbdba4e880f008004a30062e88008337aa802e808003d70098788046080e8eb001e84805602a3b000520801949001be480488377bc004e0800167080026508bb01004e0609e400020800f5302bde0801652494c003c080092f002c1c806001eedc002c901b740006ac044803a239451c009a08000d3381f60806008014cb26d4e0809008001cd08002e30093c100960800065080031d0f2c0500020807217000490801808ae7490000208052080013903fffc80a8080025719bb4c807e080018d027d508006080700f000564800c027504003e088e68500011080240802a550197f880c0080319100ecd8806608019fd0035448226,
  0xcf80b80024080146f009e40807808002c50d68f0800e0828d95000584809c08259e1000c7c801804b814000c2d1d74004602dbb800261445cc00be080252700252080ea0cccfc003808334090000c480461b64b001680818749002640818c0b8b1804a412ed6000021fcf4c00060e29f0003ca4c42800660803a6d003e7480120f6ab80018030008001c03bb80001a3f789400400801c1300647480320841575000268802a080b7ef00182c801e0804c79000a88801218681400840800dcd00110c80720d52f8014e1345a40012611688000208021f503e7ac80422dc980001008052b1000360806039e220002c08032b306edb880540387a0001e085c9ff000074808e080058f0d414880661b7f140006080050b01e8d080b00ae7f000b20801529007cd4807e0f9bd0003e0815b1500053c85461edd180016,
  0x8020c300771c80960801d95000f908014085f099000218801c080193304b690803c0ab888005c0800d6904f5a080c63c9e84001808016070ac03c803a0800ef90023708020080010716ead080b40fddd800469221ac02b2080078d6421f8859a0888141000084804808004cf45c23480620801b3119535080182015e0001e081a465000dcc802a6c2290001c080018d00a2d8801e13a28c001402308400120805c7d013c9080340800ddb001818800608179bf00026480920803a310004188018168f380006037abc001225de48002a08031270a02ec8006385fb8000c086642d0000e080586d8030005c0802fa5001318856e081bb51000084802008009c711b15c80544e82f400043c1e24002060007400220810ab7002e08804269261c004eab331802b40207e0002408001a389c2b8801c080ad450076e0805a080831b00ac1480200819d650019dc805a3fa4080058,
  0xccc9fc0224080019108001d302031502260814ea30002d0816223b494003c2a6fb4002408007cd1853948002079e9800300390f8005a01d984001208008a5003df08024081063100044880888d48480018080af990004688042080067900f744800805893c0006080a93700024880ba0e296400ac0801b2f03c444804e0396c00012034f2c01be05ba20025c080c51d002e388036098dd2700000c807e10170000320417c4002a080074f0498b8802a0800119080044304b97d003a5e0380000e8aa324003a4ae8f00012080bd35002a6c804408003d70223848078a4665c045a0802c77000de08030bfc340003c1150f8006c48ec100024cbcad8004ea85784006e080c3650001d0803c0800fb500233880300805921027ad880841d25b000d0080037106e91080da09d9b400de0802221001cc0803a484b0c000608016eb0afec08012,
  0x3489c001e08d262b0000188048123198003c17c3a00006080265306f39c809008011d70421a4806801c7d4002ab83d50000c0800053080085f02cca9000608004d50043dc8004981dd4002401b75c00020a24b8001e08020e30786f48018c1eb74003c2826a400540800db70014a4806007e8fc00c608029c3000d0080d8024230008208007794f46dc80c8024ba4011e0283800054022f080072080510d0177e48134568664005a112a380396080d9f7003f64806408000f1059f7c80380310fc0030162d4c005208460010000908060d20ff0002c07c2c8001008000b529bd28801270bd44000e0800425037588801608007b50114fc809c22be4c006c08022f700159c81280819085000cd4804c3d8dbc0018058adc02420e152000120800cf73ea2ec805808003e51abf8c800c100041b016b84801e08005e71d6028802a,
  0x8f368900002882160801ec70070b48006844db0002a0804ded00037481ec09aafc007608ce7cb000018801a08758e900007c8042020180002e08003d70043bc8018080073700ba24803c080eac50001d48056080095f01d8d0806408001eb010338802a0808a790054fc801a0801ac9008c80806a0a98cc0014146f5c00068868c800280800af354f2b880fe08065e300cd34804c080035b0061bc8018089aae300009c807e115878023a03780c030e08019a90650c882b008001250124f8802c0809faf0001a080724247b4002a08006d923bec88004080e3fb0003608018618ab0002a49df0400080808b9300293c80a60800065080006d06d80100301cf4a000322f729c00120811ca70015688018989f480094020640002a5cfa3c00a408011f516780c80880800971015e34800e0800c2f001fe8800c1d93e00048081489f001250884a080014b012c6c80544e9d74000c0aa334000c,
  0x229818003c08000e92acab080303e58900090082e3cd00015080e60805a1f00046c817e09eb980120080098f0088c8830e0800a6f064d44809a019e78006008034190011b88090085b1c900004880020827cd3000d0c801209166e1000010808808144770000c0802408000e57423688020080a7b90098d880161b1f440006080059352b4808026270014007086480400e6063f38000a09441c0044080007108004b102260d004c0800e7101592480f80801b47001924806a7e51f0008c08002330b7e988018a11358007808017cb008ed881720801ba70120e481c40801df50ef31480640802969002d5480240800529364b9c80140800137032b7c802a58f120000c080e4e9000ef8811ea90a4c029c3356fc00220801bf7041e50802a118fd40036084f1bf000030807a3b1514004608009a900f870805a080e4190017ac803e3338200136388314009808030950040848078080d69d0032448006,
  0x8006df0d99ec80320800623054220809c0800cb3011758859208005ab02c40c80440800a1f209d2c8006580f30009408030850049388006080b54b0010ec80f2080013708acc880be96a974005a0800281009fd88008141938002e7400ac00501a51d4009629daf000180800167040a00806aa83cb4001408b7d2100007c809010e07c0022080384b0049e0801208110c900012c800e1ebf20004223a7940096080782b000410804e0801cc90015bc800a0801505052500802452bdf80056080040900427c801608009c7001f20804208003590f759c80900434c4052a08001f3014e288288082fb1f00060881c808156f50004e88004045e4000260e1cbc000a0a9560000848641000481679c0001c13cde8005c9d80500004080008903ca9880060800337c2676c80140802b4005a5b4320005a757aec00168f3880000c08003d1025d588060,
  0x80471700035c800a080059558ee40810401f1a800180801a6b0064e88064085b0250000c08092080ed6b0011bc804e0809509002200801008001f31864e0804a10000b3407c6c80de258730002810000130cd14080980808b0d00487080a8080006507c4c08294080062f0040888124080db67005310801e386fac000201ba70006c0800313080035b026ba9001c080001f078000802c10ce9802bc0800fd30cdfb08080020450002e080138706297c802a080007108003350e808100302371e0006608000b509b334804814694c007e31f608000608127bb000114805611bcf0001c0ed7f800b0080266500b3f8804e56bd6c00820816c7b0014b880306c2208003e0886e8700007c824a0800463028ba8800608012b307961480320a69e800127d9684002a08018d901f880801008090c50001e08032080065502a01c80580804031004d7c80840d50fc00201ab40c00b208001fd08003130140a100260803a1500796c8028,
  0x8c3a0d0000288094b583f000564bec14001c9301bc000608004270c39c0807e08050530091d48038355d2c01fe08003c7007648804e095c8c0064080007f080064101f1c5000c08068870015cc800c080a4d1003a44809e141a18007208c7ad5000094800a0ee71000120958af700000c802008146f500011c804008236ed00039c802a074478001e080442300099c8098080acaf001e4c80060800251012760802a081c2310006f4801608036530007e08026080003b0652fc802236cc3000548c6088005c0a12700046c7347c00667348380030069e8801bc08000c70b634082421607fc022c09c71401c4126b8c003cb00cd4003c080bf87000dac806c5b1cbc000a080c4d3004800800e03501400be3df398003c0e2e300008080428900686080120804205001204802a11c858006408011e7001c20802618d3ac00821ce630003e,
  0x4de64400201165dc00600821e450001c4800c32aeec005a0800b99029e00803a08006077cec9c8002080067f0abbf88342081d85700013484a22943c0003e3f521c001003bebc002c59f83400582e85c4000e0afc0000100813b0b001860804808045f50035d0801e080334100c54c80320a3ff0003008002e34d1c5080180800ad90053e0801c08069df0022f8805608001c12e8f94804c080127d070b548062080cb0500526080344319b8002c08191110002e080ca088554005c03c31c0106080010f04a32881222a599c004c080733d0007448096081b9d70003c08084080490d0016c8801a0caf66f000004800c08072a3000c94801c0801ee3083ed4800608060cd000558804a0802f7d09ce9c807806202c0016080e377000168820603f794031c08009c74b2fc4800e2a434800a208004e102f51c801c0800b990014c480a42db42c010e08006ad027cf8801c08000830654008014,
  0x809c0100459c806ccc365400ec6885d4022c080076d00945c8026080202d05c9088096080037100b354805208007c905584880020caf540052049fe0000e090c85b00001c80340803bb9005f6480300560dc0018080337300087c80c608047dd01068080308cfd60002008000834f5e2080480827c250006508006aefd9c002208000df264900801203d3740044080abc1001ab480222d84900024393d38084e0bf774002420899c000a0805855000690807a303de40016081b13300039080240d315800720800b1b004884806c38097c0030080950500030c804a08000610b2d488006c0c1b400840853677000194801e56ca88003c021790003c064fe8002e19cefc0006045d500024080b4e500a2a8802a0ffe34005a3bff400056080321d00524c800c08034190045ec805408020290f0cec8030b969ec000c0801b3710f09c8088,
  0x807781001e2480420800e27060d68803c0801183001c808054080565d003888806008000b301f78880563cb05c01f20f62c800f611197c0004080059f060bac803002072400082e2efc0016080003b0785288036c1080c00180a3989f00000c800e72604000128c0e240018316aec001c01de44000c0824fbb0003b4802406de0c000208016131becb081140800e357255a880ac6afb300030080134f1231508032080299b000b9c8190297fb4002a0805cc3000348801e2eb42c00a20802351001188805a1e365402bac8b630036406a458006e08172330000bc805a080127d04ebf8801e11714c0004080f69b00314480320825dbd0002b0801602258400240489cc007a0801f1b0029d8801c08004a300375080480225c0001a086e8970000748018a85f1401020833d030000c880c61ec5ec00040810b950009b4804208003a11cfbc0802a,
  0x135dc801f408049e50099e0815aac40ac0020080111500ee34826a080016100e638801008007b51403b8800808092750008188064058920005c3ec548007e08032b300049c803032cf8c001663e1600030080b4670084c080180800d79001bf080120617c400620801327000dd8800c2a3410004808003774a2c0080420806ca10040648082080016701dc8880ba9a0bfc003c74e68c01a40806ddb00129c800861c1e4003008007e101d45c80f0081ee5700010480d6d68348000e405f1c00521308a8001e37df340050022c04005a0822c750011f880160802a010007d480440a0eac900001483a0080b5690062c480e65fac380070726618001416c5100004065e6800a4cfe0200010080001d08000651ae2c10006080017b138e048098222fd4000603f2380010085eaa5000288801206a83c002008d2b0b00005c810e08009eb00756884ae,
  0x8470240036080010f0800305010781004201a374001e65e64000340367f8000214596c002e080285b0006188014090010001808132670022a0801237ec8c014a086145700014882c8527ce800184bec58009801b9b8000a041f64007808001df02da148030080445302c15480140be25c0010d4cd9c001e080028d00dd1080440801d5d03e3f88010080128f01aa4880b608005ad90e584808a0800815002b18801e4d42bc001608000430800133156a81008408000d3042078808c08168e30002208082080138100483c81380800e9b00455480f6088e00015c026b98000c0c7bf00020080258d05daf080300804c67004d3080040802f7d0512b8800e098ea2900001c814408000f1080017f0966c501380485d4004c080427d04cfa4812c08004c11bf6fc801e612df80030076f08016208002330e62a4801a080008917a5b08048080008b0375a0803c0800eef003688801208039fb000ac4805e,
  0x2771c4001e08013451c54c88078080ab01000d38803e08015d710b4cc800a0801bbf0ea678806e059e340030081d3c30003ec86d208029d5026288800a01a8bc001e0800a13002cb88012122ed4005c0807ed30039d4801208006f7009bf8802a168ee4003a0d2ab001043f28b8003a08d06a500003c800208000e30dbdf080280802eb10680a0802422c008003c080102100132080180830a2b0007b08008080112d0b28e0803a0800f6b00663c80541b45240008080215900904c806608001cf0b58c880100800a971ba7b8804829dc18000e8833ac01de0803bcb010620818c08000bf06d368803c080392f008730800e080443f02a86c801c080157f000b7c80d20807d9f000348810e080686900326480e02b4f14003a1048f802e408042b50362c081600800527004500804a029594001608000d3080046302814100440571b8000a080022d01182c80020814e0d0015e0800c0802fc3007588800c3af2700042,
  0x33648006e5c9534001208000e96da6c881180807489001518806e8036e400fc0802e97000bb480d80802d4d003a6c81da06169000880800007a20000801a07b844001e037cf002da119754003c080a6d50038648032080006d186b00800a0812cdf00260480d208008c3094f08807255cd9400b608000676582b880de08bb6bd000094800a0858bd90002b880140801f9d04b7008028261090004202102400cc09b43c0012067a70003008004b1c4e6f080b0080d2590063d0804c0801ddb0c66d88096022b3c003c031164007a1c4d8000780809c97001030822e08005e7004d6c8078097c3400220800295066f00800e08064ab002cfc80a05ab48400320a4a40000c080159b00a6b880be0800c778bfca480840801f97002784808008004431af6e480520800fb5006f00803013d3a0009003348000d20802bf3004e5480c2080341b04f688807814cca80082,
  0x3b75200004437e080038280f58010c080220300117082b2080755f0004d481ac05d214001c08036370187d480660647d000840800d01004098802a0800dfd006dd480b008009355c3b5480703a67ac01b834afa4006008ad62d0000ac80160800ed5001ab88048082a7c10001f880620b903c002aa7e390000c3c8708009a0805227000414800c08133bb0040ec806808001c1189574804016a9c4014605d530001e080020b4ac2cc800421ecdc00060801c45001020806e0806053012784800608046b10263188018080010f121b6882ee0edc94017208002b3262338824c082b31f00099080a20800b2d00fa74808c0722d400060805b0f0003e8803a080c313005c348054437ebc008008026b3001144805208017d500184880301000029239628804e0801fbb0350dc8014080137b0024bc801608005db97eca880980807ced003338802a02f014000608000591a9168804608018c70352148192,
  0x1244c400fc02967c01f4081f213000fbc8394080065b010464802c0820fcf0002ec8042080001f08002ab1bae690072024fac00120800f7f2f01508042b7e464000a0951961000018800c08064c700f7808002029abc00700802b690026c4804e08000c708005d1028e0101c402a3f8004e0837f850000f480e849515c002c0805f09000efc81140b9bde300000480100800c41008c6480300370d4001e10d0d0017608297310007cc80a801f39c042c03829c000608005a7153310803a0801de10147cc801208000b308003050a5ac90122ccdef40028071d54000c8f72ac007e08002c50fae90800219b1940064080008303bc7c8012080006b49fb0080480de3f0008a08001cf0ecde48018b0b3a4000608105e9000120802a080024110b33c80180a00fdd00000c802c70096400c4080468d0036b4801e08002f50d998080321727240046030a5000260801fa5002714801c33129c0176,
  0x80074b0061f880b60800c7700268c812c7a6eb4005a084a8e10000b082fa11635c002e08000a708004c103354100300800805455b2080025f5564005812f594002a0800ae503cbb880a4c74db0036011317000cc081a5ed000728801c0802c59047b80800e04efec001c0807ded0098648006dabfe0000e080015d08005a701082d008802703c003c3df8b40018024624001a0a2d9d7000008804017bf68000614465400480800313080032b01809d0008080004908002410b48b500100804d1b000e04816e08054130264308098080003d4da4c0842c0cabe8001c100004329d57080240800aed0477d8806c524eb0005c0800905011ba881f084ded8001e1a28540062022bb8002a080d6e100265c803a658230006008036e9003e108014080d279002998803a0d640400080800281053174800a080149f22a3d0802c08019510073588054080274d066bf080360c68bc008207284000d2,
  0x12f85c007c68ea7c0062b8e2c801a20800d0100180c81ee082112d00042880122c0f74003a14ade0000c08033b90007f8804e093c55f00000c805ad786980024862fb0005404429800140804d270042a0804603b97c000208013490018b0800a08000c1b7710480260994b09000010802a08002f50094ac802808012bf0013ec8018080b17900ba9c80b0080db550033f480709e3c040138711d8c002c08579610000f480de080128f00903881da0801b59032a1c850406ed640064258144000c069294004e0215a0004208020770a716c80240802b13079dc4802a080096b009f00802008603410001c0802e08449750003fc8026c876f8002808041f30032e8800e087e119000034809c08090c500127c80220a20f00030a80ed00002caf75c0046080293f006e408042080022d02e5248006083b891000090802403d4280090039f4800360813bb3000144802a,
  0x56d54000e08021c70151f08028287220001e08e90fb00002480240801b8304b4bc803e3b2ae000225a29ac00380993e7d000014805a44f728001208000490d57248052080431f02e3b0800c288d980042088cc0b0000848066054a380090080139f0023b8803c0f5f7001f408005992b16a883a608070ab00a7c4801e9298800060080175d208740800e0227b400660864e8003035fe180060038278003c2d704000287e68100032692adc02a60837dfb000040805208003474628c48018031644003cd021bc0048080038b11db7c803e1ee198002a08225850001648046080bf7b002c588042080006d08001af4c58c5002604d4c8001060463800140724f0000a1333a4005a845478005a0800239080049d00ccb5009e045ff8001cb56800002acca11c004807ee4c001e0e742000120578340074,
  0x800e3521d90482082cef440206080029503098080c008027370056008010080051b0239a080360812cbf0000e4802008002510169c4800a1d8c20000677220c0048028ee4000608240cd00010883fc67e78000024efbec000402346c000e14e958014a039bb40018044abc0028080025f03b3ac80020802a73074240806a0800c9d189714800e0803a150574f0803ab193b4003808003d1080046900e8f501080800da300127c81d2081a75900022880d401e23000180d11e000961ea45c00100970a40050086050b0000dc8004084f58500005481da0801f1b02b66880140722f0004808002810462808012082a2c500019480700860c4000e08007f70144e0849208012290220b4800a08019ed000c788050080015d047408809408089b9000720801e0825bdf00006c803007c8e400f202cc60014a0800943001cb481f208117800484eec080034032bb00072,
  0xc66b900042044dac031c0892c8300003c8048081bab100009c80080800cbb00b8c4803c01985c002208044ad0132d880da081c05d0000ec81c208009ef00ef8080a80801697000b9080460810a4100012c807206804000a40808d0b003da880220803ee10021b4819213ca7000360818ebf00261c803c080025f00b8bc80380804291030104801820d184001008014b100132c804e0ff9f00012031b3c003ed020b0006a080265308763c800e45d6400082a0be7c02d80206fc02bc0801e25002f94804a082b03f000080804008000fb00f60080980800a81002d50802a12ebf4008e1ab92000560c416c023409a70c01022bb41800643ad5800002d61bdc00821ea518001e08000fb00e7e4800e0804937000560802808009ad0488708024088fea9000048800608000431bbebc802608000b50951b08052080020b1668cc809008016d900141c809ea205f0014a,
  0x3f660003608008e90069cc855e083aad500040880140c5c90001e56d4dc000a0804819041d008056080afa3000274801c080909b001e6c83e4080013d2f92a4803c6cf3b4001e348f60000e09756c100002c806608021f1006218804e65ce840012080003b08001cd7511d9002a0df9540034080050b7721dc804e081fbd30001208050360800006c0801a050022d8803c0804fa90292708012082008d000a84800c0958a1700001480120800a7b0022d0802e07af7c000e141208007225fdd400460800d03021348805a080014b1f1d6c800c03cf0c001e08058970008a080080804b0d01337080300800e5d009f10801e0809d9f000ba4815c0860da500004c815a08158ed001c3880900800aab0097f88420061188003c08172e7000150801408003ad01b1788058083fe9b0001088008509948000c0801af300cb90801c080127d026868809808076b5003448801209c838500001480300805c5100b4bc800408041b700a7ac8056,
  0x8003df03c3d8800e27fc1c002a0801b411fd8b8801008004070223088086b5eddc000608099af0005f08040055fb0000e11ec6c0022080045d0038d08014080c6cd00060880c40809c4900c600800608024f5002fc480180800bfb5f370c803c30c054000208001376b34388048403df80028080095f02aa3880fc080079d4f97108212019f7c012a0699a8002408001eb02c370806e08019331f48dc80400c0084004e08017c90a78c8801209578fd00000c802c08002d75946a48030023ce400300800b230047b481bc08068ef006c2c83228e9d4000b008002ab007c60804e097924005e0ace7800420855aa700015c805a0800425212d908002124d3c004608002770099c080120807fb500132c8050080326300475c80183aad5c006002dfc4001e030550002a08bc671000014802808005650b250c800c080098902af54802a02754000cc1ed6f800320a6f0c0052,
  0x8000a70a3a88816e07cdac0038081ea5700161c82c80fd434014c02612c004016c05c00320432800034794e38002015eea8000c08152bf000f408078080156b01be50802408010b1238f48802202df9c0012087e6bf000120801208000f1715674800e0800d85003aa0807c0827c1f00019880320802501012d3c80840800c25005a1480b801bbf4004a0805d0b000c9880f428a3d00396080283d001284804e0803f8b014298801e08134b7001404819a08b8980216202ab4006a08001190800511016069009c02a36000780800e4b0115b0805008016190030d0801c0def4800200802921002228800608004430043e48016080037302352080140d7428001e4f35f400420253a800664c1a940028277b6c0062064b9800ac08002c516b84081cad0aa44019608003a102ac0080e40803d2d00be9884fe0800c070bc8a480263d4ed0000c0805a13010dd880d0,
  0x80bbdb00043080300800ab50b44f0806a088173d00009c803e0827571000a0080121e0a6c00180800c6d002a74801c0801b7f134fac80d208479ed0000f0802a080187d0040448024020fc400380802a1d0197248072036e60000616a2dc01f20800773121390801c01e528001e03c30c000c095e1dd00000c802a0808819000390806813b5c0002411c1e8012691eb0c0112080586d013638804437690000fa081025900047482580812f05003624828408081050028cc800a08bd400018080155f0046b0800608c2929000024815e080013346155880360805b9700097c803408002590cee8c8036074e680008080021d4d5b288070d61928003008042850003d8804408285c5000370801c0844b0d0003a8800c0818f59000d208080080152b0022a081388e6570023e6f40a40014080d8f50003a4807208000c1040378809c091b8170000108082080db4300351c806c080422f0031d48078089f8bd0000248006,
  0x8040310074b4805a0800841094198806c103d50001608838a5000084805a07839000260c4aa4f000004802e0e3fb8001a0801a11008164801250fc50002a04391c00a8080036d005a348196083cc4700012080ae08029870251c4804809f234001a0803581037f00800a0802e1f011634806e080032902d050807c051c7802940803cf700f330801408008830383688042158024000408001c1080044f016a4d048e2fa9e00048080276b015c50800a080060700ae6c80066686d0002c1660880030024bf80052080103950d5c4802008003ad05c9ec807c08002390128c48092080094300cf388028080014b0800293012529005408039eb042e40810a33fdb40028047c1c000e04c3c0003c0806d6100047880540809e3300cf20801c08001c908002d7053fe900da62b7fc002e0cf5b8004a2d4c64001608092830016f88030085bc730001388672082637b00053480600953dc001a0487600018,
  0x800469003bac80e408002f50a2d1480c608023f9089b50803e08019810ff1cc8054080078b00c86c800660c700001605e0bc03de08041bf001d2883c2020dac00280807fcd0021248062d01980000608699f7000164800c08211bd0000dc80160805123000630801e40dacc00c05d62940024080f0d9005fdc80143704ec009a087373300009080262ca43c00160811c17001848803c0199e000080b66f0000c01e248001c03f780001208000535265848014080011b080024b00f85d0036080160713aac880be425f94003008004fd00302480140871e400122085a0000a080038b00d32c80d20810ca9000f78826008097430040788048021958009608103e5003a84802201eb5801040801471093460837612b31c021c02216400c808000c108000c52362ad00661b21e0001208077f300035c8004037f7400260800bcb0035d8800a0805d470036548012081120d000c30804a,
  0x8008c342d8fc803e282e1800040819303001d4080308a8ee0001a227cec00180800581003194806c08008338d9244814e08006f70af9688012db939c021e080025124ac88824a160f44023c0800a13002144806c08034a5001f7c81f20539e00060080022d0133a0801c080425b0137e8800608037d501839c802c5a5914001608002ab00f228800606dc2c000c113f34000808013f3000b54802a08022e1000790807008023bf0027f080a86e0ee0001e11568c00c6080031300778880480df6f800060a72bc003223e07800160801079002b5c8014044a5c00466b36b800620800eed040ec4805e0807e050001f883e60829b19000d8482be08401fb0000b0818c080279b00d8e8800408021e50009308014080cff7007708802e9b8fa400064e4e00002c9841b8000608137e300010c80220905ae100001880609305e80060080085105fb68801208068b100153c8018,
  0x8009230083f480200800a3d1dd08c802e080013d0c6990802aa08174004875573c00480800e874af0f480a41006fc00725bdd5000600850c8700007080340482880048201c1800980361b8001c214ef000300557d0007a01d32c00120801867136708806403b3d00102a971fc00840801159000ce480545b229400600803833000b7c80020af57cb00000881b0080159701aa588582ba55ac002e08000e908003e502dbb9003c080008b094b6080080a6c90007c080dc85001db8801208001b7010194806898fad4002809530fd00000c800608008050092b88012174324002a0f4dd0006808001a312b4808018084294d0000b0802808000c108000ef17b501000e0812ff5002fcc8006023a88008404b050001c080003d0800095061c6900cc08000613e7c0080a2080051b2b149c8030081621700144c80b00800d0100127c8088430ca400300436a400120800e71449f588012,
  0x8046450157708076c5898c002a08008f9178770809008da5db000030816248252c02220cead803a808002c52db47882060802bfd001a0c8028080305b000d8c802c080015d0d4ee4801608005290556c8800e0f1c1c000c08021f10b5b1c802a04f570002491f35800223df1040030101f1c0020080016100bb2480d80805ffb00037c80340fd8cc001e0831f0d000870801408a4221000028806c08048e5001970805427f118001201cfac007003015c00481f0a4c0074080156500e16480b40800bb900411482a6080472f001d0880ba080152b00110c80220800ed10c69608018081624f000c90803ed60aa4004c0804639036984800e08eadc9000040801209b89c00de455f2004740843e470004788040080048b0038e8800c801420009008006fb190a408012080133700bd6c801e938ee000dea25f7c00180801169058bcc8050080010702f20480042a0a2c0030,
  0x673200048080069d0d3dd0801285ec6c003e0800a9704da70804c01d71800303d873800720801f99000c8480301fcdf400144c273c02620801d7502cda880e00824e950006e881800e33a800180800ae5101398803c1fb820004808009070277108078086ed8500002080880800dcd07d370802a08037030050ac800c08001b101491c80440800e170042ac812c08121af0035cc80881c5684002a0800251080026903a3e1000c019c68000602474400781eeb2c007e081088b0050d083e651bcbc00f6080af6d00014880220acf2c000c0837b1f0002f480442e3ad4015408000bf0257dc8098320c8400046abccc0002031ab000400800d691d15d08056081843f002594800c080108500cd4c80c40801e01140304802a0810d93000690806ead2eec001608083dd0075d88020113f38004004c1e8000608002e3089ebc800e095e40000449b5280134,
  0x80e40000420364fc00120814ce70000f880060841c4d0000bc801001cb24000e03785000a0056c10000808009f51f6ac08064024228003ec0c2fc00066d79f000120804679000d1c80e831149c00a408052b1017fe48006080103d1cd3d8801c3d7e50000c200aa800081147d800240800db703e6808030081952b001ca0810c0b551800840819213000300804e08000df617fc481ee019a4802b20801499000bec80b8080008308002090c3535002c9fb414008e0f00c0001408002e31fb9088012121684002470986400226551b8003c04ef30003c08047b1000d0880140a02025000010801e0801bc502e5c48028080049d042834801a061a5001140813f3f0003f8832408000c7015a60800a0731ac000c0dc3d400120800565047490804205fcf40008d18004005a080092574e19880ee0800cbb3a418480543aea140012,
  0x321d3c005a080092b2b3a60827c68a2380040abaed8040a6b22440034dba4f40012080642701ad18804e080007f1738ec80080801df5005c2c801608029ab0d9e90805a08001c106785480720807a9f00352880062afd8c003e03817000280801c1312894080424a52e4001808008c300c234800c08053b902562c801207e5d0004808007ed1f8cc080140a81e8d0000088040099f397000018804208003f10072e48012080015b0c315080120800a7b0038f4804804dcac00060809bcf00273080b00800f43080f308010dbde90002608015670fbfec80480801c33005974804846d6b4001c387e1c001204c2d800981f06580016080033700816c803008000490aad0c80800801ee300be9c807008ae91700003c808406e82c007e0805e8b004908864e08010af000f6c801a0803ba50015c880f00806409002798803c03952000722daff4004c107b2c00660b66e8002c,
  0x804e670008588024adb0e0000608033730078b4800c0800e4b0060b4808a0800f07005b68801223d3fc005c69a154000c081f5fd0000d4801e080c0b500018880b406589000060800a312d3c5c802408216ef00041c80ae07042001fe0802a83014df484bc0803191022f2480ae04fe10000639a88c00340801c55018cfc80660803ab70021f0809608006bb00555c80240801d23001e3c804406bf54000c116854008208001cd080024b01c459000cb663a00002db55cc002862f6f4002409a7f4001e080042724d308806c0802a73001230803c063a08005a081867900015c801408003f101f094804c0199a4003608cbf8001a0914bc900001c804c08005030043bc804e0442b0000c080307d0005288054080115901c0b0801e18c654001a6d1c80002a0803aa50017a4804630f06000082922500078080121f0015e081da084c9250000d480220811ddd0000d880aa,
  0x80c0310020e080280e78d0004469cf980048080afbb0037d881b60f3e7400a00636fc022808048470292a48032130b6800100800e1d0044e8800c25cb60001a0803f5900722c8096080013935300086040804fa9001e18800e08601010000948016080031d00f810801210923c0026080016f19ce40802a0806785000d04802a0805a85002e28806c0804fbb012140803a56c0340014087df99000104800a080011b4b6450802a080008901f314803e0248c0006a4a79b40030080271702f1e4813802315400660802f29018db0800c0822bd90002e8803c03c540000808004cf03f73080940801931241c38809808012d102d658803a08a177d00003c80189172a400260813f6100315880303a220800664a420c00f6028a9000c0295270028c16fc6801a40801591043e3081ec4cd11800ae08002bd00f7a480b0ac8b8c004e9458c0003a312dec0012,
  0x89139000d2080006505c5bc806c08002ef05e20c805608016f700153881303ab288031a0800713142b74802812fccc00240eb6d40006080315d03a9b0803608009c700d5548002080386500082080780804c790007d08004080006b2373a8802c04ed10002808007eb056880802a1ba92c008c08000a708004eb0549d501060802273038e0881640800ab5011a40800c08397690000c8803608016a9002434803c083d07500055480f08491fc003010882400ee0800c5f40b618838423a5a0009018fc0000189c70b000500802a4f06007080a008004fd004770800203157400046ab3840078080b875007a7c828e0207180014065d50000c4a4818000c08010a301118080ac08057d10010f8800e2479dc002a0800815002e18802a09ae4c00d2067e4000120800025137dc4800a034ff8009608006c5002e2c801e081e97f0005a0800e08156bb00061c804208017f50011808090,
  0x5e15c002e026ef800b40800c1116f8f0806c0d14d800f0080b8f9000378810a133ff400240806a4b002b8482e64404900020084439b00007080220800059029f34800608003f510d0a080084a4b50005a08001df00d90c80c42723040320bd0a6400d20804a8900635080060812605003884801c036444004e08000fb08002b30ab091000c0670080146c1083400640801343001f8c802c080076109fcbc8046082e87f0000c0800808005d11b3730805808191ff000900802a0802ba3098274801e0801445264f30807803e5800020080035f007840801c08000611e787880140801b23008b608048084aec300013080ee0800b11006b1c80c2056690021608a4be50000a480ba0800a31bb5470801c8b74d80032777ea4000a083c58f00012080320801ad50359d48058080624100029480620211e801da0cb09c008e0999d9f000018812c038520005608c8fc0048050c0c003a,
  0x1325b4065405ea4400a608002d716b270800634a1fc005c08005c9002b6c8010080f8270002ac801e461670001a080535d00b90c81200801c81041bb4802408f586f00004c801e062a2800a2160274003a0800dbd0031808018080aa8d008fd08008087b713000140807c0800e5d1241588024080022d026700801e0800593021bc4808408002a10f54e48014080305b0088fc80a00261cc001a080de290021a0818a080195b007254812008000f1174594817c0801849009ac4801e028f78002808003c701e258802a72a674002a02496000061f262400689671b402ca080712100c65082d608091c100b2f48012080043f00a3a0805a16774c002e0814017000330804264a52c001208008e900b688801413618000160803fe904e9fc80bc08772401ec0817eb500031480420800119795680800a03087c003c3d42bc006c06e5ec001806f47400126f9528013a,
  0x8001d30747d8806e16bab400b2c8278800f86b013806cc38e8e000240801d1b0169288030cbaf28000a05b56c002a0df23000f6c04fa400840800ffd02f0c4801208001510d987880203c2df800240801675005090801e081d8e50000ec800c080565f0010548052080483d0108488042062874004a080092f087560801e08005150063bc800a0711f0002a08009fd8d83f4800608077a70026708012b2c674005a080040f0830888096040a34002a382818003c08016331f0fe08078080215f000e1080126ebb0c003602a660002a080142f00822c80063b4fc000025235c40088080044f012dbc800c020ea400140803ba7011ddc805a087f74b000028807861e42800de0800283080059500638d00a8080025f025d3c80a00800d2b49569c8048065b14001408088400ee080154105f3e8808434c860001e03f42c002437db14008c,
  0x34f800144080c34f00790884680970f800b6080227500a69480760801fd3000750805008069a3002d70801c020148001e080157d006c848026c48c70001e0ba50c0048080147510c8a4804e01eb3800480800cb94b2828800c0a8320005a0f9d3c0060c9415c001e08009c748db508010080150b002070800808009d9313480801016aca0000c080038b1e50288014082e1ef0008208004a09bd8003008168dd000138809c08005dbb44c8081820c3055900000486ae08001b7009220813e0453040042c2dfe0002a08000a303b59c8070363eac00320c01a80006d3270c00160803121000690803c0800d130104288062080d7fb0004e4802208035bf012690803c080026b009108805a0a008bb00000c8012250f80002a080013d0129b4803e0821b00040081b37f0001b0800605cb8c006c080041b4bab6c806608015cd0028808038145eb00028077c40000c,
  0x809793000988803a02c12400a408004190163ac802e6d4550003e080096b011e54801625174800660801a4d00777c8056080139f01ecd080180800641080085d003501006008004930bedc080720cd1dfd00000480b808033eb05e764800e083264d0003b0804c0a5048000208088f3000cbc800c0822c15000814801608003a100dcb0800e4da19c007801f58c00a61040b8012044f9e803b609be1c0096080028704b2c0804e08006c5003214800a08012bf003750807a901bbc011a0800eb1007a48810e0851ded000074800a08451ed0000a8805a0800ed109a56c801893690c006008004270e5e9c803608038c50005588056b2d764016c08001b7008acc802a0803e2301d1f08026082b48300082c804c08000c56a5bdc807401f144000ccd1d64004808078e500a03480120800c6d1f0ac88070080247d01bca8803c0800a8b008b20803008001fd03d980800808000890552d080c00daa100184678c4800b4,
  0x32e030009c08096310001788016179274002a08002410091f8836c080004f3acbc0841a080002b5c6d6c80140802add002b9c80360800a3d5c89e8800c602420004e082e8f700005c804264acc0002e0e4d5c00620800b1b0066e0804803e1d000300253900030080011b01469080040800335080044f013ba90018080152b01dc5880240a40d0001e0813f0d0000cc80e40800da3005afc80ce0ec5f0002a08016f704a204800a10a1a800960801b310ed4a48002080098904cf58800c0800371088700801e080474b0188548004080047f00f81c800608168fd00027080e6ad43ac0334027b7c0180080032b08004eb01349501381a17ec03369574e0004408d928001c0808d370002a0800e136f24001245d4e0001c073158001a17225c00be0ae01800083e024800700278e80018055c38000212936400040cf8c4001a0209180078,
  0x67728000e6277f400540801b23193f6480ba08002874f2fb080040801cf9004cc880140800107080035f03ed21007008008f5574e00808a08de7d900006c8056174140013c080034786b938808041b3180040021b2801fa0806b0f00101c80f0570c2c00600889fab00009481de35386800504c0988000a080029500e544808c0800d2b57664480160801ec5005400804408002c500650880120a16bc000a183e40001202c0dc0036080047f02013080f808010850058c0801c08000673a17a88006081894100009c803c1aed6400c208013ed001a80820e08004450091a480da062a5002aa08b65c0024080036d535944802c9d14ac00b4085f21300014c8022021a5000a407e87800060e66fc0046778ef00036344c4c013208001196f0a2080388831b001320802eeb03855480520807f63000828803008019b1019cf8803208002e701a23480040807e010004448026,
  0x83e6b3000440844802c790017439943800740f9c20004608000610d5eac8054721224006e49dcf0008a13f09c003a08023510317e8805c087f9b700005081f2061e5c002e042210001a08060850008fc800a08007f70160f880b608149a500010c80d80803ff1016c84800a04c548003c080006b07a460800203109c0028081089d0017ac800e0541d0001c6efa480050081f5cd000ce88052084e7a900017484f208007eb0badb08048b5a7000420080023b0090c080325f128c000a0804681005d18800c08002e70b40f0802a75504c0038514ae400060800b3f001be0802e08013bb01d7cc8008080107b0043dc8006026788001801f9580142080004f03d4dc800e080074b003e38802e0f576c002a07603800020919fc001e080ba5f0032f88076080358d01fe9c80083c0c1c00280801619000ce48014047aa40096080092f028f2880a0,
  0x8002810ae480815808086870002f083ba08002ef155764808a03b948014208006c50c5cac800808024790187cc8028166494001e0e8f08006e9b003c01920806e7b002a38800a080150b17553c802a7062c00072080014b05f934807208293c3000c7880380800313011e58804c72b790004a8c1f440016a7c1f0001e0801fe100092480128e87b0003ea9301c000a0800061063240800803da3000341142e8006e214c240004b4d89c01a408072a300222c8114041ba4032a080187f001fe081162e646c001e08005db3e12088060080010d04df788030080009d0216c880a608004e1011b2c8162042618009c0800815096b7080141fcfa8000c080055100b3b080220e9f64002608036b9009c808048137170007e080008308002b302e1bd0030045b0c0040080021d006b4c80420800503002f108038059720004620967c0074100001d14fadc8036,
  0xa0e7f90000088132080022301174c801e08013df00e30880362be5a4006a102b8800301428a8003809d56d3000008803608023b107a7ac804c3ae72c00120f2880007e08024cb016074806608000ad0630d8801208001cf080023b0333b500b40accd400f201a428000a05c6ac004a080033b004be08018c8e690001e0801fa50085dc80100802b4f00701480620b7230001208fca55000014806455512c001262d9c0025a08132b50006a482e6185dc00206056aa4004e080d59700056880240800805007ed080b214e8b40030b160fc000e080e15900233080760a6852f00000c80aa080340f014dd0800c08004d50061b8806a2dc1d400de62fd78006c0800dfd0beb90805004dad0000408001b1053f588006081430b0000b4803608667c1000090800e6afed40006076088003c08001f700707080ba0802ecd00795480520359e80146062c6c00a6,
  0xcddcfc005208000c50700f88032352514001639b928000c08008590050d081260800b1100180c80c0080006d03fe1c8036080051b007338801a08086c5002f4480ca0800d3f00b2b080120807b35012354824601ddc000d808075b5001bf0801a0edcac00242a45f4002a01f1c000600800ae5054800805a080091d07bcd48040080089b528354816e0800a13001ad082665a28c40238080116f004bb48072080015d080059f0167d1001a0804297003214800c2eb5d400120802cff008a208022080285d030c24808c080038f12b384804c0801bbf1040dc8002080d7a10005f88012083ea950001cc805e043de8002608334270000ac80460d419002f608005cb003aac8034080017f45c7748002080e3290076888012c581e40024026cec001e0346d00004080bd17000a68806068c9b8002c0802777002c90804c01b048001a080f02b002f2c800a0801a93002130820608b421b000044840c08050530074c4801a,
  0x448fbc004a08006cd05f290817278935400505e91e401c60306c0024228bacc001e080010108002ab01720100760800161011de4800608023d5006408801a061fe40004080011508007510117b500142148bc0058d7c04c002a0850e0005408000b507b2b8801e0810d1b0051e48050080439300c0ac840602d030006613c2fc003e080056500c838803a08003f10047f480020ebf10003c08048cd021c6880161d025c001408015cd013244819e0846c430001d880c044a77802760801e49020d8c80e408067810085f480c417fbbc003001b834001e6df4100020079c1000c40805395004308801e0f39e4011a24a9980296080189b0275fc80040807a110014ac80482ae07c00180803ca7000cb48024477f840026080136d001eb0809c1fe6f800c608003cb01519c80d208003c7079bc882e008000b308000e9017d4900200800515004ad8809a08023ef003f24802c,
  0x4b8b800080802b31030e088070083b3650000a8801408029e9007e80802a0937e4000611d820001c36fb5800ba0ff9cc003c08003731d8494804e0800883083160805a6ea66c004205c8f80054082bb9100048081700e146000660801231022814802408003fb004fdc81f6113460003c088ef610000788138026a180038093538003408006550050a080b60209fc0052080074b010710801a7b9f44003408009ef087bc4805c0800ffd0957dc805e0800115523440830c08003d108006a100427901500c9be8001e0801c4502412c801a08031610012e8805289e2e4002a0805aa902dea0803820deb0001c0ec26800680ed80800240950f43000020809a0800de700cb7c800806d90c0036080034708004bd005891007eb2613c00188dd99c01081c544c011a0807051009ec0824408006a3002c8880680e6dc8000a0894b530000e480445df0a40034,
  0x80815900399c804e08020ef002fd082ac50a5b8014408011691627b0802c08015490bc60880de0227fc003605eb70000c081b529000118801c08008218ecbc080b6086af2100008c80de0800be11c9268840601a9c400240873f390000548056a50e0800369e6d740004c2316c002a09d1d0002403a4580044080008919ee8080721135fc004e080426105140080fc080d375003238802408055ed00364080061ed474002203dcb00084afb5b80026080545f00541c808e080833f002d0080480801741007110805c04aae8006a2e863c00c871960c019803868c000c0800fe90036ec805a3a6498012617c5ac01e401d214002a080017f08001bb053d91005404834801a00808d5b00516880dec5cc74013ea3b6500004081ea630003a8804e08003130165b4800c08003ad75db3c800605bf68002008d89800e801ea380030,
  0x4284000f8083bc6b000050803c080c15b0001b8800a08daa400d4378d3c002808003ad0060848042084eb17000228802a0808777001374802a94ed2000480800059080026518def1000e051d54001009a8fc0036080bea9001ed880380879b3d000038807e080107b4bca94811a080065300293880281761a80098357db800100800a9f04f5d8801802ea5800063ade8c006c2307b400a2080015b02dc3082fa3c54fc0204245cc402640802443012174800807d2c40022080028700ad88800c04b7e000fe08411d700009480785eebbc001808012b50025dc802404570c001059b0740044080704002a0800c61001640801e048fec0012049a60000a0e6bd4000608146a5001bc0801e080090505b7c4802c383f5c002808008a5001d34810aaa0b7800060803cf70042348012080293f0025888012080019108004070292fd0012593d100022,
  0x5afa6c0360084158d0000f481a402124400168bfec000260806ae7006e24800608270430000688004082434d0003608054080a3a50006a8802401d4f0003871af80001c01cde800061cbe4c005a3083e800780d69f8003c1f2ea000207b48a0001808003b30051d0803a13fcec00260dab1000580829af500024080660800b2d00e5748212080aefd000550810608019970df8e4802a10c7d000ba080093502709c80c60801ead04f4d0804a080a6bb003e548058357e4c017a0526680056424bbc003608002330800251014661002208026350600e4801433ec5c000602081800b805daf800e4030ed001201db2900032185f5c001e0805f470003108064080260501a3b8800e08044830029d4807e79ba10004208018b9000df4802e0803d6f0031b080980800151085ee0819c0d53a80266071f6c016e08c5c001c0,
  0x80101f20da54803a08000ad080013303924101e6583bb4001a0800481045ac0803aaee9640050080b657006f6480300807b9b00062c802a08017c900429880160802ce1023034801e13ce3000060801cb506a73480a20800f4f009840800242d4b400120800529a8e8d8808408003a9723eb0801e0800b5d48f41c80180467140006082b0af000278800a08a99510000248036083959b000048803c08000672e956080560806023000614823a35d280048c1b0278039c035050004c080215b014c28800c080035992ec80801808000ad0899108012026dfc005a903e280002080cf3b0001ac801c05b05c00080197bc002a0a987150000088058080122b00ff7880120814a97000f6c80483c6414002c08002ab009094802402bf340028080018d3efcc48026b9f8a8006a080349d02c7b48014080061f6b2cb4808a08221470003f880520935e0f00000c80120abde0000c080472f0016c8806c08000e3035e5083fe,
  0x85d0010002848198278864000c0800737286e7c801e09cb48700000880240800377486d30805e42c5640030bebe64001e080065b00e8f88050080030565457880be08038d7002d3c80a808008230092c4803608005bf1ab7a0801a0ed2fc0618080222b00a11480180808bfd003a94803a146748005408007d3021ff0807803ec40002c521b78000a1962cc004a02744000e40803f790093f8803452095000560801f97000d9c820a0805ebb003430808419e3b8000c089a10000608004090e7694800a0804bf7000e10802a584b2c000c092cba5000024801208000119e5c80808001ce80000408002ab00c70880121859dc000603a6c800020800bfb2dc2ec802808007ed67e684806c0800c9506c9fc80060800ec3002e508030080009d89a9308006080335b0050ac801e0817df1000318802a1659cc000c02639400a80804b6d000a14825a080128f156118837608006fd20330480ec,
  0x8025ab037998813e0800883002a6c818e081949900151080ba0c98bc00d0080281301a10c803c0810b9b0020c4801a080d69d001df08066081273900017c800421ed9c002c0b063c01e008018430bf594849674a2b8002008002cf0086a88024081c5bf000eb080220e15ac00260805f2700b440802e27e76c00ea080062f0507908006080601102403c800604903800140800af126b690800608112370001f4801c36507c0068080016f0393f4806a08aa3d7000018801808004e111b2488006080018d09bbbc800c335874008c08127c9000794803c08000b50b37a480460802d0703031880440801cb700cf1080e8080011901806080ea0801bd700105c804208011c500151882165b4d54010a5c4e7800a808043690199b8816c0379e0004808001337a2050801a0b3d1c00a80800edb1e8b1c802e080f7430010b080320810d9b0002548024080298305461480e4647e9c002418b89c00420800097264170802a,
  0x800269188910800c08002ef0b3c588092974f3c00ac081961b0009e480a20802f270020b883780800133038ef8800808058ab000488804608091ed0014dc8044aaa34400661aee880058024be801560530ac000c0b28fc00560800265080051100c0690024034f10000a08002c5033a5c80620804e370032a880246a4f90005a08036230007cc80220864780008080073700606880048baee00032025f0400180924bc00662c7a40002a0849ba70000f48060080b70500752c80be91cbf0009208016930019f483dc052b3c014c7172ec03060809e5f0001d0802a216074003a04f8480006087ae9100018c80140293840046236358004e08002a50083ac80243ddd240038080315d001c7c804c06903c00500800107010d9c800408025f90059f4802c08020c50fa43c807c080024101d604806025e42c000e04dbd800780805a010187d88118,
  0x802113036b5c80d6082036b00037880fc08002a108d510855a080058f0037e480360827f910004f080040efef8004808037df000a38800e08007db026ca48048081631f000154802208000970800191163819000e080013702db74801608002e739e7c0800c06e688001a084aa4d00007480640807efb0069e4802c0800a6700155c80781fb464006c16d53c001e06de700030080132700a850805e0d0b5400bc0800ed1005014800a080039705f208800c08000891e2eb0807a8330e400720800d8105120880be0883ee500014480b408687dd00018c8054080eb3f0016d48056080062f18478080b42a6bc8034001a92800680a199801c2063d640040081c7350005348020083f28900033480340914dc000608271310000908002079dec0012143c080004080009d049fe080443f6538003c080016700d2a0800c15e0380070080ac3900757882e408e51770000208006b34854000a08000130800017ba9f010048,
  0x80059501d450843e908dbc002a080008b79b80080900346a0002e08176b9001f2c800e0800c1111b91880180800f6701bde880661a4c94001c081bb95000594806608000471641a880142a88c004140802fc3005608800a08004bd3f0ec4805a08017a5002250801810000e90d42e0804819ff5000080800cb9006280801605cc4c003009336c00902a28a40038d4d55c0010019c5c00920800061113960807208052150023a4809a04ca5800661d8bfc0168051234024e999cb0001208122e7000254807c0bc1cc002401b144002a34ee2800da02a22c00a60802a890110b8804482ec7000fc0f3cf8001e080276d02896c80882b3af40266610180001c0816f2d0001088008078b18001c308700001a081767100031480280801a210051b4800e081c0510000e0802808026290106b0806e28aac4008252d8b0006e,
  0x13ea60023a08075f500034c80120818b65002768811e080031d1a1624800c080d8f5000834806c1637f4007408002f50f4dec81a2077550006e0478fc00300802ce3028e4c806608002390c5168801604595400301826c400b0080900d0003648052082f06500016881da08005950a74fc805a314c70000e03cd9400d2080a33100097080041fac280032081c26d00119c800c08000ad10654c80a0095a75900000c8116086f451000040812a4f509c02e2082d14b0003d880ba0804955000684800e04b628002a08001cd080041900f80d003c080092300a8d4801c0d4f04002002443c000c080a97f00194c80ba080474b0022a88010daafd800060808e7f008fac806615ce10002008fe75f00001080880800bcb547e00801408007090036388084,
]

theorem S0 : RSFrame.seg 52065246000000 52065246997940 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414504414114500114514114114510414510414514504504514400110504114514114101545145114455555450550454450515055551551455554550514454454555551554455555515514514515555555551511554455554510504155455555515515544454514554554555555551515555555515545451554555555415511555555515555555555555555515555554515515515555551555555511551555555555555555555555555554555155555555555554555555554515555555555455554555555555515555555555555555555555555555555555555555555555555555555555555555551555555554551555455555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065245991808 0x0 D0 7587 = true := by decide +kernel

theorem F : RSFrame.finOK 52065246000000 52065247000000 52065246997940 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414504414114500114514114114510414510414514504504514400110504114514114101545145114455555450550454450515055551551455554550514454454555551554455555515514514515555555551511554455554510504155455555515515544454514554554555555551515555555515545451554555555415511555555515555555555555555515555554515515515555551555555511551555555555555555555555555554555155555555555554555555554515555555555455554555555555515555555555555555555555555555555555555555555555555555555555555555551555555554551555455555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065246 * 1000000 ≤ n → n < 52065247 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065246000000 52065245991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065246 <= b) (hhi : b < 52065247) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065246 52065247 RSData.cov b hb hlo hhi
