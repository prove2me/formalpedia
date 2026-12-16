-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999874
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:10:51.346713+00:00
-- url     : https://prove2.me/submissions/221bf1e4-6625-49c3-a99f-d75508989fc4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999874. Every even n in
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
  0x4f58cc00a00800cf701fa64801814b2cc001208000470a69c8803e030fdc0016080092302c820802405f5c800360928a4007e08000111c9350805462689800320b91a41000004802e084ceb3000168801e080e8a9000c6c808603a7c0005a4942b4001c1160c4000808001191ea1cc8034080a69900536480020b6bd8001c0800d2b32a660807803d1700098080020904f0008472a2adf4030e052f00003601da2c005e02803800740804f07005ad08018080044300c0408028b71b300024812598002a2ca3e4002cbfbf6400b80896b75000114805c080078d002cec808295e2f000360d475400080800509004c94802a080aefd00058080460226a4000e86997800968f8e4c000c0801a3f011cec800a063d8000320800a3d048134808a080038f00602880400800a6f0164e880080800599b818e880646e93d015dc,
  0x81ccc70007e48016ab34f8016884a2a80066653d9c0018798a14002a080023b06ae788002b6ea14001e262a08001c48acb00030086064300003080366ed6b4001a0a1a9250000108018080076d67a56080060283b4007c5b8a4402941672bc038a03dda0003e4f9b74005a0806e770011308028241da0002090c2e0000c080e675001648802429518000c00807a69001d008016093ec9500000c8050080cee3004fcc800625aa58007201b44c00540808609000bec807274a2f800a608006bb015b7c800c0af10400020576b0001c080047f012a988018b89f68002c0800f59008450800c130178003a08012b5028e54801a5da5500022046bfc002c080010d03f11c80480802821007dfc80e40800d2d01549480a808004c7338bb4800a94b948016a6b692c01d4055ce40492080d891003958813e,
  0x73b500018027200001c1fe528013a3183d40024080060745059c80840800be900275c843e08003f52e289882ca0801a6b006ca4819208000b54f61b080045f5d58002a05ba7c00120801dd70079b08006080738101653c80720800a9300be20804807adf0005c080332b000b98802e01ab740036080009701e1508008036ec00004061e78001a0801549003e4480540c768401200800ce500d48c801208007f7215408801c0fa2c00006621f3c002408005990c5a6c80481108d4006e826c0000940800eed009858806e09248c022e0b7260036001cfa0002e08012310397bc802a08000b5080016f19b631009008004d54f4eb0801e081fa4700009c8006081d42b000258801278072c00b4089c8ff000054808c4c8d0c00540809e8f0017bc80100802fed0009fc802c468dc40006080332f00c36880ca102444001205afc0005c08000610546c8805a,
  0x800e2f62b4248006080a2d10027b0801203812c0054b6e4fc00a0082e3cf000414801208003cb0e9160805008048ef009c4080340800fd100a0388006586b5400360dd0a00024080007f080036d01c789003c847da0006608012b91444d48072080009708000c71cbcf101040460a8009039cef800220802209006f9c80022c9f8000e2080008b193e6c803e5fd140002e080086900a224801418ffac005404ca84008208000fb039450811422a9880054081cc006ba080016f0432b4801a4bd958001ea3e38c003401ac9400240592bc00240825cf70005948038080048b00445c80480b752400100a10eb100000c80a4558a4c001c0efd6c00021000029b3d04080340807895000eb8803c083b251000060802408021350018d880200801369035d38803c047da0004c080076d2f0928803808231b5000638801205ea840006be6fa8000601b6c40036,
  0x80276d035d28801008077a70070f8802c0800277080063d007c410010024360001808000d301b9308006032e74000c99c1d400660800373036900803c043c68001e0800089558bf48036080032b0af4a0823610970c00460f2b6800420810a8f00021c83420802c93001620817a08010fd0472bc82b222fba8003803569800160257c400500802e7f00b504800c0800a6f012d4c8006080184d00834880280802fdb01e5e8801a10451c000a042e1000ce0801ec1004c54811814777400369b75e8001a080202900260c801e08026c3003188800c0c2110001c0800e3b002328800809c578004207b5a4003c08006ad002504805a1649180024080204d070d508040081e2bd0000908324056718003c08efb001d008000e5013db0803c990b78000c0c3560001808009a9c7f310846e08296c3000674804204c330000408099fb00b3288048080015b09a488806e,
  0x8d653100001c802acc49a80004264d20002c408c68003c1f56b0000608161270002ec80884af0c4002c473684001c080c24d0006e48092080669b00094080a2080316d00071c82100828adb0000a485100712e4004c0d3d4c018e0819ab70017788010080052700a6f88024080042584a9e0800208000fb6a05bc8010080061701041c801a0de358000a09680400720849855000090803827e8600010080269b02c4c080020804ea1011654801e04a200005a04dd7c0076080023900c8a0800c08001d308002f900bef9004808012290016c88032032aac00180ca5140022698220024e080f4af001c5482260801ca500274884c40802c9f013730810208d074d0000148022081dda1001a8880140800241c3b600805408005d114a86880040845a0f000150801a0806c050017a480060803d750003d08010080091d00e3d080507034b000660807d7500160c800a2cd570004e080da0f00021c800e,
  0x3ad780042090b84000c08000c70800511024b6d020a9a106800dc031950001442cc980028080467b00bda88062081fd2100008c803c080154100e894806c0804133000e548088080011908001f711da2d00806907ac01981cdaa4032808003fb0c219c801e15f078003e02adb4000c08526310003148016dd5f3800260801ad5000d54804205195800341b5760004e080062f00a674800608c1d210000488044080128f001a30803c080006d283f5880c6033f2c000a0720d8003e047ccc000ca4ee64004608d4e6100001880740852fe700005080700d4eb0008a080078d06659484ee08004bd01d7808340080002b083d0080b40800d0f3e67a8801208003a100fda4801e0800fe94ccba880120805c7500a9748014024a54002a1e1058003008004550046288030162c28000608008510ad26c80105decc4006208aa33500008880605acb08001c08096c10008d0801a,
  0x804d270056ec81fc080685701e3fc80180802597000f9c8470080179f000a3c801e08009ad00192880305e1fa8005e02c034006208005ab026a9880ac08005c90060f08084082fe4900031880560801a6900e524805801ea2c00420800a930294d8802608019790e8fdc80060835e630001708036a9bdb400ac08051b9028ddc805002810c003601f600001608000c704d1fc803c0806f8300029480141b326c0064082a6ef0000b480800804f3f012e3c802a08141ad0000c88012080451300ae1c804602062800320806dc300122c80cc08010a309508c8124083a9f100008481aa08000ef08002ab0863d1002612c31400b8080d7db006e9480bc08017d50696f4800433b1b400140465d4007c680304012c0800a8509e1fc837e080045d045de0814a080033501844480080c838400220808be1000a38801e0800b5d00a85480800803ad5000784802e0800c41148860803c080052900a518802c0823f00030080299b0041f0800c,
  0x8018a700e6c880a0aa0028003e0804a23000e84818cb10b7400ba0ac510000608016db12a4e4801c02eac400140801327178b74800c08001f3028424808208081a700d2788030080696500d06880540c1080006e0800a7b19d98c812c08039a10003dc80520268380026082707f0000ac80641e597c00062182f800360819c25000264802a08104290003d88090d1bba800b001efe80090237dd800520800335268be480aa08097330027b081d899c48000600800af15c49c0800636e87400060fb92800f0083e597000078802a03bf34005c27885400c40804609001a0480c821e4a4013e0fafa802c8b27898010806aa580044041300002a08000a7323614805e08004ff0032d08006080238301209c803274f480002e08000b55d44048014081827b000ab480220806023020a48800e080008b01d15c8070080094d81b67c803009c2940068,
  0x2182a000160800d8b02a0e48012080169f141030804a080013d08006230189dd007e08008c30055c08028d24f5000320db37400240635fc001208024c5006520800a02bf2c00020f5ee80042db473c00ac0beb2400201dd80c009a13f09802906a38c800d808004a900458880460802db306147c800e080074f004540804008000b3080015b2dc3c10042080195b004734806e0c3a60004e070fc40210c3cc7403e20800f673f966080a40800e095083e88016080163d1114bc8036ad2e00002c04f348004008020ed017418809803ae6800c4065310001209a4040066080994900168080b4080005308000df085ae9005a08012af165954800e0800cb9005c38803a080035516223480020836bd10000708028080d76b000180806809374a10000108034080041b0800599006c49002022c238008808008ad00574881224780cc01d8080720701127480e60801c090015b880e824ddb80008,
  0x808d79000bf08028080062f9b41e0801808029f30255f0804a0828115000b14801628e990004e155664007a6dbda000460947f40126080007f0466c8801a0c7354014e0803e2f0149b8800ed7578c000a08eed8002408004cf8b4a008014081a4ad00044880840802c77072bf080362440c4002e080009d08000e501baf9000c0852e47000030804e44b77c02de080156500e828820e17c58c01b803ec74004e08005ab0c7ed0801608003d102225480140804c9901471c80a203f0380034046b3002360801a9300d624805849035c003c0801a0516cc44804a0801c130120f8803a0800737006fcc804a08164e70025c0801261d0fc002e080017f00a2c0801e047cf4004a3db290014208002390fb46c801a080018d0800265033659001e081e151000974807c0caa7c013e1376e8035a0808351000474800e082d611000088808a080534b0023ec801c080004f03663c800853572c001e,
  0xce66001d234e6e402d8781c4c00060802e0d0017808006085fa0d00026c805a04394000160801d4b0020f480065c1558008c0f3bf00114080115f42d8b880220800d4f014184806e03b1b800c4080657102196081f408018c714943880040801613005d90800ed85e6c004e08000e301e0c8802a080bb2d00397c801e0ae1b85000008801608002693289a480180f0dec001e080158300963080540819b250001088092084866700020c80420800943005080803a0800eb9497ed4804204bee8007816a718019212bde4031a08005bf005ec08030080364d06a6608046080056500cce481a0338b1c02280eb21c0210080bf7b00052c800a080f931000c908098080107300212080648746c8000c197e80005a3a815c005c080803f0099bc801008012fd117204800208018e50202f080703612f0001e039b94003c0f1c8c00b49f8a9c02061b962800fc,
  0x2547c00120801475001218802a06c87c004e0801993025c6880480800fef052008800c05c5e0009208913e500004c801603c4b0001408001510c7df880049c49200014080067f036e388162099b5400160c7218001808002bd00517880120801d9f176e74803008002a1349eb48018065b5c00860802e6f007b58804c01b180005004af2001720805d4f000b9481a4028efc001815cc6c000202be80004e0531a4023202f5800384080017f086cb8805419cf500120053d3000080801d8700a280801e0c880c00160800125188f88802005d7b8001e0808e6900a684804e4f9900000c080531501e3c88040b6a1f800ae250464004e01f3b0001408009550c6278802aa72f0400a2bceff000065c8334001c02c2ec005c0807efb01796c800c0800a3901513c80420800c5f00a6e8803cda70200060,
  0x87050700012c80120536700066080e6d50032dc804a07c7b000fa0ac8fc013208000b5d9b408807208002950200f4806e92cc980036080262700838480a2105d8800362a9b2c003a141a980042080416b003f9c804a09d1500190025290011008013d5015dd080284d4c600006088a28300003c80140802b3300d30481ec0800d0100505484cc0800acf67a91c803007a484000608001330212d0803608000b503318c802448b16c00b008006cd1bdf64801c08035bd000a5c80020800e35002bc0801e081de4000c09616cb00001c809c0257fc001e080179f0010488034038310000c080004f545238801a08062830261348066080193314f2a880b8080690b00103880fe927cec009ac0f79800264b3a340048080c6f100149c804808001b70189748022083418700082880480e170800200b000805dc0803a03018460812008962000483a0f30003a,
  0x82a23500009c82d80c989c00ca173328000c0efc70000e032da4001008053ff018c8480260b24b9500000880fa0800bf50b2ecc80140c6d3c008e0814011001c50801e092e03b000024804a080c9790002e0800a0800e09003d14805c08032ad026cb4829808016e107caf480b408215c9000abc801a08180110002f8809a08095570028d48062080286108e07080f0080017500b870801c08097870106f8804408016331156108082300b3400060809b51000660803008006b90450c0801a041aa40108033eec02b026f0ac009e08003fb0158e080e8545d300026080040f04e9c4801004475400325e534000423431a400961be590000415a0f80018080884300ee6880d20802a4f00582c8048080037100c9cc8054c5f9dc011c080002f05a07c817208001b10706e0814a093e64005c08281c300044c80540b2c0400f60800053141680801611780400260c9bf8000a,
  0xbbb34003a0800abd00240081be0800b5d13a404800665a0b80046082a47f00021c808041a98c001008008bd0d374c81a0026174016608059b1001440806803ed70001608fcfc5000024800e0817dc10010a88064cd78e00086082cc9b00016c808a897ec000365c43ac042a0801433003c00803c9195d8006c0800a31004e30804a111cc4006008009e30023fc800a2e0788005c0809fc7009790801c53f6e8001802c6b80038080166d294aa880040803f7d0006f08044311528001202fedc004208002c557578080f0080006b0736a0804cb910180012037c2c00187ac70c003808115e7001924800a22d97001b8080cf0b00494080780800be1007db0825008000c513ab508086771a04005e0800e5907b6a8800c080154100d4d08036083a64300048c8008080a0c900b1d480100806b8900096c80240813ae30002f480bc116524007608000591251d880de,
  0x219e4c002c0803e0f010e5c813608fa1801f843090802fa0801645018d2c809c08011d7002c4c83060809bf9006ed0805463d03800020465dc000c0242bc00a251a5e8000614425400543e1fec0006092905b000028801615224400562c0d10004203ca94001208002ef0800425005e290006b9c2040004080151f03d8cc805048bce4002809cb02f00000c80920e576000100800ce3004680822e0a5444014606e608007808852c5000038800a0213b4000209f1f0003a08002cf01c86c8056081244f0001108060080006d0800097037191000c8197880030026188004007d838000e08839e700004c85b00c5574003014fbd4005c080107b0ed5ec800618000115593a8803601c79c001807609c00060801d3f0029308028080017b52ede080120805585004b848006d67190002008002e3080056500721100040800f294560d8801a,
  0x2147b4003a080091d041b08804e0818daf00012c803219cd78007c080017500fae0802697da2c004843fdbc00184561c4007003ab24000e080037105ce48801c0424e000020aa93c003a1aee7800120badec008c09336730000148288033334010e08007370d3c008150080094d14342080c608003771d2cdc83c61f9e5800280800821007ab8803c0802e790766808018080130d001e3080300801d1b197fd080200801aff000ef0801cb3b1b800180945231000018804e0800dc90680948026136fa0007613a61c00660801a6b037de8802a08602330000848030080024b0a48bc801408188a70001f480701a2eb400328f46c8005808011fb0543a8804e0803d4300816c809208056b10100e880420981e4900001480de083ae8b0001488058080076d17e78880307816c8003c08008510036f0808c0801bd1005018802e036534002c0804e3d0016ac80723715a00052,
  0x801a3f0008b08318080dd170080c0801c08000a708001852b9a89007e0881dbd00006c800603ed00002a3cc3e4003e03c0b000040800c91046d58801a080148d0011cc802e17f8680054080038b080066500639100120807a93008c34800c080008912081c805631edb8009a058d4c006e08943f300008885ee081224d00448c8010070734001e08001c928ca40800c08089570005288054496500004e31779c00380bc8be5000004803409a59c000e55a090001801ec400024084741d000178800a47b4ac000e3508d8001603c924002c080017507af5c802e080079d0029b8801e0803f650087b480180800599a0f1ac805a1e067800680804919003cb882520800eb100608c80a6083f8801f4123160039a08e65c01bc08005298d990c807e0802659009ee880180510a80042064adc000204ea40003444b488008c082e8f5000940804621de540014,
  0x80020b080037100f379001408031210436d082201e765000fc090c0cd000018822a05bea4002804eedc005c0800713006f7c8016080085f0039f08002942c74001c081c32b00039c806e080049d0ed358802808001a56a1a4880320802b6f004d24804e01aa6800a0080013306c5e8801eae82ec00140aab04004e03f3f80078127bc8004808030bf000ed8812a3d7334002a0b658001d40919c8006e234b2c002a08050fb001ec8805a0801f67003584805202abd001ce3bb3140074081b8db00017c803002d28400100716f40014249394000608027c50cc268800a0800c3100279c80620807ce5000440807008004eb17f8e080a2080075100636c801e0455a00134080008b08001614c20e903d2080085f17944c807e08001cfc908a8800a0a61c4001e4115e8002c080dcb7003e9080180833c1d000400806a054aa40096080003d080007f09ae0100740800347010bc88054,
  0x800251015a3080420801a8900289480042122a40006080221b00e2088006622e240032080e903003cc8809608002bd0f2ecc804e3302800048080a27d000730839c0339b80204080036d00cfd080120bfc3a3000004801608001a58b7220803608001eb872ab480540d308c002c1ed9cc001c08008dd158c0480440809f7d00028c80460b9b08005013bfe800163591fc0066080174100117081100a0c50f00001082d0102c700010ced15000480801de1001560800c0813c7f001d5880181000053568a58802a27306c0014046b040034080184301e7a48026458c3800820800425976ddc80180800083080016f0c68dd002cac3a44000c08f4f5500001480220d70400054b436780084080011b0f0a50807808000670800191150ae1001408021af034eb88012aa3a64002803e0ac00601368e4000608e2c1300007880260dd174002408006ad0a4474817201ca400144,
  0x8017950d474880e6080144d1dad54800a0800151027c7880f211e48c01da083acd500007082080820cb70011a08150148d4000780800503507f3080260c298c002e6530b80030094f0930000188026080184d01084c8052080dea1005d188002082593900028c80100808e15002274809008003fb23259c802408009598480dc81881c91e400de08002d7242e0080a8080855d000a3080c057a790002e081a0cf000744801401bbd400340803d1900363c80ba1ba5f0007a0d3aa4008e080d343000540806c08005bf01213880146d844000b42be87802560808341015744807a080336b0004d881fc0805411004a408018080623b021f30808c0800a7b035d988076080048b016ecc80a208005ad0044288012080142100d5fc8080079c7c00c48d1c14016e02274000020814da3000fbc80580800b031356b4804a080015b04bd78804e080207701a30c808e0d95c000300800755008820827c08009c7008898808c,
  0x80074f51dee4801e36ab18001e0842a6900009c80960219000104c149c8019e037ea400240802f4102c20c8016142878009006e2680006080024b01aa54803c2b98b400080800f6700caac805e3e38380002080679100b69c800440000035f25348056158d20013e080136d00ea2c80f008372d7000184801c0d4544000c08002770ab384800601b3d8000c0802443000870801808008830374a08030507b400026157cb4000a08000ad080010760dce100d4080214f00600881d208001c1d606ec825a3bf42002b008001b7009900802a2b25dc000e14b9d0000a02e32c00780bf2ec0014256e7c005e0800da302ae28802a10ffa400681b5e24002408000fb020b0c808a080e419001f28803415f540022a0804db100197c80ae1fbbb0005e08960d10000248038044284002e0800977001b7880381c9eb800300956180028,
  0x80028d03d32c804208196e1000e70800e02be4c00662e0f7800300840bbf0001d8801e3a9ba400280396e4003008002770236f48018057a8c00f6022380000e340e4c003608073df004288800a02b55400500bdee4000a1f36b0001a0800443007c0c81e6080195b00181080dc080a8c10005288318082b69f000108801402962000700808159000840818e12439400e80279240126080429d004728809c080395b046950800ea8a9c4003c08c8d5300005c80347f6f5c00444d8bc400840ae4340018100002b080007109b68500040800ae50017048018048f84000208005c90a8118801801d9f8002a080015b0af7e4804e080949f00e4c880160817afd0000b4800208000350e471880700803b1b0094f8817a0800049080005919d94d003e08001df080035500f3c940a808008bf7711888060103f78002a080163906d31c82be0a9fb81000008807e04b0ec00541083340088,
  0x33a0402be3cd8800052260784001a080015b080033b037e89002a031a84002a0802c2f08fb0080100cc7e0003008000435dee80809c0340380012081b551000c84800c0809ded00098480180ccb940038080038f006904805a402aa80004a2b8b0009801b080003a080167509c114800c080d88f000474801e08013eb01a65883c0080055140e4f88018399f48001255524c009c0250a400381fcfe4003c081f733000ebc8012080005308f4e080844dd6c804a203168c010276f050003869f1600006d2b0cc000431ff2c001208166990007c8800802b8680022082c56700017480389b3da40036086ed2b000158801c0816d77002340801a08013af00223c8042065ff800100800125028488803c296490017c27f448003603f38c00280806e8100752480a4b75fcc00b8918e040224c1e2ec03f4,
  0xba71d000800808819003f708186080177b000cbc801c66cd74000e56e030005a089efb7000074804c03e85c004832b0a400480657e400c603a368002a0ee4dc0012080021d007f80809643c43400540467dc044c09b194005e08000d3125268805406a83000068147f40230080187d00596c80041cb8640012080fa970013388032072664003035bacc00ae07ca1800be08018c70a8b94802608024f7014e10806609cf44002e08071ad001788804a0be3cc0006080678005e1420a4000808000e301129c800a080014b11d0788032080045db3ad1c801e0370280004080445102a5a0801a28828c00220800d1f11e1e880a808002f503df0880aa01e1e400460f004800bc0ff14000840b92b8015008eac800402764f801ce0268bc00f6afec900134040c280156,
  0x82a725000bb88188b0654803d208002f900aa1480340804bbb0038dc803008000e332033480c6080042d080052f009001001805c9d0000c643cf800e0080299b004078800c0803f790308e0804808026dd00215080d2083c24d00010c801c08355b70005dc8086080610f0016d8807e3c8da400360800be15f4d0080280643b0006e08001eb0089ec802e08030d70008e880680347180004080210d020a6080480811dad0000f08048081c1ad000180805a18a2840006080005908001af0df2c10056085fce70001e4801022554c007808009e3053c6483b4656784033e08001250c5ea0802a0427ac000a08017c9000ca88012621474000e081ab01000428806c08025810ff4608016be99a4001408008f50b6c448184080033b13fbb480121054200002c75934001663249000921df08c000c4fa68c013e1ab688009001e1a8004208111d3000e6c8006d929b80010080016f0351d8800c,
  0x80038f0c8100807808000a708002d701a731000608055b10011ac804801ec6c00084fa35400161523b80026080543702f94480660d4da0001c080006b0337f8801a3ab23c0088085fcbf0001a48002080d20d002d20815a08065a50117b48234b8533c00020813ee5000980805408a4a59000068800a0803551077d3c803e0800c2f002af8806c30a850000c08001010c7d088036080fadf0029fc801001d6dc020603d24000ea08506830000348352115b1800260807105000334805208004b10484f8806c082268b0007808072080008b02052c808a0800e9534c7e8805008007d3034ce880a60800107080025102b6d5023c0803139000d84805408863c001808023bf00ac24801e08006473204508042d3f804005e08005516568b0808c032d58000a01cc2c001a080d8370034f0801c2110f8007e08001017b123c800608004ff08005d5005f11004e08000e50250ec803008071f50026ac802608056390048988010080006b05c4d88060,
  0x82f12b000104800408172e500066c806008006d300da34803c08015c50f67d48054080023b7e792c81520307d000780800481005b00807008125090002a080380800463009b50801e097acc008a08000b5080013705fc21000a14a33c001e080092fd08a50805c156a580444080074b1f74b082822432d4000a08003b901c2d880187931b8002a165c9c001e0807e2b0057a8803608157a50000e480063aae8000fc20dc18001a050464001e0831a0f0002c8802475e650006a08001cd4a397c802a3a5f18000c1190d0002c0800b997332b88130a0cc980062080003b1e38a48046080032915ac98800c0713d00012080007f080021d02b1c500545f85e4006e08008f51e70888060080010700ed08806408002598a87c080540801c2b017e98818e080035b246934822e419920049207068400120800a5700d8088016080007108001516afc5d00540802fd1010bfc807e0d12680014084d0590000a08070,
  0x8001cd0443a480d60800191046ea8801808005d5006f488068080127100218881a20804d0f0015548002080e2cd0002908048455f800024080bafd0009388058080135d034188800c02a3f0002a392814000608008ad029070800c0811e930048a8802a08007cda018bc803e029a58004e01b62c01fe08082310022f084a208003b303ad34818c08006491b2f1c803c080335b094a948056080081508a07080180800eb71d20a08036080524b0028fc801e0842f43000098808e080017500d3a480140802c93070fe48036083a7a100032880240800407044d40800405c898004a0800e570ccb24802a5c9ef000400363900018081e1ed000660801809fff0025a08023f3016e74800608064f7009830803a0801c8d00246c801a6fb2a8007e0837bd30000dc80120806db10045e8800a100003569e784809008d3cb50000248138080017f080062b00a68d000e74a938000a640194000e049f580070080013708007db0136f9004e0931ec0080,
  0x3cc87c04580aecc400821bddb8017602d2d401b4b5b744005608000610800119028e89003a08056ff020b2c802a080ac0017407480800080905203000028804e027b5c00286f9a4400360800d3d0a2db0802608028310127b48004080009503c684800e380000273d330c018080049d0131b0802e02af0c000e4f4a38002a08007cf00aa6c8046065238057e08004450124e480ac08003df01026c80440803653001d7480e807da840002816c8800e408483c500020080340800ac10033d880ea080345500048c800e0afd38001c080067f002a3080200800773007af08010080048100b2b080502585900040021bd000080800059050aa08076101604006e08000a708001f701dd99000604406c001208791930000388064bb7fa001406568600028081c14d0010b086d8081fdf30007e0800608004690088a4802a085b37f0000c0803e0841d1d0000448024082c06b00080c803c,
  0x1b3c9000d40aee9cd00000880129eb96c00484010240672080020b3a70b080ea01fafc00ac0202ec0020059404007602c08801d009ba080006045d6c001601d34000060804ce100f9cc807e0800a49074a48804e08052090014ac801208002390163c8800e0236ec00100800fef3fd7ac802602dc50003c08079730002c8802a0a3b4c005e082481d000108805001adb8007608000710362c481aa54331803b008a81bd00009880de3301f4006c08033eb00455c801608085cd0003d88132080489b00dfd4821208001b111d320808208013570354e480480805125017634800c0800f7f002acc80300204b400120800161031a10800e0800185080033703cea50006081520b001e28800c08003fd00e410800612610400060856f210000588036081d0ff000f3480065c4da000221a745c002a303018002a080244300221480a81480d400440800ac10046e48130,
  0x800b150024d08012082f87b00005c800a08000c1080028d083b69003008001c90b3cb8800e08011fb02855c801c72eb2c00b601ad58001e08008411c4e34805408113dd00151c80480a026150000148036629798005a0800905598acc80600800b5100cfbc80160800a670943c8800c08073ab000e4080c6074c4c001e1d2cc8000c080015b080030100a7a100300451800080132680003408bed33000018802608008c300391c80640861bb30001a480b408229790008ac81d408005b30dc7c4848c43548c0012082bad7000168803e033704009608000b34b93108028080019909f0c08012080f8650004ec801e19302000e409f16800360838d4000201a2280024a39120001e080b56f00035c804e0802f4d00b07880040800cc703c600801a8cf504002871e254002a0801475020e68800ec46ab4000605f500001608b35c006208020c5032050806601f93400061172980004,
  0x80428900ef708080080035f08006410064f100520800d0f1fd52c8008082b855000064800c12fd3400660802849006bd8801c080013d030e40802a0723fc0036028800000e081e5270003dc802e07027806c2b490a400b808228bb00105c80020800e3b005c508058128b20005a0ffd8c009c32538c00140800529002f9c8052036ee80018039d680006080041b00b43c807a29b2c8001c080002b08001bb084e41003c080486b003d68807a01d5540012080008b1e4e70806c08015c1035248802a080608501d27c802a0800c2f2fc81080581fe000001e13dbd4004e08021fb049608803e080083f01183c8084bc30ec001008001c9013b54804208000bf0453008006091f8c000c080074f0be2b48020080c1cd000634801c080457d00093c80bc08016b500382c80400801b59078ad4801878498c002a051d380108afc54800ccdd82c0003c24ee680686080580f0007fc8006,
  0x802ab900b5ac804c08075890165cc800c303fcc024610147801a608000674037d4815a10d0880050026228003c0800269337340803c4a69d80034080b07d00036080380cdd30003c0805cc9009418800408000c108c0d080840883c870000488030030d38013e02f9f401c40800cbb018bbc80240800251080059500f52d0046080033b08003a9006211002008069df0025308064080016100a398800808024cb00357880481a17d8001e08008dd005c6c803a5654e802300801d890181e88054080067f002630801208001910107d4809407866c00060800251008f58801202d51c001201aa9001221644dc01f2315b6802160800869378d94824c0801f8500f9c4800a14c0d0001823e680001203fb04006c080215f00099c805aa02d50002c71352800460e939400b0080006b09fca4805e5873d0005a0800acf0045fc801e080006b076aa080260446bc0082,
  0x80588d02bf5c805c080050b00772c80ac06bd9c000608002330e3c10802a0354fc00300917b7b00003c803c080427d01665c8026384b48005a083f9eb0000a48042080083303aae0804206f4dc012a08005654bb8f880b60800ab50047a4802814df0c003e0801e4f01963080de08008e10098b4801c082f62d0001148042080047f006cd8825208000e505430c804e083b79d000078802a05b1f400920801d7505452080180806727000310801c6e99e8000e0a924400640801e1300725480c601e0a8004e08001dfb113a48008952934002277c6880020080032b08004bd004f4903f008058bd0004788024084a4cb0003d0802e081f3cf0000fc802c07d944000c08054d102d1548030177bb40034091f73700003c804a08004270120088258098c98004c08005cb0030c0800243fa840016085ad000300815c1f00057080c6613d34001805778c0056080011b08004d501c139001c87c8d000fe,
  0x801951000c54816808030370365f480740803edb000e44824c082d5e700066484441348fc019ec5850800101dcc5800120801df9028e0c80240800779006c6c800e080115f16e70080460558e400061f4bf8001e0801c2d000d8c8002adcca800520813caf00123c8012019e60005401e9a8003804daf8000c08263b1000cb080280828ec700012080a81de890001e08001fd3abc54810e08000970e81e8804ed86d74000e5b8e800028085b139000030806608005bf01f704802c0ae284000408271cf0007a4800c0752dc006c0803b9b00aaf4805008323150000bc80063bfcf80052080006502ccf480ea33cff0004a080150b002a8c81620261e80046305c4c02ba080033d159668802808011d10f025880300805fcf003a38805ab9801401580d43d400d808024c500e46480d8291a7c003a082b98b000330806608004250e7bdc807408001010ac1848208,
  0x3890780016d23d74001e0fe280001ed9f94400060d87f8010a08303070001ac80d60801f490cd038808408006fb07e450800c027be80026080007108000b5035585001608001151193a0c00c088518900004880326213dc003c082a985000914803c080048b113e1c803611ecd8002e32d6b4006e080139f054b90805e0800737008394806808016bd000a548006059248004008c0d5700004881642058d0006005d1f0006410a6b8047c080015d037e508024080dea70019188054021680002408002ab0081b8814402455002e60826ec0042080006b031920800c08019a9005aa880061949640074160a2400040801d9900ad04803c21615c0006082317f0004f880184d6478002008014a1002a0880220800e1d005d9c80780810cd500089480ce7551e8001608008e1004134800808014211f7df48034080059900ae3c8092712c4000420803be100c2e48040,
  0x548024000605810800100802dc503c078836808032cf0006e8802aa62f7400120800071077f50803008029e30b92d080e808005299af7a08096278a2401280330bc007c08683bd0001d4800665b9200032080187f00092c8082304488000e08009ef01619c80120f0fc800160800047080036d079105003008015cd0ea45c8036080037708004fd005101004208001b1063d44803e081522d00020080060808963000904802a7495a0005a1318ac03340800b99014a3c814a081c06f0004b080080802add026960804c1346e80072020a9c045c07149c0008080092f0893748064c5b91400240800251656de48018080017b08006f700c4750056099670006008021d71363d080720f716c00242cc1f40054b8191400700805707000294800802183c002a0285c80034084549f00009080480568e000140963b8003a214434013402f38c02500800a8b0641ac83aa,
  0x7dd2400181547ac009e60af18004e080352d0009ac8006140ba0001c0800923057108801486e880000c04b27800060573dc001608001993c3c908066087b17b00006c80ce08014cb03eaf8805408000df08006fb018aa100b2080008901a7b4817008000530e7e8c8028084881700003c8008080048b03319c805a11f8b80084080064d064b40805e0802737000a2c82f43baf24019208000ad0dc3c8834eb466cc004238a37800140801d990049d0801c0800d8700b0288002080106900358c80063ba03800940866d1b000240804a08003b900d43c808804032c0024a18f2c0062082763500007080ba0802363006e0c8024080360700043480360860be30001a8808208002d70f2c04801a02a950013601e5f40056078a2800d0b24ad8010e0816087000fcc802a29c958016a3c68fc006605b40801480808ebd00148880b60802a8b004b7c802e080060d26df908026,
  0x1b418800540a2390003008002e76abf3080800826b670000708084bf74a801420805dd700144c8060151f74001408008c30298fc803c0805b0f00437c802e07fa280006080017b08003fd01926d00800804243000afc802e08013f300252087d6080115f006374800c20a59c0006c478d0000a0800223235a34800c0801337208f1480021bc3e0008808015bb039090801e0800cb31194fc80180800be909eb5c8002080305b01166080360881fb300001c8052080002b0800097501f91003608003a935d3b4806c0800f4f00984c80120801517002b98803c26bbf00144080d0c100586880380c23a8006c080005308003550aaba10006691844001808798bb0000c4809a080059300abf0804808319c7000060803808013eb042c7080460803c4304662c8036080111500535882ba0804e3500b4ec80e20804453000fc081ec0d9f0802646ddd60003e11d4dc006c0813dc50032a4806603e480007613d73c001208003590c61b0813e,
  0x83bfff0000c480fa0800f7f00b0d0805608039010346cc80e2021660005c08027c100af1881e60801c4b0043f4804cb93064000e2b6408002a02c2cc04440803a6302bf948174080cb35001eec803c0805a4d00115c800a08040910015d880060801bf70588cc802a2ae4a800020800eb90012ec802e0274980030078b88007e8c5b24007e08000ad0f9d8080b608003fb005da4810008006a32474dc809219e59000428b4174000407bfcc000e10742800a608096c1001224804e5cf4600032080195b003b8480e80823a0d0000fc80ba0a840800320a9ed40022080044fc8aed0809607e594008a0231f0045e0800059080060d040a9d0126080470f007d38816cdda5d0003e24331c00180b7964001c080041b0347f4808c0837ee500004c804838098400e208002ef0e3b208026080e92d000454802413f0f4005808058ab002dcc8030080067905ad5c8012,
  0x6304c80002bb5bfc0052073f80002a08e7fcd0000248050084d4f7000074808a03c178018c08010690e6660849e080010f44672c8016080009708001a5023ce90002699d840042080083f37b1d0804808035bf0025a0825e080738d000cd48088080189b00285c80440a2a34002e080281f052a10800e4915dc00580801f0d0b5194803001e2f4005a01a850007e0800c8900255c802c9fb4ac005274da3800f008010f30325c880e0080f7cf00017880402fd79800560806f83000574800a08000490ddbc8807408004a9006a9080781a342001f803eef00076080587300315c80a208000df08001850301810030080102b022e608044080007f0800313021f99006603043c0160080032932efa48384294324011c3f3854002a0a2148001c080002b84dec080027107140028080003d08000fb04ea5d0018d2e0640042cfd75800329ee634000c0800959080114806a14be480032,
  0x800b890085408054080118120a38880180800e2700177880341e9180017a08018d700feac8380037a5c011a080021d7ee9d8803c0801f4b000e60805e0859ccf0000fc8042080030183f9a0804e080122902bd9480cc0242040008233c1400520804d83000978817c08083a7010340805a0801499002074802a0d5d48002e08062dd00a9ec800e0802aeb0005c0803a02dbdc00142c334400062e4ab800040867d1100009080e411bdb800080805047012c0880b808117ad0002b8803e080102b226d3c80b8080038f00ae3c8566080178d00a0f0809a08454c004e0800599052a40805a0809d3d0004bc809e0800cbb001810801c0800013aee74881b0086358000295c3fc001008248d10009fc802a126240000805a31000100343b000360350c40084080a3090080ac802c07a3a4006418f8f4003608002f90800469009e11006e02c1d4000a0872887000060800e0230ec002e,
  0x80bd1d0002648042080007f4ada80801806ae90005008202bb00011080d0080075151759081920800641004a7c81260800d8b640c2080140806593000f5880540800101080020900ee3100a0080121f00e0d08120981ed0012c0857d570001688014080009508003d1035e31000c08022a3003e68800c08001c103e66080ae9a181c00040810bd700144c800201d6d8001208000ef037f348048080101f00632c833c0804b650005bc815a90a6f80096087b28d0000248002080b5df000578805208020ab08c274801e080083303a5d88044080013907b34080225502fc00560801a2f00145080540aa23ef00000880180800a49008f18804008008513c6048817408000c1077a3080500282b0005a45cb540012093868004c0c2b8000380800c9102a590812a6c029400f2080014b080016f01449900ba169b9400700804e5f003f54806c052b840002715da800c418852000200800a61002da0800a080006dc862d4805a0800397080061100ba19002c,
  0x344f680070d1680800bc080015d1a1f80815c03bd9803d808000ef08000fb09f20900307560e8017a080128f00f61c80840801565002abc805408006fd008d1c8006074518003408000bf05d0608066ced594003063c12c006cc3b61c00120801a210009188024058bf00036080091d003fcc803c027fe4003608004e10062a0800c0388680018104268002408046df0010b0806c0802bfd004ea88012493dc4005008021c10029a4809a0877c4d00018080740bb9b8000c0800119023d80830c08000c508001d3018de903f0228f58000a0806f3d005e74804808124bd000c0c800809c52c00ae080485900bd98801008005f31fe70880f20806faf00a13c806a032d60010a04094c0022080a17500bfe8808c081077d0006d0800a44bfa40020080010102220480228d78a8002408001f7069e10802a0819dd70001448030080de9d0003fc80260800599002f508016080d1d5000ec48090,
  0x7078801b8080a86d00278884a808058150045788030085f4f500025880360e0bd40032081cde7000b488010080804b001c9880320829c9f000ba48030092d2c001e08002d7006d2880d2080d9f70007fc807208059d10002b08028178da000120807ba900acbc812c08d480700003c80540935dc00320420f8004e08119ad00056c808e03c8a0000e08017b900a57c8022080008b080017b01b181001a0f62a4002a08000611e3ef88054a02470009a6d11b4005008216890005cc82e619d070043a08000d308001df0ea43d00240804a5d000b8480700801e07005b2c805c1e0c7c002e0801e7100390080020801b4700382c801c08110e3000534807e2644c800b04f2608002a027fac00600801a170fa06c80a2080d463000550803c08007517a28f88082080092300eb8c802a08006f70036c08008143570008e08002b30259448012575df0000c08001eb4f31288024c309900006491a0c0056,
  0x801537088e6081320800c31062a84805c17ac3401aa3049d000420804b77000994806022810c00183dbdac005e61af40002c027658001008335800849feac00030080038f08004fd00c5a10024081f213001728805a027f54003258d080005e56e40400328261e0020a080015d080042701070d00c00237f403b408021e9000dfc801835ba54006a100002b1177e0804a127e14001e0802e9d001b708058080434f0031208024100008b6e95f880540800cb5130950801e080094d0793a48060180003b4c75a4805006408400340806b0500e5748066075ae000420ea33c0024484164005408ef2eb00005481bc2f8ecc007a08096e5007b408004ddff280042080062fcce1e4804a0800f530081208010029100007e0801ea1004b3c8054171e940032080bbcf000e98800acafb54002c508654005e080fe5f00015080624027340082,
  0x80368f0005a0804e08003770744fc80980ee5ac000c081237f0000c48012223328009a0804955000b6480240825baf0000b481860800905007ad0801408000490800059090e990028202f38013a1b062c00220f3d200074081f33f00041880100814e1b000258801803604800fe08007b5010034801e08043af02a8b08016080ec7b000654806e042338005408009ad07e4c0843e081825d00058c8148080069d0486248032080247907b470804c080316d00be98804e08bc60300008480260800935020f30802a08092e7001d6c800a08b30d10000188002255c040046081b5f900019880cc0800071066cc08074036188002e080039799c03c800e0803f3d0221208010021fc0008c0804a03001ec8807c080107b00a6b0802c53f768007c08008c3001ce0815e0801181071f2c80820268200038080b30900aed081065ab07c03d82be50400300801c8b00b214803e08016d9004048800a02222400680800d0f0017ec806a,
  0xa032c001e080d7fb0018a88020080020b214198802a0c071c003c677af4003a0806e81000258803211dab400120801247012440800621c65c005804602c00120800137080013d03a3e1001e080dd23000bf4808008030c70176148202080001716872081220862e4020808092f30061ec80120803517000ac880cc02f6d0024008005db8bb690806e0803581000ab480183c1c24009a139a1000328a1d8c00040801c2d00c39c8014080dd150057dc806a1ceac8011a082957b000294809e084a28004208032ed0006dc800a0802b3f002820801a63e9e4000c5907bc007608005510c3438802607580c00220ac27800086b5418003c514cd000720280ac00461250a000ce0bde0c00d008009ef6a578c80aa22db100054080080f002d88816e0f0304024a08016cf288a08829a0da21400480d10ac00080803f8b02795c8082,
  0x800d8d0838a4800208d170002203414c0032022fb800220800bdd09b28c80080802149015f7c801e08002a1379f88801c0801393005e8080200800a9701bbc0801825d17000125594bc00c008003c7004dfc807608020b105d78080380f6eb000600dc210000608021a10a68c4806608cb65d00003880840801ad50075508028083c52100006080cc082326d00010880326676fc01aa080023b00917080f6080207d0072ec80780800e2f2db11c80220800407232950804a08230d100014c805e40e420001ad80c8c00160800161a4d300800802c2100036080e363003dc48016179598001201d3dc0078080254f000714801e080727f003c488102100025f03e364805c086810d00002c84ae2d4dd00008080061f030d608064c5290800f008024c50f229882e40375b00052685d94003608090e9005ca080120804d1b018ad48008080724301d63c805408038a7003f64801008018fd000a148030,
  0x105728004c0800751003fc080081f3df00042080151700301c801e0804be3005150804c23692800627fd34400be0804f870040c8807e08034c900276c801a063038003c7b09d0062a2ea62400ea12df5800a6080aabf00c0b4801408306f700038c8046080067f0d9c98803e080003b0549d480462a60c0009608000c7080020905d085000c080051102b98c80ba08006df069f18800e080038f367f1c8046653760000c112b48005a080085d018d74801831bc3c00200921d45000014808403119c00780383fc002a0802a97001738803a08000c112e16c80080cb78c003a080151f0199208018041a3000480800ae50046e0801478cae8002408001f709b2d0803c08045c7009a88807c08005ab270fc0808c0808e9100ad18803a08008ef31380c805a3f9f000012030804005a41b7e80192607efc05760800a4909db488168080db310018d8800e029cbc001c,
  0x802f750039d880320e22bc01780b213403560800347024e38810608262c001e080008b0cd140802a0a8c2400260801df9021520803008006fb010b408016080017f03f804800208106c9000fb0802e0323c4002c3675d40088080018501f1c48128023cec01b4080178d03e4cc804808d92af00008480202194940078131224015c080569b0005fc8132080808d00bbe88096080647501786c8138080020b46bdc4803c08000b5022a24803a0800a934bf330803c033528004831a628004831f458002616a2c40040080b05100015c80140800035080019944442500ee03e448001e08199ff0006b4800208002510638488088080024b08006a100d9f9007208157e50000cc80f00817d2900063c8344080028d080030100637500ae0517f0011201c80c002a037b18008608039af0009d4801c08002cf00b2ec802a084b7070000c0807208003c71576a4800cc86d9c0122080288109e980803a08000ef038544801a,
  0x801655005a9080260f8c9c002a08020270046d08018bc46a000a088e7e0003ecb6ccc004e0803e33000f5880520f1d4c00a22b0fe00008109cd0007c1bea780056080280d032974802208011a500244880680ba1e800480800a21059d088154055aa0011cadf49800540800d5510ff00800a5e61dc00900806a37001e9c8030431994001e080008308001255c3551004a040fe40076080087119a7f0807854b1c001e60d0ca4033008021dd007704811408047710004ec809e0803d3f00c8b0802a28ee5c00487c2f74005a08027e30005f8802a08020b1000ddc806408002cf02f6f4801214617800b056e8f80066080cd6700067c80906911740114080016102c4ac80d20803c5b001cc0806401b288000808003cb051208800408000e903b0a0801e082527d000e6480b00808f230035a4804804caa4003a080059f14cac0815e05173c00be,
  0x80089fb2ca648044b2dee40016603f60034a45ad0c008805978400b003e77c002e08000e50800251098941001ec9d344000e0569d8001e3fe8fc004c1967ac005416509c04e6080013d057ea0805a0807b9b0027fc80324f7c680006080078b00244c802e0801951012de0808c08003f1007b98801e081e92f00053c80280800fa716f9a4803601cdd0000e04b5e40066084058004008041590016c8802650c48c000c0801949244d8c80180800e59254084802a080006548f94080524fe60c009c081fbfb00039c821605daf800561175bc000c0869d4001e080049d007468801808006d901733880180809bcb0008c880960800167080020b035325005e04c8f002cc08918b300006881ba01f6bc02a2045d6000900800d872ca800800a5ddd9400060806dcd00f12080143f04d8001c055380000cd9918800089f8f780034,
  0x800e5731dbac801c023484003608001bb093d20800c05ad68001e08021a10eee5480560807ead00c3a0804e080365907433c80060812f830001a8801808001f3009508804608014e30071f4802412be14038a080052f999120847c0c32480010020d48012093f888001208002e379ded480cc1317240038cfedc4000408001250fd7f480740814ae9000adc802a08003a900a3b880600800d8b3026488066080943f00887c800408000e9030e3480300941f4001abbbcb0000a08016a92648948002080070977c248801c080028d51222080200876a350000a080cc14d9c802880832b3f00042882c20820f8300006c829a08000118e3e008006080191509036c8014080d84d003764801e067390003a0b463c002a080068314b7e8802c08001250182b0806c0800dc941b0d8800608001b700b974802e66f510009c0800043048a08805a08002d7007d6480300804dc900d5b480200800a8500517c80181fa3440010,
  0x8166af0019e4802a1a4368001c08859c9000030800801b3a0033c08108cd0015388222080804b000754823a080021d1277f080e408bf58007e0800e3b0117ac80b885218c001a16431800040822acf0000c08030080145900b9a081044119c80076080068301a8d48024080661d002c94805a024870003c080521b03364880304e65b800240801ae3154590800c08000bf1ecbe8803047bc9800540800841034fb0801e01b83400500801597002b7c801632fe980062086b51f000034803a08008c30f537080863d4abc001c0800059080013703b16d00780808e7300078c802008012cd00118c800a080007f949a28818e08005fb00a864860a08012230484c8802a7ddda40002080026b01006080b2080003b080049d05337d00800370c400240802acd00415c804229eaf000340b6a7800e40800083080008915ae0100c6c6bf34001408019fd06bffc804c7a87ac001a3563800018080468b008cb08006,
  0x4d36400c80e149c06880801ee3002154803008002e7558bc4808c08091c100305c8048080062f00ad1480fa6a4fe8001e08002f918419480020805171000c288012225034003408019971dd8048026ca7f30000c1214f800040813e91000750801a080202d05a2cc801201e368009408044db002df080264215c4005a0a0250005201f4640048080032b12b49c807e037e0000a40668a80178193758000208004439b6aa4803c08694e10001f480c0066a540064080052720a84c811a03a47007b80802dd303e4e0800a080008b08001b703672d000c080013903dd7c8020155a1c005e08009f507a8f8802a08000e908003b9043b85005c087ffbd00005c801c081fe3d000e4c8014071d04001e08000bf029270802204c56c00125effc80002080b8a5002b9c80900444dc000a0802aeb006c9080146a17f8005208002bd0062ac8008062aa40084080305900d55c8048,
  0x4afbf800180802203021c4880060802b69055e6cc042080571f0016c8800608000d305517c80500823a5b00008c800a0800dd30118c880c8180cb8001c18c750001a039874001e100007118d780801e1d16dc007e0800c830014788046456b04000e3bd46000540801795001948807c0801525003f00803c9c43f800060801733028ddc802a0800167447618870a7896ec023a060aa000164e5c4c000e0806ef9000f3880160815a0d0000b480bc084a6170003f4801608001f3072678801810000171c5eb8800e0867bc001086373c00240800cfb015dec804808080ff00d0148024080208906021c80660804903006bd0803e08217810000d48012dc609000040801d1b000d38803208062ad0003a480182fc5fc00dc91a6ac002a08288490000788018098c58001208a1da9000024801e01b228003e03c43c004c0805e8b007314802c01bd3400a80813e31000d7c810c,
  0x80016f02d35c804608013bb2315b8800c08006bb0087c08038095188f0000108034082065100025880120bf844001e28a538007a082f41700008c80ee080b37700145880e00800d55005d68823a8403bc013e06f42803f641086c00d2afc8f8002e08016d300a4c4801803387c0068080095900d51480480806283003d0480520b0358006c0e2d100062102bbc0022080037749a3288066080056503e3948042080044f2245988084dda9300024a3ae68003c302010007e0800a670312fc80125681d00038024ce00022bf718c002a76a47800740808bff00032083362d7ba40106080c9d90001c8806e06d4cc00a642edc0008608001a301b524804e0801885021a58818c0800d13003680821408002a102cf88808a0cbd84001e0813747000f48805c0800377021f70803c16a918003a23bf5c001e08000650800151025129005a080065300c54c801e,
  0x80022d016f00800a7e939c0018086495700006c8066081a4e3001d10800e0801c4f00091c801e0800551006538800a0866e53000054802c09e33c0082093cc27000018805c08b97005c80867bd10001e0827e0faa2c000a0800199012c908036080de61006e7c80560afce80054080807700e770804202c40400820801bd1041568801808013f904a7488008080173305d868800c080ce930044308058080067f067980804a08008db0183ac80061070200016944d84002408376030004a48036080011b080029500f3010020080105100b240800a08001750d1f7c800808178df0000a4801c0802c59003b4c804831f02c00380810a03000af480e2080048b013320831e05073c04b0063e7c000208001eb2c6e00807e2d0ab4007222a9600030080006b0718c080242bc1f800720809f05000be4807e29e648001008015170021a880180f6618001a082734f0005448046080560f001a288054080609d001620803e,
  0x1cf4c007863cfdc002e37cb78000207e2fc0040080534b00078c808c030c2c00882eda240110080013900df6c84ae77b32000ae2b854c0032080a745008060803c0801c4b0022588046080003b0800167048c8500180cdb24001e350a300002080089f5498cc80181803ac00104046c40002080dfa3000188803c08000b31065e08238080006d25b3908062a97fe4003c38332400180800db7003f74806a080144d001fb08006084da1f0000e480120800427011880806008006a15c58c0803c9a2a98001811b8a800428ce29c06c8334e0400040802d610237fc805008001d3080049300c34d0064080cb59003e4c8014c0f424000c080012500cb0c802803bfc400020800c8900740080d00800d7900df20808c0800035b1cc68803a08008290deda48038081534d000cac80ba08000952d9fb080220801c2b01017c8116272d80000a52bdec004208085d3000c488074,
  0x4369a400240d7bec003208006cd00b26080240802bf300336880340774f00012080042d008b748066056dc0002408011d7002ce88006080238f064c5c80680829c2900005c802e080003d7b1bc08114ad21b8006c05694000380803eb90003b0802208014bd2678c480b00eed5c0024080010f08002ef02fbfd00b402ef7c001608010b100ac5080a80808aa300258080360801a4d00d6a4801e080a87d0004688008080003b0dc05880062de66c00281e4cec00ce1f2730003c0805f5700ab38804635a66c0044080607300056c800c0800137565dd4818c08005c9011fe480dc08008f5007e54824e0599c000ea0802cb704eb148100080059f1273d480980800f5b03dbc4808208022390031988008080015105f70880222edcac008a77289000120fb43c003c3147b4000e0800f47084488809c080b46b0029e080de080abaf00c34480821030e0003e69d54c001c081aed300105c808c,
  0x81b59f001d7c802c08118c7000224803a08021a104b348804408000c51958b08018080232903f62080700800115048840802c30dc18003408000a70800517020581000e0809ff5000bd480120deac000249e7e08009ab5fe6c00020801087003bc080f47b286801b00801fe10025f880e0080f0a9000d888424063a5000120815749002874801a080091d01b3888018034fb800580209b8004408059030096b0804808001fd0ef42080765e9254000c081f7d70000b4801418b56400186289ac002408003d702d7e4805a080bb1f001ce88040148e780056080038b6e2abc81740d11940084730bc400a8a4543c004e0800af1062d4080400c30c00120252000004462022800220201cc0042080a3b70011d0800c815d78006c257c40000c0802911001a88804808008213ce5c880323af25c01e608009a9018c6883a00809b6f0005e880e6080ad3f0015948028,
  0x8000d308001250ad9e900d208328a500024c818c05dcb4023a0800ab5078ca88002080686b0048ac802e0801e95095b68800e080368b00064c80065551f0006021a010009a1d2254006808000bf0633a4800c594efc00181b0bcc002a08001e7029770801e08005cf037ab4801e0802501007508802a080352d00365c803a29469000c0080002f080003b0a0bf1003e08102370021448088990bc4013a08005adc09f5081087d5ca0009a08023c50012548044046ce400ac245cc4005006eaf403c6080014b08004d500bda1010808047bf045350803c0807b9b00b4688034080be15000930801a08125f50000dc80280805c0b00201c80544d65a40042d956c0004408000e5080023b01d60900a60800b570afbfc80600800017080006d681bf5002c0875cd70000ac80ee080493d002e08807a0433c401de080017b04195880b405a360006008004e10376208038023510005e080011b01a81480c0080eabb00012c808a0800e71032b20801e,
  0x34eb4c001a6c13c0009401b1f80008080029500f848803008003a903e678802a440674000a0802bbd000b40803616193400d2080028327bd3080620812af90025f48064a0902c0044082ab4005e04a82000060800e8f0c5e2c8026080041b07ef3880060800b030a6f9c80360801a03008a50802e08003b3028554c0240802e570004ec8026022de0009c081c6690008c885b0c690a80104a3d68000300802327001820803604277c003008003df0093bc804626392800e403cc00000e18c73c0046080011900e23880383dc168007841fc18004c08001e7011fa08044080e3ff000e188034080018d34b0908026081cedd000a1c8030080025f2d0604800408566290001148036081a245000c908014320738010e080195b08cf6c805208005295fa9d88044991ee0002a08046b100085c802263fd68012608168e30002dc8138080114543c344830209db980040,
  0x15046c001e311e9000de080065300e024801829b5f4004cd1390400500803037031e5c809608018a70533e081fe3c4cf402ee08036110010b880220801cc900084c8054080b0150016d4805611b150004c083cf3b0000788012189dec000e0813b8f002e4880162bcfec00080801ead011fa48010080016f07f0748054080026b008664808a083f40002c0800bc30039288082091eda5000024808c0800dd30067c4816e06491000e8080030120d4e0806c0800313621d0880200805d47017e7880280e40a8002a082cd3b000084800e0de9c8001008000b50257e88018080123111a1f8803c01cc80005402f808004211a03c003245faf0000a083259d000204801ab6d038001e0321ec0186080cf89002aa080960823cfb00032c8022127a70001806b64000b6080e25b0019fc803a0801fe7004020839e12ead402f803345c0192d53090004e,
  0x1a0b04015c0800da3003274864c081c645001104822a0801e490451c08004029fe80062081580f00152c803a08002a104d400801e031be4005a08000e9080025f0156f1003808d9c4f00002080068a43b4000a08000d39c79808044b19c58003608045c702a584800a081b6d3001f98800608033070043a4802cc6f80c001c081c279000ec4802a0823ac50000a8801a53fa44002a0800029d34000804608051cb016314802c08226f100040c80fa0823c59000138822e060fe401ca0800fa301dc6880fa081f9f9000a14813e080033d1ade2881c2dd21640038080af8b001f248012080ec7b0003d0803c0b6f4b500000881e00f0808000c4af8a000120800eb7001d0c803c7db364001c080011934d76c803e0801247001ed0802a6f3eb400308239ac000a110cb8000c75a1d000061add4400260800b29013898800a20859c00c80800f2900605c81b40802a5f00a5cc817a08006110486788056,
  0x80025704d2e0801e080614b002e44805a080283d009cf08036080051b0139748038080018d0163ac8018080302300f404801208086b3006400800c0816361001048811a080201b0589cc80c40b2d7c00c02c9334005008638ab00004c8016080069d03fc6080c6084d519000144800c080065b01311c80080e2304003c030fbc000a080016108001eb015961000245420400360800a491ccf1080060801fbb00846480a608022bd000bb88026080141b000cf48048210a840022a1a5e8001a54b17c01300800a7f00303c81760803059004fe88040a113d8034821bfb802ee7d02d4000c080055d0dfbfc8012dad030000c0800841013fc8802c54f7a0003c08009430042f880160800115015aa4809805343400061d8b40000c08000c70d2578800a080046300972c801406b77400485e675c003a08001df07bc78803208007eb01249480360a96e8002208006ad009d5c802c08008f51da2ec800c,
  0xda2e0001a0c967c001008018b30b6bd480300800c61016c1480426630180054080017505e2c0805a08007cd01e9b481823d51480028080eb810032588006080403103d824802602672000040800c7717b5788062080064794ddec80280800119080044900e22d001808011e7000d8c80b008000891695a4800a080031d03b6a0801208001672234dc80ec314c5405ce0297480008026758000ca5ffa0001c866ad8003c27483000200a68b0000410000677004e880180801c2d007398801403c310000684deac0064080730300096c80c208018d7007018819e52294400100803cbf00bf4c800208003a921405880528ca8c4007ad39fc00234a6a46800340c6b10006c19a7d8000c08004ff1fba80800e3182cc007e0d3dd8001c576270005401e1c8007808a9aed000018806008003376d3fc88110087c5250000c882b008088510007c8821c,
  0x11a4d8004c53fa30006e080011b0c3d4c81060805cc3002f58804e08008e90352ec80a2080082112928880e01811f800540805d3d000b60806025bd60004e0267a4002830c9e4002a0801025010560805408012530e22d882fc080040f01d8c0803c0801c331569e880120a2c841000014805e0800ec30697c88036024f9c01a4085dcbb00024c802a080008303066082f603ed3400d6093eb1b0000188008080061f16bbd8801c080100f2a69008002074284000c08001990aa194803008a819f000064804608003b937a6b8805a080138701f284801ed75848002a058c740012080017b8b2450805c416d68009c89eb20004206578c002408008bf048634804069fdbc00120805945002250801a08006df4de0fc807e72bc0005408f6080010811725000b4b49cc8001608004a3002ff48008082cf7b000074807678096000508b484000b834cef00018,
  0x48fb00010578370003c08027b300b2988008047ed8000608003a9b93b6480be080705100ba60807408006651c4cd880dc080006511d780802a0801f3900ebec80620a55c800485efa7800a2ccf61c00640800c0b0088bc80b0084345d000424802890c1bc021608017cb1c0fb0846808006cd02736080560803a1300045480640802c57000b1c805c08309190001048036081208300035880122935540028080091d03b334802404d4e400680200fc001201ede800540800089080022d01fab100540829ce1000098807008007450070f8800c0e34f0003e084fff3000034800a080047f09f900803c08011a700196880361a8fd4007a1a33f8008e08107a1000c0c808c080727700290c80782f79f4008e01e738000e0801cc91cfbbc800603a1c00030080055d01262080960bbfc400a80a3f84037e04a25800a60800d3d001b6c80020802881005d288070080364d07af888008,
  0x86461f00003c80020802f6f02291880700808af5007b78804e080018d080060701115502580804a8f00042c82d8d3c3f400b401a39c0012082b82f0004d0802808009a300b70080a219512c00680806113005524821c1d4a2400600820d010007e480f4cf1224002642d7c00058080201d004650802050b2500028090480007e08014d5007be4802008003d7438c44800412c08400181245b400380d49b400461ae0b00054080cd51001cf880560804cf100157480881d1d5c002a080065584004880300800ffd3f41e880300800a970098b8801e35969400680801d5d003f6482f8081c6d500015c80c808068ef001474803a0808dad001248812e7c219c0574080351d004e24802a04740000200820cdb00074080061ac09c005e080099b029d1880140805a670077f0803408015f7009798800e0801b47004b94802202bb48001a05b54c000a080cf5f004440801a02354c001e,
  0x5d98ac003c0800f070b0c7c8008080052700e62480780801aad0026b480240528ec001e275390001031c89000380564a0001c0805c51000d6880ea7896540062080025f0ef65080301f8670002ecd18a400320490f0001e1d2c7c00462189e8001208001011e10bc8014080285b0164b48052021828003889b4a8000c0a4f041000010803c4b3f38003c080018d5cb6c080121011d400ca106cf8024c080160926e8f0810808002b300afe080aa09b8c4000405c8ec0042080021d03e400837a084ee1d000044802208004a300ba7881328eb32400360800f0d0024d880f00c5928002a08159ad00120c80660987da500001880260800029080044913237500480823b4900097c80248c7cbc002a066080006608000a34097a4802a08031ff03a06080180801b310009d080246a89c80118852e58000e08186250004ac801e1417a00052,
  0x547b8000acef7fc001e167f88003208009231d1a3c801602c328003008017ff0056b8801271658c002c08171f50004cc800c0801091014fe4801e543b38004e5f635c00480ca3e40112097488001a0800cfb0e712481862ede2800d60802831005c0480541a3c94000c08004b1093c54828a08000710800107b146e901e6080392302362c80401cead40146080332f01c570801c04432800a2080277f002364803208fb78b000050806c095a680046261ef400421f486800240817429000960800e08003e509115c80183f8ffc003c080b2d3002e6c809a5c95f80006086f83f000024802c080d14100016c801c0801c2700f12c806608015430537c0801a05512400e80802c6900729c8168080006108000ad48a2250020080035f37888488580828e13000274800c080047f2eec9480160a546800260802a830013c4800408054eb000714800e029398000a73f6ec0024,
  0x8097eb0001c08180ba3340016291007c0046080518902e5f08092082d3850000ec805e72ec10000c0eeb1800188858b8006008012df03d9f880260806b2701a5348064080118100375c80b406aa94009e07e1d00364080008b7778b8801a0c973c0028d16c0400060803c8501cf98802a35e23c002008021af0109c4802e01f608003608001610c5d548036085ed150001b0815008004a300d29081040a65b41000008800608001c9065194813e031e80008405cd2800282282880002919fe4001c08024cd0008ac80aa3c6ce8010802702802e8a80f8801502728a800100800c893a2e8880120802bf900552c80240801bd90271bc805a09aaba500001880300ffa38018c080033dc0342081d0023e40000a080123703798c8006055f2000180882ea300009081cecfc06c00122fe7d0002401eb8800140806cc70005c0800c,
  0x8000df08001bb066b0900900a70eef000008801e08044450004fc8052096798000e08002d70053cc800672fc1000121e2dec001223fa280028051a6800b60808dc5001b148082a8bf58002008003f1008708806c0804db10287b080e80da88000c6083670300060c81f45afa04024608002930e1b808414024c3800040291f000080b644000280800059047310805408386150001088042080004703933c800803919c0034c6d19400182a71f40006042270003e08010c900f3ec803032959c00580f5bec003c08064f90010d4803e0d061000a86f66400004081076500184880c608011f500111c8096241f800002082b64f000284801c83348400a808006b93920dc803c080115900438c803e0c670000dc01d448019e08004d501ef2481da08003590800815004fc9000e1be35400060802b690240b0807c06f7c8001a08098a700032c8222,
  0x8003f1017ce88044080003dc5fe90800c080064d0f7678806a080011901608c801a0a1baa90000108036021eec003c315fa400460b502001760220840034027ad402e817061c010a037c4800420801237005a8c80460800b1b006f1880780242e802d8080f599003d5880ca05823c015208262c1000800809a03b1cc00320ae568002e02ea4c00780800c25060654802c03af04000631e3380060510fe8001e0803ca70063f48040081763b00060c805c081fe4700008c80de082ad800280eac480020502bc8001816ae88000a08019b501959c804208019a307de50806c0312a800d8035e9804e827a32800ee05b3d4013e080005308001af04524101bc1e496800260566ec000c1701f40036035758001007f1b800420803eef000474801808040eb001a4c803208017a5005cc0801e1400a40036,
  0x80cb09001010801e0801ebb001bac806c0802333086fa480121452f8005e0804b0700b3f48018080153d002f7c80500802c35001a44800c0529cc002a08005d10093e08064080011b080013908e4e9000c0800b23122b80801a0861e8f00026c80120802a890ca978809608003a90800581008b55002a0801697005b18803a080bac100318c8048080f8c900012c831a0800af301ee5080060801b9d0008fc80340890eef0000fc805a080188f001638800608000e50ca7ac805c01daec001208054b300176081382215f0008208001393f447c80ae080058f002f70836c207948005c0800c0b206600800608006f70554b48042080328d0010308012081e00700130c80343fefdc00900803e330071f4803648f5e80038080075702b6b8805e080010704890c801aae4148000412ba90004421edc8002203279c037a21efb000304b635000ee080073700c51c80140809f91001c0c802209d55e5000018801a0803c97030a3480760615780018,
  0x80089f03acc080d28442c4006c080007106e80c80280803ba70420cc80e001d33c001e08077a7000268801803f748001808114eb000f3880a058e528004808437e10000a8804208cf1a900003c805a036330000c322248007e45087c019208031b10070088026080319104b48481680bf6ef900000482a008013af051284833c0801feb0009ac814421907c0016080031305bcb0803c080297500aff8801868f0e8005a0804783000bc480901a73fc00060800d690816d8802403d980001402abf8001208010e7000d4c806a081b4cd0007e0802a0800ce5207c54800c0c09840006029b38001e100003b3d7814800e08004cd20d1f0803008001bb0800209021431007808024430080c08070119160010208021b30495fc805407cf2c002c08afd2d00001c804208002a5013f48802208005ab08025c801a8b99a000880800833009c9085340802f290007c88198080008305a708817a08000bf0147cc801a,
  0x84d2840030080e4cd000d5c800ca44f3c00921905b0005208cfdc00aa33a0b800040fc6300006185cf40036080085d4d3088802c0804b0b00cca080100805093000a80805608006a1005d34800a200940000e0800ceb0ab05c801c080051b33524480840801f9100195c801e08008dd045ac880a40802a5500106080040801b9d0046f8805c0802c81029ba0814e08104a10005ac825416279c01e4083208300063c802a080003529bbc08002080296500211c801c0801e4f00eb148002080f521000b80804208000890d363480481101d400de082fccb0005b0804808035dd000a6080100fc30000720801d95005c4c8054080039708006790091a500060800355130b188038100006b0fb1f8806408007c34308f0802021851000643a1d1803548bc380025408000df0800293041a29007c080dac3003ba0800e0563b400dc884e8c003c08003fd0658bc801e01f698000e090962b00002c805808546ad00029481a6,
  0x8017270c428480120ee350002a080c9eb000d5c8072080064d012978805a1a952c007e08005e703577880d40c47e0001c08000470e5e488068080061f04e0c8802209a35c0068081990300098c80940926d2d00003c802a08e86f900001880240807703000c00803e081282d000f6480826cd680040e08003a90455ac811a096c3000c20803fdd00165480640836d7900033c8114080059926ae948032081177d0004d880342678d0000c03f3d8001a0818eab0018c4803608070bb00662880460800419058a7c80140809521009f8c80185e2b5c01440a2034008808002e308003b3026155001a7d0878004008001c900dba8811c0e0ed0001208f624001c081205b00194487347666cc003a0801d41004a88802c08001670151c0805e075aa4005008004fd038c2c8040b52b7c001e08078970166688002087911500005c80220802f270004e08054080010d07ef788038359948004611f52c0018,
  0x1ab8c0006e0800e5701c67c802808098c900261c80080800bcb2fd8fc80c603ab5800dc057b40000c08003fd118c088372368a0c000c01d61c0024080a55b00891c8012099b40000e15da84006a0809151006ab080a408030ef0025d88060087986b0000588060089694f000068801c01ed5002b808023c901656080d802253000083aace000060891abd000044806001ae24004208026ef056770801219c534000602fea0003608573970000c4800c080055d00597480120800ad900fe088018a9944800ac1bd1700042082b0ab0000b480682e4054018406d88402060246f801da08022e1000a6c80760800ef90086b8803008094e10034f8806c080118d015990802a02b1c4003c1bdc44002620f84800960801a691b6664814a2e449801a40541d000728d97cc00300806e1500feec808a055798004808044a5044368800a,
  0x1062f00056955ebc00640812cf700122480360806a7b00aa708180080047f0cbfd0819808a84003e04f34800076087d9c300003c802a08007790057c08048080010f0800515016d11001808000ef4fb180803803e5100030083c9b30001f0800c0801fe1018dd88042080d6ed00373c801808055a90020cc806c08b81cb0000ac802a0309b8006a08012531003ec802a02a6900044080586d00219880040801c0904170081d05d6460006a06f30c0086082bb4d00008080ea0710cc002e0801acf004410805a10950c00024ef368000c2c5a80012045344001da0800125299c1480ee08061ff0003908006069504007e0637c80024080134f0538e0807208002390aeb348006080025900f0f0805cc6d46800d80800f53001348825e03325401da0803b1100ccf880646d7bb000181ac3a0002a2064fc001208029230118088060080048108005270050b900426fd3a40012,
  0x8327bf00085c80a86343c400600800b11738064801216efc8000ac1ce0c002408017630148ec80380808c81000c64801009db84000286ac8800841d9780006007a6c000340606d80012031ac400180800f3128065c8036197c2800a2bbe14400140823f930003ac805201edc801ca080268f0011e484c8027514014a276a90002e08009250161ac805a080003d080006703bc41006c080154915913880320dac0c002208022b7003e4080240804c21000408801a046964005e0801565023f88801414fce00028029a30001a9f616c00040800bdd1cba2c8066023c58003c08000e501aa90803c02f6e8002c0800313776cc0800601d9fc003a123b40000e1000011bdd36c803c080203300da24803408c34b1000054802c62e00400528f97d800500863ff50000c880827a664c00aa080023b13fd3081a224c984001e,
  0x43e384009e17f80000160801e8900521480d8082771b00056481520800233080040f009c81006ad0269c0006084dbd30001e080720801ead016d1c8038080f269000104804608006c5086c40805a081110b000474803008005f314f7fc80c208024d905d47880c002f5e8019608025cf0300fc827e08000ad0353808040080074b00540080ce0bab74002e0800097149118803c08010c90071d08038080024118d76080c60c2c440040a2b874000202bc900108080001108004550ebd01003c154688014a4fa654000603962800420801cb5008a5c801c0803445051aec801e8c40f000021646bc007c5544cc0026080ba550007788028179928003c080025101a6a0806608002697a004c80da080069d48782080e20800e5707cf4480660807aed009e70832c0600e8001c28104000a408010f3000d5881c608042dd0056dc80860b416000c608010b1002cec8256082c06b00022880360700140008,
  0x801d350161a0807801bcf003620bbf68d000004802e31de50003c080015d45a81880e006cf58000a0814cdd000144811408028d5000d2c806e08009550aa9c080a8181a3000d803344000420800f430863fc80a0bebd8c0024a2696c001e175728000207f504009408016c300d32c804817dd8c003e08006410087408028081b1cd00117080563352fc00b40800e6b001964806c0889ac006001a24c006a080035f031650815e25ff1c00be080004f102d6880660805a7700b1cc8026080024b0631a0835405c368001eaefd64002a08009f70183b88024021020004ec78e8c002e0656880038080010d04f2b8803a08001f701b444801a0803f7903c6d0806a67af340036080cce5000d508026d46f9c007008017a501013480ec1fd9fc009408023d50fb04c815e08059b100452880600806cfd003878807e0c0ae4001602748000a2,
  0x8fd48c006646a8800050080036d0a66a080280857d210000308002021c3400ae080c0130060d08178080007f07d4c081760800fb5006d7c809673373800b80800665007ba8803e080751f00091c807e98a1c000e807269002e459f72800480829e8002e0801c2b0139d48026080178d19a7b08006026564009a080268f003a50806008071d1018c3080320816903002fec801c048dec007e0800373006e88801e087785500015c80720800a130fc5e88152085b10f00006480b808136e500069c8068081c2010000a480c0b12f9c031e027ff802640804bf1006e50803608001cd019114800412e31c000609def000d2088a39100006c802608024f50078e08030040d800046080015d07e48c8102080743f000630800e7cc594001c08565a300003c80301ba3d4001e080d04b006600800608004c10d0e848108080026b0d3e6c801a22d2f000720800bb90b50dc8090080011b08005c90144050046,
  0x31b0b00094083da0f000048807486e4c000220a1783d00000c802608e9ba500005080480801279006160800606c2bc0250080011b00cd148080081e3d7001454832a04ade000d8080035b08f5f080cc038038001008080ff0007988054939e10004a74b0dc006c0802cdb019604800a0350700012080092500252c800c08137e1003624800e080187d171dd88004080002b080011b0dc89100480800f0b010860801208107e700041480200834efd00008c803c080189d000f14817453f99c026e32478000500a4c60006402665800720e538c001e08010fd006408802a335e140008650b4c00ac212514015c3d0794039824067400ae080082301bcf88048080013d00bc78804608005510209ac801a0800e170a4858800a0801a0306255c80180812689002d6c802408001bb019b54800c2bbbc400120803e6500c120802a098ba4007a08008c3002ca8809008023b1133c288016,
  0x8001076bb5c0806203740c000c02632c001608002391d12e880a20a36bc000e080c2d500071882dc0800d3f00dde082920acfeaf00000c801808046f9009174801a08017b307125880180801b0500141880780800bb9029bd8809c1f3540020a080685702105c8052037f08007a01dbe4005808606400f64c1898003c08001191e2e80801eaa2dac0032021460001e0882fd300016c802e62c8f8002401e000000e080637f00929c80e20806689002760807a084cbd900028c800a0b2d88012c08003710906c0801e0864f75000054802608000350800053060929016217ce0c009c08000f15c597c82e80476cc0096080062bb26cc0802e080009d080013d02934d000ccd1afc001a080038b15ccf880640803341019c508054080098f011778802404d520022a3792c4000a0805c3300e658800c0f3960004408010a50074488006023194004017295c002a01c4b80014,
  0xbdeec00600804c0d017b6c803403bf4c01ee080e83d000ab88118080065b0033d8809c080026b071700808c080650b001bf88414081d03b00164080822f1edc006e4401a0007610000350ea2ac80326facd0000c08001f3013a1880101a4f7800800807b5f0079d880ac08000ef065400c00c080a459005238804203afa4001e300eb800020800b292ad3ac80ac0802875004eb480145e4aa400c606b8780034098cd0005008011a703fe5080ca07a07c00e008e37c011208000a708000d301f4e901d4080002908000b34b8d9103d80800a210471c0803206c964004e11eb40006008012710170808016080003b11c13c80481ce3cc002a2231d000060800c770015cc806c2eb924020a08044bf007a5880080801d230040b880220800aed00669c80320809d97002fc0809c38c978000c3ec290002a0234ac001608013eb008c10806e0800925042cdc802402c0240046,
  0x8003b90067d4803e08002d7032bd8814240ef54015e18416804840800d1330480080020875e9b0001648046080f5cf000330801e0800cb90041f4801e465fa8015e0c3aa3b000004800c0809e87001c1c80181b08a4004c3968ac000e0937f6b0000408028051210004819d8e0007a02b2bc008a418e5800222fd98400086fb4c4003cb75c5c000a080253100f3d880140846a59000470803a081f477000474801808004a300a1c480ae08072550046b0814a080d2fd00024c82b472f22c033402745c000204709800160808fab00bcdc803008360d700015c8132081643f0000a880fc0800125148200802c0b0ed47000008809415588000380800bcb001d9080780801051000e20800c0800d2d06bbe880181122580054b9c4d000040800b2d24fa08800208017b900c5ec80180807a570089ec806064b4f4000608ce29100002880340800425016a40806c027768003e,
  0x3b62c01082e92f402640a5494015018b38400220801cb701591880b40800fad0093f08060080004708003cb0555f100b408000ef08001a31b3ca900200b0ee8000c027730003c080240b005218805a2d41d400ae09e6c950000088024080222b0099a080a00802335000ba080ae084bb5f00008480140c0ea6700000480400804e7900033c80020814e2d000728801c11d7e0000c080826100b1188392081cb71000bec800a0800269361770806608003fb01edd480480851ac02460ddb3800e0082e2590001288040080adf90004f8808008bc18003c0800641065b30803c30c988015c0837ceb00004080f0080038f0082608004080591b0074588008022ad800640800115237a80805408025e10005e880440806c6700107080100800af3026790802c9ebcd801206be298001801e4b8009a08044f9014cdc805a08000490bb980805a0800fd903f4a48036080281302c3a0803875f890001009b1300006,
  0x8105e30013e481ae0801529009900801e772d64017a080007f12bd308020098722b00001080242d09b8006a080a4d1000aec801a067fc00040080009d357e408008082624500011081e6080082301882c8070087cddd0000b4811c08008f9003cbc807e08000610497f080280800829042180800c1fc518001a080af7500311c801e9505b800f608001b7080075500ea7d005a0800b510356f8800a096c24001a08003370bac708048094780002a82e6ec04ba080e419002688809c048a80000c0801e95004d8880081ce7d8001c359460000e02a4ac002420c474004c080c7fd00048c801e0802e93002958824c080009d074910820a082db0300015c80d80800af10035348048302814001a228d88003c24efb00006615fd4003c315ee400120854ead000188802a1b9674001808051cb0092ec802404ff1c00766a08f00006080abc100816c805c20948c006c,
  0x1c9fc046608017e9001cf88014080020b023c00801e49ea0c002e08f607300001880060802b3d0005dc80862c753000040843180020271528000a871d4c002a4ea86000d8080033b020730823643793c019e0804f49009188810608006fb01269c802c506ccc00220256e0000208b260d00001480a003cbf4002a041a180044080003d080007f05b181002808006adc82170805408001c908001eb026ec90248b8b80802160801271004f04803a0800a39008688805094793800400583f800300800a616b1dc8805a08437b10000e480023a6be0001007ad00006c080ef710005b88176048dc4008a08055fd0061a8821a7034ac000c080332f000834802a08001cf4ab90880121a82cc000e123578001e08021f103a34c80061bad000144080151f34f8f8800a080669b00354c80420800259024ae0800c4274b800c008007798820d880a8362b38024e,
  0x284a000087da4700006080739f00de6480280800bb9532914809c08859c00aa0bcd88002408007f701996080ee08033fd03c53482d20807d330006e0802a080146b00e7d48028083264d00006c807e1221c00042084b27700024c8036796e30014a0800449057b4c84d4082cf5900015c8008085144900004c8006669d58000608004e100577c802806ecdc006e4046c00024080f1b7000758804e2f07ac007008000c510e30c802c080062f13c564803a0814d790003308008081f3e50000a0800c0732380046080161923619c80b003e7ac000a0a39c80018081f480008080004f0fbc98800a8c06040068080136d00335c80ee080109d037878806e02b4ec0196087adad000180818828f0f0000a08019a3027aec80620e4da800700800ed552c3088084092910001a0807fed007d2c80cc0daa1c0046087b9ef000138800608007c9003594801a0800c0b52e4888012,
  0x972a7b000014800a0810e530036d8806e08004d510a054820810b24c00320866a69000028802a059474002488e7b40010ae039c00260a3f66b000010802e08f78400240806f110017f4802c0a62740004d6acdc002a112d28001a02c63c00a80c6754000a080001146e00080203f73c000a00800469008e80803c0244c80020081423d0001a884e4080259d0084008024080174100160884bc080149f00cb40804414bf180072080017b080045500c0ad003008008710e28dc80420800d2102b1f0802e0804333000a748042096870000c020ec8000203f5cc009a0816fc9000540801e08001c100fb34801a118150007c01a058003e08023f3007f1c80400501e400b00c4cfc0066081316f000110803c080122900114883908d053801088cf37800340baea0000808001b1150110811208015c1055344801e080118100a9508002b024540046,
  0x80035900808c8036080134300cc2080100800199042c008014080048b0043b88028080b3ed001db8800e01e8440012936548001e2c7004000a8086f8003e1270c4001e0805d67009040803004c720001e08006f1c9f3ec8066084a323000088801001df5800f20801d7d0058ac8066047378065a082b53b0000bc804002525402363bd998000a19a10c005406e004001e0db4500002088f7e50000a480be080d469003ab08006080001d0ffb7c8080bf645c002402f28400304f27f400160807d5901827080061c28ac001e080095f014a7880141c8860005408012790022b8801e080157f0014e480420449a8001c452a000002033b44000403dac4006c08002c508002e300690d00980800a6f26cccc800a069d6800ba0a869c01ca09f05005d408024fb0037c88072080d5590008948032a7a46000240802363001018801e,
  0xaf9fe0001410fcb800400a2f18000618825c003884745c005e04044000c8036ad0001c07999800a27e936c00187875840096080094f004ed8802a080468d000474809e01ded80046080006b0548dc807408040bd0049f480540208fc001006108c0050273394004e429850016e2a1e8c01540802f7d006354821c0807b2b00036c800e08005950066b88406080637100c2f480140801d3500257c803a08c370004a08046030004cc805e06e880001a080092f00230c8012075128001c068970006208000df01475c804608005ad053820800c100002b080015d06fb5900540803c8903b520802408003f5008ef880320804e0b0085fc800a472020002c052ef8001e08024cd01eeb48042070be8003c08002930081108036082112700007c8046078eb8000608010c1057bac800e0800eb7017150805e122c7c000e671a980006,
  0x822acf000ba4808208004eb01006881200808e7f001c388176dd7dac008408199e50003bc80120224e0006008c36000a00810cd5000720801e397fbc003609ac60f000018801434e61000a8082d967000a0080d602fafc004e08004d5093888802049a378004c08098090005a080fe43d7a4001e3244d8002808001510f880881281da12802500805281007cc882ae08005db01cff480a6080019104f440806c080c3710001988044081836d000aa08030087cde7000100801004ff200006090cff300003c80200825c130001dc801c08005d525d7e4800e07054000541ef908001009bc28010808000c56368b88018081027100067880b60cd60c01b4036f2401100a9b5c00dc080260500414c80260801583077240801c08055d9005a1880c808005c9145838803ca72a00005408010e7016528801c080474b0367e08008081b7db0013d080a608210df0004d480740803c85000a64841e,
  0x81a8f7000bb8824e14a2440022080008908001c12169190036081d9c3001224802a0806fe3000618805410000616496208036410f7c001a08369b30007008018080156500a810802e092e5c006208005110233f0806c06e0c800221f2bdc03d4083c3f100007c80240800eef00184c80220801367254be0803653526c00540801ae30034d4801a0842d4b000148800608018b300429480d208003011808d882c40362600016552144003208037f7006dd0822c0800269195ac8803c037c80003c080008328da48800232f56c0012080034728c8a08004080020b00829880624a1afc0042080010d0800517010151005e08005ab0665348006080229f035118800e03ccf4001001a30400560801f85002b60800a3cd6140030080b6290065c4801e08051a10029d080f20a0c7c047e080fd6f000210819a039b44002e080017f0bd240800c08b05b1000018800c22df10004408007db005198801e08027e30082fc80a8,
  0x27f858049a080526d002c0c80060818edb0025e8801e064c3400f6071840004e4c208c002a0394900054020408001c45771000024b284c001e09d0a5f00001080464088040086c7ee680126083a027000254801290e9a8001e08001616127cc802208039bb0011888032acffac005408007f71660dc80640ce55c002008bc04005e080a9df001db880bc080208901f960801c08011fb1ab1e8802a08a980100006c811008006550202fc804e080220f009a588010080011b0db8e880b408004c1147a50801e080013300ed3c800c2b4274004a1047880004371ca0000c90436800c608011470027fc802008008e901561c81740a0b640208081a605000b1c8110080fd6700030480780807883006a3c801c0800373006bc480661e14100030080756b0045f0808c0c4a98001c08000df04380080aa08004250134d48118083edef0000b4802c080028d0ff224811e,
  0x56a54000201c370002e08d4957000024801a14efc00076035c3400a8ad6de4001804b84c00f608002ef0172c8812c08004253054308020081806b0012b0804808009d93bbe40801208143c30005ec80340800e270559a4804a08006f7006aa0804008018fd000ba080323810dc008a527ee8017e08001bb02d894819a6cc21803e41aa2f0005a080016f01de5480160800313087ff0810808008831ddfc0804a08179db000f348006080dc610044608028da9250005008001c13e6050801e08002e700b044803a08004eb9c7f80802a08240730000848008168874001e08289cd0000e08046080181d29343c803c6d244401201fb9540020080112d016c0c8136053850001a0800a7b02a644808e08002a11e63608080080047f16c4e0800402aac8001e080470f01fd348038087137d00010c806408592eb0000548144024dd400c67415d0002a5b5b34004808f28f70000248042,
  0x8000ad08000c70405a500a2080156b009058809408009230314a08048080006d1fda90800620268c003c0802f4100ab54806801cb2c004050078400ae08001d3080025704872101460804f7b00192480902348cc00780801e2b06dcdc806c08024170026d4833603c340002a0d921c003a35eb1801b006526800da01a404001008008f91a9214804a098833f000010806c8b6bb800300809103006968805216dab4002c0800c9d003434803a084afcb0000a880260878e89000064800408047bf0014ac8050080033d08b834804c16f1ac00de0801e3d079140809208010c10093ac80ac08001a5080055d00f74500fe1a61b801c0081f2ef000df8811a08000fb01b4bc81d40813cc003c080214100ba248026081c8bb000ed8803008065ad00a0a880280800685007cf88038080427d0035a88046080425500042c81ee0b8ca001aa080692900deac805a041c480028081034f0002888018080587b001278804a085f1a30001b48058,
  0x8001f766799880120800f4d056244805a080263f0058e080a2080044f127cbc80f8b83054009c080958f00a7d4847a0800d87286f40805a01a5f4002a0809fe5000538806a23016c000c08003df0063248002080e73d000b98800a3eaf540038117c4c008208011d70579c0801408657c700006880400800151d18548814608006ad01a5e4829a080276b00473880540800377080063d009c110010260c100042080037308006b90076d500180810da700051c8036286170001808000df0b4cc080060791640050030d24007e03c908001c0808cdd000360801e08003cb04728c809247ec00037212751400163131d0002401d32800720800251008e1480300800dbd32b89c806c1513a4007e5ab5b00032381ff4004608017c90016208026a35344008808091610001ec82660828693000428800a0352ec0006080048100e5f8801a08002690a4854802e081cb070007f8800e08154ab0004f48030,
  0x80040f3b24bc804c08ca8d900003c801204324800740800f67003860806008032f306d0608070047d00004e081313900029480140800a630038a4800a08375d100007880c8086600100002880360862b9d00016c800a083be87000048805008038c5019c288040080beb10011b880200800959650428800c0873a0000a08009c71749848008039b5c01ce09381850000208246621c8c000408194db0000cc865a5d214800ae2d0fcc000c22527c0014080015d080026906313d001c024924001a08001eb0fe5308012080041b00598480107e84cc000c493fa40014332e1c004608000b508000e5015181003c0b2368003622b66c000e2d2680002a080028101f874803a08059ed002bf8800608010c901257c803c0800a9f024594801208021c708b350803eb9d014000a02a180003808019a9000b90803c7e74a800a00896e8002a2d498c005c46b19c002e657750003c,
  0x1909b400180803eb9058384808e08008ad28eee88014080092305fa50803401e3a80048080074f1ba7b880560800649003b2480522b3458003c02dcf000420800971002c34805c08481c30001cc809a080008b04fc2081500e31c0017c0800115091a788016399a8c00a80802be70030fc801201d388003e080154100b20c8012085fb8000c0808ad101243080547c3438001c08046d5002d908474087800b0001388110080201b000b48800a06ce7c001e5e9c38004408001fd229c3080940806f2f010518804e080033b0282cc800c262dac00020800b6f0377b080a80800065094c00803c080018508004cf00a02900c0080002b0f351880a008009490024d8801434372000d8046510005a127984013c08032cf00309c8038080011b010d2480c62cafc802dcc4b530008421a7a8013c15b310005a84b93402040800029d461fc804a089cf5b000040804c0825efb0010c88032,
  0x5e5fd000040804193012c18803e04d15c017a080010d080013d0181590028138d38001a080085304281480944f02240030114e64001293ec58007408000651481c0800a080035f23351480242b050c000818341c002202b710003c080119b011ad8808c08008e9171e8082265b86cc00de082d81d0001988096080100306042c81c20801dc507df5881da108ffc00140806f61001d54805208b9abf00007880081fa73800060809f2f003de4804208004932735a8805a08002570cd1a480160801c2b0352f8803c08000c7080048b01daf10044080addb005cf880660802ce304d36c800a08018f500c438803801cce8000c08237730000a0803628984c00220804b4900729080c202110c05e8080097702e264801e029060000a068ae400064fec00005a08022a30767dc800209d0221000008801c0800b7b00e79080aec6d164008a0800cb508d1208066080841300087c80bc26a28401ec,
  0x70bf0002a0a5df3300000c8044bc1ee4001e083c23900006880520b7e34003c0801c73044f1c801ad4d6b800ae15d3840004080015d033dd480480800047c456e48050080766f00b464800cc526e4002e08002b301fd40800e096c0eb00001c801e08008150548c88078b09728004e0803c0d01f66c81ae08001f34a71808188080008b08000c501f5d1026e0829e750004d480382a48ec000a1666b0004a260d940028084deeb0002348042085818002601f97c00960813c01000ef081248b4c2801da08037a90014f48018080510b00048c80140800ae516e0bc80840800e594303dc801c08028bd000edc80c84cfc64002e1ca1f00018080008901c380807a08004b1206bc4802208060ad001878802608001670b648c80120800125082348801e0803a03031394808a0801147242ac8802808006f758ff0882de0800a39001eac8058080a5e300198c83c81cc1e4007e0815f7f000d408054080632f002ab88024,
  0x8004cf08142080aa0216c401de0848fbf00015081c40819a9300228880b80c1338003208000bf080016f02a08d003004a38c002e27b6e8002a03a5fc004808104cb000a5c801e1fe858005651f094008e01eff0000e3e5b44021a08008e10f3a80803c0801e07020ef8830208031c704601c809c23a7b400160800527011b20804ea39674005408027c500fad4800808e185f000014800408091f100018c801208006fb2b0da080d25eccbc000c01b11400d808003470229d481920800469032250804208003fb0138fc80b00211e4003c0a633c001e0803bd101bae88018080021d029c68808e0f5604005408000170a58f4801a080183700d750824ccb14a803c40807cdb00c1b0802606214c00dcb6063400200800fd1000ee4800a0f37f80012083f6250005dc8008080ab0100388c80600803b450019348054045274002a051ec800e804999800b4,
  0x801ddb002ab080300805f65001930809408018ad16483880267ef13400607799cc000a02bd8800420a58ac00029d5ce0005802193000440800a21006d28805208003b337ed448068080031d016f0c8168080501b006d0c805a0806a2b001b5081c63bf34c00f2080202d059ec081ae081d1c5000ce480b61f66880012047a7c002a080091d034400800a4237bc008c0802a55041a74811e1a5a8800140800035079f1080060806e81001ec4802421db1c0022081cbc50001c88026041b3c00760800481009ba080180814bf30001508012081938b0018fc807a0dbfe8001e82220c029a086ab2900002880cc511970007e0805abb005ce480220800de7001410804208006fd009b6480300a4243700000c801a080045d0936f88024070210005e01cefc003c088e0c001e0870c000c2d78fcc00b86bd4a400ec049274009c081c7d10000ec802e,
  0x8008ef01fc6881f41c2a30004c313d28000c055e00008c08016130e25c880b40803cf700ce8081ce080b2b7001cc4827a04e5d00084891c78003e37f7a400520800355021eb8806279c20400e2281dc000a477717800300800133846778801e080bd5f000f14805a08002390844b8801c0fa2f000480800dd5009060801e08858bf0000b480a207d5e000385f3ff000b823f58001460808189000394800409fb19900000c8038080d5c10006dc8084080149903625480120800a99185c5080ac0800b0301a568800c08a87010000608186080275504416c845c07194c00668777100050665d50001e080008351d984800a039c60002676d794000a0800b5d00900080500f0fe00070035e80000c1d1eb800620800f25003214801820978c006c080b4c100173c801c080061f98aabc8050080004708000c752e4b54166049ab8003609fdd4003e,
  0x8011a70855308062080022d1c417c8024057f7c00100817fd1000444804a031f7000a00800805011370800608002cf2b4f4c826c1212c4023426d83c0022084840001a089063d00001c800403c39c0002020c000040080006d02d48081280800a6100583080cc081826f0006e880ca0816df30025448066350418002a6e1abc00a88380bc0006080605f0040988006a7ffc40060639cb400180800f4d22961480801799fc004608009250405008048090db00038080004f039800800acc9da4004e08017630071d0801808046df001560800c0800b2d001c38801e15f20400440829903000b0c80425ed140000a0802f290006248024034ee4007e080003b33970880480800a97003348803c0800d5510c26080320803ec90028cc80105777c400c80801931005af4800a0a1238000c427f20008008007b50024a080283fa170003808032c90014208064,
  0x827b59000ba88024ad55a0004c080075506d758834408079ab00050081d408002650d5ed8805a06721c005a058330002e080014b071c1c80a8024b04001e3001c8000c0800a57072990809c08000b52130188050081aaad00020881c008001b1013cc8802a080151116bffc80f203952000280830d6100015080f202c31400d008078e50041348050185054001608041ef02c1c080ae08017332aa05c80020800097080079f01c2a1002a080007f14389c801c08007570204cc801809defff00000c817008011a51579f480c6088f50900002881980fae58000a077e8c009003e57400140800905002b1c803c08004d500d0cc8076080005915d5d8803e05f9a4000c09f87400b2081e83f0007508182080059508006b90050d500ca080038f080082900511900842e2990010258cbcc01e20800509009328812c0814c1d000250804608000d35c3e5c8060080008969f864802a158f10005aaf7634002a0b2128000c,
  0x80254f068bfc80b808e89a5000024802408001fd050a8480206a0f7c00285641a4001e765a9800500800ce50881a88030080c3ef0014d8800435b6e000c608015170a4ed48170083d38100068c8004ab44f400084b233c00a80828a1100075480840846d40442080015d00d98081680802287005550803e086f1bb0001e4800a11e3200080041aa000360ed4b400720801795001370802808010f3031c8080780800b1b3184b0805a9401f400c00802f27057d14802008005c914416c808810b02400680372d400420325a8005408015b51988b08010236df0007a082bf370004c4808e080015b02f16082060800bdd001cfc805e080e6e90014e8800e081012f000d64802e581ca00050080049306290080220802501006ef480200800a99062084808208002ab00e80880260801997001c6480c402a99c0044080094305d4b4800608000d3d8ea10802a1dba8c000408149050019ec8026,
  0x860daf0000e0809606fc1c004e0d2358000c08002b312d340800a3473c4003008188ef00080480069237c0003c08007cd020c5880060944dd90000248042054ee8001204eec40066084c38b000078800803cd28008e08012df001eb4802a0800f0d00df08800c0803217001e908054080018d0bff5880188c527800a808000f103f5e882de072a7c01f008039bb002ea4800e677e300030080340f02eed0804656d14401a008021130327f480fc0557bc003a1a446800249a3a70006c022db800141162d0002e0800b290022d48060080017b1963d4808063e3d4001e058c8801140803d370414508084045b78000a21dcd40066080cee3000228819a08020110147a480dc08001150180fc83860ae1d000400806db10047108024080076d210678801808108af0002288056080421f001664804603f960001e083b1490000fc80ba0638d00062,
  0x80107b001004803608001bb0758608064081b26b0008588060080006d096bb880120801aff106e84801a0806253028040804608121a50005ac801e08001b13bdc7880a80cbdd8005c023090006408000e5013908805031bc88001e01c13c046037416c008608005d577cc80801808003710091308264046558007e0800fad003f5c803a2d5ef800060800c11016df48018080007f028944801e0800ed500d1a0807e08045af000e648038080103f03e24c8052081032b00033080481b960000080847bc70002b080a20c609bb000004804e61b370002808000a30800233028d410012050d84008a0800053064c6880060800a49001c74802408029ab01cd0480120a515000020800a930b3e0c805801e84c01f46ed5ec01f8082d8fb0000748094080135d01881c80126a8048011a08036e90369fc8012b5a820005a095cc29000024805c32af8c01f20232f00078974de000360bd22ab000004820a,
  0x244e480458022808004808019ed001be880120800fb501023480760366a800020fda84002a080bafd000710800c0a42b7b0000088004c5bbf00054bf60b8004e08000251bdbcc803c0800029080037705a745000c02823c001a92b80800282f31780002529f7c00462976d800301582380006080958900822c80b0082262700017c801c0827db1000bac805abde4f00020080024124509080460800b3f02c7548050039a1c00280804be3000c6c80021ac77000120801ac9043ae4801667cf200042478cbc00a40cb48c007e6ea42801bc09aa2004ce080279b0312ac8138080098f00311c81980806fd7008ce4800a851cd0000606b9c4000c080013302ee3c80121903380018080008b08002810213a9000c03f000000e674c5c002210152000126f6f6c008c080c5d700076c80be0800373449238806c080040900c8d08002,
  0x92ce440032085c90b00002880640807dbd0031b080320336bc005208004ff7a86f8801a4fd63c001e0809b6300236880104422d8002408004cd37e8d0802a08029d700357c806c4ff704000e08058bd00323880227c54ec000e055f5800120800199676c548022081dfc3000720802408000b308005db0227b900360a14def00000c80300803b45067134806294c8980018080068303f83880a60bce44015216788801ba407a54049408058c7000304819c53ffdc000e089d580028234be80036b6bfec0006c43590001408082cf006268800a0c801c010a081181b000520804029406000020ac2740028080014b072f248072083cda50001c8801a0800029080006d651135001e133dc8001808279ef00044880220800565068b44800608031c3001d5880120804955000c24800608030670006a8806e05ba3c00cc08016d91ca8b482827ad310004e08697bb00004c820e,
  0x814fab00045c8054b653a400c00800cfb76661480121fbc00000c0801ec508e1e880140828b7f000140802803fed000300800043077490802008003f10450b0800a08019790db63c801eb2ae80010e0800f290087b48026394e6800ae0800a850060bc808a0ca288000a4c5fcc000c084077500050480240238bc00360808675000648800c081d86d000e70801408096a10016e880221c59b4000c100005906318c80c80305d400f00805945001aa4862408150f10000bc80e808002bd07997480145ffeac000a08298d50006d8804e082a24b0007d48048080025702cc64800608026530c0210800e104e3c0018080427d0007548082a01be0000c10000133d79588008086f70d0000588004080253d09ced0801a08001251915b48040238ac400a208aec230000a8801a0803fbf0006a4803a0818bdd00015080200800b4700dbb082380801bc504a3a0810a0c8314034c080021d042e34803c1a109c00c0,
  0x9acb4006a08013d9235fb0801a91c22c004206a9280058080125f030ac880720800167080062300a165001a08016e1006cd0802a080b17900689c802a08002655131888070375af8003805c1e800720bf1cbb000004807c0801a2f013f14818228829800f00802275004d3880226fa65c02700800083080017503b49d028201b75001f808106730012008048080218500b130807a0804d3300050c80060800509180710801611e554002008067910007fc80829ec1000038092e3bd00001080480807a65000a0080160839c9b000594801a1e20e0000c33cb3800d20801a510008848016080c349002b6880b6080093501891c800a081276d0008888096024b4c0008029344001c0804ccd02e7ac806202180000187ed7b0000606569c007c08027c100489c801e08014e30104d08008740180001e0801a17000dfc81d8080083f980d548092215e70054001faf0001e080ae8f00043c8034,
  0x7c7bc00040800d8147a90c8026850ac0006c080042d019058800c02d4100036398df4000608004631a9528803619a4dc009608127f70005c08004312498005c0804919005500801821b41000a6087f4b100003c806c02c124006e08d61000520801a7b00d854811c080074f00556c804c08014bd285b7c80e012f634007c09a3d5f00000c8254019e7c004008043390053c48110080036d0066bc808a023318004009c4ae3000018806c08001012ba7f0802a052a04000213b998003a0a4574100000c80f8082b40f00008c800c08058d300358c820e08059e3005100818808334270000508030050c50001008004ff0074d080120801241037284805a01c8480048089a0e5000108804a01b4b4008e0800e4b008ef88134080cab5002750838e08118bb0036b4800c08016f714abf4802011536c002a3ae998002ea431fc00540344dc002c08928e100002c8054,
  0x800e7d001f388182080008908003b304b5b500a0087364300003c802a083672b00033080480800c77517a40806808020b10009508088080006108002390c1fe100aa48389c0018080997d000a9c808204bb58002a5cd29401ec1efb34000c06c32400440801da708368c8012ccd05800280800773002148807802e51800443b822001c60ecc040032080d0e70002f082b808012291259c080de08043f9015b6c800c0812f91001b348016084cd990000c0809c087085b0000788014080020b08004bd01f36100640800abd1424b8804a023954000a0800b9342ce70801808005cb00894080980217f000362fbfe40022080045d0064e0801a5f0bb400a6207420001e0801dd70039e481261828f80096085a25f00008480ba080474d037b18800c0800985635ee08044cf3668001e080002f08fb9c807608027530063f0812625986c056a0840b8300057080788e2120000eaba00c0070080af9900915c8068,
  0x800e570b3b3c8040046c5c003c080151106f5ac80240808c890069b48036080148d006168800e0800653014ccc803408193bd000b048020080013d12ac248006080052700dbe8801808000670dd488801e0f13f40034080a2b30005ac8024083b92900003c818608018d115531080c0489210005c0c20980030cc0008003008003550060b8805ebaa53c01460e9c5000a25a9874049008004694d9e8c80b62a9aa000c6080028145ee1c80160800503024a0880380614d8002a08047ed0010f480180803a79035d44801008000c108000d303d2850032080002f1b5350804637aa3c009e02c5780054080b2bd001a8080100891d350000608036ddbf8c001e080051b00b3b880204041f8004202254c025c67359c00960221d0005008006852c4f5080220800557046b24804808078fb002904801e08012c100456080a815e2500018080028d1648e080240bf44800b618e7140022,
  0x80645d00ef1c80845259cc00480232a4006e267ec000d01618e0002c028df8005e0c788402761da2a000020f9574001e082ae050000a080122ffc14002826718c0032080179f0ce3788016080040f00828c81b8080128f01104483e2080047f00364880440cbae0006c0807e71014348802a0800f29253864808a7a0260000c07d51800526b3b440006829e4800200dfda800120800cb500b73480b4080028d08003f102605d000c378d1c0034212a9c0032080026943e5a8803a08dbc4002a08000b311c8e0800e080831b00073c80160800dff054768802a0806305001d7c80a8093477100003c80d2080065b08b290805a080044502d4748062754d98005404c4900060080e9330026f0807e08012530464448012082674f000650803a100002b080003d08ec7501ee081a4c70004c086400a9a40010a01ba6c00ee080bfad000150801e0570540020,
  0x34bf68000a09ffb400420800025176a0080920802479012b7480a20800de7001118803436441000b01adb5000220805cbd0014c480300b748c000608001a504062080680f0430002e5c2c7400d808007f706ebbc81ac08000a306e33c822c080201d00561c812208005fb007870805418a4d80016080004908005950550bd002c268e4400360800b0304aa2880ac08028670011a080800800347063fa080fa0800acf0780fc803008028490006cc800e05b6f0002477d7d8006c29c5d0020805a240003c080251902377881644bbf800144024308007e08ee44700001c8060080e447001c8480640800029085d04800e08198cb00114880a6435ef4001e080046316a2b082e40844d0b0003e881da0a66b4003a06ff60000c101a480008080028118bb888076080033b14ac6c80080806c31011c54807831b914000c08004a904836480f424887400540800851448c2c8078,
  0x80063d00d40c804099891c00440800463080047f00463d000408000650fc9fc801e08c0a0700001880060802ba3010d4c8012221f5800485ad7280002082cfb100013c8046648f180380080008914e018816e0846f3300005c804c4da954000e0800b990029f8803a08004cd02a98480480801b23002c1c824e019fa80078080125f3fb31880049a43700048080155f057e4080320800abd054fc4803a7c45080048080006184721880263794540010080175d033204805a08038dd00f6a8810e08021f502975480800db6a4002a0800c898e1998804c334d70006c080035b0259c8800e08009f700bf14802e081a7590001208122080b31d001394839c030484001202bac0008e1a1834004208005ab0083a0804808001cf0170708188033f8000d001e1e000360834577000054804a1d4760002a080909d00530c80ca080166f00112880560b9f667000004800601f1c0000a08001e714d7a4804a,
  0x30de80016d99824000255b2c8009c080bf5d001550802808000a706a80080241d7d6800e40804b1300093083440800d2109b5d8809c080aed1000dd0803c08204bf000f98807c080028d08003c7010141009c0800305004ae880440800bc308d500800a0801bd907ebc480060801ad70020a0808608077e100090481744d458402b668c2800056113c8400100800ddb4325c480080c2eb400100800191016fec800e080373f0089188004199320006208008055ac10c801cb2e234002a083323f0002d0801208000d308002390262bd0018081f511000504804208021a1035988804a0801f51011f14806c411be4007c0885b3700006c80621690d000c604408404ae3f433800180815677002b38802a0801a930190d4804e08004550111188002c3b65400540bdaac025e08049e50076a0818408001c943dec8804e80b9d40008065a4c00908208a400340802195008e14803c080006d04215c802c,
  0x79f38001e0cad7c003078fb7c00200c997c014808018d9012b4c82f60467c0000c080467f00039885520807dbd002e4c8052164ca00038080021d080026503bfb10094080009d080011902e2d90002115a4400841bdf94001608103c30001508018467520007e09da6400060996d8000292731c00462eb078001e080013d19248c8008553f0c0054080ac4007e04bcf8000412c750001e0294cc0062bc195000280800949c0ed00801e023e4400145e3ffc00280800c310f6a4480c608006f10e6640810e02637c01ca06e8300036381754000a0a3bf000420800e3502e0148158070fcc00c6c233f0029e088e3a300003c80200800f175e47ac805208008057a2050803c0800685a9b0a881a001a5b8002206b42400080837dbf0000748010080043f007fa480aa082a137000890800409244390000188038,
  0x80a729000934801e08013f9003f0880820800fd902d2c4802c08007c922d5cc80fa082fe2b0000d8807a08024cb001c4c80600804133000b2c800424296400060800f7f001d1080142c5fd8003c19f69000521c086c008420fe1400f81f07bc008829ae1c0072080a09d000540800608040df001df4801a06cb00000a082cb6f0006e4804a5ab5480052082e7c9000474823a54e3400554080118d249c38801e1ffbc400060800f250011308036580dbc004c01b0e400480804d270012e48026045970000cdb5a58002415391000400807cd5000e708050929590009c080c17900032880060800059080006b03bbcd007608010af00abc0802a2df75c0012080051113d958806608011c515c9b48032bbbe1800280802da9016638808c0b255000120801ea1000d3c8012694ad8001642df14005a3edc78003207b4c4002e08995530000d88018,
  0x87e6b90000508094084c87f00004882ae01b3ac002864197c0012083c4bb0000a880060801f390188648036085464f00006080981df5f0001278db44007e0804409000e9080d21b250c00041ac9dc001e08000a706dc38801405a7c00034040068002c080311900440081e605d63400ba0800373008d4080400803aa90080408068074ab0026208000430682bc84520800a2101b12880400801387211458800e0804bb500065c8028081399700147c800c080243d019734801e20f898000e02b60400426861e800940805215000300806e0fb06c0064d57c8c00124d7ee8000e0800fa300b69c802208003f1004608800c0800137029040807a025c6c0046020dc000561c4dd4009008017f303784480a608000ef34f03880020890d1f0000dc805e080b4b50002288102080824301056c80da1b3050012a02832c03f20229580034080010f238e308026,
  0xbc396c003008028d507c7a480640809cd90032dc804808005b308005cb002bed010a085574d000088802e08001f704c2cc81be0800185101d5080340802ff5000b2880d20800581c3423c804201c9e001c2080384b0036b480140800a310018ac80c4080055d9874a48018468324001460c71c002a04bc80001809786bd00001080040806c650025988078080013305b2d8802c189e0000482bacb00018080016f080049300bec101aa0b2474006a080005907726880feb009cc001c0802e570122f4815c080161305391c804a080b4bf000218801c080036d31dfa08032024fc40012080033b0141b8802a08067bd016c8480640f6e7c000806a23400220800c61007668802c0822c5b000170800a8977440020080015d080052f0141f5037803ad740286080041b00ccc0806c086718f0000488014080281f020840804e0800175201e6c803c251f0c00281773fc005a07dc58004e49911c002a0322080014,
  0x9d33c00a240c66002220812faf0002d4817408005cb00dcdc800a0c13e0010808000c595e59080540803c8505f9b88036080002b05790c8032080428300eac88016b7f384001208bb49b000048800602c24400020812f9b000398803a0393cc002a0816e710013b080ae080c9b5000edc81e04042a4005001d1340022070d70000c4a2ba8008057f6b8009c08018370cdae08178080004f09e61081ac082be250004a8812608035ef0015d4801208019972074e8801c080161924ef70802a080433701c854802a08060e90028f880021a7c4c001e080083f0204e8807609eaa0300000c8044331f1c0054022c94003a080065507b438802408002ef17139080d803fcc00060080005308000b526700100260800a9f28a6ec81e008003710ea0bc82bc061434002a02aeb8008608301250000a481a20800ce30089b88014080025f88cf10803a43af94008408019a3005e5c803208063d9000a90801e,
  0x984500004e08001010ec774800c0478e4002406f3ec0018080038f79ee6c80220804db30008d0807a080325d00bdec81e005738c0138080022d1c5de480102c72f40014021544000a080007f02b650800c14f2f8002c08007e10033a0807603af140042420210002c0804eb30005d880160800c6d0057248060142404001208003710238f8805a0612e40020080218500f71c804e0800fa1006c08807008000fb02aaf8800e4e0e5c001c544824000c08063c50004bc802c48f8bc00281c6a6400546bdc5401983afc1400e0080f82100045481367a6c4001f42be4d8008a20f23c00de14f458009a080314501d37c8002080009708000a33c3bb100280813c87000f008030081125d002820802a0800397007a1c800c08015370208d4804808008c30057b480720324c000180801d71084810806e01ed6401c0081907b00189c8080080bacb0036648048,
  0x804fa500b9c4801e3499380036096b1c00b008046f903d7b4802a081088b0001b8801c08002b307db2080a40800c11001538801e080285100077c811a080028d0384e8801c086a14d0000308048080875b000ae0801a082438f00006480165e0f80000c0800e4b0012788012080009508004490197dd001208095750001e0805c0803541001448801e04293401b4c68eec000c1276a4000c02124c0014085dd2b0001b4803a0806a7b0034f8803208002b300c45481180b9e7400bc022b34002835b14c001a032108016ca0a970002c0ab7b93000008815a161e7402300869fbf0000c4811803a77c00de604848004a46a134001235c080007e080095f03a0548034080524500927c804808024d70013bc8062080010f017818805e101cdc0026080064100fac0810c08029a70162d8804a457954000422cd1c000608000e9041d0080680800e3500319080ca08074e100a80c83ce,
  0x8079cd00048c800e78ba38000a080341900267c80240800a7b4000bc8200080061f00760c8018080146f012f4c800608054c5016760800408020e700112880780228780014080c4c9009940800a080305b0719c48024050b2c00683ac13c002808021a100c65480180805c8700039c80023cd430000c0800d2b006bd8815a0800e2f01da84803c045954001a08059e30005488072080b37d0041bc802208004450470708074080e125001a4880700f6978000e0802eeb034ed4806a08016cf00cbe8804e0804bad001d948182a45fe800ba308194003a0833f41000210801408006fb0bc49880281cbb58006008002c5017bf880d808036e300994880a2081fbe50000fc8038043ce400360803ebd001808806608122d1000854828e0804d9b0010c083489a30f0004008000e9025f5080320777c4001c0856fe70001a4805a5eb5a0009608005a7778fbc80204b2bcc00be08038d506a848802a0803c350005948018,
  0x800fef02fdfc80d8082a09500026482060804e53002e1080a20e1224002e32ea1000e4080052f584748808c3a35b0009c0613e8001221dfe4006c08112cf00105480360801ac9000cb08022080458f03c5c4807e08014d505595080600812e27002c108018080022d080037700f42100e6063874000408009d908e5fc803e08030850005508064080033b0052f8803e33356c00760ef6a005ea0ce493d000004806c0a5ff400b2080139f2e97d0803008334b500045080320290d4002e080004708001bb236431001808004090238808018cc7dd000a22a51b4004a232978006ac9c6e4000801dc84017413f1bc0042082528002a21eefc003008007d3002e5480360800dbd0199b8802e080037103348c802c2ef1a40042292b10001e1dd3dc013e06d7f8013006a48805ee0383c4003c7bf8f4000e08559a50000688060080c95f000848803a,
  0x18641c001c08002a514175c805a03d6f80086047b0400c48c8944005008111ad00319c81ba0802d4d00081080de0800f17078e64801a080130700f500800c080021d02bb98803008002b3007f58803408000e508000f174c2e100060897c3f00009c8114080027700e67c804207f4b8001e0800617255e7c800e01efb000540801d870da4c8807208016970b21848058080017f00ff3c813a149de002d60800eed0053d4816c140ea401a04ed41401621398e8001208071e101c754807e0800b2d8b8e08800c0721a000940227280018039408007e3be8b400aa294e78000a08028c106cb648036080016109ead8804808028ed000dc88006080033517163c808a0805675004b18802c639a3000280801db7003ae0800c08f7b41000018801e080570b02de34801a0801ae30033b8801612f6fc000601b5a0000c4d5a5800c008001151b748880c608000f104043481ee08001751c14e0827a,
  0x800d030d7be0800c0814225000978805632ae2c000a08db977000018813add0524002e5baef8003e01a464000c457f6c0030080120d07abac80040822f21000324802408032e9089b5c803eb09698013802637801e62f7d6c058c024aa400c208000df080082301a12100420a387c000c479674000a0800acf04c8908014183b08003c767990005a57d954001c08019db1d66f480180964e0300000c803c080159b058a4c803c08006d3026424801208011a1063120802424070801a60ae04c000c08008bd012f0480160805441027618801e0931a400d208017b901e79880260802ccb0085cc8006080025902771080341a3268003c3763b00026077e3c00b40801237181c0c8016080789701365080480800dd5043740823c039bf801f018a8a8006c080010f0e1090800c026d1800185a6a98000e50e52c0046020520000e,
  0x87d3bf000024800873e644001c08007cf04e714800e1e6560000aa89e4c005408001b10374ac80cc0a9c14000608003cb01794080ce0800d852e465c805408005950a9ba4805e0c0cc00002c186f4007874c26c001e0362b0003a53367c001a080c3470008f8807004ef480030c27348003cb43db002c0076970024008037a9066d9080f607513c0010080003d06cc3c8144080009701f8fc809e027f2000701aaf0000ec0803dcf01ad88805e0805e49000ffc800614ece000080ef2100022ca4c1c0024080122b003d74800207c24000ae080599900227c80ee763b4800bc080050b07783082e608053ab0002c4831217fbe0002c0802c41069d18800a2964b400600806c7700711c804a08002bd00f5e0804204b5bc00060800a7f00c23080124df65400349ddebc00ba085325d0002d0805a15e8d4001e,
  0x80044901e564801e080096b048b708002162c4c000a08009c71dd948802a03e16c000804822c003c0802a4f001b04801c067df400120800971cf3e40802a02d7bc0002080958f000608804c28f290000c0801bf700fe8880f003955800f208001a5084dcc80e40dcec4005e080008b080015149eff10090255bd00066889104004e084d4f7000198801810000170cb658803c08042cb0008408044064e38006c080013d261e6080720800a1f4af2e4800a45f0a800300800989009d088002cb80b40016054d98008a0800e59005f4c807a08038570657b0811e08018b900cd8c827608006790a1dd88014083941f000280801e3fd43c0034080133725152c801a0806fcb003838802e0317dc001e0491d000ea272f94020421471c00f83918140012080026500e7e08018129a7000d80803bb70116c0800c080159b17c5d882040800293009be082040812cf1003718800a,
  0xd793c00421c5188000a92589c00143d5dc40018080b22d000d048010087585d00003c802a08010a5003b2880aa0800b1b0160c480421f4560012607ef3401cc07896c008a0d7e38019e2c34e40056080041b0547408054027db80022080080515891c80660fdf980008080438d00245880fc81f880041e0841eb1000054800601bfa8000e0800e6b0023ec802808014bd0bac548014080d2350008bc802e080cd63005f28802a0217d400440800751022574801c08004c10077f48032899510005a0801e2f0c139482049f292c01260545a800900270f800ba08067cd011324801608221bd001338801208057af00048c801e366df8001e0801a7d006624800c0fd32c002a080c7fd00030080c017e980001411a5780006080017b01573480ac080222106339c806c0347c400d2080016f08001cd0cefb9003255ad3403f60800e35028378802e,
  0x80969d009c3880040807ef7000de08014051368008e029f04001e04b960000c089d28b0000a8800608b0e21000024802006a5f4001604ad90002608026650105f480a00807597000d5c8026080090706c658803403fcf0005a020bd4005c08d9a400460800eb70045788062080118302407c806408005cf0284c481e23ab5480120063538000a075abc00540802c4104038c800608008415f8d4080b4082a280012080099b005c4c80b006360403960863df90001e8815a0cf36c001a0803c17002840800608009250373fc803408002f930dfd480fc0800125070164802c080f8e700453480183788e4000a08502cd000138801208005170a2864807a652d2000ac1906f801d4088ce0018240911400280800b293fb3f4802a0801a6b00430880e60800089080022d06a695401602820000080803e4100041080dc023b6800cc186360007201c6a400b0,
  0x8003b937532080300dae40001e080a6cd0005fc801e080084100f42880964925d400be08008dba04b20802a0c55bc02420801639000d58804c6264f00074156b4800640800cbb49b60081102285e00076080ee81001cd4803208000e308003350228d101ec080229d00201881c00800eed02df78803608ad17f000024801806294c000208001a503f7788004160f50007820fca00062b38664002a0514e80028080007f1e0df880440ee010008e080795d001b248092121f10001e48254c0052028fb000329a6354000608074e10006a0802242a344063205346801b0080032b01dc188048091b21d000038800a08008232058248006061218001a05264c000408022e100cb7c80ea0801b590450788042080008308002590ddf1d00020800371023870805a080a691008174805e020fa0009e0803dc90215e4801c0801c2d0130ec805401fb3c0036c1acb80038,
  0x823e57000064802a080007f2c6f208028080013d023b50804208001df06b9ac80020800a6fb1bcc880540801741098ea080e20803c650035ac80ea0800101631c988176029d3404a2043578001a0800185080020900f6f500841fdd8c000a080021d64864880e60b099c008201fbd8003c8da8c0004e08009f502538c804a7ad83000360802eb1002164800c08000b501999c802a08133910003b88010c19098009608011f5014b4480920a4a781000008807c1fa2b000607287f0001a080029306edac801608069c501a070803e0439c4008a0801e010126a080a0080008b021c608096080de3d001e9c8012080079d03e490803602ee6c001e05f508055a0800b03001b04801c08029a70382bc8012080008b080017b1a3809004e08001cd00fc9c806e08001390801208022080024bb0fb14805c1564b400c60801069001678800c02cd400072080074b05a9a4802a159208003a0200dc00180800a630015b48062,
  0x1e5280006608021c700eb2c802408007e104cbfc801e093746d0000308014703f18004062314800264f11a4001e0800aa90cad00804602e644002a0800e5d0c612080080c6070002a081131d00011c802e0811737002fa0802a0597cc003c0828bb90000b4801416be44001e0800cfb064370806408127fd0026e8808a1a9cdc002a08001c101a40080120a555bd00000c805c233d04001c0813fcd000e7c803c0ba1ec0002931bb0002808000350c7ce0801e08052c7000a148014089871100006480fc09e79400e4080012500cae483100800a9711c18480180800029082c14c05c05936c001608202c70013988380b18f68002208002cf019be4805615513800280813d83003498803608006490030cc801a01d618005205f67c00440f755c0126083f2b7000170801c0800e7500f9d8807203fe34001a080006b08000831608a10030227fc0001e080ced70035748048,
  0x88f23d0000a08034200358002001c0180024088964100005080120878ba10000c4807208291f1000178800c0d6bb0005808002930178208084021468000808009eb004e0880a0080483d03f61880806cc3e802b0334c3804820d37e400240b44fc0052278f580012081888d00228c806e3e7a58000436ccf00080c03eb00070080082700f930801a0801529000d64800c255b840016abb6280020080033dc0f6c880100801b3100aa28806208006a31314d48016080725500025880201adfe800062af05c002a08006f700d408800c080618b00cdd0801e080015b2a973c804c08486290002c48036083d64b00039080e408000894ea908801e063b6400260802f5700110080160d212c000c0801c4f16d9dc8026060a900028ac45e0000e0802d890005ec80e4040db405a0081782100021482dc083212f00007c8006094138b000028808208001cf00e754805a,
  0x3563a800960800a570f63ec83ca08001e7025b488008080848b000428804204bfbc008211ad80007e080478303744c80140801271004eac800ca9e29c000608043e1005e78805a852fec000c080199900215c803a080402b0165d8807808003b300dde8801e3301d4000208001b701bf58805e080510b0007748030080015101158c807e08099f1001470801808069f700e580800c0800db70595c8800e5ab1f4002e08497a10003f0809007c230002408005cb020658800e293c240010069594002c08009ad00280c813208005bf003a30823e029484026408001af32fd8480cc188f640054cb6bd400cc08002a10076ec826a08007f700aaa080d45885a8000c08054df0062e080360963740028080174108f61c8018080b53f00032480080801e49006f048066031328003a080028d08003590060550026080d4630001488018080023b00e248803c0800a49b6c5308096083bff900004c80060815b890014a8800c,
  0x81700b0000b48156080006d08000c502a229023c046c40000a0803bf50034ec805a2ac5b801ac05cb60002a0813fbd00038c8012089ab3500003880ca0804285001a64805034d17400122ced50004e0800b5700c8b4800c19f7fc00160801537021090802423abb8004408025ab0009e08082118ca40050931e5c004c080044f01db2c80421ad060007a15e05c00c0023b1c005e080188500381082460800a7f00263480ea08bec5700003080da12a2d403fa40c6f8018008339130001c8800e92227c0088080130d00725480141b15ec00060800b89008278806603227c0010080020b0e00f48002114158002a05d134002a083d5d300013080223f39240054021dec0002080018508bfc08060080017f08006ad00c581016604a7fc000220c290002808dae000303e8e000006081a85700069c8032181c9000b205331c03aa,
  0x80457702d408809c8ff310003c0806c29000df88006086664001208000b50498a8801e080b2ff0011ac801808142b50000e4803e30538000640800a8100b2f8803608014cb00ad4c80241bebec006008478390000b48012080a985006660800c080139d3867d8804408004bd012c8080340800d3d05c9b880180801421017b08808a080007f0c057c80500688fc043837b30402820820d470005c0805e0229bc00421e2b8000781a241000f0080012507005080866ac334000601a2d8001c08059f3001f20805c0805d3100b0d8801c08026dd0021908044b7fd18008e08fbe3300002480ce0800167126b90801e0800335009c1c8006153b980076543cfc001e09564000421459a4000c08087a100021c8072080024b00e1c080060803b9b01b42c800811a77c004c085a89500015c8006080058100e880804e080065300393c8068654fac010c0809c4d001be4819208647b9000048817a,
  0x5da2c00a403710c014269fe88023c089420b0000e082c2098e87f00000c803e58b2e0000c1a0ac8001e080399b00050c80700ac7f4001e0810f79000bd0807e1c4814019405fbe4004c080031300639c800808092ad00842c8048052ae4001e08016750264088034080092f005490803202e64c00340c416400182a651c0006080094300220880a40810c690000e0811408000ef015a28809c08006b9002e408016080dfa3000684802a11a0c000360872e4100011483da2a2a2002a60801bbf00205c804e080315d0071488022080e749000354804208009719d0cb0800e14ec940030081053d000a24815a08000e50800161054fc1000c54229800660222e4007e031260000c1315c8003cc08eb000960263f400840d47cc00620e3e1800460e1ec4001414911400583cf27c000e08002dd0b157880700951480018,
  0x82be0700018080601000017671340807e081001b00029480020800c910cfd408012b474540016080045d072a5080060613ec00ea0806a07003ab0804e0256d4001208009052cc910803601aa0c004e0805f11000708802c08005f300e89080040801cb50038588074080017b31c480804208001f7032d5c803a08000494bcbb8802a080233301bf6c80300814bb10013448020080015bb3b294820808002dd02c93480aa030250001601f254003e5727c800be73d31c005a353e68051008001c90219a8800e2d4b4c00b817b20c002c0659cc002ea94c8800201df5d800300be648000a69162c0056c29cf8005a059dac001c1042d40024d5576c00660800e091d7a6880d2080028785974c800808003fb009304805a57fa900034080e1fd0016f8815e02029c003093ee7c002e082767f00051080080849dab00034080641a0718002a,
  0x80404301a448801a025aa4000a08003135f3460809008002f5cc53408018084a6170001b08012a3f94400120800b3f9ab9488014080048b28fae0806a2b1bd4001832c6c4009608010bb00d7d08024083365f00088880141b130004a422ac0800e836c7c80024080c917000960805408009230389888006a771140014080007f03910c803a080023300b37083ae0800bdd279f848078080d8d700021c801430217c0054345b54000a080b3270025e0802401a0b8003e15a184001608004e102c8b08018080002908001b70d68010018027870003c0868753000048805c9491e000180c8c90000c1165e800660801ca50868f48010262fbc001e2e14f000c21165b4007e3a3ab0019e2138bc05cab215a000428124640040080166d09d3bc8018080035900ef7c8006459960000e080157d01670c80521a18a0001408f4c7f000028801c,
  0x134560002a4108fc01a80802abb05e26c82de08006cd02b100801608107990001a480020812f010015d080465d3c3c000c34602c000e27de70003c0802e390005d880160800a670069b480320879579000028809a0ef52c0024080220f001554807a22d1f80042080033d019acc804c3500040030080065b1a2fbc80b408050530053f4801208055f30002d0801408001fd08002e7016aa90058080016100a3f880f008001c1c4ba6880fe02682401d4c0c8e400160807b3b0002e8808408013af00d80080320800be12553bc8042080007108002770f318900180800e9b0021388004020d6000241d7d980062c58f4c05280802f0b004b9480d201e220000a08004070800515003f25006c083421d0000b48008b8afa40034080ecf30002948062081a53d000088804808047dd034648804006283800420800eb110c5fc801e08150e3000528802a2f031c0048080871d0046748054041b5c003c01bad4001e,
  0x8006170a115c802401d38c0042107cc8000a080119b01566c801e0b2098002c5a8a5000180804e0b000340800a08012b90283a4803608000c517bd40800808795f1000190802808427df0001e0802a0800eed0e9f4c802008066010063348010080101f0178a48044080a7ed00075486d80800833161714801c23bddc004a080094d0226888070080046900d2d8803008003a901a3b880786e8e780030225b280030a321380006080039708005cf00471d00560801f01001b80803c2f23a8003a08cb36f000024801e1dffe800240806ee90018f0800e080dfc7000134802a080017503e9e0800a080253100731480140800f67051a5480b4398384000a33af680068353078006a074b44005c0804ce7000bfc80c00a908400820800f6b0010f8804e050acc00e40802cef03573c83f268ac400030,
]

theorem S0 : RSFrame.seg 52999874000000 52999874997686 0x410400000510500114110514114451554515455454515555515554555555455515555555555555555555555545555555555555555555555555555555555555551555551555555555555555555555515511555555555555555455455555555555555555555555555555555555555555555555515555555555555555555555551555515555555455555515555555555555515555555555555515455555555555555555555555555555555555555555555555551555555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555554455555555555555551554555555555555555555555555555455555515555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555554555555555555555555555555555555554554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999873991808 0x0 D0 7590 = true := by decide +kernel

theorem F : RSFrame.finOK 52999874000000 52999875000000 52999874997686 0x410400000510500114110514114451554515455454515555515554555555455515555555555555555555555545555555555555555555555555555555555555551555551555555555555555555555515511555555555555555455455555555555555555555555555555555555555555555555515555555555555555555555551555515555555455555515555555555555515555555555555515455555555555555555555555555555555555555555555555551555555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555554455555555555555551554555555555555555555555555555455555515555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555554555555555555555555555555555555554554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999874 * 1000000 ≤ n → n < 52999875 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999874000000 52999873991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999874 <= b) (hhi : b < 52999875) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999874 52999875 RSData.cov b hb hlo hhi
