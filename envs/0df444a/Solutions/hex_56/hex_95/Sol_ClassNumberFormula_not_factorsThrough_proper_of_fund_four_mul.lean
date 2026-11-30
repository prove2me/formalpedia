-- Prove2me | solution 1 for ClassNumberFormula.not_factorsThrough_proper_of_fund_four_mul
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-29T20:07:22.587138+00:00
-- url     : https://prove2.me/submissions/09d9f095-3138-4542-85e6-26f772444f6e

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

open NumberField DirichletCharacter
open ClassNumberFormula

/-- Glue lemma: if `χ` factors through `m`, then `χ p = 1` for every `p ≡ 1 [MOD m]`
coprime to the level. Assembled from `factorsThrough_iff_ker_unitsMap`: the unit of `p`
at the level maps to `1` under `ZMod.unitsMap`, hence lies in the kernel of `χ.toUnitHom`. -/
theorem aux_glue {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {m p : ℕ}
    (hm : m ∣ N) (hft : DirichletCharacter.FactorsThrough χ m)
    (hpm : p ≡ 1 [MOD m]) (hpc : p.Coprime N) : χ p = 1 := by
  have hker : (ZMod.unitsMap hm).ker ≤ χ.toUnitHom.ker :=
    (DirichletCharacter.factorsThrough_iff_ker_unitsMap hm).mp hft
  set u : (ZMod N)ˣ := ZMod.unitOfCoprime p hpc with hu
  have hum : ZMod.unitsMap hm u = 1 := by
    apply Units.ext
    have h1 : ((ZMod.unitsMap hm u : (ZMod m)ˣ) : ZMod m) = (p : ZMod m) := by
      rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime]
      exact ZMod.cast_natCast (R := ZMod m) hm p
    have h2 : (p : ZMod m) = ((1 : (ZMod m)ˣ) : ZMod m) := by
      rw [Units.val_one, ← Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff p 1 m).mpr hpm
    rw [h1, h2]
  have hu1 : χ.toUnitHom u = 1 := MonoidHom.mem_ker.mp (hker (MonoidHom.mem_ker.mpr hum))
  have h3 : χ u = 1 := by
    have h := congrArg (fun v : ℂˣ => (v : ℂ)) hu1
    rwa [MulChar.coe_toUnitHom, Units.val_one] at h
  have h4 : (u : ZMod N) = (p : ZMod N) := ZMod.coe_unitOfCoprime p hpc
  calc χ p = χ u := by rw [h4]
    _ = 1 := h3

/-- `(z.natAbs : ℤ) = |z|`. -/
theorem aux_natAbs_cast (z : ℤ) : (z.natAbs : ℤ) = |z| := by
  by_cases h : 0 ≤ z
  · rw [Int.natAbs_of_nonneg h, abs_of_nonneg h]
  · have h' : z < 0 := lt_of_not_ge h
    rw [Int.ofNat_natAbs_of_nonpos (le_of_lt h'), abs_of_neg h']

/-- Oddness passes to `natAbs`. -/
theorem aux_odd_natAbs {z : ℤ} (hz : z % 2 = 1) : Odd z.natAbs := by
  rw [Nat.odd_iff]
  have h2 : ((z.natAbs % 2 : ℕ) : ℤ) = 1 := by
    rw [← Int.ofNat_mod_ofNat, aux_natAbs_cast]
    by_cases h : 0 ≤ z
    · rw [abs_of_nonneg h]; exact hz
    · have h' : z < 0 := lt_of_not_ge h
      rw [abs_of_neg h']; omega
  have hlt : z.natAbs % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

/-- The Jacobi symbol at a number congruent to `1` modulo the second argument is `1`. -/
theorem aux_J_one {x q : ℕ} (hq0 : q ≠ 0) (h : x ≡ 1 [MOD q]) :
    jacobiSym (x : ℤ) q = 1 := by
  have hpk : (x : ℤ) % ((q : ℕ) : ℤ) = ((1 % q : ℕ) : ℤ) := by
    rw [Int.ofNat_mod_ofNat]
    congr 1
  calc jacobiSym (x : ℤ) q
      = jacobiSym ((x : ℤ) % ((q : ℕ) : ℤ)) q := jacobiSym.mod_left _ _
    _ = jacobiSym ((1 % q : ℕ) : ℤ) q := by rw [hpk]
    _ = 1 := by
        by_cases hk1 : q = 1
        · rw [hk1]; exact jacobiSym.one_right _
        · have h1lt : 1 < q := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq0, hk1⟩
          have h1mod : (1 % q : ℕ) = 1 := Nat.mod_eq_of_lt h1lt
          rw [h1mod]; exact jacobiSym.one_left _

/-- The Jacobi symbol at a prime `ℓ`, at a number congruent to a non-residue `r`, is `-1`. -/
theorem aux_J_prime {ℓ x r : ℕ} [Fact ℓ.Prime] (hxr : x ≡ r [MOD ℓ])
    (hr : legendreSym ℓ (r : ℤ) = -1) (hrlt : r < ℓ) :
    jacobiSym (x : ℤ) ℓ = -1 := by
  have hmodℓ : (x : ℤ) ≡ (r : ℤ) [ZMOD ℓ] := by
    rw [Int.natCast_modEq_iff]
    exact hxr
  have hmodℓ' : (x : ℤ) % (ℓ : ℤ) = (r : ℤ) % (ℓ : ℤ) := hmodℓ
  have hreq : (r : ℤ) % (ℓ : ℤ) = (r : ℤ) :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hrlt)
  calc jacobiSym (x : ℤ) ℓ = legendreSym ℓ (x : ℤ) :=
      (jacobiSym.legendreSym.to_jacobiSym ℓ (x : ℤ)).symm
    _ = legendreSym ℓ (r : ℤ) := by
        have e1 : legendreSym ℓ (x : ℤ) = legendreSym ℓ ((x : ℤ) % (ℓ : ℤ)) :=
          legendreSym.mod ℓ _
        have e2 : legendreSym ℓ (r : ℤ) = legendreSym ℓ ((r : ℤ) % (ℓ : ℤ)) :=
          legendreSym.mod ℓ _
        rw [e1, e2, hmodℓ', hreq]
    _ = -1 := hr

/-- Subcase A witness: if a prime `ℓ ∣ q` does not divide `m`, there is a prime `p > N`
with `p ≡ 1 [MOD m]`, `p` coprime to `N`, `J(p | q) = -1` and `p ≡ 1 [MOD w]`.
The residue is CRT on `(N/ℓ, ℓ)`: `1` mod `N/ℓ`, a non-residue `r` mod `ℓ`. -/
theorem aux_subcaseA {N q w m ℓ : ℕ} (hN0 : N ≠ 0) (hq0 : q ≠ 0) (hm : m ∣ N)
    (hℓp : ℓ.Prime) (hℓq : ℓ ∣ q) (hℓm : ¬ ℓ ∣ m) (hℓN : ℓ ∣ N) (hℓ2 : ℓ ≠ 2)
    (hℓsq : ¬ ℓ ∣ N / ℓ) (hdiv : q / ℓ ∣ N / ℓ) (hw : w ∣ N / ℓ) :
    ∃ p, p.Prime ∧ p > N ∧ p ≡ 1 [MOD m] ∧ p.Coprime N ∧
      jacobiSym (p : ℤ) q = -1 ∧ p ≡ 1 [MOD w] := by
  haveI : Fact ℓ.Prime := ⟨hℓp⟩
  have hℓ0 : ℓ ≠ 0 := hℓp.ne_zero
  -- Non-residue `r` modulo `ℓ`.
  obtain ⟨a₀, ha₀⟩ := quadraticChar_exists_neg_one (F := ZMod ℓ) (by
    rw [ZMod.ringChar_zmod_n]; exact hℓ2)
  set r := a₀.val with hrdef
  have hrlt : r < ℓ := ZMod.val_lt a₀
  have hrcast : ((r : ℤ) : ZMod ℓ) = a₀ := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val a₀
  have hr : legendreSym ℓ (r : ℤ) = -1 := by
    show quadraticChar (ZMod ℓ) ((r : ℤ) : ZMod ℓ) = -1
    rw [hrcast]; exact ha₀
  have hℓr : ¬ ℓ ∣ r := by
    intro hdivr
    have h0 : ((r : ℤ) : ZMod ℓ) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hdivr
    rw [h0] at hrcast
    rw [← hrcast, quadraticChar_zero] at ha₀
    exact absurd ha₀ (by norm_num)
  -- CRT residue `a`: `a ≡ 1 [MOD N/ℓ]`, `a ≡ r [MOD ℓ]`.
  have hcopNℓ : (N / ℓ).Coprime ℓ := (hℓp.coprime_iff_not_dvd.mpr hℓsq).symm
  set a := (Nat.chineseRemainder hcopNℓ 1 r).val with hadef
  have ha1 : a ≡ 1 [MOD N / ℓ] := (Nat.chineseRemainder hcopNℓ 1 r).prop.1
  have har : a ≡ r [MOD ℓ] := (Nat.chineseRemainder hcopNℓ 1 r).prop.2
  -- `m ∣ N / ℓ`, hence `a ≡ 1 [MOD m]`.
  have hcopmℓ : m.Coprime ℓ := (hℓp.coprime_iff_not_dvd.mpr hℓm).symm
  have hmdiv : m ∣ N / ℓ := by
    have hN : N = ℓ * (N / ℓ) := (Nat.mul_div_cancel' hℓN).symm
    have hmdvd : m ∣ ℓ * (N / ℓ) := hN ▸ hm
    exact hcopmℓ.dvd_of_dvd_mul_left hmdvd
  have ha1m : a ≡ 1 [MOD m] := Nat.ModEq.of_dvd hmdiv ha1
  -- `a` is coprime to `N`.
  have hacopℓ : a.Coprime ℓ := by
    have h := har.gcd_eq
    show Nat.gcd a ℓ = 1
    rw [h]
    exact (hℓp.coprime_iff_not_dvd.mpr hℓr).symm
  have hacopNℓ : a.Coprime (N / ℓ) := by
    have h := ha1.gcd_eq
    show Nat.gcd a (N / ℓ) = 1
    rw [h]
    exact Nat.gcd_one_left _
  have hacop : a.Coprime N := by
    have hN : N = ℓ * (N / ℓ) := (Nat.mul_div_cancel' hℓN).symm
    rw [hN, Nat.coprime_mul_iff_right]
    exact ⟨hacopℓ, hacopNℓ⟩
  -- Dirichlet: a prime `p > N` in the class of `a`.
  obtain ⟨p, hpgt, hpp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq N hN0 hacop
  have hp1m : p ≡ 1 [MOD m] := (Nat.ModEq.of_dvd hm hpa).trans ha1m
  have hpcop : p.Coprime N := by
    show Nat.gcd p N = 1
    rw [hpa.gcd_eq]
    exact hacop
  have hNℓdvd : N / ℓ ∣ N := ⟨ℓ, (Nat.div_mul_cancel hℓN).symm⟩
  have hp1Nℓ : p ≡ 1 [MOD N / ℓ] := (Nat.ModEq.of_dvd hNℓdvd hpa).trans ha1
  have hp1w : p ≡ 1 [MOD w] := Nat.ModEq.of_dvd hw hp1Nℓ
  -- `J(p | q) = -1` by splitting `q = ℓ * (q/ℓ)`.
  have hJq : jacobiSym (p : ℤ) q = -1 := by
    have hq : q = ℓ * (q / ℓ) := (Nat.mul_div_cancel' hℓq).symm
    have hqℓ0 : q / ℓ ≠ 0 := by
      intro hzero
      have h := Nat.mul_div_cancel' hℓq
      rw [hzero, mul_zero] at h
      exact hq0 h.symm
    have hJ1 : jacobiSym (p : ℤ) (q / ℓ) = 1 :=
      aux_J_one hqℓ0 (Nat.ModEq.of_dvd hdiv hp1Nℓ)
    have hJℓ : jacobiSym (p : ℤ) ℓ = -1 :=
      aux_J_prime ((Nat.ModEq.of_dvd hℓN hpa).trans har) hr hrlt
    calc jacobiSym (p : ℤ) q = jacobiSym (p : ℤ) (ℓ * (q / ℓ)) :=
        congrArg (fun k => jacobiSym (p : ℤ) k) hq
      _ = jacobiSym (p : ℤ) ℓ * jacobiSym (p : ℤ) (q / ℓ) :=
          jacobiSym.mul_right' _ hℓ0 hqℓ0
      _ = -1 := by rw [hJℓ, hJ1, neg_mul, one_mul]
  exact ⟨p, hpp, hpgt, hp1m, hpcop, hJq, hp1w⟩

/-- Subcase B witness: if `q ∣ m` (and `m` is proper in `N = w * q`), there is a prime
`p > N` with `p ≡ 1 [MOD m]`, `p` coprime to `N`, `J(p | q) = 1` and `p ≡ c [MOD w]`,
where the residue `c` mod `w` is prescribed and satisfies `c ≡ 1 [MOD k]` for every
proper divisor `k` of `w`. The residue is CRT on `(w, q)`: `c` mod `w`, `1` mod `q`. -/
theorem aux_subcaseB {N q w c m : ℕ} (hN0 : N ≠ 0) (hq0 : q ≠ 0) (hm0 : m ≠ 0)
    (hwq : N = w * q) (hwqcop : w.Coprime q) (hcw : c.Coprime w)
    (hkc : ∀ k : ℕ, k ∣ w → k < w → c ≡ 1 [MOD k])
    (hm : m ∣ N) (hm_lt : m < N) (hqm : q ∣ m) :
    ∃ p, p.Prime ∧ p > N ∧ p ≡ 1 [MOD m] ∧ p.Coprime N ∧
      jacobiSym (p : ℤ) q = 1 ∧ p ≡ c [MOD w] := by
  obtain ⟨k, hk⟩ := hqm
  have hkdvd : k ∣ w := by
    have h2 := hm
    rw [hk, hwq, mul_comm w q] at h2
    exact (mul_dvd_mul_iff_left hq0).mp h2
  have hklt : k < w := by
    by_contra hcon
    push_neg at hcon
    have hle : q * w ≤ q * k := Nat.mul_le_mul_left q hcon
    have hNm : N ≤ m := by
      calc N = q * w := by rw [hwq, mul_comm]
        _ ≤ q * k := hle
        _ = m := hk.symm
    omega
  -- CRT residue `a`: `a ≡ c [MOD w]`, `a ≡ 1 [MOD q]`.
  set a := (Nat.chineseRemainder hwqcop c 1).val with hadef
  have hac : a ≡ c [MOD w] := (Nat.chineseRemainder hwqcop c 1).prop.1
  have ha1 : a ≡ 1 [MOD q] := (Nat.chineseRemainder hwqcop c 1).prop.2
  have ha1k : a ≡ 1 [MOD k] := (Nat.ModEq.of_dvd hkdvd hac).trans (hkc k hkdvd hklt)
  have hqcopk : q.Coprime k := (hwqcop.coprime_dvd_left hkdvd).symm
  have ha1m : a ≡ 1 [MOD m] := by
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hqcopk).mp ⟨ha1, ha1k⟩
    rwa [← hk] at h
  -- `a` is coprime to `N`.
  have hacopw : a.Coprime w := by
    show Nat.gcd a w = 1
    rw [hac.gcd_eq]
    exact hcw
  have hacopq : a.Coprime q := by
    show Nat.gcd a q = 1
    rw [ha1.gcd_eq]
    exact Nat.gcd_one_left _
  have hacop : a.Coprime N := by
    rw [hwq, Nat.coprime_mul_iff_right]
    exact ⟨hacopw, hacopq⟩
  -- Dirichlet: a prime `p > N` in the class of `a`.
  obtain ⟨p, hpgt, hpp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq N hN0 hacop
  have hp1m : p ≡ 1 [MOD m] := (Nat.ModEq.of_dvd hm hpa).trans ha1m
  have hpcop : p.Coprime N := by
    show Nat.gcd p N = 1
    rw [hpa.gcd_eq]
    exact hacop
  have hJ1 : jacobiSym (p : ℤ) q = 1 :=
    aux_J_one hq0 ((Nat.ModEq.of_dvd ⟨w, by rw [hwq, mul_comm]⟩ hpa).trans ha1)
  have hpcw : p ≡ c [MOD w] := (Nat.ModEq.of_dvd ⟨q, hwq⟩ hpa).trans hac
  exact ⟨p, hpp, hpgt, hp1m, hpcop, hJ1, hpcw⟩

/-- Evaluation, case `v = 2` (`d = 4 * m0`, `m0 % 4 = 3`): for an odd prime `p`,
the Kronecker symbol is `χ₄ p * J(p | m0.natAbs)`. The factor `4` in `d` is stripped
by `jacobiSym.div_four_left`; then reciprocity, where the sign factors combine to
exactly one power of `χ₄ p` because `m0 ≡ 3 [MOD 4]` when `m0 ≥ 0` and
`m0.natAbs ≡ 1 [MOD 4]` (with the sign from `jacobiSym.neg`) when `m0 < 0`. -/
theorem aux_eval2 {d m0 : ℤ} (heq : d = 4 * m0) (hm3 : m0 % 4 = 3)
    {p : ℕ} (hpp : p.Prime) (hpodd : Odd p) :
    kroneckerSymbol d p = ZMod.χ₄ (p : ZMod 4) * jacobiSym (p : ℤ) m0.natAbs := by
  have hp2 : p ≠ 2 := by
    rcases hpodd with ⟨k, hk⟩; omega
  have hfact2 : p.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdiv
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp hdiv).symm
  have hkron : kroneckerSymbol d p = jacobiSym d p := by
    unfold ClassNumberFormula.kroneckerSymbol
    rw [if_neg (by have := hpp.pos; omega : p ≠ 0), hfact2]
    simp
  have hd4 : d % 4 = 0 := by omega
  have hpmod2 : p % 2 = 1 := Nat.odd_iff.mp hpodd
  have hdp : jacobiSym d p = jacobiSym m0 p := by
    have h : jacobiSym (d / 4) p = jacobiSym d p := jacobiSym.div_four_left hd4 hpmod2
    rw [show d / 4 = m0 by omega] at h
    exact h.symm
  rw [hkron, hdp]
  by_cases hm0nn : 0 ≤ m0
  · have ht : (m0.natAbs : ℤ) = m0 := Int.natAbs_of_nonneg hm0nn
    have ht4 : m0.natAbs % 4 = 3 := by
      have h : ((m0.natAbs % 4 : ℕ) : ℤ) = 3 := by
        rw [← Int.ofNat_mod_ofNat, ht]; exact hm3
      have hlt : m0.natAbs % 4 < 4 := Nat.mod_lt _ (by norm_num)
      omega
    have htodd : Odd m0.natAbs := by
      rw [Nat.odd_iff]; omega
    have hfac : (-1 : ℤ) ^ (m0.natAbs / 2 * (p / 2)) = ZMod.χ₄ (p : ZMod 4) := by
      have hodd : _root_.Odd (m0.natAbs / 2) := by
        rw [Nat.odd_iff]; omega
      rw [pow_mul, hodd.neg_one_pow]
      exact (ZMod.χ₄_eq_neg_one_pow (n := p) (Nat.odd_iff.mp hpodd)).symm
    calc jacobiSym m0 p = jacobiSym ((m0.natAbs : ℤ)) p :=
        congrArg (fun x : ℤ => jacobiSym x p) ht.symm
      _ = (-1 : ℤ) ^ (m0.natAbs / 2 * (p / 2)) * jacobiSym (p : ℤ) m0.natAbs :=
          jacobiSym.quadratic_reciprocity htodd hpodd
      _ = ZMod.χ₄ (p : ZMod 4) * jacobiSym (p : ℤ) m0.natAbs := by rw [hfac]
  · have hm0neg : m0 < 0 := lt_of_not_ge hm0nn
    have ht : (m0.natAbs : ℤ) = -m0 := Int.ofNat_natAbs_of_nonpos (le_of_lt hm0neg)
    have ht4 : m0.natAbs % 4 = 1 := by
      have h : ((m0.natAbs % 4 : ℕ) : ℤ) = 1 := by
        rw [← Int.ofNat_mod_ofNat, ht]; omega
      have hlt : m0.natAbs % 4 < 4 := Nat.mod_lt _ (by norm_num)
      omega
    have hm0_eq : m0 = -((m0.natAbs : ℤ)) := by rw [ht, neg_neg]
    calc jacobiSym m0 p = jacobiSym (-((m0.natAbs : ℤ))) p :=
        congrArg (fun x : ℤ => jacobiSym x p) hm0_eq
      _ = ZMod.χ₄ (p : ZMod 4) * jacobiSym ((m0.natAbs : ℤ)) p := jacobiSym.neg _ hpodd
      _ = ZMod.χ₄ (p : ZMod 4) * jacobiSym (p : ℤ) m0.natAbs := by
          rw [jacobiSym.quadratic_reciprocity_one_mod_four ht4 hpodd]

/-- Evaluation, case `v = 3` (`d = 8 * m1`, `m1` odd): for an odd prime `p` with
`p % 4 = 1`, the Kronecker symbol is `χ₈ p * J(p | m1.natAbs)`. The factor `4` in
`d` is stripped by `jacobiSym.div_four_left`, leaving `J(2 * m1 | p) = χ₈ p * J(m1 | p)`;
and `J(m1 | p) = J(p | m1.natAbs)` because the reciprocity sign is trivial when
`p ≡ 1 [MOD 4]` (and the sign from `jacobiSym.neg` is `χ₄ p = 1`). -/
theorem aux_eval3 {d m1 : ℤ} (heq : d = 8 * m1) (hm1odd : m1 % 2 = 1)
    {p : ℕ} (hpp : p.Prime) (hpodd : Odd p) (hp4 : p % 4 = 1) :
    kroneckerSymbol d p = ZMod.χ₈ (p : ZMod 8) * jacobiSym (p : ℤ) m1.natAbs := by
  have hp2 : p ≠ 2 := by
    rcases hpodd with ⟨k, hk⟩; omega
  have hfact2 : p.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdiv
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp hdiv).symm
  have hkron : kroneckerSymbol d p = jacobiSym d p := by
    unfold ClassNumberFormula.kroneckerSymbol
    rw [if_neg (by have := hpp.pos; omega : p ≠ 0), hfact2]
    simp
  have hd4 : d % 4 = 0 := by omega
  have hpmod2 : p % 2 = 1 := Nat.odd_iff.mp hpodd
  have hdp : jacobiSym d p = jacobiSym (2 * m1) p := by
    have h : jacobiSym (d / 4) p = jacobiSym d p := jacobiSym.div_four_left hd4 hpmod2
    rw [show d / 4 = 2 * m1 by omega] at h
    exact h.symm
  have hsodd : Odd m1.natAbs := aux_odd_natAbs hm1odd
  have hfac1 : (-1 : ℤ) ^ (m1.natAbs / 2 * (p / 2)) = 1 := by
    have hp2' : p / 2 = 2 * (p / 4) := by omega
    have hEven : _root_.Even (m1.natAbs / 2 * (p / 2)) :=
      ⟨m1.natAbs / 2 * (p / 4), by rw [hp2']; ring⟩
    exact hEven.neg_one_pow
  have hJs : jacobiSym ((m1.natAbs : ℤ)) p = jacobiSym (p : ℤ) m1.natAbs := by
    rw [jacobiSym.quadratic_reciprocity hsodd hpodd, hfac1, one_mul]
  have hJm1 : jacobiSym m1 p = jacobiSym (p : ℤ) m1.natAbs := by
    by_cases hm1nn : 0 ≤ m1
    · have ht : (m1.natAbs : ℤ) = m1 := Int.natAbs_of_nonneg hm1nn
      calc jacobiSym m1 p = jacobiSym ((m1.natAbs : ℤ)) p :=
          congrArg (fun x : ℤ => jacobiSym x p) ht.symm
        _ = jacobiSym (p : ℤ) m1.natAbs := hJs
    · have hm1neg : m1 < 0 := lt_of_not_ge hm1nn
      have ht : (m1.natAbs : ℤ) = -m1 := Int.ofNat_natAbs_of_nonpos (le_of_lt hm1neg)
      have hm1_eq : m1 = -((m1.natAbs : ℤ)) := by rw [ht, neg_neg]
      have hχ4 : ZMod.χ₄ (p : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hp4
      calc jacobiSym m1 p = jacobiSym (-((m1.natAbs : ℤ))) p :=
          congrArg (fun x : ℤ => jacobiSym x p) hm1_eq
        _ = ZMod.χ₄ (p : ZMod 4) * jacobiSym ((m1.natAbs : ℤ)) p := jacobiSym.neg _ hpodd
        _ = jacobiSym (p : ℤ) m1.natAbs := by rw [hχ4, one_mul, hJs]
  rw [hkron, hdp, jacobiSym.mul_left, jacobiSym.at_two hpodd, hJm1]

theorem solution (d : ℤ)
    (hd : 2 < |d|) (h1 : d ≠ 1) (m0 : ℤ) (heq : d = 4 * m0)
    (hm0 : m0 % 4 = 2 ∨ m0 % 4 = 3) (hsq : Squarefree m0)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ))
    (m : ℕ) (hm : m ∣ d.natAbs) (hm_lt : m < d.natAbs) :
    ¬ DirichletCharacter.FactorsThrough χ m := by
  -- Basic facts about `N = d.natAbs = 4 * m0.natAbs`.
  have hNcast : (d.natAbs : ℤ) = |d| := aux_natAbs_cast d
  have hNgt : 2 < d.natAbs := by
    have h : (2 : ℤ) < (d.natAbs : ℤ) := by rw [hNcast]; exact hd
    exact_mod_cast h
  have hN0 : d.natAbs ≠ 0 := by omega
  haveI : NeZero d.natAbs := ⟨hN0⟩
  have hm0' : m ≠ 0 := by
    rintro rfl
    simp at hm
    omega
  have hsq_t : Squarefree m0.natAbs := Int.squarefree_natAbs.mpr hsq
  have hm0ne : m0 ≠ 0 := by rcases hm0 with h | h <;> omega
  have ht0 : m0.natAbs ≠ 0 := fun hzero => hm0ne (Int.natAbs_eq_zero.mp hzero)
  have h4 : Int.natAbs (4 : ℤ) = 4 := by decide
  have hNt : d.natAbs = 4 * m0.natAbs := by
    have h : d.natAbs = (4 * m0).natAbs := by rw [heq]
    rw [h, Int.natAbs_mul, h4]
  intro hft
  rcases hm0 with hm2 | hm3
  · -- Case `m0 % 4 = 2` (`v = 3`): write `m0 = 2 * m1`, `N = 8 * m1.natAbs`.
    obtain ⟨m1, hm1eq, hm1odd, hsq1⟩ :
        ∃ m1 : ℤ, m0 = 2 * m1 ∧ m1 % 2 = 1 ∧ Squarefree m1 := by
      refine ⟨m0 / 2, by omega, by omega, ?_⟩
      exact fun x hx => hsq x (hx.trans ⟨2, by omega⟩)
    have hd8 : d = 8 * m1 := by rw [heq, hm1eq]; ring
    have hsq_s : Squarefree m1.natAbs := Int.squarefree_natAbs.mpr hsq1
    have hm1ne : m1 ≠ 0 := by omega
    have hs0 : m1.natAbs ≠ 0 := fun hzero => hm1ne (Int.natAbs_eq_zero.mp hzero)
    have hsodd : Odd m1.natAbs := aux_odd_natAbs hm1odd
    have h8 : Int.natAbs (8 : ℤ) = 8 := by decide
    have hNs : d.natAbs = 8 * m1.natAbs := by
      have h : d.natAbs = (8 * m1).natAbs := by rw [hd8]
      rw [h, Int.natAbs_mul, h8]
    have hwqcop : Nat.Coprime 8 m1.natAbs := by
      have h2 : Nat.Coprime 2 m1.natAbs := (Nat.prime_two).coprime_iff_not_dvd.mpr (by
        have hodd2 : m1.natAbs % 2 = 1 := Nat.odd_iff.mp hsodd
        omega)
      have e2 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [e2, Nat.coprime_pow_left_iff (by norm_num : 0 < 3)]
      exact h2
    by_cases hA : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ m1.natAbs ∧ ¬ ℓ ∣ m
    · -- Subcase A: a missing odd prime `ℓ ∣ m1.natAbs`.
      obtain ⟨ℓ, hℓp, hℓs, hℓm⟩ := hA
      have hℓ2 : ℓ ≠ 2 := by
        rintro rfl
        have h2 : m1.natAbs % 2 = 1 := Nat.odd_iff.mp hsodd
        obtain ⟨k, hk⟩ := hℓs
        omega
      have hℓN : ℓ ∣ d.natAbs := hℓs.trans ⟨8, by rw [hNs, mul_comm]⟩
      have hNℓ : d.natAbs / ℓ = 8 * (m1.natAbs / ℓ) := by
        have hs' : m1.natAbs = ℓ * (m1.natAbs / ℓ) := (Nat.mul_div_cancel' hℓs).symm
        have hN' : d.natAbs = ℓ * (8 * (m1.natAbs / ℓ)) := by
          conv_lhs => rw [hNs, hs']
          ring
        rw [hN', Nat.mul_div_cancel_left _ hℓp.pos]
      have hℓsq : ¬ ℓ ∣ d.natAbs / ℓ := by
        intro hdivℓ
        have hmul : ℓ * ℓ ∣ d.natAbs := (Nat.dvd_div_iff_mul_dvd hℓN).mp hdivℓ
        have hmul' : ℓ * ℓ ∣ m1.natAbs := by
          have hℓcop2 : Nat.Coprime ℓ 2 :=
            (Nat.coprime_primes hℓp Nat.prime_two).mpr hℓ2
          have hcop : Nat.Coprime (ℓ * ℓ) 8 := by
            have h1 : Nat.Coprime (ℓ ^ 2) (2 ^ 3) :=
              (Nat.coprime_pow_left_iff (by norm_num) ℓ (2 ^ 3)).mpr
                ((Nat.coprime_pow_right_iff (by norm_num) ℓ 2).mpr hℓcop2)
            have e1 : ℓ * ℓ = ℓ ^ 2 := (pow_two ℓ).symm
            have e2 : (8 : ℕ) = 2 ^ 3 := by norm_num
            rw [e1, e2]; exact h1
          exact hcop.dvd_of_dvd_mul_left (hNs ▸ hmul)
        have hunit : IsUnit ℓ := hsq_s ℓ hmul'
        rw [Nat.isUnit_iff] at hunit
        exact hℓp.ne_one hunit
      have hdiv : m1.natAbs / ℓ ∣ d.natAbs / ℓ := by
        rw [hNℓ]; exact ⟨8, mul_comm _ _⟩
      have hw8 : 8 ∣ d.natAbs / ℓ := by
        rw [hNℓ]; exact dvd_mul_right 8 _
      obtain ⟨p, hpp, hpgt, hp1m, hpcop, hJq, hp1w⟩ :=
        aux_subcaseA hN0 hs0 hm hℓp hℓs hℓm hℓN hℓ2 hℓsq hdiv hw8
      have hp2 : p ≠ 2 := by omega
      have hpodd : Odd p := hpp.odd_of_ne_two hp2
      have hp8 : p % 8 = 1 := hp1w
      have hp4 : p % 4 = 1 := by omega
      have hχ8 : ZMod.χ₈ (p : ZMod 8) = 1 := by
        rw [ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hp8, Nat.odd_iff.mp hpodd]
      have heval : kroneckerSymbol d p = -1 := by
        rw [aux_eval3 hd8 hm1odd hpp hpodd hp4, hχ8, hJq, one_mul]
      have h1' : χ p = 1 := aux_glue χ hm hft hp1m hpcop
      have h2' : χ p = -1 := by
        rw [hχ p, heval]
        norm_num
      rw [h1'] at h2'
      exact (by norm_num : (1 : ℂ) ≠ -1) h2'
    · -- Subcase B: every odd prime dividing `m1.natAbs` divides `m`, so `m1.natAbs ∣ m`.
      push_neg at hA
      have hqm : m1.natAbs ∣ m := by
        rw [← Nat.factorization_le_iff_dvd hs0 hm0']
        intro r
        by_cases hr : r.Prime
        · by_cases hrd : r ∣ m1.natAbs
          · have hrm : r ∣ m := hA r hr hrd
            have h1 := (hr.dvd_iff_one_le_factorization hm0').mp hrm
            have h2 := hsq_s.natFactorization_le_one r
            omega
          · rw [Nat.factorization_eq_zero_of_not_dvd hrd]
            exact Nat.zero_le _
        · have hz : m1.natAbs.factorization r = 0 :=
            Nat.factorization_eq_zero_of_not_prime _ hr
          rw [hz]
          exact Nat.zero_le _
      have hkc : ∀ k : ℕ, k ∣ 8 → k < 8 → (5 : ℕ) ≡ 1 [MOD k] := by
        intro k hk hklt
        have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk (by norm_num)
        interval_cases k
        · decide
        · decide
        · exact absurd hk (by decide)
        · decide
        · exact absurd hk (by decide)
        · exact absurd hk (by decide)
        · exact absurd hk (by decide)
      obtain ⟨p, hpp, hpgt, hp1m, hpcop, hJ1, hpcw⟩ :=
        aux_subcaseB hN0 hs0 hm0' hNs hwqcop (by decide) hkc hm hm_lt hqm
      have hp2 : p ≠ 2 := by omega
      have hpodd : Odd p := hpp.odd_of_ne_two hp2
      have hp8 : p % 8 = 5 := hpcw
      have hp4 : p % 4 = 1 := by omega
      have hχ8 : ZMod.χ₈ (p : ZMod 8) = -1 := by
        rw [ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hp8, Nat.odd_iff.mp hpodd]
      have heval : kroneckerSymbol d p = -1 := by
        rw [aux_eval3 hd8 hm1odd hpp hpodd hp4, hχ8, hJ1, mul_one]
      have h1' : χ p = 1 := aux_glue χ hm hft hp1m hpcop
      have h2' : χ p = -1 := by
        rw [hχ p, heval]
        norm_num
      rw [h1'] at h2'
      exact (by norm_num : (1 : ℂ) ≠ -1) h2'
  · -- Case `m0 % 4 = 3` (`v = 2`): `N = 4 * m0.natAbs` with `m0.natAbs` odd.
    have htodd : Odd m0.natAbs := aux_odd_natAbs (by omega : m0 % 2 = 1)
    have hwqcop : Nat.Coprime 4 m0.natAbs := by
      have h2 : Nat.Coprime 2 m0.natAbs := (Nat.prime_two).coprime_iff_not_dvd.mpr (by
        have hodd2 : m0.natAbs % 2 = 1 := Nat.odd_iff.mp htodd
        omega)
      have e2 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [e2, Nat.coprime_pow_left_iff (by norm_num : 0 < 2)]
      exact h2
    by_cases hA : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ m0.natAbs ∧ ¬ ℓ ∣ m
    · -- Subcase A: a missing odd prime `ℓ ∣ m0.natAbs`.
      obtain ⟨ℓ, hℓp, hℓt, hℓm⟩ := hA
      have hℓ2 : ℓ ≠ 2 := by
        rintro rfl
        have h2 : m0.natAbs % 2 = 1 := Nat.odd_iff.mp htodd
        obtain ⟨k, hk⟩ := hℓt
        omega
      have hℓN : ℓ ∣ d.natAbs := hℓt.trans ⟨4, by rw [hNt, mul_comm]⟩
      have hNℓ : d.natAbs / ℓ = 4 * (m0.natAbs / ℓ) := by
        have ht' : m0.natAbs = ℓ * (m0.natAbs / ℓ) := (Nat.mul_div_cancel' hℓt).symm
        have hN' : d.natAbs = ℓ * (4 * (m0.natAbs / ℓ)) := by
          conv_lhs => rw [hNt, ht']
          ring
        rw [hN', Nat.mul_div_cancel_left _ hℓp.pos]
      have hℓsq : ¬ ℓ ∣ d.natAbs / ℓ := by
        intro hdivℓ
        have hmul : ℓ * ℓ ∣ d.natAbs := (Nat.dvd_div_iff_mul_dvd hℓN).mp hdivℓ
        have hmul' : ℓ * ℓ ∣ m0.natAbs := by
          have hℓcop2 : Nat.Coprime ℓ 2 :=
            (Nat.coprime_primes hℓp Nat.prime_two).mpr hℓ2
          have hcop : Nat.Coprime (ℓ * ℓ) 4 := by
            have h1 : Nat.Coprime (ℓ ^ 2) (2 ^ 2) :=
              (Nat.coprime_pow_left_iff (by norm_num) ℓ (2 ^ 2)).mpr
                ((Nat.coprime_pow_right_iff (by norm_num) ℓ 2).mpr hℓcop2)
            have e1 : ℓ * ℓ = ℓ ^ 2 := (pow_two ℓ).symm
            have e2 : (4 : ℕ) = 2 ^ 2 := by norm_num
            rw [e1, e2]; exact h1
          exact hcop.dvd_of_dvd_mul_left (hNt ▸ hmul)
        have hunit : IsUnit ℓ := hsq_t ℓ hmul'
        rw [Nat.isUnit_iff] at hunit
        exact hℓp.ne_one hunit
      have hdiv : m0.natAbs / ℓ ∣ d.natAbs / ℓ := by
        rw [hNℓ]; exact ⟨4, mul_comm _ _⟩
      have hw4 : 4 ∣ d.natAbs / ℓ := by
        rw [hNℓ]; exact dvd_mul_right 4 _
      obtain ⟨p, hpp, hpgt, hp1m, hpcop, hJq, hp1w⟩ :=
        aux_subcaseA hN0 ht0 hm hℓp hℓt hℓm hℓN hℓ2 hℓsq hdiv hw4
      have hp2 : p ≠ 2 := by omega
      have hpodd : Odd p := hpp.odd_of_ne_two hp2
      have hp4 : p % 4 = 1 := hp1w
      have hχ4 : ZMod.χ₄ (p : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hp4
      have heval : kroneckerSymbol d p = -1 := by
        rw [aux_eval2 heq hm3 hpp hpodd, hχ4, hJq, one_mul]
      have h1' : χ p = 1 := aux_glue χ hm hft hp1m hpcop
      have h2' : χ p = -1 := by
        rw [hχ p, heval]
        norm_num
      rw [h1'] at h2'
      exact (by norm_num : (1 : ℂ) ≠ -1) h2'
    · -- Subcase B: every prime dividing `m0.natAbs` divides `m`, so `m0.natAbs ∣ m`.
      push_neg at hA
      have hqm : m0.natAbs ∣ m := by
        rw [← Nat.factorization_le_iff_dvd ht0 hm0']
        intro r
        by_cases hr : r.Prime
        · by_cases hrd : r ∣ m0.natAbs
          · have hrm : r ∣ m := hA r hr hrd
            have h1 := (hr.dvd_iff_one_le_factorization hm0').mp hrm
            have h2 := hsq_t.natFactorization_le_one r
            omega
          · rw [Nat.factorization_eq_zero_of_not_dvd hrd]
            exact Nat.zero_le _
        · have hz : m0.natAbs.factorization r = 0 :=
            Nat.factorization_eq_zero_of_not_prime _ hr
          rw [hz]
          exact Nat.zero_le _
      have hkc : ∀ k : ℕ, k ∣ 4 → k < 4 → (3 : ℕ) ≡ 1 [MOD k] := by
        intro k hk hklt
        have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk (by norm_num)
        interval_cases k
        · decide
        · decide
        · exact absurd hk (by decide)
      obtain ⟨p, hpp, hpgt, hp1m, hpcop, hJ1, hpcw⟩ :=
        aux_subcaseB hN0 ht0 hm0' hNt hwqcop (by decide) hkc hm hm_lt hqm
      have hp2 : p ≠ 2 := by omega
      have hpodd : Odd p := hpp.odd_of_ne_two hp2
      have hp4 : p % 4 = 3 := hpcw
      have hχ4 : ZMod.χ₄ (p : ZMod 4) = -1 := ZMod.χ₄_nat_three_mod_four hp4
      have heval : kroneckerSymbol d p = -1 := by
        rw [aux_eval2 heq hm3 hpp hpodd, hχ4, hJ1, mul_one]
      have h1' : χ p = 1 := aux_glue χ hm hft hp1m hpcop
      have h2' : χ p = -1 := by
        rw [hχ p, heval]
        norm_num
      rw [h1'] at h2'
      exact (by norm_num : (1 : ℂ) ≠ -1) h2'
