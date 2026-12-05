-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CMDescent.conj_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:03:31.790567+00:00
-- url     : https://prove2.me/submissions/1f2c83f9-01bf-4f0d-90ab-68c19a723d4e

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CMDescent
open ComplexConjugate Polynomial
theorem solution {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (j : Ω →+* ℂ)
    (hj : ∀ x : F, conj (j (algebraMap F Ω x)) = j (algebraMap F Ω x)) (x : Ω) :
    ∃ y : Ω, j y = conj (j x) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  set p := minpoly F x with hp
  set p' : Polynomial Ω := p.map (algebraMap F Ω) with hp'
  have hp'0 : p' ≠ 0 := (minpoly.monic hx).map _ |>.ne_zero
  have hcard : p'.roots.card = p'.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hroots := roots_map_of_injective_of_card_eq_natDegree j.injective hcard
  have hq0 : p'.map j ≠ 0 := ((minpoly.monic hx).map _ |>.map j).ne_zero
  have hcoef : (p'.map j).map (starRingEnd ℂ) = p'.map j := by
    simp only [hp', Polynomial.map_map]
    refine congrArg (fun f : F →+* ℂ => Polynomial.map f p) ?_
    ext r
    simpa using hj r
  have hroot : (p'.map j).IsRoot (conj (j x)) := by
    have h0 : (p'.map j).eval (j x) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hp', Polynomial.eval_map_algebraMap, hp, minpoly.aeval,
        map_zero]
    have := congrArg (starRingEnd ℂ) h0
    rw [map_zero, ← Polynomial.eval_map_apply, hcoef] at this
    exact this
  have hmem : conj (j x) ∈ (p'.map j).roots := (Polynomial.mem_roots hq0).2 hroot
  rw [← hroots, Multiset.mem_map] at hmem
  obtain ⟨y, -, hy⟩ := hmem
  exact ⟨y, hy⟩
