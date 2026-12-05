-- Prove2me | solution 1 for GlobalTheory.TopSteps.ChiOne.local_res
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:37.666789+00:00
-- url     : https://prove2.me/submissions/6cd8b106-b5b5-4bd8-898b-be661480f12d

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_87.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZlStatement
import Definitions.hex_0e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClsEqHomModInertia
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers
import Theorems.hex_36.hex_fe.Thm_GlobalTheory_mem_maximalIdeal_integralClosure_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.ChiOne
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
theorem solution {l : ℕ} [Fact l.Prime] (LL : FinExt l) {lam : ↥(OL LL)} (h : Irreducible lam) :
    ∃ _ : IsLocalRing ↥(OL LL), IsLocalRing.maximalIdeal ↥(OL LL) = Ideal.span {lam} ∧
      Finite (↥(OL LL) ⧸ Ideal.span {lam}) := by
  obtain ⟨⟨⟨hdom, hdvr, -⟩, -⟩, hfin⟩ := GlobalTheory.LocalIntegers.good_integers l LL
  have hloc : IsLocalRing ↥(OL LL) := @IsDiscreteValuationRing.toIsLocalRing _ _ hdom hdvr
  have hmax : IsLocalRing.maximalIdeal ↥(OL LL) = Ideal.span {lam} :=
    (@IsDiscreteValuationRing.irreducible_iff_uniformizer _ _ hdom hdvr lam).1 h
  refine ⟨hloc, hmax, ?_⟩
  have hl : ((l : ℕ) : ↥(OL LL)) ∈ IsLocalRing.maximalIdeal ↥(OL LL) := by
    have := LL.2
    refine (GlobalTheory.mem_maximalIdeal_integralClosure_iff LL.1 ((l : ℕ) : ↥(OL LL))).2 ?_
    have hc : ((((l : ℕ) : ↥(OL LL)) : ↥LL.1) : PadicAlgCl l) =
        algebraMap ℚ_[l] (PadicAlgCl l) (l : ℚ_[l]) := by
      simp
    rw [hc, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have hle : Ideal.span {((l : ℕ) : ↥(OL LL)) ^ 1} ≤ Ideal.span {lam} := by
    rw [pow_one, Ideal.span_le, Set.singleton_subset_iff, ← hmax]
    exact hl
  have := hfin 1
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)
