-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.wtProj_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:21.076667+00:00
-- url     : https://prove2.me/submissions/7ba96a3d-97c7-4708-afc1-4b212dee045f

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_a8.hex_ba.Thm_Formalism_MainNotions_G_CountingStatementReduction_wtProj_same
import Theorems.hex_ee.hex_a9.Thm_Formalism_MainNotions_G_CountingStatementReduction_wtProj_other
import Theorems.hex_e4.hex_29.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_components_mem_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {n : ℕ} {E : GLOps n K V} (hE : IsGLRep E) (la : Fin n → ℤ) (U : Submodule K V)
    (hU : ∀ a, ∀ x ∈ U, E a a x ∈ U) {x : V} (hx : x ∈ U) : wtProj hE la x ∈ U := by
  classical
  have hx' : x ∈ ⨆ ν : Fin n → ℤ, weightSp E ν := by rw [hE.2.2]; trivial
  obtain ⟨f, hf, hsum'⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hx'
  have hsum : ∑ ν ∈ f.support, f ν = x := hsum'
  have hall := weight_components_mem_invariant E U hU f.support (fun ν => f ν) (fun ν _ => hf ν) (by rw [hsum]; exact hx)
  have hfla : f la ∈ U := by
    by_cases h : la ∈ f.support
    · exact hall la h
    · rw [Finsupp.notMem_support_iff.1 h]; exact Submodule.zero_mem _
  have : wtProj hE la x = f la := by
    rw [← hsum, map_sum]
    by_cases h : la ∈ f.support
    · rw [Finset.sum_eq_single la]
      · exact wtProj_same hE la (hf la)
      · intro ν _ hν
        exact wtProj_other hE la (Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν (hf ν)))
      · intro h'; exact absurd h h'
    · rw [Finsupp.notMem_support_iff.1 h]
      refine Finset.sum_eq_zero fun ν hν => ?_
      have hne : ν ≠ la := fun h' => h (h' ▸ hν)
      exact wtProj_other hE la (Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hne (hf ν)))
  rw [this]; exact hfla
end Formalism.MainNotions.G.CountingStatementReduction
