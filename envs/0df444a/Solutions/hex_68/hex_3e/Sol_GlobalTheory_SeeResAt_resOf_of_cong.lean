-- Prove2me | solution 1 for GlobalTheory.SeeResAt.resOf_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:38:40.483407+00:00
-- url     : https://prove2.me/submissions/8cc36ea6-1e63-4095-880e-0933ab89ac3d

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CPAsIdeal
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_5b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesOverNormAndCoverWithConjugates
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueLevelCharacterArgumentAtTypePlace
import Theorems.hex_d9.hex_d1.Thm_GlobalTheory_SeeResAt_resOf_add
import Theorems.hex_e8.hex_7a.Thm_GlobalTheory_SeeResAt_resOf_mul
import Theorems.hex_55.hex_79.Thm_GlobalTheory_SeeResAt_resOf_of_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
noncomputable section
open GlobalTheory GlobalTheory.SeeResAt
open Classical Matrix GlobalTheory.SeeConjChar
variable {A κ : Type} [CommRing A] [CommRing κ] {S : Subring A} (π : S →+* κ)
theorem solution {g : ℕ} (hg : (g : κ) = 0) {x c : A} (hc : c ∈ S) (h : ∃ t ∈ S, x - c = (g : A) * t) :
    resOf π x = resOf π c := by
  obtain ⟨t, ht, e⟩ := h
  have e' : x = c + (g : A) * t := by rw [← e]; ring
  have hgS : (g : A) ∈ S := natCast_mem S g
  have h0 : resOf π (g : A) = 0 := by
    rw [resOf_of_mem π hgS, ← hg, ← map_natCast π g]
    congr 1
  rw [e', resOf_add π hc (mul_mem hgS ht), resOf_mul π hgS ht, h0, zero_mul, add_zero]
