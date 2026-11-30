-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.schur_family_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:57:34.947664+00:00
-- url     : https://prove2.me/submissions/a2adb8bd-761c-42af-baf1-d2f2dbc120ba

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_d1.hex_01.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_prime_sum_step_of_ranks
import Theorems.hex_3f.hex_af.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_density_factor_absorbed
import Theorems.hex_1a.hex_33.Thm_Formalism_MainNotions_BridgeLemma_family_theorem_S_of_estimates
import Theorems.hex_58.hex_ce.Thm_Formalism_MainNotions_LevelRaisingOperators_RulesOpen_hyp
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.LocalBesselAndTopKernel Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i)) (Cw : ℝ)
    (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) u u', LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' Cw)
    (Z : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), TermLocs (Fm.D x i) (X x hx i))
    (cN : ∀ x (i : Fm.Ix x), (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ) (Vm : ∀ k r, ValMap k r)
    {C0 Cg cb Cu cT CT Ca Cq CA CA' Ce : ℝ} (hCA : 0 ≤ CA) (hCl : 8 ≤ sCl Fm) (hCe : 8 ≤ Ce)
    (S : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      hyp (Fm.D x i) (Fm.L x i) C0 (sC' Fm) (sCl Fm) Cg cb Cu cT CT →
        AmplitudeIsBesselCoefficient (Fm.D x i) (Fm.L x i) (X x hx i) Cw (Y x hx i) ∧
        ColumnDecomposition (Fm.D x i) (Fm.L x i) (X x hx i) Cw (Y x hx i) (Vm _ _) ∧
        ParamsBound (Fm.D x i) (Fm.L x i) (X x hx i) Cw (Y x hx i) (Z x hx i) (cN x i)) :
    PeriodFamilyStatement Fm X Cw Y Z cN Vm C0 Cg cb Cu cT CT Ca Cq CA CA' Ce := by
  obtain ⟨x0, hS⟩ := S
  refine family_theorem_S_of_estimates (Ce₀ := 4) Fm X Cw Y Z cN Vm hCA hCl ⟨x0, fun x hx hx1 i hH => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hS x hx hx1 i hH
  have h1 : (Fm.D x i).R.m ^ 4 ≤ (Fm.D x i).R.f := hH.2.1.2.2.1
  have h2 : (Fm.D x i).R.f ≤ (Fm.D x i).R.k := hH.2.1.2.2.2.1
  exact ⟨a1, prime_sum_step_of_ranks (Fm.D x i) 4 le_rfl h1 h2, density_factor_absorbed (Fm.D x i) Ce hCe h1 h2, a2, a3⟩
end Formalism.MainNotions.SchurRelationsDiscreteSeries
