-- Prove2me | solution 1 for PositivityTheory.ThKW.DblSchur.glue_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:55:12.463596+00:00
-- url     : https://prove2.me/submissions/7a87fdac-8e1e-40a4-ba8a-64ad6c97d501

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_4b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaHeisenbergCommutingThetaOperator
import Definitions.hex_24.hex_f6.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SymplOHFNegNeg
import Definitions.hex_9e.hex_09.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilDatumDoubleSpaceActsUnitScalarSeesawCM
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix ComplexConjugate Pointwise
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.DblSchur
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.DblTargetDelta PositivityTheory.ThKW.Dbl GlobalTheory.ThetaSchurF
open GlobalTheory.WeilSchrodinger.DblTargetF (dblG)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {nS nT : ℕ}
namespace PositivityTheory.ThKW.DblSchur
theorem _root_.solution {a b : WOF F E nS nT} (ha : a ∈ ratLF F E nS nT) (hb : b ∈ ratLF F E nS nT) :
    (glue a b : WOF F E nS (nT + nT)) ∈ ratLF F E nS (nT + nT) := by
  obtain ⟨γ, rfl⟩ := ha
  obtain ⟨γ', rfl⟩ := hb
  refine ⟨glue γ γ', tb_ext ?_ ?_⟩
  · rw [top_glue]
    ext i j
    show incAF F E (Sum.elim γ γ' (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) j) = incAF F E (γ i j)
    rw [Equiv.symm_apply_apply]; rfl
  · rw [bot_glue]
    ext i j
    show incAF F E (Sum.elim γ γ' (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) j) = incAF F E (γ' i j)
    rw [Equiv.symm_apply_apply]; rfl
end PositivityTheory.ThKW.DblSchur
