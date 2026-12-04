-- Prove2me | solution 1 for GlobalTheory.AdjLocIt.inner_rep_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:03:09.197035+00:00
-- url     : https://prove2.me/submissions/02070508-fd72-4d88-9890-260d220bbf56

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_a9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSignTransposeExchangesLocalGlActionsStatement
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_64.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVectorsOfLieClosedFamilyStatement
import Definitions.hex_8a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFockIntertwinerAdjointExchangedPair
import Theorems.hex_50.hex_bb.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_exp_split
import Theorems.hex_5a.hex_b3.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_rep_one
import Theorems.hex_12.hex_74.Thm_Formalism_IndefR_SchurOrthogonalityAlt_rep_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9e.hex_09.Thm_GlobalTheory_AutMult_inner_map_map
import Theorems.hex_74.hex_e6.Thm_GlobalTheory_HolDict_ModelRep_model_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdjLocIt
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace GlobalTheory.AdjLocIt
theorem _root_.solution (M : DSModel V S) (τ : D.what₂.Tau) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hX : X ∈ lieAt V τ) (t : ℝ) (y x : M.H τ) :
    ⟪y, M.rep τ (NormedSpace.exp (t • X)) x⟫_ℂ = ⟪M.rep τ (NormedSpace.exp ((-t) • X)) y, x⟫_ℂ := by
  have hm := SchurOrthogonalityAlt.gp_exp_mem τ hX (-t)
  have hp := SchurOrthogonalityAlt.gp_exp_mem τ hX t
  have hU := (GlobalTheory.HolDict.ModelRep.model_rep D V S M τ).2.1
  have h2 : M.rep τ (NormedSpace.exp ((-t) • X)) (M.rep τ (NormedSpace.exp (t • X)) x) = x := by
    rw [← ContinuousLinearMap.comp_apply, ← SchurOrthogonalityAlt.rep_mul M τ hm hp, ← SchurOrthogonalityAlt.gp_exp_split, neg_add_cancel,
      zero_smul, NormedSpace.exp_zero, SchurOrthogonalityAlt.gp_rep_one]
    rfl
  let Li : M.H τ →ₗᵢ[ℂ] M.H τ :=
    { toLinearMap := (M.rep τ (NormedSpace.exp ((-t) • X))).toLinearMap, norm_map' := hU.2.1 _ hm }
  have h1 := Li.inner_map_map y (M.rep τ (NormedSpace.exp (t • X)) x)
  rw [← h1]
  show ⟪_, M.rep τ (NormedSpace.exp ((-t) • X)) (M.rep τ (NormedSpace.exp (t • X)) x)⟫_ℂ = _
  rw [h2]
  rfl
end GlobalTheory.AdjLocIt
