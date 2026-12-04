-- Prove2me | solution 1 for GlobalTheory.Mem.AutSpace.normInf_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:01:29.920158+00:00
-- url     : https://prove2.me/submissions/16e28e54-ad38-4173-a327-6c2967824121

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Theorems.hex_e7.hex_9d.Thm_GlobalTheory_Mem_AutSpace_one_le_sum_norm
import Theorems.hex_3d.hex_c2.Thm_GlobalTheory_Mem_AutSpace_infMat_mul_inv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AutSpace
variable {D : D7} (θ : InfF D) (V : HSp D)
variable {θ V}
variable (θ V)
namespace GlobalTheory.Mem.AutSpace
theorem _root_.solution : (∀ g, normInf θ V g = 0) ∨ ∀ g, 1 ≤ normInf θ V g := by
  by_cases h : Nonempty D.what₂.Tau ∧ Nonempty (Fin V.rank)
  · obtain ⟨⟨τ⟩, ⟨i⟩⟩ := h
    refine Or.inr fun g => (one_le_sum_norm _ _ (infMat_mul_inv θ V τ g) i).trans ?_
    exact Finset.single_le_sum (f := fun τ => ∑ i, ∑ j, (‖infMat D.sp.cm.sig V.gram (θ τ) g i j‖ +
      ‖infMat D.sp.cm.sig V.gram (θ τ) g⁻¹ i j‖)) (fun _ _ => by positivity) (Finset.mem_univ τ)
  · refine Or.inl fun g => Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun i _ => ?_
    exact (h ⟨⟨τ⟩, ⟨i⟩⟩).elim
end GlobalTheory.Mem.AutSpace
