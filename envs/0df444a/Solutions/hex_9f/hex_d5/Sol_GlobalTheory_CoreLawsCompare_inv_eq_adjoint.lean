-- Prove2me | solution 1 for GlobalTheory.CoreLawsCompare.inv_eq_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:31:37.053297+00:00
-- url     : https://prove2.me/submissions/a5653051-24c1-4e21-95f1-6c3cae9f46a6

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_b6.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CuspFormLaws
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_4e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ContinuousIffCrdA
import Theorems.hex_9e.hex_49.Thm_GlobalTheory_CoreLawsCompare_mem_UA_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoreLawsCompare
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct Matrix
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E] {r : ℕ} (V : ConjugateFieldNorm.HSpace E r)
namespace GlobalTheory.CoreLawsCompare
theorem _root_.solution (A : Type) [CommRing A] [Algebra F A] (g : ConjugateFieldNorm.UA F A V) :
    (g.1⁻¹).val = JR A (V.Gmᵀ)⁻¹ * Formalism.UG.cT (sigR A (ConjugateFieldNorm.cjF F)) g.1.val * JR A V.Gmᵀ := by
  have h : Formalism.UG.cT (sigR A (ConjugateFieldNorm.cjF F)) g.1.val * JR A V.Gmᵀ * g.1.val = JR A V.Gmᵀ := (mem_UA_iff V A g.1).1 g.2
  have hu : IsUnit (V.Gmᵀ).det := by rw [Matrix.det_transpose]; exact V.Gm_det.isUnit
  have h1 : JR A (V.Gmᵀ)⁻¹ * JR A V.Gmᵀ = (1 : Matrix (Fin r) (Fin r) (A ⊗[F] E)) := by
    unfold JR
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
  refine Units.inv_eq_of_mul_eq_one_left ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Formalism.UG.cT _ _), h, h1]
end GlobalTheory.CoreLawsCompare
