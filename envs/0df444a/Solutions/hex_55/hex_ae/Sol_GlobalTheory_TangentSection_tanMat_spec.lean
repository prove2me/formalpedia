-- Prove2me | solution 1 for GlobalTheory.TangentSection.tanMat_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:03:44.563589+00:00
-- url     : https://prove2.me/submissions/6957a229-d5fd-4ce8-ac9b-fef120df8bfc

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTangentBorelSectionQuadric
import Theorems.hex_b0.hex_47.Thm_GlobalTheory_TangentSection_flipAt_unitary
import Theorems.hex_3f.hex_04.Thm_GlobalTheory_TangentSection_flipAt_mulVec
import Theorems.hex_6c.hex_9f.Thm_GlobalTheory_TangentSection_coef_single_ne
import Theorems.hex_16.hex_36.Thm_GlobalTheory_TangentSection_qf_single
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_CompactDualQuot_sg_ne_zero
import Theorems.hex_47.hex_4a.Thm_GlobalTheory_QuadricSection_form_self
import Theorems.hex_f5.hex_fe.Thm_GlobalTheory_QuadricSection_jpq_conjTranspose
import Theorems.hex_2b.hex_3d.Thm_GlobalTheory_QuadricSection_qf_neg
import Theorems.hex_a7.hex_0a.Thm_GlobalTheory_QuadricSection_qrefl_mulVec
import Theorems.hex_d3.hex_4e.Thm_GlobalTheory_QuadricSection_qrefl_unitary
import Theorems.hex_b8.hex_ee.Thm_GlobalTheory_QuadricSection_sectMat_spec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TangentSection
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
  GlobalTheory.CompactDualQuot GlobalTheory.QuadricSection
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.TangentSection
theorem _root_.solution (k : Fin P ⊕ Fin Q) (y : Sp P Q) :
    (tanMat k y)ᴴ * Formalism.UG.Jpq P Q * tanMat k y = Formalism.UG.Jpq P Q ∧
      (qf y = sg k → tanMat k y *ᵥ (Pi.single k 1 : Sp P Q) = y) := by
  unfold tanMat
  split_ifs with h
  · have hc := coef_single_ne k y h.2
    have hu := qrefl_unitary _ (jpq_conjTranspose P Q) (Pi.single k 1) (-y)
      (by rw [form_self, form_self, qf_neg, qf_single, h.1]) hc
    refine ⟨?_, fun _ => ?_⟩
    · rw [neg_mul, conjTranspose_neg, neg_mul, neg_mul_neg, conjTranspose_mul]
      calc _ = (flipAt k)ᴴ * ((qrefl (Formalism.UG.Jpq P Q) (Pi.single k 1) (-y))ᴴ * Formalism.UG.Jpq P Q *
            qrefl (Formalism.UG.Jpq P Q) (Pi.single k 1) (-y)) * flipAt k := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hu, flipAt_unitary]
    · rw [← mulVec_mulVec, flipAt_mulVec, neg_mulVec, qrefl_mulVec _ _ _ hc, neg_neg]
  · exact sectMat_spec (sg_ne_zero k) (qf_single k) y
end GlobalTheory.TangentSection
