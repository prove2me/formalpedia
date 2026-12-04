-- Prove2me | solution 1 for GlobalTheory.InertDetChr.valued_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:20:28.634381+00:00
-- url     : https://prove2.me/submissions/9c051714-b198-4fea-8d24-792cd75bebbc

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterFinitePlaceComponentEqOfInert
import Definitions.hex_0b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonCharacterDetEqOneInertPlace
import Theorems.hex_72.hex_c7.Thm_GlobalTheory_InertDetChr_mulVec_mem_latAt
import Theorems.hex_7c.hex_98.Thm_GlobalTheory_InertDetChr_valued_eq_one_of_isUnit
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_0c.hex_ee.Thm_GlobalTheory_DualFamily_span_eq_top
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_75.hex_4f.Thm_GlobalTheory_LFun_InertChart_exists_isFrameAt
import Theorems.hex_79.hex_9b.Thm_GlobalTheory_LFun_InertChart_isFrameAt_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_e7.hex_b2.Thm_GlobalTheory_ThetaTranslSpan_span_eq_top
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertDetChr
open GlobalTheory.LFun GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : Pl F} {w : HeightOneSpectrum (𝓞 E)} (h : w.under (𝓞 F) = v)
namespace GlobalTheory.InertDetChr
theorem _root_.solution (hw : Formalism.UG.IsInertAt F E v w) {d : ℕ} (W : Spc F E d) (hL : W.L.IsLattice E)
    (t : GL (Fin d) (AE F E))
    (ht : ∀ z ∈ GlobalTheory.InertSph.latAt W v, (t : Matrix (Fin d) (Fin d) (AE F E)) *ᵥ z ∈ GlobalTheory.InertSph.latAt W v ∧
      ((t⁻¹ : GL (Fin d) (AE F E)) : Matrix (Fin d) (Fin d) (AE F E)) *ᵥ z ∈ GlobalTheory.InertSph.latAt W v) :
    Valued.v (piW' h (t : Matrix (Fin d) (Fin d) (AE F E)).det) = 1 := by
  set T : GL (Fin d) (w.adicCompletion E) := Formalism.UG.bc (piW' h) t with hT
  have hT1 : (T : Matrix (Fin d) (Fin d) (w.adicCompletion E)) = (piW' h).mapMatrix (t : Matrix _ _ _) := rfl
  have hT2 : ((T⁻¹ : GL (Fin d) (w.adicCompletion E)) : Matrix (Fin d) (Fin d) (w.adicCompletion E)) =
      (piW' h).mapMatrix ((t⁻¹ : GL (Fin d) (AE F E)) : Matrix _ _ _) := by
    rw [hT, ← map_inv]; rfl
  have hstab : ∀ z, z ∈ latAt w W.L ↔ (T : Matrix _ _ _) *ᵥ z ∈ latAt w W.L := fun z => by
    refine ⟨fun hz => hT1 ▸ mulVec_mem_latAt h W _ (fun z hz => (ht z hz).1) z hz, fun hz => ?_⟩
    have := mulVec_mem_latAt h W _ (fun z hz => (ht z hz).2) _ hz
    rwa [← hT2, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at this
  obtain ⟨a, ha⟩ := InertChart.exists_isFrameAt hw hL.fg hL.span_eq_top
  obtain ⟨m, hm⟩ := ((InertChart.isFrameAt_mul ha (one_mem _)).2 T).1 hstab
  have hdet : Matrix.GeneralLinearGroup.det (a⁻¹ * T * a) = Matrix.GeneralLinearGroup.det T := by
    rw [map_mul, map_mul, map_inv, mul_comm _ (Matrix.GeneralLinearGroup.det a), ← mul_assoc, mul_inv_cancel, one_mul]
  have e2 : (piW' h (t : Matrix (Fin d) (Fin d) (AE F E)).det) =
      ((Matrix.GeneralLinearGroup.det T : (w.adicCompletion E)ˣ) : w.adicCompletion E) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hT1, RingHom.map_det]
  rw [e2, ← hdet, ← hm, Matrix.GeneralLinearGroup.val_det_apply]
  have e3 : ((Formalism.UG.bc (Formalism.UG.Ov E w).subtype m : GL (Fin d) (w.adicCompletion E)) :
      Matrix (Fin d) (Fin d) (w.adicCompletion E)).det = ((m.val.det : Formalism.UG.Ov E w) : w.adicCompletion E) := by
    show ((Formalism.UG.Ov E w).subtype.mapMatrix m.val).det = _
    rw [← RingHom.map_det]; rfl
  rw [e3]
  exact valued_eq_one_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit m))
end GlobalTheory.InertDetChr
