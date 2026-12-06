-- Prove2me | solution 1 for GlobalTheory.Mem.Isom.IsoMat.RderC_tr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:38:15.705365+00:00
-- url     : https://prove2.me/submissions/7ad44899-bec8-4924-8695-d6ab15c6fa1b

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_fd.hex_93.Thm_GlobalTheory_Mem_Isom_IsoMat_adP_mem
import Theorems.hex_c8.hex_1d.Thm_GlobalTheory_Mem_Isom_IsoMat_infMat_kap
import Theorems.hex_d5.hex_85.Thm_GlobalTheory_Mem_Isom_IsoMat_kap_symm_apply
import Theorems.hex_5a.hex_dc.Thm_GlobalTheory_Mem_Isom_IsoMat_map_conjM_one
import Theorems.hex_6c.hex_ae.Thm_GlobalTheory_Mem_Isom_IsoMat_pT_qT
import Theorems.hex_bd.hex_e2.Thm_GlobalTheory_Mem_Isom_IsoMat_rank_eq
import Theorems.hex_d0.hex_ab.Thm_GlobalTheory_Mem_Isom_exp_rect
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_50.hex_6d.Thm_GlobalTheory_SmoothAutCheck_exp_mem_UH
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_SmoothAutCheck_gramAt_unit
import Theorems.hex_7d.hex_0a.Thm_GlobalTheory_SmoothAutCheck_parts_mem
import Theorems.hex_35.hex_ab.Thm_GlobalTheory_T_adelicUnitary_realPoints_structure_realPlaces
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
namespace IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
theorem kap_mem_GinfC {k : GA D V} (hk : k ∈ GinfC V) : I.kap k ∈ GinfC V' :=
  Units.ext (I.map_conjM_one _ (congrArg Units.val hk))
end IsoMat
end GlobalTheory.Mem.Isom
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
namespace IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
variable {θ : InfF D}
theorem kap_oneP (hθ : IsInfFam θ) {τ : D.what₂.Tau} {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) (t : ℝ) :
    I.kap (oneP θ V τ X t) = oneP θ V' τ (I.adP τ X) t := by
  have R := (GlobalTheory.T.adelicUnitary_realPoints_structure_realPlaces D).2 θ hθ V
  have R' := (GlobalTheory.T.adelicUnitary_realPoints_structure_realPlaces D).2 θ hθ V'
  have h1 := GlobalTheory.PointAtPlaceHom.atTau_spec hθ V τ (GlobalTheory.SmoothAutCheck.exp_mem_UH (R.1 τ).2 hX t)
  have h2 := GlobalTheory.PointAtPlaceHom.atTau_spec hθ V' τ (GlobalTheory.SmoothAutCheck.exp_mem_UH (R'.1 τ).2 (I.adP_mem hX) t)
  refine R'.2.2.1 _ (I.kap_mem_GinfC h1.1) _ h2.1 fun τ' => ?_
  rw [I.infMat_kap hθ]
  unfold oneP
  by_cases c : τ' = τ
  · subst c
    rw [h1.2.1, h2.2.1]
    exact exp_rect I.rank_eq (I.pT_qT τ') X t
  · rw [h1.2.2 τ' c, h2.2.2 τ' c, Matrix.mul_one, I.pT_qT]
end IsoMat
end GlobalTheory.Mem.Isom
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
namespace IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
variable {θ : InfF D}
theorem Rder_tr (hθ : IsInfFam θ) {τ : D.what₂.Tau} {Y : Matrix (Fin V'.rank) (Fin V'.rank) ℂ} (hY : Y ∈ lieAt V' τ) (φ : GA D V → ℂ) :
    Rder θ V' τ Y (I.tr φ) = I.tr (Rder θ V τ (I.symm.adP τ Y) φ) := by
  funext h
  unfold Rder tr
  congr 1
  funext t
  rw [map_mul, I.kap_symm_apply (oneP θ V' τ Y t), I.symm.kap_oneP hθ hY]
end IsoMat
end GlobalTheory.Mem.Isom
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
end GlobalTheory.Mem.Isom
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
theorem tauE_sig (D : D7) (τ : D.what₂.Tau) (x : D.host.E) : tauE D τ (D.sp.cm.sig x) = star (tauE D τ x) := by
  have hcm := D.host.isCMField_hostE
  exact NumberField.IsCMField.complexEmbedding_complexConj _ (tauE D τ) _
end GlobalTheory.Mem.Isom
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
namespace IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
theorem qT_gram (τ : D.what₂.Tau) : (I.qT τ)ᴴ * gramAt D V τ * I.qT τ = gramAt D V' τ := by
  have h := map_gram (tauE D τ) _ (starRingEnd ℂ) (fun x => (tauE_sig D τ x).symm) I.symm.gram
  exact h
end IsoMat
end GlobalTheory.Mem.Isom
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
namespace IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
theorem qT_pT (τ : D.what₂.Tau) : I.qT τ * I.pT τ = 1 := I.symm.pT_qT τ
end IsoMat
end GlobalTheory.Mem.Isom
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
theorem bar_rect {m n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {H' : Matrix (Fin m) (Fin m) ℂ} {a : Matrix (Fin m) (Fin n) ℂ}
    {b : Matrix (Fin n) (Fin m) ℂ} (hu : IsUnit H.det) (hu' : IsUnit H'.det) (hb : bᴴ * H * b = H') (hba : b * a = 1)
    (hab : a * b = 1) (Z : Matrix (Fin n) (Fin n) ℂ) : -(H'⁻¹ * (a * Z * b)ᴴ * H') = a * (-(H⁻¹ * Zᴴ * H)) * b := by
  have h1 : H' * a = bᴴ * H := by rw [← hb, Matrix.mul_assoc, hba, Matrix.mul_one]
  have h2 : aᴴ * H' = H * b := by
    rw [← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, hba, conjTranspose_one, Matrix.one_mul]
  have h3 : H'⁻¹ * bᴴ = a * H⁻¹ := by
    rw [← nonsing_inv_mul_cancel_left H' (a * H⁻¹) hu', ← Matrix.mul_assoc H', h1, mul_nonsing_inv_cancel_right _ _ hu]
  have e : H'⁻¹ * (a * Z * b)ᴴ * H' = (H'⁻¹ * bᴴ) * Zᴴ * (aᴴ * H') := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e, h3, h2]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
end GlobalTheory.Mem.Isom
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
namespace IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
variable {θ : InfF D}
theorem conjAt_adP (τ : D.what₂.Tau) (Z : Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    conjAt V' τ (I.adP τ Z) = I.adP τ (conjAt V τ Z) :=
  bar_rect (GlobalTheory.SmoothAutCheck.gramAt_unit V τ) (GlobalTheory.SmoothAutCheck.gramAt_unit V' τ) (I.qT_gram τ) (I.qT_pT τ) (I.pT_qT τ) Z
end IsoMat
end GlobalTheory.Mem.Isom
end
end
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
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
open GlobalTheory.Mem.Isom.IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
variable {θ : InfF D}
theorem solution (hθ : IsInfFam θ) (τ : D.what₂.Tau) (Z : Matrix (Fin V'.rank) (Fin V'.rank) ℂ) (φ : GA D V → ℂ) :
    RderC θ V' τ Z (I.tr φ) = I.tr (RderC θ V τ (I.symm.adP τ Z) φ) := by
  obtain ⟨h1, h2⟩ := GlobalTheory.SmoothAutCheck.parts_mem V' τ Z
  unfold RderC
  rw [I.Rder_tr hθ h1, I.Rder_tr hθ h2]
  have e1 : I.symm.adP τ ((1 / 2 : ℂ) • (Z + conjAt V' τ Z)) = (1 / 2 : ℂ) • (I.symm.adP τ Z + conjAt V τ (I.symm.adP τ Z)) := by
    rw [I.symm.conjAt_adP]
    simp only [adP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  have e2 : I.symm.adP τ ((1 / (2 * Complex.I)) • (Z - conjAt V' τ Z)) =
      (1 / (2 * Complex.I)) • (I.symm.adP τ Z - conjAt V τ (I.symm.adP τ Z)) := by
    rw [I.symm.conjAt_adP]
    simp only [adP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  rw [e1, e2]
  rfl
