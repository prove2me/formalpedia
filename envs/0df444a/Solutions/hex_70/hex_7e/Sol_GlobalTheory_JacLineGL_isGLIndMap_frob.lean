-- Prove2me | solution 1 for GlobalTheory.JacLineGL.isGLIndMap_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:23:15.758366+00:00
-- url     : https://prove2.me/submissions/18e24085-7d21-4d29-9c1e-789ebeaa57ee

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsJacMapZero
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducible
import Definitions.hex_15.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharInducedJacquetStatement
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMapIntertwinerUnique
import Theorems.hex_3f.hex_84.Thm_GlobalTheory_JacLineGL_unip_shape
import Theorems.hex_2b.hex_9d.Thm_GlobalTheory_JacLineGL_levi_shape
import Theorems.hex_21.hex_91.Thm_GlobalTheory_JacLineGL_frob_apply
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.KSplit GlobalTheory.RankFibre GlobalTheory.IndLineGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.JacLineGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b : ℕ} {α β : kˣ →* ℂˣ} {P P₁ : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup P₁] [Module ℂ P₁]
  (π : Representation ℂ (GL (Fin (a + (b + 2))) k) P) (σ : Representation ℂ (GL (Fin (a + b)) k) P₁)
  (E : P ≃ₗ[ℂ] indSp a (b + 2) α β) (E₁ : P₁ ≃ₗ[ℂ] indSp a b α β)
namespace GlobalTheory.JacLineGL
theorem _root_.solution
    (hE : ∀ g x F, (E (π g F) : GL (Fin (a + (b + 2))) k → ℂ) x = (E F : GL (Fin (a + (b + 2))) k → ℂ) (x * g))
    (hE₁ : ∀ g x F, (E₁ (σ g F) : GL (Fin (a + b)) k → ℂ) x = (E₁ F : GL (Fin (a + b)) k → ℂ) (x * g))
    {ξ₁ ξ₂ : kˣ →* ℂˣ} {φ : indSp a (b + 2) α β →ₗ[ℂ] indSp a b α β}
    (hφ : JacLine.IsJacMap a b α β (fun x => (ξ₁ x : ℂ)) (fun x => (ξ₂ x : ℂ)) φ) :
    IsGLIndMap (part3 a b) π σ ξ₁ ξ₂ (frob π E E₁ φ) where
  right g x h := by rw [frob_apply, frob_apply, map_mul, Module.End.mul_apply]
  unip u hu x h := by
    rw [frob_apply, frob_apply, map_mul, Module.End.mul_apply,
      hφ.1 u _ _ (unip_shape hu) (E (π h x)) (E (π u (π h x))) fun y => hE u y _]
  levi l x h := by
    rw [frob_apply, frob_apply, map_mul π, Module.End.mul_apply, LinearEquiv.symm_apply_eq, map_smul]
    refine Subtype.ext (funext fun y => ?_)
    rw [hφ.2 _ _ _ _ (levi_shape l) (E (π h x)) (E (π (leviEmb k (part3 a b) l) (π h x))) (fun y => hE _ y _) y,
      Submodule.coe_smul, Pi.smul_apply, Units.val_mul, smul_eq_mul]
    have h1 := hE₁ (l 1) y (E₁.symm (φ (E (π h x))))
    rw [LinearEquiv.apply_symm_apply] at h1
    exact congrArg _ h1.symm
end GlobalTheory.JacLineGL
