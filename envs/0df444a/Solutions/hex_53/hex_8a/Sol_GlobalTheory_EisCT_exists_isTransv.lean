-- Prove2me | solution 1 for GlobalTheory.EisCT.exists_isTransv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:00:17.461675+00:00
-- url     : https://prove2.me/submissions/490a432d-5e4f-4739-8b06-321c9d4223b4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_81.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransversalForIsotropicColumn
import Theorems.hex_16.hex_82.Thm_GlobalTheory_EisCT_stabL_one_transv
import Theorems.hex_3a.hex_c0.Thm_GlobalTheory_EisCT_stabL_mul_transv
import Theorems.hex_19.hex_1d.Thm_GlobalTheory_EisCT_stabL_inv_transv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.EisCT
namespace GlobalTheory.EisCT
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (x : Matrix (Fin n) (Fin 1) E), ∃ T, GlobalTheory.EisCT.IsTransv σ J x T := by
  intro F E _ _ _ _ _ σ n J x
  let S : Setoid (ratPts σ J) :=
    { r := fun γ t => StabL σ J x (γ * t⁻¹ : ratPts σ J).1
      iseqv :=
        { refl := fun γ => by
            rw [mul_inv_cancel]
            exact stabL_one_transv σ J x
          symm := fun {a b} h => by
            have h2 := stabL_inv_transv σ J x h
            have e : (b * a⁻¹ : ratPts σ J) = (a * b⁻¹)⁻¹ := by group
            rw [e]
            exact h2
          trans := fun {a b c} h1 h2 => by
            have h3 := stabL_mul_transv σ J x h1 h2
            have e : (a * c⁻¹ : ratPts σ J) = (a * b⁻¹) * (b * c⁻¹) := by group
            rw [e]
            exact h3 } }
  refine ⟨Set.range (Quotient.out (s := S)), fun γ => ⟨(Quotient.mk S γ).out, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩⟩
  · exact S.symm (Quotient.mk_out (s := S) γ)
  · rintro t ⟨⟨q, rfl⟩, ht⟩
    have h : Quotient.mk S γ = Quotient.mk S q.out := Quotient.sound (s := S) ht
    rw [h, Quotient.out_eq]
end GlobalTheory.EisCT
