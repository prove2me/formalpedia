-- Prove2me | solution 1 for GlobalTheory.FlatLine.Model.norm_rdU_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:55:15.480958+00:00
-- url     : https://prove2.me/submissions/bdbc508c-0125-4d57-9d91-bbc44a7429cc

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsUnf
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_f4.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotFlatExistsOfIsEmpty
import Theorems.hex_1b.hex_dc.Thm_GlobalTheory_FlatLine_Model_pnorm_modelFlat
import Theorems.hex_e2.hex_12.Thm_Formalism_L2_PjFree_goodEmb_goodOf
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_goodEmb_goodOf
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_AllWt_lieFacZ_pos
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_b2.hex_72.Thm_GlobalTheory_FlatLine_modelWt_flatWt
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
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
open GlobalTheory GlobalTheory.FlatLine GlobalTheory.FlatLine.Model
open NumberField IsDedekindDomain Module AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ}
namespace GlobalTheory.FlatLine.Model
theorem _root_.solution (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ)) {Z : Comp Xo c} {τ : Psi H} (s : FlatSec U x Z τ)
    (σ : c.F →+* ℂ) (k : (U (goodOf c σ)).Comp) :
    ∃ (hτ : relab c (goodOf c σ) τ.1 ∈ ((U (goodOf c σ)).X k).Ψ) (a : ℝ), 0 < a ∧ ∀ y,
      (⟨k, y⟩ : Σ k, Frame ((U (goodOf c σ)).X k).Ψ r) ∈ framesOn (U (goodOf c σ)) Z →
        ‖rdU (U (goodOf c σ)) s.sig k y‖ = a * ‖horizGen ⟨_, hτ⟩ y‖ := by
  have hσ := goodEmb_goodOf c σ
  have hτ : relab c (goodOf c σ) τ.1 ∈ ((U (goodOf c σ)).X k).Ψ := by
    refine (((hU _ hσ).2.1 k).2 _).2 ?_
    have hσ0 : goodOf c σ ⟨H.rt0, c.le (baseKA l).ρ.2⟩ = H.rt0 := hσ
    exact (congrArg (goodOf c σ) (Subtype.ext τ.2)).trans hσ0
  have hG : 0 < Real.sqrt ‖relab c (goodOf c σ) τ.1 ((U (goodOf c σ)).X k).Gm.det‖ :=
    Real.sqrt_pos.2 (norm_pos_iff.2 ((map_ne_zero _).2 ((U (goodOf c σ)).X k).Gm_det))
  have hl := lieFacZ_pos (Dw := Dw) x (wtOf Dw (flatWt Dw τ) 0)
  refine ⟨hτ, s.cInf σ / (lieFacZ Dw x (wtOf Dw (flatWt Dw τ) 0) *
    Real.sqrt ‖relab c (goodOf c σ) τ.1 ((U (goodOf c σ)).X k).Gm.det‖), div_pos (s.cInf_pos σ) (mul_pos hl hG),
    fun y hy => ?_⟩
  have h := s.homN_eq hy
  rw [homN, ptN, modelWt_flatWt _ hσ (hU _ hσ) τ k hτ, pnorm_modelFlat _ _ _ hy.1] at h
  have hx : ‖(mat y ⟨_, hτ⟩).det‖ ≠ 0 := norm_ne_zero_iff.2 (hy.1 _).1
  rw [← h, horizGen, norm_inv]
  field_simp
end GlobalTheory.FlatLine.Model
