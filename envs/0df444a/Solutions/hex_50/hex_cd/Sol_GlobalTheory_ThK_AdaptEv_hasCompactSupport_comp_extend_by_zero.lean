-- Prove2me | solution 1 for GlobalTheory.ThK.AdaptEv.hasCompactSupport_comp_extend_by_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:20:42.026039+00:00
-- url     : https://prove2.me/submissions/fecddb2c-7f64-4020-a114-0deb5b963bd2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_f0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionPreservesAdelicSchwartz
import Theorems.hex_02.hex_ba.Thm_GlobalTheory_ThK_AdaptEv_continuous_extend_by_zero_block
import Theorems.hex_54.hex_d7.Thm_GlobalTheory_ThK_AdaptEv_restrict_extend_by_zero
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
namespace GlobalTheory.ThK.AdaptEv
theorem _root_.solution {κ ι κ₁ R : Type} [Zero R] [TopologicalSpace R]
    (eq : κ ≃ ι ⊕ κ₁) {g : (κ → R) → ℂ} (hg : HasCompactSupport g) : HasCompactSupport (g ∘ ext0 eq) := by
  have hr : Continuous (res2 (R := R) eq) := continuous_pi fun j => continuous_apply _
  refine IsCompact.of_isClosed_subset (hg.image hr) (isClosed_tsupport _) ?_
  refine (closure_minimal (fun y hy => ?_) ((isClosed_tsupport g).preimage (continuous_extend_by_zero_block eq))).trans ?_
  · exact subset_tsupport g hy
  · intro y hy
    exact ⟨ext0 eq y, hy, restrict_extend_by_zero eq y⟩
end GlobalTheory.ThK.AdaptEv
