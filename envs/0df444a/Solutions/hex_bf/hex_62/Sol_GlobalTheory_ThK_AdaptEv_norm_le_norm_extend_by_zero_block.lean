-- Prove2me | solution 1 for GlobalTheory.ThK.AdaptEv.norm_le_norm_extend_by_zero_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:17:41.602025+00:00
-- url     : https://prove2.me/submissions/1f326714-0208-4dc2-a876-1f0b614e772f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_f0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionPreservesAdelicSchwartz
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_cc.hex_62.Thm_GlobalTheory_ThK_AdaptEv_ext0_inr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {κ ι κ₁ V : Type} [Fintype κ] [Fintype κ₁] [NormedAddCommGroup V]
    (eq : κ ≃ ι ⊕ κ₁) (a : κ₁ → V) : ‖a‖ ≤ ‖ext0 eq a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  have h := norm_le_pi_norm (ext0 eq a) (eq.symm (Sum.inr j))
  rwa [ext0_inr] at h
end GlobalTheory.ThK.AdaptEv
