-- Prove2me | solution 1 for GlobalTheory.LvT.ValEq.blk_mem_intSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:03.14662+00:00
-- url     : https://prove2.me/submissions/4cd34061-c01a-441e-afd2-6c9b70862354

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
import Theorems.hex_00.hex_32.Thm_GlobalTheory_LvT_ValEq_map_roundAct
import Theorems.hex_0f.hex_21.Thm_GlobalTheory_LvT_ValEq_roundAct_mem
import Theorems.hex_f2.hex_dd.Thm_GlobalTheory_LvT_ValEq_blk_round_ten
import Theorems.hex_dd.hex_9f.Thm_GlobalTheory_LvT_ValEq_smul_mem_intSpan
import Theorems.hex_82.hex_c1.Thm_GlobalTheory_LvT_ValEq_ten_mem_intSpan
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_33.hex_8c.Thm_Formalism_MainNotions_product_first_zeroth_parts_delSq_wSh
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d0.hex_33.Thm_Formalism_UG_P_wlocal_map_weyl
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.ValEq
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
open Formalism.UG.P
variable {D : D7}
namespace GlobalTheory.LvT.ValEq
theorem _root_.solution {n : ℕ} (w : D.what₂.places.Pl) (lam : D.what₂.Tau → DomWeight n) (s : ℤ)
    (g : D.what₂.Tau → GL (Fin n) (Ow D w))
    (z : MvPolynomial (D.what₂.Tau × Fin n × Fin n) ℂ) (hz : z ∈ IntSpan D w lam) :
    blk (fun τ => roundAct ℂ n (wSh (lam τ) s) (Matrix.GeneralLinearGroup.map (embO D w) (g τ))) z ∈
      IntSpan D w lam := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨r, f, hr, hf, rfl⟩ := hx
    rw [map_smul, blk_round_ten]
    refine smul_mem_intSpan w lam r hr _ ?_
    have := ten_mem_intSpan w lam
      (fun τ => roundAct (Ow D w) n (wSh (lam τ) s) (g τ) (MvPolynomial.map (Int.castRingHom _) (f τ))) (fun τ => by
        rw [← Formalism.MainNotions.product_first_zeroth_parts.delSq_wSh _ (lam τ) s]
        apply roundAct_mem
        rw [Formalism.MainNotions.product_first_zeroth_parts.delSq_wSh]
        exact wlocal_map_weyl _ _ _ _ (hf τ))
    convert this using 2
    funext τ
    rw [map_roundAct, MvPolynomial.map_map, RingHom.ext_int ((embO D w).comp (Int.castRingHom _)) (Int.castRingHom ℂ)]
  | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [map_neg]; exact AddSubgroup.neg_mem _ hx
end GlobalTheory.LvT.ValEq
