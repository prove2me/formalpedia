-- Prove2me | solution 1 for PositivityTheory.ThKW.lat_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:35:57.915277+00:00
-- url     : https://prove2.me/submissions/d81e84f2-bcb2-4aa1-afd5-2037872cadc5

import Definitions.hex_dc.hex_d9.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_GoodLat
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_a9.hex_3d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepA
import Theorems.hex_93.hex_a2.Thm_PositivityTheory_ThKW_LatRepA_exists_dualBasis
import Theorems.hex_a2.hex_f1.Thm_PositivityTheory_ThKW_LatRepA_tm_sub_left
import Theorems.hex_3f.hex_56.Thm_PositivityTheory_ThKW_LatRepA_tm_sum_right
import Theorems.hex_8e.hex_2d.Thm_PositivityTheory_ThKW_LatRepA_tm_smul_right
import Theorems.hex_84.hex_b5.Thm_PositivityTheory_ThKW_LatRepA_eq_sum_coordM
import Theorems.hex_2a.hex_b4.Thm_PositivityTheory_ThKW_LatRepA_smul_ratWF
import Theorems.hex_03.hex_8a.Thm_PositivityTheory_ThKW_LatRepA_tm_mem_latOF
import Theorems.hex_cd.hex_74.Thm_PositivityTheory_ThKW_LatRepA_fin_coord
import Theorems.hex_bb.hex_b7.Thm_PositivityTheory_ThKW_LatRepA_pair_sub
import Theorems.hex_de.hex_49.Thm_PositivityTheory_ThKW_LatRepA_smul_pair
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2f.Thm_Formalism_L2_Col_Deco_Ok_exists_dualBasis
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_da.hex_35.Thm_GroundTheory_Global_exists_sub_mem_integralFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF
open PositivityTheory PositivityTheory.ThKW
open LatRepA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ} {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)}
namespace PositivityTheory.ThKW
theorem _root_.solution (h : GoodLat Λ) (x : WOF F E nS nT) (hx : x.map (infPartF F E) = 0) :
    ∃ γ : Matrix (Fin nT) (Fin nS) E,
      x - algebraMap (AF F) (AEF F E) (pairA F 0 1) • ratWF (F := F) γ ∈ latOF F E nS nT Λ := by
  obtain ⟨m, y, l, hy, _, e⟩ := exists_dualBasis (F := F) h
  choose f hf using fun j => GroundTheory.Global.exists_sub_mem_integralFiniteAdeles (R := 𝓞 F) (coordM (AF F) (l j) x).2
  refine ⟨∑ j, f j • y j, ?_⟩
  rw [smul_ratWF, tm_sum_right]
  nth_rewrite 1 [eq_sum_coordM e x]
  rw [← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  rw [tm_smul_right, ← tm_sub_left, fin_coord hx, smul_pair, mul_one, pair_sub]
  exact tm_mem_latOF (hf j) (hy j)
end PositivityTheory.ThKW
