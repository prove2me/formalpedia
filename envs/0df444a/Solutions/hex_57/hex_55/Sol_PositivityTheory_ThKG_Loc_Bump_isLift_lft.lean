-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.isLift_lft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:14:26.67287+00:00
-- url     : https://prove2.me/submissions/c73ca3ad-ba8d-498f-adc4-be5a8ecc1063

import Definitions.hex_dd.hex_68.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchSlice
import Definitions.hex_6e.hex_72.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictHaar
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_29.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_TracePiReal
import Theorems.hex_6c.hex_64.Thm_PositivityTheory_ThKG_Loc_Bump_cont_pi
import Theorems.hex_37.hex_5d.Thm_PositivityTheory_ThKG_Loc_Bump_pi_eps
import Theorems.hex_a1.hex_2c.Thm_PositivityTheory_ThKG_Loc_Bump_pi_tmul
import Theorems.hex_f7.hex_bd.Thm_PositivityTheory_ThKG_Loc_Bump_pi_conj
import Theorems.hex_96.hex_a1.Thm_PositivityTheory_ThKG_Loc_Bump_emb_trace
import Theorems.hex_5f.hex_78.Thm_PositivityTheory_ThKG_Loc_Bump_trace_mixed
import Theorems.hex_c8.hex_c5.Thm_PositivityTheory_ThKG_Loc_Bump_openEmb
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_Doubling_absE_apply
import Theorems.hex_f4.hex_61.Thm_GlobalTheory_Doubling_absEw_eq_sq
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_2b.hex_46.Thm_PositivityTheory_ThKG_Loc_Bump_haar_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.Doubling
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution (B : Base F E) (hB : B.IsGood σ) : IsLift σ B (lft hB.cm B.emb) where
  supp c := at_of_fin (fin_lft _ _ c)
  pi := pi_lft _ _
  inv a ha := ext_at hB.cm B.emb (fun v => by rw [fin_lft, fin_of_at ha]) (pi_lft _ _ _)
  part a := ⟨at_of_fin fun v => compFin_eps v a, fun w => pi_eps _ a⟩
  conj a w := pi_conj hB.cm _ a
  incl x w := by
    change piInf (B.emb w) ((1 : AF F) ⊗ₜ[F] x) = _
    rw [pi_tmul]
    exact (congrArg (· * _) (map_one _)).trans (one_mul _)
  cont w := cont_pi _
  psi a ha := by
    rw [hB.std.2.2 _ fun u hu => by rw [← map_smul, ha u hu, map_zero],
      trace_mixed hB.cm _ _ fun w => emb_trace hB.cm (B.emb w) a]
  abs l hl := by
    rw [absE_apply, finprod_eq_one_of_forall_eq_one fun v => by rw [at_unit_iff.1 hl v, map_one], mul_one]
    push_cast
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [absEw_eq_sq hB.cm (B.emb w)]; rfl
  idAt l := mem_idAt
  unit c hc := ⟨(un hB.cm B.emb ⟨c, hc⟩).1, mem_idAt.1 (un hB.cm B.emb ⟨c, hc⟩).2, pi_uv _ _ _⟩
  haar x hx := by
    haveI := isTopologicalRing_tens (F := F) (E := E) (R := AF F)
    letI : MeasurableSpace (Loc.idAt E (evI F)) := borel _
    haveI : BorelSpace (Loc.idAt E (evI F)) := ⟨rfl⟩
    exact haar_units _ (openEmb hB.cm B.emb).1 (openEmb hB.cm B.emb).2 (fun a b => funext fun w => map_mul (piInf (B.emb w)) _ _) x
end PositivityTheory.ThKG.Loc.Bump
