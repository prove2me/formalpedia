-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.sideV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:11.667561+00:00
-- url     : https://prove2.me/submissions/e898bf7a-8215-47bc-9a2b-84830e6a3706

import Definitions.hex_9d.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_Cross
import Definitions.hex_3c.hex_76.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedMultiplicityOneProportional
import Definitions.hex_c7.hex_78.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv2
import Definitions.hex_96.hex_0c.Def_Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
import Theorems.hex_f1.hex_9d.Thm_PositivityTheory_ThKG_Loc_side_of
import Theorems.hex_25.hex_e0.Thm_PositivityTheory_ThKG_Loc_cont_weil
import Theorems.hex_aa.hex_b0.Thm_PositivityTheory_ThKG_Loc_crossM
import Theorems.hex_67.hex_2c.Thm_PositivityTheory_ThKG_Loc_admissible_pure_tensor_schwartz
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_d2.hex_63.Thm_P2M_PositivityTheory_ThKG_pairV__640b72633b7a
import Theorems.hex_81.hex_d8.Thm_PositivityTheory_ThKG_pairV
import Theorems.hex_50.hex_07.Thm_PositivityTheory_ThKG_weilCondV
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ Y W}
variable {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {R : RealMaps F a a'}
  {Rf : FinMaps F a a'}
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution (H : Hyp) (m : IsMatched B G X om om' R Rf) : Side B G.M om R.p Rf.p fun _ => SB _ :=
  side_of H (pairV m.triple) (pairV' m.triple) (crossM m) m.fin.onto' m.real.quot'.onto m.real.quot.onto (fun _ => le_rfl)
    (fun v _ => Submodule.mem_map.1 (m.fin.onto v ▸ Submodule.mem_top)) (fun _ _ _ _ _ _ h _ => h) (schA F _)
    (fun f _ a => admissible_pure_tensor_schwartz m.triple.geo.hM f a)
    (fun Φ hΦ => ⟨hΦ, ((H.weil F E σ B _ _ _ _ _ _ _ om _ _ _ _ (pairV m.triple) (weilCondV m.triple)).1 Φ hΦ).1⟩)
    (fun _ a => cont_weil H (pairV m.triple) (weilCondV m.triple) a)
    fun f hf φ a => (H.kills F E σ B _ _ G X om om' R Rf m).1 f hf φ a.1 a.2
end PositivityTheory.ThKG.Loc
