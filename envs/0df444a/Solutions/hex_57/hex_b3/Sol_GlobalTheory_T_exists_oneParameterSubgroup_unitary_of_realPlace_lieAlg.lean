-- Prove2me | solution 1 for GlobalTheory.T.exists_oneParameterSubgroup_unitary_of_realPlace_lieAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:12:34.30161+00:00
-- url     : https://prove2.me/submissions/2891b251-b8b4-4dc1-8393-b80ac3827300

import Mathlib
import Definitions.hex_ba.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneParameterSubgroupUnitaryOfRealPlaceLieA
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_66.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneParameterSubgroupUnitaryOfRealPlaceLieAStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_71.hex_cc.Thm_GlobalTheory_HoweD_exists_line_of_upqD
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (β : Type) [Fintype β]
    [DecidableEq β] (R S : InfinitePlace F → ℕ) (τ : ∀ w : InfinitePlace F, EmbOver E w) (J : Matrix β β (AE F E)) (b : ℂ)
    (C : ∀ w : InfinitePlace F, Matrix β (Ix (R w) (S w)) ℂ), IsCMExt F E σ → (∀ w, IsFrame (b • J.map (piInf (τ w))) (C w)) →
    ∀ Y : ∀ w : InfinitePlace F, Mat (R w) (S w), (∀ w, Y w ∈ upq (R w) (S w)) → ∃ γ ∈ RLines σ J, IsGenD τ C γ Y := by
  first | exact @GlobalTheory.HoweD.exists_line_of_upqD | exact GlobalTheory.HoweD.exists_line_of_upqD | (intros; apply GlobalTheory.HoweD.exists_line_of_upqD <;> assumption)
end _root_.GlobalTheory.T
