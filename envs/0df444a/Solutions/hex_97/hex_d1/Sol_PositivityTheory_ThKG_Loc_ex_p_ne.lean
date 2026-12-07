-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.ex_p_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:51.408407+00:00
-- url     : https://prove2.me/submissions/3a38e62e-fee2-4053-add2-ff8bd4f997f3

import Definitions.hex_d2.hex_5c.Def_Development_WeilBound_ThetaLifts_LocalTheory_MemPolData
import Definitions.hex_4d.hex_38.Def_Development_WeilBound_ThetaLifts_LocalTheory_StepFacEq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map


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
variable {B : Base F E}
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution {A P : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup P] [Module ℂ P] [Nontrivial P] {p : A →ₗ[ℂ] P} {S : Submodule ℂ A}
    (h : S.map p = ⊤) : ∃ x ∈ S, p x ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : P)
  obtain ⟨f, hf, e⟩ := Submodule.mem_map.1 (h ▸ Submodule.mem_top : ξ ∈ S.map p)
  exact ⟨f, hf, e ▸ hξ⟩
end PositivityTheory.ThKG.Loc
