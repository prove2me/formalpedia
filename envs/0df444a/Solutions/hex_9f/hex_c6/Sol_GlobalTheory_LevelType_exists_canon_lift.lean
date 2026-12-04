-- Prove2me | solution 1 for GlobalTheory.LevelType.exists_canon_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:20:43.925597+00:00
-- url     : https://prove2.me/submissions/001a41b5-2070-4b56-9952-76058f6743cb

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContractNeZero
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelType
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.SmGL.DepthZero ValuativeRel Matrix
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {p : ℕ}
  {n : Type} [Fintype n] [DecidableEq n]
variable [Fact p.Prime]
namespace GlobalTheory.LevelType
theorem _root_.solution (hp : resCard F = p) (g : GL n (ZMod p)) :
    ∃ h : GL n F, (∀ a b, h.val a b = ((g.val a b).val : F)) ∧ IsLift g h := by
  let M : Matrix n n 𝒪[F] := Matrix.of fun a b => (((g.val a b).val : ℕ) : 𝒪[F])
  obtain ⟨κ, hκ, -⟩ := exists_gl_lift_of_reduction hp M g (fun a b => by
    change red hp (((g.val a b).val : ℕ) : 𝒪[F]) = g.val a b
    rw [map_natCast, ZMod.natCast_zmod_val])
  have hvl1 : ∀ a b, (GeneralLinearGroup.map (algebraMap 𝒪[F] F) κ).val a b = ((g.val a b).val : F) := by
    intro a b
    change ((κ.val a b : 𝒪[F]) : F) = _
    rw [hκ]
    exact map_natCast (algebraMap 𝒪[F] F) _
  refine ⟨GeneralLinearGroup.map (algebraMap 𝒪[F] F) κ, hvl1, fun a b => ?_⟩
  rw [hvl1, sub_self, map_zero]
  exact zero_lt_one
end GlobalTheory.LevelType
