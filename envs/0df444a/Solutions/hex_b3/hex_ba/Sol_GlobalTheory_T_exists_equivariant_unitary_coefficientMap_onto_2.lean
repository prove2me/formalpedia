-- Prove2me | solution 2 for GlobalTheory.T.exists_equivariant_unitary_coefficientMap_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:29.125469+00:00
-- url     : https://prove2.me/submissions/fbe234ef-90c0-43c6-96c6-fda320bec6d8

import Mathlib
import Definitions.hex_54.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsEquivariantUnitaryCoefficientMapOnto
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_7b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsEquivariantUnitaryCoefficientMapOntoStatement
import Theorems.hex_b3.hex_c4.Thm_GlobalTheory_St_coefficient_map_exists_onto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (F : Formalism.L2.Forms.Forms0 D u) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V), WittX X u wt → ∃ J : X.Vpi u →ₗ⋆[ℂ] (Formalism.L2.Forms.Fr D 0 (Nat.zero_le _) → ℂ), JOK X u F wt J ∧ ∀ p ∈ Formalism.L2.Forms.ValC (Formalism.L2.Forms.gramC (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Formalism.L2.Forms.embT D)) (Formalism.L2.Forms.lamT u 0), ∃ ξ, J ξ = p := by
  first | exact @GlobalTheory.St.coefficient_map_exists_onto | exact GlobalTheory.St.coefficient_map_exists_onto | (intros; apply GlobalTheory.St.coefficient_map_exists_onto <;> assumption)
end _root_.GlobalTheory.T
