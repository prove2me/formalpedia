-- Prove2me | solution 1 for Formalism.MainNotions.N.length_le_of_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:06:05.217325+00:00
-- url     : https://prove2.me/submissions/fffb1fc3-7f98-4e51-86e9-146a3abb7d17

import Mathlib
import Definitions.hex_32.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLen
import Theorems.hex_0b.hex_29.Thm_Formalism_MainNotions_N_length_torsionBy_pow_le
import Theorems.hex_65.hex_2b.Thm_Formalism_MainNotions_N_length_torsion_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
variable {O LL V : Type} [CommRing O] [Field LL] [Algebra O LL] [AddCommGroup V] [Module LL V] [Module O V]
  [IsScalarTower O LL V]
namespace Formalism.MainNotions.N
theorem _root_.solution (T : Submodule O V) {n : ℕ} (b : Fin n → V)
    (hT : T = Submodule.span O (Set.range b)) (a : O) (ha : algebraMap O LL a ≠ 0) (c : ℕ)
    (W : Submodule O (V ⧸ T)) (hW : ∀ x ∈ W, a ^ c • x = 0) :
    Module.length O ↥W ≤ (n : ℕ∞) * (c : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by
  have hle : W ≤ Submodule.torsionBy O (V ⧸ T) (a ^ c) := fun x hx => by
    rw [Submodule.mem_torsionBy_iff]
    exact hW x hx
  have h3 := length_torsion_quot T b hT a ha
  calc Module.length O ↥W ≤ Module.length O ↥(Submodule.torsionBy O (V ⧸ T) (a ^ c)) :=
        Module.length_le_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    _ ≤ (c : ℕ∞) * Module.length O ↥(Submodule.torsionBy O (V ⧸ T) a) := length_torsionBy_pow_le a c
    _ ≤ (c : ℕ∞) * ((n : ℕ∞) * Module.length O (O ⧸ Ideal.span {a})) := by
        first
          | exact mul_le_mul' le_rfl h3
          | gcongr
    _ = (n : ℕ∞) * (c : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by ring
end Formalism.MainNotions.N
