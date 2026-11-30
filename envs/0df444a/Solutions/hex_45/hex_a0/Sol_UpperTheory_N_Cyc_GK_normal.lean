-- Prove2me | solution 1 for UpperTheory.N.Cyc.GK_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:24:54.538666+00:00
-- url     : https://prove2.me/submissions/bb7c8d99-9016-460b-b4e7-0b2c22f4951e

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Theorems.hex_44.hex_71.Thm_UpperTheory_N_Cyc_map_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open UpperTheory UpperTheory.N UpperTheory.N.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.N.Cyc
theorem _root_.solution {M : ℕ} (hM : 0 < M) : (GK (Kc l M hM)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [GK, IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
  intro x hx
  have h1 : g⁻¹ x ∈ (Kc l M hM).1 :=
    map_mem hM _ (fun y hy => IntermediateField.subset_adjoin _ _ hy) (g⁻¹ : GQ l).toAlgHom x hx
  show g (n (g⁻¹ x)) = x
  rw [hn _ h1]
  exact g.apply_symm_apply x
end UpperTheory.N.Cyc
