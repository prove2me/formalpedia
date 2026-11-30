-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.eG_irred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:02:42.830705+00:00
-- url     : https://prove2.me/submissions/4d10e7c1-380a-40c1-abea-004f3bbb5bc9

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_db.hex_70.Thm_Formalism_MainNotions_IntegralHeckeForms_eG_idem
import Theorems.hex_73.hex_0b.Thm_Formalism_MainNotions_IntegralHeckeForms_eG_comm
import Theorems.hex_1d.hex_96.Thm_Formalism_MainNotions_IntegralHeckeForms_eG_mem
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace Formalism.MainNotions.IntegralHeckeForms
theorem _root_.solution (i : X.Tw) (j : ℕ) (b : Bool) (W : Submodule (FractionRing (X.O i)) (Y.Fm i j b))
    (hW : GIrred Y i j b W) : (∀ x ∈ W, eG Y i j b x = x) ∨ (∀ x ∈ W, eG Y i j b x = 0) := by
  obtain ⟨_, hst, hirr⟩ := hW
  have hle : W.map (eG Y i j b) ≤ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact eG_mem Y i j b W hst x hx
  have hst' : GStable Y i j b (W.map (eG Y i j b)) := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨Y.actG i j b g x, hst g x hx, (eG_comm Y i j b g x).symm⟩
  rcases hirr _ hle hst' with h | h
  · right
    intro x hx
    have : eG Y i j b x ∈ W.map (eG Y i j b) := ⟨x, hx, rfl⟩
    rw [h] at this
    exact (Submodule.mem_bot _).1 this
  · left
    intro x hx
    rw [← h] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact eG_idem Y i j b y
end Formalism.MainNotions.IntegralHeckeForms
