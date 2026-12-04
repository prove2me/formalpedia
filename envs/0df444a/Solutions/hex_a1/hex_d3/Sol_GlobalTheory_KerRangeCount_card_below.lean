-- Prove2me | solution 1 for GlobalTheory.KerRangeCount.card_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:55:55.26538+00:00
-- url     : https://prove2.me/submissions/51cd6d6c-c590-4629-ba74-b381823e9440

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_49.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CardSubspacesOfFinrankMulCardBases
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Theorems.hex_1a.hex_13.Thm_GlobalTheory_KerRangeCount_card_subspaces
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory GlobalTheory.KerRangeCount
variable {k V : Type} [Field k] [Fintype k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
namespace GlobalTheory.KerRangeCount
theorem _root_.solution (A : Submodule k V) (i : ℕ) :
    Nat.card {W : Submodule k V // Module.finrank k W = i ∧ W ≤ A} =
      gaussBin (Fintype.card k) (Module.finrank k A) i := by
  rw [← card_subspaces (k := k) (V := A) i]
  refine (Nat.card_eq_of_bijective
    (fun W : {W : Submodule k A // Module.finrank k W = i} =>
      (⟨W.1.map A.subtype, by rw [Submodule.finrank_map_subtype_eq]; exact W.2,
        Submodule.map_subtype_le _ _⟩ :
        {W : Submodule k V // Module.finrank k W = i ∧ W ≤ A})) ⟨?_, ?_⟩).symm
  · intro W W' h
    exact Subtype.ext (Submodule.map_injective_of_injective A.injective_subtype (congrArg Subtype.val h))
  · rintro ⟨W, h1, h2⟩
    have e : (W.comap A.subtype).map A.subtype = W := by
      rw [Submodule.map_comap_subtype, inf_eq_right.2 h2]
    refine ⟨⟨W.comap A.subtype, ?_⟩, Subtype.ext e⟩
    rw [← Submodule.finrank_map_subtype_eq, e, h1]
end GlobalTheory.KerRangeCount
