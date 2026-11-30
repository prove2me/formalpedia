-- Prove2me | solution 1 for GlobalTheory.SSListPf.split_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:48:02.920952+00:00
-- url     : https://prove2.me/submissions/d00795b4-2d86-4c8b-93e1-341187a6426d

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleConstituentsCharpolyProduct
import Theorems.hex_83.hex_f4.Thm_GlobalTheory_SSListPf_split_zero
import Theorems.hex_35.hex_7a.Thm_GlobalTheory_SSListPf_split_irr
import Theorems.hex_39.hex_aa.Thm_GlobalTheory_SSListPf_split_step
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSListPf
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial GlobalTheory.StringRepresentationDecomposition
open scoped Matrix
variable {Γ : Type} [Group Γ] {K : Type} [Field K]
namespace GlobalTheory.SSListPf
theorem _root_.solution (d : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    Module.finrank K V = d → ∀ ρ : Γ →* Module.End K V, Split ρ := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ hV ρ
  by_cases hex : ∃ W : Submodule K V, AInv ρ W ∧ W ≠ ⊥ ∧ W ≠ ⊤
  · have hW : AInv ρ hex.choose := hex.choose_spec.1
    have hb : hex.choose ≠ ⊥ := hex.choose_spec.2.1
    have ht : hex.choose ≠ ⊤ := hex.choose_spec.2.2
    have hlt : Module.finrank K hex.choose < d := by
      rw [← hV]; exact Submodule.finrank_lt ht
    have hpos : 0 < Module.finrank K hex.choose :=
      Nat.pos_of_ne_zero fun h => hb (Submodule.finrank_eq_zero.mp h)
    have hq : Module.finrank K (V ⧸ hex.choose) + Module.finrank K hex.choose = d := by
      rw [← hV]; exact Submodule.finrank_quotient_add_finrank _
    exact split_step ρ hex.choose hW (ih _ hlt hex.choose rfl (resEnd ρ hex.choose hW))
      (ih _ (by omega) (V ⧸ hex.choose) rfl (quoEnd ρ hex.choose hW))
  · push_neg at hex
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exact split_zero ρ (hV.trans h0)
    · refine split_irr ρ (hV ▸ h0) fun W hW => ?_
      by_cases hb : W = ⊥
      · exact Or.inl hb
      · exact Or.inr (hex W hW hb)
end GlobalTheory.SSListPf
