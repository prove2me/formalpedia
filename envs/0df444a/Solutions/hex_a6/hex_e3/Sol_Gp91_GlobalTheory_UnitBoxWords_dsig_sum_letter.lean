-- Prove2me | solution 1 for Gp91.GlobalTheory.UnitBoxWords.dsig_sum_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T03:56:38.643372+00:00
-- url     : https://prove2.me/submissions/67b422cc-bbb5-425c-93cc-64ec01c2bba3

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_60.hex_db.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionDiscreteSeriesProperties
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_9d.hex_dc.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_KFiniteDerivativesFiniteSpan
import Theorems.hex_eb.hex_25.Thm_Gp91_GlobalTheory_DerivedAction_exists_lin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.UnitBoxWords
open PI.UpqRep GlobalTheory.DerivedAction
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {mu : Fin (2 * r + k + 1) → ℝ}
namespace Gp91.GlobalTheory.UnitBoxWords
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mx k r → (H →L[ℂ] H)}
    {J : Type} [Fintype J] {Z : J → Mx k r} (hZ : ∀ j, InLieHpk k r (Z j)) (c : J → ℝ) {v : H}
    (hv : v ∈ smoothVecs (k := k) (r := r) σ) :
    dsig (k := k) (r := r) σ (∑ j, c j • Z j) v = ∑ j, (c j : ℂ) • dsig (k := k) (r := r) σ (Z j) v := by
  obtain ⟨Lm, hL⟩ := Gp91.GlobalTheory.DerivedAction.exists_lin hv
  have hsum : InLieHpk k r (∑ j, c j • Z j) :=
    Submodule.sum_mem (lieSubspace k r) (fun j _ => Submodule.smul_mem (lieSubspace k r) (c j) (hZ j))
  rw [(hL _ hsum).1, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, (hL _ (hZ j)).1]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) (c j) (Lm (Z j))
end Gp91.GlobalTheory.UnitBoxWords
