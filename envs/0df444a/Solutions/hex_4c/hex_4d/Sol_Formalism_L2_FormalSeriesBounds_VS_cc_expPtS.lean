-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.cc_expPtS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:02:47.035199+00:00
-- url     : https://prove2.me/submissions/85b2e0e6-7f4a-4b45-ba1c-f656324acea9

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_6b.hex_98.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_subst_eq
import Theorems.hex_71.hex_52.Thm_Formalism_L2_FormalSeriesBounds_VS_toAllS_expPtS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution (o : Orb) (g : Fin 2) (x : Fin 2 × Fin dd) :
    MvPowerSeries.constantCoeff ((Y.rawSelf (p o)).expPt g x) = 0 := by
  obtain ⟨col, i⟩ := x
  have h0 : MvPowerSeries.constantCoeff (toAllS (I := IS I0) o ((Y.rawSelf (p o)).expPt g (col, i))) = 0 := by
    rw [toAllS_expPtS]
    exact cc_EK Y p _ _
  rw [toAllS, VP.cc_subst_eq] at h0
  · exact h0
  · intro w
    exact MvPowerSeries.constantCoeff_X _
end Formalism.L2.FormalSeriesBounds.VS
