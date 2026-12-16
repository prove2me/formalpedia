-- Prove2me | solution 2 for GlobalTheory.PolFan.ConeMatch.exists_pos_of_sum_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:34:02.925944+00:00
-- url     : https://prove2.me/submissions/51c2b00d-c65f-4e37-a2bb-a1d6699015e7

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_30.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeMatchRaysOfLinearIndependentIntForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.ConeMatch
variable {V : Type} [AddCommGroup V] [Module ℝ V]
namespace GlobalTheory.PolFan.ConeMatch
theorem _root_.solution {n : ℕ} (f : Fin n → ℝ) (h : ∑ i, f i = 1) : ∃ i, 0 < f i := by
  by_contra hc
  push_neg at hc
  have : ∑ i, f i ≤ 0 := Finset.sum_nonpos fun i _ => hc i
  linarith
end GlobalTheory.PolFan.ConeMatch
