-- Prove2me | solution 1 for GlobalTheory.PolFan.ConeMatch.exists_pos_of_sum_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:23:04.813886+00:00
-- url     : https://prove2.me/submissions/dd4f26c5-0bad-4302-8822-c3145a0e5aa2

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
theorem _root_.solution {n : ℕ} (f : Fin n → ℝ) (h : ∑ i, f i = 1) : ∃ i, 0 < f i := by
  by_contra hc
  push_neg at hc
  have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hc i)
  linarith
