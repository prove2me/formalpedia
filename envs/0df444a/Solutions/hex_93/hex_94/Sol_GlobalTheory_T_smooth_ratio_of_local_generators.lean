-- Prove2me | solution 1 for GlobalTheory.T.smooth_ratio_of_local_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:43:16.096107+00:00
-- url     : https://prove2.me/submissions/75151962-7092-40b9-9945-350eeadd9c63

import Mathlib
import Definitions.hex_a4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothRatioOfLocalGenerators
import Mathlib
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPotentialPullback
import Definitions.hex_e4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothRatioOfLocalGeneratorsStatement
import Theorems.hex_85.hex_f7.Thm_GlobalTheory_DivSec_sub_eq_re_of_eqns
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (σ : F →+* ℂ) (C : Closeds Y.X) (n : Pts Y σ → ℝ) (V V' : Y.X.affineOpens) (t : Γ(Y.X, V.1)) (t' : Γ(Y.X, V'.1)) (f f' : Pts Y σ → ℝ), (∃ y : Y.X, y ∉ C) → (Scheme.IdealSheafData.vanishingIdeal C).ideal V = Ideal.span {t} → (Scheme.IdealSheafData.vanishingIdeal C).ideal V' = Ideal.span {t'} → (Y.an σ).SmoothOn (ptsIn Y.str σ V.1) f → (Y.an σ).SmoothOn (ptsIn Y.str σ V'.1) f' → (∀ z ∈ ptsIn Y.str σ V.1, n z ^ 2 = ‖ev Y.str σ V.1 t z‖ ^ 2 * Real.exp (-f z)) → (∀ z ∈ ptsIn Y.str σ V'.1, n z ^ 2 = ‖ev Y.str σ V'.1 t' z‖ ^ 2 * Real.exp (-f' z)) → ∀ y₀ ∈ ptsIn Y.str σ V.1 ∩ ptsIn Y.str σ V'.1, ∃ W : Set (Pts Y σ), IsOpen W ∧ y₀ ∈ W ∧ ∃ G : Pts Y σ → ℂ, (Y.an σ).HoloOn W G ∧ ∀ z ∈ W ∩ ptsIn Y.str σ V.1 ∩ ptsIn Y.str σ V'.1, f z - f' z = (G z).re := by
  first | exact @GlobalTheory.DivSec.sub_eq_re_of_eqns | exact GlobalTheory.DivSec.sub_eq_re_of_eqns | (intros; apply GlobalTheory.DivSec.sub_eq_re_of_eqns <;> assumption)
end _root_.GlobalTheory.T
