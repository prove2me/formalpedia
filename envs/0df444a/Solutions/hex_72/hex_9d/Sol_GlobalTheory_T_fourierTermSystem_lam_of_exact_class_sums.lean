-- Prove2me | solution 1 for GlobalTheory.T.fourierTermSystem_lam_of_exact_class_sums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:29:30.528127+00:00
-- url     : https://prove2.me/submissions/ce3d95d0-f0e9-4b3d-bd79-69de67337bd1

import Mathlib
import Definitions.hex_cb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemLamOfExactClassSums
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_dd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemLamOfExactClassSumsStatement
import Theorems.hex_1a.hex_bd.Thm_GlobalTheory_Poinc_SepLam_lam_of_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (bar : O → O) (q s : ℕ) (W : Matrix (Fin s) (Fin s) ℤ) (A : Type) [CommRing A] [IsLocalRing A] (Φ : VPre bar q W A) (N₁ : ℕ), 1 ≤ s → 3 ≤ N₁ → Φ.Exact N₁ → Φ.abelian₂ := by
  first | exact @GlobalTheory.Poinc.SepLam.lam_of_exact | exact GlobalTheory.Poinc.SepLam.lam_of_exact | (intros; apply GlobalTheory.Poinc.SepLam.lam_of_exact <;> assumption)
end _root_.GlobalTheory.T
