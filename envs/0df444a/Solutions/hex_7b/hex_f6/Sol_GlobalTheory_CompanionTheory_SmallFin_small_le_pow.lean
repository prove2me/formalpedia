-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmallFin.small_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:03:18.103881+00:00
-- url     : https://prove2.me/submissions/770d3ca6-2e9b-4685-81bf-3228b924bc20

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_59.hex_10.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsPointOfVal
import Definitions.hex_71.hex_56.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_NvalLeOfMul
import Theorems.hex_40.hex_71.Thm_GlobalTheory_CompanionTheory_SmallFin_fin_small
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallFin
namespace GlobalTheory.CompanionTheory.SmallFin
theorem _root_.solution : Hypotheses2 → ∀ (D : D7) (T : Core D) (j : ℕ) (Y : Deep T j) (e : ℕ) (o : ℝ), Y.Good e o → 2 < Module.finrank ℚ D.host.E / 2 → ∀ (Z : Comp Y.d.Xo₂ Y.d.c₂) (u : GlobalTheory.AllWt.Weight (T.Q.Dw j)) (t : ℝ), GoodOn Y.U (xiR D) (fun _ => D.sp.W j) Y.dict Z (wtOf (T.Q.Dw j) u 0) → GlobalTheory.DegVal.BirOn Y.U Z (wtOf (T.Q.Dw j) u 0) → NoBase Y.U Z (wtOf (T.Q.Dw j) u 0) → 0 < Y.dg u Z → ∀ (la : HeightOneSpectrum (𝓞 Y.d.c₂.F)) (ν : Valuation (Om Z) NNReal), (∀ c : 𝓞 Y.d.c₂.F, ν (algebraMap Y.d.c₂.F (Om Z) (c : Y.d.c₂.F)) ≤ 1) → (∀ c ∈ la.asIdeal, ν (algebraMap Y.d.c₂.F (Om Z) (c : Y.d.c₂.F)) < 1) → ∀ τ : ℕ, 0 < τ → ∀ f ∈ smallL Y.U (xiR D) (fun _ => D.sp.W j) Y.dict Z (wtOf (T.Q.Dw j) u 0) τ t, ∃ l ∈ latOn Y.U Z (wtOf (T.Q.Dw j) u 0), ν (genVal Z (f : Rul Y.d.Xo₂ Y.d.c₂)) ≤ ν (genVal Z (l : Rul Y.d.Xo₂ Y.d.c₂)) ^ τ := by
  intro _ D T j Y e o _ _ Z u t hG hB _ _ la ν h1 h2 τ _ f hf
  exact fin_small Y.U Z _ hG.2.1 hG.2.2 hB la ν h1 h2 τ f fun v hv => hf.1 la v hv
end GlobalTheory.CompanionTheory.SmallFin
