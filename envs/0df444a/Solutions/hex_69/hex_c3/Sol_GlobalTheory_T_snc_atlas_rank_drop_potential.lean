-- Prove2me | solution 1 for GlobalTheory.T.snc_atlas_rank_drop_potential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:23:27.825642+00:00
-- url     : https://prove2.me/submissions/9d86b819-af2c-4707-bba0-dfc7f92164df

import Mathlib
import Definitions.hex_e0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncAtlasRankDropPotential
import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncAtlasRankDropPotentialStatement
import Theorems.hex_71.hex_96.Thm_GlobalTheory_SNCRankDrop_mInt_eq_zero_of_rankDropAlong


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : FinHolAtlas d X)
    (B : FinHolAtlas (n + 1) Y) (μ : Y → X) (hμ : HoloMap B A μ) (q r : ℕ) (L : Fin q → LocPot X)
    (t : Fin q → X → X → ℂ) (W : Fin r → Set Y) (e : Fin q → Fin r → ℕ) (k : Fin r)
    (C : FinHolAtlas n (W k)), HoloMap C B Subtype.val → GlobalTheory.SNCComp.IsSNCAtlas B μ L t W e k C →
    RankDropAlong A μ B (W k) → ∀ Φ : Fin n → LocPot X, (∀ i, IsPotential A (Φ i)) →
    ∀ g : W k → ℝ, mInt C (fun i => ((Φ i).pullback μ hμ.1).pullback Subtype.val continuous_subtype_val) g = 0 := by
  first | exact @GlobalTheory.SNCRankDrop.mInt_eq_zero_of_rankDropAlong | exact GlobalTheory.SNCRankDrop.mInt_eq_zero_of_rankDropAlong | (intros; apply GlobalTheory.SNCRankDrop.mInt_eq_zero_of_rankDropAlong <;> assumption)
end _root_.GlobalTheory.T
