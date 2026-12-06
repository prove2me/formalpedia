-- Prove2me | solution 2 for GlobalTheory.T.lowerUnipotent_blockDiag_cosets_distinct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:01:28.973162+00:00
-- url     : https://prove2.me/submissions/6447309a-5a13-44fa-8c33-c98559170884

import Mathlib
import Definitions.hex_61.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerUnipotentBlockDiagCosetsDistinct
import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
import Definitions.hex_09.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerUnipotentBlockDiagCosetsDistinctStatement
import Theorems.hex_10.hex_38.Thm_GlobalTheory_CosetDistinct_coset_uniq
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke GlobalTheory.LowerHecke
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (ϖ : kˣ), valuation k (ϖ : k) = uniformizer k → ∀ (s : Finset D) (R : Finset (GL D k)), IsRepsK (torusElt k D ϖ (indic s)) R → ∀ (κ κ' : GL D k → GL D k), (∀ g ∈ R, κ g ∈ KO k D ∧ κ' g ∈ KO k D ∧ g = κ g * torusElt k D ϖ (indic s) * κ' g) → ∀ g ∈ R, ∀ g' ∈ R, ∀ ν ν' : Matrix D A k, (lowU ν * emb₂ k (Equiv.refl (A ⊕ D)) (1, κ g) * mtor ϖ (indic s))⁻¹ * (lowU ν' * emb₂ k (Equiv.refl (A ⊕ D)) (1, κ g') * mtor ϖ (indic s)) ∈ parahoric k A D → g = g' ∧ ∃ μ : Matrix D A k, (∀ i a, valuation k (μ i a) < 1) ∧ ν' - ν = g.1 * μ := by
  first | exact @GlobalTheory.CosetDistinct.coset_uniq | exact GlobalTheory.CosetDistinct.coset_uniq | (intros; apply GlobalTheory.CosetDistinct.coset_uniq <;> assumption)
end _root_.GlobalTheory.T
