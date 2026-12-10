-- Prove2me | solution 1 for GlobalTheory.LocM.At.degPiece_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T14:21:39.007511+00:00
-- url     : https://prove2.me/submissions/9628ca77-23b5-472c-82cd-cc9ae2f82b98

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Definitions.hex_d7.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentVec
import Theorems.hex_78.hex_23.Thm_GlobalTheory_LocM_oneAt_eq_zero
import Theorems.hex_1c.hex_25.Thm_GlobalTheory_LocM_mult_embOf
import Theorems.hex_f6.hex_89.Thm_GlobalTheory_LocM_mult_conj_embOf
import Theorems.hex_a9.hex_da.Thm_GlobalTheory_LocM_mult_le
import Theorems.hex_64.hex_87.Thm_GlobalTheory_LocM_At_expo_indWt
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory.LieMet GlobalTheory.Points
open GlobalTheory.GradedPieces
open GlobalTheory.CechPic (cls)
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
open GlobalTheory.LocM.At
variable (ct : At S κ p)
variable {k : Type} [Field k] (c : Curve k ct.YY.X) (τ : PsiT D) {i : ℕ}
namespace GlobalTheory.LocM.At
theorem _root_.solution (h₁ : 1 ≤ i) (h₂ : i ≤ j) : ct.degPiece c τ i = c.degStep ct.hasDR (embOf D τ) (i - 1) := by
  have := mult_le S (embOf D τ)
  rw [mult_embOf] at this
  rw [degPiece, expo_indWt _ _ h₁ (by omega), oneAt_eq_zero (σ := conjEmb _) (by rw [mult_conj_embOf]; omega), sub_zero]
  rfl
end GlobalTheory.LocM.At
