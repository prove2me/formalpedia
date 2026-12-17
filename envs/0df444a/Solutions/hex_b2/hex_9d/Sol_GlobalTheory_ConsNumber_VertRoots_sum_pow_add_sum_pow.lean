-- Prove2me | solution 1 for GlobalTheory.ConsNumber.VertRoots.sum_pow_add_sum_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:06:07.540529+00:00
-- url     : https://prove2.me/submissions/73e3ca4e-7e18-4475-bad3-b9e257e679c6

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_76.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousCollapseQ
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernEvaluationCollapseVertical
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_16.hex_cd.Thm_GlobalTheory_OneBasis_ShortSum_sum_comp
import Theorems.hex_84.hex_07.Thm_GlobalTheory_OneBasis_UnifLoc_sum_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConsNumber GlobalTheory.ConsNumber.VertRoots
namespace GlobalTheory.ConsNumber.VertRoots
theorem _root_.solution {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] (k : ℕ)
    (a b : ι → R) (r : κ → R) (e : ι ≃ ι) (e' : ι ≃ κ)
    (ha : ∀ l, a l = r (e' l) ∨ a l = -r (e' l)) (hb : ∀ l, b l = -a (e l)) :
    (∑ l, a l ^ k) + ∑ l, b l ^ k = ∑ x, (r x ^ k + (-r x) ^ k) := by
  have h1 : ∑ l, b l ^ k = ∑ l, (-a l) ^ k := by
    simp_rw [hb]
    exact Equiv.sum_comp e (fun l => (-a l) ^ k)
  rw [h1, ← Finset.sum_add_distrib, ← Equiv.sum_comp e' (fun x => r x ^ k + (-r x) ^ k)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases ha l with h | h <;> rw [h]
  rw [neg_neg, add_comm]
end GlobalTheory.ConsNumber.VertRoots
