-- Prove2me | solution 1 for GlobalTheory.Published.NefRiemannRoch.tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:48:00.408578+00:00
-- url     : https://prove2.me/submissions/0f6b172a-8f54-4986-87ee-aa8ca69a4e02

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Theorems.hex_b2.hex_99.Thm_GlobalTheory_Published_NefRiemannRoch_isBigO
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Published
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)] {D : ℕ}
namespace GlobalTheory.Published
namespace NefRiemannRoch
theorem _root_.solution (h : NefRiemannRoch) (hp : IsProjOver (strHom k X))
    (hD : topologicalKrullDim X = D) {L : LB X} (hL : IsNef k L) :
    Tendsto (fun m : ℕ => (lbH0 k (lbPow L m) : ℝ) / (m : ℝ) ^ D) atTop
      (nhds ((topSelfIntersection k L D : ℝ) / D.factorial)) := by
  have ho : (fun m : ℕ => (m : ℝ) ^ ((D : ℤ) - 1)) =o[atTop] fun m : ℕ => (m : ℝ) ^ D := by
    refine (isLittleO_iff_tendsto' ?_).2 ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).congr' ?_)
    · filter_upwards [eventually_gt_atTop 0] with m hm h0
      exact absurd h0 (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have : (m : ℝ) ≠ 0 := by positivity
      rw [zpow_sub_one₀ this, zpow_natCast]
      field_simp
  have ht := ((h.isBigO hp hD hL).trans_isLittleO ho).tendsto_div_nhds_zero.add_const
    ((topSelfIntersection k L D : ℝ) / D.factorial)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring
end NefRiemannRoch
end GlobalTheory.Published
