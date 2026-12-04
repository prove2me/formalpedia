-- Prove2me | solution 1 for GlobalTheory.GermValuation.val_eq_of_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:33:06.544482+00:00
-- url     : https://prove2.me/submissions/c0f3aaca-e65f-49d3-9d4b-15d084b2213f

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_75.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralExpansionsOfValuationGe
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ValSerGermFnVal
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroOfSectionValue
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroLinearCombinationIntegralSections
import Theorems.hex_1c.hex_ea.Thm_GlobalTheory_ExpansionValueZero_le_val_of_mem_pow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermValuation
namespace GlobalTheory.GermValuation
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ)
    {F : Type} [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)} (hv : ValOver ϖ F v)
    {X : Type} {l : ℕ} (c : Fin l → F) (x : Fin l → V) (a : Fin l → X → V)
    (h : ∀ i (e : ℕ), ∃ S : Finset X, ∀ T : Finset X, S ⊆ T → x i - ∑ α ∈ T, a i α ∈ maximalIdeal V ^ (e + 1))
    (χ : X) (r r' : ℚ) (hr : r < r') (hχ : v (∑ i, c i * TWO.algVF (V := V) (F := F) (a i χ)) = (r : ℚ))
    (ho : ∀ β, β ≠ χ → ((r' : ℚ) : WithTop ℚ) ≤ v (∑ i, c i * TWO.algVF (V := V) (F := F) (a i β))) :
    v (∑ i, c i * TWO.algVF (V := V) (F := F) (x i)) = (r : ℚ) := by
  classical
  have hb : ∀ i, ∃ n : ℕ, ((r : ℚ) : WithTop ℚ) < v (c i) + (((n : ℕ) : ℚ) : WithTop ℚ) := fun i => by
    induction v (c i) using WithTop.recTopCoe with
    | top => exact ⟨0, by simp⟩
    | coe t =>
      obtain ⟨n, hn⟩ := exists_nat_gt (r - t)
      exact ⟨n, by rw [← WithTop.coe_add, WithTop.coe_lt_coe]; linarith⟩
  choose n hn using hb
  choose S hS using fun i => h i (n i)
  let T : Finset X := insert χ (Finset.univ.biUnion S)
  have hT : ∀ i, S i ⊆ T := fun i =>
    (Finset.subset_biUnion_of_mem S (Finset.mem_univ i)).trans (Finset.subset_insert _ _)
  have e : ∑ i, c i * TWO.algVF (V := V) (F := F) (x i) = ∑ i, c i * TWO.algVF (V := V) (F := F) (a i χ) +
      (∑ β ∈ T.erase χ, ∑ i, c i * TWO.algVF (V := V) (F := F) (a i β) +
        ∑ i, c i * TWO.algVF (V := V) (F := F) (x i - ∑ α ∈ T, a i α)) := by
    rw [← _root_.add_assoc, Finset.add_sum_erase T (fun β => ∑ i, c i * TWO.algVF (V := V) (F := F) (a i β))
      (Finset.mem_insert_self _ _), Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, ← map_sum, map_sub]
    ring
  rw [e, AddValuation.map_add_eq_of_lt_left, hχ]
  rw [hχ]
  refine v.map_lt_add (v.map_lt_sum WithTop.coe_ne_top fun β hβ => ?_) (v.map_lt_sum WithTop.coe_ne_top fun i _ => ?_)
  · exact (WithTop.coe_lt_coe.2 hr).trans_le (ho β (Finset.ne_of_mem_erase hβ))
  · rw [AddValuation.map_mul]
    refine (hn i).trans_le (add_le_add le_rfl ?_)
    exact ExpansionValueZero.le_val_of_mem_pow hϖ hv (n i) (Ideal.pow_le_pow_right (Nat.le_succ _) (hS i T (hT i)))
end GlobalTheory.GermValuation
