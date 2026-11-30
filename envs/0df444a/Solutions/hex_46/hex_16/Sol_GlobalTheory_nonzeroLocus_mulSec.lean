-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_mulSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:56:25.9488+00:00
-- url     : https://prove2.me/submissions/d2328f4e-c50d-411c-a383-b798b08a7feb

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X}
variable {K K' : Type} [Fintype K] [Fintype K']
namespace GlobalTheory
theorem _root_.solution (φ : K → (Y ⟶ X)) (ε : K → ℤ) (φ' : K' → (Y ⟶ X)) (ε' : K' → ℤ)
    (s : (LB.LinComb L φ ε).Sec) (s' : (LB.LinComb L φ' ε').Sec) :
    nonzeroLocus (DVR.mulSec L φ ε φ' ε' s s') = nonzeroLocus s ⊓ nonzeroLocus s' := by
  refine SetLike.ext fun y => ?_
  have key : ∀ j : K ⊕ K' → L.ι, y ∈ LB.wchart L (Sum.elim φ φ') j →
      (y ∈ nonzeroLocus (DVR.mulSec L φ ε φ' ε' s s') ↔ y ∈ nonzeroLocus s ⊓ nonzeroLocus s') := fun j hj => by
    have h₁ : y ∈ LB.wchart L φ (j ∘ Sum.inl) := Set.mem_iInter.2 fun k => Set.mem_iInter.1 hj (Sum.inl k)
    have h₂ : y ∈ LB.wchart L φ' (j ∘ Sum.inr) := Set.mem_iInter.2 fun k => Set.mem_iInter.1 hj (Sum.inr k)
    have e : gs (𝟙 Y) y (LB.wchart L (Sum.elim φ φ') j) ((DVR.mulSec L φ ε φ' ε' s s').f j) =
        gs (𝟙 Y) y (LB.wchart L φ (j ∘ Sum.inl)) (s.f (j ∘ Sum.inl)) *
          gs (𝟙 Y) y (LB.wchart L φ' (j ∘ Sum.inr)) (s'.f (j ∘ Sum.inr)) :=
      (gs_mul (𝟙 Y) y _ hj _ _).trans (congrArg₂ (· * ·) (gs_res _ y _ hj _) (gs_res _ y _ hj _))
    rw [mem_nonzeroLocus_iff_isUnit (DVR.mulSec L φ ε φ' ε' s s') hj, Opens.mem_inf,
      mem_nonzeroLocus_iff_isUnit s h₁, mem_nonzeroLocus_iff_isUnit s' h₂]
    exact (congrArg IsUnit e).to_iff.trans IsUnit.mul_iff
  constructor
  · intro hy
    obtain ⟨j, hj⟩ := exists_chart_of_mem_nonzeroLocus hy
    exact (key j hj).1 hy
  · intro hy
    obtain ⟨j₁, hj₁⟩ := exists_chart_of_mem_nonzeroLocus (Opens.mem_inf.1 hy).1
    obtain ⟨j₂, hj₂⟩ := exists_chart_of_mem_nonzeroLocus (Opens.mem_inf.1 hy).2
    refine (key (Sum.elim j₁ j₂) (Set.mem_iInter.2 fun k => ?_)).2 hy
    cases k with
    | inl k => exact Set.mem_iInter.1 hj₁ k
    | inr k => exact Set.mem_iInter.1 hj₂ k
end GlobalTheory
