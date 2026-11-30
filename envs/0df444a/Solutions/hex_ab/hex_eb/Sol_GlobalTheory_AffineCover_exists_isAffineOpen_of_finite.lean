-- Prove2me | solution 1 for GlobalTheory.AffineCover.exists_isAffineOpen_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:13:13.950995+00:00
-- url     : https://prove2.me/submissions/2f1d2eac-8e84-4cfc-ba0b-25b1c9c4a3de

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Theorems.hex_9b.hex_b0.Thm_GlobalTheory_AffineCover_gs_sum_mul
import Theorems.hex_66.hex_1c.Thm_GlobalTheory_AffineCover_exists_sec_sum
import Theorems.hex_f0.hex_b8.Thm_GlobalTheory_AffineCover_isAffineOpen_nonzeroLocus_sum
import Theorems.hex_4a.hex_04.Thm_GlobalTheory_AffineCover_exists_isUnit_sum
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AffineCover
variable {Y : Scheme.{0}} {M : LB Y}
namespace GlobalTheory.AffineCover
theorem _root_.solution {K : Type} [Field K] [Infinite K] (φ : K →+* Γ(Y, ⊤)) (hM : M.IsLB)
    {I : Type} [Fintype I] (s : I → M.Sec) (hc : ⨆ i, nonzeroLocus (s i) = ⊤)
    (hs : ∀ i, IsAffineOpen (nonzeroLocus (s i))) (F : Set Y) (hF : F.Finite) :
    ∃ D : Y.Opens, IsAffineOpen D ∧ ∀ y ∈ F, y ∈ D := by
  have := hF.to_subtype
  choose k hk using fun y : F => exists_chart hM y.1
  obtain ⟨c, h⟩ := exists_isUnit_sum (K := K) (fun y : F => Y.presheaf.stalk y.1)
    (fun y => ((Y.presheaf.germ ⊤ y.1 trivial).hom).comp φ) (fun y i => gs (𝟙 Y) y.1 _ ((s i).f (k y)))
    fun y => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hc.ge (show y.1 ∈ (⊤ : Y.Opens) from trivial))
      exact ⟨i, (mem_nonzeroLocus_iff_isUnit _ (hk y)).1 hi⟩
  obtain ⟨t, ht⟩ := exists_sec_sum (fun i => φ (c i)) s
  refine ⟨_, isAffineOpen_nonzeroLocus_sum hM _ s hs t ht, fun y hy => ?_⟩
  rw [mem_nonzeroLocus_iff_isUnit t (hk ⟨y, hy⟩), ht, gs_sum_mul _ _ y (hk ⟨y, hy⟩)]
  convert h ⟨y, hy⟩ using 3 with i
  exact gs_eq (𝟙 Y) y ⊤ trivial _
end GlobalTheory.AffineCover
