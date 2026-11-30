-- Prove2me | solution 1 for GlobalTheory.exists_nonzeroLocus_eq_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:43:14.931639+00:00
-- url     : https://prove2.me/submissions/f1229f92-c3e8-45c8-9a3f-af90964ad322

import Mathlib
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Theorems.hex_b1.hex_09.Thm_GlobalTheory_exists_sec_eq_pow_mul
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_d1.hex_13.Thm_GlobalTheory_LBGerm_mem_secOn_of_germ
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_7f.hex_76.Thm_GlobalTheory_mem_nonzeroLocus_iff_powFn
import Theorems.hex_c8.hex_af.Thm_GlobalTheory_nonzeroLocus_secCast
import Theorems.hex_50.hex_54.Thm_GlobalTheory_nonzeroLocus_secMul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
variable {X : Scheme.{0}}
variable {L : LB X} {m n : ℕ}
namespace GlobalTheory
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (s : (lbPow L n).Sec)
    (f : Γ(X, nonzeroLocus s)) :
    ∃ k, 1 ≤ k ∧ ∃ u : (lbPow L (n * k)).Sec, nonzeroLocus u = X.basicOpen f := by
  obtain ⟨N, hN⟩ := exists_sec_eq_pow_mul (m := 0) hL s (fun J => resG X inf_le_left f)
    (mem_secOn_of_germ (M := lbPow L 0) _ fun y J J' hs hJ hJ' => by
      rw [gm_lbPow_g 0 (𝟙 X) y J J' hJ hJ', pow_zero, Units.val_one, one_mul]
      exact (gs_res (𝟙 X) y inf_le_left ⟨hs, hJ⟩ f).trans (gs_res (𝟙 X) y inf_le_left ⟨hs, hJ'⟩ f).symm)
  obtain ⟨u, hu⟩ := hN N le_rfl
  refine ⟨N + 1, Nat.le_add_left _ _, secCast (by ring) (secMul u s), ?_⟩
  rw [nonzeroLocus_secCast, nonzeroLocus_secMul]
  have key : ∀ y ∈ nonzeroLocus s, y ∈ nonzeroLocus u ↔ y ∈ X.basicOpen f := fun y hs => by
    obtain ⟨J, hJ⟩ : ∃ J, y ∈ powChart L J := exists_chart_of_mem_nonzeroLocus hs
    have hy : y ∈ nonzeroLocus s ⊓ powChart L J := ⟨hs, hJ⟩
    have e := congrArg (gs (𝟙 X) y _) (hu J)
    rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_pow _ y _ hy, gs_res _ y _ hy, gs_res _ y _ hy] at e
    rw [mem_nonzeroLocus_iff_powFn u hJ, e, IsUnit.mul_iff, isUnit_gs_iff (𝟙 X) y _ hs f]
    exact and_iff_right (((mem_nonzeroLocus_iff_powFn s hJ).1 hs).pow N)
  exact le_antisymm (fun y hy => (key y hy.2).1 hy.1)
    (fun y hy => ⟨(key y (X.basicOpen_le f hy)).2 hy, X.basicOpen_le f hy⟩)
end GlobalTheory
