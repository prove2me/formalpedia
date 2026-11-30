-- Prove2me | solution 1 for GlobalTheory.LogDR.exists_chart_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:10:34.477817+00:00
-- url     : https://prove2.me/submissions/bb3fb33f-c263-49e6-b977-624a9b5efbd6

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Theorems.hex_af.hex_cb.Thm_GlobalTheory_LogDR_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.LogKS
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LogDR
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}}
attribute [instance] Chart.ring Chart.alg Chart.grp
variable {t : SAB H X} {V : X.Opens}
namespace GlobalTheory.LogDR
theorem _root_.solution (t : SAB H X)
    (h : ReciprocityTheory.AnForm.R.FinalTheorems.Snc (Scheme.IdealSheafData.vanishingIdeal V.compl)) (x : X) :
    ∃ c : Chart t V, x ∈ c.U.1 := by
  obtain ⟨-, U, hx, n, f, J, -, hI⟩ := h x
  have e : U.1 ⊓ V = X.basicOpen (∏ i ∈ J, f i) := by
    ext y
    constructor
    · rintro ⟨hU, hV⟩
      by_contra hy
      have : y ∈ (Scheme.IdealSheafData.vanishingIdeal V.compl).support := by
        rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, hI, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
        exact hy
      rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
      exact this hV
    · intro hy
      have hU : y ∈ U.1 := X.basicOpen_le _ hy
      refine ⟨hU, by_contra fun hV ↦ ?_⟩
      have : y ∈ (Scheme.IdealSheafData.vanishingIdeal V.compl).support := by
        rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
        exact hV
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, hI, Scheme.zeroLocus_span,
        Scheme.zeroLocus_singleton] at this
      exact this hy
  obtain ⟨c, rfl⟩ := exists_chart t U (V := V) (e ▸ U.2.basicOpen _)
  exact ⟨c, hx⟩
end GlobalTheory.LogDR
