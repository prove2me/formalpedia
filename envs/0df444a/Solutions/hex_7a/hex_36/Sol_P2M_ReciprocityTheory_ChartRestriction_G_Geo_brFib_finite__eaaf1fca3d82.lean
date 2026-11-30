-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_Geo_brFib_finite__eaaf1fca3d82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:41.807789+00:00
-- url     : https://prove2.me/submissions/f8e67970-d4c7-4a13-b829-da140ad97a1b

import Definitions.hex_a4.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeE
import Definitions.hex_16.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeK
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_0e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeL
import Theorems.hex_60.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brW_injOn
import Theorems.hex_f5.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brW_mem_fibre
import Theorems.hex_61.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_fibreFinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M Topology Filter Set
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ} (R : AnLogRes P J e)
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (hP : IsArithVar P (e + 1)) (hΨ : IsGoodProj P Ψ) (y : Fin e → ℂ) :
    (brQ R Ψ ⁻¹' {y} ∩ {x | R.lift x x ∉ mcPts J ∧ Ψ (segre (R.lift x x)) 0 ≠ 0}).Finite := by
  have hK : Nonempty K := hP.1
  have hPh : IsMultiHomogIdeal P := hP.2.1.2.1

  refine Set.Finite.of_finite_image (f := brW R Ψ) ?_ ((brW_injOn R Ψ).mono Set.inter_subset_right)
  refine (fibreFinite K ι P e Ψ hP hΨ y).subset ?_
  rintro _ ⟨x, ⟨hxy, hx⟩, rfl⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hxy
  have h := brW_mem_fibre R Ψ hK hPh hx.2
  rwa [hxy] at h
end ReciprocityTheory.ChartRestriction.G.Geo
