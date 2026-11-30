-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.exists_anLogRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:11.03605+00:00
-- url     : https://prove2.me/submissions/85b9865b-4d08-42ab-9fec-54864b2d9d08

import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Theorems.hex_3b.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_span_X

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
open MvPolynomial ReciprocityTheory.AnForm.M
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution (hE : ResExistsStatement) {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ} (hP : IsArithVar P (e + 1)) :
    ∃ J : Ideal (MRing ι), Nonempty (AnLogRes P J e) := by
  obtain ⟨⟨k⟩, ⟨-, -, hrel⟩, -, -⟩ := id hP
  obtain ⟨i, hi⟩ := hrel k
  obtain ⟨J', -, -, -, hR⟩ := hE K ι P (Ideal.span {(X ⟨k, i⟩ : MRing ι)}) e hP
    (isMultiHomogIdeal_span_X _) (fun h => hi (h (Ideal.mem_span_singleton_self _)))
  exact ⟨J', hR⟩
end ReciprocityTheory.ChartRestriction.G.Geo
