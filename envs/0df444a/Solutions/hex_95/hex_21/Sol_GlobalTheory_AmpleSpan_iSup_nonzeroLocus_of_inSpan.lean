-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.iSup_nonzeroLocus_of_inSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:53:26.970194+00:00
-- url     : https://prove2.me/submissions/778741cd-3bad-4d76-8972-d3cbf78012ff

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_32.hex_b0.Thm_P2M_GlobalTheory_AmpleSpan_gs_sum__9b55f2a6bb42
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_AmpleSpan_mem_nonzeroLocus_iff_gs
import Theorems.hex_50.hex_4f.Thm_GlobalTheory_AmpleSpan_exists_chart_of_mem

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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
namespace GlobalTheory.AmpleSpan
theorem _root_.solution {f : X ⟶ Y} {H : LB X} {ι κ : Type} [Fintype ι]
    {s : κ → LB.Sec H} (hcov : ⨆ j, nonzeroLocus (s j) = ⊤) {t : ι → LB.Sec H}
    (hst : ∀ j, InSpan f t (s j)) : ⨆ l, nonzeroLocus (t l) = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (show x ∈ ⨆ j, nonzeroLocus (s j) by rw [hcov]; trivial)
  obtain ⟨k, hk⟩ := exists_chart_of_mem _ hj
  obtain ⟨c, hc⟩ := hst j
  have u := (mem_nonzeroLocus_iff_gs (s j) (𝟙 X) x hk).1 hj
  rw [hc, gs_sum' (𝟙 X) x _ hk] at u
  obtain ⟨l, -, hl⟩ := IsLocalRing.exists_of_isUnit_sum u
  rw [gs_mul (𝟙 X) x _ hk] at hl
  exact Opens.mem_iSup.2
    ⟨l, (mem_nonzeroLocus_iff_gs (t l) (𝟙 X) x hk).2 (isUnit_of_mul_isUnit_right hl)⟩
end GlobalTheory.AmpleSpan
