-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_smul_sub_comp_mem_e40886bf27f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:25:48.145884+00:00
-- url     : https://prove2.me/submissions/23b2e80a-3fb1-4390-bce0-83a594fcf126

import Mathlib
import Definitions.hex_d6.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNear
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Definitions.hex_1e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenLocal
import Theorems.hex_e0.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_add_rest_2bf40cb84ba0
import Theorems.hex_82.hex_67.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_monomial_smul_mem_e128d162c2f6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {𝓜 : (K → ℤ) → Submodule S M}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
theorem _root_.solution (h𝓜 : KH.IsMGraded S ι 𝓜) {e G : K → ℤ} {m : M} (hm : m ∈ 𝓜 e)
    (b : MRingOver S ι) : b • m - comp (G - e) b • m ∈ ⨆ (g) (_ : g ≠ G), 𝓜 g := by
  rw [← sub_smul, ← eq_sub_of_add_eq' (comp_add_rest (G - e) b), Finset.sum_smul]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have hne : e + mdeg μ ≠ G := fun h => (Finset.mem_filter.mp hμ).2 (eq_sub_of_add_eq' h)
  exact Submodule.mem_iSup_of_mem (e + mdeg μ)
    (Submodule.mem_iSup_of_mem hne (monomial_smul_mem h𝓜 hm μ _))
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
