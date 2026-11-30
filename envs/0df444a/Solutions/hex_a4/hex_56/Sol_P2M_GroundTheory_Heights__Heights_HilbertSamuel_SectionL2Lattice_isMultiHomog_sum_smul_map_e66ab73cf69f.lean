-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionL2Lattice_isMultiHomog_sum_smul_map_e66ab73cf69f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:29:14.623137+00:00
-- url     : https://prove2.me/submissions/ef214b37-3f29-45a0-b093-6c477fb1cbfe

import Mathlib
import Definitions.hex_27.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsBoundedAtOfIsBoundedH
import Definitions.hex_45.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRankBound
import Definitions.hex_b2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionSupBound
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_7e.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealFormsOnPoints
import Definitions.hex_7d.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntConst
import Definitions.hex_a3.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsMultiHomogSumSmulMap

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionL2Lattice
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionL2Lattice
theorem _root_.solution {r : ℕ} {e : K → ℕ} {g : Fin r → MRing ι} (hg : ∀ i, IsMultiHomog (g i) e)
    (c : Fin r → ℂ) : IsMultiHomog (∑ i, c i • map (Int.castRingHom ℂ) (g i)) e := by
  classical
  intro m hm k
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
  exact hg i m (MvPolynomial.support_map_subset _ _ (MvPolynomial.support_smul hi)) k
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionL2Lattice
