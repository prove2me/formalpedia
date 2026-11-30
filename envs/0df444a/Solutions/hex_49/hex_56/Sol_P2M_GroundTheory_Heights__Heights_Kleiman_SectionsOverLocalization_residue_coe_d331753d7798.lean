-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_residue_coe_d331753d7798
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:47.830647+00:00
-- url     : https://prove2.me/submissions/e81e637c-cd0e-4930-9b7b-861405bd9cd5

import Mathlib
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7f.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointDegreePos
import Definitions.hex_cf.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MIdealOverOneBlockEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver chartRingOver)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {F : Type} [Field F] {K : Type} {ι : K → Type} {Ω : Type} [Field Ω] [Algebra F Ω]
    {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} {p : Ideal (chartRingOver F y c)} [p.IsPrime] (a : chartRingOver F y c) :
    IndefiniteRowSideFullHecke.Kleiman2.residue F y c p (a : Ω) =
      algebraMap (chartRingOver F y c ⧸ p) (IndefiniteRowSideFullHecke.Kleiman2.ResField F y c p) (Ideal.Quotient.mk p a) := by
  unfold IndefiniteRowSideFullHecke.Kleiman2.residue
  rw [dif_pos a.2]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
