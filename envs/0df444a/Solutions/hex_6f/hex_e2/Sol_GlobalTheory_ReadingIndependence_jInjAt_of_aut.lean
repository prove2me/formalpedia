-- Prove2me | solution 1 for GlobalTheory.ReadingIndependence.jInjAt_of_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:42:08.619712+00:00
-- url     : https://prove2.me/submissions/7bc0d893-ae89-45a5-8b92-505023d13204

import Mathlib
import Definitions.hex_29.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_JInjRdOf
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
import Theorems.hex_71.hex_c0.Thm_GlobalTheory_ReadingIndependence_jInjAt_of_aeDom
import Theorems.hex_fd.hex_d7.Thm_Formalism_L2_Pj_aeDom_of
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ReadingIndependence
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
open ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Theta Formalism.BasicNotions.TH
namespace GlobalTheory.ReadingIndependence
theorem _root_.solution {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hd : Dom a n)
    (hA : AdelAut (T.V j T.σ₀) (T.dict j T.σ₀) (T.mu j T.σ₀))
    (hP : ∃ p : Measure (GA D (T.V j T.σ₀)) × Set (GA D (T.V j T.σ₀)), IsVolPair D (T.V j T.σ₀) p.1 p.2) :
    JInjAt h j hj a n hd := by
  obtain ⟨th, hr, -, hdU⟩ := h.dictU j hj T.σ₀ T.good_σ₀
  exact jInjAt_of_aeDom h j hj a n hd
    (aeDom_of hA (h.finVol j hj T.σ₀ T.good_σ₀) hP (h.muUnit j hj T.σ₀ T.good_σ₀) hdU)
end GlobalTheory.ReadingIndependence
