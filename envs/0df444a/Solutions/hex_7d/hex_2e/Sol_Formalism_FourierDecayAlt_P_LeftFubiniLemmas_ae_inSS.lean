-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.ae_inSS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:14:22.614308+00:00
-- url     : https://prove2.me/submissions/2afef3db-ebda-4be5-93ac-b50cbe33b361

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_36.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpNormPiLe
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_82.hex_cb.Thm_Formalism_FourierDecayAlt_P_B5_haar_ae
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_de.hex_9e.Thm_Formalism_FourierDecayAlt_P_B6_haar_ae
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_84.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr5_w2
import Theorems.hex_03.hex_0b.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_haar_ae
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution (Bs : B.RealPlaceData k ρ Wp Wq) : ∀ᵐ P ∂Bs.μSS, Bs.inSS P := by
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bs.haarW
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bs.haarN
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bs.haarW'
  have w1 := Formalism.FourierDecayAlt.P.B5.haar_ae Bs.haarW
  have w2 := Formalism.FourierDecayAlt.P.B5.haar_ae Bs.haarN
  have w3 := Formalism.FourierDecayAlt.P.B5.haar_ae Bs.haarW'
  unfold B.RealPlaceData.μSS
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae w1),
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae w2),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae w3),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae w2)] with P a b c e
  exact ⟨a, b, c, e⟩
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
