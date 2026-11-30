-- Prove2me | solution 1 for GlobalTheory.ThetaJetMean.herm_add_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:02:57.229408+00:00
-- url     : https://prove2.me/submissions/1d409286-51fa-4d0e-88af-ee8f9a3c7458

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeGaussianBoundStatement
import Definitions.hex_2e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValueHolomorphicEllipsoidStatement
import Definitions.hex_7d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeHermitianEllipsoidStatement
import Definitions.hex_c1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeFundamentalDomainHermitianStatement
import Definitions.hex_3e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicIntegralLeFundamentalDomainStatement
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicContinuousIntegrableDomainStatement
import Definitions.hex_a3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianNormTriangleInequalityStatement
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaJetMeanL2Bound
import Theorems.hex_a7.hex_6a.Thm_GlobalTheory_ThetaJetMean_herm_conj
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ThetaJetMean
namespace GlobalTheory.ThetaJetMean
theorem _root_.solution {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.PosDef) (z w : Fin g → ℂ) :
    (hermForm Hm (z + w) (z + w)).re =
      (hermForm Hm z z).re + 2 * (hermForm Hm w z).re + (hermForm Hm w w).re := by
  have h := herm_conj hH z w
  have e : hermForm Hm (z + w) (z + w) =
      hermForm Hm z z + hermForm Hm z w + hermForm Hm w z + hermForm Hm w w := by
    simp only [hermForm, star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]; ring
  rw [e, ← h, Complex.star_def]
  simp only [Complex.add_re, Complex.conj_re]; ring
end GlobalTheory.ThetaJetMean
