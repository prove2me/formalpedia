-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Data.MulStable.mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:49.499784+00:00
-- url     : https://prove2.me/submissions/bb0029f6-4bce-404b-9b90-2fabb2b0b389

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_a0.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentPullChart
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Theorems.hex_a5.hex_8a.Thm_GlobalTheory_Adelic_projTuple_spans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open scoped ENNReal
open GlobalTheory GlobalTheory.HilbertSamuel
open GlobalTheory.Adelic
open GlobalTheory.HilbertSamuel.Data
variable {F : Type} [Field F] [NumberField F] (X : Data F)
variable {X}
namespace GlobalTheory.HilbertSamuel.Data
namespace MulStable
theorem _root_.solution (h : X.MulStable) {j : ℕ} (hj : j < X.T) (u : Fin X.N → F) (f : X.V j) :
    X.mulW j u f ∈ X.V (j + 1) := by
  have : ((X.mulW j).compl₂ (X.V j).subtype).compr₂ (X.V (j + 1)).mkQ = 0 :=
    LinearMap.ext_on X.geom.alg.spans fun w hw => LinearMap.ext_on (X.full j).span fun f hf => by
      obtain ⟨g, -, e⟩ := h j hj w (Submodule.subset_span hw) f hf
      exact (Submodule.Quotient.mk_eq_zero _).2 (e ▸ g.2 :)
  exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun₂ this u f)
end MulStable
end GlobalTheory.HilbertSamuel.Data
