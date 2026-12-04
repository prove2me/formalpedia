-- Prove2me | solution 1 for GlobalTheory.UnitaryVol.measure_dom_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:03:13.47612+00:00
-- url     : https://prove2.me/submissions/10531681-8fb1-40ce-9325-055a2a955a81

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Theorems.hex_63.hex_68.Thm_GlobalTheory_UnitaryVol_isHermND_map
import Theorems.hex_29.hex_e9.Thm_GlobalTheory_UnitaryVol_measure_fundDom_lt_top
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal Pointwise
open MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.UnitaryVol
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnitaryVol
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W)
    (om' : Rep σ G.V' G.W), GlobalTheory.Published.SiegelSetUnitary → IsTriple B G X om om' → G.M'.μ G.M'.dom < ⊤ := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hP hT
  haveI := hT.geo.hM'.haar
  exact measure_fundDom_lt_top hP hT.base.cm
    (isHermND_map (GlobalTheory.SiegelSet.sigma_sigma hT.base.cm) hT.geo.hV') hT.geo.hM'.dom
end GlobalTheory.UnitaryVol
