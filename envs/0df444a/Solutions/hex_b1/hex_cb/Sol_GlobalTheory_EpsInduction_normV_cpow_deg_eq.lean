-- Prove2me | solution 1 for GlobalTheory.EpsInduction.normV_cpow_deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:54.047035+00:00
-- url     : https://prove2.me/submissions/e4f38ec1-3a72-4f73-b430-024a9c57ecf8

import Mathlib
import Definitions.hex_e4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEmbeddingsTowerCompatibleStatement
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_47.hex_7d.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsGal
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_71.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulLeftInvariantVolGL
import Definitions.hex_3d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormVZpowDegEq
import Theorems.hex_86.hex_1b.Thm_GlobalTheory_EpsInduction_normV_zpow_deg_eq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.EpsInduction
variable {K L Ω : Type} [Field Ω] [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] [Field L] [NumberField L]
  [Algebra L Ω] [IsAlgClosure L Ω] {A : ValuationSubring Ω}
  {v : HeightOneSpectrum (𝓞 K)} {v' : HeightOneSpectrum (𝓞 L)} {h : IsPlaceOver A v} {h' : IsPlaceOver A v'}
namespace GlobalTheory.EpsInduction
theorem _root_.solution (s : ℝ) {σ : Weil h} {σ' : Weil h'} (hσ : ∀ z : Ω, (σ : G K Ω) z = (σ' : G L Ω) z) :
    (((normV v : ℕ) : ℂ) ^ (s : ℂ)) ^ deg σ = (((normV v' : ℕ) : ℂ) ^ (s : ℂ)) ^ deg σ' := by
  have key : ∀ (q : ℕ) (k : ℤ), ((q : ℂ) ^ (s : ℂ)) ^ k = ((((q : ℝ) ^ k) ^ s : ℝ) : ℂ) := fun q k => by
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    rw [← Real.rpow_intCast, ← Real.rpow_mul hq, mul_comm, Real.rpow_mul hq, Real.rpow_intCast, Complex.ofReal_zpow,
      Complex.ofReal_cpow hq, Complex.ofReal_natCast]
  rw [key, key, normV_zpow_deg_eq hσ]
end GlobalTheory.EpsInduction
