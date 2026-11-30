-- Prove2me | solution 1 for GlobalTheory.EpsInduction.normV_zpow_deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:27:25.63133+00:00
-- url     : https://prove2.me/submissions/bf554a4a-0617-45f9-ac93-90cda4dae845

import Mathlib
import Definitions.hex_e4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEmbeddingsTowerCompatibleStatement
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_47.hex_7d.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsGal
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_71.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulLeftInvariantVolGL
import Definitions.hex_3d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormVZpowDegEq
import Theorems.hex_12.hex_93.Thm_GlobalTheory_EpsInduction_pow_mul_pow_eq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_bc.hex_4f.Thm_GlobalTheory_CompletionNorm_one_lt_normV
import Theorems.hex_06.hex_33.Thm_GlobalTheory_LocGL_IsLSeg_deg_eq
import Theorems.hex_b1.hex_0f.Thm_GlobalTheory_LocGL_IsZSeg_deg_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
theorem _root_.solution {σ : Weil h} {σ' : Weil h'} (hσ : ∀ z : Ω, (σ : G K Ω) z = (σ' : G L Ω) z) :
    ((normV v : ℕ) : ℝ) ^ deg σ = ((normV v' : ℕ) : ℝ) ^ deg σ' := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨a, b, H⟩ := σ.2
  obtain ⟨c, e, H'⟩ := σ'.2
  have hq : 0 < normV v := zero_lt_one.trans (one_lt_normV v)
  have hq' : 0 < normV v' := zero_lt_one.trans (one_lt_normV v')
  have key := pow_mul_pow_eq hq hq' hσ H H'
  have hr : (0 : ℝ) < (normV v : ℕ) := by exact_mod_cast hq
  have hr' : (0 : ℝ) < (normV v' : ℕ) := by exact_mod_cast hq'
  rw [deg_eq H, deg_eq H', zpow_sub₀ hr.ne', zpow_sub₀ hr'.ne', div_eq_div_iff (by positivity) (by positivity),
    zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
  exact_mod_cast key
end GlobalTheory.EpsInduction
