-- Prove2me | solution 1 for RootFieldNumerics.RF.Num.logIdeal_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:18.145394+00:00
-- url     : https://prove2.me/submissions/b0e97960-f3f7-41c5-94af-e42180a17391

import Definitions.hex_02.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_FibSandwich
import Definitions.hex_0d.hex_13.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NearRecordOfValue
import Definitions.hex_b6.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_NormEqOneOfValuationEqOne
import Definitions.hex_ff.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsExtDegreeAdelicStatement
import Definitions.hex_3f.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_DifferentIdealLogSumRootDiscriminantStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
import Definitions.hex_a5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumEmbeddingsBaseChangeStatement
import Definitions.hex_dd.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SqrtDiscriminantBoundsCmFieldStatement
import Definitions.hex_dd.hex_f1.Def_Development_WeilBound_CoreStatements_FlagImmersions_LogIdealNonpos
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2c.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Flat_valuation_placeOf_le_one_iff
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_6e.hex_f3.Thm_GlobalTheory_T_padic_logIdeal_max_element
import Theorems.hex_89.hex_bb.Thm_PositivityTheory_Xgf_padic_logIdeal_max_element
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open RootFieldNumerics RootFieldNumerics.RF
open RootFieldNumerics.RF.Num
namespace RootFieldNumerics.RF.Num
theorem _root_.solution {E : Type} [Field E] [NumberField E] (ℓ : Nat.Primes) (j : E →+* ℂ_[ℓ]) :
    logIdeal (j.comp (algebraMap (𝓞 E) E)) (differentIdeal ℤ (𝓞 E)) ≤ 0 := by
  obtain ⟨a, -, -, -, e⟩ := GlobalTheory.T.padic_logIdeal_max_element E ℓ (j.comp (algebraMap (𝓞 E) E)) (differentIdeal ℤ (𝓞 E))
    (j.injective.comp RingOfIntegers.coe_injective) differentIdeal_ne_bot
  rw [e]
  refine Real.log_nonpos (norm_nonneg _) ?_
  exact (valuation_placeOf_le_one_iff j (a : E)).1 ((placeOf j).valuation_le_one a)
end RootFieldNumerics.RF.Num
