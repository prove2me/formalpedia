-- Prove2me | solution 1 for Formalism.MainNotions.LnkBr.primVal_unram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:07:24.615131+00:00
-- url     : https://prove2.me/submissions/0db69ff2-4a83-4901-a76f-54347a542433

import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c6.hex_df.Def_Lemmata_GeneralBFactLeftBisAlt_Imports
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Theorems.hex_65.hex_72.Thm_Formalism_MainNotions_LnkBr_inertia_unram
import Theorems.hex_39.hex_a7.Thm_Formalism_MainNotions_LnkBr_frob_unram
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_99.hex_94.Thm_Formalism_LFunctionChainParameters_LHost_primitive_value_ramified
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LnkBr
open Formalism.MainNotions.ZetaZeroFreeRegion
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Formalism.LFunctionChainParameters Finset
open scoped Pointwise ComplexConjugate
open Classical
variable (D : D7)
namespace Formalism.MainNotions.LnkBr
theorem _root_.solution (ψ : Chr D) {p : ℕ} (h : Unram D p) :
    characterSumData.primVal (AD D) (aOf D ψ) p = ((ψ (frob D p) : ℂˣ) : ℂ) := by
  have h1 := ((LHost.primitive_value_ramified _ D.host.q D.host.d
    (Formalism.MainNotions.recOf D.host.toHostRaw) (aOf D ψ) p 1 h.1 le_rfl).1 (by
      intro x hx
      have hx' : x ∈ (AD D).inertia p := hx
      rw [inertia_unram D h, AddSubgroup.mem_bot] at hx'
      rw [hx', AddChar.map_zero_eq_one]))
  rw [pow_one, pow_one] at h1
  have h2 : characterSumData.primVal (AD D) (aOf D ψ) p = aOf D ψ ((AD D).frob p) := h1
  rw [h2, ← frob_unram D h, aOf_apply, Equiv.symm_apply_apply]
end Formalism.MainNotions.LnkBr
