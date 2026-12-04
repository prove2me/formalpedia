-- Prove2me | solution 1 for GlobalTheory.KerStd.UnitaryMat.norm_sigma_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:46:40.529967+00:00
-- url     : https://prove2.me/submissions/0bb9ea07-1a1a-4a1c-bc4b-f5636a79c9e0

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsKurFrobTauEmbPosPl
import Definitions.hex_71.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfValuationLeOne
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Definitions.hex_4c.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepTrace
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMatrixOfOrthonormalLocalBasisAllPlaces
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_d3.hex_22.Thm_GlobalTheory_PadicPlaceBound_norm_int_le_one
import Theorems.hex_42.hex_2a.Thm_GlobalTheory_PadicPlaceBound_norm_prime_padicComplex
import Theorems.hex_8f.hex_91.Thm_GlobalTheory_PadicPlaceBound_smallIdeal_isPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open Formalism.L2.KerInert.RepFrame (lamB lamBc LamONB)
open GlobalTheory.PadicPlaceBound (smallIdeal norm_int_le_one smallIdeal_isPrime norm_prime_padicComplex)
open scoped Pointwise
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.UnitaryMat
variable {D : D7} {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.KerStd.UnitaryMat
theorem _root_.solution {σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p} (hσ : UnrOK (MaximalUnramifiedExtension p) p σ) {a : MaximalUnramifiedExtension p} (ha : ‖(a : ℂ_[p])‖ < 1) :
    ‖((σ a : MaximalUnramifiedExtension p) : ℂ_[p])‖ < 1 := by
  obtain ⟨hp, -, -, -, h⟩ := hσ
  have h1 : ‖((σ a - a ^ p : MaximalUnramifiedExtension p) : ℂ_[p])‖ < 1 :=
    lt_of_le_of_lt (h a ha.le) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  have h3 : ‖((a ^ p : MaximalUnramifiedExtension p) : ℂ_[p])‖ < 1 := by
    push_cast
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ha hp.ne_zero
  have e : ((σ a : MaximalUnramifiedExtension p) : ℂ_[p]) = ((σ a - a ^ p : MaximalUnramifiedExtension p) : ℂ_[p]) + ((a ^ p : MaximalUnramifiedExtension p) : ℂ_[p]) := by
    push_cast
    ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h3)
end GlobalTheory.KerStd.UnitaryMat
