-- Prove2me | solution 1 for GlobalTheory.KerStd.UnitaryMat.subst_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:45:38.267619+00:00
-- url     : https://prove2.me/submissions/07327575-94ee-4447-8223-d94a6719d1ed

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
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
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
variable {K : Type} [Field K] {κ ν ι : Type} [Fintype κ] [Fintype ν] [Fintype ι]
namespace GlobalTheory.KerStd.UnitaryMat
theorem _root_.solution {a : ν → MvPowerSeries ι K} (hs : MvPowerSeries.HasSubst a) (w : ν → K) :
    MvPowerSeries.subst a (∑ j, MvPowerSeries.C (w j) * MvPowerSeries.X j : MvPowerSeries ν K) =
      ∑ j, MvPowerSeries.C (w j) * a j := by
  rw [← MvPowerSeries.coe_substAlgHom hs, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_C]
end GlobalTheory.KerStd.UnitaryMat
