-- Prove2me | solution 1 for GlobalTheory.CellDec.exists_isFundamentalDomain_NE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:23:34.503974+00:00
-- url     : https://prove2.me/submissions/2e4900c4-b25c-4dcf-962a-f90e77cfa2ae

import Mathlib
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_bf.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsFundamentalDomainRationalUpperUnitriangu
import Theorems.hex_4e.hex_ea.Thm_GlobalTheory_FundDomDiscrete_exists_isFundamentalDomain
import Theorems.hex_46.hex_59.Thm_GlobalTheory_MirTower_discrete_of_le_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host
open scoped ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.CellDec
namespace GlobalTheory.CellDec
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (μ : Measure (GA E a)),
    ∃ 𝓕₀ : Set (GA E a), IsFundamentalDomain (GlobalTheory.CellDec.NE E a) 𝓕₀ μ := by
  intro E _ _ a μ
  haveI : DiscreteTopology (GlobalTheory.CellDec.NE E a) :=
    GlobalTheory.MirTower.discrete_of_le_range (Subgroup.map_le_range _ _)
  exact GlobalTheory.FundDomDiscrete.exists_isFundamentalDomain _ μ
end GlobalTheory.CellDec
