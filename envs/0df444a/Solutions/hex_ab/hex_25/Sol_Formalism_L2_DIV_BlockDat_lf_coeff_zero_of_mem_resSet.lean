-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.lf_coeff_zero_of_mem_resSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:13:20.23456+00:00
-- url     : https://prove2.me/submissions/23b68308-0bc7-4966-ab9e-006e65888b83

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_7f.hex_07.Thm_Formalism_L2_DIV_heckePoly_eval_zero
import Theorems.hex_bb.hex_99.Thm_Formalism_L2_DIV_BlockDat_lf_blockProd_eval_zero
import Theorems.hex_e1.hex_f4.Thm_Formalism_L2_DIV_BlockDat_lf_exists_occurs_of_mem_resSet
import Theorems.hex_fb.hex_30.Thm_Formalism_L2_Col_Occurs_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open CyclotomicLifting
open CyclotomicLifting
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0)
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution (h0 : ∀ P, B.op (P, 0) = 1) {X : Finset (G → K)} {Sg : Pl0 → K[X]}
    (h : Sg ∈ B.resSet X) (P0 : Pl0) : (Sg P0).coeff 0 = 1 := by
  by_cases hP : P0 ∈ Set.range B.pl
  swap
  · rw [h.1 P0 hP, coeff_one_zero]
  obtain ⟨P, rfl⟩ := hP
  obtain ⟨x, hres, hocc⟩ := B.lf_exists_occurs_of_mem_resSet h
  have h1 : x (P, 0) = 1 := hocc.eq_one (h0 P)
  have h2 := congrArg (Polynomial.eval 0) (hres P)
  rw [heckePoly_eval_zero _ _ _ _ h1, eval_mul, B.lf_blockProd_eval_zero, mul_one] at h2
  rw [coeff_zero_eq_eval_zero]
  exact h2.symm
end Formalism.L2.DIV.BlockDat
