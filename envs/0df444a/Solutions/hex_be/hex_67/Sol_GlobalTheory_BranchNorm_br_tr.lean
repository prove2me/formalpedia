-- Prove2me | solution 1 for GlobalTheory.BranchNorm.br_tr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:59:59.177345+00:00
-- url     : https://prove2.me/submissions/df054935-caa6-4e1c-b41e-cf67eea5066c

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_e8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBoundIffOrthBound
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Definitions.hex_96.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusion
import Definitions.hex_b8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLastRowMonomialReadsCoefficient
import Definitions.hex_1f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProduct
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_23.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColAddGenRenameCastSucc
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapNorm
import Theorems.hex_bd.hex_18.Thm_GlobalTheory_BrCompare_exists_block
import Theorems.hex_52.hex_cc.Thm_GlobalTheory_BranchFormula_brStd_rhoK
import Theorems.hex_1f.hex_6d.Thm_GlobalTheory_BranchNorm_br_xi
import Theorems.hex_28.hex_0f.Thm_GlobalTheory_BranchNorm_tr_hi
import Theorems.hex_bc.hex_54.Thm_GlobalTheory_BranchNorm_tr_rhoK
import Theorems.hex_48.hex_e5.Thm_GlobalTheory_OrbitSpan_VV_eq_span_orbit
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
open GlobalTheory GlobalTheory.BranchNorm
open GlobalTheory.BrCompare GlobalTheory.BranchFormula
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ}
  {lam : ι → DomWeight (n + 1)} {sg : ι → DomWeight n}
variable (hI : ∀ τ, Interlace rfl (lam τ) (sg τ)) (hS : ∀ τ, SameShift (lam τ) (sg τ))
include hI hS
theorem solution (y : VV K sg) : brStd rfl lam sg (tr K lam sg y) =
    ((∏ τ, ((cBr rfl (lam τ) (sg τ) : ℤ) : K)) * brConst rfl K lam sg) • y := by
  obtain ⟨y, hy⟩ := y
  have hy' := hy
  rw [GlobalTheory.OrbitSpan.VV_eq_span_orbit] at hy'
  induction hy' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    choose g' hg' using fun τ => exists_block (g τ) (one_ne_zero (α := K))
    change brStd rfl lam sg (tr K lam sg (rhoK sg g (hiV K sg))) = _ • rhoK sg g (hiV K sg)
    rw [tr_rhoK hI hS g g' hg', brStd_rhoK rfl hI hS g g' (fun _ => 1) hg', tr_hi hI hS, map_smul, br_xi]
    simp [smul_smul]
  | zero => change brStd rfl lam sg (tr K lam sg 0) = _ • 0; simp
  | add x z hx hz h1 h2 =>
    rw [← GlobalTheory.OrbitSpan.VV_eq_span_orbit] at hx hz
    change brStd rfl lam sg (tr K lam sg (⟨x, hx⟩ + ⟨z, hz⟩)) = _ • (⟨x, hx⟩ + ⟨z, hz⟩ : VV K sg)
    rw [map_add, map_add, h1, h2, smul_add]
  | smul a x hx h1 =>
    rw [← GlobalTheory.OrbitSpan.VV_eq_span_orbit] at hx
    change brStd rfl lam sg (tr K lam sg (a • ⟨x, hx⟩)) = _ • (a • ⟨x, hx⟩ : VV K sg)
    rw [map_smul, map_smul, h1, smul_comm]
