-- Prove2me | solution 1 for GlobalTheory.BranchNorm.fock_xi_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:06:06.512057+00:00
-- url     : https://prove2.me/submissions/95acf21a-53c1-4686-99e9-ecfdda012475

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
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e7.hex_87.Thm_GlobalTheory_BrCoefFock_fockB_zmon_emb
import Theorems.hex_c8.hex_7a.Thm_GlobalTheory_BrCompare_exists_eq_incl_of_last_eq_zero
import Theorems.hex_92.hex_84.Thm_GlobalTheory_BrCompare_fockB_incl
import Theorems.hex_b0.hex_16.Thm_GlobalTheory_BrCompare_fock_xi
import Theorems.hex_bf.hex_d2.Thm_GlobalTheory_BrCompare_interlace_iff
import Theorems.hex_32.hex_c0.Thm_GlobalTheory_BrCompare_sameShift_iff
import Theorems.hex_61.hex_22.Thm_GlobalTheory_BrCompare_shifted_branching_list_character
import Theorems.hex_af.hex_eb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InterlacingEquivariance_interlace_iff
import Theorems.hex_bf.hex_8d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OnePlaceBranching_interlace_iff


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
open Formalism.GradedWeylDivisibility GlobalTheory.BrCompare
variable {K : Type} [Field K] {n : ℕ}
variable {lam : DomWeight (n + 1)} {sg : DomWeight n}
namespace GlobalTheory.BranchNorm
theorem _root_.solution [CharZero K] (hI : Interlace rfl lam sg) (hS : SameShift lam sg)
    {x : MvPolynomial (Fin (n + 1) × Fin (n + 1)) K} (hx : x ∈ nablaSq K (n + 1) lam) :
    fockB x (xiBr K rfl lam sg) * fockB (extremal K n sg) (extremal K n sg) =
      fockB (xiBr K rfl lam sg) (xiBr K rfl lam sg) *
        fockB (coefOne K n (fun s => (bBr rfl lam sg s).toNat) x) (extremal K n sg) := by
  obtain ⟨h1, -, -, h4, h5⟩ := shifted_branching_list_character n lam sg ((interlace_iff _ _).1 hI) ((sameShift_iff _ _).1 hS).1
  obtain ⟨x', hx', rfl⟩ := exists_eq_incl_of_last_eq_zero K n lam.natW natW_last x hx
  have h := fock_xi h1 x' hx'
  rw [(GlobalTheory.BrCoefFock.fockB_zmon_emb K n _).1] at h
  have hb : ((bfact fun s => lamN lam s - sg.natW s : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun s _ => Nat.factorial_ne_zero _)
  rw [h5, fockB_incl, fockB_incl, funext h4]
  refine mul_right_cancel₀ hb ?_
  unfold extremal
  linear_combination h
end GlobalTheory.BranchNorm
