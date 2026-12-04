-- Prove2me | solution 1 for GlobalTheory.BranchNorm.adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:45:56.395567+00:00
-- url     : https://prove2.me/submissions/679d9406-d5db-4589-92fd-5888a816e636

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
import Theorems.hex_c6.hex_98.Thm_GlobalTheory_BranchNorm_pair_tr
import Theorems.hex_8d.hex_93.Thm_GlobalTheory_BranchNorm_pairK_eq
import Theorems.hex_ad.hex_c7.Thm_GlobalTheory_BranchNorm_tr_cV
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_52.hex_cc.Thm_GlobalTheory_BranchFormula_brStd_rhoK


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
open GlobalTheory.BrCompare GlobalTheory.BranchFormula GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms
variable {K : Type} [Field K] [StarRing K] {ι : Type} [Fintype ι]
variable [CharZero K] {n : ℕ} {lam : ι → DomWeight (n + 1)} {sg : ι → DomWeight n}
namespace GlobalTheory.BranchNorm
theorem _root_.solution (hI : ∀ τ, Interlace rfl (lam τ) (sg τ)) (hS : ∀ τ, SameShift (lam τ) (sg τ))
    (G' : ι → GL (Fin n) K) (G : ι → GL (Fin (n + 1)) K) (g t : ι → K) (hg : ∀ τ, g τ ≠ 0)
    (h : ∀ τ, IsBlock rfl (G τ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (G' τ : Matrix (Fin n) (Fin n) K) (g τ))
    (y : VV K sg) (x : VV K lam) :
    pairK lam (fun τ => (G τ : Matrix (Fin (n + 1)) (Fin (n + 1)) K))
        ((star (∏ τ, (t τ * g τ) ^ (-nBr (lam τ) (sg τ))) • tr K lam sg) y) x =
      pairK sg (fun τ => (G' τ : Matrix (Fin n) (Fin n) K)) y (brAt rfl lam sg t x) := by
  rw [LinearMap.smul_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, star_star, brAt,
    LinearMap.smul_apply, map_smul, pairK_eq, pairK_eq, tr_cV, pair_tr, brStd_rhoK rfl hI hS G' G g h, map_smul,
    smul_smul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [mul_zpow, mul_assoc, ← zpow_add₀ (hg τ), neg_add_cancel, zpow_zero, mul_one]
end GlobalTheory.BranchNorm
