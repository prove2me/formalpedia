-- Prove2me | solution 1 for Formalism.L2.Ker.lc_member_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:16:06.257641+00:00
-- url     : https://prove2.me/submissions/ce9e4d6a-05e2-4dc1-8c64-da6b84ea312e

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_38.hex_15.Thm_Formalism_L2_Ker_lc_brTen_le
import Theorems.hex_b9.hex_04.Thm_Formalism_L2_Ker_lc_frame
import Theorems.hex_b0.hex_41.Thm_Formalism_L2_Ker_lc_nfAll_smul
import Theorems.hex_94.hex_26.Thm_Formalism_L2_Ker_lc_blk_sqAct_mem
import Theorems.hex_98.hex_e7.Thm_Formalism_L2_Ker_lc_sqrt_norm
import Theorems.hex_52.hex_72.Thm_Formalism_L2_Ker_lc_nfAll_lam
import Theorems.hex_5c.hex_08.Thm_Formalism_L2_Ker_lc_nfAll_sg
import Theorems.hex_0a.hex_75.Thm_Formalism_L2_Ker_lc_cspan_lam
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_db.hex_0e.Thm_Formalism_L2_Ker_interlace_iff
import Theorems.hex_9d.hex_7f.Thm_Formalism_L2_Ker_sameShiftTr
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_08.hex_ce.Thm_Formalism_MainNotions_product_first_zeroth_parts_interlaceTr
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word}
namespace Formalism.L2.Ker
theorem _root_.solution (hI : (D.fm u).SgInterlace) (g : D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ)
    (p : MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ) (hp : p ∈ CSpan ((D.fm u).lam D.R.m)) :
    (nfAll (D.fm u).sg (blk (fun τ => sqAct ℂ _ (sgTr D u τ) (g τ)) (brTen D u p))
      (blk (fun τ => sqAct ℂ _ (sgTr D u τ) (g τ)) (brTen D u p))).re ≤
      lowerNormConst D u * (nfAll ((D.fm u).lam D.R.m) (blk (fun τ => sqAct ℂ _ (lamTr D u τ) (gFull D u (g τ))) p)
        (blk (fun τ => sqAct ℂ _ (lamTr D u τ) (gFull D u (g τ))) p)).re := by
  classical
  have hI' : ∀ τ, Br.Interlace (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) :=
    fun τ => (interlace_iff _ _ (Nm_succ D.R)).1 (interlaceTr D u hI τ)
  have hS : ∀ τ, SameShift (lamTr D u τ) (sgTr D u τ) := fun τ => sameShiftTr D u τ (interlaceTr D u hI τ)
  have hT : (0 : ℝ) < ((D.mem u).A.T : ℝ) := by exact_mod_cast (D.mem u).A.T_prime.pos
  rw [lc_nfAll_sg, lc_nfAll_lam]
  unfold brTen
  rw [lc_frame (Nm_succ D.R).symm (lamTr D u) (sgTr D u) hI' hS g (sqrtT D u) p, lc_nfAll_smul]
  set q := blk (fun τ => sqAct ℂ _ (lamTr D u τ) (Formalism.MainNotions.PrimeDegreeVariant.embGL ℂ _ _ (Nm_succ D.R).symm.symm (g τ) *
    Formalism.MainNotions.PrimeDegreeVariant.lastGL ℂ _ (sqrtT D u))) p with hq
  have hqm : q ∈ CSpan (lamTr D u) := lc_blk_sqAct_mem _ _ p (lc_cspan_lam (D := D) (u := u) ▸ hp)
  have hc : (∏ τ, (((sqrtT D u ^ Formalism.MainNotions.PrimeDegreeVariant.degZ (lamTr D u τ) (sgTr D u τ) : ℂˣ) : ℂ))⁻¹) *
      star (∏ τ, (((sqrtT D u ^ Formalism.MainNotions.PrimeDegreeVariant.degZ (lamTr D u τ) (sgTr D u τ) : ℂˣ) : ℂ))⁻¹) =
      ((∏ τ, ((D.mem u).A.T : ℝ) ^ (-(Formalism.MainNotions.PrimeDegreeVariant.degZ (lamTr D u τ) (sgTr D u τ))) : ℝ) : ℂ) := by
    rw [star_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun τ _ => lc_sqrt_norm _ hT _
  rw [hc, Complex.re_ofReal_mul]
  have key := lc_brTen_le (Nm_succ D.R).symm (lamTr D u) (sgTr D u) hI' hS q hqm
  have hTp : 0 ≤ ∏ τ, ((D.mem u).A.T : ℝ) ^ (-(Formalism.MainNotions.PrimeDegreeVariant.degZ (lamTr D u τ) (sgTr D u τ))) :=
    Finset.prod_nonneg fun τ _ => zpow_nonneg hT.le _
  unfold lowerNormConst
  rw [Finset.prod_mul_distrib, mul_assoc]
  exact mul_le_mul_of_nonneg_left key hTp
end Formalism.L2.Ker
