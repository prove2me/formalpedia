-- Prove2me | solution 1 for Formalism.L2.Ker.lowerTie_rigid_br
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:26:56.97994+00:00
-- url     : https://prove2.me/submissions/7720d1b2-f8a6-45d6-9ad3-89dddf1b3b78

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_b7.hex_d5.Thm_Formalism_L2_Ker_cBr_ne_zero
import Theorems.hex_9d.hex_7f.Thm_Formalism_L2_Ker_sameShiftTr
import Theorems.hex_e4.hex_90.Thm_Formalism_L2_Ker_lowerTie_beOn
import Theorems.hex_db.hex_0e.Thm_Formalism_L2_Ker_interlace_iff
import Theorems.hex_df.hex_b8.Thm_Formalism_L2_Ker_nm_kapR_pos
import Theorems.hex_a4.hex_30.Thm_Formalism_L2_Ker_lowerTie_beOnVal
import Theorems.hex_22.hex_29.Thm_Formalism_L2_Ker_ta_opNorm_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word}
  {coM : D.what₂.places.Pl → (D.fm u).clsP → (((D.mem u).C.Y D.R.m → ℂ) →ₗ[ℂ]
    MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ)}
  {gP : D.what₂.places.Pl → (D.fm u).clsP → D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ}
namespace Formalism.L2.Ker
theorem _root_.solution (h : LowerTie D u) (P' : Pend D u) (a : D.what₂.Tau → ℂ)
    (hb : ∀ τ, P'.br τ = a τ • brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ)) (τ : D.what₂.Tau) : ‖a τ‖ = 1 := by
  have hI := interlaceTr D u P'.interlace τ
  have hI' := (interlace_iff _ _ (Nm_succ D.R)).1 hI
  have hS := sameShiftTr D u τ hI
  have hb0 : (D.fm u).beOn τ ≠ 0 := by
    rw [lowerTie_beOnVal h τ]
    unfold beOnVal
    refine mul_ne_zero (abs_ne_zero.2 ?_) (Real.sqrt_pos.2 (nm_kapR_pos _ _ _ hI' hS)).ne'
    exact_mod_cast cBr_ne_zero _ _ _ hI'
  have h1 := lowerTie_beOn h τ
  have h2 := P'.beOn_eq τ
  rw [hb τ, ta_opNorm_smul, ← h1] at h2
  have h3 : (‖a τ‖ - 1) * (D.fm u).beOn τ = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h | h
  · linarith
  · exact absurd h hb0
end Formalism.L2.Ker
