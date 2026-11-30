-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_coeff_mul_pow_mem_2b5e66dd02c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:07.381136+00:00
-- url     : https://prove2.me/submissions/b2d4fb68-4903-4eeb-9e03-eb249fcfda00

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Theorems.hex_53.hex_56.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_coeff_mem_of_eval_mem_5485e93303ca
import Theorems.hex_ae.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_norm_mem_adjoin_94bba9ac1b81
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] (S : Set Ω) (P : IntermediateField ℚ Ω)
    [FiniteDimensional P Ω] (hP : P = IntermediateField.adjoin ℚ S) [IsIntegrallyClosed (Algebra.adjoin ℚ S)]
    (u : Ω) (s : P) (hs : s ≠ 0) (hint : IsIntegral (Algebra.adjoin ℚ S) ((s : Ω) * u)) (i : ℕ) :
    (((LinearMap.charpoly (Algebra.lmul P Ω u)).coeff i * s ^ (Module.finrank P Ω - i) : P) : Ω) ∈
      Algebra.adjoin ℚ S := by
  set f := LinearMap.charpoly (Algebra.lmul P Ω u) with hf
  have hdeg : f.natDegree = Module.finrank P Ω := LinearMap.charpoly_natDegree _
  rw [← hdeg, ← Polynomial.coeff_scaleRoots]
  let B : Subring P := (Subalgebra.comap P.val (Algebra.adjoin ℚ S)).toSubring
  have hB : ∀ z : P, z ∈ B ↔ (z : Ω) ∈ Algebra.adjoin ℚ S := fun z => Iff.rfl
  rw [← hB]
  refine coeff_mem_of_eval_mem B (n := f.natDegree) (Polynomial.natDegree_scaleRoots _ _).le ?_ ?_ i
  · intro q
    have heq : (f.scaleRoots s).eval (q : P) = Algebra.norm P ((q : Ω) - (s : Ω) * u) := by
      have h1 : (q : P) = s * ((q : P) / s) := by rw [mul_comm, div_mul_cancel₀ _ hs]
      have h2 : f.eval ((q : P) / s) = Algebra.norm P (algebraMap P Ω ((q : P) / s) - u) := by
        rw [hf, LinearMap.eval_charpoly, Algebra.norm_apply, map_sub (Algebra.lmul P Ω), AlgHom.commutes]
      rw [h1, Polynomial.scaleRoots_eval_mul, h2, hdeg, ← Algebra.norm_algebraMap (S := Ω), ← map_mul]
      congr 1
      rw [mul_sub, ← map_mul, ← h1]
      simp
    rw [hB, heq]
    subst hP
    refine norm_mem_adjoin S (IsIntegral.sub ?_ hint)
    have := isIntegral_algebraMap (R := Algebra.adjoin ℚ S) (A := Ω) (x := (q : Algebra.adjoin ℚ S))
    simpa using this
  · intro q
    rw [hB]
    have := (Algebra.adjoin ℚ S).algebraMap_mem q
    simpa using this
end GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
