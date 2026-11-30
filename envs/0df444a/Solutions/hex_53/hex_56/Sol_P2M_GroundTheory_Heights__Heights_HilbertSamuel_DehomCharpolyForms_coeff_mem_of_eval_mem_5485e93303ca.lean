-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_coeff_mem_of_eval_mem_5485e93303ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:16:08.280874+00:00
-- url     : https://prove2.me/submissions/474f747b-4b8d-444e-80f2-1678fe2b89a1

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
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
theorem _root_.solution {K : Type*} [Field K] [CharZero K] (B : Subring K) {g : Polynomial K} {n : ℕ}
    (hdeg : g.natDegree ≤ n) (hval : ∀ q : ℕ, g.eval (q : K) ∈ B) (hQ : ∀ q : ℚ, (q : K) ∈ B) (i : ℕ) :
    g.coeff i ∈ B := by
  classical
  have hinj : Set.InjOn (fun q : ℕ => (q : K)) (Finset.range (n + 1) : Set ℕ) := Nat.cast_injective.injOn
  have hlt : g.degree < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hg := Lagrange.eq_interpolate hinj hlt
  have hmemR : ∀ c ∈ B, Polynomial.C c ∈ Polynomial.liftsRing B.subtype := fun c hc =>
    (Polynomial.lifts_iff_liftsRing _ _).mp (by simpa using Polynomial.C_mem_lifts B.subtype ⟨c, hc⟩)
  have hXR : (Polynomial.X : Polynomial K) ∈ Polynomial.liftsRing B.subtype :=
    (Polynomial.lifts_iff_liftsRing _ _).mp (Polynomial.X_mem_lifts _)
  have hmem : g ∈ Polynomial.liftsRing B.subtype := by
    rw [hg, Lagrange.interpolate_apply]
    refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ (hmemR _ (hval a)) ?_
    rw [Lagrange.basis]
    refine Subring.prod_mem _ fun b _ => ?_
    rw [Lagrange.basisDivisor]
    refine Subring.mul_mem _ (hmemR _ ?_) (Subring.sub_mem _ hXR (hmemR _ ?_))
    · have := hQ (((a : ℚ) - b)⁻¹)
      push_cast at this
      exact this
    · have := hQ (b : ℚ)
      push_cast at this
      exact this
  rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at hmem
  obtain ⟨c, hc⟩ := hmem i
  rw [← hc]
  exact c.2
end GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
