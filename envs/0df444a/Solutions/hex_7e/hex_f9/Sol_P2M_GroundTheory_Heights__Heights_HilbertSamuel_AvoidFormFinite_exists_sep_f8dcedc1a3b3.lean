-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_sep_f8dcedc1a3b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:26:01.387812+00:00
-- url     : https://prove2.me/submissions/39186671-7bb5-4509-b54d-bea5d405baa8

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
import Theorems.hex_90.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_monomial_366f2c684fc9
import Theorems.hex_3d.hex_98.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_mul_f5187e3ea07c
import Theorems.hex_b9.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_add_01b3f8a36312
import Theorems.hex_ff.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_C_mul_262a3820c78c
import Theorems.hex_cb.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_bdeg_spike_23dde13463c2
import Theorems.hex_98.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_spike_d6544e3e704f
import Theorems.hex_dd.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_X_ca3643216072
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
theorem _root_.solution {e : K → ℕ} (he : ∀ k, 1 ≤ e k) {z w : (Σ k, ι k) → ℂ}
    (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0)
    (hn : ¬ ∃ r : K → ℂ, (∀ k, r k ≠ 0) ∧ z = fun p => r p.1 * w p) :
    ∃ Q : MRingOver ℂ ι, IsMultiHomog Q e ∧ eval w Q = 0 ∧ eval z Q ≠ 0 := by
  classical
  have hmin : ∃ k a b, z ⟨k, a⟩ * w ⟨k, b⟩ ≠ z ⟨k, b⟩ * w ⟨k, a⟩ := by
    by_contra hc
    push_neg at hc
    apply hn
    choose i hi using hw
    refine ⟨fun k => z ⟨k, i k⟩ / w ⟨k, i k⟩, fun k h0 => ?_, ?_⟩
    · rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · obtain ⟨a, ha⟩ := hz k
        have := hc k a (i k)
        rw [h0, zero_mul] at this
        exact ha ((mul_eq_zero.1 this).resolve_right (hi k))
      · exact hi k h0
    · funext ⟨k, a⟩
      simp only
      rw [div_mul_eq_mul_div, eq_div_iff (hi k)]
      exact hc k a (i k)
  obtain ⟨k, a, b, hab⟩ := hmin
  choose j hj using hz
  let δ : K → ℕ := fun k' => if k' = k then 1 else 0
  let L : MRingOver ℂ ι := C (w ⟨k, b⟩) * X ⟨k, a⟩ + C (-w ⟨k, a⟩) * X ⟨k, b⟩
  have hL : IsMultiHomog L δ :=
    isMultiHomog_add (isMultiHomog_C_mul (isMultiHomog_X k a) _) (isMultiHomog_C_mul (isMultiHomog_X k b) _)
  refine ⟨L * monomial (spike j (e - δ)) 1, ?_, ?_, ?_⟩
  · have := isMultiHomog_mul hL (isMultiHomog_monomial (spike j (e - δ)) (1 : ℂ))
    rw [bdeg_spike] at this
    convert this using 1
    funext k'
    have := he k'
    simp only [Pi.add_apply, Pi.sub_apply, δ]
    split_ifs <;> omega
  · rw [map_mul]
    apply mul_eq_zero_of_left
    simp only [L, map_add, map_mul, eval_C, eval_X]
    ring
  · rw [map_mul]
    refine mul_ne_zero ?_ ?_
    · simp only [L, map_add, map_mul, eval_C, eval_X]
      intro h
      apply hab
      linear_combination h
    · rw [eval_spike]
      exact Finset.prod_ne_zero_iff.2 fun k' _ => pow_ne_zero _ (hj k')
end GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
