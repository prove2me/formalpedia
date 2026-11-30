-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_rel_one_f18628b37943
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:54:35.739716+00:00
-- url     : https://prove2.me/submissions/83fb4e8b-d442-4c0d-b54e-067c4a4feb88

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
import Theorems.hex_90.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_monomial_366f2c684fc9
import Theorems.hex_55.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_cmp_07396bda82aa
import Theorems.hex_92.hex_86.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_cmp_of_homog_0629bf23e26c
import Theorems.hex_e3.hex_18.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_cmp_mul_feb7f813f612
import Theorems.hex_6f.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_cmp_eq_zero_4898ae20d95d
import Theorems.hex_69.hex_56.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_spike_apply_9e57929923b8
import Theorems.hex_f5.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_pow_mem_4a8e2710d7d3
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
theorem _root_.solution {S : Set (MRingOver ℂ ι)} {G : MRingOver ℂ ι} {e : K → ℕ}
    (hS : ∀ s ∈ S, ∃ a, IsMultiHomog s a) (hG : IsMultiHomog G e) (he : ∀ k, 1 ≤ e k)
    (hcone : ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → (∀ s ∈ S, eval z s = 0) → eval z G ≠ 0) :
    ∃ N₀ : ℕ, ∀ M : ℕ, N₀ ≤ M → ∀ μ : (Σ k, ι k) →₀ ℕ, bdeg μ = (M + 1) • e →
      ∃ h : MRingOver ℂ ι, IsMultiHomog h (M • e) ∧
        ∀ z : (Σ k, ι k) → ℂ, (∀ s ∈ S, eval z s = 0) → eval z (monomial μ (1 : ℂ)) = eval z h * eval z G := by
  classical
  obtain ⟨r, hr⟩ := exists_pow_mem hcone
  refine ⟨r * ∑ k, Fintype.card (ι k), fun M hM μ hμ => ?_⟩
  have hc : ∀ k, ∃ i, r ≤ μ ⟨k, i⟩ := by
    intro k
    by_contra hne
    push_neg at hne
    have h1 : bdeg μ k ≤ Fintype.card (ι k) * r := by
      calc bdeg μ k = ∑ i, μ ⟨k, i⟩ := rfl
        _ ≤ ∑ _i : ι k, r := Finset.sum_le_sum fun i _ => (hne i).le
        _ = Fintype.card (ι k) * r := by simp
    have h2 : Fintype.card (ι k) ≤ ∑ k, Fintype.card (ι k) :=
      Finset.single_le_sum (f := fun k => Fintype.card (ι k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have h3 : bdeg μ k = (M + 1) * e k := by rw [hμ]; simp
    have h4 := he k
    have h5 : Fintype.card (ι k) * r ≤ (∑ k, Fintype.card (ι k)) * r := Nat.mul_le_mul_right r h2
    have h6 : (M + 1) * 1 ≤ (M + 1) * e k := Nat.mul_le_mul_left (M + 1) h4
    nlinarith
  choose c hc using hc
  have hle : spike c (fun _ => r) ≤ μ := by
    rw [Finsupp.le_def]
    rintro ⟨k, i⟩
    rw [spike_apply]
    split_ifs with h
    · simp only at h
      subst h
      exact hc k
    · exact Nat.zero_le _
  have hmem : monomial μ (1 : ℂ) ∈ Ideal.span (insert G S) := by
    have : monomial μ (1 : ℂ) = monomial (spike c (fun _ => r)) 1 * monomial (μ - spike c (fun _ => r)) 1 := by
      rw [monomial_mul, mul_one, add_tsub_cancel_of_le hle]
    rw [this]
    exact Ideal.mul_mem_right _ _ (hr c)
  obtain ⟨a, s, hs, hμa⟩ := Ideal.mem_span_insert.1 hmem
  have heD : e ≤ (M + 1) • e := fun k => by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hDe : (M + 1) • e - e = M • e := by
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_mul, one_mul, Nat.add_sub_cancel]
  refine ⟨cmp (M • e) a, isMultiHomog_cmp _ _, fun z hz => ?_⟩
  have h1 : monomial μ (1 : ℂ) = cmp ((M + 1) • e) (a * G) + cmp ((M + 1) • e) s := by
    rw [← map_add, ← hμa, cmp_of_homog (isMultiHomog_monomial μ 1), if_pos hμ]
  rw [h1, map_add, cmp_mul hG, if_pos heD, hDe, map_mul, eval_cmp_eq_zero hS hz hs, add_zero]
end GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
