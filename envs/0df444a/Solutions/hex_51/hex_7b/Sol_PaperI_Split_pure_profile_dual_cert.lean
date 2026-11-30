-- Prove2me | solution 1 for PaperI.Split.pure_profile_dual_cert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:57:03.75203+00:00
-- url     : https://prove2.me/submissions/cf213d22-06e9-4b34-8925-825455a4c033

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_4c.hex_26.Thm_PaperI_Split_choose3_cast_real
public import Theorems.hex_12.hex_17.Thm_PaperI_Split_row_SS
public import Theorems.hex_d1.hex_ab.Thm_PaperI_Split_row_nonSS
public import Theorems.hex_57.hex_80.Thm_PaperI_Split_sum_y_total
public import Theorems.hex_23.hex_1c.Thm_PaperI_Split_sum_w_total
public import Theorems.hex_ec.hex_ae.Thm_PaperI_Split_dualcert_caseI
public import Theorems.hex_01.hex_f6.Thm_PaperI_Split_dualcert_caseII
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution (S : Finset (Fin G.p)) (hS : S ∈ Profiles G) :
    ∃ (y : CliqueTri G → ℝ) (w : CliqueEdge G → ℝ),
      (∀ t, 0 ≤ y t) ∧ (∀ e, 0 ≤ w e) ∧
      (∀ e : CliqueEdge G,
        (∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)), y t)
          ≤ (1 - kappaS G S e) + w e) ∧
      ((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ) - (G.p : ℝ) / 2 ≤ (∑ t, y t) - (∑ e, w e) := by
  classical
  have h2S : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
  have hSp : S.card ≤ G.p := by
    simpa [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ S)
  have hp2N : 2 ≤ G.p := le_trans h2S hSp
  have hsR2 : (2:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast h2S
  have hspR : (S.card:ℝ) ≤ (G.p:ℝ) := by exact_mod_cast hSp
  have hqR0 : (0:ℝ) ≤ (G.q:ℝ) := by positivity
  have hpR2 : (2:ℝ) ≤ (G.p:ℝ) := by exact_mod_cast hp2N
  have hRq : ((Rq (G.p:ℚ) (G.q:ℚ):ℚ):ℝ)
      = (2*(G.p:ℝ)^2 - 2*(G.p:ℝ)*(G.q:ℝ) - (G.q:ℝ)^2)/12 := by
    simp only [Rq]; push_cast; ring
  have main : ∀ (α γ W : ℝ), 0 ≤ α → 0 ≤ γ → 0 ≤ W →
      (α * ((S.card:ℝ) - 2) + γ * ((G.p:ℝ) - (S.card:ℝ)) ≤ (1 - (G.q:ℝ)/((S.card:ℝ) - 1)) + W) →
      (γ * ((G.p:ℝ) - 2) ≤ 1) →
      ((2*(G.p:ℝ)^2 - 2*(G.p:ℝ)*(G.q:ℝ) - (G.q:ℝ)^2)/12 - (G.p:ℝ)/2
          ≤ α * ((S.card:ℝ)*((S.card:ℝ)-1)*((S.card:ℝ)-2)/6)
            + γ * ((G.p:ℝ)*((G.p:ℝ)-1)*((G.p:ℝ)-2)/6
                    - (S.card:ℝ)*((S.card:ℝ)-1)*((S.card:ℝ)-2)/6)
            - W * ((S.card:ℝ)*((S.card:ℝ)-1)/2)) →
      (∃ (y : CliqueTri G → ℝ) (w : CliqueEdge G → ℝ),
        (∀ t, 0 ≤ y t) ∧ (∀ e, 0 ≤ w e) ∧
        (∀ e : CliqueEdge G,
          (∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)), y t)
            ≤ (1 - kappaS G S e) + w e) ∧
        ((Rq (G.p:ℚ) (G.q:ℚ):ℚ):ℝ) - (G.p:ℝ)/2 ≤ (∑ t, y t) - (∑ e, w e)) := by
    intro α γ W hα hγ hW hfSS hfnon hval
    refine ⟨fun t => if (t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S) then α else γ,
            fun e => if (e.val.1 ∈ S ∧ e.val.2 ∈ S) then W else 0, ?_, ?_, ?_, ?_⟩
    · intro t; dsimp only; split_ifs <;> assumption
    · intro e; dsimp only; split_ifs with h
      · exact hW
      · exact le_refl 0
    · intro e
      by_cases he : e.val.1 ∈ S ∧ e.val.2 ∈ S
      · have hk : (1:ℝ) - kappaS G S e = 1 - (G.q:ℝ)/((S.card:ℝ) - 1) := by
          unfold kappaS aS; rw [if_pos he]; ring
        simp only [row_SS G S α γ e he, if_pos he, hk]
        exact hfSS
      · have hk : (1:ℝ) - kappaS G S e = 1 := by
          unfold kappaS aS; rw [if_neg he]; ring
        simp only [row_nonSS G S α γ e he, if_neg he, hk]
        linarith [hfnon]
    · simp only [sum_y_total G S α γ, sum_w_total G S W, hRq,
                 choose3_cast_real h2S, choose3_cast_real hp2N, Nat.cast_choose_two]
      exact hval
  by_cases hp3 : 3 ≤ G.p
  · have hp3R : (3:ℝ) ≤ (G.p:ℝ) := by exact_mod_cast hp3
    have hp2ne : (G.p:ℝ) - 2 ≠ 0 := by linarith
    by_cases hcase : 3 ≤ S.card ∧ G.q * (G.p - 2) ≤ (S.card - 1) * (S.card - 2)
    · have hs3R : (3:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast hcase.1
      have hs1ne : (S.card:ℝ) - 1 ≠ 0 := by linarith
      have hs2ne : (S.card:ℝ) - 2 ≠ 0 := by linarith
      have hcaseR : (G.q:ℝ) * ((G.p:ℝ) - 2) ≤ ((S.card:ℝ) - 1) * ((S.card:ℝ) - 2) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hcase.2
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp2N, Nat.cast_sub (by omega : 1 ≤ S.card),
            Nat.cast_sub h2S] at h
        push_cast at h; linarith
      refine main (((1 - (G.q:ℝ)/((S.card:ℝ) - 1)) - ((G.p:ℝ) - (S.card:ℝ))/((G.p:ℝ) - 2))/((S.card:ℝ) - 2))
                  (1/((G.p:ℝ) - 2)) 0 ?_ ?_ (le_refl 0) ?_ ?_ ?_
      · apply div_nonneg _ (by linarith)
        rw [show (1 - (G.q:ℝ)/((S.card:ℝ) - 1)) - ((G.p:ℝ) - (S.card:ℝ))/((G.p:ℝ) - 2)
              = (((S.card:ℝ) - 1)*((S.card:ℝ) - 2) - (G.q:ℝ)*((G.p:ℝ) - 2))/(((S.card:ℝ) - 1)*((G.p:ℝ) - 2)) from by
              field_simp; ring]
        exact div_nonneg (by linarith [hcaseR]) (mul_nonneg (by linarith) (by linarith))
      · exact div_nonneg zero_le_one (by linarith)
      · rw [show (((1 - (G.q:ℝ)/((S.card:ℝ) - 1)) - ((G.p:ℝ) - (S.card:ℝ))/((G.p:ℝ) - 2))/((S.card:ℝ) - 2)) * ((S.card:ℝ) - 2)
              + (1/((G.p:ℝ) - 2)) * ((G.p:ℝ) - (S.card:ℝ)) = 1 - (G.q:ℝ)/((S.card:ℝ) - 1) from by
              field_simp; ring]
        linarith
      · rw [show (1/((G.p:ℝ) - 2)) * ((G.p:ℝ) - 2) = 1 from by field_simp]
      · rw [zero_mul, sub_zero]
        exact (dualcert_caseI (G.p:ℝ) (S.card:ℝ) (G.q:ℝ) hs3R hspR hp3R hqR0).trans (le_of_eq (by ring))
    · have hs1ne : (S.card:ℝ) - 1 ≠ 0 := by
        have : (1:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast (by omega : 1 ≤ S.card)
        linarith
      have Hnat : (S.card - 1) * (S.card - 2) ≤ G.q * (G.p - 2) := by
        by_cases h3 : 3 ≤ S.card
        · exact le_of_lt (not_le.mp (not_and.mp hcase h3))
        · have he2 : S.card = 2 := by omega
          rw [he2]; simp
      have HR : ((S.card:ℝ) - 1) * ((S.card:ℝ) - 2) ≤ (G.q:ℝ) * ((G.p:ℝ) - 2) := by
        have h := (Nat.cast_le (α := ℝ)).mpr Hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_sub h2S,
            Nat.cast_sub hp2N] at h
        push_cast at h; linarith
      have hb : (G.p:ℝ) = (S.card:ℝ) ∨ (S.card:ℝ) + 1 ≤ (G.p:ℝ) := by
        rcases Nat.eq_or_lt_of_le hSp with h | h
        · left; exact_mod_cast h.symm
        · right; have : S.card + 1 ≤ G.p := h; exact_mod_cast this
      refine main 0 (1/((G.p:ℝ) - 2))
                  (((G.p:ℝ) - (S.card:ℝ))/((G.p:ℝ) - 2) - (1 - (G.q:ℝ)/((S.card:ℝ) - 1)))
                  (le_refl 0) ?_ ?_ ?_ ?_ ?_
      · exact div_nonneg zero_le_one (by linarith)
      · rw [show ((G.p:ℝ) - (S.card:ℝ))/((G.p:ℝ) - 2) - (1 - (G.q:ℝ)/((S.card:ℝ) - 1))
              = ((G.q:ℝ)*((G.p:ℝ) - 2) - ((S.card:ℝ) - 1)*((S.card:ℝ) - 2))/(((S.card:ℝ) - 1)*((G.p:ℝ) - 2)) from by
              field_simp; ring]
        exact div_nonneg (by linarith [HR]) (mul_nonneg (by linarith) (by linarith))
      · rw [show (0:ℝ) * ((S.card:ℝ) - 2) + (1/((G.p:ℝ) - 2)) * ((G.p:ℝ) - (S.card:ℝ))
              = (1 - (G.q:ℝ)/((S.card:ℝ) - 1)) + (((G.p:ℝ) - (S.card:ℝ))/((G.p:ℝ) - 2) - (1 - (G.q:ℝ)/((S.card:ℝ) - 1))) from by
              field_simp; ring]
      · rw [show (1/((G.p:ℝ) - 2)) * ((G.p:ℝ) - 2) = 1 from by field_simp]
      · rw [zero_mul, zero_add]
        exact (dualcert_caseII (G.p:ℝ) (S.card:ℝ) (G.q:ℝ) hsR2 hspR hp3R hqR0 HR hb).trans (le_of_eq (by ring))
  · have hpeqN : G.p = 2 := by omega
    have hseqN : S.card = 2 := by omega
    have hpeq : (G.p:ℝ) = 2 := by exact_mod_cast hpeqN
    have hseq : (S.card:ℝ) = 2 := by exact_mod_cast hseqN
    refine main 0 0 (max ((G.q:ℝ) - 1) 0) (le_refl 0) (le_refl 0) (le_max_right _ _) ?_ ?_ ?_
    · rw [hseq, hpeq]; norm_num
      nlinarith [le_max_left ((G.q:ℝ) - 1) 0, le_max_right ((G.q:ℝ) - 1) 0]
    · rw [hpeq]; norm_num
    · rw [hpeq, hseq]
      rcases le_total ((G.q:ℝ) - 1) 0 with h | h
      · rw [max_eq_right h]; norm_num; nlinarith [sq_nonneg ((G.q:ℝ) + 2)]
      · rw [max_eq_left h]; norm_num; nlinarith [sq_nonneg ((G.q:ℝ) - 4)]
end PaperI.Split
