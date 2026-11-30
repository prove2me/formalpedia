-- Prove2me | solution 1 for SumsDifferences.ConverseAmplification.card_sub_mul_card_le_localized_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:21:31.764493+00:00
-- url     : https://prove2.me/submissions/8bc91439-1687-4bf0-88c5-f98ce9eaa7d0

module
public import Mathlib
public import Definitions.hex_82.hex_3b.Def_SumDifference_ThetaDefs
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Theorems.hex_74.hex_2f.Thm_SumsDifferences_ConverseAmplification_exists_translate_packing
public import Theorems.hex_55.hex_3f.Thm_SumsDifferences_ConverseAmplification_le_rpow_mul_of_le_of_le_rpow

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.ConverseAmplification
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
namespace SumsDifferences.ConverseAmplification
theorem _root_.solution (A B D : Finset G) (hD : D.Nonempty) {lam C : ℝ}
    (hlam : 1 ≤ lam) (hC : 0 < C)
    (hpair : ∀ X ⊆ A, ∀ t : G, X ⊆ t +ᵥ (D - D) →
      (#(X - B) : ℝ) ≤ C * (#(X + B) : ℝ) ^ lam) :
    (#(A - B) : ℝ) * #D ≤
      C ^ (1 / lam) * ((#(D - D - B) : ℝ) ^ (1 - 1 / lam) * #(A + B) * #(D - D + D - B)) := by
  have hlam0 : 0 < lam := by linarith
  classical
  obtain ⟨T, -, hdisj, hcov⟩ := exists_translate_packing A D hD
  let f : G → G := fun a => if h : a ∈ A then Classical.choose (hcov a h) else 0
  have hfT : ∀ a ∈ A, f a ∈ T := fun a ha => by
    simp only [f, dif_pos ha]; exact (Classical.choose_spec (hcov a ha)).1
  have hfD : ∀ a ∈ A, a - f a ∈ D - D := fun a ha => by
    simp only [f, dif_pos ha]; exact (Classical.choose_spec (hcov a ha)).2
  let P : G → Finset G := fun t => A.filter (fun a => f a = t)
  have hPA : ∀ t, P t ⊆ A := fun t => filter_subset _ _
  set U : ℝ := (#(D - D - B) : ℝ) with hUdef
  -- the pieces cover the difference set
  have hcover : A - B ⊆ T.biUnion (fun t => P t - B) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.1 hx
    exact mem_biUnion.2 ⟨f a, hfT a ha, sub_mem_sub (mem_filter.2 ⟨ha, rfl⟩) hb⟩
  have hstep2 : (#(A - B) : ℝ) ≤ ∑ t ∈ T, (#(P t - B) : ℝ) := by
    have := (card_le_card hcover).trans card_biUnion_le
    exact_mod_cast this
  -- each piece: capacity bound and pair ceiling
  have hpiece : ∀ t ∈ T, (#(P t - B) : ℝ) ≤
      U ^ (1 - 1 / lam) * (C ^ (1 / lam) * #(P t + B)) := by
    intro t _
    have hloc : P t ⊆ t +ᵥ (D - D) := by
      intro a ha
      obtain ⟨haA, hat⟩ := mem_filter.1 ha
      refine mem_vadd_finset.2 ⟨a - t, hat ▸ hfD a haA, ?_⟩
      simp only [vadd_eq_add]; abel
    have hCv : (#(P t - B) : ℝ) ≤ (C ^ (1 / lam) * #(P t + B)) ^ lam := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC.le,
        one_div, inv_mul_cancel₀ hlam0.ne', Real.rpow_one]
      exact hpair _ (hPA t) t hloc
    apply le_rpow_mul_of_le_of_le_rpow (by positivity) hlam _ (by positivity) hCv
    have hsub : P t - B ⊆ t +ᵥ (D - D - B) := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.1 hx
      obtain ⟨haA, hat⟩ := mem_filter.1 ha
      have h1 : a - t ∈ D - D := hat ▸ hfD a haA
      refine mem_vadd_finset.2 ⟨(a - t) - b, sub_mem_sub h1 hb, ?_⟩
      simp only [vadd_eq_add]; abel
    have := card_le_card hsub
    rw [card_vadd_finset] at this
    rw [hUdef]
    exact_mod_cast this
  -- bounded overlap of the pieces' sumsets
  have hmult : ∀ w, (#(T.filter (fun t => w ∈ P t + B)) : ℝ) * #D ≤ #(D - D + D - B) := by
    intro w
    set S := T.filter (fun t => w ∈ P t + B)
    have hsub : S.biUnion (fun t => t +ᵥ D) ⊆ w +ᵥ (D - D + D - B) := by
      intro x hx
      obtain ⟨t, htS, hx⟩ := mem_biUnion.1 hx
      obtain ⟨-, hw⟩ := mem_filter.1 htS
      obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hw
      obtain ⟨haA, hat⟩ := mem_filter.1 ha
      have h1 : a - t ∈ D - D := hat ▸ hfD a haA
      obtain ⟨y, hy, z, hz, hyz⟩ := mem_sub.1 h1
      obtain ⟨d, hd, rfl⟩ := mem_vadd_finset.1 hx
      refine mem_vadd_finset.2 ⟨(z - y) + d - b,
        sub_mem_sub (add_mem_add (sub_mem_sub hz hy) hd) hb, ?_⟩
      simp only [vadd_eq_add]
      rw [← hab]
      have : t = a - (y - z) := by rw [hyz]; abel
      rw [this]; abel
    have hcard : #(S.biUnion (fun t => t +ᵥ D)) = #S * #D := by
      rw [card_biUnion]
      · simp [card_vadd_finset]
      · intro t ht t' ht' hne
        exact hdisj t (mem_filter.1 ht).1 t' (mem_filter.1 ht').1 hne
    have := card_le_card hsub
    rw [card_vadd_finset, hcard] at this
    exact_mod_cast this
  have hsum : (∑ t ∈ T, (#(P t + B) : ℝ)) * #D ≤ #(A + B) * #(D - D + D - B) := by
    have hdc : ∑ t ∈ T, (#(P t + B) : ℝ) =
        ∑ w ∈ A + B, (#(T.filter (fun t => w ∈ P t + B)) : ℝ) := by
      have h1 : ∀ t, (#(P t + B) : ℝ) = ∑ w ∈ A + B, if w ∈ P t + B then (1:ℝ) else 0 := by
        intro t
        rw [sum_boole]
        congr 2
        ext w
        simp only [mem_filter]
        constructor
        · intro hw; exact ⟨add_subset_add_right (hPA t) hw, hw⟩
        · intro hw; exact hw.2
      simp_rw [h1]
      rw [sum_comm]
      congr 1; ext w
      rw [sum_boole]
    rw [hdc, sum_mul]
    calc ∑ w ∈ A + B, (#(T.filter (fun t => w ∈ P t + B)) : ℝ) * #D
        ≤ ∑ w ∈ A + B, (#(D - D + D - B) : ℝ) := sum_le_sum fun w _ => hmult w
      _ = #(A + B) * #(D - D + D - B) := by rw [sum_const, nsmul_eq_mul]
  calc (#(A - B) : ℝ) * #D ≤ (∑ t ∈ T, (#(P t - B) : ℝ)) * #D :=
        mul_le_mul_of_nonneg_right hstep2 (by positivity)
    _ ≤ (∑ t ∈ T, U ^ (1 - 1 / lam) * (C ^ (1 / lam) * (#(P t + B) : ℝ))) * #D :=
        mul_le_mul_of_nonneg_right (sum_le_sum hpiece) (by positivity)
    _ = C ^ (1 / lam) * U ^ (1 - 1 / lam) * ((∑ t ∈ T, (#(P t + B) : ℝ)) * #D) := by
        rw [sum_mul, sum_mul, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ C ^ (1 / lam) * U ^ (1 - 1 / lam) * (#(A + B) * #(D - D + D - B)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring
end SumsDifferences.ConverseAmplification
