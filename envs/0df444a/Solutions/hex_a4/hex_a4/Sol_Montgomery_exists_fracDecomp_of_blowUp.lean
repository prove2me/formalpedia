-- Prove2me | solution 1 for Montgomery.exists_fracDecomp_of_blowUp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:58:15.805598+00:00
-- url     : https://prove2.me/submissions/2fed3811-bdee-4259-8080-29e37d9c1656

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
public import Theorems.hex_03.hex_ba.Thm_Montgomery_image_fst_mem_cliqueFinset
public import Theorems.hex_93.hex_44.Thm_Montgomery_card_fibre
public import Theorems.hex_46.hex_f7.Thm_Montgomery_Dense_card_univ
public import Theorems.hex_51.hex_93.Thm_Montgomery_load_eq_zero_of_not_adj


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution (hr : 2 ≤ r) {ŵ : Finset (V × Fin r) → ℝ}
    (hŵ0 : ∀ t, 0 ≤ ŵ t) (hŵ : ∀ a b, (blowUp G r).Adj a b → load r (blowUp G r) ŵ a b = 1) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by
  have hrr : (0 : ℝ) < r * (r - 1) := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  refine ⟨fun K => (∑ T ∈ (blowUp G r).cliqueFinset r with T.image Prod.fst = K, ŵ T) /
      (r * (r - 1)), fun K => div_nonneg (sum_nonneg fun T _ => hŵ0 T) hrr.le,
    fun x y hxy => ?_⟩
  have hne : x ≠ y := G.ne_of_adj hxy
  -- the cliques of the blow-up over `x` and `y`
  set S := ((blowUp G r).cliqueFinset r).filter
    fun T => x ∈ T.image Prod.fst ∧ y ∈ T.image Prod.fst with hS
  have hfib : ∑ K ∈ G.cliqueFinset r with x ∈ K ∧ y ∈ K,
      ∑ T ∈ (blowUp G r).cliqueFinset r with T.image Prod.fst = K, ŵ T = ∑ T ∈ S, ŵ T := by
    rw [← sum_fiberwise_of_maps_to (s := S) (g := fun T => T.image Prod.fst)
      (t := (G.cliqueFinset r).filter fun K => x ∈ K ∧ y ∈ K) ?_ ŵ]
    · refine sum_congr rfl fun K hK => ?_
      rw [hS, filter_filter]
      congr 1
      ext T
      rw [mem_filter, mem_filter]
      constructor
      · rintro ⟨hT, hTK⟩
        refine ⟨hT, ?_, hTK⟩
        rw [hTK]
        exact (mem_filter.1 hK).2
      · rintro ⟨hT, _, hTK⟩
        exact ⟨hT, hTK⟩
    · intro T hT
      rw [hS, mem_filter] at hT
      exact mem_filter.2 ⟨image_fst_mem_cliqueFinset hT.1, hT.2⟩
  -- each such clique meets the fibres of `x` and `y` once
  have hpairs : ∑ T ∈ S, ŵ T = ∑ i : Fin r, ∑ j : Fin r, load r (blowUp G r) ŵ (x, i) (y, j) := by
    have hR : ∑ i : Fin r, ∑ j : Fin r, load r (blowUp G r) ŵ (x, i) (y, j) =
        ∑ T ∈ (blowUp G r).cliqueFinset r, ∑ i : Fin r, ∑ j : Fin r,
          (if (x, i) ∈ T ∧ (y, j) ∈ T then ŵ T else 0) := by
      unfold load
      simp_rw [sum_filter]
      calc ∑ i : Fin r, ∑ j : Fin r, ∑ T ∈ (blowUp G r).cliqueFinset r,
            (if (x, i) ∈ T ∧ (y, j) ∈ T then ŵ T else 0)
          = ∑ i : Fin r, ∑ T ∈ (blowUp G r).cliqueFinset r, ∑ j : Fin r,
            (if (x, i) ∈ T ∧ (y, j) ∈ T then ŵ T else 0) := sum_congr rfl fun i _ => sum_comm
        _ = _ := sum_comm
    rw [hR, hS, sum_filter]
    refine sum_congr rfl fun T hT => ?_
    have hTc := (SimpleGraph.mem_cliqueFinset_iff.1 hT).1
    have h1 : ∑ i : Fin r, ∑ j : Fin r, (if (x, i) ∈ T ∧ (y, j) ∈ T then ŵ T else 0) =
        ((#{i | (x, i) ∈ T} : ℕ) * (#{j | (y, j) ∈ T} : ℕ) : ℝ) * ŵ T := by
      simp_rw [card_filter]
      push_cast
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : (x, i) ∈ T
      · simp only [hi, true_and, ite_true, one_mul, sum_mul]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : (y, j) ∈ T <;> simp [hj]
      · simp [hi]
    rw [h1, card_fibre hTc x, card_fibre hTc y]
    by_cases hx : x ∈ T.image Prod.fst <;> by_cases hy : y ∈ T.image Prod.fst <;> simp [hx, hy]
  have hloads : ∀ i j : Fin r, load r (blowUp G r) ŵ (x, i) (y, j) = if i ≠ j then 1 else 0 := by
    intro i j
    split_ifs with hij
    · exact hŵ _ _ ⟨hij, hxy⟩
    · exact load_eq_zero_of_not_adj ŵ (fun h => hne (congrArg Prod.fst h))
        fun h => h.1 (not_not.1 hij)
  have hcount : ∑ i : Fin r, ∑ j : Fin r, (if i ≠ j then (1 : ℝ) else 0) = r * (r - 1) := by
    have : ∀ i : Fin r, ∑ j : Fin r, (if i ≠ j then (1 : ℝ) else 0) = r - 1 := by
      intro i
      rw [sum_boole]
      have hf : (univ.filter fun j : Fin r => i ≠ j) = univ.erase i := by
        ext j
        simp [eq_comm]
      have h1 : 1 ≤ r := by omega
      rw [hf, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub h1,
        Nat.cast_one]
    rw [sum_congr rfl fun i _ => this i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold load
  rw [← sum_div, hfib, hpairs]
  simp_rw [hloads]
  rw [hcount, div_self hrr.ne']
end Montgomery
