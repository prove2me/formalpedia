-- Prove2me | solution 1 for AutobidInapprox.uniform_one_not_responsive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:43:56.184157+00:00
-- url     : https://prove2.me/submissions/231b3e7b-09df-4d5d-a28f-b8b473575171

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_ee.hex_bc.Thm_AutobidInapprox_msafe_two_bidders

noncomputable section
open Classical
open AutobidInapprox

theorem solution (a b M μ α β : ℝ) (ha : 0 < a) (hb : 0 < b) (hM : 1 < M)
    (hab : M * b < a) (hμ : μ < 1 - 1 / M) (T : ℕ) (hT : 1 ≤ T) :
    (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 2) (Fin 1)).IsSecondPriceSeq T 0 (fun _ _ => 1)
        (fun _ i _ => if i = 0 then 1 else 0) ∧
    (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 2) (Fin 1)).seqWelfare T (fun _ i _ => if i = 0 then 1 else 0) = a ∧
    ¬ (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 2) (Fin 1)).IsResponsive T α β μ (fun _ _ => 1)
        (fun _ i _ => if i = 0 then 1 else 0) := by
  set I : Instance (Fin 2) (Fin 1) :=
    Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) with hI
  have hTp : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hcard : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  have hba : b < a := by nlinarith
  have hv : ∀ i j, 0 ≤ I.val i j := by
    intro i j; fin_cases i <;> simp [hI] <;> linarith
  have hval0 : ∀ i j, I.val i j ≤ I.val 0 j := by
    intro i j; fin_cases i <;> simp [hI]; linarith
  set x : ℕ → Fin 2 → Fin 1 → ℝ := fun _ i _ => if i = 0 then 1 else 0 with hx
  have hitem : ∀ t i j, x t i j * I.highestOther (fun _ => (1 : ℝ)) i j ≤ x t i j * I.val i j := by
    intro t i j
    by_cases h : i = 0
    · subst h
      simp only [hx, if_true, one_mul]
      unfold Instance.highestOther
      refine (Finset.fold_max_le _).2 ⟨hv _ _, fun i' _ => ?_⟩
      unfold Instance.bid; rw [one_mul]; exact hval0 i' j
    · simp [hx, h]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hT, fun t _ => ⟨fun i => ⟨le_refl _, hM.le⟩, fun i j => ?_, fun i j hpos => ?_,
      fun j => ?_⟩, fun i => ?_⟩
    · by_cases h : i = 0 <;> simp [hx, h]
    · have : i = 0 := by
        by_contra h; simp [hx, h] at hpos
      subst this
      intro i'
      unfold Instance.bid; simp only [one_mul]; exact hval0 i' j
    · simp [hx, Fin.sum_univ_two]
    · have hs : ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther ((fun _ _ => (1 : ℝ)) t) i j ≤
          ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ => hitem t i j
      have h1T : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hs h1T
      linarith
  · unfold Instance.seqWelfare
    have : ∀ t, (∑ i, ∑ j, x t i j * I.val i j) = a := by
      intro t; simp [hx, hI]
    simp only [this, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
  · rintro ⟨-, h2, -⟩
    have hms : I.msafe μ 0 = (1 - μ) * M := (msafe_two_bidders a b M μ ha hb hM).1 hab
    have := h2 0 1 (Finset.mem_Icc.2 ⟨le_refl _, hT⟩)
    rw [hms] at this
    have hM0 : (0 : ℝ) < M := by linarith
    have : 1 / M < 1 - μ := by linarith
    have : 1 < (1 - μ) * M := by
      rw [div_lt_iff₀ hM0] at this; linarith
    linarith
