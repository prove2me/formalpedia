-- Prove2me | solution 1 for TargetedSamplers.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:35:03.378142+00:00
-- url     : https://prove2.me/submissions/fea56125-4ab3-4d23-8b85-773e4b423f1d

import Mathlib
import Definitions.hex_7b.hex_73.Def_TargetedSamplers_IsSomewhereCondenser

set_option autoImplicit false

namespace TargetedSamplers.TS48Lib

open SamplingAC0

section tv
variable {α β : Type} [Fintype α] [Fintype β]

lemma sum_toReal (P : PMF β) : ∑ x, (P x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top P a)]
  have : ∑ a, P a = 1 := by rw [← PMF.tsum_coe P, tsum_fintype]
  rw [this]; simp

lemma bind_toReal (P : PMF α) (K : α → PMF β) (b : β) :
    ((P.bind K) b).toReal = ∑ a, (P a).toReal * (K a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ =>
    ENNReal.mul_ne_top (P.apply_ne_top a) ((K a).apply_ne_top b))]
  simp [ENNReal.toReal_mul]

lemma tv_triangle (P Q R : PMF β) : tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro x _
  exact abs_sub_le _ _ _

lemma tv_bind_kernel (P Q : PMF α) (K : α → PMF β) :
    tvDist (P.bind K) (Q.bind K) ≤ tvDist P Q := by
  unfold tvDist
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc ∑ b, |((P.bind K) b).toReal - ((Q.bind K) b).toReal|
      = ∑ b, |∑ a, ((P a).toReal - (Q a).toReal) * (K a b).toReal| := by
        apply Finset.sum_congr rfl; intro b _
        rw [bind_toReal, bind_toReal, ← Finset.sum_sub_distrib]
        congr 1; apply Finset.sum_congr rfl; intro a _; ring
    _ ≤ ∑ b, ∑ a, |(P a).toReal - (Q a).toReal| * (K a b).toReal := by
        apply Finset.sum_le_sum; intro b _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro a _
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = ∑ a, |(P a).toReal - (Q a).toReal| := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [← Finset.mul_sum, sum_toReal, mul_one]

lemma tv_map (P Q : PMF α) (f : α → β) : tvDist (P.map f) (Q.map f) ≤ tvDist P Q := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact tv_bind_kernel P Q _

lemma tv_mix {N : ℕ} (c : PMF (Fin N)) (A B : Fin N → PMF β) (γ : ℝ)
    (h : ∀ j, tvDist (A j) (B j) ≤ γ) : tvDist (c.bind A) (c.bind B) ≤ γ := by
  unfold tvDist at *
  calc (1 / 2 : ℝ) * ∑ b, |((c.bind A) b).toReal - ((c.bind B) b).toReal|
      ≤ (1 / 2 : ℝ) * ∑ b, ∑ j, (c j).toReal * |(A j b).toReal - (B j b).toReal| := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum; intro b _
        rw [bind_toReal, bind_toReal, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro j _
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = ∑ j, (c j).toReal * ((1 / 2 : ℝ) * ∑ b, |(A j b).toReal - (B j b).toReal|) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [← Finset.mul_sum]; ring
    _ ≤ ∑ j, (c j).toReal * γ := by
        apply Finset.sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_left (h j) ENNReal.toReal_nonneg
    _ = γ := by rw [← Finset.sum_mul, sum_toReal, one_mul]

end tv

section cond
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Inhabited β]

lemma fst_apply (J : PMF (α × β)) (a : α) : (J.map Prod.fst) a = ∑ b, J (a, b) := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl; intro b _; simp
  · intro a' _ ha; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm ha]
  · simp

noncomputable def cond (J : PMF (α × β)) (a : α) : PMF β :=
  if h : (J.map Prod.fst) a = 0 then PMF.pure default else
    PMF.ofFintype (fun b => J (a, b) / (J.map Prod.fst) a) (by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← fst_apply]
      exact ENNReal.mul_inv_cancel h (PMF.apply_ne_top _ _))

lemma disintegrate (J : PMF (α × β)) :
    J = (J.map Prod.fst).bind (fun a => (cond J a).map (Prod.mk a)) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · have hm : ((cond J a).map (Prod.mk a)) (a, b) = cond J a b := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
      · simp
      · intro b' _ hb; simp [Ne.symm hb]
      · simp
    rw [hm]
    unfold cond
    split_ifs with h
    · rw [h, zero_mul]
      have : J (a, b) ≤ (J.map Prod.fst) a := by
        rw [fst_apply]
        exact Finset.single_le_sum (f := fun b => J (a, b)) (fun _ _ => zero_le)
          (Finset.mem_univ b)
      rw [h] at this; exact le_antisymm this (zero_le)
    · rw [PMF.ofFintype_apply, ENNReal.mul_div_cancel h (PMF.apply_ne_top _ _)]
  · intro a' _ ha
    rw [PMF.map_apply]
    have : ∀ b', ((a, b) = (a', b')) = False := by
      intro b'; simp [Ne.symm ha]
    simp [this]
  · simp

end cond

section ss

lemma ss_mix {ι : Type} {n : ℕ} {b : ℝ} {N : ℕ} (c : PMF (Fin N))
    (W : Fin N → PMF (ι → Fin n → Bool)) (h : ∀ j, IsSomewhereSource ι n b (W j)) :
    IsSomewhereSource ι n b (c.bind W) := by
  choose N₂ c₂ Y₂ hY heq using h
  refine ⟨∑ j, N₂ j, (c.bind (fun j => (c₂ j).map
      (fun k => (⟨j, k⟩ : (j : Fin N) × Fin (N₂ j))))).map finSigmaFinEquiv,
    fun t => (fun s : (j : Fin N) × Fin (N₂ j) => Y₂ s.1 s.2) (finSigmaFinEquiv.symm t),
    fun t => hY _ _, ?_⟩
  rw [PMF.bind_map, PMF.bind_bind]
  congr 1; funext j
  rw [heq j, PMF.bind_map]
  congr 1; funext k
  show Y₂ j k = (fun s : (j : Fin N) × Fin (N₂ j) => Y₂ s.1 s.2)
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, k⟩))
  rw [Equiv.symm_apply_apply]

end ss

section inner
variable {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {n₂ n₃ : ℕ}

def ow (i : ι₁) (s : ι₂ → Fin n₃ → Bool) (w : ι₁ × ι₂ → Fin n₃ → Bool) :
    ι₁ × ι₂ → Fin n₃ → Bool := fun p => if p.1 = i then s p.2 else w p

lemma inner (ρ₂ ρ₃ γ₂ : ℝ) (C₂ : (Fin n₂ → Bool) → ι₂ → Fin n₃ → Bool)
    (h₂ : IsSomewhereCondenser ρ₂ ρ₃ γ₂ C₂) (Y : PMF (ι₁ → Fin n₂ → Bool)) (i : ι₁)
    (hY : IsSource n₂ (ρ₂ * n₂) (Y.map fun v => v i)) :
    ∃ W : PMF (ι₁ × ι₂ → Fin n₃ → Bool), IsSomewhereSource (ι₁ × ι₂) n₃ (ρ₃ * n₃) W ∧
      tvDist (Y.map (fun v (p : ι₁ × ι₂) => C₂ (v p.1) p.2)) W ≤ γ₂ := by
  classical
  set G : (ι₁ → Fin n₂ → Bool) → ι₁ × ι₂ → Fin n₃ → Bool :=
    fun v (p : ι₁ × ι₂) => C₂ (v p.1) p.2 with hG
  set M := Y.map fun v => v i with hM
  obtain ⟨Z₂, hZ₂, hclose⟩ := h₂ M hY
  set J := Y.map (fun v => (C₂ (v i), G v)) with hJ
  set T : (ι₂ → Fin n₃ → Bool) → PMF (ι₁ × ι₂ → Fin n₃ → Bool) :=
    fun a => (cond J a).map (ow i a) with hT
  have hfst : J.map Prod.fst = M.map C₂ := by
    rw [hJ, hM, PMF.map_comp, PMF.map_comp]; rfl
  have hYG : Y.map G = (M.map C₂).bind T := by
    have h1 : Y.map G = J.map (fun p => ow i p.1 p.2) := by
      rw [hJ, PMF.map_comp]
      congr 1; funext v; funext p
      simp only [Function.comp, ow, hG]
      split_ifs with hp
      · rw [hp]
      · rfl
    rw [h1, ← hfst]
    conv_lhs => rw [disintegrate J]
    rw [PMF.map_bind]
    congr 1; funext a
    rw [hT, PMF.map_comp]; rfl
  refine ⟨Z₂.bind T, ?_, ?_⟩
  · obtain ⟨N, c, Y₂, hY₂, rfl⟩ := hZ₂
    refine ⟨N, c, fun k => (Y₂ k).bind T, ?_, by rw [PMF.bind_bind]⟩
    intro k
    obtain ⟨i₂, hi₂⟩ := hY₂ k
    refine ⟨(i, i₂), ?_⟩
    have : ((Y₂ k).bind T).map (fun v => v (i, i₂)) = (Y₂ k).map (fun v => v i₂) := by
      rw [PMF.map_bind, ← PMF.bind_pure_comp]
      congr 1; funext s
      rw [hT, PMF.map_comp]
      have : ((fun v => v (i, i₂)) ∘ ow i s) = fun _ => s i₂ := by
        funext w; simp [ow]
      rw [this]; exact PMF.map_const (cond J s) (s i₂)
    rw [this]; exact hi₂
  · rw [hYG]
    exact (tv_bind_kernel _ _ T).trans hclose

end inner

end TargetedSamplers.TS48Lib

open TargetedSamplers in
theorem solution {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {n₁ n₂ n₃ : ℕ} (ρ₁ ρ₂ ρ₃ γ₁ γ₂ : ℝ)
    (C₁ : (Fin n₁ → Bool) → ι₁ → Fin n₂ → Bool) (C₂ : (Fin n₂ → Bool) → ι₂ → Fin n₃ → Bool)
    (h₁ : IsSomewhereCondenser ρ₁ ρ₂ γ₁ C₁) (h₂ : IsSomewhereCondenser ρ₂ ρ₃ γ₂ C₂) :
    IsSomewhereCondenser ρ₁ ρ₃ (γ₁ + γ₂) (fun x (p : ι₁ × ι₂) => C₂ (C₁ x p.1) p.2) := by
  intro X hX
  obtain ⟨Z, hZ, hclose⟩ := h₁ X hX
  obtain ⟨N, c, Y, hY, rfl⟩ := hZ
  have hW : ∀ j, ∃ W : PMF (ι₁ × ι₂ → Fin n₃ → Bool),
      IsSomewhereSource (ι₁ × ι₂) n₃ (ρ₃ * n₃) W ∧
      SamplingAC0.tvDist ((Y j).map (fun v (p : ι₁ × ι₂) => C₂ (v p.1) p.2)) W ≤ γ₂ := by
    intro j
    obtain ⟨i, hi⟩ := hY j
    exact TS48Lib.inner ρ₂ ρ₃ γ₂ C₂ h₂ (Y j) i hi
  choose W hWs hWc using hW
  refine ⟨c.bind W, TS48Lib.ss_mix c W hWs, ?_⟩
  unfold IsClose at *
  have hcomp : X.map (fun x (p : ι₁ × ι₂) => C₂ (C₁ x p.1) p.2) =
      (X.map C₁).map (fun v (p : ι₁ × ι₂) => C₂ (v p.1) p.2) := by
    rw [PMF.map_comp]; rfl
  rw [hcomp]
  set G : (ι₁ → Fin n₂ → Bool) → ι₁ × ι₂ → Fin n₃ → Bool :=
    fun v (p : ι₁ × ι₂) => C₂ (v p.1) p.2 with hG
  have e1 : SamplingAC0.tvDist ((X.map C₁).map G) ((c.bind Y).map G) ≤ γ₁ :=
    (TS48Lib.tv_map _ _ G).trans hclose
  have e2 : SamplingAC0.tvDist ((c.bind Y).map G) (c.bind W) ≤ γ₂ := by
    have : (c.bind Y).map G = c.bind (fun j => (Y j).map G) := PMF.map_bind _ _ _
    rw [this]
    exact TS48Lib.tv_mix c _ W γ₂ hWc
  exact (TS48Lib.tv_triangle _ _ _).trans (add_le_add e1 e2)
