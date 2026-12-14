-- Prove2me | solution 1 for PathCount2k.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:21:24.319371+00:00
-- url     : https://prove2.me/submissions/3d8d35f8-2251-407e-a13a-5ab235184b03

import Mathlib
import Definitions.hex_31.hex_01.Def_PathCount2k_Graph
import Definitions.hex_90.hex_9a.Def_PathCount2k_Exterior
import Definitions.hex_c4.hex_1f.Def_PathCount2k_Gaussian

open MeasureTheory ProbabilityTheory

open PathCount2k

namespace P2M_8f706f24

lemma gauss_sq : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at this
  simpa using this

lemma gauss_int_id : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by
  have := memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)
  exact memLp_one_iff_integrable.mp this

lemma gauss_int_sq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
  have := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  exact this.integrable_sq

noncomputable def chiF {k : ℕ} (a b : Fin k) (j : Fin k) (t : ℝ) : ℝ :=
  (if j = a then t else 1) * (if j = b then t else 1)

lemma prod_chiF {k : ℕ} (a b : Fin k) (h : Fin k → ℝ) :
    ∏ j, chiF a b j (h j) = h a * h b := by
  unfold chiF
  rw [Finset.prod_mul_distrib]
  simp

lemma integrable_chiF {k : ℕ} (a b j : Fin k) :
    Integrable (chiF a b j) (gaussianReal 0 1) := by
  by_cases ha : j = a <;> by_cases hb : j = b
  · have : chiF a b j = fun t => t ^ 2 := by
      funext t; rw [chiF, if_pos ha, if_pos hb, pow_two]
    rw [this]; exact gauss_int_sq
  · have : chiF a b j = fun t => t := by
      funext t; rw [chiF, if_pos ha, if_neg hb, mul_one]
    rw [this]; exact gauss_int_id
  · have : chiF a b j = fun t => t := by
      funext t; rw [chiF, if_neg ha, if_pos hb, one_mul]
    rw [this]; exact gauss_int_id
  · have : chiF a b j = fun _ => 1 := by
      funext t; rw [chiF, if_neg ha, if_neg hb, one_mul]
    rw [this]; exact integrable_const _

lemma coord_pair_integral {k : ℕ} (a b : Fin k) :
    ∫ h, h a * h b ∂(Measure.pi fun _ : Fin k => gaussianReal 0 1) = if a = b then 1 else 0 := by
  have : (fun h : Fin k → ℝ => h a * h b) = fun h => ∏ j, chiF a b j (h j) := by
    funext h; rw [prod_chiF]
  rw [this, integral_fintype_prod_eq_prod]
  split_ifs with hab
  · subst hab
    apply Finset.prod_eq_one
    intro j _
    by_cases hj : j = a
    · have : chiF a a j = fun t => t ^ 2 := by
        funext t; rw [chiF, if_pos hj, pow_two]
      rw [this, gauss_sq]
    · have : chiF a a j = fun _ => 1 := by
        funext t; rw [chiF, if_neg hj, one_mul]
      rw [this]; simp
  · apply Finset.prod_eq_zero (Finset.mem_univ a)
    have : chiF a b a = fun t => t := by
      funext t; rw [chiF, if_pos rfl, if_neg hab, mul_one]
    rw [this]; simp

lemma coord_pair_integrable {k : ℕ} (a b : Fin k) :
    Integrable (fun h : Fin k → ℝ => h a * h b) (Measure.pi fun _ : Fin k => gaussianReal 0 1) := by
  have : (fun h : Fin k → ℝ => h a * h b) = fun h => ∏ j, chiF a b j (h j) := by
    funext h; rw [prod_chiF]
  rw [this]
  exact Integrable.fintype_prod (fun j => integrable_chiF a b j)

end P2M_8f706f24

theorem solution (n : ℕ) (E : Finset (Fin n × Fin n)) (k : ℕ) (P : Fin k → Fin n)
    (hP : P ∈ paths n E k) :
    ∫ g, Delta g P ^ 2 ∂(vecLaw n k) = (Nat.factorial k : ℝ) := by
  classical
  have hinj : Function.Injective P := (Finset.mem_filter.mp hP).2.1
  let ψ : Equiv.Perm (Fin k) → Equiv.Perm (Fin k) → Fin n → (Fin k → ℝ) → ℝ :=
    fun σ τ => Function.extend P (fun i (h : Fin k → ℝ) => h (σ i) * h (τ i)) (fun _ _ => 1)
  have hψP : ∀ (σ τ : Equiv.Perm (Fin k)) (i : Fin k),
      ψ σ τ (P i) = fun h => h (σ i) * h (τ i) := by
    intro σ τ i; exact hinj.extend_apply _ _ _
  have hψnot : ∀ (σ τ : Equiv.Perm (Fin k)) (v : Fin n), v ∉ Set.range P →
      ψ σ τ v = fun _ => 1 := by
    intro σ τ v hv
    exact Function.extend_apply' _ _ _ (by simpa using hv)
  have hprod : ∀ (σ τ : Equiv.Perm (Fin k)) (g : Fin n → Fin k → ℝ),
      ∏ i, (g (P i) (σ i) * g (P i) (τ i)) = ∏ v, ψ σ τ v (g v) := by
    intro σ τ g
    apply Fintype.prod_of_injective P hinj
    · intro v hv; rw [hψnot σ τ v hv]
    · intro i; rw [hψP]
  have hint : ∀ σ τ : Equiv.Perm (Fin k), Integrable
      (fun g : Fin n → Fin k → ℝ => ∏ i, (g (P i) (σ i) * g (P i) (τ i))) (vecLaw n k) := by
    intro σ τ
    simp_rw [hprod σ τ]
    apply Integrable.fintype_prod
    intro v
    by_cases hv : v ∈ Set.range P
    · obtain ⟨i, rfl⟩ := hv
      rw [hψP]; exact P2M_8f706f24.coord_pair_integrable _ _
    · rw [hψnot σ τ v hv]; exact integrable_const _
  have hval : ∀ σ τ : Equiv.Perm (Fin k),
      ∫ g, (∏ i, (g (P i) (σ i) * g (P i) (τ i))) ∂(vecLaw n k) = if σ = τ then 1 else 0 := by
    intro σ τ
    simp_rw [hprod σ τ]
    unfold vecLaw
    rw [integral_fintype_prod_eq_prod]
    rw [← Fintype.prod_of_injective P hinj
      (fun i => ∫ h, ψ σ τ (P i) h ∂(Measure.pi fun _ : Fin k => gaussianReal 0 1))
      (fun v => ∫ h, ψ σ τ v h ∂(Measure.pi fun _ : Fin k => gaussianReal 0 1)) ?_ (fun i => rfl)]
    · simp_rw [hψP, P2M_8f706f24.coord_pair_integral]
      rw [Fintype.prod_boole]
      congr 1
      simp [Equiv.ext_iff]
    · intro v hv; rw [hψnot σ τ v hv]; simp
  have hexp : ∀ g : Fin n → Fin k → ℝ, Delta g P ^ 2 =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ i, (g (P i) (σ i) * g (P i) (τ i)) := by
    intro g
    unfold Delta
    rw [Matrix.det_apply', pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro τ _
    simp only [Matrix.of_apply]
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => (hint σ τ).const_mul _))]
  simp_rw [integral_finsetSum _ (fun τ _ => (hint _ τ).const_mul _), integral_const_mul, hval]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hsq : ∀ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
