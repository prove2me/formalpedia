-- Prove2me | solution 1 for RegAggregation.Posterior.theorem_3_3_i
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:15:06.271856+00:00
-- url     : https://prove2.me/submissions/734db88c-117b-4ad8-b314-b87de8ddb258

import Mathlib
import Definitions.hex_fc.hex_d0.Def_RegAggregation_Posterior_Model

open RegAggregation
open RegAggregation.Posterior

theorem solution (K : ℕ) (hK : 2 ≤ K) (μ0 : ℝ) :
    (commonPrior μ0 = 1 / 2 → ∀ θ ∈ PK K, (fisherInfo K μ0 θ).det = 0) ∧
    (commonPrior μ0 ≠ 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ PK K,
        Real.sqrt (fisherInfo K μ0 θ).det = C * prior K 1 (1 / 2) θ) := by
          open Matrix MeasureTheory ProbabilityTheory in focus
            have hcdf : ∀ μ0 : ℝ, cdf (gaussianReal 0 1) μ0 = 1 / 2 ↔ μ0 = 0 := by
              intro μ0
              have hv : (1 : NNReal) ≠ 0 := one_ne_zero
              -- symmetry: P(Iic 0) = P(Ici 0)
              have hsymm : gaussianReal 0 1 (Set.Iic 0) = gaussianReal 0 1 (Set.Ici 0) := by
                have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
                  rw [gaussianReal_map_neg, neg_zero]
                have h := congrArg (fun m : Measure ℝ ↦ m (Set.Ici 0)) hmap
                rw [← h, Measure.map_apply measurable_neg measurableSet_Ici]
                congr 1
                ext x
                simp
              have hIci : gaussianReal 0 1 (Set.Ici 0) = gaussianReal 0 1 (Set.Ioi 0) := by
                have := nullSingletonClass_gaussianReal (μ := 0) hv
                exact measure_congr Ioi_ae_eq_Ici.symm
              have hsum : gaussianReal 0 1 (Set.Iic 0) + gaussianReal 0 1 (Set.Ioi 0) = 1 := by
                rw [← measure_union (Set.disjoint_left.mpr fun x hx hy => by
                    simp only [Set.mem_Iic, Set.mem_Ioi] at hx hy; linarith) measurableSet_Ioi,
                  Set.Iic_union_Ioi, measure_univ]
              have hhalf : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
                rw [cdf_eq_real]
                have h2 : 2 * gaussianReal 0 1 (Set.Iic 0) = 1 := by
                  rw [two_mul]; nth_rewrite 2 [hsymm]; rw [hIci, hsum]
                have h3 : 2 * (gaussianReal 0 1).real (Set.Iic 0) = 1 := by
                  have := congrArg ENNReal.toReal h2
                  simpa [measureReal_def] using this
                linarith
              -- strict monotonicity
              have hstrict : ∀ a b : ℝ, a < b → cdf (gaussianReal 0 1) a < cdf (gaussianReal 0 1) b := by
                intro a b hab
                have hpos : gaussianReal 0 1 (Set.Ioc a b) ≠ 0 := by
                  intro h0
                  have := gaussianReal_absolutelyContinuous' 0 hv h0
                  rw [Real.volume_Ioc] at this
                  simp at this
                  linarith
                have hposR : 0 < (gaussianReal 0 1).real (Set.Ioc a b) := by
                  rw [measureReal_def]
                  exact ENNReal.toReal_pos hpos (measure_ne_top _ _)
                have hunion : (gaussianReal 0 1).real (Set.Iic b)
                    = (gaussianReal 0 1).real (Set.Iic a) + (gaussianReal 0 1).real (Set.Ioc a b) := by
                  rw [← Set.Iic_union_Ioc_eq_Iic hab.le]
                  rw [measureReal_union (Set.disjoint_left.mpr fun x hx hy => by
                    simp only [Set.mem_Iic, Set.mem_Ioc] at hx hy; linarith) measurableSet_Ioc]
                rw [cdf_eq_real, cdf_eq_real]
                linarith
              constructor
              · intro h
                rcases lt_trichotomy μ0 0 with hlt | heq | hgt
                · have := hstrict _ _ hlt; linarith
                · exact heq
                · have := hstrict _ _ hgt; linarith
              · rintro rfl
                exact hhalf
            have hmom : (∀ (n p q : ℕ), Integrable (fun z : Fin n → ℝ =>
                  (∑ k, z k) ^ p * (∑ k, z k ^ 2) ^ q * ∏ k, gaussianPDFReal 0 1 (z k))) ∧
                (∀ n : ℕ,
                  (∫ z : Fin n → ℝ, (∑ k, z k) ^ 0 * (∑ k, z k ^ 2) ^ 0 * ∏ k, gaussianPDFReal 0 1 (z k)) = 1 ∧
                  (∫ z : Fin n → ℝ, (∑ k, z k) ^ 1 * (∑ k, z k ^ 2) ^ 0 * ∏ k, gaussianPDFReal 0 1 (z k)) = 0 ∧
                  (∫ z : Fin n → ℝ, (∑ k, z k) ^ 2 * (∑ k, z k ^ 2) ^ 0 * ∏ k, gaussianPDFReal 0 1 (z k)) = n ∧
                  (∫ z : Fin n → ℝ, (∑ k, z k) ^ 3 * (∑ k, z k ^ 2) ^ 0 * ∏ k, gaussianPDFReal 0 1 (z k)) = 0 ∧
                  (∫ z : Fin n → ℝ, (∑ k, z k) ^ 4 * (∑ k, z k ^ 2) ^ 0 * ∏ k, gaussianPDFReal 0 1 (z k)) = 3 * (n:ℝ) ^ 2 ∧
                  (∫ z : Fin n → ℝ, (∑ k, z k) ^ 0 * (∑ k, z k ^ 2) ^ 1 * ∏ k, gaussianPDFReal 0 1 (z k)) = n ∧
                  (∫ z : Fin n → ℝ, (∑ k, z k) ^ 1 * (∑ k, z k ^ 2) ^ 1 * ∏ k, gaussianPDFReal 0 1 (z k)) = 0 ∧
                  (∫ z : Fin n → ℝ, (∑ k, z k) ^ 2 * (∑ k, z k ^ 2) ^ 1 * ∏ k, gaussianPDFReal 0 1 (z k)) = (n:ℝ) ^ 2 + 2 * n ∧
                  (∫ z : Fin n → ℝ, (∑ k, z k) ^ 0 * (∑ k, z k ^ 2) ^ 2 * ∏ k, gaussianPDFReal 0 1 (z k)) = (n:ℝ) ^ 2 + 2 * n) := by
              have hG : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
                gaussianReal_of_var_ne_zero 0 one_ne_zero
              have hint1 : ∀ i : ℕ, Integrable (fun a : ℝ => a ^ i * gaussianPDFReal 0 1 a) := by
                intro i
                have h1 : Integrable (fun x : ℝ => x ^ i) (gaussianReal 0 1) := by
                  have := (memLp_id_gaussianReal (μ := 0) (v := 1) (i : NNReal)).integrable_norm_pow'
                  refine this.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
                  simp [norm_pow]
                rw [hG, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
                  (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h1
                refine h1.congr (ae_of_all _ fun x => ?_)
                simp only [toReal_gaussianPDF, smul_eq_mul]
                ring
              have hM : ∀ i : ℕ, ∫ a : ℝ, a ^ i * gaussianPDFReal 0 1 a =
                  iteratedDeriv i (fun t : ℝ => Real.exp (t ^ 2 / 2)) 0 := by
                intro i
                have h1 := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 1) (by simp) i
                rw [mgf_id_gaussianReal] at h1
                have e : (fun t : ℝ => Real.exp (0 * t + ((1 : NNReal) : ℝ) * t ^ 2 / 2)) =
                    fun t : ℝ => Real.exp (t ^ 2 / 2) := by
                  funext t; simp
                rw [e] at h1
                rw [h1, integral_gaussianReal_eq_integral_smul one_ne_zero]
                congr 1; funext x; simp [mul_comm]
              have hEx : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
                intro t
                have := ((hasDerivAt_pow 2 t).div_const 2).exp
                convert this using 1; push_cast; ring
              have hP : ∀ (P P' : ℝ → ℝ), (∀ t, HasDerivAt P (P' t) t) →
                  deriv (fun t => P t * Real.exp (t ^ 2 / 2)) =
                    fun t => (P' t + P t * t) * Real.exp (t ^ 2 / 2) := by
                intro P P' hPd
                funext t
                exact (((hPd t).mul (hEx t)).deriv).trans (by ring)
              have d1 : iteratedDeriv 1 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
                  fun t => t * Real.exp (t ^ 2 / 2) := by
                rw [iteratedDeriv_one]; funext t; exact (hEx t).deriv
              have d2 : iteratedDeriv 2 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
                  fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
                rw [iteratedDeriv_succ, d1, hP (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id t)]
                funext t; ring
              have d3 : iteratedDeriv 3 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
                  fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
                rw [iteratedDeriv_succ, d2, hP (fun t => 1 + t ^ 2) (fun t => 2 * t)
                  (fun t => by simpa using ((hasDerivAt_pow 2 t).const_add 1))]
                funext t; ring
              have d4 : iteratedDeriv 4 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
                  fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
                rw [iteratedDeriv_succ, d3, hP (fun t => 3 * t + t ^ 3) (fun t => 3 + 3 * t ^ 2)
                  (fun t => by
                    have h : HasDerivAt (fun t : ℝ => 3 * t + t ^ 3) (3 * 1 + ↑3 * t ^ (3 - 1)) t :=
                      ((hasDerivAt_id' t).const_mul (3 : ℝ)).add (hasDerivAt_pow 3 t)
                    exact h.congr_deriv (by norm_num))]
                funext t; ring
              have M0 : ∫ a : ℝ, a ^ 0 * gaussianPDFReal 0 1 a = 1 := by rw [hM]; simp
              have M1 : ∫ a : ℝ, a ^ 1 * gaussianPDFReal 0 1 a = 0 := by rw [hM, d1]; simp
              have M2 : ∫ a : ℝ, a ^ 2 * gaussianPDFReal 0 1 a = 1 := by rw [hM, d2]; simp
              have M3 : ∫ a : ℝ, a ^ 3 * gaussianPDFReal 0 1 a = 0 := by rw [hM, d3]; simp
              have M4 : ∫ a : ℝ, a ^ 4 * gaussianPDFReal 0 1 a = 3 := by rw [hM, d4]; simp
              have hsplit : ∀ (n : ℕ) (z : Fin (n + 1) → ℝ),
                  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 z).1 = z 0 ∧
                  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 z).2 = fun j => z j.succ := by
                intro n z
                refine ⟨rfl, ?_⟩
                funext j
                simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
              obtain ⟨G, hGdef⟩ : ∃ G : (n p q : ℕ) → ℝ × (Fin n → ℝ) → ℝ, ∀ n p q,
                  G n p q = fun x => ∑ k ∈ Finset.range (p + 1), ∑ l ∈ Finset.range (q + 1),
                    ((p.choose k : ℝ) * (q.choose l : ℝ)) * ((x.1 ^ (k + 2 * l) * gaussianPDFReal 0 1 x.1) *
                      ((∑ j, x.2 j) ^ (p - k) * (∑ j, x.2 j ^ 2) ^ (q - l) *
                        ∏ j, gaussianPDFReal 0 1 (x.2 j))) := ⟨_, fun _ _ _ => rfl⟩
              have hcomp : ∀ (n p q : ℕ) (z : Fin (n + 1) → ℝ),
                  (∑ k, z k) ^ p * (∑ k, z k ^ 2) ^ q * ∏ k, gaussianPDFReal 0 1 (z k) =
                  G n p q (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 z) := by
                intro n p q z
                obtain ⟨h1, h2⟩ := hsplit n z
                rw [hGdef]
                simp only [h1, h2]
                rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun k => z k ^ 2), Fin.prod_univ_succ,
                  add_pow, add_pow, Finset.sum_mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun l _ => ?_
                ring
              have hmp : ∀ n : ℕ, MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
                  volume volume := fun n => volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
              have key : ∀ (n p q : ℕ) (G : ℝ × (Fin n → ℝ) → ℝ),
                  (∀ z : Fin (n + 1) → ℝ, (∑ k, z k) ^ p * (∑ k, z k ^ 2) ^ q * ∏ k, gaussianPDFReal 0 1 (z k) =
                    G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 z)) →
                  (Integrable (fun z : Fin (n + 1) → ℝ =>
                    (∑ k, z k) ^ p * (∑ k, z k ^ 2) ^ q * ∏ k, gaussianPDFReal 0 1 (z k)) ↔ Integrable G) ∧
                  (∫ z : Fin (n + 1) → ℝ, (∑ k, z k) ^ p * (∑ k, z k ^ 2) ^ q * ∏ k, gaussianPDFReal 0 1 (z k))
                    = ∫ x, G x := by
                intro n p q G h
                have hf : (fun z : Fin (n + 1) → ℝ =>
                    (∑ k, z k) ^ p * (∑ k, z k ^ 2) ^ q * ∏ k, gaussianPDFReal 0 1 (z k)) =
                    fun z => G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 z) := funext h
                rw [hf]
                exact ⟨(hmp n).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _),
                  (hmp n).integral_comp' G⟩
              have hP0 : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) :=
                ⟨by simp [volume_pi]⟩
              have hInt : ∀ (n p q : ℕ), Integrable (fun z : Fin n → ℝ =>
                  (∑ k, z k) ^ p * (∑ k, z k ^ 2) ^ q * ∏ k, gaussianPDFReal 0 1 (z k)) := by
                intro n
                induction n with
                | zero =>
                  intro p q
                  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
                  exact integrable_const _
                | succ n ih =>
                  intro p q
                  refine ((key n p q _ (hcomp n p q)).1).mpr ?_
                  rw [hGdef]
                  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
                  exact ((hint1 _).mul_prod (ih _ _)).const_mul _
              have hrec : ∀ (n p q : ℕ),
                  (∫ z : Fin (n + 1) → ℝ, (∑ k, z k) ^ p * (∑ k, z k ^ 2) ^ q * ∏ k, gaussianPDFReal 0 1 (z k))
                  = ∑ k ∈ Finset.range (p + 1), ∑ l ∈ Finset.range (q + 1),
                    ((p.choose k : ℝ) * (q.choose l : ℝ)) * ((∫ a : ℝ, a ^ (k + 2 * l) * gaussianPDFReal 0 1 a) *
                      (∫ w : Fin n → ℝ, (∑ j, w j) ^ (p - k) * (∑ j, w j ^ 2) ^ (q - l) *
                        ∏ j, gaussianPDFReal 0 1 (w j))) := by
                intro n p q
                rw [(key n p q _ (hcomp n p q)).2, hGdef]
                beta_reduce
                rw [integral_finsetSum]
                · refine Finset.sum_congr rfl fun k _ => ?_
                  rw [integral_finsetSum]
                  · refine Finset.sum_congr rfl fun l _ => ?_
                    rw [integral_const_mul]
                    congr 1
                    exact integral_prod_mul (fun a : ℝ => a ^ (k + 2 * l) * gaussianPDFReal 0 1 a)
                      (fun w : Fin n → ℝ => (∑ j, w j) ^ (p - k) * (∑ j, w j ^ 2) ^ (q - l) *
                        ∏ j, gaussianPDFReal 0 1 (w j))
                  · intro l _
                    exact ((hint1 _).mul_prod (hInt n _ _)).const_mul _
                · intro k _
                  exact integrable_finsetSum _ fun l _ => ((hint1 _).mul_prod (hInt n _ _)).const_mul _
              refine ⟨hInt, ?_⟩
              obtain ⟨E, hEd⟩ : ∃ E : ℕ → ℕ → ℕ → ℝ, ∀ n p q, (∫ z : Fin n → ℝ,
                  (∑ k, z k) ^ p * (∑ k, z k ^ 2) ^ q * ∏ k, gaussianPDFReal 0 1 (z k)) = E n p q :=
                ⟨_, fun _ _ _ => rfl⟩
              obtain ⟨M, hMd⟩ : ∃ M : ℕ → ℝ, ∀ i : ℕ, (∫ a : ℝ, a ^ i * gaussianPDFReal 0 1 a) = M i :=
                ⟨_, fun _ => rfl⟩
              have hrec' : ∀ (n p q : ℕ), E (n + 1) p q = ∑ k ∈ Finset.range (p + 1),
                  ∑ l ∈ Finset.range (q + 1),
                    ((p.choose k : ℝ) * (q.choose l : ℝ)) * (M (k + 2 * l) * E n (p - k) (q - l)) := by
                intro n p q
                rw [← hEd, hrec]
                simp only [hEd, hMd]
              have hE0 : ∀ p q : ℕ, E 0 p q = 0 ^ p * 0 ^ q := by
                intro p q
                rw [← hEd]
                simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, mul_one]
                rw [integral_const]
                simp
              have M0' : M 0 = 1 := by rw [← hMd]; exact M0
              have M1' : M 1 = 0 := by rw [← hMd]; exact M1
              have M2' : M 2 = 1 := by rw [← hMd]; exact M2
              have M3' : M 3 = 0 := by rw [← hMd]; exact M3
              have M4' : M 4 = 3 := by rw [← hMd]; exact M4
              simp only [hEd]
              intro n
              induction n with
              | zero => simp [hE0]
              | succ n ih =>
                obtain ⟨h00, h10, h20, h30, h40, h01, h11, h21, h02⟩ := ih
                simp only [hrec', Finset.sum_range_succ, Finset.sum_range_zero]
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                  norm_num [Nat.choose, M0', M1', M2', M3', M4', h00, h10, h20, h30, h40, h01, h11, h21, h02] <;>
                  ring
            have hK1 : (1:ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
            have hKpos : (0:ℝ) < K := by linarith
            obtain ⟨hInt, hVal⟩ := hmom
            set J : Matrix (Fin K) (Fin K) ℝ := Matrix.of (fun _ _ => (1 : ℝ)) with hJ
            have hdet : ∀ a b : ℝ, a ≠ 0 →
                (a • (1 : Matrix (Fin K) (Fin K) ℝ) + b • J).det = a ^ (K - 1) * (a + K * b) := by
              intro a b ha
              have e : a • (1 : Matrix (Fin K) (Fin K) ℝ) + b • J = a • (1 + Matrix.replicateCol (Fin 1)
                  (fun _ : Fin K => b / a) * Matrix.replicateRow (Fin 1) (fun _ : Fin K => (1:ℝ))) := by
                ext i j
                simp [J, Matrix.replicateCol, Matrix.replicateRow, Matrix.mul_apply, Matrix.one_apply]
                split_ifs <;> field_simp <;> ring
              have h1 := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (fun _ : Fin K => b / a) (fun _ => (1:ℝ))
              rw [e, Matrix.det_smul]
              erw [h1]
              simp [dotProduct]
              obtain ⟨k, hk⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
              rw [hk]; simp [pow_succ]; field_simp
            have hmul : ∀ a b a' b' : ℝ, (a • (1 : Matrix (Fin K) (Fin K) ℝ) + b • J) * (a' • 1 + b' • J)
                = (a * a') • 1 + (a * b' + b * a' + K * b * b') • J := by
              intro a b a' b'
              ext i j
              simp [J, Matrix.mul_apply, Matrix.one_apply, add_mul, mul_add, Finset.sum_add_distrib,
                Finset.mul_sum, Finset.sum_mul]
              split_ifs <;> ring
            have hquad : ∀ (a b : ℝ) (y : Fin K → ℝ),
                y ⬝ᵥ ((a • (1 : Matrix (Fin K) (Fin K) ℝ) + b • J) *ᵥ y) = a * ∑ k, y k ^ 2 + b * (∑ k, y k) ^ 2 := by
              intro a b y
              simp [J, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.one_apply, add_mul, mul_add,
                Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, sq]
              rw [Finset.sum_comm (f := fun x i => b * (y i * y x))]
              congr 1
              · exact Finset.sum_congr rfl (fun _ _ => by ring)
              · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
            have hlik : ∀ (μ0 : ℝ) (θ' : Fin 3 → ℝ), 0 < 1 - θ' 1 → 0 < θ' 0 - θ' 2 →
                0 < θ' 0 + ((K:ℝ) - 1) * θ' 2 → ∀ x : Fin K → ℝ,
                lik K μ0 θ' x = (Real.sqrt ((2 * Real.pi) ^ K * (eta1 K θ' * eta2 θ' ^ (K - 1))))⁻¹ *
                  Real.exp (-((∑ k, x k ^ 2 - (∑ k, x k) ^ 2 / K) / eta2 θ' +
                    (∑ k, x k - K * (μ0 / Real.sqrt (1 - θ' 1))) ^ 2 / (K * eta1 K θ')) / 2) := by
              intro μ0 θ' hg hd hs x
              have hL : Lam K θ' = ((θ' 0 - θ' 2) / (1 - θ' 1)) • (1 : Matrix (Fin K) (Fin K) ℝ) +
                  (θ' 2 / (1 - θ' 1)) • J := by
                simp only [Lam, J, smul_add, smul_smul]; congr 2 <;> field_simp
              have hinv : (Lam K θ')⁻¹ = (1 / eta2 θ') • (1 : Matrix (Fin K) (Fin K) ℝ) +
                  ((1 / eta1 K θ' - 1 / eta2 θ') / K) • J := by
                apply Matrix.inv_eq_right_inv
                rw [hL, hmul]
                simp only [eta1, eta2]
                have e1 : (θ' 0 - θ' 2) / (1 - θ' 1) * (1 / ((θ' 0 - θ' 2) / (1 - θ' 1))) = 1 := by
                  field_simp
                have e2 : (θ' 0 - θ' 2) / (1 - θ' 1) * ((1 / ((θ' 0 + (↑K - 1) * θ' 2) / (1 - θ' 1)) -
                    1 / ((θ' 0 - θ' 2) / (1 - θ' 1))) / ↑K) +
                    θ' 2 / (1 - θ' 1) * (1 / ((θ' 0 - θ' 2) / (1 - θ' 1))) +
                    ↑K * (θ' 2 / (1 - θ' 1)) * ((1 / ((θ' 0 + (↑K - 1) * θ' 2) / (1 - θ' 1)) -
                    1 / ((θ' 0 - θ' 2) / (1 - θ' 1))) / ↑K) = 0 := by
                  have hs0 : θ' 0 + (↑K - 1) * θ' 2 ≠ 0 := hs.ne'
                  have hd0 := hd.ne'
                  have hg0 := hg.ne'
                  have hK0 : (K:ℝ) ≠ 0 := hKpos.ne'
                  rw [one_div_div, one_div_div]
                  generalize θ' 0 = a at *
                  generalize θ' 2 = r at *
                  generalize 1 - θ' 1 = g at *
                  have h3 : a - r + r * K ≠ 0 := by intro h; apply hs0; linarith
                  have hu : (a - r + r * K)⁻¹ * (a - r + r * K) = 1 := inv_mul_cancel₀ h3
                  field_simp
                  linear_combination (a - r) * hu
                rw [e1, e2]; simp
              have hdL : (Lam K θ').det = eta1 K θ' * eta2 θ' ^ (K - 1) := by
                rw [hL, hdet _ _ (by positivity)]
                simp only [eta1, eta2]; rw [mul_comm]; congr 1; field_simp; ring
              simp only [lik, DKFAsymptotics.gaussianPDF, hdL, hinv, hquad]
              congr 3
              have h1 : 0 < eta1 K θ' := div_pos hs hg
              have h2 : 0 < eta2 θ' := div_pos hd hg
              simp only [Pi.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
              field_simp
              ring
            have hderiv : ∀ (W A : ℝ) (S D G : ℝ → ℝ) (s1 d1 g1 t0 : ℝ), HasDerivAt S s1 t0 →
                HasDerivAt D d1 t0 → HasDerivAt G g1 t0 → 0 < S t0 → 0 < D t0 → 0 < G t0 →
                HasDerivAt (fun t => -(1/2) * (K * Real.log (2 * Real.pi) + Real.log (S t / G t) +
                    ((K:ℝ) - 1) * Real.log (D t / G t)) -
                    (W / (D t / G t) + (A - K * (μ0 / Real.sqrt (G t))) ^ 2 / (K * (S t / G t))) / 2)
                  ((-μ0 * g1 / (2 * G t0 * Real.sqrt (G t0))) * (A - K * (μ0 / Real.sqrt (G t0))) / (S t0 / G t0)
                    + (((s1 / S t0 - g1 / G t0) / 2 - (d1 / D t0 - g1 / G t0) / 2) / K) *
                      ((A - K * (μ0 / Real.sqrt (G t0))) ^ 2 / (S t0 / G t0) - K)
                    + ((d1 / D t0 - g1 / G t0) / 2) * (W / (D t0 / G t0) +
                      (A - K * (μ0 / Real.sqrt (G t0))) ^ 2 / (K * (S t0 / G t0)) - K)) t0 := by
              intro W A S D G s1 d1 g1 t0 hS hD hG hS0 hD0 hG0
              have hsq := hG.sqrt hG0.ne'
              have hq0 : 0 < Real.sqrt (G t0) := Real.sqrt_pos.2 hG0
              have h1 := (hS.div hG hG0.ne').log (div_pos hS0 hG0).ne'
              have h2 := (hD.div hG hG0.ne').log (div_pos hD0 hG0).ne'
              have hnu := (hasDerivAt_const t0 μ0).div hsq hq0.ne'
              have hY := (hasDerivAt_const t0 A).sub (hnu.const_mul (K:ℝ))
              have hQ1 := (hasDerivAt_const t0 W).div (hD.div hG hG0.ne') (div_pos hD0 hG0).ne'
              have hQ2 := (hY.pow 2).div ((hS.div hG hG0.ne').const_mul (K:ℝ))
                (mul_pos hKpos (div_pos hS0 hG0)).ne'
              have htot := ((((hasDerivAt_const t0 ((K:ℝ) * Real.log (2 * Real.pi))).add h1).add
                (h2.const_mul ((K:ℝ) - 1))).const_mul (-(1/2 : ℝ))).sub ((hQ1.add hQ2).div_const 2)
              refine htot.congr_deriv ?_
              simp only [Pi.div_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply]
              have hq := Real.sq_sqrt hG0.le
              generalize Real.sqrt (G t0) = q at *
              rw [← hq]
              generalize S t0 = S0 at *
              generalize D t0 = D0 at *
              simp only [Nat.cast_ofNat]
              have hqne : q ≠ 0 := hq0.ne'
              have hSne : S0 ≠ 0 := hS0.ne'
              have hDne : D0 ≠ 0 := hD0.ne'
              have hKne : (K:ℝ) ≠ 0 := hKpos.ne'
              simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one]
              field_simp
              ring
            have hloglik : ∀ (θ' : Fin 3 → ℝ), 0 < 1 - θ' 1 → 0 < θ' 0 - θ' 2 →
                0 < θ' 0 + ((K:ℝ) - 1) * θ' 2 → ∀ x : Fin K → ℝ,
                Real.log (lik K μ0 θ' x) = -(1/2) * (K * Real.log (2 * Real.pi) + Real.log (eta1 K θ') +
                    ((K:ℝ) - 1) * Real.log (eta2 θ')) -
                  ((∑ k, x k ^ 2 - (∑ k, x k) ^ 2 / K) / eta2 θ' +
                      (∑ k, x k - K * (μ0 / Real.sqrt (1 - θ' 1))) ^ 2 / (K * eta1 K θ')) / 2 := by
              intro θ' hg hd hs x
              have h1 : 0 < eta1 K θ' := div_pos hs hg
              have h2 : 0 < eta2 θ' := div_pos hd hg
              rw [hlik μ0 θ' hg hd hs x]
              have hX : 0 < (2 * Real.pi) ^ K * (eta1 K θ' * eta2 θ' ^ (K - 1)) := by positivity
              rw [Real.log_mul (inv_pos.2 (Real.sqrt_pos.2 hX)).ne' (Real.exp_pos _).ne', Real.log_inv,
                Real.log_sqrt hX.le, Real.log_exp, Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
                Nat.cast_sub (by omega : 1 ≤ K)]
              push_cast
              ring
            have key : ∀ θ ∈ PK K, (fisherInfo K μ0 θ).det =
                μ0 ^ 2 * ((K : ℝ) - 1) * (K : ℝ) ^ 3 /
                  (16 * (1 - θ 1) ^ 7 * eta1 K θ ^ 3 * eta2 θ ^ 2) := by
              intro θ hθ
              obtain ⟨h1, h2, h3⟩ := hθ
              have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
              have hr : 0 ≤ θ 2 := le_trans (le_max_left _ _) h1
              have hgp : 0 < θ 1 := lt_of_le_of_lt hr h2
              have hlow := le_trans (le_max_right _ _) h1
              have hKm : (0 : ℝ) < K - 1 := by linarith
              have hg1 : θ 1 < 1 := by
                rw [div_le_iff₀ hKm] at hlow
                by_contra hc
                push Not at hc
                have : (K:ℝ) * θ 1 ≤ K * θ 1 ^ 2 := by nlinarith [mul_nonneg (mul_nonneg hKpos.le hgp.le) (sub_nonneg.mpr hc)]
                nlinarith
              have hs : 0 < θ 0 + ((K : ℝ) - 1) * θ 2 := by nlinarith
              have hd : 0 < θ 0 - θ 2 := by linarith
              have hg : 0 < 1 - θ 1 := by linarith
              -- the score
              have hscore : ∀ (i : Fin 3) (x : Fin K → ℝ), score K μ0 θ i x =
                  (-μ0 * (-(Pi.single i (1:ℝ) : Fin 3 → ℝ) 1) / (2 * (1 - θ 1) * Real.sqrt (1 - θ 1))) *
                      (∑ k, x k - K * (μ0 / Real.sqrt (1 - θ 1))) / ((θ 0 + ((K:ℝ) - 1) * θ 2) / (1 - θ 1))
                    + (((((Pi.single i (1:ℝ) : Fin 3 → ℝ) 0 + ((K:ℝ) - 1) * (Pi.single i (1:ℝ) : Fin 3 → ℝ) 2) / (θ 0 + ((K:ℝ) - 1) * θ 2)
                          - (-(Pi.single i (1:ℝ) : Fin 3 → ℝ) 1) / (1 - θ 1)) / 2
                        - (((Pi.single i (1:ℝ) : Fin 3 → ℝ) 0 - (Pi.single i (1:ℝ) : Fin 3 → ℝ) 2) / (θ 0 - θ 2)
                          - (-(Pi.single i (1:ℝ) : Fin 3 → ℝ) 1) / (1 - θ 1)) / 2) / K) *
                      ((∑ k, x k - K * (μ0 / Real.sqrt (1 - θ 1))) ^ 2 / ((θ 0 + ((K:ℝ) - 1) * θ 2) / (1 - θ 1)) - K)
                    + ((((Pi.single i (1:ℝ) : Fin 3 → ℝ) 0 - (Pi.single i (1:ℝ) : Fin 3 → ℝ) 2) / (θ 0 - θ 2)
                          - (-(Pi.single i (1:ℝ) : Fin 3 → ℝ) 1) / (1 - θ 1)) / 2) *
                      ((∑ k, x k ^ 2 - (∑ k, x k) ^ 2 / K) / ((θ 0 - θ 2) / (1 - θ 1)) +
                        (∑ k, x k - K * (μ0 / Real.sqrt (1 - θ 1))) ^ 2 /
                          (K * ((θ 0 + ((K:ℝ) - 1) * θ 2) / (1 - θ 1))) - K) := by
                intro i x
                have hu : ∀ j, HasDerivAt (fun t => Function.update θ i t j) ((Pi.single i (1:ℝ) : Fin 3 → ℝ) j) (θ i) :=
                  fun j => hasDerivAt_pi.1 (hasDerivAt_update θ i (θ i)) j
                have hS := (hu 0).add ((hu 2).const_mul ((K:ℝ) - 1))
                have hD := (hu 0).sub (hu 2)
                have hG := (hu 1).const_sub (1:ℝ)
                have hS0 : 0 < Function.update θ i (θ i) 0 + ((K:ℝ) - 1) * Function.update θ i (θ i) 2 := by
                  simpa using hs
                have hD0 : 0 < Function.update θ i (θ i) 0 - Function.update θ i (θ i) 2 := by simpa using hd
                have hG0 : 0 < 1 - Function.update θ i (θ i) 1 := by simpa using hg
                have hd' := hderiv (∑ k, x k ^ 2 - (∑ k, x k) ^ 2 / K) (∑ k, x k)
                  (fun t => Function.update θ i t 0 + ((K:ℝ) - 1) * Function.update θ i t 2)
                  (fun t => Function.update θ i t 0 - Function.update θ i t 2)
                  (fun t => 1 - Function.update θ i t 1) _ _ _ (θ i) hS hD hG
                  hS0 hD0 hG0
                have hev : ∀ᶠ t in nhds (θ i), Real.log (lik K μ0 (Function.update θ i t) x) =
                    -(1/2) * (K * Real.log (2 * Real.pi) +
                      Real.log ((Function.update θ i t 0 + ((K:ℝ) - 1) * Function.update θ i t 2) /
                        (1 - Function.update θ i t 1)) +
                      ((K:ℝ) - 1) * Real.log ((Function.update θ i t 0 - Function.update θ i t 2) /
                        (1 - Function.update θ i t 1))) -
                    ((∑ k, x k ^ 2 - (∑ k, x k) ^ 2 / K) / ((Function.update θ i t 0 - Function.update θ i t 2) /
                        (1 - Function.update θ i t 1)) +
                      (∑ k, x k - K * (μ0 / Real.sqrt (1 - Function.update θ i t 1))) ^ 2 /
                        (K * ((Function.update θ i t 0 + ((K:ℝ) - 1) * Function.update θ i t 2) /
                        (1 - Function.update θ i t 1)))) / 2 := by
                  have e1 := hS.continuousAt.eventually (lt_mem_nhds hS0)
                  have e2 := hD.continuousAt.eventually (lt_mem_nhds hD0)
                  have e3 := hG.continuousAt.eventually (lt_mem_nhds hG0)
                  filter_upwards [e1, e2, e3] with t ht1 ht2 ht3
                  exact hloglik _ ht3 ht2 ht1 x
                unfold score
                rw [Filter.EventuallyEq.deriv_eq hev, hd'.deriv]
                simp only [Function.update_eq_self]
              have hη1 : 0 < (θ 0 + ((K:ℝ) - 1) * θ 2) / (1 - θ 1) := div_pos hs hg
              have hη2 : 0 < (θ 0 - θ 2) / (1 - θ 1) := div_pos hd hg
              obtain ⟨r1, hr1pos, hr1sq⟩ : ∃ r1 : ℝ, 0 < r1 ∧ r1 ^ 2 = (θ 0 + ((K:ℝ) - 1) * θ 2) / (1 - θ 1) :=
                ⟨Real.sqrt _, Real.sqrt_pos.2 hη1, Real.sq_sqrt hη1.le⟩
              obtain ⟨r2, hr2pos, hr2sq⟩ : ∃ r2 : ℝ, 0 < r2 ∧ r2 ^ 2 = (θ 0 - θ 2) / (1 - θ 1) :=
                ⟨Real.sqrt _, Real.sqrt_pos.2 hη2, Real.sq_sqrt hη2.le⟩
              set ν : ℝ := μ0 / Real.sqrt (1 - θ 1) with hν
              set b : ℝ := (r1 - r2) / K with hb
              set T : Matrix (Fin K) (Fin K) ℝ := r2 • (1 : Matrix (Fin K) (Fin K) ℝ) + b • J with hT
              set m : Fin K → ℝ := fun _ => ν with hm
              have hTdet : T.det = r2 ^ (K - 1) * r1 := by
                rw [hT, hdet _ _ hr2pos.ne']
                congr 1
                rw [hb]; field_simp; ring
              have hTz : ∀ (z : Fin K → ℝ) (k : Fin K), (T *ᵥ z + m) k = r2 * z k + (b * ∑ j, z j + ν) := by
                intro z k
                simp [hT, hm, J, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply, add_mul,
                  Finset.sum_add_distrib, ← Finset.mul_sum]
                ring
              have hA : ∀ z : Fin K → ℝ, ∑ k, (T *ᵥ z + m) k = r1 * ∑ k, z k + K * ν := by
                intro z
                simp only [hTz, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
                rw [hb]; field_simp; ring
              have hB : ∀ z : Fin K → ℝ, ∑ k, (T *ᵥ z + m) k ^ 2 = r2 ^ 2 * ∑ k, z k ^ 2 +
                  2 * r2 * (b * ∑ j, z j + ν) * ∑ k, z k + K * (b * ∑ j, z j + ν) ^ 2 := by
                intro z
                simp only [hTz, add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, mul_pow]
                ring
              have hcov : ∀ F : (Fin K → ℝ) → ℝ, Measurable F →
                  ∫ x, F x = |T.det| * ∫ z, F (T *ᵥ z + m) := by
                intro F hF
                have hTd : LinearMap.det (Matrix.toLin' T) ≠ 0 := by
                  rw [LinearMap.det_toLin', hTdet]; positivity
                have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin K → ℝ)) hTd
                rw [← integral_add_right_eq_self (μ := volume) F m]
                have e : ∫ z, F (T *ᵥ z + m) = ∫ y, F (y + m) ∂(Measure.map (Matrix.toLin' T) volume) := by
                  rw [integral_map]
                  · rfl
                  · exact (LinearMap.continuous_of_finiteDimensional _).aemeasurable
                  · exact (hF.comp (measurable_add_const m)).aestronglyMeasurable
                rw [e, hmap, integral_smul_measure, LinearMap.det_toLin', ENNReal.toReal_ofReal (abs_nonneg _),
                  smul_eq_mul, ← mul_assoc, abs_inv, mul_inv_cancel₀ (by rw [hTdet]; positivity), one_mul]
              have hgram : ∀ u v : Fin 3 → ℝ, ∫ z : Fin K → ℝ,
                  (u 0 * ∑ k, z k + u 1 * ((∑ k, z k) ^ 2 - K) + u 2 * (∑ k, z k ^ 2 - K)) *
                    (v 0 * ∑ k, z k + v 1 * ((∑ k, z k) ^ 2 - K) + v 2 * (∑ k, z k ^ 2 - K)) *
                    ∏ k, gaussianPDFReal 0 1 (z k) =
                  K * u 0 * v 0 + 2 * K ^ 2 * u 1 * v 1 + 2 * K * (u 1 * v 2 + u 2 * v 1) + 2 * K * u 2 * v 2 := by
                intro u v
                obtain ⟨h00, h10, h20, h30, h40, h01, h11, h21, h02⟩ := hVal K
                set ka : ℝ := (K:ℝ) * (u 1 + u 2) with hka
                set kb : ℝ := (K:ℝ) * (v 1 + v 2) with hkb
                have e : (fun z : Fin K → ℝ =>
                    (u 0 * ∑ k, z k + u 1 * ((∑ k, z k) ^ 2 - K) + u 2 * (∑ k, z k ^ 2 - K)) *
                    (v 0 * ∑ k, z k + v 1 * ((∑ k, z k) ^ 2 - K) + v 2 * (∑ k, z k ^ 2 - K)) *
                    ∏ k, gaussianPDFReal 0 1 (z k)) = fun z =>
                    ∑ t : Fin 9, (![u 1 * v 1, u 1 * v 2 + u 2 * v 1, u 2 * v 2, u 0 * v 1 + u 1 * v 0,
                        u 0 * v 2 + u 2 * v 0, u 0 * v 0 - u 1 * kb - v 1 * ka, -(u 2 * kb) - v 2 * ka,
                        -(u 0 * kb) - v 0 * ka, ka * kb] t) *
                      ((∑ k, z k) ^ (![4, 2, 0, 3, 1, 2, 0, 1, 0] t) * (∑ k, z k ^ 2) ^ (![0, 1, 2, 0, 1, 0, 1, 0, 0] t) *
                        ∏ k, gaussianPDFReal 0 1 (z k)) := by
                  funext z
                  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, hka, hkb]
                  ring
                rw [e, integral_finsetSum _ (fun t _ => (hInt K _ _).const_mul _)]
                simp only [integral_const_mul]
                simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
                rw [h40, h21, h02, h30, h11, h20, h01, h10, h00]
                rw [hka, hkb]
                ring
              obtain ⟨Vf, hVf⟩ : ∃ Vf : Fin 3 → (Fin K → ℝ) → ℝ, Vf = fun i x =>
                  (-μ0 * (-(Pi.single i (1:ℝ) : Fin 3 → ℝ) 1) / (2 * (1 - θ 1) * Real.sqrt (1 - θ 1))) *
                      (∑ k, x k - K * (μ0 / Real.sqrt (1 - θ 1))) / ((θ 0 + ((K:ℝ) - 1) * θ 2) / (1 - θ 1))
                    + (((((Pi.single i (1:ℝ) : Fin 3 → ℝ) 0 + ((K:ℝ) - 1) * (Pi.single i (1:ℝ) : Fin 3 → ℝ) 2) / (θ 0 + ((K:ℝ) - 1) * θ 2)
                          - (-(Pi.single i (1:ℝ) : Fin 3 → ℝ) 1) / (1 - θ 1)) / 2
                        - (((Pi.single i (1:ℝ) : Fin 3 → ℝ) 0 - (Pi.single i (1:ℝ) : Fin 3 → ℝ) 2) / (θ 0 - θ 2)
                          - (-(Pi.single i (1:ℝ) : Fin 3 → ℝ) 1) / (1 - θ 1)) / 2) / K) *
                      ((∑ k, x k - K * (μ0 / Real.sqrt (1 - θ 1))) ^ 2 / ((θ 0 + ((K:ℝ) - 1) * θ 2) / (1 - θ 1)) - K)
                    + ((((Pi.single i (1:ℝ) : Fin 3 → ℝ) 0 - (Pi.single i (1:ℝ) : Fin 3 → ℝ) 2) / (θ 0 - θ 2)
                          - (-(Pi.single i (1:ℝ) : Fin 3 → ℝ) 1) / (1 - θ 1)) / 2) *
                      ((∑ k, x k ^ 2 - (∑ k, x k) ^ 2 / K) / ((θ 0 - θ 2) / (1 - θ 1)) +
                        (∑ k, x k - K * (μ0 / Real.sqrt (1 - θ 1))) ^ 2 /
                          (K * ((θ 0 + ((K:ℝ) - 1) * θ 2) / (1 - θ 1))) - K) := ⟨_, rfl⟩
              have hscore' : ∀ i x, score K μ0 θ i x = Vf i x := by
                intro i x; rw [hVf]; exact hscore i x
              obtain ⟨Lf, hLf⟩ : ∃ Lf : (Fin K → ℝ) → ℝ, Lf = fun x =>
                  (Real.sqrt ((2 * Real.pi) ^ K * (eta1 K θ * eta2 θ ^ (K - 1))))⁻¹ *
                    Real.exp (-((∑ k, x k ^ 2 - (∑ k, x k) ^ 2 / K) / eta2 θ +
                      (∑ k, x k - K * (μ0 / Real.sqrt (1 - θ 1))) ^ 2 / (K * eta1 K θ)) / 2) := ⟨_, rfl⟩
              have hlik' : ∀ x, lik K μ0 θ x = Lf x := by
                intro x; rw [hLf]; exact hlik μ0 θ hg hd hs x
              obtain ⟨cf, hcf⟩ : ∃ cf : Fin 3 → Fin 3 → ℝ, cf = fun a i =>
                  ![(-μ0 * (-(Pi.single i (1:ℝ) : Fin 3 → ℝ) 1) / (2 * (1 - θ 1) * Real.sqrt (1 - θ 1))) * r1 /
                      ((θ 0 + ((K:ℝ) - 1) * θ 2) / (1 - θ 1)),
                    ((((Pi.single i (1:ℝ) : Fin 3 → ℝ) 0 + ((K:ℝ) - 1) * (Pi.single i (1:ℝ) : Fin 3 → ℝ) 2) / (θ 0 + ((K:ℝ) - 1) * θ 2)
                            - (-(Pi.single i (1:ℝ) : Fin 3 → ℝ) 1) / (1 - θ 1)) / 2
                          - (((Pi.single i (1:ℝ) : Fin 3 → ℝ) 0 - (Pi.single i (1:ℝ) : Fin 3 → ℝ) 2) / (θ 0 - θ 2)
                            - (-(Pi.single i (1:ℝ) : Fin 3 → ℝ) 1) / (1 - θ 1)) / 2) / K,
                    (((Pi.single i (1:ℝ) : Fin 3 → ℝ) 0 - (Pi.single i (1:ℝ) : Fin 3 → ℝ) 2) / (θ 0 - θ 2)
                            - (-(Pi.single i (1:ℝ) : Fin 3 → ℝ) 1) / (1 - θ 1)) / 2] a := ⟨_, rfl⟩
              have hV : ∀ (i : Fin 3) (z : Fin K → ℝ), Vf i (T *ᵥ z + m) =
                  cf 0 i * ∑ k, z k + cf 1 i * ((∑ k, z k) ^ 2 - K) + cf 2 i * (∑ k, z k ^ 2 - K) := by
                intro i z
                rw [hVf, hcf]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                  Matrix.tail_cons]
                rw [hA, hB, ← hr1sq, ← hr2sq, hb, hν]
                have hq : 0 < Real.sqrt (1 - θ 1) := Real.sqrt_pos.2 hg
                have hsne := hs.ne'
                have hdne := hd.ne'
                have hgne := hg.ne'
                have hKne := hKpos.ne'
                have hr1ne := hr1pos.ne'
                have hr2ne := hr2pos.ne'
                have hqne := hq.ne'
                field_simp
                ring
              have hphi : ∀ z : Fin K → ℝ, |T.det| * Lf (T *ᵥ z + m) = ∏ k, gaussianPDFReal 0 1 (z k) := by
                intro z
                have hQ : (∑ k, (T *ᵥ z + m) k ^ 2 - (∑ k, (T *ᵥ z + m) k) ^ 2 / K) / eta2 θ +
                    (∑ k, (T *ᵥ z + m) k - K * (μ0 / Real.sqrt (1 - θ 1))) ^ 2 / (K * eta1 K θ) = ∑ k, z k ^ 2 := by
                  simp only [eta1, eta2]
                  rw [hA, hB, ← hr1sq, ← hr2sq, hb, hν]
                  have hKne := hKpos.ne'
                  have hr1ne := hr1pos.ne'
                  have hr2ne := hr2pos.ne'
                  field_simp
                  ring
                have hsq : Real.sqrt ((2 * Real.pi) ^ K * (eta1 K θ * eta2 θ ^ (K - 1))) =
                    Real.sqrt (2 * Real.pi) ^ K * r1 * r2 ^ (K - 1) := by
                  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 * Real.pi) ^ K * r1 * r2 ^ (K - 1))]
                  congr 1
                  have e : (Real.sqrt (2 * Real.pi) ^ K * r1 * r2 ^ (K - 1)) ^ 2 =
                      (Real.sqrt (2 * Real.pi) ^ 2) ^ K * r1 ^ 2 * (r2 ^ 2) ^ (K - 1) := by ring
                  rw [e, Real.sq_sqrt (by positivity), hr1sq, hr2sq]
                  simp only [eta1, eta2]
                  ring
                rw [hLf]
                simp only []
                rw [hQ, hsq, hTdet, abs_of_pos (by positivity)]
                simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
                rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.card_univ, Fintype.card_fin]
                have e2 : ∑ k, -z k ^ 2 / 2 = -(∑ k, z k ^ 2) / 2 := by
                  rw [← Finset.sum_neg_distrib, Finset.sum_div]
                rw [e2]
                have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
                have hr1ne := hr1pos.ne'
                have hr2ne := hr2pos.ne'
                field_simp
                rw [← mul_pow, mul_one_div_cancel this.ne', one_pow]
              have hF : ∀ i j, fisherInfo K μ0 θ i j = K * cf 0 i * cf 0 j + 2 * K ^ 2 * cf 1 i * cf 1 j +
                  2 * K * (cf 1 i * cf 2 j + cf 2 i * cf 1 j) + 2 * K * cf 2 i * cf 2 j := by
                intro i j
                have e1 : fisherInfo K μ0 θ i j = ∫ x, Vf i x * Vf j x * Lf x := by
                  show ∫ x, _ = _
                  congr 1
                  funext x
                  rw [hscore' i x, hscore' j x, hlik' x]
                have hmeas : Measurable (fun x => Vf i x * Vf j x * Lf x) := by
                  rw [hVf, hLf]
                  fun_prop
                rw [e1, hcov _ hmeas, ← integral_const_mul]
                have e2 : (fun z : Fin K → ℝ => |T.det| * (Vf i (T *ᵥ z + m) * Vf j (T *ᵥ z + m) * Lf (T *ᵥ z + m))) =
                    fun z => (cf 0 i * ∑ k, z k + cf 1 i * ((∑ k, z k) ^ 2 - K) + cf 2 i * (∑ k, z k ^ 2 - K)) *
                      (cf 0 j * ∑ k, z k + cf 1 j * ((∑ k, z k) ^ 2 - K) + cf 2 j * (∑ k, z k ^ 2 - K)) *
                      ∏ k, gaussianPDFReal 0 1 (z k) := by
                  funext z
                  rw [← hphi z, hV i z, hV j z]
                  ring
                rw [e2]
                exact hgram (fun a => cf a i) (fun a => cf a j)
              have hFm : fisherInfo K μ0 θ = (Matrix.of fun a i => cf a i)ᵀ *
                  !![(K:ℝ), 0, 0; 0, 2 * K ^ 2, 2 * K; 0, 2 * K, 2 * K] * Matrix.of (fun a i => cf a i) := by
                ext i j
                rw [hF]
                simp [Matrix.mul_apply, Fin.sum_univ_three]
                ring
              rw [hFm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_three,
                Matrix.det_fin_three]
              rw [hcf]
              simp [Pi.single_apply]
              simp only [eta1, eta2]
              have hq := Real.sq_sqrt hg.le
              have hqpos : 0 < Real.sqrt (1 - θ 1) := Real.sqrt_pos.2 hg
              generalize Real.sqrt (1 - θ 1) = q at hq hqpos ⊢
              generalize θ 0 + ((K:ℝ) - 1) * θ 2 = S at hr1sq hs ⊢
              generalize θ 0 - θ 2 = D at hd ⊢
              generalize 1 - θ 1 = G at hq hr1sq hg ⊢
              subst hq
              obtain rfl : S = r1 ^ 2 * q ^ 2 := by
                field_simp at hr1sq; linarith
              have hqne := hqpos.ne'
              have hr1ne := hr1pos.ne'
              have hDne := hd.ne'
              have hKne := hKpos.ne'
              field_simp
              ring
            constructor
            · intro h θ hθ
              have h0 : μ0 = 0 := (hcdf μ0).1 h
              rw [key θ hθ, h0]
              simp
            · intro h
              have h0 : μ0 ≠ 0 := fun h0 => h ((hcdf μ0).2 h0)
              have hK1' : (0:ℝ) < (K:ℝ) - 1 := by
                have : (2:ℝ) ≤ K := by exact_mod_cast hK
                linarith
              refine ⟨|μ0| * Real.sqrt (((K:ℝ) - 1) * (K:ℝ) ^ 3) / 4, by positivity, ?_⟩
              intro θ hθ
              rw [key θ hθ]
              obtain ⟨h1, h2, h3⟩ := hθ
              have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
              have hr : 0 ≤ θ 2 := le_trans (le_max_left _ _) h1
              have hgp : 0 < θ 1 := lt_of_le_of_lt hr h2
              have hlow := le_trans (le_max_right _ _) h1
              have hKm : (0 : ℝ) < K - 1 := by linarith
              have hg1 : θ 1 < 1 := by
                rw [div_le_iff₀ hKm] at hlow
                by_contra hc
                push Not at hc
                have : (K:ℝ) * θ 1 ≤ K * θ 1 ^ 2 := by nlinarith [mul_nonneg (mul_nonneg hKpos.le hgp.le) (sub_nonneg.mpr hc)]
                nlinarith
              have hs : 0 < θ 0 + ((K : ℝ) - 1) * θ 2 := by nlinarith
              have hd : 0 < θ 0 - θ 2 := by linarith
              have hg : 0 < 1 - θ 1 := by linarith
              have he1 : 0 < eta1 K θ := div_pos hs hg
              have he2 : 0 < eta2 θ := div_pos hd hg
              unfold prior
              have e1 : eta1 K θ ^ (-(1 + 1 / 2 : ℝ)) = (eta1 K θ * Real.sqrt (eta1 K θ))⁻¹ := by
                rw [Real.rpow_neg he1.le, Real.rpow_add he1, Real.rpow_one, ← Real.sqrt_eq_rpow]
              have e2 : eta2 θ ^ (-(1 / 2 + 1 / 2 : ℝ)) = (eta2 θ)⁻¹ := by
                norm_num [Real.rpow_neg_one]
              have e3 : (1 - θ 1) ^ (-(1 + 5 / 2 : ℝ)) = ((1 - θ 1) ^ 3 * Real.sqrt (1 - θ 1))⁻¹ := by
                rw [Real.rpow_neg hg.le, show (1 + 5 / 2 : ℝ) = ((3:ℕ):ℝ) + 1 / 2 by norm_num,
                  Real.rpow_add hg, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
              rw [e1, e2, e3]
              have hpos : 0 ≤ |μ0| * Real.sqrt (((K:ℝ) - 1) * (K:ℝ) ^ 3) / 4 *
                  ((eta1 K θ * Real.sqrt (eta1 K θ))⁻¹ * (eta2 θ)⁻¹ * ((1 - θ 1) ^ 3 * Real.sqrt (1 - θ 1))⁻¹) := by
                positivity
              rw [← Real.sqrt_sq hpos]
              congr 1
              have ha := Real.sq_sqrt he1.le
              have hq := Real.sq_sqrt hg.le
              have hw := Real.sq_sqrt (by positivity : (0:ℝ) ≤ ((K:ℝ) - 1) * (K:ℝ) ^ 3)
              have hapos := Real.sqrt_pos.2 he1
              have hqpos := Real.sqrt_pos.2 hg
              have hm := sq_abs μ0
              generalize Real.sqrt (eta1 K θ) = a at ha hapos ⊢
              generalize Real.sqrt (1 - θ 1) = q at hq hqpos ⊢
              generalize Real.sqrt (((K:ℝ) - 1) * (K:ℝ) ^ 3) = w at hw ⊢
              generalize |μ0| = am at hm ⊢
              generalize eta1 K θ = E1 at ha he1 ⊢
              generalize 1 - θ 1 = G at hq hg ⊢
              subst ha hq
              have := hapos.ne'
              have := hqpos.ne'
              have := he2.ne'
              have hmm : am ^ 2 * w ^ 2 = μ0 ^ 2 * (((K:ℝ) - 1) * (K:ℝ) ^ 3) := by rw [hm, hw]
              field_simp
              linear_combination (-(16:ℝ)) * hmm
