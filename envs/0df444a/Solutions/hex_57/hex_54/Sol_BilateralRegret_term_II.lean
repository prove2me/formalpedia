-- Prove2me | solution 1 for BilateralRegret.term_II
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T16:27:43.163863+00:00
-- url     : https://prove2.me/submissions/46982c53-974f-466d-b400-2807c98b9f13

import Mathlib
import Definitions.hex_ec.hex_e1.Def_BilateralRegret_sbPrice

open MeasureTheory Set ProbabilityTheory

namespace BilateralRegretTermII

open BilateralRegret

instance unif_isProb : IsProbabilityMeasure unif := by
  constructor
  simp [unif, Real.volume_Icc]

lemma ind_meas {α : Type*} [MeasurableSpace α] {p : α → Prop} (hp : MeasurableSet {a | p a}) :
    Measurable (fun a => ind (p a)) := by
  classical
  unfold ind
  exact Measurable.ite hp measurable_const measurable_const

lemma abs_ind (P : Prop) : |ind P| ≤ 1 := by
  unfold ind; split_ifs <;> simp

lemma abs_ind_mul (P Q : Prop) : |ind P * ind Q| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_ind P, abs_ind Q, abs_nonneg (ind P), abs_nonneg (ind Q)]

lemma bdd_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (F : α → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ a, |F a| ≤ C) : Integrable F μ :=
  Integrable.of_bound (C := C) hF.aestronglyMeasurable (ae_of_all _ fun a => by
    rw [Real.norm_eq_abs]; exact hC a)

lemma pi_marg {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {T : ℕ}
    (t : Fin T) (f : α → ℝ) (hf : Measurable f) :
    ∫ ω, f (ω t) ∂(Measure.pi fun _ : Fin T => μ) = ∫ x, f x ∂μ := by
  conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin T => μ) t).map_eq]
  rw [integral_map (measurable_pi_apply t).aemeasurable hf.aestronglyMeasurable]

lemma pi_indep {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {T : ℕ}
    (s t : Fin T) (hst : s ≠ t) (f h : α → ℝ) (hf : Measurable f) (hh : Measurable h) :
    ∫ ω, f (ω t) * h (ω s) ∂(Measure.pi fun _ : Fin T => μ) = (∫ x, f x ∂μ) * ∫ x, h x ∂μ := by
  have hind := (iIndepFun_pi (μ := fun _ : Fin T => μ) (X := fun _ => id)
    (fun _ => aemeasurable_id)).indepFun hst.symm
  exact (hind.integral_fun_comp_mul_comp (measurable_pi_apply t).aemeasurable
    (measurable_pi_apply s).aemeasurable hf.aestronglyMeasurable hh.aestronglyMeasurable).trans
    (congrArg₂ _ (pi_marg μ t f hf) (pi_marg μ s h hh))

lemma term_int (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] {T : ℕ} (s t : Fin T)
    (f : ℝ × ℝ → ℝ) (g : (ℝ × ℝ) × ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ y, |g y| ≤ 1) :
    Integrable (fun ω : (Fin T → ℝ × ℝ) × (Fin T → ℝ) => f (ω.1 t) * g (ω.1 s, ω.2 s))
      ((Measure.pi fun _ : Fin T => μ).prod (Measure.pi fun _ : Fin T => unif)) := by
  refine bdd_integrable _ _ (by fun_prop) 1 fun ω => ?_
  rw [abs_mul]
  nlinarith [hfb (ω.1 t), hgb (ω.1 s, ω.2 s), abs_nonneg (f (ω.1 t)),
    abs_nonneg (g (ω.1 s, ω.2 s))]

lemma round_indep (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] {T : ℕ} (s t : Fin T)
    (hst : s ≠ t) (f : ℝ × ℝ → ℝ) (g : (ℝ × ℝ) × ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ y, |g y| ≤ 1) :
    ∫ ω, f (ω.1 t) * g (ω.1 s, ω.2 s)
        ∂((Measure.pi fun _ : Fin T => μ).prod (Measure.pi fun _ : Fin T => unif))
      = (∫ x, f x ∂μ) * ∫ x, (∫ u, g (x, u) ∂unif) ∂μ := by
  have hint : Integrable (fun ω : (Fin T → ℝ × ℝ) × (Fin T → ℝ) => f (ω.1 t) * g (ω.1 s, ω.2 s))
      ((Measure.pi fun _ : Fin T => μ).prod (Measure.pi fun _ : Fin T => unif)) := by
    refine bdd_integrable _ _ (by fun_prop) 1 fun ω => ?_
    rw [abs_mul]
    nlinarith [hfb (ω.1 t), hgb (ω.1 s, ω.2 s), abs_nonneg (f (ω.1 t)),
      abs_nonneg (g (ω.1 s, ω.2 s))]
  rw [integral_prod _ hint]
  simp only [integral_const_mul]
  have hh : Measurable (fun x : ℝ × ℝ => ∫ u, g (x, u) ∂unif) :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := unif)).measurable
  have inner : ∀ x : Fin T → ℝ × ℝ, ∫ y, g (x s, y s) ∂(Measure.pi fun _ : Fin T => unif)
      = ∫ u, g (x s, u) ∂unif := fun x => pi_marg unif s (fun u => g (x s, u)) (by fun_prop)
  simp_rw [inner]
  exact pi_indep μ s t hst f (fun x => ∫ u, g (x, u) ∂unif) hf hh

lemma ZH_eq (T₀ K T : ℕ) (hT : T₀ ≤ T) (ω : Scenario T) (t : Fin T) (k : Fin K) :
    ZH T₀ K T ω t k = ∑ i : Fin T₀, (1 / (T₀ : ℝ)) *
      (ind ((ω.1 t).1 ≤ grid K k) * (ind (grid K k ≤ ω.2 ⟨i, lt_of_lt_of_le i.2 hT⟩)
          * ind (ω.2 ⟨i, lt_of_lt_of_le i.2 hT⟩ ≤ (ω.1 ⟨i, lt_of_lt_of_le i.2 hT⟩).2))
        + ind (grid K k ≤ (ω.1 t).2) * (ind ((ω.1 ⟨i, lt_of_lt_of_le i.2 hT⟩).1
          ≤ ω.2 ⟨i, lt_of_lt_of_le i.2 hT⟩) * ind (ω.2 ⟨i, lt_of_lt_of_le i.2 hT⟩ ≤ grid K k))) := by
  simp only [ZH, Zfun, HF, HG, Fhat, Ghat, sellerVal, buyerVal]
  rw [Finset.sum_range, Finset.sum_range, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [extendSeq, dif_pos (lt_of_lt_of_le i.2 hT), sellerVal, buyerVal, unifDraw]
  ring

lemma phi_eq (q b : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ u, ind (q ≤ u) * ind (u ≤ b) ∂unif = (b - q) * ind (q ≤ b) := by
  have e : (fun u => ind (q ≤ u) * ind (u ≤ b)) = (Icc q b).indicator 1 := by
    funext u; simp only [ind, Set.indicator, Set.mem_Icc, Pi.one_apply]; split_ifs <;> simp_all
  rw [e, integral_indicator_one measurableSet_Icc, unif, measureReal_restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc hq.1 hb.2), Real.volume_real_Icc]
  simp only [ind]; split_ifs with h
  · simp [h]
  · rw [not_le] at h; simp [h.le]

lemma psi_eq (q s : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ u, ind (s ≤ u) * ind (u ≤ q) ∂unif = (q - s) * ind (s ≤ q) := phi_eq s q hs hq

lemma gft_split (q s b : ℝ) :
    GFT q s b = ind (s ≤ q) * ((b - q) * ind (q ≤ b)) + ind (q ≤ b) * ((q - s) * ind (s ≤ q)) := by
  simp only [GFT, ind]; split_ifs <;> first | (exfalso; tauto) | ring

lemma grid_mem (K : ℕ) (k : Fin K) : grid K k ∈ Icc (0 : ℝ) 1 := by
  have hk : (k : ℝ) + 1 ≤ K := by exact_mod_cast k.2
  refine ⟨by unfold grid; positivity, ?_⟩
  unfold grid
  rw [div_le_one (by positivity)]; linarith

lemma round_marg (μS μB : Measure ℝ) [IsProbabilityMeasure μS] [IsProbabilityMeasure μB]
    (T : ℕ) (t : Fin T) (p : ℝ) :
    ∫ ω, GFT p (sellerVal ω t) (buyerVal ω t) ∂(scenario μS μB T)
      = ∫ x, GFT p x.1 x.2 ∂(μS.prod μB) := by
  have hm : Measurable (fun ω : Scenario T => ω.1 t) := (measurable_pi_apply t).comp measurable_fst
  have hmap : (scenario μS μB T).map (fun ω : Scenario T => ω.1 t) = μS.prod μB := by
    rw [show (fun ω : Scenario T => ω.1 t) = (fun f : Fin T → ℝ × ℝ => f t) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply t) measurable_fst, scenario, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact (measurePreserving_eval (fun _ : Fin T => μS.prod μB) t).map_eq
  rw [← hmap, integral_map hm.aemeasurable]
  · rfl
  · have : Measurable (fun x : ℝ × ℝ => GFT p x.1 x.2) := by
      unfold GFT
      exact (measurable_snd.sub measurable_fst).mul (ind_meas
        ((measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_le measurable_const measurable_snd)))
    exact this.aestronglyMeasurable

end BilateralRegretTermII

open MeasureTheory BilateralRegret BilateralRegretTermII in
theorem solution (μS μB : Measure ℝ) [IsProbabilityMeasure μS] [IsProbabilityMeasure μB]
    (hS : μS (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hB : μB (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (T₀ K T : ℕ) (hT₀ : 1 ≤ T₀) (hK : 1 ≤ K) (hT : T₀ ≤ T) :
    ∀ k : Fin K,
      (∀ t ∈ banditRounds T₀ T,
        ∫ ω, ZH T₀ K T ω t k ∂(scenario μS μB T)
          = ∫ ω, GFT (grid K k) (sellerVal ω t) (buyerVal ω t) ∂(scenario μS μB T)) ∧
      ∑ t ∈ banditRounds T₀ T,
        ((∫ ω, GFT (grid K k) (sellerVal ω t) (buyerVal ω t) ∂(scenario μS μB T))
          - ∫ ω, ZH T₀ K T ω t k ∂(scenario μS μB T)) = 0 := by
  intro k
  have main : ∀ t ∈ banditRounds T₀ T,
      ∫ ω, ZH T₀ K T ω t k ∂(scenario μS μB T)
        = ∫ ω, GFT (grid K k) (sellerVal ω t) (buyerVal ω t) ∂(scenario μS μB T) := by
    intro t ht
    have htT : T₀ ≤ (t : ℕ) := (Finset.mem_filter.mp ht).2
    set q := grid K k with hqdef
    have hq := grid_mem K k
    set μ := μS.prod μB with hμ
    have m1 : Measurable (fun x : ℝ × ℝ => ind (x.1 ≤ q)) :=
      ind_meas (measurableSet_le measurable_fst measurable_const)
    have m2 : Measurable (fun x : ℝ × ℝ => ind (q ≤ x.2)) :=
      ind_meas (measurableSet_le measurable_const measurable_snd)
    have n1 : Measurable (fun y : (ℝ × ℝ) × ℝ => ind (q ≤ y.2) * ind (y.2 ≤ y.1.2)) :=
      (ind_meas (measurableSet_le measurable_const measurable_snd)).mul
        (ind_meas (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)))
    have n2 : Measurable (fun y : (ℝ × ℝ) × ℝ => ind (y.1.1 ≤ y.2) * ind (y.2 ≤ q)) :=
      (ind_meas (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd)).mul
        (ind_meas (measurableSet_le measurable_snd measurable_const))
    set φ : ℝ → ℝ := fun b => ∫ u, ind (q ≤ u) * ind (u ≤ b) ∂unif with hφ
    set ψ : ℝ → ℝ := fun a => ∫ u, ind (a ≤ u) * ind (u ≤ q) ∂unif with hψ
    set c1 := (∫ x, ind (x.1 ≤ q) ∂μ) * ∫ x, φ x.2 ∂μ with hc1
    set c2 := (∫ x, ind (q ≤ x.2) ∂μ) * ∫ x, ψ x.1 ∂μ with hc2
    have hterm : ∀ i : Fin T₀, ∫ ω, (1 / (T₀ : ℝ)) *
        (ind ((ω.1 t).1 ≤ q) * (ind (q ≤ ω.2 ⟨i, lt_of_lt_of_le i.2 hT⟩)
          * ind (ω.2 ⟨i, lt_of_lt_of_le i.2 hT⟩ ≤ (ω.1 ⟨i, lt_of_lt_of_le i.2 hT⟩).2))
        + ind (q ≤ (ω.1 t).2) * (ind ((ω.1 ⟨i, lt_of_lt_of_le i.2 hT⟩).1
          ≤ ω.2 ⟨i, lt_of_lt_of_le i.2 hT⟩) * ind (ω.2 ⟨i, lt_of_lt_of_le i.2 hT⟩ ≤ q)))
        ∂(scenario μS μB T) = (1 / (T₀ : ℝ)) * (c1 + c2) := by
      intro i
      set s : Fin T := ⟨i, lt_of_lt_of_le i.2 hT⟩
      have hst : s ≠ t := by
        intro h; have := congrArg Fin.val h; simp only [s] at this; omega
      have i1 := term_int μ s t _ _ m1 n1 (fun _ => abs_ind _) (fun _ => abs_ind_mul _ _)
      have i2 := term_int μ s t _ _ m2 n2 (fun _ => abs_ind _) (fun _ => abs_ind_mul _ _)
      have e1 := round_indep μ s t hst _ _ m1 n1 (fun _ => abs_ind _) (fun _ => abs_ind_mul _ _)
      have e2 := round_indep μ s t hst _ _ m2 n2 (fun _ => abs_ind _) (fun _ => abs_ind_mul _ _)
      rw [integral_const_mul, scenario, integral_add i1 i2, e1, e2]
    have hZ : ∫ ω, ZH T₀ K T ω t k ∂(scenario μS μB T) = c1 + c2 := by
      simp_rw [ZH_eq T₀ K T hT _ t k]
      rw [integral_finsetSum]
      · refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : (T₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : T₀ ≠ 0)
        field_simp
      · intro i _
        set s : Fin T := ⟨i, lt_of_lt_of_le i.2 hT⟩
        have i1 := term_int μ s t _ _ m1 n1 (fun _ => abs_ind _) (fun _ => abs_ind_mul _ _)
        have i2 := term_int μ s t _ _ m2 n2 (fun _ => abs_ind _) (fun _ => abs_ind_mul _ _)
        exact (i1.add i2).const_mul _
    have hφm : Measurable φ :=
      (((ind_meas (measurableSet_le measurable_const measurable_snd)).mul (ind_meas
        (measurableSet_le measurable_snd measurable_fst))).stronglyMeasurable.integral_prod_right'
        (ν := unif) (f := fun y : ℝ × ℝ => ind (q ≤ y.2) * ind (y.2 ≤ y.1))).measurable
    have hψm : Measurable ψ :=
      (((ind_meas (measurableSet_le measurable_fst measurable_snd)).mul (ind_meas
        (measurableSet_le measurable_snd measurable_const))).stronglyMeasurable.integral_prod_right'
        (ν := unif) (f := fun y : ℝ × ℝ => ind (y.1 ≤ y.2) * ind (y.2 ≤ q))).measurable
    have hφb : ∀ b, |φ b| ≤ 1 := fun b => by
      have := norm_integral_le_of_norm_le_const (μ := unif) (C := 1)
        (f := fun u => ind (q ≤ u) * ind (u ≤ b)) (ae_of_all _ fun u => abs_ind_mul _ _)
      simpa using this
    have hψb : ∀ a, |ψ a| ≤ 1 := fun a => by
      have := norm_integral_le_of_norm_le_const (μ := unif) (C := 1)
        (f := fun u => ind (a ≤ u) * ind (u ≤ q)) (ae_of_all _ fun u => abs_ind_mul _ _)
      simpa using this
    have hae : ∀ᵐ x ∂μ, GFT q x.1 x.2 = ind (x.1 ≤ q) * φ x.2 + ψ x.1 * ind (q ≤ x.2) := by
      have aS : ∀ᵐ x ∂μS, x ∈ Icc (0 : ℝ) 1 :=
        measure_eq_zero_iff_ae_notMem.mp hS |>.mono fun x hx => by simpa using hx
      have aB : ∀ᵐ x ∂μB, x ∈ Icc (0 : ℝ) 1 :=
        measure_eq_zero_iff_ae_notMem.mp hB |>.mono fun x hx => by simpa using hx
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae aS,
        Measure.quasiMeasurePreserving_snd.ae aB] with x h1 h2
      rw [gft_split, hφ, hψ]
      simp only
      rw [phi_eq q x.2 hq h2, psi_eq q x.1 hq h1]
      ring
    rw [round_marg, integral_congr_ae hae, integral_add]
    · rw [integral_prod_mul (fun a => ind (a ≤ q)) φ,
        integral_prod_mul ψ (fun b => ind (q ≤ b)), hZ, hc1, hc2]
      have f1 := integral_fun_fst (μ := μS) (ν := μB) (fun a => ind (a ≤ q))
      have f2 := integral_fun_snd (μ := μS) (ν := μB) φ
      have f3 := integral_fun_snd (μ := μS) (ν := μB) (fun b => ind (q ≤ b))
      have f4 := integral_fun_fst (μ := μS) (ν := μB) ψ
      simp only [probReal_univ, one_smul] at f1 f2 f3 f4
      rw [hμ, f1, f2, f3, f4]
      ring
    · exact bdd_integrable _ _ (m1.mul (hφm.comp measurable_snd)) 1 fun x => by
        rw [abs_mul]; nlinarith [abs_ind (x.1 ≤ q), hφb x.2, abs_nonneg (ind (x.1 ≤ q)),
          abs_nonneg (φ x.2)]
    · exact bdd_integrable _ _ ((hψm.comp measurable_fst).mul m2) 1 fun x => by
        rw [abs_mul]; nlinarith [abs_ind (q ≤ x.2), hψb x.1, abs_nonneg (ind (q ≤ x.2)),
          abs_nonneg (ψ x.1)]
  refine ⟨main, Finset.sum_eq_zero fun t ht => ?_⟩
  rw [main t ht, sub_self]
