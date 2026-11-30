-- Prove2me | solution 1 for NonlinearICAAux.variability_almost_surely
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:58:44.754427+00:00
-- url     : https://prove2.me/submissions/488d1f98-654e-4c7d-a97e-f4318dda37dc

import Mathlib
import Definitions.hex_79.hex_2f.Def_NonlinearICAAux_Basic

open MeasureTheory
open scoped ENNReal

namespace NonlinearICAAux

theorem _root_.solution {n m k : ℕ} (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
    (q : Fin n → ℝ → (Fin m → ℝ) → ℝ) (f : (Fin n → ℝ) ≃ (Fin n → ℝ))
    (hM : IsAuxICAModel μ q f) (hq : ∀ i u, ContDiff ℝ 2 (fun s => q i s u)) (hk : 1 < k)
    (Q : Fin n → ℝ → ℝ) (Z : Fin n → (Fin m → ℝ) → ℝ) (qt : Fin n → Fin k → ℝ → ℝ)
    (lam : Fin n → Fin k → (Fin m → ℝ) → ℝ)
    (hce : ∀ i, IsCondExpWith q i (Q i) (Z i) (qt i) (lam i))
    (hqt : ∀ i j, ContDiff ℝ 2 (qt i j))
    (hprop : ∀ (i : Fin n) (s : ℝ),
      Submodule.span ℝ (Set.range fun j : Fin k => ![deriv (qt i j) s, iteratedDeriv 2 (qt i j) s]) = ⊤)
    (hlam : Measurable (lamVec lam)) (hac : μ.map (lamVec lam) ≪ volume) :
    (∀ y : Fin n → ℝ, ∀ᵐ us ∂(Measure.pi fun _ : Fin (2 * n + 1) => μ),
      LinearIndependent ℝ (fun l : Fin (2 * n) => wVec q y (us l.succ) - wVec q y (us 0))) ∧
    Variability q := by
  classical
  let C : Fin n → (Fin m → ℝ) → ℝ := fun i u => ∫ t, Real.exp (q i t u)
  have hC : ∀ i u, C i u ≠ 0 := by
    intro i u h0
    have hcm0 := (hce i).2.2.2 u 0
    unfold condMarginal at hcm0
    change Real.exp (q i 0 u) / C i u = _ at hcm0
    rw [h0, div_zero] at hcm0
    have hpos : 0 < Q i 0 / Z i u * Real.exp (∑ j, qt i j 0 * lam i j u) :=
      mul_pos (div_pos ((hce i).1 0) ((hce i).2.1 u)) (Real.exp_pos _)
    exact (ne_of_gt hpos) hcm0.symm
  have hexp : ∀ i u s, q i s u =
      (∑ j, qt i j s * lam i j u) + Real.log (Q i s) + (Real.log (C i u) - Real.log (Z i u)) := by
    intro i u s
    have hcm := congr_arg Real.log ((hce i).2.2.2 u s)
    unfold condMarginal at hcm
    change Real.log (Real.exp (q i s u) / C i u) = _ at hcm
    have hQ : Q i s ≠ 0 := ne_of_gt ((hce i).1 s)
    have hZ : Z i u ≠ 0 := ne_of_gt ((hce i).2.1 u)
    rw [Real.log_div (Real.exp_ne_zero _) (hC i u), Real.log_exp,
        Real.log_mul (div_ne_zero hQ hZ) (Real.exp_ne_zero _),
        Real.log_div hQ hZ, Real.log_exp] at hcm
    linarith
  have hsub (i : Fin n) (u b : Fin m → ℝ) (s : ℝ) : q i s u - q i s b =
      (∑ j, qt i j s * (lam i j u - lam i j b)) +
      ((Real.log (C i u) - Real.log (Z i u)) - (Real.log (C i b) - Real.log (Z i b))) := by
    rw [hexp i u, hexp i b]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  suffices aeBasis : ∀ y : Fin n → ℝ, ∀ᵐ us ∂(Measure.pi fun _ : Fin (2 * n + 1) => μ),
      LinearIndependent ℝ (fun l : Fin (2 * n) => wVec q y (us l.succ) - wVec q y (us 0)) by
    refine ⟨aeBasis, fun y => ?_⟩
    obtain ⟨us, hus⟩ := (aeBasis y).exists
    exact ⟨us 0, fun l => us l.succ, hus⟩
  intro y
  let T : (Fin n × Fin k → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) := {
    toFun := fun c => Sum.elim (fun i => ∑ j, deriv (qt i j) (y i) * c (i,j))
      (fun i => ∑ j, iteratedDeriv 2 (qt i j) (y i) * c (i,j))
    map_add' := by intro a b; ext (i | i) <;> simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by intro a b; ext (i | i) <;> simp [Finset.mul_sum, mul_left_comm] }
  let S (i : Fin n) : (Fin k → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    ∑ j : Fin k, (LinearMap.proj j : (Fin k → ℝ) →ₗ[ℝ] ℝ).smulRight
      ![deriv (qt i j) (y i), iteratedDeriv 2 (qt i j) (y i)]
  have hs (i : Fin n) : Function.Surjective (S i) := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hprop i (y i)]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    simp [S, LinearMap.sum_apply, Pi.single_apply]
  have hT : Function.Surjective T := by
    intro z
    choose c hc using fun i : Fin n => hs i ![z (Sum.inl i), z (Sum.inr i)]
    refine ⟨fun p => c p.1 p.2, ?_⟩
    ext (i | i)
    · simpa [T, S, LinearMap.sum_apply, Finset.sum_apply, mul_comm] using congrFun (hc i) 0
    · simpa [T, S, LinearMap.sum_apply, Finset.sum_apply, mul_comm] using congrFun (hc i) 1
  have h1 (u b : Fin m → ℝ) (i : Fin n) (s : ℝ) :
      deriv (fun t => q i t u) s - deriv (fun t => q i t b) s =
      ∑ j, deriv (qt i j) s * (lam i j u - lam i j b) := by
    rw [← (((hq i u).differentiable (by decide) s).hasDerivAt.sub
      ((hq i b).differentiable (by decide) s).hasDerivAt).deriv]
    change deriv (fun t => q i t u - q i t b) s = _
    simp only [hsub, deriv_add_const]
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (((hqt i j).differentiable (by decide) s).hasDerivAt.mul_const _))).deriv
  have hqd (i : Fin n) (u : Fin m → ℝ) : Differentiable ℝ (deriv (fun t => q i t u)) := by
    simpa only [iteratedDeriv_one] using (hq i u).differentiable_iteratedDeriv 1 (by decide)
  have htd (i : Fin n) (j : Fin k) : Differentiable ℝ (deriv (qt i j)) := by
    simpa only [iteratedDeriv_one] using (hqt i j).differentiable_iteratedDeriv 1 (by decide)
  have hw (u b : Fin m → ℝ) : wVec q y u - wVec q y b = T (lamVec lam u - lamVec lam b) := by
    ext (i | i)
    · exact h1 u b i (y i)
    · change iteratedDeriv 2 _ _ - iteratedDeriv 2 _ _ =
        ∑ j, iteratedDeriv 2 (qt i j) (y i) * (lam i j u - lam i j b)
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      rw [← ((hqd i u _).hasDerivAt.sub (hqd i b _).hasDerivAt).deriv]
      change deriv (fun s => deriv (fun t => q i t u) s - deriv (fun t => q i t b) s) (y i) = _
      simp only [h1]
      exact (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        ((htd i j _).hasDerivAt.mul_const _))).deriv
  have hmeas : Measurable fun u => T (lamVec lam u) := T.continuous_of_finiteDimensional.measurable.comp hlam
  obtain ⟨c, hc, hmap⟩ := T.exists_map_addHaar_eq_smul_addHaar volume volume hT
  have hacT : μ.map (fun u => T (lamVec lam u)) ≪ volume := by
    change μ.map (T ∘ lamVec lam) ≪ volume
    rw [← Measure.map_map T.continuous_of_finiteDimensional.measurable hlam]
    exact (hac.map T.continuous_of_finiteDimensional.measurable).trans
      (by rw [hmap]; exact Measure.smul_absolutelyContinuous)
  simp only [hw, map_sub]
  let W := fun u => T (lamVec lam u)
  let U := Fin m → ℝ
  let E := Fin n ⊕ Fin n → ℝ
  have hW : Measure.QuasiMeasurePreserving W μ volume := ⟨hmeas, hacT⟩
  have hdraw (b : E) (S : Submodule ℝ E) (hs : S ≠ ⊤) :
      ∀ᵐ u ∂μ, W u - b ∉ S := by
    have hz : ∀ᵐ z ∂(volume : Measure E), z ∉ S := by
      rw [ae_iff]; simpa using Measure.addHaar_submodule volume S hs
    apply hW.ae (p := fun z => z - b ∉ S)
    simpa [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure E) (-b)).quasiMeasurePreserving.ae hz
  have hsample (b : E) (d : ℕ) (hd : d ≤ 2*n) :
      ∀ᵐ z ∂(Measure.pi fun _ : Fin d => μ), LinearIndependent ℝ (fun l => W (z l) - b) := by
    induction d with
    | zero => exact Filter.Eventually.of_forall fun _ => linearIndependent_empty_type
    | succ d ih =>
      let Good := fun p : U × (Fin d → U) =>
        LinearIndependent ℝ (Fin.cons (W p.1 - b) (fun l => W (p.2 l) - b))
      have hme : MeasurableSet {p | Good p} := by
        apply isOpen_setOfPred_linearIndependent.measurableSet.preimage
        apply measurable_pi_iff.mpr
        intro i
        refine Fin.cases ?_ (fun l => ?_) i
        · change Measurable (fun p : U × (Fin d → U) => W p.1 - b)
          exact (hmeas.comp measurable_fst).sub measurable_const
        · change Measurable (fun p : U × (Fin d → U) => W (p.2 l) - b)
          exact (hmeas.comp ((measurable_pi_apply l).comp measurable_snd)).sub measurable_const
      have hp : ∀ᵐ p ∂(μ.prod (Measure.pi fun _ : Fin d => μ)), Good p := by
        rw [Measure.ae_prod_iff_ae_ae hme, Measure.ae_ae_comm hme]
        filter_upwards [ih (by omega)] with z hz
        let S := Submodule.span ℝ (Set.range (fun l => W (z l) - b))
        have hs : S ≠ ⊤ := by
          intro h
          have hdim := finrank_span_eq_card hz
          change Module.finrank ℝ S = _ at hdim
          rw [h] at hdim
          simp [E, two_mul] at hdim
          omega
        filter_upwards [hdraw b S hs] with u hu
        exact linearIndependent_finCons.mpr ⟨hz, hu⟩
      have hh := (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => μ) 0).quasiMeasurePreserving.ae hp
      filter_upwards [hh] with z hz
      apply linearIndependent_finSucc.mpr
      change LinearIndependent ℝ (Fin.cons (W (z 0) - b) (fun l => W (z l.succ) - b)) at hz
      exact linearIndependent_finCons.mp hz
  let Good := fun p : U × (Fin (2*n) → U) => LinearIndependent ℝ (fun l => W (p.2 l) - W p.1)
  have hme : MeasurableSet {p | Good p} := by
    apply isOpen_setOfPred_linearIndependent.measurableSet.preimage
    exact measurable_pi_iff.mpr fun l => (hmeas.comp ((measurable_pi_apply l).comp measurable_snd)).sub (hmeas.comp measurable_fst)
  have hg := (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := Measure.pi fun _ : Fin (2*n) => μ) hme).mpr
    (Filter.Eventually.of_forall fun u => hsample (W u) (2*n) le_rfl)
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (2*n+1) => μ) 0).quasiMeasurePreserving.ae hg

end NonlinearICAAux
