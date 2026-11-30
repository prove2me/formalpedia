-- Prove2me | solution 1 for XuMannorRobust.Standard.Supplement.theorem3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:31:53.028091+00:00
-- url     : https://prove2.me/submissions/83508201-f95c-4a39-b8ff-13ca470f82c5

import Mathlib
import Definitions.hex_c2.hex_70.Def_XuMannorRobust_Standard_Losses
import Definitions.hex_80.hex_a5.Def_XuMannorRobust_Standard_IsRobust
import Definitions.hex_36.hex_bc.Def_XuMannorRobust_Standard_Supplement_DoeblinChain

open MeasureTheory ProbabilityTheory

open XuMannorRobust
open XuMannorRobust.Standard
open XuMannorRobust.Standard.Supplement

/-- Theorem 3 with the governing invariant-law existence assertion retained.
The bound is for any invariant probability and any initial probability law.
Appendix A's erroneous L1/union-sup identity is not assumed. -/
theorem solution {Z H : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (α : ℝ) (T : ℕ)
    (hP : IsDoeblin P α T)
    (l : H → Z → ℝ) (M : ℝ)
    (hl_bound : ∀ h z, 0 ≤ l h z ∧ l h z ≤ M)
    (hl_meas : ∀ h, Measurable (l h))
    {n : ℕ} (hn : 2 * (T : ℝ) / α < (n : ℝ))
    (A : (Fin n → Z) → H) (K : ℕ) (ε : (Fin n → Z) → ℝ)
    (hA : IsRobust l A K ε) (δ : ℝ) (hδ : 0 < δ) :
    (∃ π : Measure Z, IsProbabilityMeasure π ∧ P.Invariant π) ∧
    ∀ (π : Measure Z), IsProbabilityMeasure π → P.Invariant π →
      ∀ (ρ : Measure Z), IsProbabilityMeasure ρ →
        chainPrefixLaw P ρ n {s : Fin n → Z | ¬
          (|expectedLoss π l (A s) - empiricalLoss l (A s) s| ≤ ε s + M *
            (2 * (T : ℝ) / (α * (n : ℝ)) +
              Real.sqrt ((2 * (T : ℝ) ^ 2 * ((K : ℝ) * Real.log 2 + Real.log (1 / δ))) /
                (α ^ 2 * (n : ℝ)))))} ≤ ENNReal.ofReal δ := by
                  classical
                  set_option maxHeartbeats 2000000 in
                  obtain ⟨hα, hT, φ, hφ, hminor⟩ := hP
                  letI : IsProbabilityMeasure φ := hφ
                  have hZ : Nonempty Z := nonempty_of_isProbabilityMeasure φ
                  letI : Nonempty Z := hZ
                  have hpow : ∀ m : ℕ, IsMarkovKernel (P ^ m) := by
                    intro m
                    induction m with
                    | zero => change IsMarkovKernel Kernel.id; infer_instance
                    | succ m ih =>
                      letI := ih
                      rw [pow_succ]
                      change IsMarkovKernel ((P ^ m) ∘ₖ P)
                      infer_instance
                  letI : IsMarkovKernel (P ^ T) := hpow T
                  have ha_le : α ≤ 1 := by
                    have hb := hminor (Classical.ofNonempty : Z) Set.univ MeasurableSet.univ
                    have hb' : ENNReal.ofReal α ≤ ENNReal.ofReal 1 := by simpa using hb
                    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hb'
                  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
                  have hnpos : 0 < n := by
                    have : (0 : ℝ) < n := lt_trans (div_pos (by positivity) hα) hn
                    exact_mod_cast this
                  have hε : ∀ s, 0 ≤ ε s := by
                    intro s
                    obtain ⟨C, hCm, hCd, hCu, hrob⟩ := hA
                    have hs : s ⟨0, hnpos⟩ ∈ ⋃ i, C i := by rw [hCu]; trivial
                    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
                    simpa using hrob s ⟨0, hnpos⟩ (s ⟨0, hnpos⟩) i hi hi
                  have hM : 0 ≤ M := by
                    let s : Fin n → Z := fun _ => Classical.ofNonempty
                    exact (hl_bound (A s) Classical.ofNonempty).1.trans (hl_bound (A s) Classical.ofNonempty).2
                  have hK : 0 < K := by
                    obtain ⟨C, hCm, hCd, hCu, hrob⟩ := hA
                    have hs : (Classical.ofNonempty : Z) ∈ ⋃ i, C i := by rw [hCu]; trivial
                    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
                    exact Nat.zero_lt_of_lt i.isLt
                  let a : ENNReal := ENNReal.ofReal α
                  have ha0 : a ≠ 0 := by simpa [a] using hα
                  have ha1 : a ≤ 1 := by simpa [a] using ENNReal.ofReal_le_ofReal ha_le
                  have hafin : a ≠ ⊤ := ENNReal.ofReal_ne_top
                  letI : IsFiniteMeasure (a • φ) := ⟨by simpa [Measure.smul_apply] using (lt_top_iff_ne_top.mpr hafin)⟩
                  have hminor' : ∀ z, a • φ ≤ (P ^ T) z := by
                    intro z
                    apply Measure.le_iff.mpr
                    intro B hB
                    exact hminor z B hB
                  let Q : Kernel Z Z :=
                    { toFun := fun z => (P ^ T) z - a • φ
                      measurable' := by
                        apply Measure.measurable_of_measurable_coe
                        intro B hB
                        simp only [Measure.sub_apply hB (hminor' _)]
                        exact ((P ^ T).measurable_coe hB).sub measurable_const }
                  have hQ : ∀ z, Q z = (P ^ T) z - a • φ := fun _ => rfl
                  have hQ_le : Q ≤ P ^ T := fun z => Measure.sub_le
                  letI : IsFiniteKernel Q := isFiniteKernel_of_le hQ_le
                  have hQmass : ∀ z, Q z Set.univ = 1 - a := by
                    intro z
                    rw [hQ, Measure.sub_apply MeasurableSet.univ (hminor' z)]
                    simp
                  have hdecomp : ∀ z, Q z + a • φ = (P ^ T) z := by
                    intro z
                    exact Measure.sub_add_cancel_of_le (hminor' z)
                  constructor
                  · let ν : ℕ → Measure Z := fun k => Nat.rec (a • φ) (fun _ μ => μ.bind Q) k
                    have hν0 : ν 0 = a • φ := rfl
                    have hνsucc : ∀ k, ν (k + 1) = Q ∘ₘ ν k := fun _ => rfl
                    have hνmass : ∀ k, ν k Set.univ = a * (1 - a) ^ k := by
                      intro k
                      induction k with
                      | zero => simp [hν0]
                      | succ k ih =>
                        rw [hνsucc, Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
                        simp_rw [hQmass]
                        rw [lintegral_const, ih]
                        simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]
                    let μ : Measure Z := Measure.sum ν
                    have hμmass : μ Set.univ = 1 := by
                      rw [Measure.sum_apply _ MeasurableSet.univ]
                      simp_rw [hνmass]
                      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
                        ENNReal.sub_sub_cancel (by simp) ha1, ENNReal.mul_inv_cancel ha0 hafin]
                    letI : IsProbabilityMeasure μ := ⟨hμmass⟩
                    have hker : P ^ T = Q + Kernel.const Z (a • φ) := by
                      ext z B hB
                      exact congrArg (fun m : Measure Z => m B) (hdecomp z).symm
                    have hμinv : (P ^ T).Invariant μ := by
                      change (P ^ T) ∘ₘ μ = μ
                      rw [hker, Measure.add_comp, Measure.const_comp, hμmass, one_smul]
                      change (Measure.sum ν).bind Q + a • φ = Measure.sum ν
                      rw [Measure.bind_sum ν Q Q.aemeasurable]
                      ext B hB
                      rw [Measure.add_apply, Measure.sum_apply _ hB, Measure.sum_apply _ hB]
                      change (∑' k, ν (k + 1) B) + ν 0 B = ∑' k, ν k B
                      rw [add_comm]
                      exact (tsum_eq_zero_add' (f := fun k => ν k B) ENNReal.summable).symm
                    let β : ℕ → Measure Z := fun k => (P ^ k : Kernel Z Z) ∘ₘ μ
                    have hβ0 : β 0 = μ := by change Kernel.id ∘ₘ μ = μ; exact Measure.id_comp
                    have hβT : β T = μ := hμinv
                    have hβsucc : ∀ k, P ∘ₘ β k = β (k + 1) := by
                      intro k
                      simp only [β, Measure.comp_assoc, pow_succ']
                      rfl
                    have hβmass : ∀ k, β k Set.univ = 1 := by
                      intro k
                      letI := hpow k
                      simp [β]
                    have hcyclic : (∑ k ∈ Finset.range T, β (k + 1)) = ∑ k ∈ Finset.range T, β k := by
                      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hT))
                      calc
                        (∑ k ∈ Finset.range T, β (k + 1)) =
                            (∑ k ∈ Finset.range t, β (k + 1)) + β T := by
                              simp only [ht, Finset.sum_range_succ]
                        _ = (∑ k ∈ Finset.range t, β (k + 1)) + β 0 := by simp only [hβT, hβ0]
                        _ = ∑ k ∈ Finset.range T, β k := by rw [ht, Finset.sum_range_succ']
                    let σ : Measure Z := ∑ k ∈ Finset.range T, β k
                    have hσmass : σ Set.univ = T := by
                      simp only [σ, Measure.finsetSum_apply, hβmass, Finset.sum_const, Finset.card_range,
                        nsmul_eq_mul, mul_one]
                    have hσinv : P.Invariant σ := by
                      change P ∘ₘ σ = σ
                      have hb : ∀ S : Finset ℕ, P ∘ₘ (∑ k ∈ S, β k) = ∑ k ∈ S, P ∘ₘ β k := by
                        intro S
                        induction S using Finset.induction_on with
                        | empty => simp
                        | @insert k S hk ih => simp only [Finset.sum_insert hk, Measure.comp_add, ih]
                      rw [show σ = ∑ k ∈ Finset.range T, β k from rfl, hb]
                      simp_rw [hβsucc]
                      exact hcyclic
                    let π : Measure Z := (T : ENNReal)⁻¹ • σ
                    have hTne : (T : ENNReal) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hT)
                    have hπmass : π Set.univ = 1 := by
                      rw [Measure.smul_apply, hσmass]
                      exact ENNReal.inv_mul_cancel hTne (by simp)
                    refine ⟨π, ⟨hπmass⟩, ?_⟩
                    change P ∘ₘ ((T : ENNReal)⁻¹ • σ) = (T : ENNReal)⁻¹ • σ
                    rw [Measure.comp_smul, hσinv]
                  · intro π hπ hπinv ρ hρ
                    letI : IsProbabilityMeasure π := hπ
                    letI : IsProbabilityMeasure ρ := hρ
                    by_cases hd : 1 ≤ δ
                    · calc
                        _ ≤ chainPrefixLaw P ρ n Set.univ := measure_mono (Set.subset_univ _)
                        _ = 1 := measure_univ
                        _ ≤ ENNReal.ofReal δ := by simpa using ENNReal.ofReal_le_ofReal hd
                    · have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
                      have hli : ∀ h, Integrable (l h) π := by
                        intro h
                        apply Integrable.mono' (integrable_const M) (hl_meas h).aestronglyMeasurable
                        exact Filter.Eventually.of_forall fun z => by
                          simpa [Real.norm_eq_abs, abs_of_nonneg (hl_bound h z).1] using (hl_bound h z).2
                      have hLoss : ∀ s, |expectedLoss π l (A s) - empiricalLoss l (A s) s| ≤ M := by
                        intro s
                        have he0 : 0 ≤ expectedLoss π l (A s) := integral_nonneg fun z => (hl_bound (A s) z).1
                        have heM : expectedLoss π l (A s) ≤ M := by
                          calc
                            _ ≤ ∫ _ : Z, M ∂π := integral_mono (hli (A s)) (integrable_const M) (fun z => (hl_bound (A s) z).2)
                            _ = M := by simp
                        have hs0 : 0 ≤ empiricalLoss l (A s) s := by
                          unfold empiricalLoss
                          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (hl_bound (A s) (s j)).1)
                        have hsM : empiricalLoss l (A s) s ≤ M := by
                          unfold empiricalLoss
                          have hb : (∑ j : Fin n, l (A s) (s j)) ≤ n * M := by
                            calc
                              _ ≤ ∑ j : Fin n, M := Finset.sum_le_sum fun j _ => (hl_bound (A s) (s j)).2
                              _ = n * M := by simp
                          have hc := mul_le_mul_of_nonneg_left hb (le_of_lt (one_div_pos.mpr hnreal))
                          simpa [hnreal.ne', mul_assoc] using hc
                        exact abs_le.mpr ⟨by linarith, by linarith⟩
                      let b : ℝ := 2 * (T : ℝ) / (α * (n : ℝ)) +
                        Real.sqrt ((2 * (T : ℝ) ^ 2 * ((K : ℝ) * Real.log 2 + Real.log (1 / δ))) /
                          (α ^ 2 * (n : ℝ)))
                      change chainPrefixLaw P ρ n {s | ¬ (|expectedLoss π l (A s) - empiricalLoss l (A s) s| ≤ ε s + M * b)} ≤ ENNReal.ofReal δ
                      by_cases hb : 1 ≤ b
                      · have hevent : {s | ¬ (|expectedLoss π l (A s) - empiricalLoss l (A s) s| ≤ ε s + M * b)} = ∅ := by
                          apply Set.eq_empty_iff_forall_notMem.mpr
                          intro s hs
                          apply hs
                          have hm := mul_le_mul_of_nonneg_left hb hM
                          linarith [hLoss s, hε s]
                        rw [hevent, measure_empty]
                        exact zero_le
                      ·
                        obtain ⟨C, hCm, hCd, hCu, hrob⟩ := hA
                        have hcell : ∀ z : Z, ∃ i, z ∈ C i := by
                          intro z
                          have : z ∈ ⋃ i, C i := by rw [hCu]; trivial
                          exact Set.mem_iUnion.mp this
                        have huniq : ∀ {i j : Fin K} {z : Z}, z ∈ C i → z ∈ C j → i = j := by
                          intro i j z hi hj
                          by_contra hij
                          exact Set.disjoint_left.mp (hCd hij) hi hj
                        have hlin : ∀ (d q : Fin K → ℝ) (r : ℝ),
                            (∀ i, 0 ≤ q i ∧ q i ≤ M) →
                            (∀ S : Finset (Fin K), ∑ i ∈ S, d i ≤ r) →
                            ∑ i, d i * q i ≤ M * r := by
                          intro d q r hq hr
                          let S := Finset.univ.filter (fun i => 0 ≤ d i)
                          calc
                            ∑ i, d i * q i ≤ ∑ i ∈ S, M * d i := by
                              rw [Finset.sum_filter]
                              apply Finset.sum_le_sum
                              intro i hi
                              by_cases hd : 0 ≤ d i
                              · simp only [if_pos hd]
                                nlinarith [(hq i).2]
                              · simp only [if_neg hd]
                                exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) (hq i).1
                            _ = M * ∑ i ∈ S, d i := (Finset.mul_sum S d M).symm
                            _ ≤ M * r := mul_le_mul_of_nonneg_left (hr S) hM
                        let J : (Fin n → Z) → Fin K → Finset (Fin n) :=
                          fun s i => Finset.univ.filter (fun j => s j ∈ C i)
                        let d : (Fin n → Z) → Fin K → ℝ :=
                          fun s i => π.real (C i) - (J s i).card / (n : ℝ)
                        have hdet : ∀ s,
                            (∀ S : Finset (Fin K), ∑ i ∈ S, d s i ≤ b) →
                            |expectedLoss π l (A s) - empiricalLoss l (A s) s| ≤ ε s + M * b := by
                          intro s hgood
                          have hone : ∀ (f : Z → ℝ), Measurable f →
                              (∀ z, 0 ≤ f z ∧ f z ≤ M) →
                              (∀ j z i, s j ∈ C i → z ∈ C i → f z ≤ f (s j) + ε s) →
                              (∫ z, f z ∂π) - (1 / (n : ℝ)) * ∑ j, f (s j) ≤ ε s + M * b := by
                            intro f hfm hfb hfr
                            let q : Fin K → ℝ := fun i => if (J s i).Nonempty then
                              (∑ j ∈ J s i, f (s j)) / (J s i).card else M
                            have hq : ∀ i, 0 ≤ q i ∧ q i ≤ M := by
                              intro i
                              by_cases hi : (J s i).Nonempty
                              · have hc : (0 : ℝ) < (J s i).card := by exact_mod_cast Finset.card_pos.mpr hi
                                dsimp [q]
                                rw [if_pos hi]
                                constructor
                                · exact div_nonneg (Finset.sum_nonneg fun j hj => (hfb (s j)).1) hc.le
                                · apply (div_le_iff₀ hc).mpr
                                  calc
                                    _ ≤ ∑ j ∈ J s i, M := Finset.sum_le_sum fun j hj => (hfb (s j)).2
                                    _ = M * (J s i).card := by simp [mul_comm]
                              · simp [q, hi, hM]
                            have hqsum : ∀ i, ((J s i).card : ℝ) * q i = ∑ j ∈ J s i, f (s j) := by
                              intro i
                              by_cases hi : (J s i).Nonempty
                              · have hc : ((J s i).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hi).ne'
                                dsimp [q]
                                rw [if_pos hi]
                                field_simp
                              · have he : J s i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hi
                                simp [q, he]
                            have hqpoint : ∀ z, f z ≤ (∑ i, (C i).indicator (fun _ => q i) z) + ε s := by
                              intro z
                              obtain ⟨i, hi⟩ := hcell z
                              have hsum : (∑ k, (C k).indicator (fun _ => q k) z) = q i := by
                                rw [Finset.sum_eq_single i]
                                · simp [hi]
                                · intro j hj hji
                                  have hz : z ∉ C j := fun hjz => hji (huniq hjz hi)
                                  simp [hz]
                                · simp
                              rw [hsum]
                              by_cases hj : (J s i).Nonempty
                              · have hc : (0 : ℝ) < (J s i).card := by exact_mod_cast Finset.card_pos.mpr hj
                                have hf : ∑ j ∈ J s i, f z ≤ ∑ j ∈ J s i, (f (s j) + ε s) := by
                                  apply Finset.sum_le_sum
                                  intro j hj'
                                  exact hfr j z i (Finset.mem_filter.mp hj').2 hi
                                simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hf
                                have hh := hqsum i
                                nlinarith
                              · simp only [q, if_neg hj]
                                linarith [(hfb z).2, hε s]
                            have hfi : Integrable f π := by
                              apply Integrable.mono' (integrable_const M) hfm.aestronglyMeasurable
                              exact Filter.Eventually.of_forall fun z => by
                                simpa [Real.norm_eq_abs, abs_of_nonneg (hfb z).1] using (hfb z).2
                            have hqi : ∀ i, Integrable ((C i).indicator (fun _ : Z => q i)) π :=
                              fun i => (integrable_const (q i)).indicator (hCm i)
                            have hstepi : Integrable (fun z => ∑ i, (C i).indicator (fun _ => q i) z) π :=
                              integrable_finset_sum _ fun i hi => hqi i
                            have hstepint : (∫ z, (∑ i, (C i).indicator (fun _ => q i) z) ∂π) =
                                ∑ i, π.real (C i) * q i := by
                              rw [integral_finset_sum _ (fun i hi => hqi i)]
                              apply Finset.sum_congr rfl
                              intro i hi
                              rw [integral_indicator (hCm i), setIntegral_const]
                              rfl
                            have hsamples : ∑ i, ∑ j ∈ J s i, f (s j) = ∑ j, f (s j) := by
                              simp only [J, Finset.sum_filter]
                              rw [Finset.sum_comm]
                              apply Finset.sum_congr rfl
                              intro j hj
                              obtain ⟨i, hi⟩ := hcell (s j)
                              rw [Finset.sum_eq_single i]
                              · simp [hi]
                              · intro k hk hki
                                have hz : s j ∉ C k := fun hz => hki (huniq hz hi)
                                simp [hz]
                              · simp
                            have heq : ∑ i, ((J s i).card / (n : ℝ)) * q i = (1 / (n : ℝ)) * ∑ j, f (s j) := by
                              calc
                                _ = (1 / (n : ℝ)) * ∑ i, ((J s i).card : ℝ) * q i := by
                                  rw [Finset.mul_sum]
                                  apply Finset.sum_congr rfl
                                  intro i hi
                                  ring
                                _ = _ := by simp_rw [hqsum]; rw [hsamples]
                            have hdq := hlin (d s) q b hq hgood
                            have hint : (∫ z, f z ∂π) ≤ (∑ i, π.real (C i) * q i) + ε s := by
                              calc
                                _ ≤ ∫ z, (∑ i, (C i).indicator (fun _ => q i) z) + ε s ∂π :=
                                  integral_mono hfi (hstepi.add (integrable_const _)) hqpoint
                                _ = _ := by rw [integral_add hstepi (integrable_const _), hstepint]; simp
                            have hid : (∑ i, d s i * q i) =
                                (∑ i, π.real (C i) * q i) - (1 / (n : ℝ)) * ∑ j, f (s j) := by
                              simp only [d, sub_mul, Finset.sum_sub_distrib]
                              rw [heq]
                            rw [hid] at hdq
                            linarith
                          have hup := hone (l (A s)) (hl_meas (A s)) (hl_bound (A s)) (by
                            intro j z i hj hz
                            have hh := (abs_le.mp (hrob s j z i hj hz)).1
                            linarith)
                          have hlo := hone (fun z => M - l (A s) z) (measurable_const.sub (hl_meas (A s)))
                            (by intro z; constructor <;> linarith [(hl_bound (A s) z).1, (hl_bound (A s) z).2]) (by
                              intro j z i hj hz
                              have hh := (abs_le.mp (hrob s j z i hj hz)).2
                              linarith)
                          have hint : (∫ z, M - l (A s) z ∂π) = M - expectedLoss π l (A s) := by
                            rw [integral_sub (integrable_const _) (hli (A s))]
                            simp [expectedLoss]
                          have hemp : (1 / (n : ℝ)) * ∑ j : Fin n, (M - l (A s) (s j)) =
                              M - empiricalLoss l (A s) s := by
                            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                              nsmul_eq_mul, mul_sub, empiricalLoss]
                            congr 1
                            field_simp
                          rw [hint, hemp] at hlo
                          exact abs_le.mpr ⟨by linarith, hup⟩
                        have hconc : chainPrefixLaw P ρ n
                            {s | ¬ ∀ S : Finset (Fin K), ∑ i ∈ S, d s i ≤ b} ≤ ENNReal.ofReal δ := by
                          have hInt (ν : Measure Z) [IsFiniteMeasure ν] (f : Z → ℝ) (c : ℝ)
                              (hf : Measurable f) (hc : ∀ z, |f z| ≤ c) : Integrable f ν := by
                            apply Integrable.of_bound hf.aestronglyMeasurable c
                            exact Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hc z
                          have hQreal : ∀ z, (Q z).real Set.univ = 1 - α := by
                            intro z
                            simp only [Measure.real, hQmass, ENNReal.toReal_sub_of_le ha1 (by simp)]
                            simp [a, hα.le]
                          have hπpow : ∀ k : ℕ, (P ^ k).Invariant π := by
                            intro k
                            induction k with
                            | zero => change Kernel.id ∘ₘ π = π; exact Measure.id_comp
                            | succ k ih =>
                              rw [pow_succ]
                              exact ih.comp hπinv
                          have hpois : ∀ f : Z → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
                              (∫ z, f z ∂π) = 0 →
                              ∃ g : Z → ℝ, Measurable g ∧ (∀ z, |g z| ≤ (T : ℝ) / α) ∧
                                ∀ z, g z - (∫ y, g y ∂P z) = f z := by
                            intro f hfm hfb hf0
                            let r : ℝ := 1 - α
                            have hr0 : 0 ≤ r := sub_nonneg.mpr ha_le
                            have hr1 : r < 1 := by dsimp [r]; linarith
                            have hs : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
                            let u : ℕ → Z → ℝ := fun k => Nat.rec f (fun _ v z => ∫ y, v y ∂Q z) k
                            have hu0 : u 0 = f := rfl
                            have husucc : ∀ k z, u (k + 1) z = ∫ y, u k y ∂Q z := fun _ _ => rfl
                            have hum : ∀ k, Measurable (u k) := by
                              intro k
                              induction k with
                              | zero => exact hfm
                              | succ k ih => exact ih.stronglyMeasurable.integral_kernel.measurable
                            have hub : ∀ k z, |u k z| ≤ r ^ k := by
                              intro k
                              induction k with
                              | zero => simpa only [pow_zero, hu0] using hfb
                              | succ k ih =>
                                intro z
                                rw [husucc]
                                have hh := norm_integral_le_of_norm_le_const (μ := Q z)
                                  (Filter.Eventually.of_forall (fun y => show ‖u k y‖ ≤ r ^ k by simpa only [Real.norm_eq_abs] using ih y))
                                simpa only [Real.norm_eq_abs, hQreal, r, pow_succ] using hh
                            have hus : ∀ z, Summable (fun k => u k z) := fun z =>
                              hs.of_norm_bounded (fun k => by simpa only [Real.norm_eq_abs] using hub k z)
                            let v : Z → ℝ := fun z => ∑' k, u k z
                            have hvm : Measurable v := Measurable.tsum hum
                            have hvb : ∀ z, |v z| ≤ α⁻¹ := by
                              intro z
                              calc
                                |v z| ≤ ∑' k, |u k z| := by
                                  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hus z).norm
                                _ ≤ ∑' k, r ^ k := Summable.tsum_le_tsum (hub · z) (hus z).abs hs
                                _ = α⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]; dsimp [r]; congr 1; ring
                            have hvi (ν : Measure Z) [IsFiniteMeasure ν] : Integrable v ν := hInt ν v _ hvm hvb
                            have hvQ : ∀ z, v z - (∫ y, v y ∂Q z) = f z := by
                              intro z
                              have hh : Summable (fun k => ∫ y, ‖u k y‖ ∂Q z) := by
                                apply (hs.mul_right ((Q z).real Set.univ)).of_norm_bounded
                                intro k
                                rw [Real.norm_of_nonneg (integral_nonneg (fun y => norm_nonneg _))]
                                calc
                                  _ ≤ ∫ _ : Z, r ^ k ∂Q z := integral_mono
                                    (hInt (Q z) (u k) _ (hum k) (hub k)).norm (integrable_const _) (fun y => by simpa only [Real.norm_eq_abs] using hub k y)
                                  _ = _ := by simp [mul_comm]
                              have hi : (∫ y, v y ∂Q z) = ∑' k, u (k + 1) z := by
                                rw [show (∫ y, v y ∂Q z) = ∑' k, ∫ y, u k y ∂Q z from
                                  (integral_tsum_of_summable_integral_norm (fun k => hInt (Q z) (u k) _ (hum k) (hub k)) hh).symm]
                              have he : v z = u 0 z + ∑' k, u (k + 1) z :=
                                tsum_eq_zero_add' ((hus z).comp_injective Nat.succ_injective)
                              rw [hi]
                              rw [hu0] at he
                              linarith
                            have hvR : ∀ z, (∫ y, v y ∂(P ^ T) z) =
                                (∫ y, v y ∂Q z) + α * (∫ y, v y ∂φ) := by
                              intro z
                              rw [← hdecomp z, integral_add_measure (hvi (Q z)) (hvi (a • φ))]
                              simp [integral_smul_measure, a, hα.le]
                            have hRi : Integrable (fun z => ∫ y, v y ∂(P ^ T) z) π := by
                              apply hInt π _ α⁻¹ hvm.stronglyMeasurable.integral_kernel.measurable
                              intro z
                              have hh := norm_integral_le_of_norm_le_const (μ := (P ^ T) z)
                                (Filter.Eventually.of_forall fun y => show ‖v y‖ ≤ α⁻¹ by simpa only [Real.norm_eq_abs] using hvb y)
                              simpa [Real.norm_eq_abs, Measure.real] using hh
                            have hstation : (∫ z, (∫ y, v y ∂(P ^ T) z) ∂π) = ∫ z, v z ∂π := by
                              have hi := Kernel.integral_comp (κ := Kernel.const Unit π) (η := P ^ T)
                                (a := ()) (f := v) (by simpa [Kernel.comp_const, (hπpow T).def] using hvi π)
                              simpa only [Kernel.comp_const, Kernel.const_apply, (hπpow T).def] using hi.symm
                            have hc : α * (∫ y, v y ∂φ) = 0 := by
                              have he : ∀ z, v z - (∫ y, v y ∂(P ^ T) z) = f z - α * (∫ y, v y ∂φ) := by
                                intro z
                                rw [hvR]
                                linarith [hvQ z]
                              have hi := integral_congr_ae (μ := π) (Filter.Eventually.of_forall he)
                              rw [integral_sub (hvi π) hRi, hstation,
                                integral_sub (hInt π f 1 hfm hfb) (integrable_const _), hf0] at hi
                              simpa using hi.symm
                            have hvPoisson : ∀ z, v z - (∫ y, v y ∂(P ^ T) z) = f z := by
                              intro z
                              rw [hvR, hc, add_zero]
                              exact hvQ z
                            let w : ℕ → Z → ℝ := fun k z => ∫ y, v y ∂(P ^ k) z
                            have hwm : ∀ k, Measurable (w k) := fun k => hvm.stronglyMeasurable.integral_kernel.measurable
                            have hwb : ∀ k z, |w k z| ≤ α⁻¹ := by
                              intro k z
                              letI := hpow k
                              have hh := norm_integral_le_of_norm_le_const (μ := (P ^ k) z)
                                (Filter.Eventually.of_forall fun y => show ‖v y‖ ≤ α⁻¹ by simpa only [Real.norm_eq_abs] using hvb y)
                              simpa [Real.norm_eq_abs, Measure.real] using hh
                            have hw0 : ∀ z, w 0 z = v z := by
                              intro z
                              change (∫ y, v y ∂Kernel.id z) = v z
                              rw [Kernel.id_apply]
                              exact integral_dirac' _ _ hvm.stronglyMeasurable
                            have hwsucc : ∀ k z, (∫ y, w k y ∂P z) = w (k + 1) z := by
                              intro k z
                              letI := hpow k
                              letI := hpow (k + 1)
                              have hi := Kernel.integral_comp (κ := P) (η := P ^ k) (a := z)
                                (f := v) (by change Integrable v ((P ^ (k + 1)) z); exact hvi _)
                              exact hi.symm
                            let g : Z → ℝ := fun z => ∑ k ∈ Finset.range T, w k z
                            have hgm : Measurable g := Finset.measurable_sum _ (fun k hk => hwm k)
                            have hgb : ∀ z, |g z| ≤ (T : ℝ) / α := by
                              intro z
                              calc
                                |g z| ≤ ∑ k ∈ Finset.range T, |w k z| := Finset.abs_sum_le_sum_abs _ _
                                _ ≤ ∑ k ∈ Finset.range T, α⁻¹ := Finset.sum_le_sum fun k hk => hwb k z
                                _ = _ := by simp [div_eq_mul_inv]
                            refine ⟨g, hgm, hgb, ?_⟩
                            intro z
                            have hi : (∫ y, g y ∂P z) = ∑ k ∈ Finset.range T, w (k + 1) z := by
                              rw [integral_finsetSum _ (fun k hk => hInt (P z) (w k) _ (hwm k) (hwb k))]
                              simp_rw [hwsucc]
                            change (∑ k ∈ Finset.range T, w k z) - (∫ y, g y ∂P z) = f z
                            rw [hi, ← Finset.sum_sub_distrib, Finset.sum_range_sub']
                            rw [hw0]
                            exact hvPoisson z
                          let κ : (m : ℕ) → Kernel ((i : Finset.Iic m) → Z) Z := fun m =>
                            P.comap (fun x => x ⟨m, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
                          let μpath : Measure (ℕ → Z) := Kernel.trajMeasure ρ κ
                          letI : IsProbabilityMeasure μpath := by dsimp [μpath]; infer_instance
                          let R : (m : ℕ) → (ℕ → Z) → ((i : Finset.Iic m) → Z) :=
                            fun m => Preorder.frestrictLe m
                          have hRm : ∀ m, Measurable (R m) := fun m => Preorder.measurable_frestrictLe m
                          let E : (m : ℕ) → ((i : Finset.Iic m) → Z) → (ℕ → Z) :=
                            fun m x i => if hi : i ≤ m then x ⟨i, Finset.mem_Iic.mpr hi⟩ else Classical.ofNonempty
                          have hEm : ∀ m, Measurable (E m) := by
                            intro m
                            apply measurable_pi_iff.mpr
                            intro i
                            by_cases hi : i ≤ m
                            · simp only [E, dif_pos hi]; exact measurable_pi_apply _
                            · simpa only [E, dif_neg hi] using (measurable_const (a := (Classical.ofNonempty : Z)))
                          have hER : ∀ m x i, i ≤ m → E m (R m x) i = x i := by
                            intro m x i hi
                            simp only [E, dif_pos hi]
                            rfl
                          have hmgf : ∀ (g : Z → ℝ), Measurable g →
                              (∀ z, |g z| ≤ (T : ℝ) / α) →
                              let pg := fun z => ∫ y, g y ∂P z
                              let S := fun m (x : ℕ → Z) => ∑ i ∈ Finset.range m, (g (x (i + 1)) - pg (x i))
                              ∀ m, HasSubgaussianMGF (S m) ((m : NNReal) * (NNReal.mk (((T : ℝ) / α)^2) (sq_nonneg _))) μpath := by
                            intro g hgm hgb pg S
                            let c : ℝ := (T : ℝ) / α
                            have hc : 0 ≤ c := by dsimp [c]; positivity
                            have hpgm : Measurable pg := hgm.stronglyMeasurable.integral_kernel.measurable
                            have hpgb : ∀ z, |pg z| ≤ c := by
                              intro z
                              have hh := norm_integral_le_of_norm_le_const (μ := P z)
                                (Filter.Eventually.of_forall fun y => show ‖g y‖ ≤ c by simpa only [Real.norm_eq_abs] using hgb y)
                              simpa [Measure.real, Real.norm_eq_abs] using hh
                            have hSm : ∀ m, Measurable (S m) := fun m =>
                              Finset.measurable_sum _ (fun i hi => (hgm.comp (measurable_pi_apply _)).sub (hpgm.comp (measurable_pi_apply _)))
                            have hSb : ∀ m x, |S m x| ≤ 2 * c * m := by
                              intro m x
                              calc
                                _ ≤ ∑ i ∈ Finset.range m, |g (x (i + 1)) - pg (x i)| := Finset.abs_sum_le_sum_abs _ _
                                _ ≤ ∑ i ∈ Finset.range m, 2 * c := by
                                  apply Finset.sum_le_sum
                                  intro i hi
                                  exact (abs_sub _ _).trans (by linarith [hgb (x (i + 1)), hpgb (x i)])
                                _ = _ := by simp [mul_comm]
                            have hSint : ∀ m t, Integrable (fun x => Real.exp (t * S m x)) μpath := by
                              intro m t
                              apply Integrable.of_bound (measurable_const.mul (hSm m)).exp.aestronglyMeasurable (Real.exp (|t| * (2 * c * m)))
                              apply Filter.Eventually.of_forall
                              intro x
                              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                              apply Real.exp_le_exp.mpr
                              calc
                                _ ≤ |t * S m x| := le_abs_self _
                                _ = |t| * |S m x| := abs_mul _ _
                                _ ≤ _ := mul_le_mul_of_nonneg_left (hSb m x) (abs_nonneg _)
                            have hSR : ∀ m x, S m (E m (R m x)) = S m x := by
                              intro m x
                              apply Finset.sum_congr rfl
                              intro i hi
                              have hi' : i < m := Finset.mem_range.mp hi
                              rw [hER m x (i + 1) (by omega), hER m x i (by omega)]
                            have hstep : ∀ m t, (∫ x, Real.exp (t * S (m + 1) x) ∂μpath) ≤
                                (∫ x, Real.exp (t * S m x) ∂μpath) * Real.exp (c ^ 2 * t ^ 2 / 2) := by
                              intro m t
                              let ν := μpath.map (R m)
                              let F : (((i : Finset.Iic m) → Z) × Z) → ℝ := fun p =>
                                Real.exp (t * (S m (E m p.1) + g p.2 - pg (p.1 ⟨m, Finset.mem_Iic.mpr le_rfl⟩)))
                              have hFm : Measurable F := by
                                exact (measurable_const.mul (((hSm m).comp ((hEm m).comp measurable_fst)).add
                                  (hgm.comp measurable_snd) |>.sub (hpgm.comp ((measurable_pi_apply _).comp measurable_fst)))).exp
                              have hFi : Integrable F (ν ⊗ₘ κ m) := by
                                apply Integrable.of_bound hFm.aestronglyMeasurable (Real.exp (|t| * (2 * c * (m + 1))))
                                apply Filter.Eventually.of_forall
                                intro p
                                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                                apply Real.exp_le_exp.mpr
                                have hx : |S m (E m p.1) + g p.2 - pg (p.1 ⟨m, Finset.mem_Iic.mpr le_rfl⟩)| ≤ 2 * c * (m + 1) := by
                                  calc
                                    _ ≤ |S m (E m p.1)| + |g p.2| + |pg (p.1 ⟨m, Finset.mem_Iic.mpr le_rfl⟩)| :=
                                      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
                                    _ ≤ _ := by linarith [hSb m (E m p.1), hgb p.2, hpgb (p.1 ⟨m, Finset.mem_Iic.mpr le_rfl⟩)]
                                calc
                                  _ ≤ |t * (S m (E m p.1) + g p.2 - pg (p.1 ⟨m, Finset.mem_Iic.mpr le_rfl⟩))| := le_abs_self _
                                  _ = _ := abs_mul _ _
                                  _ ≤ _ := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
                              have hmap : (ν ⊗ₘ κ m) = μpath.map (fun x => (R m x, x (m + 1))) :=
                                Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
                              have heq : (∫ x, Real.exp (t * S (m + 1) x) ∂μpath) = ∫ p, F p ∂(ν ⊗ₘ κ m) := by
                                rw [hmap, integral_map (by fun_prop) hFm.aestronglyMeasurable]
                                apply integral_congr_ae
                                apply Filter.Eventually.of_forall
                                intro x
                                dsimp [F]
                                rw [hSR]
                                congr 2
                                simp only [S, Finset.sum_range_succ]
                                change _ + (_ - pg (x m)) = _ + _ - pg (x m)
                                ring
                              have hlocal : ∀ x, (∫ z, F (x, z) ∂κ m x) ≤
                                  Real.exp (t * S m (E m x)) * Real.exp (c ^ 2 * t ^ 2 / 2) := by
                                intro x
                                let z := x ⟨m, Finset.mem_Iic.mpr le_rfl⟩
                                have hh := hasSubgaussianMGF_of_mem_Icc (μ := P z) (a := -c) (b := c) hgm.aemeasurable
                                  (Filter.Eventually.of_forall fun y => abs_le.mp (hgb y))
                                have hcoef : (((‖c - -c‖₊ / 2) ^ 2 : NNReal) : ℝ) = c ^ 2 := by
                                  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs]
                                  rw [abs_of_nonneg (by linarith)]
                                  ring
                                have hbnd : (∫ y, Real.exp (t * (g y - pg z)) ∂P z) ≤ Real.exp (c ^ 2 * t ^ 2 / 2) := by
                                  simpa only [mgf, hcoef] using hh.mgf_le t
                                have hκ : κ m x = P z := rfl
                                rw [hκ]
                                calc
                                  _ = Real.exp (t * S m (E m x)) * (∫ y, Real.exp (t * (g y - pg z)) ∂P z) := by
                                    change (∫ y, Real.exp (t * (S m (E m x) + g y - pg z)) ∂P z) = _
                                    have hex : ∀ y, t * (S m (E m x) + g y - pg z) = t * S m (E m x) + t * (g y - pg z) := by intro y; ring
                                    simp_rw [hex, Real.exp_add, integral_const_mul]
                                  _ ≤ _ := mul_le_mul_of_nonneg_left hbnd (le_of_lt (Real.exp_pos _))
                              have hνint : Integrable (fun x => Real.exp (t * S m (E m x))) ν := by
                                apply Integrable.of_bound (measurable_const.mul ((hSm m).comp (hEm m))).exp.aestronglyMeasurable
                                  (Real.exp (|t| * (2 * c * m)))
                                apply Filter.Eventually.of_forall
                                intro x
                                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                                apply Real.exp_le_exp.mpr
                                exact (le_abs_self (t * S m (E m x))).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hSb m (E m x)) (abs_nonneg _))
                              calc
                                _ = ∫ p, F p ∂(ν ⊗ₘ κ m) := heq
                                _ = ∫ x, ∫ z, F (x, z) ∂κ m x ∂ν := Measure.integral_compProd hFi
                                _ ≤ ∫ x, Real.exp (t * S m (E m x)) * Real.exp (c ^ 2 * t ^ 2 / 2) ∂ν := by
                                  apply integral_mono_of_nonneg
                                  · exact Filter.Eventually.of_forall fun x => integral_nonneg (fun z => (Real.exp_pos _).le)
                                  · exact hνint.mul_const _
                                  · exact Filter.Eventually.of_forall hlocal
                                _ = (∫ x, Real.exp (t * S m x) ∂μpath) * Real.exp (c ^ 2 * t ^ 2 / 2) := by
                                  rw [integral_mul_const]
                                  have hmi : Measurable (fun x => Real.exp (t * S m (E m x))) := (measurable_const.mul ((hSm m).comp (hEm m))).exp
                                  rw [show ν = μpath.map (R m) from rfl, integral_map (hRm m).aemeasurable hmi.aestronglyMeasurable]
                                  congr 1
                                  apply integral_congr_ae
                                  exact Filter.Eventually.of_forall fun x => by simpa only [hSR]
                            have hmg : ∀ m t, (∫ x, Real.exp (t * S m x) ∂μpath) ≤ Real.exp (m * c ^ 2 * t ^ 2 / 2) := by
                              intro m
                              induction m with
                              | zero => intro t; simp [S]
                              | succ m ih =>
                                intro t
                                calc
                                  _ ≤ (∫ x, Real.exp (t * S m x) ∂μpath) * Real.exp (c ^ 2 * t ^ 2 / 2) := hstep m t
                                  _ ≤ Real.exp (m * c ^ 2 * t ^ 2 / 2) * Real.exp (c ^ 2 * t ^ 2 / 2) :=
                                    mul_le_mul_of_nonneg_right (ih t) (Real.exp_pos _).le
                                  _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring
                            intro m
                            refine ⟨hSint m, ?_⟩
                            intro t
                            simpa [mgf, c] using hmg m t
                          let c : ℝ := (T : ℝ) / α
                          have hcpos : 0 < c := div_pos hTpos hα
                          let L : ℝ := (K : ℝ) * Real.log 2 + Real.log (1 / δ)
                          have hL : 0 ≤ L := by
                            apply add_nonneg
                            · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
                            · apply Real.log_nonneg
                              exact (one_le_div hδ).mpr (le_of_not_ge hd)
                          let u : ℝ := Real.sqrt ((2 * (T : ℝ) ^ 2 * L) / (α ^ 2 * (n : ℝ)))
                          have hu : 0 ≤ u := Real.sqrt_nonneg _
                          have husq : u ^ 2 = 2 * c ^ 2 * L / (n : ℝ) := by
                            rw [show u ^ 2 = (2 * (T : ℝ) ^ 2 * L) / (α ^ 2 * (n : ℝ)) from Real.sq_sqrt (by positivity)]
                            dsimp [c]
                            field_simp <;> ring
                          have hbdef : (n : ℝ) * b = 2 * c + (n : ℝ) * u := by
                            dsimp [b, c, u, L]
                            field_simp <;> ring
                          have hexp : Real.exp (-(n * u) ^ 2 / (2 * ((n : ℝ) * c ^ 2))) = δ / (2 : ℝ) ^ K := by
                            have he : -(n * u) ^ 2 / (2 * ((n : ℝ) * c ^ 2)) = -L := by
                              rw [mul_pow, husq]
                              field_simp
                              <;> ring
                            rw [he]
                            have hle : Real.exp L = (2 : ℝ) ^ K / δ := by
                              dsimp [L]
                              rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
                                Real.exp_log (one_div_pos.mpr hδ)]
                              ring
                            rw [Real.exp_neg, hle]
                            simp [div_eq_mul_inv]
                          have htail : ∀ f : Z → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
                              (∫ z, f z ∂π) = 0 →
                              μpath {x | b < (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, f (x i)} ≤ ENNReal.ofReal (δ / (2 : ℝ) ^ K) := by
                            intro f hfm hfb hf0
                            obtain ⟨g, hgm, hgb, hgp⟩ := hpois f hfm hfb hf0
                            let pg := fun z => ∫ y, g y ∂P z
                            let S := fun m (x : ℕ → Z) => ∑ i ∈ Finset.range m, (g (x (i + 1)) - pg (x i))
                            have hsg := hmgf g hgm hgb n
                            have htelescope : ∀ x, (∑ i ∈ Finset.range n, f (x i)) = g (x 0) - g (x n) + S n x := by
                              intro x
                              calc
                                _ = ∑ i ∈ Finset.range n, ((g (x i) - g (x (i + 1))) + (g (x (i + 1)) - pg (x i))) := by
                                  apply Finset.sum_congr rfl
                                  intro i hi
                                  linarith [hgp (x i)]
                                _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_range_sub']
                            have hsubset : {x | b < (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, f (x i)} ⊆ {x | (n : ℝ) * u ≤ S n x} := by
                              intro x hx
                              change b < (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, f (x i) at hx
                              change (n : ℝ) * u ≤ S n x
                              have hx' : b < (∑ i ∈ Finset.range n, f (x i)) / (n : ℝ) := by
                                simpa [div_eq_mul_inv, mul_comm] using hx
                              have hx'' := (lt_div_iff₀ hnreal).mp hx'
                              have hgg : g (x 0) - g (x n) ≤ 2 * c := by
                                have ha := abs_le.mp (hgb (x 0))
                                have hb := abs_le.mp (hgb (x n))
                                dsimp [c]
                                linarith
                              rw [htelescope] at hx''
                              nlinarith [hbdef]
                            apply le_trans (measure_mono hsubset)
                            apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
                            have hh := hsg.measure_ge_le (mul_nonneg hnreal.le hu)
                            change μpath.real {x | (n : ℝ) * u ≤ S n x} ≤ _ at hh
                            have hh' : μpath.real {x | (n : ℝ) * u ≤ S n x} ≤ Real.exp (-(n * u) ^ 2 / (2 * ((n : ℝ) * c ^ 2))) := by
                              simpa [c] using hh
                            rw [hexp] at hh'
                            exact hh'
                          have hsettail : ∀ B : Set Z, MeasurableSet B →
                              chainPrefixLaw P ρ n {s | b < π.real B - (Finset.univ.filter (fun j : Fin n => s j ∈ B)).card / (n : ℝ)} ≤
                                ENNReal.ofReal (δ / (2 : ℝ) ^ K) := by
                            intro B hB
                            let f : Z → ℝ := fun z => π.real B - B.indicator (fun _ => (1 : ℝ)) z
                            have hfm : Measurable f := measurable_const.sub (measurable_const.indicator hB)
                            have hfb : ∀ z, |f z| ≤ 1 := by
                              intro z
                              have hp0 : 0 ≤ π.real B := measureReal_nonneg
                              have hp1 : π.real B ≤ 1 := measureReal_le_one
                              by_cases hz : z ∈ B
                              · simp only [f, Set.indicator_of_mem hz]
                                exact abs_le.mpr ⟨by linarith, by linarith⟩
                              · simp only [f, Set.indicator_of_notMem hz, sub_zero, abs_of_nonneg hp0]
                                exact hp1
                            have hf0 : (∫ z, f z ∂π) = 0 := by
                              rw [integral_sub (integrable_const _) ((integrable_const (1 : ℝ)).indicator hB)]
                              rw [integral_indicator hB, setIntegral_const]
                              simp
                            have hcount : ∀ x : ℕ → Z, (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, f (x i) =
                                π.real B - (Finset.univ.filter (fun j : Fin n => x j.val ∈ B)).card / (n : ℝ) := by
                              intro x
                              rw [← Fin.sum_univ_eq_sum_range]
                              simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                              have hh : (∑ j : Fin n, B.indicator (fun _ => (1 : ℝ)) (x j.val)) =
                                  ((Finset.univ.filter (fun j : Fin n => x j.val ∈ B)).card : ℝ) := by
                                simp only [Set.indicator_apply]
                                simp
                              rw [hh]
                              field_simp
                            have hmeas : MeasurableSet {s : Fin n → Z | b < π.real B - (Finset.univ.filter (fun j : Fin n => s j ∈ B)).card / (n : ℝ)} := by
                              have hm : Measurable (fun s : Fin n → Z => (∑ j, f (s j)) / (n : ℝ)) :=
                                (Finset.measurable_sum _ (fun j hj => hfm.comp (measurable_pi_apply j))).div_const _
                              have heq : (fun s : Fin n → Z => (∑ j, f (s j)) / (n : ℝ)) =
                                  (fun s => π.real B - (Finset.univ.filter (fun j : Fin n => s j ∈ B)).card / (n : ℝ)) := by
                                funext s
                                simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                                have hh : (∑ j : Fin n, B.indicator (fun _ => (1 : ℝ)) (s j)) =
                                    ((Finset.univ.filter (fun j : Fin n => s j ∈ B)).card : ℝ) := by
                                  simp only [Set.indicator_apply]
                                  simp
                                rw [hh]
                                field_simp
                              rw [heq] at hm
                              exact measurableSet_lt measurable_const hm
                            change μpath.map (fun x : ℕ → Z => fun i : Fin n => x i.val) _ ≤ _
                            rw [Measure.map_apply (by fun_prop) hmeas]
                            convert htail f hfm hfb hf0 using 1
                            congr 1
                            ext x
                            simp only [Set.mem_preimage, Set.mem_setOf_eq, hcount]
                          let B : Finset (Fin K) → Set Z := fun S => ⋃ i ∈ S, C i
                          have hBm : ∀ S, MeasurableSet (B S) := by
                            intro S
                            exact S.measurableSet_biUnion (fun i hi => hCm i)
                          have hBreal : ∀ S, π.real (B S) = ∑ i ∈ S, π.real (C i) := by
                            intro S
                            exact measureReal_biUnion_finset (hCd.set_pairwise S) (fun i hi => hCm i)
                          have hBcount : ∀ S s, (∑ i ∈ S, ((J s i).card : ℝ)) =
                              ((Finset.univ.filter (fun j : Fin n => s j ∈ B S)).card : ℝ) := by
                            intro S s
                            have hj : ∀ i, ((J s i).card : ℝ) = ∑ j : Fin n, if s j ∈ C i then (1 : ℝ) else 0 := by
                              intro i
                              simp [J]
                            simp_rw [hj]
                            rw [Finset.sum_comm]
                            have hsum : ∀ j : Fin n, (∑ i ∈ S, if s j ∈ C i then (1 : ℝ) else 0) = if s j ∈ B S then 1 else 0 := by
                              intro j
                              by_cases hz : s j ∈ B S
                              · obtain ⟨i, hi'⟩ := Set.mem_iUnion.mp hz
                                obtain ⟨hi, hzi⟩ := Set.mem_iUnion.mp hi'
                                rw [if_pos hz, Finset.sum_eq_single i]
                                · simp [hzi]
                                · intro k hk hki
                                  have hz' : s j ∉ C k := fun hh => hki (huniq hh hzi)
                                  simp [hz']
                                · intro hn
                                  exact False.elim (hn hi)
                              · rw [if_neg hz]
                                apply Finset.sum_eq_zero
                                intro i hi
                                have hz' : s j ∉ C i := fun hh => hz (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hh⟩⟩)
                                simp [hz']
                            simp_rw [hsum]
                            simp
                          have hdsum : ∀ S s, (∑ i ∈ S, d s i) = π.real (B S) -
                              (Finset.univ.filter (fun j : Fin n => s j ∈ B S)).card / (n : ℝ) := by
                            intro S s
                            simp only [d, Finset.sum_sub_distrib, ← Finset.sum_div]
                            rw [hBcount, hBreal]
                          have hevents : {s | ¬ ∀ S : Finset (Fin K), ∑ i ∈ S, d s i ≤ b} =
                              ⋃ S : Finset (Fin K), {s | b < π.real (B S) - (Finset.univ.filter (fun j : Fin n => s j ∈ B S)).card / (n : ℝ)} := by
                            ext s
                            simp only [Set.mem_setOf_eq, Set.mem_iUnion, not_forall, not_le]
                            simp_rw [hdsum]
                          rw [hevents]
                          calc
                            _ ≤ ∑ S : Finset (Fin K), chainPrefixLaw P ρ n {s | b < π.real (B S) - (Finset.univ.filter (fun j : Fin n => s j ∈ B S)).card / (n : ℝ)} := measure_iUnion_fintype_le (chainPrefixLaw P ρ n) _
                            _ ≤ ∑ S : Finset (Fin K), ENNReal.ofReal (δ / (2 : ℝ) ^ K) := Finset.sum_le_sum fun S hS => hsettail (B S) (hBm S)
                            _ = ENNReal.ofReal δ := by
                              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
                              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
                              congr 1
                              push_cast
                              field_simp
                        apply le_trans (measure_mono ?_) hconc
                        intro s hs hgood
                        exact hs (hdet s hgood)
