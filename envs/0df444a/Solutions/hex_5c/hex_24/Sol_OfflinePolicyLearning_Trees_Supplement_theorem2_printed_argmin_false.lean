-- Prove2me | solution 1 for OfflinePolicyLearning.Trees.Supplement.theorem2_printed_argmin_false
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:50.13644+00:00
-- url     : https://prove2.me/submissions/e3f25d3e-6a15-43ff-bd49-92d788f6fc6a

import Mathlib
import Definitions.hex_86.hex_a1.Def_OfflinePolicyLearning_Regret_Hamming
import Definitions.hex_f6.hex_b9.Def_OfflinePolicyLearning_Regret_Setting

open MeasureTheory Filter Topology
open OfflinePolicyLearning.Regret

open OfflinePolicyLearning

/-- Theorem 2, p. 20, as printed — for `π̃ ∈ arg min_{π∈Π} Q̃(π)` and any `δ > 0`, with
probability at least `1 − 2δ`,
`R(π̃) ≤ (54.4√2κ(Π) + 435.2 + √(2 log(1/δ)))√(V*/n) + o(1/√n)` under Assumptions 1 and 3 —
is false. The negated claim reads `o(1/√n)` as a deterministic sequence `r` with `√n·r n → 0`,
allowed to depend on `δ`, and adds that the policies are measurable. -/
theorem solution :
    ¬ ∀ (X : Type) [MeasurableSpace X] (d : ℕ) (M : Model X d) (Pol : Set (X → Fin d)),
        Pol.Nonempty → (∀ π ∈ Pol, Measurable π) →
        (∃ η : ℝ, 0 < η ∧ ∀ x a, η ≤ M.e x a) →
        (∃ B : ℝ, ∀ x, ∀ᵐ y ∂(M.κY x), ∀ a, |y a| ≤ B) →
        (∃ C D ω : ℝ, 0 < C ∧ 0 < D ∧ 0 < ω ∧ ω < 1 / 2 ∧
          ∀ ε : ℝ, 0 < ε → ε < 1 →
            hammingCoverNum ε Pol ≠ ⊤ ∧
            ((hammingCoverNum ε Pol).toNat : ℝ) ≤ C * Real.exp (D * (1 / ε) ^ ω)) →
        ∀ πt : (n : ℕ) → (Fin n → Draw X d) → X → Fin d,
          (∀ n D, πt n D ∈ Pol) →
          (∀ n D, ∀ π ∈ Pol, M.Qtilde D (πt n D) ≤ M.Qtilde D π) →
          ∀ δ : ℝ, 0 < δ → ∃ r : ℕ → ℝ, Tendsto (fun n : ℕ => Real.sqrt n * r n) atTop (𝓝 0) ∧
            ∀ n : ℕ, 1 ≤ n →
              ENNReal.ofReal (1 - 2 * δ) ≤ M.sample n {D | M.regret Pol (πt n D) ≤
                (54.4 * Real.sqrt 2 * (entropyIntegral Pol).toReal + 435.2 +
                    Real.sqrt (2 * Real.log (1 / δ))) * Real.sqrt (M.Vstar Pol / n) + r n} := by
                      intro h
                      let y0 : Fin 2 → ℝ := fun a => (a.val : ℝ)
                      let M : Model Unit 2 :=
                        { PX := Measure.dirac ()
                          κY := ProbabilityTheory.Kernel.const Unit (Measure.dirac y0)
                          κA := ProbabilityTheory.Kernel.const Unit (PMF.uniformOfFintype (Fin 2)).toMeasure }
                      let π0 : Unit → Fin 2 := fun _ => 0
                      let π1 : Unit → Fin 2 := fun _ => 1
                      let Pol : Set (Unit → Fin 2) := {π0, π1}
                      have hμ : ∀ x a, M.μ x a = y0 a := by
                        intro x a
                        simp [M, Model.μ, y0]
                      have hlaw : ∀ᵐ ω ∂M.law, ω.2.1 = y0 := by
                        unfold Model.law
                        apply Measure.ae_compProd_of_ae_ae
                        · exact (measurableSet_singleton y0).preimage (measurable_fst.comp measurable_snd)
                        · refine Filter.Eventually.of_forall fun x => ?_
                          rw [ProbabilityTheory.Kernel.prod_apply]
                          have := (Measure.quasiMeasurePreserving_fst (μ := M.κY x) (ν := M.κA x)).ae
                            (p := fun y => y = y0) (by simp [M, ae_dirac_eq])
                          exact this
                      have hQ : ∀ j : Fin 2, M.Q (fun _ => j) = y0 j := by
                        intro j
                        unfold Model.Q
                        rw [integral_congr_ae (g := fun _ => y0 j) (hlaw.mono fun ω hω => by simp only [hω])]
                        have : IsProbabilityMeasure M.law := by unfold Model.law; infer_instance
                        simp
                      have hΓ : ∀ ω : Draw Unit 2, ω.2.1 = y0 → ∀ j, M.Γ (obs ω) j = y0 j := by
                        intro ω hω j
                        simp [Model.Γ, obs, hμ, hω]
                      have hlawP : IsProbabilityMeasure M.law := by unfold Model.law; infer_instance
                      have hsample : ∀ n, ∀ᵐ D ∂M.sample n, ∀ i, (D i).2.1 = y0 := by
                        intro n
                        exact ae_all_iff.2 fun i =>
                          (measurePreserving_eval (fun _ : Fin n => M.law) i).quasiMeasurePreserving.ae hlaw
                      have he : ∀ x a, M.e x a = 1 / 2 := by
                        intro x a
                        simp [Model.e, M, PMF.uniformOfFintype_apply]
                      have hcov : ∀ ε : ℝ, 0 < ε → hammingCoverNum ε Pol ≤ 2 := by
                        intro ε hε
                        unfold hammingCoverNum
                        refine iSup_le fun m => iSup_le fun _ => iSup_le fun x => ?_
                        have : hammingCoverNumOn ε Pol x ≤ 2 := by
                          apply Nat.sInf_le
                          refine ⟨![π0, π1], ?_, ?_⟩
                          · intro i; fin_cases i <;> simp [Pol]
                          · intro π hπ
                            rcases hπ with rfl | rfl
                            · exact ⟨0, by simp [Regret.hammingDist]; exact hε.le⟩
                            · exact ⟨1, by simp [Regret.hammingDist]; exact hε.le⟩
                        exact_mod_cast this
                      let πt : (n : ℕ) → (Fin n → Draw Unit 2) → Unit → Fin 2 :=
                        fun n D => if M.Qtilde D π0 ≤ M.Qtilde D π1 then π0 else π1
                      obtain ⟨r, hr, hprob⟩ := h Unit 2 M Pol ⟨π0, by simp [Pol]⟩
                        (by intro π _; exact measurable_of_countable π)
                        ⟨1 / 2, by norm_num, fun x a => by rw [he]⟩
                        ⟨1, fun x => by simp [M, ae_dirac_eq, y0]⟩
                        ⟨2, 1, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, fun ε hε _ => by
                          have h2 := hcov ε hε
                          refine ⟨ne_top_of_le_ne_top (by simp) h2, ?_⟩
                          have h3 : (hammingCoverNum ε Pol).toNat ≤ 2 := ENat.toNat_le_of_le_natCast h2
                          have h4 : (1 : ℝ) ≤ Real.exp (1 * (1 / ε) ^ (1 / 4 : ℝ)) := Real.one_le_exp (by positivity)
                          have h5 : ((hammingCoverNum ε Pol).toNat : ℝ) ≤ 2 := by exact_mod_cast h3
                          nlinarith⟩
                        πt (by intro n D; simp only [πt]; split_ifs <;> simp [Pol])
                        (by
                          intro n D π hπ
                          simp only [πt]
                          rcases hπ with rfl | rfl <;> split_ifs with hh <;> linarith)
                        (1 / 4) (by norm_num)
                      set K : ℝ := 54.4 * Real.sqrt 2 * (entropyIntegral Pol).toReal + 435.2 +
                        Real.sqrt (2 * Real.log (1 / (1 / 4 : ℝ)))
                      set V : ℝ := M.Vstar Pol
                      have hr0 : Tendsto r atTop (𝓝 0) := by
                        have h1 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
                          tendsto_inv_atTop_zero.comp
                            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
                        have h2 := hr.mul h1
                        rw [zero_mul] at h2
                        refine h2.congr' ?_
                        filter_upwards [eventually_ge_atTop 1] with n hn
                        have : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
                        field_simp
                      have hb : Tendsto (fun n : ℕ => K * Real.sqrt (V / n) + r n) atTop (𝓝 0) := by
                        have h1 : Tendsto (fun n : ℕ => Real.sqrt (V / n)) atTop (𝓝 0) := by
                          have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat V)
                          rw [Real.sqrt_zero] at this
                          exact this
                        have := (h1.const_mul K).add hr0
                        simpa using this
                      obtain ⟨n, hn1, hnb⟩ := ((eventually_ge_atTop 1).and
                        (hb.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
                      have hp := hprob n hn1
                      have hzero : M.sample n {D | M.regret Pol (πt n D) ≤ K * Real.sqrt (V / n) + r n} = 0 := by
                        refine measure_mono_null ?_ (ae_iff.1 (hsample n))
                        intro D hD hgood
                        simp only [Set.mem_ofPred_eq] at hD hgood
                        have hQ0 : M.Qtilde D π0 = 0 := by
                          simp [Model.Qtilde, hΓ _ (hgood _), y0, π0]
                        have hQ1 : 0 ≤ M.Qtilde D π1 := by
                          simp [Model.Qtilde, hΓ _ (hgood _), y0, π1]
                          positivity
                        have hπt : πt n D = π0 := by
                          simp only [πt]; rw [if_pos (by rw [hQ0]; exact hQ1)]
                        rw [hπt] at hD
                        have hreg : 1 ≤ M.regret Pol π0 := by
                          unfold Model.regret
                          have hq0 : M.Q π0 = 0 := by simpa [y0] using hQ 0
                          have hq1 : M.Q π1 = 1 := by simpa [y0] using hQ 1
                          have hbdd : BddAbove (Set.range fun π' : Pol => M.Q π'.1) := by
                            refine ⟨1, ?_⟩
                            rintro _ ⟨⟨π', hπ'⟩, rfl⟩
                            rcases hπ' with rfl | rfl
                            · simp [hq0]
                            · simp [hq1]
                          have := le_ciSup hbdd ⟨π1, by simp [Pol]⟩
                          simp only at this
                          linarith
                        linarith
                      rw [hzero] at hp
                      norm_num at hp
