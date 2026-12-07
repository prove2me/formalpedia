-- Prove2me | solution 1 for OnlineUBSR.Supplement.theorem_5_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T00:41:00.022156+00:00
-- url     : https://prove2.me/submissions/0448d649-d75a-4699-aa69-c9b0017c88df

import Mathlib
import Definitions.hex_40.hex_90.Def_OnlineUBSR_Supplement_Model

open MeasureTheory ProbabilityTheory Real

open OnlineUBSR
open OnlineUBSR.Supplement

/-- **Counterexample to Theorem 5 (unprojected SGD leaves the assumption interval).**
Hegde, Menon, Prashanth & Jagannathan, arXiv:2111.08805v3, Theorem 5, p.10, (15),
with the recursion and proof on pp.27--29.

Take deterministic samples `ξ(θ)=θ²`, exponential loss, `λ=1`, and parameter interval
`[1,2]`. Then `h(θ)=SR₁(X(θ))=θ²`, all Assumptions 1--10 hold on `[1,2]`, and the derivative
estimator is exactly `2θ` for every positive batch size. With `θ₀=θ*=1` and `b=1`, the
unprojected recursion gives `θ₁=-1`, `θ₂=0`, and thereafter stays at zero. Hence the squared
error is one for every `n≥2`, whereas the corrected right side of (15), with `b²` in the
exponential, tends to zero as `n,m→∞`.

**Formalization Note.** This theorem existentially supplies horizons and batch sizes for which
the reverse of (15) holds while the formal predicates encoding every source assumption hold.
It does not add a projection or interior-minimizer premise because neither repair is stated or
supported by the source. -/
theorem solution :
    let μ : Measure Unit := Measure.dirac ()
    let M : Model Unit := {
      ν := Measure.dirac ()
      ℓ := Real.exp
      lam := 1
      tl := 0
      tu := 5
      t₀ := 0
      c := Real.exp 4
      M₀ := 4
      μ₁ := Real.exp (-4)
      L₁ := Real.exp 4
      σ := 1
      θl := 1
      θu := 2
      η := 1 / 2
      L₂ := Real.exp 4
      zeta := 1
      zetaTilde := 1
      M₂ := 4
      β₁ := 1
      F := fun θ _ => θ ^ 2 }
    let S : Bool → ℕ → ℕ → Unit → Unit := fun _ _ _ _ => ()
    ∃ n m : ℕ, 2 ≤ n ∧ 1 ≤ m ∧
      IsSampleBank μ M S ∧ Assumptions1To3 M ∧ Assumptions5To9 M ∧ SmoothObjective M ∧
      (∀ outer θ, θ ∈ Set.Icc M.θl M.θu → InnerNoiseBound μ M S outer θ) ∧
      (∀ θ ∈ Set.Icc M.θl M.θu,
        ∀ᵐ u ∂M.ν, |deriv (deriv (fun q => M.F q u)) θ| ≤ (2 : ℝ)) ∧
      (∀ θ ∈ Set.Icc M.θl M.θu, (1 : ℝ) < deriv (deriv (objective M)) θ) ∧
      (1 : ℝ) ∈ Set.Icc M.θl M.θu ∧
      (∀ θ ∈ Set.Icc M.θl M.θu, objective M 1 ≤ objective M θ) ∧
      Real.exp (1 ^ 2 * (L4 M 2) ^ 2 * Real.pi ^ 2 / 6) *
          (3 * ((1 : ℝ) - 1) ^ 2 / (n : ℝ) ^ (2 * 1 * 1) +
            3 * C5Uniform M m * (2 : ℝ) ^ (2 * 1 * 1) /
              ((2 * 1 * 1 - 1) * n) +
            3 * C5Uniform M m * (2 : ℝ) ^ (5 * 1 * 1) /
              ((1 * 1) ^ 2 * m)) <
        ∫ ω, (unprojectedSGD M S 1 1 m n ω - 1) ^ 2 ∂μ := by
          intro μ M S
          have hint : ∀ f : Unit → ℝ, ∫ u, f u ∂(Measure.dirac ()) = f () := fun f => integral_dirac f ()
          have hobj : objective M = fun θ => θ ^ 2 := by
            funext θ
            show OnlineUBSR.ubsr (Measure.dirac ()) Real.exp 1 (fun u => -θ ^ 2) = θ ^ 2
            have hset : {t : ℝ | (fun ω : Unit => t + -θ ^ 2) ∈
                OnlineUBSR.acceptanceSet (Measure.dirac ()) Real.exp 1} = Set.Ici (θ ^ 2) := by
              ext t
              simp only [OnlineUBSR.acceptanceSet, Set.mem_setOf_eq, Set.mem_Ici, hint]
              constructor
              · rintro ⟨-, h⟩
                rw [Real.exp_le_one_iff] at h; linarith
              · intro h
                refine ⟨memLp_const _, ?_⟩
                rw [Real.exp_le_one_iff]; linarith
            unfold OnlineUBSR.ubsr
            rw [hset, csInf_Ici]
          have hg : ∀ θ, OnlineUBSR.gFun M.ν M.ℓ M.lam (fun u => -M.F θ u) = fun t => Real.exp (θ ^ 2 - t) - 1 := by
            intro θ; funext t
            show ∫ u, Real.exp (- -θ ^ 2 - t) ∂(Measure.dirac ()) - 1 = _
            rw [hint, neg_neg]
          have hdsq : ∀ θ : ℝ, deriv (fun q : ℝ => q ^ 2) θ = 2 * θ := by
            intro θ; simp
          have hD : ∀ outer m θ ω, 1 ≤ m → derivativeEstimator M S outer m θ ω = 2 * θ := by
            intro outer m θ ω hm
            have hℓ : deriv M.ℓ = Real.exp := Real.deriv_exp
            have hF : ∀ u, (fun q => M.F q u) = fun q => q ^ 2 := fun u => rfl
            simp only [derivativeEstimator, hℓ, hF, hdsq]
            rw [← Finset.sum_mul, ← mul_assoc, mul_div_cancel_left₀]
            have hpos : 0 < ∑ i ∈ Finset.range m, Real.exp (M.F θ (S false outer (i + 1) ω) - innerEstimate M S outer m θ ω) :=
              Finset.sum_pos (fun i _ => Real.exp_pos _) (Finset.nonempty_range_iff.mpr (by omega))
            have hm' : (0:ℝ) < m := by exact_mod_cast hm
            positivity
          have hθ : ∀ m k ω, 1 ≤ m → unprojectedSGD M S 1 1 m (k + 2) ω = 0 := by
            intro m k ω hm
            induction k with
            | zero =>
              simp only [unprojectedSGD, hD _ m _ ω hm]
              norm_num
            | succ k ih =>
              have e : unprojectedSGD M S 1 1 m (k + 1 + 2) ω = unprojectedSGD M S 1 1 m (k + 2) ω -
                  1 / (((k + 2 : ℕ) : ℝ) + 1) * derivativeEstimator M S (k + 2 + 1) m
                    (unprojectedSGD M S 1 1 m (k + 2) ω) ω := rfl
              rw [e, hD _ m _ ω hm, ih]; ring
          have hμc : M.μ₁ * M.c = 1 := by
            show Real.exp (-4) * Real.exp 4 = 1
            rw [← Real.exp_add]; norm_num
          have hiE : 0 ≤ initialError M ∧ initialError M ≤ 4 := by
            unfold initialError
            rw [hobj]
            constructor
            · apply Real.sSup_nonneg
              rintro x ⟨θ, -, rfl⟩
              exact abs_nonneg _
            · apply Real.sSup_le _ (by norm_num)
              rintro x ⟨θ, ⟨h1, h2⟩, rfl⟩
              show |0 - θ ^ 2| ≤ 4
              rw [abs_le]; constructor <;> nlinarith
          set K₀ : ℝ := Real.exp (M.L₁ ^ 2 * M.c ^ 2 * Real.pi ^ 2 / 12) *
            (4 + (2 : ℝ) ^ (M.μ₁ * M.c) * M.c * M.σ / (M.μ₁ * M.c - 1 / 2)) with hK₀
          have hK : ∀ m : ℕ, 1 ≤ m → 0 ≤ K1Uniform M m ∧ K1Uniform M m ≤ K₀ := by
            intro m hm
            have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
            have hc : 0 < M.c := Real.exp_pos 4
            have hσ : M.σ = 1 := rfl
            have hr : 1 ≤ (m : ℝ) ^ (M.μ₁ * M.c - 1 / 2) := Real.one_le_rpow hm' (by rw [hμc]; norm_num)
            have h1 : 0 ≤ initialError M / (m : ℝ) ^ (M.μ₁ * M.c - 1 / 2) := div_nonneg hiE.1 (by linarith)
            have h2 : initialError M / (m : ℝ) ^ (M.μ₁ * M.c - 1 / 2) ≤ 4 :=
              (div_le_self hiE.1 hr).trans hiE.2
            have h3 : 0 ≤ (2 : ℝ) ^ (M.μ₁ * M.c) * M.c * M.σ / (M.μ₁ * M.c - 1 / 2) := by
              rw [hμc, hσ]; positivity
            unfold K1Uniform
            constructor
            · positivity
            · rw [hK₀]; gcongr
          set C : ℝ := C5of M K₀ with hC
          have hC5 : ∀ m : ℕ, 1 ≤ m → C5Uniform M m ≤ C := by
            intro m hm
            obtain ⟨h0, h1⟩ := hK m hm
            have hsq : K1Uniform M m ^ 2 ≤ K₀ ^ 2 := pow_le_pow_left₀ h0 h1 2
            unfold C5Uniform
            rw [hC]; unfold C5of
            have hβ : M.β₁ = 1 := rfl
            have hη : M.η = 1 / 2 := rfl
            rw [hβ, hη]
            gcongr
          set E : ℝ := Real.exp (1 ^ 2 * (L4 M 2) ^ 2 * Real.pi ^ 2 / 6) with hE
          set N : ℕ := ⌈E * 108 * C⌉₊ + 2 with hN
          have hN2 : 2 ≤ N := by omega
          have hNgt : E * 108 * C < N := by
            have := Nat.le_ceil (E * 108 * C)
            rw [hN]; push_cast; linarith
          have hfinal : E * (3 * ((1 : ℝ) - 1) ^ 2 / (N : ℝ) ^ (2 * 1 * 1) +
                    3 * C5Uniform M N * (2 : ℝ) ^ (2 * 1 * 1) /
                      ((2 * 1 * 1 - 1) * N) +
                    3 * C5Uniform M N * (2 : ℝ) ^ (5 * 1 * 1) /
                      ((1 * 1) ^ 2 * N)) <
                ∫ ω, (unprojectedSGD M S 1 1 N N ω - 1) ^ 2 ∂μ := by
            have hNpos : (0 : ℝ) < N := by positivity
            have heq : E * (3 * ((1 : ℝ) - 1) ^ 2 / (N : ℝ) ^ (2 * 1 * 1) +
                    3 * C5Uniform M N * (2 : ℝ) ^ (2 * 1 * 1) /
                      ((2 * 1 * 1 - 1) * N) +
                    3 * C5Uniform M N * (2 : ℝ) ^ (5 * 1 * 1) /
                      ((1 * 1) ^ 2 * N)) = E * 108 * C5Uniform M N / N := by
              field_simp; ring
            have hR : ∫ ω, (unprojectedSGD M S 1 1 N N ω - 1) ^ 2 ∂μ = 1 := by
              show ∫ ω, (unprojectedSGD M S 1 1 N N ω - 1) ^ 2 ∂(Measure.dirac ()) = 1
              rw [hint]
              obtain ⟨k, hk⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
              rw [hk, hθ _ k () (by omega)]; norm_num
            rw [heq, hR, div_lt_one hNpos]
            have hEpos : 0 < E := Real.exp_pos _
            calc E * 108 * C5Uniform M N ≤ E * 108 * C := by gcongr; exact hC5 N (by omega)
              _ < N := hNgt
          have hFθ : ∀ θ u, M.F θ u = θ ^ 2 := fun _ _ => rfl
          have hℓ' : M.ℓ = Real.exp := rfl
          have hℓ : deriv M.ℓ = Real.exp := Real.deriv_exp
          have hν : M.ν = Measure.dirac () := rfl
          have hd2 : deriv (fun q : ℝ => q ^ 2) = fun q => 2 * q := funext hdsq
          refine ⟨N, N, hN2, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfinal⟩
          · -- IsSampleBank
            refine ⟨fun _ _ _ => measurable_const, ?_, fun _ _ _ => ?_⟩
            · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
              intro s sets _
              show Measure.dirac () _ = ∏ i ∈ s, Measure.dirac () _
              simp only [Measure.dirac_apply, Set.indicator]
              simp only [Pi.one_apply, Finset.prod_boole]
              by_cases h : ∀ i ∈ s, () ∈ S i.1 i.2.1 (i.2.2 + 1) ⁻¹' sets i
              · rw [if_pos (Set.mem_iInter₂.mpr h), if_pos h]
              · rw [if_neg (fun h' => h (Set.mem_iInter₂.mp h')), if_neg h]
            · exact IdentDistrib.refl measurable_id.aemeasurable
          · -- Assumptions1To3
            unfold Assumptions1To3
            refine ⟨show (0:ℝ) < 1 by norm_num, show (1:ℝ) < 2 by norm_num, show (0:ℝ) < 5 by norm_num,
              convexOn_exp, Real.differentiable_exp, show (0:ℝ) < 4 by norm_num, Real.exp_pos _,
              Real.exp_pos _, ?_⟩
            rintro θ ⟨h1, h2⟩
            change 1 ≤ θ at h1; change θ ≤ 2 at h2
            rw [hg θ]
            have hd : ∀ t, deriv (fun t => Real.exp (θ ^ 2 - t) - 1) t = -Real.exp (θ ^ 2 - t) := by
              intro t
              have h : HasDerivAt (fun t => Real.exp (θ ^ 2 - t) - 1) (Real.exp (θ ^ 2 - t) * (0 - 1)) t :=
                (((hasDerivAt_const t (θ ^ 2)).sub (hasDerivAt_id t)).exp).sub_const 1
              rw [h.deriv]; ring
            refine ⟨measurable_const, Filter.Eventually.of_forall (fun u => ?_), ?_, ?_, ?_⟩
            · show |θ ^ 2| ≤ 4
              rw [abs_of_nonneg (by positivity)]; nlinarith
            · show 0 < Real.exp (θ ^ 2 - 0) - 1
              have := Real.exp_lt_exp.mpr (show (0:ℝ) < θ ^ 2 - 0 by nlinarith)
              rw [Real.exp_zero] at this; linarith
            · show Real.exp (θ ^ 2 - 5) - 1 < 0
              have := Real.exp_lt_exp.mpr (show θ ^ 2 - 5 < 0 by nlinarith)
              rw [Real.exp_zero] at this; linarith
            · rintro t ⟨ht1, ht2⟩
              change 0 ≤ t at ht1; change t ≤ 5 at ht2
              rw [hd t]
              show -Real.exp 4 ≤ -Real.exp (θ ^ 2 - t) ∧ -Real.exp (θ ^ 2 - t) ≤ -Real.exp (-4)
              constructor
              · rw [neg_le_neg_iff, Real.exp_le_exp]; nlinarith
              · rw [neg_le_neg_iff, Real.exp_le_exp]; nlinarith
          · -- Assumptions5To9
            unfold Assumptions5To9
            refine ⟨show (0:ℝ) < 1 / 2 by norm_num, Real.exp_pos 4, one_pos, one_pos,
              show (0:ℝ) < 4 by norm_num, one_pos, fun x => ⟨Real.differentiable_exp.differentiableAt, ?_⟩,
              Filter.Eventually.of_forall fun u θ hθ t ht => ?_,
              Filter.Eventually.of_forall fun u θ hθ => ?_, ?_⟩
            · rw [hℓ]; exact Real.differentiable_exp.differentiableAt
            · obtain ⟨h1, h2⟩ := hθ
              change 1 ≤ θ at h1; change θ ≤ 2 at h2
              obtain ⟨ht1, ht2⟩ := ht
              change 0 ≤ t at ht1; change t ≤ 5 at ht2
              show |deriv (deriv Real.exp) (θ ^ 2 - t)| ≤ Real.exp 4
              rw [Real.deriv_exp, Real.deriv_exp, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
              nlinarith
            · obtain ⟨h1, h2⟩ := hθ
              change 1 ≤ θ at h1; change θ ≤ 2 at h2
              show |deriv (fun q : ℝ => q ^ 2) θ| ≤ 4
              rw [hdsq, abs_le]; constructor <;> linarith
            · rintro θ ⟨h1, h2⟩
              change 1 ≤ θ at h1; change θ ≤ 2 at h2
              refine ⟨Filter.Eventually.of_forall fun u => ?_, fun t ht => Filter.Eventually.of_forall
                fun u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
              · simp only [hobj, hℓ, hFθ, sub_self, Real.exp_zero]; norm_num
              · simp only [hFθ, hℓ']; fun_prop
              · simp only [hFθ, hℓ']; fun_prop
              · simp only [hobj, hℓ, hFθ, hν, hint, sub_self, Real.exp_zero]; norm_num
              · simp only [hobj, hℓ, hFθ, hν, hint, sub_self, Real.exp_zero]; norm_num
              · simp only [hobj, hℓ, hFθ, hν, hint, sub_self, Real.exp_zero]; norm_num
          · -- SmoothObjective
            unfold SmoothObjective
            rw [hobj, hd2]
            constructor <;> fun_prop
          · -- InnerNoiseBound
            intro outer θ hθ
            unfold InnerNoiseBound
            refine ⟨one_pos, show (0:ℝ) ∈ Set.Icc 0 5 by constructor <;> norm_num,
              by rw [hμc]; norm_num, fun n => ?_⟩
            rw [hg θ]
            simp only [hFθ, hℓ', show M.lam = (1:ℝ) from rfl, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            rw [show (fun _ : Unit => (0:ℝ)) = 0 from rfl, condExp_zero]
            exact Filter.Eventually.of_forall fun _ => by show (0:ℝ) ≤ 1 ^ 2; norm_num
          · intro θ _
            refine Filter.Eventually.of_forall fun u => ?_
            simp only [hFθ, hd2]
            simp
          · intro θ _
            rw [hobj, hd2]
            simp
          · show (1:ℝ) ∈ Set.Icc 1 2
            constructor <;> norm_num
          · rintro θ ⟨h1, h2⟩
            change 1 ≤ θ at h1
            rw [hobj]
            show (1:ℝ) ^ 2 ≤ θ ^ 2
            nlinarith
