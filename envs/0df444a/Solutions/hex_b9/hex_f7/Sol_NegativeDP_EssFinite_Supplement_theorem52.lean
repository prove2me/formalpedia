-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem52
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:07.545921+00:00
-- url     : https://prove2.me/submissions/5b9288c3-40a8-4f2c-a854-c1b6db9a8cc7

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 5.2 (p. 879), discounted case clauses (a)–(f) (first conjunct) and positive bounded
case clauses (a)–(g) (second conjunct), on `M(S)` = bounded Borel functions, for the operator
`Uu = supₙ Tₙu` of a Markov plan `π`:
(a) `U` is monotone; (b) `U(u + c) = Uu + βc`; (c) `U(supⱼ uⱼ) ≥ supⱼ Uuⱼ` (for `supⱼ uⱼ ∈ M(S)`);
(d) `uⱼ ↓ u` implies `infⱼ Uuⱼ ≥ Uu`; `uⱼ ↑ u` implies `supⱼ Uuⱼ ≤ Uu`, with equality on
`{supⱼ Tₙuⱼ > −∞ for all n}`, which is all of `S` in these cases;
(e) D: `‖Uu − Uv‖ ≤ β‖u − v‖`; P: `u ≥ 0` implies `Uu ≥ 0`;
(f) `Tu ≤ Uu` for every `π`-generated `f`;
(g) for `u ∈ M(S)` and `ε > 0` some `π`-generated `f` has `Tu ≥ Uu − ε`.
Clause (g) in case D is the published Blackwell item
`DiscountedDP.Stationary.theorem4d_generated_selection`; the negative case is the published
`NegativeDP.OptEq.theorem52a`–`theorem52g`. -/
theorem solution :
    (∀ (P : Problem S A) (π : MarkovPlan S A),
      (∀ u v : S → ℝ, IsBM u → IsBM v → (∀ s, u s ≤ v s) → ∀ s, U P π u s ≤ U P π v s) ∧
      (∀ (u : S → ℝ) (c : ℝ), IsBM u → ∀ s, U P π (fun t => u t + c) s = U P π u s + P.β * c) ∧
      (∀ uj : ℕ → S → ℝ, (∀ j, IsBM (uj j)) → (∃ C : ℝ, ∀ j s, uj j s ≤ C) →
        ∀ s, (⨆ j, U P π (uj j) s) ≤ U P π (fun t => ⨆ j, uj j t) s) ∧
      (∀ (uj : ℕ → S → ℝ) (u : S → ℝ), (∀ j, IsBM (uj j)) → IsBM u →
        ((Antitone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) →
          ∀ s, U P π u s ≤ ⨅ j, U P π (uj j) s) ∧
        ((Monotone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) →
          (∀ s, (⨆ j, U P π (uj j) s) ≤ U P π u s) ∧ ∀ s, (⨆ j, U P π (uj j) s) = U P π u s)) ∧
      (∀ u v : S → ℝ, IsBM u → IsBM v →
        supNorm (fun s => U P π u s - U P π v s) ≤ P.β * supNorm (fun s => u s - v s)) ∧
      (∀ (f : {g : S → A // Measurable g}), IsGenerated π f →
        ∀ u : S → ℝ, IsBM u → ∀ s, T P f u s ≤ U P π u s)) ∧
    (∀ (P : Pos.Problem S A) (π : MarkovPlan S A),
      (∀ u v : S → ℝ, IsBM u → IsBM v → (∀ s, u s ≤ v s) → ∀ s, Pos.U P π u s ≤ Pos.U P π v s) ∧
      (∀ (u : S → ℝ) (c : ℝ), IsBM u → ∀ s, Pos.U P π (fun t => u t + c) s = Pos.U P π u s + c) ∧
      (∀ uj : ℕ → S → ℝ, (∀ j, IsBM (uj j)) → (∃ C : ℝ, ∀ j s, uj j s ≤ C) →
        ∀ s, (⨆ j, Pos.U P π (uj j) s) ≤ Pos.U P π (fun t => ⨆ j, uj j t) s) ∧
      (∀ (uj : ℕ → S → ℝ) (u : S → ℝ), (∀ j, IsBM (uj j)) → IsBM u →
        ((Antitone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) →
          ∀ s, Pos.U P π u s ≤ ⨅ j, Pos.U P π (uj j) s) ∧
        ((Monotone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) →
          (∀ s, (⨆ j, Pos.U P π (uj j) s) ≤ Pos.U P π u s) ∧
            ∀ s, (⨆ j, Pos.U P π (uj j) s) = Pos.U P π u s)) ∧
      (∀ u : S → ℝ, IsBM u → (∀ s, 0 ≤ u s) → ∀ s, 0 ≤ Pos.U P π u s) ∧
      (∀ (f : {g : S → A // Measurable g}), IsGenerated π f →
        ∀ u : S → ℝ, IsBM u → ∀ s, Pos.T P f u s ≤ Pos.U P π u s) ∧
      (∀ u : S → ℝ, IsBM u → ∀ ε : ℝ, 0 < ε →
        ∃ f : {g : S → A // Measurable g}, IsGenerated π f ∧
          ∀ s, Pos.U P π u s - ε ≤ Pos.T P f u s)) := by
            have G : ∀ (q : Kernel (S × A) S) (r : S × A × S → ℝ) (b : ℝ), IsMarkovKernel q → Measurable r →
                  (∃ C, ∀ x, |r x| ≤ C) → 0 ≤ b → ∀ (π : MarkovPlan S A)
                  (T' : {g : S → A // Measurable g} → (S → ℝ) → S → ℝ) (U' : (S → ℝ) → S → ℝ),
                  (∀ f u s, T' f u s = ∫ t, r (s, f.1 s, t) + b * u t ∂q (s, f.1 s)) →
                  (∀ u s, U' u s = ⨆ n, T' (π n) u s) →
                  (∀ u, IsBM u → ∀ s, BddAbove (Set.range fun n => T' (π n) u s)) ∧
                  (∀ u v : S → ℝ, IsBM u → IsBM v → (∀ s, u s ≤ v s) → ∀ s, U' u s ≤ U' v s) ∧
                  (∀ (u : S → ℝ) (c : ℝ), IsBM u → ∀ s, U' (fun t => u t + c) s = U' u s + b * c) ∧
                  (∀ uj : ℕ → S → ℝ, (∀ j, IsBM (uj j)) → (∃ C : ℝ, ∀ j s, uj j s ≤ C) →
                    ∀ s, (⨆ j, U' (uj j) s) ≤ U' (fun t => ⨆ j, uj j t) s) ∧
                  (∀ (uj : ℕ → S → ℝ) (u : S → ℝ), (∀ j, IsBM (uj j)) → IsBM u →
                    ((Antitone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) →
                      ∀ s, U' u s ≤ ⨅ j, U' (uj j) s) ∧
                    ((Monotone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) →
                      (∀ s, (⨆ j, U' (uj j) s) ≤ U' u s) ∧ ∀ s, (⨆ j, U' (uj j) s) = U' u s)) ∧
                  (∀ u v : S → ℝ, IsBM u → IsBM v →
                    supNorm (fun s => U' u s - U' v s) ≤ b * supNorm (fun s => u s - v s)) ∧
                  (∀ (f : {g : S → A // Measurable g}), IsGenerated π f →
                    ∀ u : S → ℝ, IsBM u → ∀ s, T' f u s ≤ U' u s) ∧
                  (∀ u : S → ℝ, IsBM u → ∀ ε : ℝ, 0 < ε →
                    ∃ f : {g : S → A // Measurable g}, IsGenerated π f ∧
                      ∀ s, U' u s - ε ≤ T' f u s) := by
              intro q r b hq hr hrb hb π T' U' hT hU
              obtain ⟨Cr, hCr⟩ := hrb
              have hint : ∀ u, IsBM u → ∀ x : S × A,
                  Integrable (fun t => r (x.1, x.2, t) + b * u t) (q x) := by
                intro u hu x
                obtain ⟨hum, Cu, hCu⟩ := hu
                refine Integrable.of_bound (C := Cr + b * Cu) ?_ ?_
                · exact (by fun_prop : Measurable (fun t => r (x.1, x.2, t) + b * u t)).aestronglyMeasurable
                · refine Filter.Eventually.of_forall (fun t => ?_)
                  rw [Real.norm_eq_abs]
                  calc |r (x.1, x.2, t) + b * u t| ≤ |r (x.1, x.2, t)| + |b * u t| := abs_add_le _ _
                    _ ≤ Cr + b * Cu := by
                      rw [abs_mul, abs_of_nonneg hb]
                      exact add_le_add (hCr _) (mul_le_mul_of_nonneg_left (hCu t) hb)
              have hTbd : ∀ u, IsBM u → ∃ K, ∀ f s, |T' f u s| ≤ K := by
                intro u hu
                obtain ⟨hum, Cu, hCu⟩ := hu
                refine ⟨Cr + b * Cu, fun f s => ?_⟩
                rw [hT, ← Real.norm_eq_abs]
                have := norm_integral_le_of_norm_le_const (μ := q (s, f.1 s))
                  (f := fun t => r (s, f.1 s, t) + b * u t) (C := Cr + b * Cu)
                  (Filter.Eventually.of_forall (fun t => by
                    rw [Real.norm_eq_abs]
                    calc |r (s, f.1 s, t) + b * u t| ≤ |r (s, f.1 s, t)| + |b * u t| := abs_add_le _ _
                      _ ≤ Cr + b * Cu := by
                        rw [abs_mul, abs_of_nonneg hb]
                        exact add_le_add (hCr _) (mul_le_mul_of_nonneg_left (hCu t) hb)))
                simpa using this
              have hbdd : ∀ u, IsBM u → ∀ s, BddAbove (Set.range fun n => T' (π n) u s) := by
                intro u hu s
                obtain ⟨K, hK⟩ := hTbd u hu
                exact ⟨K, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hK _ _)).2⟩
              have hTmono : ∀ f u v, IsBM u → IsBM v → (∀ s, u s ≤ v s) → ∀ s, T' f u s ≤ T' f v s := by
                intro f u v hu hv huv s
                rw [hT, hT]
                exact integral_mono (hint u hu (s, f.1 s)) (hint v hv (s, f.1 s))
                  (fun t => add_le_add le_rfl (mul_le_mul_of_nonneg_left (huv t) hb))
              have hTadd : ∀ f u c, IsBM u → ∀ s, T' f (fun t => u t + c) s = T' f u s + b * c := by
                intro f u c hu s
                rw [hT, hT]
                have : (fun t => r (s, f.1 s, t) + b * (u t + c)) =
                    fun t => (r (s, f.1 s, t) + b * u t) + b * c := by
                  funext t; ring
                rw [this, integral_add (hint u hu (s, f.1 s)) (integrable_const _)]
                simp
              have hBMadd : ∀ (u : S → ℝ) (c : ℝ), IsBM u → IsBM (fun t => u t + c) := by
                intro u c ⟨hum, Cu, hCu⟩
                exact ⟨by fun_prop, Cu + |c|, fun s => (abs_add_le _ _).trans (add_le_add (hCu s) le_rfl)⟩
              have hUmono : ∀ u v : S → ℝ, IsBM u → IsBM v → (∀ s, u s ≤ v s) → ∀ s, U' u s ≤ U' v s := by
                intro u v hu hv huv s
                rw [hU, hU]
                exact ciSup_mono (hbdd v hv s) (fun n => hTmono _ u v hu hv huv s)
              have hUadd : ∀ (u : S → ℝ) (c : ℝ), IsBM u → ∀ s, U' (fun t => u t + c) s = U' u s + b * c := by
                intro u c hu s
                rw [hU, hU]
                simp_rw [hTadd _ u c hu s]
                apply le_antisymm
                · exact ciSup_le (fun n => add_le_add (le_ciSup (hbdd u hu s) n) le_rfl)
                · rw [← le_sub_iff_add_le]
                  exact ciSup_le (fun n => le_sub_iff_add_le.mpr (le_ciSup (f := fun n => T' (π n) u s + b * c)
                    (by
                      obtain ⟨K, hK⟩ := hbdd u hu s
                      exact ⟨K + b * c, by rintro _ ⟨m, rfl⟩; exact add_le_add (hK ⟨m, rfl⟩) le_rfl⟩) n))
              have hUle : ∀ u, IsBM u → ∀ n s, T' (π n) u s ≤ U' u s := by
                intro u hu n s
                rw [hU]
                exact le_ciSup (hbdd u hu s) n
              refine ⟨hbdd, hUmono, hUadd, ?_, ?_, ?_, ?_, ?_⟩
              · intro uj hj hC s
                have hsupBM : IsBM (fun t => ⨆ j, uj j t) ∧ ∀ j t, uj j t ≤ ⨆ j, uj j t := by
                  obtain ⟨C, hC⟩ := hC
                  have hb' : ∀ t, BddAbove (Set.range fun j => uj j t) :=
                    fun t => ⟨C, by rintro _ ⟨j, rfl⟩; exact hC j t⟩
                  obtain ⟨_, C0, hC0⟩ := hj 0
                  refine ⟨⟨Measurable.iSup (fun j => (hj j).1), |C| + C0, fun t => ?_⟩,
                    fun j t => le_ciSup (hb' t) j⟩
                  exact abs_le.mpr ⟨by linarith [le_ciSup (hb' t) 0, (abs_le.mp (hC0 t)).1, abs_nonneg C],
                    by linarith [ciSup_le (fun j => hC j t), le_abs_self C, abs_nonneg (uj 0 t), hC0 t]⟩
                obtain ⟨hBM, hle⟩ := hsupBM
                exact ciSup_le (fun j => hUmono _ _ (hj j) hBM (hle j) s)
              · intro uj u hj hu
                constructor
                · rintro ⟨hanti, hlim⟩ s
                  exact le_ciInf (fun j => hUmono u (uj j) hu (hj j)
                    (fun t => (show Antitone (fun i => uj i t) from fun i k hik => hanti hik t).le_of_tendsto
                      (hlim t) j) s)
                · rintro ⟨hmono, hlim⟩
                  have hle : ∀ j t, uj j t ≤ u t := fun j t =>
                    (show Monotone (fun i => uj i t) from fun i k hik => hmono hik t).ge_of_tendsto (hlim t) j
                  have h1 : ∀ s, (⨆ j, U' (uj j) s) ≤ U' u s :=
                    fun s => ciSup_le (fun j => hUmono _ _ (hj j) hu (hle j) s)
                  refine ⟨h1, fun s => le_antisymm (h1 s) ?_⟩
                  have hB : BddAbove (Set.range fun j => U' (uj j) s) :=
                    ⟨U' u s, by rintro _ ⟨j, rfl⟩; exact hUmono _ _ (hj j) hu (hle j) s⟩
                  rw [hU u s]
                  refine ciSup_le (fun n => ?_)
                  obtain ⟨_, C0, hC0⟩ := hj 0
                  obtain ⟨hum, Cu, hCu⟩ := hu
                  have hlimT : Tendsto (fun j => T' (π n) (uj j) s) atTop (𝓝 (T' (π n) u s)) := by
                    simp only [hT]
                    refine tendsto_integral_of_dominated_convergence (fun _ => Cr + b * (C0 + Cu))
                      (fun j => ?_) (integrable_const _) (fun j => ?_) ?_
                    · have := (hj j).1
                      exact (by fun_prop : Measurable (fun t => r (s, (π n).1 s, t) + b * uj j t)).aestronglyMeasurable
                    · refine Filter.Eventually.of_forall (fun t => ?_)
                      have h0 : uj 0 t ≤ uj j t := hmono (Nat.zero_le j) t
                      have hj' : |uj j t| ≤ C0 + Cu := abs_le.mpr
                        ⟨by linarith [(abs_le.mp (hC0 t)).1, abs_nonneg (u t), hCu t],
                         by linarith [hle j t, (abs_le.mp (hCu t)).2, abs_nonneg (uj 0 t), hC0 t]⟩
                      rw [Real.norm_eq_abs]
                      calc |r (s, (π n).1 s, t) + b * uj j t| ≤ |r (s, (π n).1 s, t)| + |b * uj j t| :=
                            abs_add_le _ _
                        _ ≤ Cr + b * (C0 + Cu) := by
                          rw [abs_mul, abs_of_nonneg hb]
                          exact add_le_add (hCr _) (mul_le_mul_of_nonneg_left hj' hb)
                    · exact Filter.Eventually.of_forall (fun t => tendsto_const_nhds.add ((hlim t).const_mul b))
                  exact le_of_tendsto' hlimT (fun j => (hUle (uj j) (hj j) n s).trans (le_ciSup hB j))
              · intro u v hu hv
                have hBd : BddAbove (Set.range fun s => |u s - v s|) := by
                  obtain ⟨Cu, hCu⟩ := hu.2
                  obtain ⟨Cv, hCv⟩ := hv.2
                  exact ⟨Cu + Cv, by
                    rintro _ ⟨s, rfl⟩
                    exact (abs_sub _ _).trans (add_le_add (hCu s) (hCv s))⟩
                obtain ⟨D, hDdef⟩ : ∃ D, D = ⨆ s, |u s - v s| := ⟨_, rfl⟩
                have hle : ∀ s, |u s - v s| ≤ D := fun s => hDdef ▸ le_ciSup hBd s
                have h1 : ∀ s, U' u s ≤ U' v s + b * D := fun s =>
                  (hUmono u (fun t => v t + D) hu (hBMadd v D hv)
                    (fun t => by linarith [(abs_le.mp (hle t)).2]) s).trans (hUadd v D hv s).le
                have h2 : ∀ s, U' v s ≤ U' u s + b * D := fun s =>
                  (hUmono v (fun t => u t + D) hv (hBMadd u D hu)
                    (fun t => by linarith [(abs_le.mp (hle t)).1]) s).trans (hUadd u D hu s).le
                show (⨆ s, |U' u s - U' v s|) ≤ b * ⨆ s, |u s - v s|
                rw [← hDdef]
                exact ciSup_le (fun s => abs_le.mpr ⟨by linarith [h2 s], by linarith [h1 s]⟩)
              · rintro f ⟨pieces, -, -, hcov, hf⟩ u hu s
                have hs : s ∈ ⋃ n, pieces n := hcov ▸ Set.mem_univ s
                obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs
                have : T' f u s = T' (π n) u s := by rw [hT, hT, hf n s hn]
                rw [this]
                exact hUle u hu n s
              · intro u hu ε hε
                have hTm : ∀ n, Measurable (fun s => T' (π n) u s) := by
                  intro n
                  have hF : StronglyMeasurable
                      (Function.uncurry fun (x : S × A) (t : S) => r (x.1, x.2, t) + b * u t) := by
                    apply Measurable.stronglyMeasurable
                    have := hu.1
                    exact (hr.comp (by fun_prop)).add (measurable_const.mul (this.comp measurable_snd))
                  have hG := (hF.integral_kernel_prod_right (κ := q)).measurable
                  have : (fun s => T' (π n) u s) =
                      (fun x : S × A => ∫ t, r (x.1, x.2, t) + b * u t ∂q x) ∘ (fun s => (s, (π n).1 s)) := by
                    funext s; simp [hT]
                  rw [this]
                  exact hG.comp (measurable_id.prodMk (π n).2)
                have hUm : Measurable (fun s => U' u s) := by
                  have : (fun s => U' u s) = fun s => ⨆ n, T' (π n) u s := funext (hU u)
                  rw [this]
                  exact Measurable.iSup hTm
                have hex : ∀ s, ∃ n, U' u s - ε < T' (π n) u s := by
                  intro s
                  have : U' u s - ε < ⨆ n, T' (π n) u s := by rw [← hU]; linarith
                  exact exists_lt_of_lt_ciSup this
                have hp : ∀ n, MeasurableSet {x | U' u x - ε < T' (π n) u x} :=
                  fun n => measurableSet_lt (hUm.sub_const ε) (hTm n)
                let N : S → ℕ := fun s => Nat.find (hex s)
                have hNm : Measurable N := Measurable.find (f := fun n _ => n) (fun n => measurable_const) hp hex
                have hfm : Measurable (fun s => (π (N s)).1 s) :=
                  Measurable.find (f := fun n => (π n).1) (fun n => (π n).2) hp hex
                refine ⟨⟨fun s => (π (N s)).1 s, hfm⟩,
                  ⟨fun n => N ⁻¹' {n}, fun n => hNm (measurableSet_singleton n), ?_, ?_, ?_⟩, ?_⟩
                · intro i j hij
                  exact Set.disjoint_left.mpr (fun s hi hj => hij (hi.symm.trans hj))
                · ext s; simp
                · intro n s hs
                  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hs
                  show (π (N s)).1 s = (π n).1 s
                  rw [hs]
                · intro s
                  have h1 : T' ⟨fun s => (π (N s)).1 s, hfm⟩ u s = T' (π (N s)) u s := by rw [hT, hT]
                  rw [h1]
                  exact (Nat.find_spec (hex s)).le
            refine ⟨fun P π => ?_, fun P π => ?_⟩
            · obtain ⟨-, ha, hb, hc, hd, he, hf, -⟩ := G P.q P.r P.β P.q_markov P.r_measurable P.r_bounded
                P.β_nonneg π (T P) (U P π) (fun _ _ _ => rfl) (fun _ _ => rfl)
              exact ⟨ha, hb, hc, hd, he, hf⟩
            · have hrb : ∃ C, ∀ x, |P.r x| ≤ C := by
                obtain ⟨C, hC⟩ := P.r_bounded
                exact ⟨C, fun x => by rw [abs_of_nonneg (P.r_nonneg x)]; exact hC x⟩
              obtain ⟨hbdd, ha, hb, hc, hd, -, hf, hg⟩ := G P.q P.r 1 P.q_markov P.r_measurable hrb
                zero_le_one π (Pos.T P) (Pos.U P π) (fun f u s => by simp [Pos.T]) (fun _ _ => rfl)
              refine ⟨ha, fun u c hu s => by rw [hb u c hu s, one_mul], hc, hd, ?_, hf, hg⟩
              intro u hu hnn s
              have h1 : Pos.T P (π 0) u s ≤ Pos.U P π u s := le_ciSup (hbdd u hu s) 0
              exact le_trans (integral_nonneg fun t => add_nonneg (P.r_nonneg _) (hnn t)) h1
