-- Prove2me | solution 1 for StochConvexProg.FirstStage.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:55:35.811614+00:00
-- url     : https://prove2.me/submissions/069451b4-1be9-40ed-b6ee-e6478fa3d8ff

import Mathlib
import Definitions.hex_55.hex_49.Def_StochConvexProg_Duality_Problem
import Definitions.hex_55.hex_eb.Def_StochConvexProg_Duality_Dual
import Definitions.hex_3a.hex_28.Def_StochConvexProg_FirstStage_Supplement_EpsSolutions

open MeasureTheory Filter Topology StochConvexProg.Duality

open StochConvexProg
open StochConvexProg.FirstStage
open StochConvexProg.FirstStage.Supplement
set_option maxHeartbeats 0

/-- Rockafellar–Wets (1976), p. 192, Theorem 4: if `C₁` and `C₂` are bounded and `inf P < +∞`,
then for every `u ∈ U` the directional derivative
`φ′(0; u) = lim_{λ↓0} {φ(λu) − φ(0)}/λ` exists in `[−∞, +∞]` and
`φ′(0; u) = lim_{ε↓0} sup_{y ∈ M(ε)} ⟨u, −y⟩`, where `M(ε)` is the set of `ε`-solutions to `D`.
Both one-sided limits exist and are equal. -/
theorem solution {S : Type*} [MeasurableSpace S] {σ : Measure S}
    [IsProbabilityMeasure σ] {n₁ n₂ m₁ m₂ : ℕ} (pr : Problem S σ n₁ n₂ m₁ m₂)
    (hC₁ : Bornology.IsBounded pr.C₁) (hC₂ : Bornology.IsBounded pr.C₂) (hP : pr.infP < ⊤)
    (u : USpace σ m₁ m₂) :
    ∃ d : EReal,
      Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : EReal) * (pr.phi (t • u) - pr.phi 0))
        (𝓝[>] (0 : ℝ)) (𝓝 d) ∧
      Tendsto (fun ε : ℝ => ⨆ y ∈ epsSolutions pr ε, ((pairUY u (-y) : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 d) := by
          (
          classical
          have key : ∀ (n : ℕ) (g : (Fin n → ℝ) → ℝ), ConvexOn ℝ Set.univ g → ∀ R : ℝ, ∀ x : Fin n → ℝ,
              (∀ i, |x i| ≤ R) → g x ≤ ∑ i, (|g (Pi.single i ((n:ℝ)*R))| + |g (Pi.single i (-((n:ℝ)*R)))|) + |g 0| := by
            intro n g hg R x hx
            rcases Nat.eq_zero_or_pos n with hn | hn
            · subst hn
              have : x = 0 := Subsingleton.elim _ _
              subst this
              simp [le_abs_self]
            have hnpos : (0:ℝ) < n := by exact_mod_cast hn
            have hxsum : x = ∑ i, (1/(n:ℝ)) • Pi.single i ((n:ℝ) * x i) := by
              ext j
              simp [Finset.sum_apply, Pi.single_apply]
              field_simp
            have hJ : g x ≤ ∑ i, (1/(n:ℝ)) • g (Pi.single i ((n:ℝ) * x i)) := by
              conv_lhs => rw [hxsum]
              apply hg.map_sum_le
              · intro i _; positivity
              · simp; field_simp
              · intro i _; trivial
            have hseg : ∀ i, g (Pi.single i ((n:ℝ) * x i)) ≤
                max (g (Pi.single i ((n:ℝ)*R))) (g (Pi.single i (-((n:ℝ)*R)))) := by
              intro i
              apply hg.le_max_of_mem_segment trivial trivial
              have h1 : ((n:ℝ) * x i) ∈ segment ℝ ((n:ℝ)*R) (-((n:ℝ)*R)) := by
                rw [segment_eq_uIcc, Set.mem_uIcc]
                have := abs_le.1 (hx i)
                right
                constructor <;> nlinarith
              obtain ⟨a, b, ha, hb, hab, he⟩ := h1
              refine ⟨a, b, ha, hb, hab, ?_⟩
              rw [← he]
              ext j
              by_cases hj : j = i
              · subst hj; simp
              · simp [Pi.single_apply, hj]
            have hle1 : (1/(n:ℝ)) ≤ 1 := by
              rw [div_le_one hnpos]; exact_mod_cast hn
            calc g x ≤ _ := hJ
              _ ≤ ∑ i, (|g (Pi.single i ((n:ℝ)*R))| + |g (Pi.single i (-((n:ℝ)*R)))|) := by
                apply Finset.sum_le_sum
                intro i _
                have h1 := hseg i
                have h2 : max (g (Pi.single i ((n:ℝ)*R))) (g (Pi.single i (-((n:ℝ)*R)))) ≤
                    |g (Pi.single i ((n:ℝ)*R))| + |g (Pi.single i (-((n:ℝ)*R)))| := by
                  apply max_le
                  · linarith [le_abs_self (g (Pi.single i ((n:ℝ)*R))), abs_nonneg (g (Pi.single i (-((n:ℝ)*R))))]
                  · linarith [le_abs_self (g (Pi.single i (-((n:ℝ)*R)))), abs_nonneg (g (Pi.single i ((n:ℝ)*R)))]
                rw [smul_eq_mul]
                have h3 : 0 ≤ |g (Pi.single i ((n:ℝ)*R))| + |g (Pi.single i (-((n:ℝ)*R)))| := by positivity
                have h4 : 0 < 1/(n:ℝ) := by positivity
                nlinarith
              _ ≤ _ := le_add_of_nonneg_right (abs_nonneg _)
          have klow : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (g : E → ℝ), ConvexOn ℝ Set.univ g →
              ∀ x, 2 * g 0 - g (-x) ≤ g x := by
            intro E _ _ g hg x
            have := hg.2 (Set.mem_univ x) (Set.mem_univ (-x)) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
            simp only [smul_eq_mul] at this
            have h0 : (1/2:ℝ) • x + (1/2:ℝ) • (-x) = 0 := by rw [smul_neg, add_neg_cancel]
            rw [h0] at this
            linarith
          have hGbd : ∀ R : ℝ, 0 ≤ R → ∃ G : S → ℝ, Integrable G σ ∧ ∀ s (x₁ : Fin n₁ → ℝ) (z : Fin n₂ → ℝ),
              (∀ i, |x₁ i| ≤ R) → (∀ j, |z j| ≤ R) → |pr.f₂₀ s x₁ z| ≤ G s := by
            intro R hR
            have hc1 : ∀ s, ConvexOn ℝ Set.univ (fun a : Fin n₁ → ℝ => pr.f₂₀ s a 0) := by
              intro s
              have := (pr.f₂₀_convex s).comp_linearMap (LinearMap.inl ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ))
              simpa [Function.comp_def] using this
            have hc2 : ∀ s, ConvexOn ℝ Set.univ (fun b : Fin n₂ → ℝ => pr.f₂₀ s 0 b) := by
              intro s
              have := (pr.f₂₀_convex s).comp_linearMap (LinearMap.inr ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ))
              simpa [Function.comp_def] using this
            set B₁ : S → ℝ := fun s => ∑ i, (|pr.f₂₀ s (Pi.single i ((n₁:ℝ)*(2*R))) 0| +
              |pr.f₂₀ s (Pi.single i (-((n₁:ℝ)*(2*R)))) 0|) + |pr.f₂₀ s 0 0| with hB₁
            set B₂ : S → ℝ := fun s => ∑ i, (|pr.f₂₀ s 0 (Pi.single i ((n₂:ℝ)*(2*R)))| +
              |pr.f₂₀ s 0 (Pi.single i (-((n₂:ℝ)*(2*R))))|) + |pr.f₂₀ s 0 0| with hB₂
            have hB₁0 : ∀ s, 0 ≤ B₁ s := fun s => by simp only [hB₁]; positivity
            have hB₂0 : ∀ s, 0 ≤ B₂ s := fun s => by simp only [hB₂]; positivity
            have hupper : ∀ s (x₁ : Fin n₁ → ℝ) (z : Fin n₂ → ℝ),
                (∀ i, |x₁ i| ≤ R) → (∀ j, |z j| ≤ R) → pr.f₂₀ s x₁ z ≤ B₁ s + B₂ s := by
              intro s x₁ z hx hz
              have h1 : pr.f₂₀ s (2 • x₁) 0 ≤ B₁ s := by
                have := key n₁ _ (hc1 s) (2*R) (2 • x₁) (fun i => by
                  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; norm_num; linarith [hx i])
                simpa [hB₁] using this
              have h2 : pr.f₂₀ s 0 (2 • z) ≤ B₂ s := by
                have := key n₂ _ (hc2 s) (2*R) (2 • z) (fun i => by
                  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; norm_num; linarith [hz i])
                simpa [hB₂] using this
              have h3 := (pr.f₂₀_convex s).2 (Set.mem_univ ((2 • x₁, (0 : Fin n₂ → ℝ))))
                (Set.mem_univ (((0 : Fin n₁ → ℝ), 2 • z))) (by norm_num : (0:ℝ) ≤ 1/2)
                (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
              have he : (1/2:ℝ) • (2 • x₁, (0 : Fin n₂ → ℝ)) + (1/2:ℝ) • ((0 : Fin n₁ → ℝ), 2 • z) = (x₁, z) := by
                ext i <;> simp
              simp only [he, smul_eq_mul] at h3
              nlinarith [hB₁0 s, hB₂0 s]
            refine ⟨fun s => B₁ s + B₂ s + 2 * |pr.f₂₀ s 0 0|, ?_, ?_⟩
            · have hi : ∀ a b, Integrable (fun s => |pr.f₂₀ s a b|) σ := fun a b => (pr.f₂₀_integrable a b).abs
              refine ((Integrable.add ?_ ?_).add ((hi 0 0).const_mul 2))
              · simp only [hB₁]
                exact (integrable_finset_sum _ (fun i _ => (hi _ _).add (hi _ _))).add (hi 0 0)
              · simp only [hB₂]
                exact (integrable_finset_sum _ (fun i _ => (hi _ _).add (hi _ _))).add (hi 0 0)
            · intro s x₁ z hx hz
              have hu := hupper s x₁ z hx hz
              have hu' := hupper s (-x₁) (-z) (fun i => by simpa using hx i) (fun j => by simpa using hz j)
              have hl := klow (fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) => pr.f₂₀ s p.1 p.2) (pr.f₂₀_convex s) (x₁, z)
              simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_neg, Prod.snd_neg] at hl
              rw [abs_le]
              constructor
              · nlinarith [neg_abs_le (pr.f₂₀ s 0 0)]
              · nlinarith [abs_nonneg (pr.f₂₀ s 0 0)]
          have hRb : ∃ R : ℝ, 0 ≤ R ∧ (∀ x ∈ pr.C₁, ∀ i, |x i| ≤ R) ∧ (∀ z ∈ pr.C₂, ∀ j, |z j| ≤ R) := by
            obtain ⟨R₁, hR₁⟩ := hC₁.subset_closedBall 0
            obtain ⟨R₂, hR₂⟩ := hC₂.subset_closedBall 0
            refine ⟨max (max R₁ R₂) 0, le_max_right _ _, ?_, ?_⟩
            · intro x hx i
              have h1 := hR₁ hx
              rw [Metric.mem_closedBall, dist_zero_right] at h1
              have := norm_le_pi_norm x i
              rw [Real.norm_eq_abs] at this
              linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 0]
            · intro x hx i
              have h1 := hR₂ hx
              rw [Metric.mem_closedBall, dist_zero_right] at h1
              have := norm_le_pi_norm x i
              rw [Real.norm_eq_abs] at this
              linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) 0]
          obtain ⟨R, hR0, hRC₁, hRC₂⟩ := hRb
          obtain ⟨G, hGi, hG⟩ := hGbd R hR0
          have hG0 : ∀ s, 0 ≤ G s := fun s => le_trans (abs_nonneg _) (hG s 0 0 (fun i => by simpa using hR0) (fun j => by simpa using hR0))
          have hf10 : ∃ L₁ : ℝ, ∀ x ∈ pr.C₁, L₁ ≤ pr.f₁₀ x := by
            have hcont : Continuous pr.f₁₀ := pr.f₁₀_convex.locallyLipschitz.continuous
            obtain ⟨L, hL⟩ := hC₁.isCompact_closure.bddBelow_image hcont.continuousOn
            exact ⟨L, fun x hx => hL ⟨x, subset_closure hx, rfl⟩⟩
          obtain ⟨L₁, hL₁⟩ := hf10
          have hint_low : ∀ x : XSpace σ n₁ n₂, x.1 ∈ pr.C₁ → (∀ᵐ s ∂σ, x.2 s ∈ pr.C₂) →
              -(∫ s, G s ∂σ) ≤ ∫ s, pr.f₂₀ s x.1 (x.2 s) ∂σ := by
            intro x hx1 hx2
            by_cases hi : Integrable (fun s => pr.f₂₀ s x.1 (x.2 s)) σ
            · rw [← integral_neg]
              apply integral_mono_ae hGi.neg hi
              filter_upwards [hx2] with s hs
              have := hG s x.1 (x.2 s) (hRC₁ _ hx1) (hRC₂ _ hs)
              simp only [Pi.neg_apply]
              linarith [neg_abs_le (pr.f₂₀ s x.1 (x.2 s))]
            · rw [integral_undef hi]
              have := integral_nonneg (μ := σ) (f := G) (fun s => hG0 s); linarith
          have hint : ∀ x : XSpace σ n₁ n₂, x.1 ∈ pr.C₁ → (∀ᵐ s ∂σ, x.2 s ∈ pr.C₂) →
              Integrable (fun s => pr.f₂₀ s x.1 (x.2 s)) σ := by
            intro x hx1 hx2
            have hcont : ∀ s, Continuous (fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) => pr.f₂₀ s p.1 p.2) :=
              fun s => (pr.f₂₀_convex s).locallyLipschitz.continuous
            have hmeas : Measurable (Function.uncurry (fun (z : Fin n₂ → ℝ) (s : S) => pr.f₂₀ s x.1 z)) :=
              measurable_uncurry_of_continuous_of_measurable
                (fun s => (hcont s).comp (Continuous.prodMk continuous_const continuous_id))
                (fun z => pr.f₂₀_measurable x.1 z)
            have hae : AEMeasurable (fun s => pr.f₂₀ s x.1 (x.2 s)) σ := by
              have h2 : AEMeasurable (fun s => ((x.2 s : Fin n₂ → ℝ), s)) σ :=
                (Lp.aestronglyMeasurable x.2).aemeasurable.prodMk measurable_id.aemeasurable
              exact hmeas.comp_aemeasurable h2
            refine Integrable.mono' hGi hae.aestronglyMeasurable ?_
            filter_upwards [hx2] with s hs
            rw [Real.norm_eq_abs]
            exact hG s x.1 (x.2 s) (hRC₁ _ hx1) (hRC₂ _ hs)
          have hfin : ∃ r : ℝ, pr.phi 0 = (r : EReal) := by
            have htop : pr.phi 0 ≠ ⊤ := ne_of_lt hP
            have hbot : pr.phi 0 ≠ ⊥ := by
              have : ((L₁ - ∫ s, G s ∂σ : ℝ) : EReal) ≤ pr.phi 0 := by
                unfold Problem.phi
                apply le_iInf
                intro x
                unfold Problem.F
                split_ifs with hfeas
                · apply EReal.coe_le_coe_iff.2
                  have h1 := hL₁ _ hfeas.1
                  have h2 := hint_low x hfeas.1 (hfeas.2.2.mono fun s hs => hs.1)
                  linarith
                · exact le_top
              intro h
              rw [h] at this
              exact absurd this (not_le.2 (EReal.bot_lt_coe _))
            exact ⟨(pr.phi 0).toReal, (EReal.coe_toReal htop hbot).symm⟩
          obtain ⟨r, hr⟩ := hfin
          have hlow : ∀ v : USpace σ m₁ m₂, ((L₁ - ∫ s, G s ∂σ : ℝ) : EReal) ≤ pr.phi v := by
            intro v
            unfold Problem.phi
            apply le_iInf
            intro x
            unfold Problem.F
            split_ifs with hfeas
            · apply EReal.coe_le_coe_iff.2
              have h1 := hL₁ _ hfeas.1
              have h2 := hint_low x hfeas.1 (hfeas.2.2.mono fun s hs => hs.1)
              linarith
            · exact le_top
          have hcomb : ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 → ∀ (v w : USpace σ m₁ m₂) (x x' : XSpace σ n₁ n₂),
              pr.Feasible x v → pr.Feasible x' w →
              pr.Feasible (lam • x + (1-lam) • x') (lam • v + (1-lam) • w) ∧
              pr.f₁₀ (lam • x + (1-lam) • x').1 + ∫ s, pr.f₂₀ s (lam • x + (1-lam) • x').1 ((lam • x + (1-lam) • x').2 s) ∂σ
                ≤ lam * (pr.f₁₀ x.1 + ∫ s, pr.f₂₀ s x.1 (x.2 s) ∂σ) +
                  (1-lam) * (pr.f₁₀ x'.1 + ∫ s, pr.f₂₀ s x'.1 (x'.2 s) ∂σ) := by
            intro lam h0 h1 v w x x' hx hx'
            have h1' : 0 ≤ 1 - lam := by linarith
            have hsum : lam + (1 - lam) = 1 := by ring
            have hz2 : ∀ᵐ s ∂σ, (lam • x + (1-lam) • x').2 s = lam • x.2 s + (1-lam) • x'.2 s := by
              filter_upwards [Lp.coeFn_add (lam • x.2) ((1-lam) • x'.2), Lp.coeFn_smul lam x.2,
                Lp.coeFn_smul (1-lam) x'.2] with s ha hb hc
              simp only [Prod.snd_add, Prod.smul_snd]
              rw [ha, Pi.add_apply, hb, hc, Pi.smul_apply, Pi.smul_apply]
            have hw2 : ∀ᵐ s ∂σ, (lam • v + (1-lam) • w).2 s = lam • v.2 s + (1-lam) • w.2 s := by
              filter_upwards [Lp.coeFn_add (lam • v.2) ((1-lam) • w.2), Lp.coeFn_smul lam v.2,
                Lp.coeFn_smul (1-lam) w.2] with s ha hb hc
              simp only [Prod.snd_add, Prod.smul_snd]
              rw [ha, Pi.add_apply, hb, hc, Pi.smul_apply, Pi.smul_apply]
            have hz1 : (lam • x + (1-lam) • x').1 = lam • x.1 + (1-lam) • x'.1 := rfl
            obtain ⟨hxC, hxf, hxa⟩ := hx
            obtain ⟨hxC', hxf', hxa'⟩ := hx'
            refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
            · rw [hz1]; exact pr.C₁_convex hxC hxC' h0 h1' hsum
            · intro i
              rw [hz1]
              have := (pr.f₁_convex i).2 (Set.mem_univ x.1) (Set.mem_univ x'.1) h0 h1' hsum
              simp only [smul_eq_mul] at this
              show _ ≤ (lam • v + (1-lam) • w).1 i
              simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              nlinarith [hxf i, hxf' i]
            · filter_upwards [hz2, hw2, hxa, hxa'] with s ha hb hc hd
              rw [ha, hb, hz1]
              refine ⟨pr.C₂_convex hc.1 hd.1 h0 h1' hsum, fun i => ?_⟩
              have := (pr.f₂_convex i s).2 (Set.mem_univ (x.1, x.2 s)) (Set.mem_univ (x'.1, x'.2 s)) h0 h1' hsum
              simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at this
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              nlinarith [hc.2 i, hd.2 i]
            · have hi := hint x hxC (hxa.mono fun s hs => hs.1)
              have hi' := hint x' hxC' (hxa'.mono fun s hs => hs.1)
              have hA := (pr.f₁₀_convex).2 (Set.mem_univ x.1) (Set.mem_univ x'.1) h0 h1' hsum
              simp only [smul_eq_mul] at hA
              have hB : ∫ s, pr.f₂₀ s (lam • x + (1-lam) • x').1 ((lam • x + (1-lam) • x').2 s) ∂σ ≤
                  ∫ s, (lam * pr.f₂₀ s x.1 (x.2 s) + (1-lam) * pr.f₂₀ s x'.1 (x'.2 s)) ∂σ := by
                by_cases hzi : Integrable (fun s => pr.f₂₀ s (lam • x + (1-lam) • x').1 ((lam • x + (1-lam) • x').2 s)) σ
                · apply integral_mono_ae hzi ((hi.const_mul lam).add (hi'.const_mul (1-lam)))
                  filter_upwards [hz2] with s ha
                  rw [ha, hz1]
                  have := (pr.f₂₀_convex s).2 (Set.mem_univ (x.1, x.2 s)) (Set.mem_univ (x'.1, x'.2 s)) h0 h1' hsum
                  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at this
                  exact this
                · exfalso
                  apply hzi
                  apply hint
                  · rw [hz1]; exact pr.C₁_convex hxC hxC' h0 h1' hsum
                  · filter_upwards [hz2, hxa, hxa'] with s ha hc hd
                    rw [ha]; exact pr.C₂_convex hc.1 hd.1 h0 h1' hsum
              rw [integral_add (hi.const_mul lam) (hi'.const_mul (1-lam)), integral_const_mul,
                integral_const_mul] at hB
              rw [hz1] at hB ⊢
              nlinarith
          have hphic : ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 → ∀ (v w : USpace σ m₁ m₂) (b c : ℝ),
              pr.phi v < b → pr.phi w < c → pr.phi (lam • v + (1-lam) • w) ≤ ((lam * b + (1-lam) * c : ℝ) : EReal) := by
            intro lam h0 h1 v w b c hb hc
            obtain ⟨x, hx⟩ := iInf_lt_iff.1 hb
            obtain ⟨x', hx'⟩ := iInf_lt_iff.1 hc
            unfold Problem.F at hx hx'
            split_ifs at hx with hfx
            swap; · exact absurd hx (not_lt.2 le_top)
            split_ifs at hx' with hfx'
            swap; · exact absurd hx' (not_lt.2 le_top)
            obtain ⟨hf, hle⟩ := hcomb lam h0 h1 v w x x' hfx hfx'
            have hxr := EReal.coe_lt_coe_iff.1 hx
            have hxr' := EReal.coe_lt_coe_iff.1 hx'
            calc pr.phi (lam • v + (1-lam) • w) ≤ pr.F (lam • x + (1-lam) • x') (lam • v + (1-lam) • w) :=
                  iInf_le _ _
              _ = _ := by unfold Problem.F; rw [if_pos hf]
              _ ≤ _ := by
                apply EReal.coe_le_coe_iff.2
                have h1' : 0 ≤ 1 - lam := by linarith
                nlinarith
          have hmono : ∀ s t : ℝ, 0 < s → s ≤ t →
              ((s⁻¹ : ℝ) : EReal) * (pr.phi (s • u) - pr.phi 0) ≤
                ((t⁻¹ : ℝ) : EReal) * (pr.phi (t • u) - pr.phi 0) := by
            intro s t hs hst
            have ht : 0 < t := lt_of_lt_of_le hs hst
            rw [hr]
            have hne : ∀ v, pr.phi v ≠ ⊥ := fun v h => by
              have := hlow v; rw [h] at this; exact absurd this (not_le.2 (EReal.bot_lt_coe _))
            rcases eq_or_ne (pr.phi (t • u)) ⊤ with htop | htop
            · rw [htop, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 ht)]; exact le_top
            set b := (pr.phi (t • u)).toReal with hb
            have hbe : pr.phi (t • u) = (b : EReal) := (EReal.coe_toReal htop (hne _)).symm
            set lam := s / t with hlam
            have hl0 : 0 ≤ lam := div_nonneg hs.le ht.le
            have hl1 : lam ≤ 1 := (div_le_one ht).2 hst
            have hsu : s • u = lam • (t • u) + (1 - lam) • (0 : USpace σ m₁ m₂) := by
              rw [smul_zero, add_zero, smul_smul, hlam, div_mul_cancel₀ _ ht.ne']
            have hc : ∀ δ : ℝ, 0 < δ → pr.phi (s • u) ≤ ((lam * b + (1 - lam) * r + δ : ℝ) : EReal) := by
              intro δ hδ
              have := hphic lam hl0 hl1 (t • u) 0 (b + δ) (r + δ)
                (by rw [hbe]; exact EReal.coe_lt_coe_iff.2 (by linarith))
                (by rw [hr]; exact EReal.coe_lt_coe_iff.2 (by linarith))
              rw [← hsu] at this
              refine le_trans this (EReal.coe_le_coe_iff.2 (by nlinarith))
            have hstop : pr.phi (s • u) ≠ ⊤ := by
              intro h; have := hc 1 one_pos; rw [h] at this; exact absurd this (not_le.2 (EReal.coe_lt_top _))
            set c := (pr.phi (s • u)).toReal with hcdef
            have hce : pr.phi (s • u) = (c : EReal) := (EReal.coe_toReal hstop (hne _)).symm
            have hcle : c ≤ lam * b + (1 - lam) * r := by
              apply le_of_forall_pos_lt_add
              intro δ hδ
              have := hc (δ/2) (by linarith)
              rw [hce] at this
              have := EReal.coe_le_coe_iff.1 this
              linarith
            rw [hce, hbe, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul]
            apply EReal.coe_le_coe_iff.2
            have h1 : c - r ≤ lam * (b - r) := by linarith
            rw [hlam] at h1
            rw [inv_mul_le_iff₀ hs]
            calc c - r ≤ s / t * (b - r) := h1
              _ = s * (t⁻¹ * (b - r)) := by field_simp
          have hweak : pr.supD ≤ pr.phi 0 := by
            unfold Problem.supD
            apply iSup_le; intro y
            unfold Problem.dualObj Problem.phi
            apply le_iInf; intro x
            refine le_trans (iInf_le _ x) ?_
            unfold Problem.Lag
            refine le_trans (iInf_le _ 0) ?_
            have h0 : pairUY (0 : USpace σ m₁ m₂) y = 0 := by
              unfold pairUY
              have : (∫ s, (0 : USpace σ m₁ m₂).2 s ⬝ᵥ y.2 s ∂σ) = 0 := by
                apply integral_eq_zero_of_ae
                filter_upwards [Lp.coeFn_zero (Fin m₂ → ℝ) ⊤ σ] with s hs
                simp only [Prod.snd_zero] at hs ⊢
                rw [hs]; simp
              rw [this]; simp
            rw [h0]; simp
          -- toolkit
          have hB2 : ∃ B : ℝ, 0 ≤ B ∧ ∀ i s (x₁ : Fin n₁ → ℝ) (z : Fin n₂ → ℝ),
              (∀ k, |x₁ k| ≤ R) → (∀ j, |z j| ≤ R) → |pr.f₂ i s x₁ z| ≤ B := by
            choose bd hbd using pr.f₂_bounded
            have hper : ∀ i, ∃ Bi : ℝ, ∀ s (x₁ : Fin n₁ → ℝ) (z : Fin n₂ → ℝ),
                (∀ k, |x₁ k| ≤ R) → (∀ j, |z j| ≤ R) → |pr.f₂ i s x₁ z| ≤ Bi := by
              intro i
              have hc1 : ∀ s, ConvexOn ℝ Set.univ (fun a : Fin n₁ → ℝ => pr.f₂ i s a 0) := by
                intro s
                have := (pr.f₂_convex i s).comp_linearMap (LinearMap.inl ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ))
                simpa [Function.comp_def] using this
              have hc2 : ∀ s, ConvexOn ℝ Set.univ (fun b : Fin n₂ → ℝ => pr.f₂ i s 0 b) := by
                intro s
                have := (pr.f₂_convex i s).comp_linearMap (LinearMap.inr ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ))
                simpa [Function.comp_def] using this
              set D₁ : ℝ := ∑ k, (bd i (Pi.single k ((n₁:ℝ)*(2*R))) 0 +
                bd i (Pi.single k (-((n₁:ℝ)*(2*R)))) 0) + bd i 0 0 with hD₁
              set D₂ : ℝ := ∑ k, (bd i 0 (Pi.single k ((n₂:ℝ)*(2*R))) +
                bd i 0 (Pi.single k (-((n₂:ℝ)*(2*R))))) + bd i 0 0 with hD₂
              have hupper : ∀ s (x₁ : Fin n₁ → ℝ) (z : Fin n₂ → ℝ),
                  (∀ k, |x₁ k| ≤ R) → (∀ j, |z j| ≤ R) → pr.f₂ i s x₁ z ≤ (D₁ + D₂) / 2 := by
                intro s x₁ z hx hz
                have h1 : pr.f₂ i s (2 • x₁) 0 ≤ D₁ := by
                  have := key n₁ _ (hc1 s) (2*R) (2 • x₁) (fun k => by
                    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; norm_num; linarith [hx k])
                  refine le_trans this ?_
                  exact add_le_add (Finset.sum_le_sum fun k _ => add_le_add (hbd _ _ _ s) (hbd _ _ _ s))
                    (hbd _ _ _ s)
                have h2 : pr.f₂ i s 0 (2 • z) ≤ D₂ := by
                  have := key n₂ _ (hc2 s) (2*R) (2 • z) (fun k => by
                    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; norm_num; linarith [hz k])
                  refine le_trans this ?_
                  exact add_le_add (Finset.sum_le_sum fun k _ => add_le_add (hbd _ _ _ s) (hbd _ _ _ s))
                    (hbd _ _ _ s)
                have h3 := (pr.f₂_convex i s).2 (Set.mem_univ ((2 • x₁, (0 : Fin n₂ → ℝ))))
                  (Set.mem_univ (((0 : Fin n₁ → ℝ), 2 • z))) (by norm_num : (0:ℝ) ≤ 1/2)
                  (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
                have he : (1/2:ℝ) • (2 • x₁, (0 : Fin n₂ → ℝ)) + (1/2:ℝ) • ((0 : Fin n₁ → ℝ), 2 • z) =
                    (x₁, z) := by
                  ext k <;> simp
                simp only [he, smul_eq_mul] at h3
                linarith
              refine ⟨(D₁ + D₂) / 2 + 2 * bd i 0 0, ?_⟩
              intro s x₁ z hx hz
              have hb0 : 0 ≤ bd i 0 0 := le_trans (abs_nonneg _) (hbd i 0 0 s)
              have hu := hupper s x₁ z hx hz
              have hu' := hupper s (-x₁) (-z) (fun k => by simpa using hx k) (fun j => by simpa using hz j)
              have hl := klow (fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) => pr.f₂ i s p.1 p.2)
                (pr.f₂_convex i s) (x₁, z)
              simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_neg, Prod.snd_neg] at hl
              have h00 := (abs_le.1 (hbd i 0 0 s)).1
              rw [abs_le]
              constructor <;> linarith
            choose Bi hBi using hper
            refine ⟨∑ i, |Bi i|, Finset.sum_nonneg (fun i _ => abs_nonneg _), ?_⟩
            intro i s x₁ z hx hz
            calc |pr.f₂ i s x₁ z| ≤ Bi i := hBi i s x₁ z hx hz
              _ ≤ |Bi i| := le_abs_self _
              _ ≤ ∑ i, |Bi i| := Finset.single_le_sum (f := fun i => |Bi i|)
                  (fun i _ => abs_nonneg _) (Finset.mem_univ i)
          obtain ⟨B₂, hB₂0, hB₂⟩ := hB2
          have hmeas0 : ∀ (a : Fin n₁ → ℝ) (z : S → Fin n₂ → ℝ), AEStronglyMeasurable z σ →
              AEStronglyMeasurable (fun s => pr.f₂₀ s a (z s)) σ := by
            intro a z hz
            have hcont : ∀ s, Continuous (fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) => pr.f₂₀ s p.1 p.2) :=
              fun s => (pr.f₂₀_convex s).locallyLipschitz.continuous
            have hmeas : Measurable (Function.uncurry (fun (w : Fin n₂ → ℝ) (s : S) => pr.f₂₀ s a w)) :=
              measurable_uncurry_of_continuous_of_measurable
                (fun s => (hcont s).comp (Continuous.prodMk continuous_const continuous_id))
                (fun w => pr.f₂₀_measurable a w)
            exact (hmeas.comp_aemeasurable (hz.aemeasurable.prodMk measurable_id.aemeasurable)).aestronglyMeasurable
          have hmeas2 : ∀ i (a : Fin n₁ → ℝ) (z : S → Fin n₂ → ℝ), AEStronglyMeasurable z σ →
              AEStronglyMeasurable (fun s => pr.f₂ i s a (z s)) σ := by
            intro i a z hz
            have hcont : ∀ s, Continuous (fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) => pr.f₂ i s p.1 p.2) :=
              fun s => (pr.f₂_convex i s).locallyLipschitz.continuous
            have hmeas : Measurable (Function.uncurry (fun (w : Fin n₂ → ℝ) (s : S) => pr.f₂ i s a w)) :=
              measurable_uncurry_of_continuous_of_measurable
                (fun s => (hcont s).comp (Continuous.prodMk continuous_const continuous_id))
                (fun w => pr.f₂_measurable i a w)
            exact (hmeas.comp_aemeasurable (hz.aemeasurable.prodMk measurable_id.aemeasurable)).aestronglyMeasurable
          have hu2 : ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ s ∂σ, ∀ i, |u.2 s i| ≤ K := by
            refine ⟨‖u.2‖, norm_nonneg _, ?_⟩
            filter_upwards [ae_le_eLpNormEssSup (μ := σ) (f := (u.2 : S → Fin m₂ → ℝ))] with s hs i
            have hfin : eLpNorm (u.2 : S → Fin m₂ → ℝ) ⊤ σ ≠ ⊤ := Lp.eLpNorm_ne_top _
            rw [eLpNorm_exponent_top] at hfin
            have h1 : ‖u.2 s‖ ≤ ‖u.2‖ := by
              rw [Lp.norm_def, eLpNorm_exponent_top]
              rw [← ofReal_norm_eq_enorm] at hs
              exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hs
            exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u.2 s) i) h1
          have MAIN : ∀ (T a : ℝ), 0 ≤ T →
              (∀ τ ∈ Set.Icc (0:ℝ) T, ((r + τ * a : ℝ) : EReal) ≤ pr.phi (τ • u)) →
              ∀ ε : ℝ, 0 < ε → ∃ y ∈ Y₀ σ m₁ m₂, ((r - ε : ℝ) : EReal) ≤ pr.dualObj y ∧
                T * (pairUY u y + a) ≤ ε := by
            intro T a hT HT ε hε
            -- Hilbert-space setup
            let H := Lp (EuclideanSpace ℝ (Fin n₂)) 2 σ
            let Hs := WithLp 2 (EuclideanSpace ℝ (Fin n₁) × WithLp 2 (H × ℝ))
            let p1 : Hs → (Fin n₁ → ℝ) := fun x => WithLp.ofLp (WithLp.ofLp x).1
            let p2 : Hs → H := fun x => (WithLp.ofLp (WithLp.ofLp x).2).1
            let p3 : Hs → ℝ := fun x => (WithLp.ofLp (WithLp.ofLp x).2).2
            let q2 : Hs → S → (Fin n₂ → ℝ) := fun x s => WithLp.ofLp (p2 x s)
            let Φ : Hs → YSpace σ m₁ m₂ → ℝ := fun x y =>
              pr.f₁₀ (p1 x) + ∑ i, y.1 i * (pr.f₁ i (p1 x) - p3 x * u.1 i) +
                (∫ s, (pr.f₂₀ s (p1 x) (q2 x s) +
                  ∑ i, y.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i)) ∂σ) - p3 x * a
            let Xs : Set Hs := {x | p1 x ∈ pr.C₁ ∧ (∀ᵐ s ∂σ, q2 x s ∈ pr.C₂) ∧ p3 x ∈ Set.Icc 0 T}
            have P5 : ∀ x ∈ Xs, (r : EReal) ≤ ⨆ y ∈ Y₀ σ m₁ m₂, ((Φ x y : ℝ) : EReal) := by
              intro x hx
              obtain ⟨hx1, hx2, hx3⟩ := hx
              have hp1b : ∀ k, |p1 x k| ≤ R := hRC₁ _ hx1
              have hq2m : AEStronglyMeasurable (q2 x) σ :=
                (PiLp.continuous_ofLp 2 (fun _ : Fin n₂ => ℝ)).comp_aestronglyMeasurable
                  (Lp.aestronglyMeasurable (p2 x))
              have hq2b : ∀ᵐ s ∂σ, ‖q2 x s‖ ≤ R := by
                filter_upwards [hx2] with s hs
                exact (pi_norm_le_iff_of_nonneg hR0).2 (fun j => by
                  rw [Real.norm_eq_abs]; exact hRC₂ _ hs j)
              let x' : XSpace σ n₁ n₂ := (p1 x, (memLp_top_of_bound hq2m R hq2b).toLp (q2 x))
              have hx'2 : ∀ᵐ s ∂σ, x'.2 s = q2 x s := MemLp.coeFn_toLp (memLp_top_of_bound hq2m R hq2b)
              have hint' : Integrable (fun s => pr.f₂₀ s (p1 x) (q2 x s)) σ := by
                have := hint x' hx1 (by filter_upwards [hx'2, hx2] with s h1 h2; rw [h1]; exact h2)
                refine this.congr ?_
                filter_upwards [hx'2] with s hs
                show pr.f₂₀ s (p1 x) (x'.2 s) = _
                rw [hs]
              -- value of Φ when the second-stage multiplier is (a.e.) zero
              have hΦ1 : ∀ y1 : Fin m₁ → ℝ, Φ x (y1, 0) = pr.f₁₀ (p1 x) +
                  ∑ i, y1 i * (pr.f₁ i (p1 x) - p3 x * u.1 i) + (∫ s, pr.f₂₀ s (p1 x) (q2 x s) ∂σ) - p3 x * a := by
                intro y1
                simp only [Φ]
                congr 2
                apply integral_congr_ae
                filter_upwards [Lp.coeFn_zero (Fin m₂ → ℝ) 1 σ] with s hs
                simp [hs]
              have hY1 : ∀ y1 : Fin m₁ → ℝ, (∀ i, 0 ≤ y1 i) → ((y1, 0) : YSpace σ m₁ m₂) ∈ Y₀ σ m₁ m₂ := by
                intro y1 hy1
                refine ⟨hy1, ?_⟩
                filter_upwards [Lp.coeFn_zero (Fin m₂ → ℝ) 1 σ] with s hs
                intro i
                simp [hs]
              by_cases h1 : ∀ i, pr.f₁ i (p1 x) ≤ p3 x * u.1 i
              · by_cases h2 : ∀ᵐ s ∂σ, ∀ i, pr.f₂ i s (p1 x) (q2 x s) ≤ p3 x * u.2 s i
                · -- feasible case
                  have hfeas : pr.Feasible x' (p3 x • u) := by
                    refine ⟨hx1, fun i => ?_, ?_⟩
                    · show pr.f₁ i (p1 x) ≤ (p3 x • u.1) i
                      simpa using h1 i
                    · filter_upwards [hx'2, hx2, h2, Lp.coeFn_smul (p3 x) u.2] with s e1 e2 e3 e4
                      refine ⟨by rw [e1]; exact e2, fun i => ?_⟩
                      show pr.f₂ i s (p1 x) (x'.2 s) ≤ (p3 x • u.2) s i
                      rw [e4, e1]
                      simpa using e3 i
                  have hF : pr.phi (p3 x • u) ≤
                      ((pr.f₁₀ (p1 x) + ∫ s, pr.f₂₀ s (p1 x) (q2 x s) ∂σ : ℝ) : EReal) := by
                    refine le_trans (iInf_le _ x') ?_
                    unfold Problem.F
                    rw [if_pos hfeas]
                    apply le_of_eq
                    congr 2
                    apply integral_congr_ae
                    filter_upwards [hx'2] with s hs
                    show pr.f₂₀ s (p1 x) (x'.2 s) = _
                    rw [hs]
                  have hT := EReal.coe_le_coe_iff.1 (le_trans (HT (p3 x) hx3) hF)
                  refine le_trans ?_ (le_iSup₂_of_le ((0 : Fin m₁ → ℝ), (0 : Lp (Fin m₂ → ℝ) 1 σ))
                    (hY1 0 (fun i => le_rfl)) le_rfl)
                  rw [hΦ1]
                  apply EReal.coe_le_coe_iff.2
                  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
                  linarith
                · -- second-stage infeasible
                  suffices hM : ∀ M : ℝ, ∃ y ∈ Y₀ σ m₁ m₂, M ≤ Φ x y by
                    obtain ⟨y, hy, hMy⟩ := hM r
                    exact le_trans (EReal.coe_le_coe_iff.2 hMy) (le_iSup₂_of_le y hy le_rfl)
                  intro M
                  rw [ae_all_iff] at h2
                  push_neg at h2
                  obtain ⟨i, hi⟩ := h2
                  obtain ⟨K₀, hK₀, hK₀u⟩ := hu2
                  set g : S → ℝ := fun s => pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i with hg
                  have gm : AEStronglyMeasurable g σ :=
                    (hmeas2 i _ _ hq2m).sub (((continuous_apply i).comp_aestronglyMeasurable
                      (Lp.aestronglyMeasurable u.2)).const_mul (p3 x))
                  set C : ℝ := B₂ + |p3 x| * K₀ with hC
                  have hC0 : 0 ≤ C := by positivity
                  have gb : ∀ᵐ s ∂σ, |g s| ≤ C := by
                    filter_upwards [hx2, hK₀u] with s hs hk
                    have e1 := hB₂ i s (p1 x) (q2 x s) hp1b (hRC₂ _ hs)
                    have e2 : |p3 x * u.2 s i| ≤ |p3 x| * K₀ := by
                      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hk i) (abs_nonneg _)
                    calc |g s| ≤ |pr.f₂ i s (p1 x) (q2 x s)| + |p3 x * u.2 s i| := abs_sub _ _
                      _ ≤ C := by rw [hC]; linarith
                  let w : S → (Fin m₂ → ℝ) := fun s => Pi.single i (max (g s) 0)
                  have wm : AEStronglyMeasurable w σ := by
                    have hc : Continuous (fun t : ℝ => (Pi.single i t : Fin m₂ → ℝ)) := continuous_single (A := fun _ : Fin m₂ => ℝ) i
                    exact hc.comp_aestronglyMeasurable (gm.sup aestronglyMeasurable_const)
                  have wb : ∀ᵐ s ∂σ, ‖w s‖ ≤ C := by
                    filter_upwards [gb] with s hs
                    refine (pi_norm_le_iff_of_nonneg hC0).2 (fun j => ?_)
                    rw [Real.norm_eq_abs]
                    by_cases hj : j = i
                    · subst hj
                      simp only [w, Pi.single_eq_same]
                      rw [abs_of_nonneg (le_max_right _ _)]
                      exact max_le (le_trans (le_abs_self _) hs) hC0
                    · simp [w, Pi.single_apply, hj, hC0]
                  let y2 : Lp (Fin m₂ → ℝ) 1 σ := (MemLp.of_bound wm C wb).toLp w
                  have hy2 : ∀ᵐ s ∂σ, y2 s = w s := MemLp.coeFn_toLp (MemLp.of_bound wm C wb)
                  set h : S → ℝ := fun s => max (g s) 0 * g s with hh
                  have hhm : AEStronglyMeasurable h σ := (gm.sup aestronglyMeasurable_const).mul gm
                  have hhi : Integrable h σ := by
                    refine Integrable.of_bound hhm (C * C) ?_
                    filter_upwards [gb] with s hs
                    rw [Real.norm_eq_abs, hh]
                    simp only
                    rw [abs_mul]
                    have : |max (g s) 0| ≤ C := by
                      rw [abs_of_nonneg (le_max_right _ _)]
                      exact max_le (le_trans (le_abs_self _) hs) hC0
                    exact mul_le_mul this hs (abs_nonneg _) hC0
                  have hh0 : ∀ s, 0 ≤ h s := by
                    intro s
                    simp only [hh]
                    rcases le_total 0 (g s) with hgs | hgs
                    · rw [max_eq_left hgs]; exact mul_self_nonneg _
                    · rw [max_eq_right hgs]; simp
                  have hIpos : 0 < ∫ s, h s ∂σ := by
                    rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hh0) hhi]
                    have hsupp : Function.support h = {s | p3 x * u.2 s i < pr.f₂ i s (p1 x) (q2 x s)} := by
                      ext s
                      simp only [Function.mem_support, Set.mem_setOf_eq, hh, hg, not_le]
                      constructor
                      · intro hne
                        by_contra hc
                        push_neg at hc
                        apply hne
                        rw [max_eq_right (by linarith)]; simp
                      · intro hlt hz
                        have : 0 < pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i := by linarith
                        rw [max_eq_left this.le] at hz
                        exact (mul_self_pos.2 this.ne').ne' hz
                    have hne : σ (Function.support h) ≠ 0 := by
                      rw [hsupp]; exact MeasureTheory.frequently_ae_iff.1 hi
                    exact pos_iff_ne_zero.2 hne
                  set base : ℝ := pr.f₁₀ (p1 x) + (∫ s, pr.f₂₀ s (p1 x) (q2 x s) ∂σ) - p3 x * a with hbase
                  set K : ℝ := max 0 ((M - base) / ∫ s, h s ∂σ) with hK
                  have hK0 : 0 ≤ K := le_max_left _ _
                  have hKI : M - base ≤ K * ∫ s, h s ∂σ := by
                    have := le_max_right 0 ((M - base) / ∫ s, h s ∂σ)
                    rw [← hK] at this
                    rwa [div_le_iff₀ hIpos] at this
                  refine ⟨((0 : Fin m₁ → ℝ), K • y2), ⟨fun _ => le_rfl, ?_⟩, ?_⟩
                  · filter_upwards [Lp.coeFn_smul K y2, hy2] with s e1 e2 j
                    show 0 ≤ (K • y2) s j
                    rw [e1, Pi.smul_apply, e2]
                    simp only [w, Pi.smul_apply, smul_eq_mul]
                    apply mul_nonneg hK0
                    by_cases hj : j = i
                    · subst hj; simp
                    · simp [Pi.single_apply, hj]
                  · have hint2 : (∫ s, (pr.f₂₀ s (p1 x) (q2 x s) + ∑ j, ((0 : Fin m₁ → ℝ), K • y2).2 s j *
                        (pr.f₂ j s (p1 x) (q2 x s) - p3 x * u.2 s j)) ∂σ) =
                        (∫ s, pr.f₂₀ s (p1 x) (q2 x s) ∂σ) + K * ∫ s, h s ∂σ := by
                      rw [← integral_const_mul, ← integral_add hint' (hhi.const_mul K)]
                      apply integral_congr_ae
                      filter_upwards [Lp.coeFn_smul K y2, hy2] with s e1 e2
                      show _ + ∑ j, (K • y2) s j * _ = _
                      rw [e1]
                      simp only [Pi.smul_apply, e2, w, smul_eq_mul]
                      simp [Pi.single_apply, hh, hg]
                      ring
                    show M ≤ pr.f₁₀ (p1 x) + ∑ i, (0 : Fin m₁ → ℝ) i * (pr.f₁ i (p1 x) - p3 x * u.1 i) +
                      (∫ s, (pr.f₂₀ s (p1 x) (q2 x s) + ∑ j, ((0 : Fin m₁ → ℝ), K • y2).2 s j *
                        (pr.f₂ j s (p1 x) (q2 x s) - p3 x * u.2 s j)) ∂σ) - p3 x * a
                    rw [hint2]
                    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
                    linarith
              · -- first-stage infeasible
                suffices hM : ∀ M : ℝ, ∃ y ∈ Y₀ σ m₁ m₂, M ≤ Φ x y by
                  obtain ⟨y, hy, hMy⟩ := hM r
                  exact le_trans (EReal.coe_le_coe_iff.2 hMy) (le_iSup₂_of_le y hy le_rfl)
                intro M
                push_neg at h1
                obtain ⟨i, hi⟩ := h1
                set c : ℝ := pr.f₁ i (p1 x) - p3 x * u.1 i with hc
                have hc0 : 0 < c := by rw [hc]; linarith
                set base : ℝ := pr.f₁₀ (p1 x) + (∫ s, pr.f₂₀ s (p1 x) (q2 x s) ∂σ) - p3 x * a with hbase
                set K : ℝ := max 0 ((M - base) / c) with hK
                have hK0 : 0 ≤ K := le_max_left _ _
                have hKc : M - base ≤ K * c := by
                  have := le_max_right 0 ((M - base) / c)
                  rw [← hK] at this
                  rwa [div_le_iff₀ hc0] at this
                refine ⟨((Pi.single i K : Fin m₁ → ℝ), 0), hY1 _ (fun j => ?_), ?_⟩
                · by_cases hj : j = i
                  · subst hj; simpa using hK0
                  · simp [Pi.single_apply, hj]
                · rw [hΦ1]
                  have hs : ∑ j, (Pi.single i K : Fin m₁ → ℝ) j * (pr.f₁ j (p1 x) - p3 x * u.1 j) = K * c := by
                    simp [Pi.single_apply, hc]
                  rw [hs]
                  linarith
            have P6 : ∀ y ∈ Y₀ σ m₁ m₂, ∀ c : ℝ, (∀ x ∈ Xs, c ≤ Φ x y) →
                (c : EReal) ≤ pr.dualObj y ∧ c ≤ r - T * (pairUY u y + a) := by
              intro y hy c hc
              obtain ⟨hy1, hy2⟩ := hy
              have hyi : ∀ i, Integrable (fun s => y.2 s i) σ := fun i =>
                memLp_one_iff_integrable.1
                  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ => ℝ) i).comp_memLp y.2)
              have htopi : ∀ (w : Lp (Fin m₂ → ℝ) ⊤ σ) i, MemLp (fun s => w s i) ⊤ σ := fun w i =>
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ => ℝ) i).comp_memLp w
              have hdotint : ∀ (w : Lp (Fin m₂ → ℝ) ⊤ σ), Integrable (fun s => w s ⬝ᵥ y.2 s) σ := by
                intro w
                simp only [dotProduct]
                refine integrable_finset_sum _ (fun i _ => ?_)
                have := (hyi i).mul_of_top_left (htopi w i)
                refine this.congr (Filter.Eventually.of_forall fun s => ?_)
                simp only [Pi.mul_apply]; ring
              have hbuild : ∀ (x : XSpace σ n₁ n₂) (v : USpace σ m₁ m₂) (τ : ℝ), 0 ≤ τ → τ ≤ T →
                  pr.Feasible x v →
                  c ≤ (pr.f₁₀ x.1 + ∫ s, pr.f₂₀ s x.1 (x.2 s) ∂σ) + pairUY v y - τ * pairUY u y - τ * a := by
                intro x v τ hτ0 hτT hfx
                obtain ⟨hxC, hxf, hxa⟩ := hfx
                let g : S → EuclideanSpace ℝ (Fin n₂) := fun s => (EuclideanSpace.equiv (Fin n₂) ℝ).symm (x.2 s)
                have hg : MemLp g 2 σ :=
                  (((EuclideanSpace.equiv (Fin n₂) ℝ).symm : (Fin n₂ → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n₂)).comp_memLp x.2).mono_exponent le_top
                let h : H := hg.toLp g
                let xs : Hs := WithLp.toLp 2 (WithLp.toLp 2 x.1, WithLp.toLp 2 (h, τ))
                have hp1 : p1 xs = x.1 := rfl
                have hp3 : p3 xs = τ := rfl
                have hq : ∀ᵐ s ∂σ, q2 xs s = x.2 s := by
                  filter_upwards [hg.coeFn_toLp] with s hs
                  show WithLp.ofLp (h s) = x.2 s
                  rw [hs]; rfl
                have hxs : xs ∈ Xs := ⟨hxC, by filter_upwards [hq, hxa] with s hs1 hs2; rw [hs1]; exact hs2.1,
                  ⟨hτ0, hτT⟩⟩
                have h1 := hc xs hxs
                refine le_trans h1 ?_
                show pr.f₁₀ (p1 xs) + ∑ i, y.1 i * (pr.f₁ i (p1 xs) - p3 xs * u.1 i) +
                  (∫ s, (pr.f₂₀ s (p1 xs) (q2 xs s) +
                    ∑ i, y.2 s i * (pr.f₂ i s (p1 xs) (q2 xs s) - p3 xs * u.2 s i)) ∂σ) - p3 xs * a ≤ _
                rw [hp1, hp3]
                have hI : (∫ s, (pr.f₂₀ s x.1 (q2 xs s) +
                    ∑ i, y.2 s i * (pr.f₂ i s x.1 (q2 xs s) - τ * u.2 s i)) ∂σ) =
                    ∫ s, (pr.f₂₀ s x.1 (x.2 s) + ∑ i, y.2 s i * (pr.f₂ i s x.1 (x.2 s) - τ * u.2 s i)) ∂σ := by
                  apply integral_congr_ae; filter_upwards [hq] with s hs; rw [hs]
                rw [hI]
                have hi0 := hint x hxC (hxa.mono fun s hs => hs.1)
                have hf2m : ∀ i, MemLp (fun s => pr.f₂ i s x.1 (x.2 s)) ⊤ σ := fun i =>
                  memLp_top_of_bound (hmeas2 i x.1 _ (Lp.aestronglyMeasurable x.2)) B₂
                    (by filter_upwards [hxa] with s hs; rw [Real.norm_eq_abs]
                        exact hB₂ i s x.1 (x.2 s) (hRC₁ _ hxC) (hRC₂ _ hs.1))
                have hi2 : Integrable (fun s => ∑ i, y.2 s i * (pr.f₂ i s x.1 (x.2 s) - τ * u.2 s i)) σ :=
                  integrable_finset_sum _ (fun i _ =>
                    (hyi i).mul_of_top_left ((hf2m i).sub ((htopi u.2 i).const_mul τ)))
                have hiv := hdotint v.2
                have hiu := hdotint u.2
                have hvu : Integrable (fun s => v.2 s ⬝ᵥ y.2 s - τ * (u.2 s ⬝ᵥ y.2 s)) σ :=
                  hiv.sub (hiu.const_mul τ)
                have hmono : ∫ s, (pr.f₂₀ s x.1 (x.2 s) + ∑ i, y.2 s i * (pr.f₂ i s x.1 (x.2 s) - τ * u.2 s i)) ∂σ
                    ≤ ∫ s, (pr.f₂₀ s x.1 (x.2 s) + (v.2 s ⬝ᵥ y.2 s - τ * (u.2 s ⬝ᵥ y.2 s))) ∂σ := by
                  apply integral_mono_ae (hi0.add hi2) (hi0.add hvu)
                  filter_upwards [hxa, hy2] with s hs hys
                  simp only [Pi.add_apply]
                  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine add_le_add le_rfl ?_
                  apply Finset.sum_le_sum
                  intro i _
                  have := hs.2 i
                  have := hys i
                  nlinarith
                have e1 : ∫ s, (pr.f₂₀ s x.1 (x.2 s) + (v.2 s ⬝ᵥ y.2 s - τ * (u.2 s ⬝ᵥ y.2 s))) ∂σ =
                    (∫ s, pr.f₂₀ s x.1 (x.2 s) ∂σ) + ∫ s, (v.2 s ⬝ᵥ y.2 s - τ * (u.2 s ⬝ᵥ y.2 s)) ∂σ :=
                  integral_add hi0 hvu
                have e2 : ∫ s, (v.2 s ⬝ᵥ y.2 s - τ * (u.2 s ⬝ᵥ y.2 s)) ∂σ =
                    (∫ s, v.2 s ⬝ᵥ y.2 s ∂σ) - ∫ s, τ * (u.2 s ⬝ᵥ y.2 s) ∂σ :=
                  integral_sub hiv (hiu.const_mul τ)
                have e3 : ∫ s, τ * (u.2 s ⬝ᵥ y.2 s) ∂σ = τ * ∫ s, u.2 s ⬝ᵥ y.2 s ∂σ :=
                  integral_const_mul τ _
                have hfirst : ∑ i, y.1 i * (pr.f₁ i x.1 - τ * u.1 i) ≤ v.1 ⬝ᵥ y.1 - τ * (u.1 ⬝ᵥ y.1) := by
                  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
                  apply Finset.sum_le_sum
                  intro i _
                  have := hxf i
                  have := hy1 i
                  nlinarith
                unfold pairUY
                nlinarith
              constructor
              · unfold Problem.dualObj Problem.Lag
                refine le_iInf fun x => le_iInf fun v => ?_
                unfold Problem.F
                split_ifs with hf
                · rw [← EReal.coe_add]
                  apply EReal.coe_le_coe_iff.2
                  have := hbuild x v 0 le_rfl hT hf
                  simp only [zero_mul, sub_zero] at this
                  linarith
                · rw [EReal.coe_add_top]; exact le_top
              · apply le_of_forall_pos_lt_add
                intro δ hδ
                have hlt : pr.phi 0 < ((r + δ / 2 : ℝ) : EReal) := by
                  rw [hr]; exact EReal.coe_lt_coe_iff.2 (by linarith)
                obtain ⟨x, hx⟩ := iInf_lt_iff.1 hlt
                unfold Problem.F at hx
                split_ifs at hx with hf
                swap; · exact absurd hx (not_lt.2 le_top)
                have hcost := EReal.coe_lt_coe_iff.1 hx
                have := hbuild x 0 T hT le_rfl hf
                have h0 : pairUY (0 : USpace σ m₁ m₂) y = 0 := by
                  unfold pairUY
                  have : (∫ s, (0 : USpace σ m₁ m₂).2 s ⬝ᵥ y.2 s ∂σ) = 0 := by
                    rw [← integral_zero S ℝ (μ := σ)]
                    apply integral_congr_ae
                    filter_upwards [Lp.coeFn_zero (E := Fin m₂ → ℝ) (p := ⊤) (μ := σ)] with s hs
                    simp only [Prod.snd_zero] at hs ⊢
                    rw [hs]; simp
                  rw [this]; simp
                rw [h0] at this
                linarith
            have PXb : Bornology.IsBounded Xs := by
              have heu : ∀ (m : ℕ) (v : EuclideanSpace ℝ (Fin m)), (∀ i, |WithLp.ofLp v i| ≤ R) →
                  ‖v‖ ≤ (m + 1) * R := by
                intro m v hv
                have h1 : ‖v‖ ^ 2 ≤ m * R ^ 2 := by
                  rw [EuclideanSpace.real_norm_sq_eq]
                  calc ∑ i, (v i) ^ 2 ≤ ∑ _i : Fin m, R ^ 2 := by
                        apply Finset.sum_le_sum; intro i _
                        have := hv i
                        have h2 : |v i| ≤ R := this
                        nlinarith [abs_nonneg (v i), sq_abs (v i)]
                    _ = m * R ^ 2 := by simp
                have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
                by_contra hc
                rw [not_le] at hc
                have h3 := mul_self_lt_mul_self (by positivity : 0 ≤ ((m:ℝ) + 1) * R) hc
                nlinarith [norm_nonneg v, sq_nonneg R]
              rw [Metric.isBounded_iff_subset_closedBall 0]
              refine ⟨(n₁ + 1) * R + (n₂ + 1) * R + T, ?_⟩
              intro x hx
              obtain ⟨hx1, hx2, hx3⟩ := hx
              rw [Metric.mem_closedBall, dist_zero_right]
              have hA : ‖(WithLp.ofLp x).1‖ ≤ (n₁ + 1) * R := heu n₁ _ (hRC₁ _ hx1)
              have hB : ‖p2 x‖ ≤ (n₂ + 1) * R := by
                have := Lp.norm_le_of_ae_bound (f := p2 x) (C := (n₂ + 1) * R) (by positivity)
                  (by filter_upwards [hx2] with s hs; exact heu n₂ _ (hRC₂ _ hs))
                have h1 : measureUnivNNReal σ = 1 := by simp [measureUnivNNReal]
                rw [h1] at this; simpa using this
              have hC : ‖p3 x‖ ≤ T := by
                rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx3.1, hx3.2]
              have e1 := WithLp.prod_norm_sq_eq_of_L2 x
              have e2 := WithLp.prod_norm_sq_eq_of_L2 (WithLp.ofLp x).2
              have e3 : ‖(WithLp.ofLp x).fst‖ ≤ (n₁ + 1) * R := hA
              have e4 : ‖(WithLp.ofLp (WithLp.ofLp x).2).fst‖ ≤ (n₂ + 1) * R := hB
              have e5 : ‖(WithLp.ofLp (WithLp.ofLp x).2).snd‖ ≤ T := hC
              simp only [WithLp.fst, WithLp.snd] at e1 e2
              set A := ‖(WithLp.ofLp x).fst‖
              set B := ‖(WithLp.ofLp (WithLp.ofLp x).2).fst‖
              set C := ‖(WithLp.ofLp (WithLp.ofLp x).2).snd‖
              have hA0 : 0 ≤ A := norm_nonneg _
              have hB0 : 0 ≤ B := norm_nonneg _
              have hC0 : 0 ≤ C := norm_nonneg _
              have f2 : ‖(WithLp.ofLp x).2‖ ≤ B + C := by
                nlinarith [norm_nonneg (WithLp.ofLp x).2]
              nlinarith [norm_nonneg x, norm_nonneg (WithLp.ofLp x).2]
            have PXc : IsClosed Xs := by
              have hp1 : Continuous p1 := by
                show Continuous (fun x : Hs => WithLp.ofLp (WithLp.ofLp x).1)
                fun_prop
              have hp2 : Continuous p2 := by
                show Continuous (fun x : Hs => (WithLp.ofLp (WithLp.ofLp x).2).1)
                fun_prop
              have hp3 : Continuous p3 := by
                show Continuous (fun x : Hs => (WithLp.ofLp (WithLp.ofLp x).2).2)
                fun_prop
              have hK : IsClosed {h : H | ∀ᵐ s ∂σ, WithLp.ofLp (h s) ∈ pr.C₂} := by
                rw [← isSeqClosed_iff_isClosed]
                intro f h hf hlim
                have hm := tendstoInMeasure_of_tendsto_Lp hlim
                obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
                have hall : ∀ᵐ s ∂σ, ∀ i, WithLp.ofLp (f (ns i) s) ∈ pr.C₂ :=
                  ae_all_iff.2 (fun i => hf (ns i))
                show ∀ᵐ s ∂σ, WithLp.ofLp (h s) ∈ pr.C₂
                filter_upwards [hns, hall] with s hs1 hs2
                have hc : Continuous (fun v : EuclideanSpace ℝ (Fin n₂) => WithLp.ofLp v) := by fun_prop
                exact pr.C₂_closed.mem_of_tendsto ((hc.tendsto _).comp hs1) (Eventually.of_forall hs2)
              exact (pr.C₁_closed.preimage hp1).inter ((hK.preimage hp2).inter (isClosed_Icc.preimage hp3))
            have Pconv : Convex ℝ Xs := by
              intro x hx x' hx' a b ha hb hab
              obtain ⟨hx1, hx2, hx3⟩ := hx
              obtain ⟨hx1', hx2', hx3'⟩ := hx'
              have e2 : p2 (a • x + b • x') = a • p2 x + b • p2 x' := rfl
              refine ⟨?_, ?_, ?_⟩
              · have e1 : p1 (a • x + b • x') = a • p1 x + b • p1 x' := rfl
                show p1 (a • x + b • x') ∈ pr.C₁
                rw [e1]; exact pr.C₁_convex hx1 hx1' ha hb hab
              · show ∀ᵐ s ∂σ, WithLp.ofLp (p2 (a • x + b • x') s) ∈ pr.C₂
                rw [e2]
                filter_upwards [Lp.coeFn_add (a • p2 x) (b • p2 x'), Lp.coeFn_smul a (p2 x),
                  Lp.coeFn_smul b (p2 x'), hx2, hx2'] with s h1 h2 h3 h4 h5
                rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, WithLp.ofLp_add,
                  WithLp.ofLp_smul, WithLp.ofLp_smul]
                exact pr.C₂_convex h4 h5 ha hb hab
              · have e3 : p3 (a • x + b • x') = a • p3 x + b • p3 x' := rfl
                show p3 (a • x + b • x') ∈ Set.Icc 0 T
                rw [e3]; exact (convex_Icc (0:ℝ) T) hx3 hx3' ha hb hab
            have Pne : Xs.Nonempty := by
              obtain ⟨x₁, hx₁⟩ := pr.C₁_nonempty
              obtain ⟨z, hz⟩ := pr.C₂_nonempty
              refine ⟨WithLp.toLp 2 (WithLp.toLp 2 x₁,
                WithLp.toLp 2 ((Lp.const 2 σ (WithLp.toLp 2 z) : H), (0:ℝ))), ?_, ?_, ?_⟩
              · simpa [p1] using hx₁
              · show ∀ᵐ s ∂σ, WithLp.ofLp (((Lp.const 2 σ (WithLp.toLp 2 z) : H)) s) ∈ pr.C₂
                filter_upwards [Lp.coeFn_const (p := 2) (μ := σ) (WithLp.toLp 2 z)] with s hs
                rw [hs]; simpa using hz
              · simp [p3, hT]
            have Pcpt : IsCompact (toWeakSpace ℝ Hs '' Xs) := by
              have gen : ∀ (V : Type u_1) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
                  (Xs : Set V), Bornology.IsBounded Xs → IsClosed Xs → Convex ℝ Xs →
                  IsCompact (toWeakSpace ℝ V '' Xs) := by
                intro V _ _ _ Xs PXb PXc Pconv
                have hcl : closure (toWeakSpace ℝ V '' Xs) = toWeakSpace ℝ V '' Xs := by
                  rw [← Pconv.toWeakSpace_closure ℝ, PXc.closure_eq]
                rw [← hcl]
                apply NormedSpace.isCompact_closure_of_isBounded
                · have : (toWeakSpace ℝ V) ⁻¹' (toWeakSpace ℝ V '' Xs) = Xs :=
                    Set.preimage_image_eq _ (toWeakSpace ℝ V).injective
                  rw [this]; exact PXb
                · intro Φ _
                  let Φ' : StrongDual ℝ (StrongDual ℝ V) := StrongDual.toWeakDual.symm Φ
                  let ψ : StrongDual ℝ V :=
                    { toFun := fun v => Φ' (InnerProductSpace.toDual ℝ V v)
                      map_add' := fun a b => by simp
                      map_smul' := fun c v => by simp
                      cont := Φ'.continuous.comp (InnerProductSpace.toDual ℝ V).continuous }
                  refine ⟨toWeakSpace ℝ V ((InnerProductSpace.toDual ℝ V).symm ψ), ?_⟩
                  refine DFunLike.ext _ _ (fun f => ?_)
                  show (NormedSpace.inclusionInDoubleDualWeak ℝ V _) f = Φ f
                  change f ((InnerProductSpace.toDual ℝ V).symm ψ) = Φ f
                  have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := V)
                    (x := (InnerProductSpace.toDual ℝ V).symm f) (y := ψ)
                  have h2 : InnerProductSpace.toDual ℝ V ((InnerProductSpace.toDual ℝ V).symm f) = f := by simp
                  simp only [ψ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, h2] at h1
                  rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, h2] at h1
                  exact h1
              exact gen Hs Xs PXb PXc Pconv
            have hIx : ∀ x ∈ Xs, ∀ y : YSpace σ m₁ m₂,
                Integrable (fun s => pr.f₂₀ s (p1 x) (q2 x s)) σ ∧
                (∀ i, AEStronglyMeasurable (fun s => pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i) σ) ∧
                (∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ᵐ s ∂σ, ∀ i, ‖pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i‖ ≤ Mg) ∧
                Integrable (fun s => ∑ i, y.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i)) σ := by
              intro x hx y
              obtain ⟨K, hK0, hK⟩ := hu2
              have hq2m : AEStronglyMeasurable (q2 x) σ :=
                (PiLp.continuous_ofLp 2 (fun _ : Fin n₂ => ℝ)).comp_aestronglyMeasurable
                  (Lp.aestronglyMeasurable (p2 x))
              have hC2 : ∀ᵐ s ∂σ, q2 x s ∈ pr.C₂ := hx.2.1
              have hf0 : Integrable (fun s => pr.f₂₀ s (p1 x) (q2 x s)) σ := by
                refine Integrable.mono' hGi (hmeas0 _ _ hq2m) ?_
                filter_upwards [hC2] with s hs
                rw [Real.norm_eq_abs]
                exact hG s _ _ (hRC₁ _ hx.1) (hRC₂ _ hs)
              have hgm : ∀ i, AEStronglyMeasurable
                  (fun s => pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i) σ := by
                intro i
                refine (hmeas2 i _ _ hq2m).sub (AEStronglyMeasurable.const_mul ?_ _)
                exact (continuous_apply i).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.2)
              have hgb : ∀ᵐ s ∂σ, ∀ i, ‖pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i‖ ≤ B₂ + |p3 x| * K := by
                filter_upwards [hC2, hK] with s hs hKs i
                rw [Real.norm_eq_abs]
                have h1 := hB₂ i s (p1 x) (q2 x s) (hRC₁ _ hx.1) (hRC₂ _ hs)
                have h2 : |p3 x * u.2 s i| ≤ |p3 x| * K := by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hKs i) (abs_nonneg _)
                calc _ ≤ |pr.f₂ i s (p1 x) (q2 x s)| + |p3 x * u.2 s i| := abs_sub _ _
                  _ ≤ _ := add_le_add h1 h2
              refine ⟨hf0, hgm, ⟨B₂ + |p3 x| * K, by positivity, hgb⟩, ?_⟩
              refine integrable_finset_sum _ (fun i _ => ?_)
              exact ((L1.integrable_coeFn y.2).eval i).mul_bdd (hgm i)
                (hgb.mono fun s hs => hs i)
            have Pcvx : ∀ y ∈ Y₀ σ m₁ m₂, ConvexOn ℝ Xs (fun x => Φ x y) := by
              intro y hy
              refine ⟨Pconv, ?_⟩
              intro x hx x' hx' w₁ w₂ hw₁ hw₂ hw
              have hz := Pconv hx hx' hw₁ hw₂ hw
              set z := w₁ • x + w₂ • x' with hzdef
              have hp1 : p1 z = w₁ • p1 x + w₂ • p1 x' := rfl
              have hp3 : p3 z = w₁ * p3 x + w₂ * p3 x' := rfl
              have hp2 : p2 z = w₁ • p2 x + w₂ • p2 x' := rfl
              have hq : ∀ᵐ s ∂σ, q2 z s = w₁ • q2 x s + w₂ • q2 x' s := by
                filter_upwards [Lp.coeFn_add (w₁ • p2 x) (w₂ • p2 x'), Lp.coeFn_smul w₁ (p2 x),
                  Lp.coeFn_smul w₂ (p2 x')] with s ha hb hc
                show WithLp.ofLp (p2 z s) = _
                rw [hp2, ha, Pi.add_apply, hb, hc, Pi.smul_apply, Pi.smul_apply, WithLp.ofLp_add,
                  WithLp.ofLp_smul, WithLp.ofLp_smul]
              obtain ⟨hz0, -, -, hzS⟩ := hIx z hz y
              obtain ⟨hx0, -, -, hxS⟩ := hIx x hx y
              obtain ⟨hx0', -, -, hxS'⟩ := hIx x' hx' y
              have hint1 : ∫ s, (pr.f₂₀ s (p1 z) (q2 z s) +
                  ∑ i, y.2 s i * (pr.f₂ i s (p1 z) (q2 z s) - p3 z * u.2 s i)) ∂σ ≤
                  w₁ * ∫ s, (pr.f₂₀ s (p1 x) (q2 x s) +
                    ∑ i, y.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i)) ∂σ +
                  w₂ * ∫ s, (pr.f₂₀ s (p1 x') (q2 x' s) +
                    ∑ i, y.2 s i * (pr.f₂ i s (p1 x') (q2 x' s) - p3 x' * u.2 s i)) ∂σ := by
                rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
                rotate_left
                · exact (hx0.add hxS).const_mul w₁
                · exact (hx0'.add hxS').const_mul w₂
                apply integral_mono_ae (hz0.add hzS) ((((hx0.add hxS)).const_mul w₁).add
                  (((hx0'.add hxS')).const_mul w₂))
                filter_upwards [hq, hy.2] with s hs hys
                simp only [Pi.add_apply]
                rw [hs, hp1, hp3]
                have h0 := (pr.f₂₀_convex s).2 (Set.mem_univ (p1 x, q2 x s))
                  (Set.mem_univ (p1 x', q2 x' s)) hw₁ hw₂ hw
                simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at h0
                have hi : ∀ i, y.2 s i * (pr.f₂ i s (w₁ • p1 x + w₂ • p1 x') (w₁ • q2 x s + w₂ • q2 x' s)
                    - (w₁ * p3 x + w₂ * p3 x') * u.2 s i) ≤
                    w₁ * (y.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i)) +
                    w₂ * (y.2 s i * (pr.f₂ i s (p1 x') (q2 x' s) - p3 x' * u.2 s i)) := by
                  intro i
                  have hc := (pr.f₂_convex i s).2 (Set.mem_univ (p1 x, q2 x s))
                    (Set.mem_univ (p1 x', q2 x' s)) hw₁ hw₂ hw
                  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at hc
                  have := mul_le_mul_of_nonneg_left hc (hys i)
                  nlinarith
                have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
                nlinarith
              have hf10 := pr.f₁₀_convex.2 (Set.mem_univ (p1 x)) (Set.mem_univ (p1 x')) hw₁ hw₂ hw
              simp only [smul_eq_mul] at hf10
              have hi1 : ∀ i, y.1 i * (pr.f₁ i (w₁ • p1 x + w₂ • p1 x') - (w₁ * p3 x + w₂ * p3 x') * u.1 i) ≤
                  w₁ * (y.1 i * (pr.f₁ i (p1 x) - p3 x * u.1 i)) +
                  w₂ * (y.1 i * (pr.f₁ i (p1 x') - p3 x' * u.1 i)) := by
                intro i
                have hc := (pr.f₁_convex i).2 (Set.mem_univ (p1 x)) (Set.mem_univ (p1 x')) hw₁ hw₂ hw
                simp only [smul_eq_mul] at hc
                have := mul_le_mul_of_nonneg_left hc (hy.1 i)
                nlinarith
              have hsum1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi1 i)
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
              show pr.f₁₀ (p1 z) + ∑ i, y.1 i * (pr.f₁ i (p1 z) - p3 z * u.1 i) +
                (∫ s, (pr.f₂₀ s (p1 z) (q2 z s) +
                  ∑ i, y.2 s i * (pr.f₂ i s (p1 z) (q2 z s) - p3 z * u.2 s i)) ∂σ) - p3 z * a ≤
                w₁ • (pr.f₁₀ (p1 x) + ∑ i, y.1 i * (pr.f₁ i (p1 x) - p3 x * u.1 i) +
                (∫ s, (pr.f₂₀ s (p1 x) (q2 x s) +
                  ∑ i, y.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i)) ∂σ) - p3 x * a) +
                w₂ • (pr.f₁₀ (p1 x') + ∑ i, y.1 i * (pr.f₁ i (p1 x') - p3 x' * u.1 i) +
                (∫ s, (pr.f₂₀ s (p1 x') (q2 x' s) +
                  ∑ i, y.2 s i * (pr.f₂ i s (p1 x') (q2 x' s) - p3 x' * u.2 s i)) ∂σ) - p3 x' * a)
              rw [hp1, hp3] at hint1 ⊢
              simp only [smul_eq_mul]
              have ha3 : (w₁ * p3 x + w₂ * p3 x') * a = w₁ * (p3 x * a) + w₂ * (p3 x' * a) := by ring
              nlinarith
            have hAff : ∀ x ∈ Xs, ∃ A : ℝ, ∃ G : YSpace σ m₁ m₂ → ℝ,
                (∀ y y', G (y + y') = G y + G y') ∧ (∀ (c : ℝ) y, G (c • y) = c • G y) ∧
                (∃ M, ∀ y, ‖G y‖ ≤ M * ‖y‖) ∧ ∀ y, Φ x y = A + G y := by
              intro x hx
              obtain ⟨hf0, hgm, ⟨Mg, hMg0, hgb⟩, -⟩ := hIx x hx 0
              have hS : ∀ y : YSpace σ m₁ m₂, Integrable
                  (fun s => ∑ i, y.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i)) σ :=
                fun y => (hIx x hx y).2.2.2
              refine ⟨pr.f₁₀ (p1 x) + (∫ s, pr.f₂₀ s (p1 x) (q2 x s) ∂σ) - p3 x * a,
                fun y => ∑ i, y.1 i * (pr.f₁ i (p1 x) - p3 x * u.1 i) +
                  ∫ s, ∑ i, y.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i) ∂σ, ?_, ?_, ?_, ?_⟩
              · intro y y'
                have h2 : (∫ s, ∑ i, (y + y').2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i) ∂σ) =
                    ∫ s, ((∑ i, y.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i)) +
                      ∑ i, y'.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i)) ∂σ := by
                  apply integral_congr_ae
                  filter_upwards [Lp.coeFn_add y.2 y'.2] with s hs
                  simp only [Prod.snd_add]
                  rw [hs, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [Pi.add_apply, Pi.add_apply]; ring
                simp only
                rw [h2, integral_add (hS y) (hS y')]
                simp only [Prod.fst_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
                ring
              · intro c y
                have h2 : (∫ s, ∑ i, (c • y).2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i) ∂σ) =
                    ∫ s, c * (∑ i, y.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i)) ∂σ := by
                  apply integral_congr_ae
                  filter_upwards [Lp.coeFn_smul c y.2] with s hs
                  simp only [Prod.smul_snd]
                  rw [hs, Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
                simp only
                rw [h2, integral_const_mul]
                simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                rw [mul_add, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl (fun i _ => ?_)
                ring
              · refine ⟨(∑ i, |pr.f₁ i (p1 x) - p3 x * u.1 i|) + (Fintype.card (Fin m₂) : ℝ) * Mg, ?_⟩
                intro y
                have hy1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
                have hy2 : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
                have hA : |∑ i, y.1 i * (pr.f₁ i (p1 x) - p3 x * u.1 i)| ≤
                    (∑ i, |pr.f₁ i (p1 x) - p3 x * u.1 i|) * ‖y‖ := by
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_le_sum (fun i _ => ?_)
                  rw [abs_mul, mul_comm]
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  have := norm_le_pi_norm y.1 i
                  rw [Real.norm_eq_abs] at this
                  linarith
                have hB : ‖∫ s, ∑ i, y.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i) ∂σ‖ ≤
                    (Fintype.card (Fin m₂) : ℝ) * Mg * ‖y.2‖ := by
                  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
                  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn y.2).norm.const_mul _)
                  filter_upwards [hgb] with s hs
                  refine le_trans (norm_sum_le _ _) ?_
                  have : ∀ i ∈ Finset.univ, ‖y.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i)‖ ≤
                      Mg * ‖y.2 s‖ := by
                    intro i _
                    rw [norm_mul, mul_comm]
                    exact mul_le_mul (hs i) (norm_le_pi_norm _ i) (norm_nonneg _) hMg0
                  refine le_trans (Finset.sum_le_sum this) ?_
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                  ring_nf; rfl
                rw [Real.norm_eq_abs]
                refine le_trans (abs_add_le _ _) ?_
                rw [Real.norm_eq_abs] at hB
                have hMg' : 0 ≤ (Fintype.card (Fin m₂) : ℝ) * Mg := by positivity
                have := mul_le_mul_of_nonneg_left hy2 hMg'
                nlinarith
              · intro y
                show pr.f₁₀ (p1 x) + ∑ i, y.1 i * (pr.f₁ i (p1 x) - p3 x * u.1 i) +
                  (∫ s, (pr.f₂₀ s (p1 x) (q2 x s) +
                    ∑ i, y.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i)) ∂σ) - p3 x * a = _
                rw [integral_add hf0 (hS y)]
                ring
            have Pccv : ∀ x ∈ Xs, ConcaveOn ℝ (Y₀ σ m₁ m₂) (fun y => Φ x y) := by
              intro x hx
              obtain ⟨A, G, hadd, hsmul, -, hrep⟩ := hAff x hx
              refine ⟨?PY, ?_⟩
              case PY =>
                intro y hy y' hy' w₁ w₂ hw₁ hw₂ hw
                refine ⟨fun i => ?_, ?_⟩
                · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                  exact add_nonneg (mul_nonneg hw₁ (hy.1 i)) (mul_nonneg hw₂ (hy'.1 i))
                · filter_upwards [Lp.coeFn_add (w₁ • y.2) (w₂ • y'.2), Lp.coeFn_smul w₁ y.2,
                    Lp.coeFn_smul w₂ y'.2, hy.2, hy'.2] with s ha hb hc hd he i
                  simp only [Prod.snd_add, Prod.smul_snd]
                  rw [ha, Pi.add_apply, hb, hc]
                  simp only [Pi.smul_apply, smul_eq_mul]
                  exact add_nonneg (mul_nonneg hw₁ (hd i)) (mul_nonneg hw₂ (he i))
              intro y _ y' _ w₁ w₂ _ _ hw
              simp only [hrep, hadd, hsmul, smul_eq_mul]
              apply le_of_eq
              linear_combination A * hw
            have PY : Convex ℝ (Y₀ σ m₁ m₂) := by
              intro y hy y' hy' w₁ w₂ hw₁ hw₂ hw
              refine ⟨fun i => ?_, ?_⟩
              · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                exact add_nonneg (mul_nonneg hw₁ (hy.1 i)) (mul_nonneg hw₂ (hy'.1 i))
              · filter_upwards [Lp.coeFn_add (w₁ • y.2) (w₂ • y'.2), Lp.coeFn_smul w₁ y.2,
                  Lp.coeFn_smul w₂ y'.2, hy.2, hy'.2] with s ha hb hc hd he i
                simp only [Prod.snd_add, Prod.smul_snd]
                rw [ha, Pi.add_apply, hb, hc]
                simp only [Pi.smul_apply, smul_eq_mul]
                exact add_nonneg (mul_nonneg hw₁ (hd i)) (mul_nonneg hw₂ (he i))
            have Pusc : ∀ x ∈ Xs, ContinuousOn (fun y => Φ x y) (Y₀ σ m₁ m₂) := by
              intro x hx
              obtain ⟨A, G, hadd, hsmul, ⟨M, hM⟩, hrep⟩ := hAff x hx
              have hGc : Continuous G := continuous_of_linear_of_bound hadd hsmul hM
              have : (fun y => Φ x y) = fun y => A + G y := funext hrep
              rw [this]
              exact (continuous_const.add hGc).continuousOn
            have Pcont : ∀ y ∈ Y₀ σ m₁ m₂, ContinuousOn (fun x => Φ x y) Xs := by
              intro y _ x _
              obtain ⟨K, hK0, hK⟩ := hu2
              have hp1c : Continuous p1 := by
                show Continuous (fun x : Hs => WithLp.ofLp (WithLp.ofLp x).1)
                fun_prop
              have hp2c : Continuous p2 := by
                show Continuous (fun x : Hs => (WithLp.ofLp (WithLp.ofLp x).2).1)
                fun_prop
              have hp3c : Continuous p3 := by
                show Continuous (fun x : Hs => (WithLp.ofLp (WithLp.ofLp x).2).2)
                fun_prop
              have hf10c : Continuous pr.f₁₀ := pr.f₁₀_convex.locallyLipschitz.continuous
              have hf1c : ∀ i, Continuous (pr.f₁ i) := fun i => (pr.f₁_convex i).locallyLipschitz.continuous
              have hf20c : ∀ s, Continuous (fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) => pr.f₂₀ s p.1 p.2) :=
                fun s => (pr.f₂₀_convex s).locallyLipschitz.continuous
              have hf2c : ∀ i s, Continuous (fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) => pr.f₂ i s p.1 p.2) :=
                fun i s => (pr.f₂_convex i s).locallyLipschitz.continuous
              let I : Hs → S → ℝ := fun x s => pr.f₂₀ s (p1 x) (q2 x s) +
                ∑ i, y.2 s i * (pr.f₂ i s (p1 x) (q2 x s) - p3 x * u.2 s i)
              have hy2m : ∀ i, AEStronglyMeasurable (fun s => y.2 s i) σ := fun i =>
                (continuous_apply i).comp_aestronglyMeasurable (Lp.aestronglyMeasurable y.2)
              have hu2m : ∀ i, AEStronglyMeasurable (fun s => u.2 s i) σ := fun i =>
                (continuous_apply i).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.2)
              have hImeas : ∀ z : Hs, AEStronglyMeasurable (I z) σ := by
                intro z
                have hq : AEStronglyMeasurable (q2 z) σ :=
                  (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable (p2 z))
                exact (hmeas0 _ _ hq).add (Finset.aestronglyMeasurable_fun_sum _ (fun i _ =>
                  (hy2m i).mul ((hmeas2 i _ _ hq).sub (aestronglyMeasurable_const.mul (hu2m i)))))
              let bnd : S → ℝ := fun s => G s + (m₂ : ℝ) * (‖y.2 s‖ * (B₂ + T * K))
              have hbndi : Integrable bnd σ :=
                hGi.add (((L1.integrable_coeFn y.2).norm.mul_const _).const_mul _)
              have hIbd : ∀ z ∈ Xs, ∀ᵐ s ∂σ, ‖I z s‖ ≤ bnd s := by
                intro z hz
                filter_upwards [hz.2.1, hK] with s hs hKs
                have hτ := hz.2.2
                have hA : |pr.f₂₀ s (p1 z) (q2 z s)| ≤ G s := hG s _ _ (hRC₁ _ hz.1) (hRC₂ _ hs)
                have hB : ∀ i, |y.2 s i * (pr.f₂ i s (p1 z) (q2 z s) - p3 z * u.2 s i)| ≤
                    ‖y.2 s‖ * (B₂ + T * K) := by
                  intro i
                  rw [abs_mul]
                  have h1 : |y.2 s i| ≤ ‖y.2 s‖ := by
                    have := norm_le_pi_norm (y.2 s) i
                    rwa [Real.norm_eq_abs] at this
                  have h2 : |pr.f₂ i s (p1 z) (q2 z s) - p3 z * u.2 s i| ≤ B₂ + T * K := by
                    have e1 := hB₂ i s _ _ (hRC₁ _ hz.1) (hRC₂ _ hs)
                    have e2 : |p3 z * u.2 s i| ≤ T * K := by
                      rw [abs_mul, abs_of_nonneg hτ.1]
                      exact mul_le_mul hτ.2 (hKs i) (abs_nonneg _) hT
                    calc _ ≤ |pr.f₂ i s (p1 z) (q2 z s)| + |p3 z * u.2 s i| := abs_sub _ _
                      _ ≤ _ := add_le_add e1 e2
                  exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
                rw [Real.norm_eq_abs]
                calc |I z s| ≤ |pr.f₂₀ s (p1 z) (q2 z s)| +
                      |∑ i, y.2 s i * (pr.f₂ i s (p1 z) (q2 z s) - p3 z * u.2 s i)| := abs_add_le _ _
                  _ ≤ G s + ∑ i, |y.2 s i * (pr.f₂ i s (p1 z) (q2 z s) - p3 z * u.2 s i)| :=
                      add_le_add hA (Finset.abs_sum_le_sum_abs _ _)
                  _ ≤ G s + ∑ _i : Fin m₂, ‖y.2 s‖ * (B₂ + T * K) :=
                      add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hB i))
                  _ = bnd s := by simp [bnd]
              show Tendsto (fun x => Φ x y) (𝓝[Xs] x) (𝓝 (Φ x y))
              apply tendsto_of_subseq_tendsto
              intro ns hns
              have hns1 : Tendsto ns atTop (𝓝 x) := (tendsto_nhdsWithin_iff.1 hns).1
              have hns2 : ∀ᶠ n in atTop, ns n ∈ Xs := (tendsto_nhdsWithin_iff.1 hns).2
              have hL2 : Tendsto (fun n => p2 (ns n)) atTop (𝓝 (p2 x)) := (hp2c.tendsto x).comp hns1
              obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
              refine ⟨ms, ?_⟩
              have hms' : Tendsto ms atTop atTop := hms.tendsto_atTop
              have hseq : Tendsto (fun n => ns (ms n)) atTop (𝓝 x) := hns1.comp hms'
              have hseqX : ∀ᶠ n in atTop, ns (ms n) ∈ Xs := hms'.eventually hns2
              have h1 : Tendsto (fun n => p1 (ns (ms n))) atTop (𝓝 (p1 x)) := (hp1c.tendsto x).comp hseq
              have h3 : Tendsto (fun n => p3 (ns (ms n))) atTop (𝓝 (p3 x)) := (hp3c.tendsto x).comp hseq
              have hint : Tendsto (fun n => ∫ s, I (ns (ms n)) s ∂σ) atTop (𝓝 (∫ s, I x s ∂σ)) := by
                refine tendsto_integral_filter_of_dominated_convergence bnd
                  (Eventually.of_forall (fun n => hImeas _)) ?_ hbndi ?_
                · filter_upwards [hseqX] with n hn
                  exact hIbd _ hn
                · filter_upwards [hae] with s hs
                  have hq : Tendsto (fun n => q2 (ns (ms n)) s) atTop (𝓝 (q2 x s)) :=
                    ((PiLp.continuous_ofLp 2 _).tendsto _).comp hs
                  have hpair := h1.prodMk_nhds hq
                  have hA := ((hf20c s).tendsto _).comp hpair
                  have hB : ∀ i, Tendsto (fun n => pr.f₂ i s (p1 (ns (ms n))) (q2 (ns (ms n)) s))
                      atTop (𝓝 (pr.f₂ i s (p1 x) (q2 x s))) := fun i => ((hf2c i s).tendsto _).comp hpair
                  exact hA.add (tendsto_finset_sum _ (fun i _ =>
                    tendsto_const_nhds.mul ((hB i).sub (h3.mul tendsto_const_nhds))))
              exact ((((hf10c.tendsto _).comp h1).add (tendsto_finset_sum Finset.univ (fun i _ =>
                tendsto_const_nhds.mul ((((hf1c i).tendsto _).comp h1).sub
                  (h3.mul tendsto_const_nhds))))).add hint).sub (h3.mul tendsto_const_nhds)
            have Plsc : ∀ y ∈ Y₀ σ m₁ m₂, LowerSemicontinuousOn
                (fun w : WeakSpace ℝ Hs => ((Φ ((toWeakSpace ℝ Hs).symm w) y : ℝ) : EReal))
                (toWeakSpace ℝ Hs '' Xs) := by
              intro y hy w hw c hc
              obtain ⟨c', hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
              set A : Set Hs := {x ∈ Xs | Φ x y ≤ c'} with hA
              have hAc : IsClosed A := by
                have := (Pcont y hy).preimage_isClosed_of_isClosed PXc (isClosed_Iic (a := c'))
                simpa [hA, Set.sep_eq_of_subset, Set.preimage, Set.inter_def] using this
              have hAv : Convex ℝ A := (Pcvx y hy).convex_le c'
              have hWc : IsClosed (toWeakSpace ℝ Hs '' A) := by
                have h1 := hAv.toWeakSpace_closure ℝ
                rw [hAc.closure_eq] at h1
                rw [← closure_subset_iff_isClosed, ← h1]
              have hwA : w ∉ toWeakSpace ℝ Hs '' A := by
                rintro ⟨x, ⟨_, hx⟩, rfl⟩
                have : ((Φ ((toWeakSpace ℝ Hs).symm (toWeakSpace ℝ Hs x)) y : ℝ) : EReal) ≤ (c' : EReal) := by
                  rw [LinearEquiv.symm_apply_apply]; exact_mod_cast hx
                exact absurd (lt_of_lt_of_le hc2 this) (lt_irrefl _)
              have hev : ∀ᶠ w' in 𝓝[toWeakSpace ℝ Hs '' Xs] w, w' ∈ toWeakSpace ℝ Hs '' Xs ∧
                  w' ∉ toWeakSpace ℝ Hs '' A :=
                eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (hWc.isOpen_compl.mem_nhds hwA))
              filter_upwards [hev] with w' ⟨⟨x', hx', hxe⟩, hnA⟩
              subst hxe
              rw [LinearEquiv.symm_apply_apply]
              have : (c' : ℝ) < Φ x' y := not_le.1 fun h => hnA ⟨x', ⟨hx', h⟩, rfl⟩
              exact lt_trans hc1 (by exact_mod_cast this)
            have hfy' : ∀ y ∈ Y₀ σ m₁ m₂, QuasiconvexOn ℝ (toWeakSpace ℝ Hs '' Xs)
                (fun w : WeakSpace ℝ Hs => ((Φ ((toWeakSpace ℝ Hs).symm w) y : ℝ) : EReal)) := by
              intro y hy
              rw [quasiconvexOn_iff_le_max]
              refine ⟨Pconv.linear_image (toWeakSpace ℝ Hs).toLinearMap, ?_⟩
              rintro _ ⟨x1, hx1, rfl⟩ _ ⟨x2, hx2, rfl⟩ a b ha hb hab
              have hc := (Pcvx y hy).2 hx1 hx2 ha hb hab
              have he : (toWeakSpace ℝ Hs).symm (a • toWeakSpace ℝ Hs x1 + b • toWeakSpace ℝ Hs x2) =
                  a • x1 + b • x2 := by
                rw [map_add, map_smul, map_smul, LinearEquiv.symm_apply_apply,
                  LinearEquiv.symm_apply_apply]
              simp only [he, LinearEquiv.symm_apply_apply]
              rw [← Monotone.map_max (f := ((↑) : ℝ → EReal)) (fun a b h => EReal.coe_le_coe_iff.2 h)]
              apply EReal.coe_le_coe_iff.2
              refine le_trans hc ?_
              simp only [smul_eq_mul]
              have e1 : a * Φ x1 y + b * Φ x1 y = Φ x1 y := by rw [← add_mul, hab, one_mul]
              have e2 : a * Φ x2 y + b * Φ x2 y = Φ x2 y := by rw [← add_mul, hab, one_mul]
              rcases le_total (Φ x1 y) (Φ x2 y) with h | h
              · rw [max_eq_right h]; nlinarith [mul_le_mul_of_nonneg_left h ha]
              · rw [max_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left h hb]
            have hfx' : ∀ w ∈ toWeakSpace ℝ Hs '' Xs, QuasiconcaveOn ℝ (Y₀ σ m₁ m₂)
                (fun y => ((Φ ((toWeakSpace ℝ Hs).symm w) y : ℝ) : EReal)) := by
              rintro _ ⟨x, hx, rfl⟩
              simp only [LinearEquiv.symm_apply_apply]
              rw [quasiconcaveOn_iff_min_le]
              refine ⟨PY, ?_⟩
              intro y1 hy1 y2 hy2 a b ha hb hab
              have hc := (Pccv x hx).2 hy1 hy2 ha hb hab
              rw [← Monotone.map_min (f := ((↑) : ℝ → EReal)) (fun a b h => EReal.coe_le_coe_iff.2 h)]
              apply EReal.coe_le_coe_iff.2
              refine le_trans ?_ hc
              simp only [smul_eq_mul]
              have e1 : a * Φ x y1 + b * Φ x y1 = Φ x y1 := by rw [← add_mul, hab, one_mul]
              have e2 : a * Φ x y2 + b * Φ x y2 = Φ x y2 := by rw [← add_mul, hab, one_mul]
              rcases le_total (Φ x y1) (Φ x y2) with h | h
              · rw [min_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left h hb]
              · rw [min_eq_right h]; nlinarith [mul_le_mul_of_nonneg_left h ha]
            have hfx : ∀ w ∈ toWeakSpace ℝ Hs '' Xs, UpperSemicontinuousOn
                (fun y => ((Φ ((toWeakSpace ℝ Hs).symm w) y : ℝ) : EReal)) (Y₀ σ m₁ m₂) := by
              rintro _ ⟨x, hx, rfl⟩
              simp only [LinearEquiv.symm_apply_apply]
              exact (continuous_coe_real_ereal.comp_continuousOn (Pusc x hx)).upperSemicontinuousOn
            have hS := Sion.minimax' (E := WeakSpace ℝ Hs) (F := YSpace σ m₁ m₂) (β := EReal)
              (X := toWeakSpace ℝ Hs '' Xs) (Y := Y₀ σ m₁ m₂)
              (f := fun w y => ((Φ ((toWeakSpace ℝ Hs).symm w) y : ℝ) : EReal))
              (ne_X := Pne.image _) (cX := Pconv.linear_image (toWeakSpace ℝ Hs).toLinearMap)
              (kX := Pcpt) (hfy := Plsc) (hfy' := hfy') (cY := PY) (hfx := hfx) (hfx' := hfx')
            have hL : (r : EReal) ≤ ⨅ w ∈ toWeakSpace ℝ Hs '' Xs, ⨆ y ∈ Y₀ σ m₁ m₂,
                ((Φ ((toWeakSpace ℝ Hs).symm w) y : ℝ) : EReal) := by
              apply le_iInf₂
              rintro _ ⟨x, hx, rfl⟩
              simp only [LinearEquiv.symm_apply_apply]
              exact P5 x hx
            rw [hS] at hL
            have hlt : ((r - ε : ℝ) : EReal) < ⨆ y ∈ Y₀ σ m₁ m₂, ⨅ w ∈ toWeakSpace ℝ Hs '' Xs,
                ((Φ ((toWeakSpace ℝ Hs).symm w) y : ℝ) : EReal) :=
              lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) hL
            obtain ⟨y, hy⟩ := lt_iSup_iff.1 hlt
            obtain ⟨hyY, hy⟩ := lt_iSup_iff.1 hy
            have hall : ∀ x ∈ Xs, r - ε ≤ Φ x y := by
              intro x hx
              have := le_trans hy.le (iInf₂_le (toWeakSpace ℝ Hs x) ⟨x, hx, rfl⟩)
              simp only [LinearEquiv.symm_apply_apply] at this
              exact EReal.coe_le_coe_iff.1 this
            obtain ⟨h1, h2⟩ := P6 y hyY (r - ε) hall
            exact ⟨y, hyY, h1, by linarith⟩
          have hdual : pr.phi 0 ≤ pr.supD := by
            rw [hr]
            by_contra hcon
            push_neg at hcon
            obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
            have hc2' : c < r := by exact_mod_cast hc2
            obtain ⟨y, -, hy1, -⟩ := MAIN 0 0 le_rfl (by
              intro τ hτ
              have : τ = 0 := le_antisymm hτ.2 hτ.1
              subst this
              rw [zero_smul, hr]; simp) (r - c) (by linarith)
            have : ((c : ℝ) : EReal) ≤ pr.supD := by
              have h3 : pr.dualObj y ≤ pr.supD := le_iSup (fun y => pr.dualObj y) y
              refine le_trans ?_ (le_trans hy1 h3)
              exact EReal.coe_le_coe_iff.2 (by linarith)
            exact absurd hc1 (not_lt.2 this)
          set q : ℝ → EReal := fun t => ((t⁻¹ : ℝ) : EReal) * (pr.phi (t • u) - pr.phi 0) with hq
          set Sf : ℝ → EReal := fun ε => ⨆ y ∈ epsSolutions pr ε, ((pairUY u (-y) : ℝ) : EReal) with hSf
          set d : EReal := ⨅ t ∈ Set.Ioi (0:ℝ), q t with hd
          have hdq : ∀ t : ℝ, 0 < t → d ≤ q t := fun t ht => biInf_le _ (Set.mem_Ioi.2 ht)
          have hex : ∀ a : EReal, d < a → ∃ t₀ : ℝ, 0 < t₀ ∧ q t₀ < a := by
            intro a ha
            rw [hd] at ha
            obtain ⟨t, h⟩ := iInf_lt_iff.1 ha
            obtain ⟨ht, h⟩ := iInf_lt_iff.1 h
            exact ⟨t, ht, h⟩
          -- pairing linearity
          have hpair_smul : ∀ (t : ℝ) (y : YSpace σ m₁ m₂), pairUY (t • u) y = t * pairUY u y := by
            intro t y
            unfold pairUY
            have h2 : (∫ s, (t • u).2 s ⬝ᵥ y.2 s ∂σ) = ∫ s, t * (u.2 s ⬝ᵥ y.2 s) ∂σ := by
              apply integral_congr_ae
              have := Lp.coeFn_smul t u.2
              filter_upwards [this] with s hs
              simp only [Prod.smul_snd] at hs ⊢
              rw [hs, Pi.smul_apply, smul_dotProduct, smul_eq_mul]
            rw [h2, integral_const_mul, Prod.smul_fst, smul_dotProduct, smul_eq_mul]
            ring
          have hpair_neg : ∀ (y : YSpace σ m₁ m₂), pairUY u (-y) = - pairUY u y := by
            intro y
            unfold pairUY
            have h2 : (∫ s, u.2 s ⬝ᵥ (-y).2 s ∂σ) = ∫ s, -(u.2 s ⬝ᵥ y.2 s) ∂σ := by
              apply integral_congr_ae
              have := Lp.coeFn_neg y.2
              filter_upwards [this] with s hs
              simp only [Prod.snd_neg] at hs ⊢
              rw [hs, Pi.neg_apply, dotProduct_neg]
            rw [h2, integral_neg, Prod.fst_neg, dotProduct_neg]
            ring
          have hup : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 < t →
              Sf ε ≤ q t + ((ε / t : ℝ) : EReal) := by
            intro ε hε t ht
            apply iSup₂_le
            intro y hy
            have hy' : pr.supD - (ε : EReal) ≤ pr.dualObj y := hy
            rw [hr] at hdual
            replace hy' := le_trans (EReal.sub_le_sub hdual le_rfl) hy'
            have hle : ((r - ε - t * pairUY u y : ℝ) : EReal) ≤ pr.phi (t • u) := by
              unfold Problem.phi
              apply le_iInf
              intro x
              have h1 : pr.dualObj y ≤ ((pairUY (t • u) y : ℝ) : EReal) + pr.F x (t • u) :=
                le_trans (iInf_le _ x) (iInf_le _ (t • u))
              rw [hpair_smul] at h1
              have h3 : ((r - ε : ℝ) : EReal) ≤ ((t * pairUY u y : ℝ) : EReal) + pr.F x (t • u) := by
                rw [EReal.coe_sub]; exact le_trans hy' h1
              generalize pr.F x (t • u) = z at h3 ⊢
              induction z using EReal.rec with
              | bot => rw [EReal.add_bot] at h3; exact absurd h3 (not_le.2 (EReal.bot_lt_coe _))
              | coe a =>
                rw [← EReal.coe_add] at h3
                have := EReal.coe_le_coe_iff.1 h3
                exact EReal.coe_le_coe_iff.2 (by linarith)
              | top => exact le_top
            show ((pairUY u (-y) : ℝ) : EReal) ≤ ((t⁻¹ : ℝ) : EReal) * (pr.phi (t • u) - pr.phi 0) + ((ε / t : ℝ) : EReal)
            rw [hr, hpair_neg]
            generalize pr.phi (t • u) = z at hle ⊢
            induction z using EReal.rec with
            | bot => exact absurd hle (not_le.2 (EReal.bot_lt_coe _))
            | coe a =>
              have ha := EReal.coe_le_coe_iff.1 hle
              rw [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add]
              apply EReal.coe_le_coe_iff.2
              rw [div_eq_inv_mul]
              have : -pairUY u y ≤ t⁻¹ * (a - r) + t⁻¹ * ε := by
                rw [← mul_add]
                rw [le_inv_mul_iff₀ ht]
                linarith
              linarith
            | top =>
              rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 ht), EReal.top_add_coe]
              exact le_top
          have hsupp : ∀ ε : ℝ, 0 < ε → d ≤ Sf ε := by
            intro ε hε
            by_contra hcon
            push_neg at hcon
            obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
            obtain ⟨a', ha1, ha2⟩ := EReal.lt_iff_exists_real_btwn.1 hb2
            have hab : b < a' := by exact_mod_cast ha1
            set T := ε / (a' - b) with hT
            have hTpos : 0 < T := div_pos hε (by linarith)
            have hne : ∀ v, pr.phi v ≠ ⊥ := fun v h => by
              have := hlow v; rw [h] at this; exact absurd this (not_le.2 (EReal.bot_lt_coe _))
            obtain ⟨y, hyY, hy1, hy2⟩ := MAIN T a' hTpos.le (by
              intro τ hτ
              rcases eq_or_lt_of_le hτ.1 with h0 | hpos
              · subst h0; rw [zero_smul, hr]; simp
              · have h1 : (a' : EReal) < q τ := lt_of_lt_of_le ha2 (hdq τ hpos)
                simp only [hq, hr] at h1
                rcases eq_or_ne (pr.phi (τ • u)) ⊤ with htop | htop
                · rw [htop]; exact le_top
                have hze : pr.phi (τ • u) = (((pr.phi (τ • u)).toReal : ℝ) : EReal) :=
                  (EReal.coe_toReal htop (hne _)).symm
                rw [hze] at h1 ⊢
                rw [← EReal.coe_sub, ← EReal.coe_mul] at h1
                have h2 := EReal.coe_lt_coe_iff.1 h1
                apply EReal.coe_le_coe_iff.2
                rw [lt_inv_mul_iff₀ hpos] at h2
                linarith) ε hε
            have hmem : y ∈ epsSolutions pr ε := by
              show pr.supD - (ε : EReal) ≤ pr.dualObj y
              refine le_trans ?_ hy1
              rw [EReal.coe_sub]
              exact EReal.sub_le_sub (hr ▸ hweak) le_rfl
            have hle : ((pairUY u (-y) : ℝ) : EReal) ≤ Sf ε := by
              simp only [hSf]
              exact le_iSup₂ (f := fun y _ => ((pairUY u (-y) : ℝ) : EReal)) y hmem
            have hval : b ≤ pairUY u (-y) := by
              rw [hpair_neg]
              have h3 : T * (pairUY u y + a') ≤ T * (a' - b) := by
                rw [hT, div_mul_cancel₀ _ (by linarith)]; exact hy2
              have h4 := le_of_mul_le_mul_left h3 hTpos
              linarith
            exact absurd (lt_of_lt_of_le hb1 (le_trans (EReal.coe_le_coe_iff.2 hval) hle)) (lt_irrefl _)
          refine ⟨d, ?_, ?_⟩
          · rw [tendsto_order]
            constructor
            · intro a ha
              filter_upwards [self_mem_nhdsWithin] with t ht
              exact lt_of_lt_of_le ha (hdq t ht)
            · intro a ha
              obtain ⟨t₀, ht₀, hlt⟩ := hex a ha
              have : Set.Ioc (0:ℝ) t₀ ∈ 𝓝[>] (0:ℝ) := Ioc_mem_nhdsGT ht₀
              filter_upwards [this] with t ht
              exact lt_of_le_of_lt (hmono t t₀ ht.1 ht.2) hlt
          · rw [tendsto_order]
            constructor
            · intro a ha
              filter_upwards [self_mem_nhdsWithin] with ε hε
              exact lt_of_lt_of_le ha (hsupp ε hε)
            · intro a ha
              obtain ⟨t₀, ht₀, hlt⟩ := hex a ha
              obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
              obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 hc1
              have hcb : (b : ℝ) < c := by exact_mod_cast hb2
              have hmem : Set.Ioo (0:ℝ) ((c - b) * t₀) ∈ 𝓝[>] (0:ℝ) :=
                Ioo_mem_nhdsGT (mul_pos (by linarith) ht₀)
              filter_upwards [hmem] with ε hε
              have h1 := hup ε hε.1 t₀ ht₀
              have h2 : q t₀ + ((ε / t₀ : ℝ) : EReal) ≤ ((b + ε / t₀ : ℝ) : EReal) := by
                rw [EReal.coe_add]
                exact add_le_add hb1.le le_rfl
              have h3 : b + ε / t₀ < c := by
                have := hε.2
                have : ε / t₀ < c - b := by rw [div_lt_iff₀ ht₀]; linarith
                linarith
              calc Sf ε ≤ _ := h1
                _ ≤ _ := h2
                _ < (c : EReal) := by exact_mod_cast h3
                _ < a := hc2)
