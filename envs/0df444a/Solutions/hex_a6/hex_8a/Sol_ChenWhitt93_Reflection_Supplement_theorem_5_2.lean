-- Prove2me | solution 1 for ChenWhitt93.Reflection.Supplement.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:16.249804+00:00
-- url     : https://prove2.me/submissions/68259307-f01e-4cdc-b2dd-1842dac43eff

import Mathlib
import Definitions.hex_1a.hex_18.Def_ChenWhitt93_Reflection_Supplement_FixedUpDown

open ChenWhitt93
open ChenWhitt93.Reflection
open ChenWhitt93.Reflection.Supplement

open MeasureTheory Filter Topology Matrix
open ChenWhitt93.JumpDiffusion

/-- Theorem 5.2 (p. 356): if the assumptions of Section 4(A) hold with (5.1), (5.2) in place of
(4.5) and (5.10) in place of (4.8), then `(Ẑⁿ, B̂ⁿ, Ŷⁿ, D̂ⁿ) ⇒ (Ẑ, B̂, Ŷ, D̂)` in
`D([0, ∞), ℝ^{4J}, J₁)`, where `Ẑ = φ(X̂)`, `Ŷ = diag(μ⁻¹)ψ(X̂)` for the reflection map `(ψ, φ)`
with `Q = Pᵗ`, `X̂ = Ẑ(0) + ξ̂ + η̂` with `ξ̂` of (5.12) and `η̂` of (5.13), `B̂ = −D̂ − Ŷ` (4.17),
and `D̂` is the limit in (5.1). `B̂ⁿ` is (5.11) and `D̂ⁿ` the left side of (5.1). All limits are
continuous, so `J₁` convergence is uniform convergence on compacts; weak convergence is written in
coupling form, for the hypotheses (4.1)–(4.4) with (5.1) (jointly) and for the conclusion. -/
theorem solution {J : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (Pr' : Measure Ω') [IsProbabilityMeasure Pr']
    (χ : Ω → Fin J → Fin J → ℕ → Bool) (net : ℕ → Ω → NetworkData J)
    (Z : ℕ → Ω → ℝ → Fin J → ℤ) (B : ℕ → Ω → ℝ → Fin J → ℝ)
    (lamn mun nun : ℕ → Fin J → ℝ) (lam mu nu clam cmu cnu : Fin J → ℝ)
    (P : Matrix (Fin J) (Fin J) ℝ)
    (L : Ω' → LimitData5 J) (Zh Yh : Ω' → ℝ → Fin J → ℝ)
    -- Section 3: each network's primitive data are random and satisfy the model's assumptions,
    -- and `(Zⁿ, Bⁿ)` solves (3.2)–(3.3)
    (hrand : IsRandomNetwork χ net)
    (hvalid : ∀ n, ∀ᵐ ω ∂Pr, (net n ω).IsValid (χ ω))
    (hsol : ∀ n, ∀ᵐ ω ∂Pr, IsQueueSolution (χ ω) (net n ω) (Z n ω) (B n ω))
    (hZBmeas : ∀ n t, 0 ≤ t → ∀ j,
      Measurable (fun ω => Z n ω t j) ∧ Measurable (fun ω => B n ω t j))
    -- (4.6), (4.7), (5.2), (5.10), and `P` substochastic with `Pᵏ → 0`
    (hpar : ParamHyp5 lamn mun nun lam mu nu clam cmu cnu P)
    -- (4.1)–(4.4) jointly with (5.1), with continuous limits `Â`, `Ŝ`, `R̂`, `D̂`
    (hLmeas : Measurable (fun ω' => (L ω').toPrim5))
    (hjoint : CouplingConverges PrimConv5 Pr
      (fun n ω => scaledPrimitives5 (χ ω) (net n ω) (lamn n) (mun n) (nun n) P n) Pr'
      (fun ω' => (L ω').toPrim5))
    (hreg : ∀ᵐ ω' ∂Pr', LimitRegular5 (L ω'))
    -- the limit: `(diag(μ)Ŷ, Ẑ) = (ψ(X̂), φ(X̂))`
    (hZYmeas : ∀ t, 0 ≤ t → ∀ j,
      Measurable (fun ω' => Zh ω' t j) ∧ Measurable (fun ω' => Yh ω' t j))
    (hrefl : ∀ᵐ ω' ∂Pr',
      IsReflection P.transpose (XHat5 (L ω') mu nu clam cmu cnu P) (fun t => mu * Yh ω' t)
        (Zh ω')) :
    CouplingConverges UocTendsto Pr
      (fun n ω => jointScaled5 (net n ω) (Z n ω) (B n ω) (nun n) n) Pr'
      (fun ω' => jointLimit5 (L ω') (Zh ω') (Yh ω')) := by
        have aux_glue : ∀ (E G : Type) [MeasurableSpace E] [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G]
            (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q : Measure Ω₀) (_ : IsProbabilityMeasure Q)
            (V : ℕ → Ω₀ → E) (_ : ∀ n, Measurable (V n)) (ρ : ℕ → Measure (E × G)) (_ : ∀ n, IsFiniteMeasure (ρ n)),
            ∃ (Q₁ : Measure (Ω₀ × (ℕ → unitInterval))) (W : ℕ → Ω₀ × (ℕ → unitInterval) → G),
              IsProbabilityMeasure Q₁ ∧ (∀ n, Measurable (W n)) ∧ Q₁.map Prod.fst = Q ∧
              ∀ n, (ρ n).fst = Q.map (V n) → Q₁.map (fun w => (V n w.1, W n w)) = ρ n := by
          clear * -
          intro E G _ _ _ _ Ω₀ mΩ₀ Q hQ V hV ρ hρ
          have hf := fun n => ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval ((ρ n).condKernel)
          choose f hfm hfmap using hf
          let ν : Measure (ℕ → unitInterval) := Measure.infinitePi (fun _ => (volume : Measure unitInterval))
          refine ⟨Q.prod ν, fun n w => f n (V n w.1) (w.2 n), inferInstance, ?_, ?_, ?_⟩
          · intro n
            exact (hfm n).comp (((hV n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd))
          · rw [Measure.map_fst_prod]; simp
          · intro n hn
            have hev : ν.map (fun u => u n) = volume := Measure.infinitePi_map_eval _ n
            have hmeasW : Measurable (fun w : Ω₀ × (ℕ → unitInterval) => f n (V n w.1) (w.2 n)) :=
              (hfm n).comp (((hV n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd))
            have hm : Measurable (fun w : Ω₀ × (ℕ → unitInterval) => (V n w.1, f n (V n w.1) (w.2 n))) :=
              ((hV n).comp measurable_fst).prodMk hmeasW
            have key : ((ρ n).fst.compProd (ρ n).condKernel) = ρ n := (ρ n).disintegrate _
            rw [← key, hn]
            refine Measure.ext_of_lintegral _ fun g hg => ?_
            rw [lintegral_map hg hm, lintegral_prod (fun w : Ω₀ × (ℕ → unitInterval) => g (V n w.1, f n (V n w.1) (w.2 n))) ((hg.comp hm).aemeasurable),
              Measure.lintegral_compProd hg, lintegral_map hg.lintegral_kernel_prod_right' (hV n)]
            refine lintegral_congr fun ω => ?_
            dsimp only
            rw [← hfmap n (V n ω), ← hev, Measure.map_map (hfm n).of_uncurry_left (measurable_pi_apply n)]
            exact (lintegral_map (f := fun b => g (V n ω, b)) (hg.comp measurable_prodMk_left)
              ((hfm n).of_uncurry_left.comp (measurable_pi_apply n))).symm
        have aux_pre : ∀ {J : ℕ} (χ : Fin J → Fin J → ℕ → Bool) (N : NetworkData J) (Z : ℝ → Fin J → ℤ) (B : ℝ → Fin J → ℝ)
            (lamn mun nun : Fin J → ℝ) (P : Matrix (Fin J) (Fin J) ℝ) (n : ℕ) (_ : 1 ≤ n) (_ : N.IsValid χ)
            (_ : IsQueueSolution χ N Z B),
            (∀ t, 0 ≤ t → ∀ j, ∀ᶠ s in 𝓝[≥] t, Z s j = Z t j) ∧
            (∀ a b, 0 ≤ a → a ≤ b → ∀ j, (0 ≤ B b j - B a j ∧ B b j - B a j ≤ b - a) ∧
              (0 ≤ N.downTime j b - N.downTime j a ∧ N.downTime j b - N.downTime j a ≤ b - a)) ∧
            (∀ q : ℚ, 0 ≤ q → ∀ j, 0 ≤ (Z (n * q) j : ℝ) / Real.sqrt n) ∧
            (∀ q r : ℚ, 0 ≤ q → q ≤ r → ∀ j, 0 ≤ idleTime N B (n * q) j / Real.sqrt n ∧
              idleTime N B (n * q) j / Real.sqrt n ≤ idleTime N B (n * r) j / Real.sqrt n) ∧
            (∀ q : ℚ, 0 ≤ q → ∀ j,
              0 ≤ (q : ℝ) - ((scaledPrimitives5 χ N lamn mun nun P n).2.2.2.2 q j / Real.sqrt n + (1 - nun j) * q)
                - idleTime N B (n * q) j / Real.sqrt n / Real.sqrt n ∧
              (q : ℝ) - ((scaledPrimitives5 χ N lamn mun nun P n).2.2.2.2 q j / Real.sqrt n + (1 - nun j) * q)
                - idleTime N B (n * q) j / Real.sqrt n / Real.sqrt n ≤ q) ∧
            (∀ q : ℚ, 0 ≤ q → ∃ m : Fin J → ℕ,
              (∀ j, ∀ r : ℚ, 0 ≤ r →
                ((r : ℝ) ≤ (q : ℝ) - ((scaledPrimitives5 χ N lamn mun nun P n).2.2.2.2 q j / Real.sqrt n + (1 - nun j) * q)
                  - idleTime N B (n * q) j / Real.sqrt n / Real.sqrt n →
                  (scaledPrimitives5 χ N lamn mun nun P n).2.2.1 r j + mun j * Real.sqrt n * r ≤ m j / Real.sqrt n) ∧
                ((q : ℝ) - ((scaledPrimitives5 χ N lamn mun nun P n).2.2.2.2 q j / Real.sqrt n + (1 - nun j) * q)
                  - idleTime N B (n * q) j / Real.sqrt n / Real.sqrt n < r →
                  m j / Real.sqrt n ≤ (scaledPrimitives5 χ N lamn mun nun P n).2.2.1 r j + mun j * Real.sqrt n * r)) ∧
              ∀ j, (Z (n * q) j : ℝ) / Real.sqrt n = (scaledPrimitives5 χ N lamn mun nun P n).1 j
                + (scaledPrimitives5 χ N lamn mun nun P n).2.1 q j + lamn j * Real.sqrt n * q
                + ∑ k, ((scaledPrimitives5 χ N lamn mun nun P n).2.2.2.1 (m k / n) k j + P k j * (m k / Real.sqrt n))
                - m j / Real.sqrt n) ∧
            (∀ q : ℚ, 0 ≤ q → ∀ j, ∀ i : ℕ, idleTime N B (n * q) j / Real.sqrt n ≤ 1 / ((i : ℝ) + 1) ∨
              ∃ s : ℚ, 0 ≤ s ∧ s ≤ q ∧ (Z (n * s) j : ℝ) / Real.sqrt n ≤ 1 / ((i : ℝ) + 1) ∧
                idleTime N B (n * q) j / Real.sqrt n ≤ idleTime N B (n * s) j / Real.sqrt n + 1 / ((i : ℝ) + 1)) := by
          clear * -
          intro J χ N Z B lamn mun nun P n hn hvalid hsol
          have hnpos : (0:ℝ) < n := Nat.cast_pos.mpr hn
          have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
          have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
          have hcq : ∀ q : ℚ, 0 ≤ q → (0:ℝ) ≤ n * q := fun q hq => mul_nonneg hnpos.le (Rat.cast_nonneg.mpr hq)
          have hnn : ∀ j k, 0 ≤ N.up j k ∧ 0 ≤ N.down j k := hvalid.1.1
          have hTmono : ∀ j a b, a ≤ b → N.cycleStart j a ≤ N.cycleStart j b := by
            intro j a b hab
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
              (fun i _ _ => add_nonneg (hnn j i).1 (hnn j i).2)
          have hTsucc : ∀ j l, N.cycleStart j (l+1)
              = N.cycleStart j l + (N.up j l + N.down j l) := fun j l => Finset.sum_range_succ _ _
          have hdisj : ∀ j s, N.IsUp j s → ¬ N.IsDown j s := by
            rintro j s ⟨l, h1, h2⟩ ⟨l', h3, h4⟩
            rcases lt_trichotomy l l' with h | h | h
            · have h5 := hTmono j (l+1) l' h
              have h6 := hTsucc j l
              linarith only [h5, h6, h2, h3, (hnn j l').1, (hnn j l).2]
            · subst h; linarith only [h2, h3, h4, h1]
            · have h5 := hTmono j (l'+1) l h
              linarith only [h5, h1, h4]
          have hcover : ∀ j s, 0 ≤ s → N.IsUp j s ∨ N.IsDown j s := by
            intro j s hs
            have hex : ∃ l, s < N.cycleStart j l :=
              ((hvalid.1.2 j).eventually_gt_atTop s).exists
            classical
            obtain ⟨l, hl, hmin⟩ : ∃ l, s < N.cycleStart j l ∧ ∀ m < l, ¬ s < N.cycleStart j m :=
              ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
            have hl0 : l ≠ 0 := by
              intro h0
              have h00 : N.cycleStart j 0 = 0 := Finset.sum_range_zero _
              rw [h0, h00] at hl; exact absurd hs (not_le.mpr hl)
            obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
            have hle : N.cycleStart j l' ≤ s := not_lt.mp (hmin l' (Nat.lt_succ_self l'))
            by_cases hu : s < N.cycleStart j l' + N.up j l'
            · exact Or.inl ⟨l', hle, hu⟩
            · exact Or.inr ⟨l', not_lt.mp hu, hl⟩
          have hDmeas : ∀ j, MeasurableSet {s | N.IsDown j s} := by
            intro j
            have : {s | N.IsDown j s} = ⋃ l, Set.Ico (N.cycleStart j l + N.up j l)
                (N.cycleStart j (l+1)) :=
              Set.ext fun s => (Set.mem_iUnion (x := s) (s := fun l => Set.Ico (N.cycleStart j l + N.up j l) (N.cycleStart j (l+1)))).symm
            rw [this]; exact MeasurableSet.iUnion fun l => measurableSet_Ico
          obtain ⟨Y, hYdef⟩ : ∃ Y : Fin J → ℝ → ℝ, ∀ j s,
              Y j s = s - N.downTime j s - B s j :=
            ⟨fun j s => s - N.downTime j s - B s j, fun _ _ => rfl⟩
          have hBle : ∀ j s, 0 ≤ s → 0 ≤ B s j ∧ B s j ≤ s := by
            intro j s hs
            rw [(hsol s hs j).2.2]
            refine ⟨measureReal_nonneg, ?_⟩
            calc volume.real {x | x ∈ Set.Icc 0 s ∧ 0 < Z x j ∧ N.IsUp j x}
                ≤ volume.real (Set.Icc (0:ℝ) s) :=
                  measureReal_mono (fun x hx => hx.1) measure_Icc_lt_top.ne
              _ = s := by rw [Real.volume_real_Icc, sub_zero, max_eq_left hs]
          have hDle : ∀ j s, 0 ≤ s → 0 ≤ N.downTime j s ∧ N.downTime j s ≤ s := by
            intro j s hs
            refine ⟨measureReal_nonneg, ?_⟩
            calc volume.real (Set.Icc 0 s ∩ {x | N.IsDown j x})
                ≤ volume.real (Set.Icc (0:ℝ) s) :=
                  measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne
              _ = s := by rw [Real.volume_real_Icc, sub_zero, max_eq_left hs]
          have hY0 : ∀ j, Y j 0 = 0 := by
            intro j
            have h1 := hBle j 0 le_rfl
            have h2 := hDle j 0 le_rfl
            rw [hYdef]; linarith only [h1.1, h1.2, h2.1, h2.2]
          have hinc : ∀ j a b, 0 ≤ a → a ≤ b →
              ((0 ≤ B b j - B a j ∧ B b j - B a j ≤ b - a) ∧
              (0 ≤ N.downTime j b - N.downTime j a ∧ N.downTime j b - N.downTime j a ≤ b - a)) ∧
              (0 ≤ Y j b - Y j a ∧ Y j b - Y j a ≤ b - a) ∧
              ((∀ s ∈ Set.Ioc a b, 0 < Z s j) → Y j b = Y j a) := by
            intro j a b ha hab
            have hb : 0 ≤ b := ha.trans hab
            set Dn := {x | N.IsDown j x} with hDn
            have hBinc : B b j - B a j = volume.real
                ({x | x ∈ Set.Icc 0 b ∧ 0 < Z x j ∧ N.IsUp j x} ∩ Set.Ioc a b) := by
              rw [(hsol b hb j).2.2, (hsol a ha j).2.2]
              have hfin : volume {x | x ∈ Set.Icc 0 b ∧ 0 < Z x j ∧ N.IsUp j x} ≠ ⊤ :=
                ((measure_mono (fun x hx => hx.1)).trans_lt (measure_Icc_lt_top (a := (0:ℝ)) (b := b))).ne
              have := measureReal_inter_add_sdiff (μ := volume) (s := {x | x ∈ Set.Icc 0 b ∧ 0 < Z x j ∧ N.IsUp j x}) (t := Set.Ioc a b) measurableSet_Ioc hfin
              have hset : {x | x ∈ Set.Icc 0 b ∧ 0 < Z x j ∧ N.IsUp j x} \ Set.Ioc a b
                  = {x | x ∈ Set.Icc 0 a ∧ 0 < Z x j ∧ N.IsUp j x} := by
                ext s
                constructor
                · rintro ⟨⟨⟨h0, hb'⟩, hz, hu⟩, hn⟩
                  exact ⟨⟨h0, by by_contra h; exact hn ⟨not_le.mp h, hb'⟩⟩, hz, hu⟩
                · rintro ⟨⟨h0, ha'⟩, hz, hu⟩
                  exact ⟨⟨⟨h0, ha'.trans hab⟩, hz, hu⟩, fun h => (not_lt.mpr ha') h.1⟩
              rw [hset] at this; linarith only [this]
            have hDinc : N.downTime j b - N.downTime j a = volume.real (Set.Ioc a b ∩ Dn) := by
              have hfin : volume (Set.Icc 0 b ∩ Dn) ≠ ⊤ :=
                ((measure_mono Set.inter_subset_left).trans_lt (measure_Icc_lt_top (a := (0:ℝ)) (b := b))).ne
              have := measureReal_inter_add_sdiff (μ := volume) (s := Set.Icc 0 b ∩ Dn) (t := Set.Ioc a b) measurableSet_Ioc hfin
              have hset1 : (Set.Icc 0 b ∩ Dn) ∩ Set.Ioc a b = Set.Ioc a b ∩ Dn := by
                ext s
                constructor
                · rintro ⟨⟨_, hd⟩, h⟩; exact ⟨h, hd⟩
                · rintro ⟨h, hd⟩; exact ⟨⟨⟨ha.trans h.1.le, h.2⟩, hd⟩, h⟩
              have hset2 : (Set.Icc 0 b ∩ Dn) \ Set.Ioc a b = Set.Icc 0 a ∩ Dn := by
                ext s
                constructor
                · rintro ⟨⟨⟨h0, hb'⟩, hd⟩, hn⟩
                  exact ⟨⟨h0, by by_contra h; exact hn ⟨not_le.mp h, hb'⟩⟩, hd⟩
                · rintro ⟨⟨h0, ha'⟩, hd⟩
                  exact ⟨⟨⟨h0, ha'.trans hab⟩, hd⟩, fun h => (not_lt.mpr ha') h.1⟩
              rw [hset1, hset2] at this
              show volume.real (Set.Icc 0 b ∩ Dn) - volume.real (Set.Icc 0 a ∩ Dn) = _
              linarith only [this]
            have hsplit : volume.real (Set.Ioc a b ∩ Dn) + volume.real (Set.Ioc a b \ Dn) = b - a := by
              rw [measureReal_inter_add_sdiff (hDmeas j) measure_Ioc_lt_top.ne,
                Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab)]
            have hsub : {x | x ∈ Set.Icc 0 b ∧ 0 < Z x j ∧ N.IsUp j x} ∩ Set.Ioc a b
                ⊆ Set.Ioc a b \ Dn := by
              rintro x ⟨⟨_, _, hu⟩, hx⟩; exact ⟨hx, hdisj j x hu⟩
            have hle := measureReal_mono (μ := volume) hsub ((measure_mono Set.diff_subset).trans_lt (measure_Ioc_lt_top (a := a) (b := b))).ne
            have h1 : 0 ≤ volume.real
                ({x | x ∈ Set.Icc 0 b ∧ 0 < Z x j ∧ N.IsUp j x} ∩ Set.Ioc a b) := measureReal_nonneg
            have h2 : 0 ≤ volume.real (Set.Ioc a b ∩ Dn) := measureReal_nonneg
            have h3 : 0 ≤ volume.real (Set.Ioc a b \ Dn) := measureReal_nonneg
            rw [hYdef, hYdef]
            refine ⟨⟨⟨by linarith only [hBinc, h1], by linarith only [hBinc, hle, hsplit, h2]⟩,
              by linarith only [hDinc, h2], by linarith only [hDinc, hsplit, h3]⟩,
              ⟨by linarith only [hBinc, hDinc, hsplit, hle], by linarith only [hBinc, hDinc, h1, h2]⟩, ?_⟩
            intro hpos
            have heq : {x | x ∈ Set.Icc 0 b ∧ 0 < Z x j ∧ N.IsUp j x} ∩ Set.Ioc a b
                = Set.Ioc a b \ Dn := by
              apply le_antisymm hsub
              rintro x ⟨hx, hxd⟩
              have hx0 : 0 ≤ x := ha.trans hx.1.le
              refine ⟨⟨⟨hx0, hx.2⟩, hpos x hx, ?_⟩, hx⟩
              rcases hcover j x hx0 with h | h
              · exact h
              · exact absurd h hxd
            rw [heq] at hBinc
            linarith only [hBinc, hDinc, hsplit]
          have hZnn : ∀ j s, 0 ≤ s → 0 ≤ Z s j := fun j s hs => (hsol s hs j).1
          have hcompl : ∀ j τ, 0 ≤ τ → ∀ δ, 0 < δ → Y j τ ≤ 0 ∨
              ∃ s, 0 ≤ s ∧ s ≤ τ ∧ Z s j = 0 ∧ Y j τ ≤ Y j s + δ := by
            intro j τ hτ δ hδ
            by_cases hne : ∃ s ∈ Set.Icc 0 τ, Z s j = 0
            · right
              set Zs := {s | s ∈ Set.Icc 0 τ ∧ Z s j = 0} with hZs
              have hbdd : BddAbove Zs := ⟨τ, fun s hs => hs.1.2⟩
              have hZne : Zs.Nonempty := by obtain ⟨s, hs, h⟩ := hne; exact ⟨s, hs, h⟩
              set σ := sSup Zs
              have hστ : σ ≤ τ := csSup_le hZne (fun s hs => hs.1.2)
              have hσ0 : 0 ≤ σ := by
                obtain ⟨s, hs⟩ := hZne; exact hs.1.1.trans (le_csSup hbdd hs)
              have hflat : Y j τ = Y j σ := by
                refine ((hinc j σ τ hσ0 hστ).2.2) ?_
                intro s hs
                have h0 : 0 ≤ s := hσ0.trans hs.1.le
                rcases (hZnn j s h0).lt_or_eq with h | h
                · exact h
                · exfalso
                  have : s ≤ σ := le_csSup hbdd ⟨⟨h0, hs.2⟩, h.symm⟩
                  exact absurd hs.1 (not_lt.mpr this)
              obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup hZne (sub_lt_self σ hδ)
              have hsσ : s ≤ σ := le_csSup hbdd hs
              have := (hinc j s σ hs.1.1 hsσ).2.1.2
              exact ⟨s, hs.1.1, hs.1.2, hs.2, by linarith only [this, hflat, hlt]⟩
            · left
              push Not at hne
              have := (hinc j 0 τ le_rfl hτ).2.2 (fun s hs => by
                have h0 : 0 ≤ s := le_of_lt hs.1
                exact lt_of_le_of_ne (hZnn j s h0) (hne s ⟨h0, hs.2⟩).symm)
              rw [this, hY0]
          have hAev : ∀ t, 0 ≤ t → ∀ j, ∀ᶠ s in 𝓝[≥] t, N.A s j = N.A t j := by
            intro t ht j
            have h := (hvalid.2.2.1 j t ht).1
            have h2 := h.eventually (Metric.ball_mem_nhds _ (one_pos))
            filter_upwards [h2] with s hs
            rw [Nat.dist_cast_real] at hs
            by_contra hne
            exact absurd (Nat.pairwise_one_le_dist hne) (not_le.mpr hs)
          have hSev : ∀ t, 0 ≤ t → ∀ j, ∀ᶠ s in 𝓝[≥] t, N.S s j = N.S t j := by
            intro t ht j
            have h := (hvalid.2.2.1 j t ht).2
            have h2 := h.eventually (Metric.ball_mem_nhds _ (one_pos))
            filter_upwards [h2] with s hs
            rw [Nat.dist_cast_real] at hs
            by_contra hne
            exact absurd (Nat.pairwise_one_le_dist hne) (not_le.mpr hs)
          have hBt : ∀ t, 0 ≤ t → ∀ j, Tendsto (fun s => B s j) (𝓝[≥] t) (𝓝[≥] (B t j)) := by
            intro t ht j
            rw [tendsto_nhdsWithin_iff]
            constructor
            · rw [Metric.tendsto_nhdsWithin_nhds]
              intro ε hε
              refine ⟨ε, hε, fun s hs hd => ?_⟩
              have h := (hinc j t s ht hs).1.1
              rw [Real.dist_eq] at hd ⊢
              rw [abs_of_nonneg h.1]
              exact lt_of_le_of_lt (h.2.trans (le_abs_self _)) hd
            · filter_upwards [self_mem_nhdsWithin] with s hs
              exact sub_nonneg.mp (hinc j t s ht hs).1.1.1
          have hZev : ∀ t, 0 ≤ t → ∀ j, ∀ᶠ s in 𝓝[≥] t, Z s j = Z t j := by
            intro t ht j
            have h1 : ∀ᶠ s in 𝓝[≥] t, ∀ k, N.S (B s k) k = N.S (B t k) k := by
              rw [eventually_all]
              intro k
              exact (hBt t ht k).eventually (hSev (B t k) (hBle k t ht).1 k)
            filter_upwards [h1, hAev t ht j, self_mem_nhdsWithin] with s hs hA hst
            have hs0 : 0 ≤ s := ht.trans hst
            rw [(hsol s hs0 j).2.1, (hsol t ht j).2.1, hA]
            simp only [hs]
          have hidle : ∀ s j, idleTime N B s j = Y j s := by
            intro s j; rw [hYdef]; rfl
          have hbeq : ∀ q : ℚ, 0 ≤ q → ∀ j, (q : ℝ) - ((scaledPrimitives5 χ N lamn mun nun P n).2.2.2.2 q j / Real.sqrt n + (1 - nun j) * q)
                - idleTime N B (n * q) j / Real.sqrt n / Real.sqrt n = B (n * q) j / n := by
            intro q hq j
            have hq' : ¬ ((q:ℝ) < 0) := not_lt.mpr (Rat.cast_nonneg.mpr hq)
            simp only [scaledPrimitives5, centredDown, hq', if_false, hidle, hYdef]
            rw [div_div, div_div, hsq]
            field_simp
            ring
          refine ⟨hZev, fun a b ha hab j => (hinc j a b ha hab).1, ?_, ?_, ?_, ?_, ?_⟩
          · intro q hq j
            exact div_nonneg (Int.cast_nonneg (hZnn j _ (hcq q hq))) hsqpos.le
          · intro q r hq hqr j
            have hq' := hcq q hq
            have hqr' : (n:ℝ) * q ≤ n * r := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hqr) hnpos.le
            rw [hidle, hidle]
            refine ⟨div_nonneg ?_ hsqpos.le, div_le_div_of_nonneg_right ?_ hsqpos.le⟩
            · have := (hinc j 0 _ le_rfl hq').2.1.1
              rw [hY0, sub_zero] at this; exact this
            · exact sub_nonneg.mp (hinc j _ _ hq' hqr').2.1.1
          · intro q hq j
            rw [hbeq q hq j]
            have := hBle j _ (hcq q hq)
            exact ⟨div_nonneg this.1 hnpos.le, (div_le_iff₀ hnpos).mpr (this.2.trans_eq (mul_comm _ _))⟩
          · intro q hq
            have hq' := hcq q hq
            have hq0 : ¬ ((q:ℝ) < 0) := not_lt.mpr (Rat.cast_nonneg.mpr hq)
            refine ⟨fun j => N.S (B (n * q) j) j, ?_, ?_⟩
            · intro j r hr
              rw [hbeq q hq j]
              have hr0 : (0:ℝ) ≤ r := Rat.cast_nonneg.mpr hr
              have hSr : (scaledPrimitives5 χ N lamn mun nun P n).2.2.1 r j + mun j * Real.sqrt n * r
                  = N.S (n * r) j / Real.sqrt n := by
                simp only [scaledPrimitives5, scaledPrimitives, not_lt.mpr hr0, if_false]
                rw [sub_div]
                have : mun j * (n:ℝ) * r / Real.sqrt n = mun j * Real.sqrt n * r := by
                  rw [div_eq_iff hsqpos.ne']; linear_combination (-(mun j * (r:ℝ))) * hsq
                rw [this]; ring
              rw [hSr]
              have hnr : (0:ℝ) ≤ n * r := mul_nonneg hnpos.le hr0
              constructor
              · intro h
                rw [le_div_iff₀ hnpos] at h
                apply div_le_div_of_nonneg_right _ hsqpos.le
                exact Nat.cast_le.mpr ((hvalid.2.1 j).2 hnr (hBle j _ hq').1 ((mul_comm _ _).trans_le h))
              · intro h
                rw [div_lt_iff₀ hnpos] at h
                apply div_le_div_of_nonneg_right _ hsqpos.le
                exact Nat.cast_le.mpr ((hvalid.2.1 j).2 (hBle j _ hq').1 hnr (h.le.trans_eq (mul_comm _ _)))
            · intro j
              have hZeq := (hsol _ hq' j).2.1
              rw [hZeq]
              have hR : ∀ k, (scaledPrimitives5 χ N lamn mun nun P n).2.2.2.1 ((N.S (B (n * q) k) k : ℝ) / n) k j
                  + P k j * (N.S (B (n * q) k) k / Real.sqrt n) = (routingCount χ k j (N.S (B (n * q) k) k) : ℝ) / Real.sqrt n := by
                intro k
                have h0 : ¬ ((N.S (B (n * q) k) k : ℝ) / n < 0) := not_lt.mpr (div_nonneg (Nat.cast_nonneg _) hnpos.le)
                simp only [scaledPrimitives5, scaledPrimitives, h0, if_false]
                have h1 : (n:ℝ) * ((N.S (B (n * q) k) k : ℝ) / n) = (N.S (B (n * q) k) k : ℝ) :=
                  mul_div_cancel₀ _ hnpos.ne'
                rw [mul_assoc (P k j), h1, Nat.floor_natCast]
                ring
              simp only [hR]
              rw [← Finset.sum_div]
              simp only [scaledPrimitives5, scaledPrimitives, hq0, if_false]
              have : lamn j * Real.sqrt n * q = lamn j * n * q / Real.sqrt n := by
                rw [eq_div_iff hsqpos.ne']; linear_combination (lamn j * (q:ℝ)) * hsq
              rw [this]
              push_cast
              ring
          · intro q hq j i
            have hq' := hcq q hq
            have hi : (0:ℝ) < 1 / ((i:ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos i)
            simp only [hidle]
            rcases hcompl j (n * q) hq' (1 / ((i:ℝ) + 1) * Real.sqrt n) (mul_pos hi hsqpos) with h | ⟨s, hs0, hsq', hZs, hYs⟩
            · left
              exact (div_nonpos_of_nonpos_of_nonneg h hsqpos.le).trans hi.le
            · right
              obtain ⟨r, hr0, hrq, hsr, hZr⟩ : ∃ r : ℚ, 0 ≤ r ∧ r ≤ q ∧ s ≤ n * r ∧ Z (n * r) j = 0 := by
                rcases hsq'.eq_or_lt with h | h
                · exact ⟨q, hq, le_rfl, h.le, by rw [← h]; exact hZs⟩
                · have h1 := hZev s hs0 j
                  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
                  obtain ⟨η, hη, h1⟩ := h1
                  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min ((div_lt_iff₀ hnpos).mpr (h.trans_eq (mul_comm _ _)))
                    (div_lt_div_of_pos_right (lt_add_of_pos_right s hη) hnpos) : s / n < min (q:ℝ) ((s + η) / n))
                  have hr2a := (lt_min_iff.mp hr2).1
                  have hr2b := (lt_div_iff₀ hnpos).mp (lt_min_iff.mp hr2).2
                  have hr1' := (div_lt_iff₀ hnpos).mp hr1
                  have hr0 : (0:ℝ) ≤ r := (div_nonneg hs0 hnpos.le).trans hr1.le
                  have hsr : s ≤ n * r := hr1'.le.trans_eq (mul_comm _ _)
                  refine ⟨r, Rat.cast_nonneg.mp hr0, Rat.cast_le.mp hr2a.le, hsr, ?_⟩
                  rw [← hZs]
                  apply h1
                  · rw [Real.dist_eq]
                    exact abs_sub_lt_iff.mpr ⟨by linarith only [hr2b], by linarith only [hsr, hη]⟩
                  · exact hsr
              refine ⟨r, hr0, hrq, ?_, ?_⟩
              · rw [hZr, Int.cast_zero, zero_div]; exact hi.le
              · have hm := (hinc j s (n * r) hs0 hsr).2.1.1
                rw [← mul_div_cancel_right₀ (1 / ((i:ℝ) + 1)) hsqpos.ne', ← add_div]
                apply div_le_div_of_nonneg_right _ hsqpos.le
                linarith only [hm, hYs]
        have aux_stab : ∀ {J : ℕ} (P : Matrix (Fin J) (Fin J) ℝ) (_ : IsTransientSubstochastic P),
            ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℚ) (δ : ℝ) (u u' z z' : ℚ → Fin J → ℝ), 0 ≤ δ →
              (∀ q, 0 ≤ q → ∀ j, 0 ≤ z q j) → (∀ q, 0 ≤ q → ∀ j, 0 ≤ z' q j) →
              (∀ q r, 0 ≤ q → q ≤ r → ∀ j, 0 ≤ u q j ∧ u q j ≤ u r j) →
              (∀ q r, 0 ≤ q → q ≤ r → ∀ j, 0 ≤ u' q j ∧ u' q j ≤ u' r j) →
              (∀ q, 0 ≤ q → ∀ j, ∀ ε : ℝ, 0 < ε → u q j ≤ ε ∨ ∃ s, 0 ≤ s ∧ s ≤ q ∧ z s j ≤ ε ∧ u q j ≤ u s j + ε) →
              (∀ q, 0 ≤ q → ∀ j, ∀ ε : ℝ, 0 < ε → u' q j ≤ ε ∨ ∃ s, 0 ≤ s ∧ s ≤ q ∧ z' s j ≤ ε ∧ u' q j ≤ u' s j + ε) →
              (∀ q, 0 ≤ q → q ≤ T → ∀ j, |(z q j - (u q j - ∑ k, P k j * u q k)) - (z' q j - (u' q j - ∑ k, P k j * u' q k))| ≤ δ) →
              ∀ q, 0 ≤ q → q ≤ T → ∀ j, |u q j - u' q j| ≤ C * δ := by
          clear * -
          intro J P hP
          obtain ⟨hPnn, hProw, hPpow⟩ := hP
          have hPle1 : ∀ k j, P k j ≤ 1 := fun k j =>
            (Finset.single_le_sum (fun q _ => hPnn k q) (Finset.mem_univ j)).trans (hProw k)
          have hiter : ∀ i : ℕ, ∃ K, 0 ≤ K ∧ ∀ (w : Fin J → ℝ) (ε : ℝ), 0 ≤ ε →
              (∀ j, w j ≤ ε + ∑ k, P k j * w k) → ∀ j, w j ≤ ε * K + ∑ k, (P ^ i) k j * w k := by
            intro i
            induction i with
            | zero => exact ⟨0, le_rfl, fun w ε _ _ j => by
              rw [pow_zero, mul_zero, zero_add]
              simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, le_refl]⟩
            | succ i ih =>
              obtain ⟨K, hK0, hK⟩ := ih
              refine ⟨1 + K * J, add_nonneg zero_le_one (mul_nonneg hK0 (Nat.cast_nonneg J)), fun w ε hε hw j => ?_⟩
              have h1 : ∑ k, P k j * w k ≤ ∑ k, P k j * (ε * K + ∑ l, (P ^ i) l k * w l) :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hK w ε hε hw k) (hPnn k j)
              have h2 : ∑ k, P k j * (ε * K + ∑ l, (P ^ i) l k * w l)
                  = ε * K * ∑ k, P k j + ∑ l, (P ^ (i+1)) l j * w l := by
                simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, pow_succ, Matrix.mul_apply,
                  Finset.sum_mul]
                congr 1
                · exact Finset.sum_congr rfl fun k _ => by ring
                · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ =>
                    Finset.sum_congr rfl fun k _ => by ring
              have h3 : ∑ k, P k j ≤ J := by
                calc ∑ k, P k j ≤ ∑ _k : Fin J, (1:ℝ) := Finset.sum_le_sum fun k _ => hPle1 k j
                  _ = J := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
              have h4 : ε * K * ∑ k, P k j ≤ ε * K * J :=
                mul_le_mul_of_nonneg_left h3 (mul_nonneg hε hK0)
              have := hw j
              have h5 : ε * (1 + K * J) = ε + ε * K * J := by ring
              rw [h5]
              linarith only [this, h1, h2, h4]
          have hmat : ∃ C, 0 ≤ C ∧ ∀ (w : Fin J → ℝ) (ε : ℝ), (∀ j, 0 ≤ w j) → 0 ≤ ε →
              (∀ j, w j ≤ ε + ∑ k, P k j * w k) → ∀ j, w j ≤ C * ε := by
            have hev : ∀ᶠ m in atTop, ∀ l j, |(P ^ m) l j| < 1 / (2 * (J + 1)) := by
              rw [eventually_all]; intro l; rw [eventually_all]; intro j
              have h := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hPpow l) j)
              have hpos : (0:ℝ) < 1 / (2 * (J + 1)) := one_div_pos.mpr (mul_pos two_pos (Nat.cast_add_one_pos J))
              exact h.abs.eventually (gt_mem_nhds (by simp only [Matrix.zero_apply, Pi.zero_apply, abs_zero]; exact hpos))
            obtain ⟨m, hm⟩ := hev.exists
            obtain ⟨K, hK0, hK⟩ := hiter m
            refine ⟨2 * J * K, mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg J)) hK0, fun w ε hw0 hε hw j => ?_⟩
            have hb : ∀ j, w j ≤ ε * K + (∑ l, w l) / (2 * (J + 1)) := by
              intro j
              have h1 := hK w ε hε hw j
              have h2 : ∑ k, (P ^ m) k j * w k ≤ ∑ k, 1 / (2 * (J + 1)) * w k :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
                  ((le_abs_self _).trans (hm k j).le) (hw0 k)
              rw [← Finset.mul_sum] at h2
              have : 1 / (2 * ((J:ℝ) + 1)) * ∑ k, w k = (∑ l, w l) / (2 * (J + 1)) := by ring
              exact h1.trans (by rw [← this]; exact add_le_add le_rfl h2)
            have hsum : ∑ l, w l ≤ J * (ε * K) + J * ((∑ l, w l) / (2 * (J + 1))) := by
              calc ∑ l, w l ≤ ∑ _l : Fin J, (ε * K + (∑ l, w l) / (2 * (J + 1))) :=
                    Finset.sum_le_sum fun l _ => hb l
                _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
            have hS0 : 0 ≤ ∑ l, w l := Finset.sum_nonneg fun l _ => hw0 l
            have hJ : (J:ℝ) * ((∑ l, w l) / (2 * (J + 1))) ≤ (∑ l, w l) / 2 := by
              have hne : (J:ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos J).ne'
              have hd : 0 ≤ (∑ l, w l) / (2 * (J + 1)) :=
                div_nonneg hS0 (mul_pos two_pos (Nat.cast_add_one_pos J)).le
              calc (J:ℝ) * ((∑ l, w l) / (2 * (J + 1))) ≤ ((J:ℝ) + 1) * ((∑ l, w l) / (2 * (J + 1))) :=
                    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd
                _ = (∑ l, w l) / 2 := by rw [mul_div_assoc', mul_comm (2:ℝ), mul_div_mul_left _ _ hne]
            have hS : ∑ l, w l ≤ 2 * J * K * ε := by linarith only [hsum.trans (add_le_add le_rfl hJ)]
            have : w j ≤ ∑ l, w l := Finset.single_le_sum (fun l _ => hw0 l) (Finset.mem_univ j)
            linarith only [this, hS]
          obtain ⟨C, hC0, hC⟩ := hmat
          refine ⟨C, hC0, ?_⟩
          intro T δ u u' z z' hδ hz hz' hu hu' hc hc' hx q0 hq0 hq0T
          have hT : 0 ≤ T := hq0.trans hq0T
          -- one-sided estimate
          have hone : ∀ (u u' z z' : ℚ → Fin J → ℝ) (w : Fin J → ℝ),
              (∀ q, 0 ≤ q → ∀ j, 0 ≤ z' q j) →
              (∀ q r, 0 ≤ q → q ≤ r → ∀ j, 0 ≤ u' q j ∧ u' q j ≤ u' r j) →
              (∀ q, 0 ≤ q → ∀ j, ∀ ε : ℝ, 0 < ε → u q j ≤ ε ∨ ∃ s, 0 ≤ s ∧ s ≤ q ∧ z s j ≤ ε ∧ u q j ≤ u s j + ε) →
              (∀ q, 0 ≤ q → q ≤ T → ∀ j, |(z q j - (u q j - ∑ k, P k j * u q k)) - (z' q j - (u' q j - ∑ k, P k j * u' q k))| ≤ δ) →
              (∀ q, 0 ≤ q → q ≤ T → ∀ j, |u q j - u' q j| ≤ w j) →
              (∀ j, 0 ≤ w j) →
              ∀ q, 0 ≤ q → q ≤ T → ∀ j, u q j - u' q j ≤ δ + ∑ k, P k j * w k := by
            intro u u' z z' w hz' hu' hc hx hw hw0 q hq hqT j
            have hsum0 : 0 ≤ ∑ k, P k j * w k := Finset.sum_nonneg fun k _ => mul_nonneg (hPnn k j) (hw0 k)
            refine le_of_forall_pos_le_add fun ε hε => ?_
            rcases hc q hq j (ε/2) (half_pos hε) with h | ⟨s, hs, hsq, h1, h2⟩
            · have := (hu' q q hq le_rfl j).1
              linarith only [h, this, hsum0, hδ, hε]
            · have h3 := (hu' s q hs hsq j).2
              have h4 := hz' s hs j
              have h5 := (abs_le.mp (hx s hs (hsq.trans hqT) j)).1
              have h6 : ∑ k, P k j * u s k - ∑ k, P k j * u' s k ≤ ∑ k, P k j * w k := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_le_sum fun k _ => ?_
                rw [← mul_sub]
                exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hw s hs (hsq.trans hqT) k)) (hPnn k j)
              linarith only [h1, h2, h3, h4, h5, h6]
          let w : Fin J → ℝ := fun j => ⨆ q : {q : ℚ // 0 ≤ q ∧ q ≤ T}, |u q j - u' q j|
          have hbdd : ∀ j, BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q ∧ q ≤ T} => |u q j - u' q j|) := by
            intro j
            refine ⟨u T j + u' T j, ?_⟩
            rintro _ ⟨⟨q, hq, hqT⟩, rfl⟩
            have h1 := hu q T hq hqT j
            have h2 := hu' q T hq hqT j
            exact abs_sub_le_iff.mpr ⟨(sub_le_self _ h2.1).trans (h1.2.trans (le_add_of_nonneg_right (h2.1.trans h2.2))),
              (sub_le_self _ h1.1).trans (h2.2.trans (le_add_of_nonneg_left (h1.1.trans h1.2)))⟩
          have hw : ∀ q, 0 ≤ q → q ≤ T → ∀ j, |u q j - u' q j| ≤ w j := by
            intro q hq hqT j
            exact le_ciSup (hbdd j) ⟨q, hq, hqT⟩
          have hw0 : ∀ j, 0 ≤ w j := fun j => (abs_nonneg _).trans (hw 0 le_rfl hT j)
          haveI : Nonempty {q : ℚ // 0 ≤ q ∧ q ≤ T} := ⟨⟨0, le_rfl, hT⟩⟩
          have hfin := hC w δ hw0 hδ (by
            intro j
            refine ciSup_le ?_
            rintro ⟨q, hq, hqT⟩
            simp only
            rw [abs_le']
            constructor
            · exact hone u u' z z' w hz' hu' hc hx hw hw0 q hq hqT j
            · have := hone u' u z' z w hz hu hc' (fun q hq hqT j => by rw [abs_sub_comm]; exact hx q hq hqT j)
                (fun q hq hqT j => by rw [abs_sub_comm]; exact hw q hq hqT j) hw0 q hq hqT j
              linarith)
          intro j
          exact (hw q0 hq0 hq0T j).trans (hfin j)
        have aux_path : ∀ {J : ℕ} (lamn mun nun : ℕ → Fin J → ℝ) (lam mu nu clam cmu cnu : Fin J → ℝ)
            (P : Matrix (Fin J) (Fin J) ℝ) (_ : ParamHyp5 lamn mun nun lam mu nu clam cmu cnu P)
            (C : ℝ) (_ : 0 ≤ C)
            (_ : ∀ (T : ℚ) (δ : ℝ) (u u' z z' : ℚ → Fin J → ℝ), 0 ≤ δ →
              (∀ q, 0 ≤ q → ∀ j, 0 ≤ z q j) → (∀ q, 0 ≤ q → ∀ j, 0 ≤ z' q j) →
              (∀ q r, 0 ≤ q → q ≤ r → ∀ j, 0 ≤ u q j ∧ u q j ≤ u r j) →
              (∀ q r, 0 ≤ q → q ≤ r → ∀ j, 0 ≤ u' q j ∧ u' q j ≤ u' r j) →
              (∀ q, 0 ≤ q → ∀ j, ∀ ε : ℝ, 0 < ε → u q j ≤ ε ∨ ∃ s, 0 ≤ s ∧ s ≤ q ∧ z s j ≤ ε ∧ u q j ≤ u s j + ε) →
              (∀ q, 0 ≤ q → ∀ j, ∀ ε : ℝ, 0 < ε → u' q j ≤ ε ∨ ∃ s, 0 ≤ s ∧ s ≤ q ∧ z' s j ≤ ε ∧ u' q j ≤ u' s j + ε) →
              (∀ q, 0 ≤ q → q ≤ T → ∀ j, |(z q j - (u q j - ∑ k, P k j * u q k)) - (z' q j - (u' q j - ∑ k, P k j * u' q k))| ≤ δ) →
              ∀ q, 0 ≤ q → q ≤ T → ∀ j, |u q j - u' q j| ≤ C * δ)
            (e : ℕ → PrimTuple5 J) (e' : PrimTuple5 J) (z y : ℕ → ℚ → Fin J → ℝ) (z' y' : ℚ → Fin J → ℝ) (N₀ : ℕ)
            (_ : PrimConv5 e e')
            (_ : ∀ n, N₀ ≤ n → ∀ q : ℚ, 0 ≤ q → ∀ j, 0 ≤ z n q j)
            (_ : ∀ n, N₀ ≤ n → ∀ q r : ℚ, 0 ≤ q → q ≤ r → ∀ j, 0 ≤ y n q j ∧ y n q j ≤ y n r j)
            (_ : ∀ n, N₀ ≤ n → ∀ q : ℚ, 0 ≤ q → ∀ j,
              0 ≤ (q : ℝ) - ((e n).2.2.2.2 q j / Real.sqrt n + (1 - nun n j) * q) - y n q j / Real.sqrt n ∧
              (q : ℝ) - ((e n).2.2.2.2 q j / Real.sqrt n + (1 - nun n j) * q) - y n q j / Real.sqrt n ≤ q)
            (_ : ∀ n, N₀ ≤ n → ∀ q : ℚ, 0 ≤ q → ∃ m : Fin J → ℕ,
              (∀ j, ∀ r : ℚ, 0 ≤ r →
                ((r : ℝ) ≤ (q : ℝ) - ((e n).2.2.2.2 q j / Real.sqrt n + (1 - nun n j) * q) - y n q j / Real.sqrt n →
                  (e n).2.2.1 r j + mun n j * Real.sqrt n * r ≤ m j / Real.sqrt n) ∧
                ((q : ℝ) - ((e n).2.2.2.2 q j / Real.sqrt n + (1 - nun n j) * q) - y n q j / Real.sqrt n < r →
                  m j / Real.sqrt n ≤ (e n).2.2.1 r j + mun n j * Real.sqrt n * r)) ∧
              ∀ j, z n q j = (e n).1 j + (e n).2.1 q j + lamn n j * Real.sqrt n * q
                + ∑ k, ((e n).2.2.2.1 (m k / n) k j + P k j * (m k / Real.sqrt n)) - m j / Real.sqrt n)
            (_ : ∀ n, N₀ ≤ n → ∀ q : ℚ, 0 ≤ q → ∀ j, ∀ i : ℕ, y n q j ≤ 1 / ((i : ℝ) + 1) ∨
              ∃ s : ℚ, 0 ≤ s ∧ s ≤ q ∧ z n s j ≤ 1 / ((i : ℝ) + 1) ∧ y n q j ≤ y n s j + 1 / ((i : ℝ) + 1))
            (_ : ∀ q : ℚ, 0 ≤ q → ∀ j, 0 ≤ z' q j)
            (_ : ∀ q r : ℚ, 0 ≤ q → q ≤ r → ∀ j, 0 ≤ y' q j ∧ y' q j ≤ y' r j)
            (_ : ∀ q : ℚ, 0 ≤ q → ∀ j, ∀ i : ℕ, y' q j ≤ 1 / ((i : ℝ) + 1) ∨
              ∃ s : ℚ, 0 ≤ s ∧ s ≤ q ∧ z' s j ≤ 1 / ((i : ℝ) + 1) ∧ y' q j ≤ y' s j + 1 / ((i : ℝ) + 1))
            (_ : ∀ q : ℚ, 0 ≤ q → ∀ j, z' q j = e'.1 j + e'.2.1 q j
              + ∑ k, (e'.2.2.2.1 (mu k * nu k * q) k j + P k j * e'.2.2.1 (nu k * q) k) - e'.2.2.1 (nu j * q) j
              + (clam j - (mu j * cnu j + nu j * cmu j) + ∑ k, P k j * (mu k * cnu k + nu k * cmu k)) * q
              + mu j * e'.2.2.2.2 q j - ∑ k, mu k * P k j * e'.2.2.2.2 q k
              + (mu j * y' q j - ∑ k, P k j * (mu k * y' q k)))
            (_ : ∀ T i : ℕ, ∃ i' : ℕ, ∀ q r : ℚ, 0 ≤ q → q ≤ T → 0 ≤ r → r ≤ T → ∀ k,
              |(r : ℝ) - nu k * q| ≤ 1 / ((i' : ℝ) + 1) → |e'.2.2.1 r k - e'.2.2.1 (nu k * q) k| ≤ 1 / ((i : ℝ) + 1))
            (_ : ∀ T i : ℕ, ∃ i' : ℕ, ∀ q r : ℚ, 0 ≤ q → q ≤ T → 0 ≤ r → r ≤ T → ∀ k j,
              |(r : ℝ) - mu k * nu k * q| ≤ 1 / ((i' : ℝ) + 1) →
                |e'.2.2.2.1 r k j - e'.2.2.2.1 (mu k * nu k * q) k j| ≤ 1 / ((i : ℝ) + 1))
            (_ : ∀ T : ℕ, ∃ K : ℕ, ∀ q : ℚ, 0 ≤ q → q ≤ T → ∀ j, |e'.2.1 q j| ≤ K ∧ |e'.2.2.1 q j| ≤ K ∧
              |e'.2.2.2.2 q j| ≤ K ∧ ∀ k, |e'.2.2.2.1 q k j| ≤ K),
            ∀ (T : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ q : ℚ, 0 ≤ q → q ≤ T → ∀ j,
              |z n q j - z' q j| ≤ ε ∧ |y n q j - y' q j| ≤ ε := by
          clear * -
          intro J lamn mun nun lam mu nu clam cmu cnu P hpar C hC0 hstab e e' z y z' y' N₀ hconv
            hP1 hP2 hP3 hP4 hP5 hL1 hL2 hL3 hLeq hL4S hL4R hL5 T
          obtain ⟨hlam, hlam0, hmu, hmu0, hnu, hnu01, hbal, hPT⟩ := hpar
          obtain ⟨hZ0c, hAc, hSc, hRc, hDc⟩ := hconv
          obtain ⟨hPnn, hProw, hPpow⟩ := hPT
          -- unif from sequences
          have hunif : ∀ (f : ℕ → ℚ → Fin J → ℝ),
              (∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j, Tendsto (fun n => f n (q n) j) atTop (𝓝 0)) →
              ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q : ℚ, 0 ≤ q → q ≤ T → ∀ j, |f n q j| ≤ ε := by
            clear * - J T
            intro f hf ε hε
            classical
            have hT0 : (0:ℚ) ≤ T := Nat.cast_nonneg T
            have h : ∀ j, ∀ᶠ n in atTop, ∀ q : ℚ, 0 ≤ q → q ≤ T → |f n q j| ≤ ε := by
              intro j
              let q : ℕ → ℚ := fun n => if h : ∃ q : ℚ, 0 ≤ q ∧ q ≤ T ∧ ε < |f n q j| then h.choose else 0
              have hq : ∀ n, 0 ≤ q n ∧ q n ≤ T := by
                intro n
                by_cases h : ∃ q : ℚ, 0 ≤ q ∧ q ≤ T ∧ ε < |f n q j|
                · simp only [q, dif_pos h]; exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
                · simp only [q, dif_neg h]; exact ⟨le_rfl, hT0⟩
              have h1 := (hf q hq j).abs
              rw [abs_zero] at h1
              filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn q0 hq0 hq0T
              by_contra hc
              push Not at hc
              have h : ∃ q : ℚ, 0 ≤ q ∧ q ≤ T ∧ ε < |f n q j| := ⟨q0, hq0, hq0T, hc⟩
              simp only [q, dif_pos h] at hn
              linarith only [hn, h.choose_spec.2.2]
            have h2 := eventually_all.mpr h
            filter_upwards [h2] with n hn q hq hqT j
            exact hn j q hq hqT
          -- boundedness toolkit
          obtain ⟨Bd, hBd⟩ : ∃ Bd : (ℕ → ℝ) → Prop, ∀ a, Bd a ↔ ∃ K, ∀ᶠ n in atTop, |a n| ≤ K := ⟨fun a => _, fun a => Iff.rfl⟩
          have bd_add : ∀ a b, Bd a → Bd b → Bd (fun n => a n + b n) := by
            clear * - Bd hBd
            intro a b ha hb
            rw [hBd] at *
            obtain ⟨K, hK⟩ := ha
            obtain ⟨K', hK'⟩ := hb
            refine ⟨K + K', ?_⟩
            filter_upwards [hK, hK'] with n h1 h2
            exact (abs_add_le _ _).trans (add_le_add h1 h2)
          have bd_mul : ∀ a b, Bd a → Bd b → Bd (fun n => a n * b n) := by
            clear * - Bd hBd
            intro a b ha hb
            rw [hBd] at *
            obtain ⟨K, hK⟩ := ha
            obtain ⟨K', hK'⟩ := hb
            refine ⟨K * K', ?_⟩
            filter_upwards [hK, hK'] with n h1 h2
            rw [abs_mul]
            exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
          have bd_const : ∀ c : ℝ, Bd (fun _ => c) := by
            intro c; rw [hBd]; exact ⟨|c|, Eventually.of_forall fun _ => le_rfl⟩
          have bd_sub : ∀ a b, Bd a → Bd b → Bd (fun n => a n - b n) := by
            clear * - Bd bd_add bd_mul bd_const
            intro a b ha hb
            have := bd_add _ _ ha (bd_mul _ _ (bd_const (-1)) hb)
            refine (by ext n; ring : (fun n => a n + (-1) * b n) = fun n => a n - b n) ▸ this
          have bd_sum : ∀ (a : Fin J → ℕ → ℝ), (∀ k, Bd (a k)) → Bd (fun n => ∑ k, a k n) := by
            clear * - J Bd hBd
            intro a ha
            simp only [hBd] at *
            choose K hK using ha
            refine ⟨∑ k, K k, ?_⟩
            filter_upwards [eventually_all.mpr hK] with n hn
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hn k)
          have bd_tend : ∀ (a : ℕ → ℝ) (c : ℝ), Tendsto a atTop (𝓝 c) → Bd a := by
            clear * - Bd hBd
            intro a c h
            rw [hBd]
            refine ⟨|c| + 1, ?_⟩
            filter_upwards [h.abs.eventually (ge_mem_nhds (lt_add_one |c|))] with n hn using hn
          have bd_congr : ∀ a b : ℕ → ℝ, Bd a → (∀ᶠ n in atTop, b n = a n) → Bd b := by
            clear * - Bd hBd
            intro a b ha hab
            rw [hBd] at *
            obtain ⟨K, hK⟩ := ha
            refine ⟨K, ?_⟩
            filter_upwards [hK, hab] with n h1 h2
            rw [h2]; exact h1
          have zero_mul_bd : ∀ a b : ℕ → ℝ, Tendsto a atTop (𝓝 0) → Bd b → Tendsto (fun n => a n * b n) atTop (𝓝 0) := by
            clear * - Bd hBd
            intro a b ha hb
            rw [hBd] at hb
            obtain ⟨K, hK⟩ := hb
            have h1 : Tendsto (fun n => |a n| * K) atTop (𝓝 0) := by
              have := ha.abs.mul_const K
              rwa [abs_zero, zero_mul] at this
            refine squeeze_zero_norm' ?_ h1
            filter_upwards [hK] with n hn
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
          -- sqrt facts
          have hsinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
          have hθ : ∀ (θn : ℕ → Fin J → ℝ) (θ c : Fin J → ℝ),
              Tendsto (fun n : ℕ => Real.sqrt n • (θn n - θ)) atTop (𝓝 c) →
              ∀ j, Tendsto (fun n : ℕ => Real.sqrt n * (θn n j - θ j)) atTop (𝓝 (c j)) ∧
                Tendsto (fun n => θn n j) atTop (𝓝 (θ j)) := by
            clear * - J hsinv
            intro θn θ c hc j
            have h1 : Tendsto (fun n : ℕ => Real.sqrt n * (θn n j - θ j)) atTop (𝓝 (c j)) := by
              exact tendsto_pi_nhds.mp hc j
            refine ⟨h1, ?_⟩
            have h2 := hsinv.mul h1
            rw [zero_mul] at h2
            have h3 : Tendsto (fun n => θn n j - θ j) atTop (𝓝 0) := by
              refine h2.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with n hn
              rw [← mul_assoc, inv_mul_cancel₀, one_mul]
              exact (Real.sqrt_pos.mpr (Nat.cast_pos.2 hn)).ne'
            have := h3.add_const (θ j)
            rw [zero_add] at this
            exact this.congr fun n => sub_add_cancel _ _
          have hmun : ∀ j, Tendsto (fun n => mun n j) atTop (𝓝 (mu j)) := fun j => (hθ _ _ _ hmu j).2
          have hnun : ∀ j, Tendsto (fun n => nun n j) atTop (𝓝 (nu j)) := fun j => (hθ _ _ _ hnu j).2
          have hmunpos : ∀ᶠ n in atTop, ∀ j, 0 < mun n j :=
            eventually_all.mpr fun j => (hmun j).eventually (lt_mem_nhds (hmu0 j))
          have hmuninv : ∀ j, Tendsto (fun n => (mun n j)⁻¹) atTop (𝓝 (mu j)⁻¹) := fun j =>
            (hmun j).inv₀ (hmu0 j).ne'
          have hpair : ∀ j, Tendsto (fun n : ℕ => Real.sqrt n * (mun n j * nun n j - mu j * nu j)) atTop
              (𝓝 (mu j * cnu j + nu j * cmu j)) := by
            clear * - mun nun mu nu cmu cnu hnu hmu hθ hnun
            intro j
            have h1 := ((hθ _ _ _ hmu j).1.mul (hnun j)).add ((hθ _ _ _ hnu j).1.const_mul (mu j))
            have h2 : cmu j * nu j + mu j * cnu j = mu j * cnu j + nu j * cmu j := by ring
            rw [h2] at h1
            refine h1.congr fun n => ?_
            ring
          have hdrift : ∀ j, Tendsto (fun n : ℕ => Real.sqrt n * (lamn n j + ∑ k, P k j * (mun n k * nun n k) - mun n j * nun n j))
              atTop (𝓝 (clam j - (mu j * cnu j + nu j * cmu j) + ∑ k, P k j * (mu k * cnu k + nu k * cmu k))) := by
            clear * - lamn mun nun mu nu clam cmu cnu P hbal hlam hθ hpair
            intro j
            have h1 := ((hθ _ _ _ hlam j).1.sub (hpair j)).add
              (tendsto_finsetSum Finset.univ (fun k _ => (hpair k).const_mul (P k j)))
            refine h1.congr fun n => ?_
            have hb := hbal j
            have h3 : ∑ k, P k j * (Real.sqrt n * (mun n k * nun n k - mu k * nu k))
                = Real.sqrt n * (∑ k, P k j * (mun n k * nun n k)) - Real.sqrt n * ∑ k, P k j * mu k * nu k := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun k _ => by ring
            rw [h3]
            linear_combination (-(Real.sqrt n)) * hb
          -- uoc to sequences
          have hU : ∀ (f : ℕ → ℝ → Fin J → ℝ) (g : ℝ → Fin J → ℝ), UocTendsto f g → ∀ (T' : ℝ) (t : ℕ → ℝ),
              (∀ᶠ n in atTop, t n ∈ Set.Icc 0 T') → ∀ j, Tendsto (fun n => f n (t n) j - g (t n) j) atTop (𝓝 0) := by
            clear * - J
            intro f g hfg T' t ht j
            rw [Metric.tendsto_nhds]
            intro ε hε
            filter_upwards [hfg T' ε hε, ht] with n hn hnt
            rw [Real.dist_eq, sub_zero]
            exact (norm_le_pi_norm (f n (t n) - g (t n)) j).trans_lt (hn _ hnt)
          have hUR : ∀ (T' : ℝ) (t : ℕ → ℝ), (∀ᶠ n in atTop, t n ∈ Set.Icc 0 T') → ∀ k j,
              Tendsto (fun n => (e n).2.2.2.1 (t n) k j - e'.2.2.2.1 (t n) k j) atTop (𝓝 0) := by
            clear * - e e' hRc
            intro T' t ht k j
            rw [Metric.tendsto_nhds]
            intro ε hε
            filter_upwards [hRc T' ε hε, ht] with n hn hnt
            rw [Real.dist_eq, sub_zero]
            have h1 := norm_le_pi_norm ((e n).2.2.2.1 (t n) - e'.2.2.2.1 (t n)) k
            have h2 := norm_le_pi_norm (((e n).2.2.2.1 (t n) - e'.2.2.2.1 (t n)) k) j
            exact (h2.trans h1).trans_lt (hn _ hnt)
          choose! m hm using hP4
          -- time change, service fluctuation, netput
          obtain ⟨b, hb⟩ : ∃ b : ℕ → ℚ → Fin J → ℝ, ∀ n q j, b n q j = (q : ℝ) - ((e n).2.2.2.2 q j / Real.sqrt n + (1 - nun n j) * q) - y n q j / Real.sqrt n := ⟨_, fun _ _ _ => rfl⟩
          simp only [← hb] at hm hP3
          obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℚ → Fin J → ℝ, ∀ n q j, σ n q j = m n q j / Real.sqrt n - mun n j * Real.sqrt n * b n q j := ⟨_, fun _ _ _ => rfl⟩
          obtain ⟨x, hx⟩ : ∃ x : ℕ → ℚ → Fin J → ℝ, ∀ n q j, x n q j = z n q j - (mun n j * y n q j - ∑ k, P k j * (mun n k * y n q k)) := ⟨_, fun _ _ _ => rfl⟩
          have hxeq : ∀ n, N₀ ≤ n → 1 ≤ n → ∀ q : ℚ, 0 ≤ q → ∀ j, x n q j = (e n).1 j + (e n).2.1 q j
              + ∑ k, ((e n).2.2.2.1 (m n q k / n) k j + P k j * σ n q k) - σ n q j
              + (Real.sqrt n * (lamn n j + ∑ k, P k j * (mun n k * nun n k) - mun n j * nun n j)) * q
              + mun n j * (e n).2.2.2.2 q j - ∑ k, mun n k * P k j * (e n).2.2.2.2 q k := by
            clear * - lamn mun nun P e y N₀ m hm b hb σ hσ x hx
            intro n hn hn1 q hq j
            have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.2 hn1)
            have hy : ∀ k, y n q k = Real.sqrt n * (nun n k * q - b n q k) - (e n).2.2.2.2 q k := by
              intro k
              have := hb n q k
              rw [this]
              have hs : Real.sqrt n * (Real.sqrt n)⁻¹ = 1 := mul_inv_cancel₀ hsqpos.ne'
              simp only [div_eq_mul_inv]
              linear_combination (-((e n).2.2.2.2 q k + y n q k)) * hs
            rw [hx, (hm n hn q hq).2 j]
            have hk : ∀ k, P k j * (m n q k / Real.sqrt n) = P k j * σ n q k
                + Real.sqrt n * q * (P k j * (mun n k * nun n k)) - mun n k * P k j * (e n).2.2.2.2 q k
                - P k j * (mun n k * y n q k) := by
              intro k
              rw [hσ, hy k]; ring
            have hsum : ∑ k, ((e n).2.2.2.1 (m n q k / n) k j + P k j * (m n q k / Real.sqrt n))
                = ∑ k, ((e n).2.2.2.1 (m n q k / n) k j + P k j * σ n q k)
                  + Real.sqrt n * q * ∑ k, P k j * (mun n k * nun n k)
                  - ∑ k, mun n k * P k j * (e n).2.2.2.2 q k - ∑ k, P k j * (mun n k * y n q k) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hk k]; ring
            rw [hsum, hσ n q j, hy j]
            ring
          -- sandwich
          have hsand : ∀ n, N₀ ≤ n → ∀ q : ℚ, 0 ≤ q → ∀ j, ∀ η : ℝ, 0 < η → 0 < mun n j → ∃ r r' : ℚ,
              0 ≤ r ∧ 0 ≤ r' ∧ |(r:ℝ) - b n q j| ≤ η ∧ |(r':ℝ) - b n q j| ≤ η ∧
              (e n).2.2.1 r j - η ≤ σ n q j ∧ σ n q j ≤ (e n).2.2.1 r' j + η := by
            clear * - mun e N₀ hP3 hm b σ hσ
            intro n hn q hq j η hη hmup
            have hb0 := (hP3 n hn q hq j).1
            have hM : 0 ≤ mun n j * Real.sqrt n := mul_nonneg hmup.le (Real.sqrt_nonneg _)
            have hM1 : 0 < mun n j * Real.sqrt n + 1 := add_pos_of_nonneg_of_pos hM one_pos
            obtain ⟨η', hη'0, hη'1, hη'2⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧ mun n j * Real.sqrt n * η' ≤ η := by
              refine ⟨η / (mun n j * Real.sqrt n + 1), div_pos hη hM1,
                div_le_self hη.le (le_add_of_nonneg_left hM), ?_⟩
              rw [mul_div_assoc', div_le_iff₀ hM1, mul_add, mul_one, mul_comm]
              exact le_add_of_nonneg_right hη.le
            obtain ⟨r', hr'1, hr'2⟩ := exists_rat_btwn (lt_add_of_pos_right (b n q j) hη'0)
            have hr'0 : (0:ℚ) ≤ r' := Rat.cast_nonneg.1 (hb0.trans hr'1.le)
            obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℚ, 0 ≤ r ∧ (r:ℝ) ≤ b n q j ∧ b n q j - η' ≤ r := by
              rcases hb0.eq_or_lt with h | h
              · refine ⟨0, le_rfl, ?_, ?_⟩
                · rw [Rat.cast_zero]; exact hb0
                · rw [Rat.cast_zero, ← h, zero_sub]; exact neg_nonpos.2 hη'0.le
              · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt h (sub_lt_self _ hη'0))
                have h1 := (le_max_left _ _).trans_lt hr1
                have h2 := (le_max_right _ _).trans_lt hr1
                exact ⟨r, Rat.cast_nonneg.1 h1.le, hr2.le, h2.le⟩
            refine ⟨r, r', hr0, hr'0, ?_, ?_, ?_, ?_⟩
            · exact abs_sub_le_iff.2 ⟨(sub_nonpos.2 hr1).trans hη.le, (sub_le_comm.1 hr2).trans hη'1⟩
            · exact abs_sub_le_iff.2 ⟨(sub_le_iff_le_add'.2 hr'2.le).trans hη'1, (sub_nonpos.2 hr'1.le).trans hη.le⟩
            · have h := ((hm n hn q hq).1 j r hr0).1 hr1
              have h3 : mun n j * Real.sqrt n * (b n q j - r) ≤ mun n j * Real.sqrt n * η' :=
                mul_le_mul_of_nonneg_left (sub_le_comm.1 hr2) hM
              rw [hσ]; linear_combination h + h3 + hη'2
            · have h := ((hm n hn q hq).1 j r' hr'0).2 hr'1
              have h3 : mun n j * Real.sqrt n * (r' - b n q j) ≤ mun n j * Real.sqrt n * η' :=
                mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hr'2.le) hM
              rw [hσ]; linear_combination h + h3 + hη'2
          -- sequences of sandwich times
          have hev0 : ∀ᶠ n in atTop, N₀ ≤ n ∧ 1 ≤ n ∧ ∀ j, 0 < mun n j := by
            clear * - mun N₀ hmunpos
            filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 1, hmunpos] with n h1 h2 h3
            exact ⟨h1, h2, h3⟩
          have hqbd : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → Bd (fun n => (q n : ℝ)) := by
            clear * - T Bd hBd
            intro q hq
            rw [hBd]
            refine ⟨T, Eventually.of_forall fun n => ?_⟩
            rw [abs_of_nonneg (Rat.cast_nonneg.2 (hq n).1)]
            exact (Rat.cast_le.2 (hq n).2).trans_eq (Rat.cast_natCast T)
          have hinv1 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have hσseq : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j, ∃ r r' : ℕ → ℚ,
              (∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ ((T + 1 : ℕ) : ℚ)) ∧ (∀ᶠ n in atTop, 0 ≤ r' n ∧ r' n ≤ ((T + 1 : ℕ) : ℚ)) ∧
              Tendsto (fun n => (r n : ℝ) - b n (q n) j) atTop (𝓝 0) ∧
              Tendsto (fun n => (r' n : ℝ) - b n (q n) j) atTop (𝓝 0) ∧
              ∀ᶠ n in atTop, (e n).2.2.1 (r n) j - 1 / ((n:ℝ) + 1) ≤ σ n (q n) j ∧
                σ n (q n) j ≤ (e n).2.2.1 (r' n) j + 1 / ((n:ℝ) + 1) := by
            clear * - mun e N₀ hP3 T b σ hsand hev0 hinv1
            intro q hq j
            have h1 : ∀ n, ∃ r r' : ℚ, (N₀ ≤ n ∧ 1 ≤ n ∧ ∀ j, 0 < mun n j) →
                (0 ≤ r ∧ 0 ≤ r' ∧ |(r:ℝ) - b n (q n) j| ≤ 1 / ((n:ℝ) + 1) ∧ |(r':ℝ) - b n (q n) j| ≤ 1 / ((n:ℝ) + 1) ∧
                (e n).2.2.1 r j - 1 / ((n:ℝ) + 1) ≤ σ n (q n) j ∧ σ n (q n) j ≤ (e n).2.2.1 r' j + 1 / ((n:ℝ) + 1)) := by
              intro n
              by_cases h : N₀ ≤ n ∧ 1 ≤ n ∧ ∀ j, 0 < mun n j
              · obtain ⟨r, r', hr⟩ := hsand n h.1 (q n) (hq n).1 j (1 / ((n:ℝ) + 1)) Nat.one_div_pos_of_nat (h.2.2 j)
                exact ⟨r, r', fun _ => hr⟩
              · exact ⟨0, 0, fun h' => absurd h' h⟩
            choose r r' hr using h1
            have hle1 : ∀ n : ℕ, 1 / ((n:ℝ) + 1) ≤ 1 := by
              intro n; exact (div_le_one (Nat.cast_add_one_pos n)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
            have hup : ∀ n, (N₀ ≤ n ∧ 1 ≤ n ∧ ∀ j, 0 < mun n j) → ∀ s : ℚ, |(s:ℝ) - b n (q n) j| ≤ 1 / ((n:ℝ) + 1) → s ≤ ((T + 1 : ℕ) : ℚ) := by
              intro n hn s hs
              have h2 := (abs_le.mp hs).2
              have h3 := (hP3 n hn.1 (q n) (hq n).1 j).2
              have h4 : ((q n : ℚ) : ℝ) ≤ T := (Rat.cast_le.2 (hq n).2).trans_eq (Rat.cast_natCast T)
              have h5 : (s:ℝ) ≤ (T:ℝ) + 1 := by linarith only [h2, h3, h4, hle1 n]
              exact (Rat.cast_le (K := ℝ)).1 (h5.trans_eq ((Nat.cast_succ T).symm.trans (Rat.cast_natCast _).symm))
            refine ⟨r, r', ?_, ?_, ?_, ?_, ?_⟩
            · filter_upwards [hev0] with n hn
              exact ⟨(hr n hn).1, hup n hn _ (hr n hn).2.2.1⟩
            · filter_upwards [hev0] with n hn
              exact ⟨(hr n hn).2.1, hup n hn _ (hr n hn).2.2.2.1⟩
            · refine squeeze_zero_norm' ?_ hinv1
              filter_upwards [hev0] with n hn using (hr n hn).2.2.1
            · refine squeeze_zero_norm' ?_ hinv1
              filter_upwards [hev0] with n hn using (hr n hn).2.2.2.1
            · filter_upwards [hev0] with n hn using (hr n hn).2.2.2.2
          have hbdS : ∀ r : ℕ → ℚ, (∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ ((T + 1 : ℕ) : ℚ)) → ∀ j,
              Tendsto (fun n => (e n).2.2.1 (r n) j - e'.2.2.1 (r n) j) atTop (𝓝 0) ∧ Bd (fun n => (e n).2.2.1 (r n) j) := by
            clear * - e e' hL5 T hSc Bd hBd bd_add bd_tend bd_congr hU
            intro r hr j
            have h1 := hU _ _ hSc ((T + 1 : ℕ) : ℝ) (fun n => (r n : ℝ)) (by
              filter_upwards [hr] with n hn
              exact ⟨Rat.cast_nonneg.2 hn.1, (Rat.cast_le.2 hn.2).trans_eq (Rat.cast_natCast _)⟩) j
            refine ⟨h1, ?_⟩
            obtain ⟨K, hK⟩ := hL5 (T + 1)
            have h2 : Bd (fun n => e'.2.2.1 (r n) j) := by
              rw [hBd]
              refine ⟨K, ?_⟩
              filter_upwards [hr] with n hn using (hK (r n) hn.1 hn.2 j).2.1
            have h3 := bd_add _ _ (bd_tend _ _ h1) h2
            exact bd_congr _ _ h3 (Eventually.of_forall fun n => by ring)
          have hσbd : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j, Bd (fun n => σ n (q n) j) := by
            clear * - T Bd hBd bd_add bd_sub bd_tend σ hinv1 hσseq hbdS
            intro q hq j
            obtain ⟨r, r', hr, hr', -, -, hsw⟩ := hσseq q hq j
            have h1 := bd_sub _ _ (hbdS r hr j).2 (bd_tend _ _ hinv1)
            have h2 := bd_add _ _ (hbdS r' hr' j).2 (bd_tend _ _ hinv1)
            rw [hBd] at *
            obtain ⟨K, hK⟩ := h1
            obtain ⟨K', hK'⟩ := h2
            refine ⟨max K K', ?_⟩
            filter_upwards [hK, hK', hsw] with n h1 h2 h3
            rw [abs_le]
            constructor
            · linarith only [(abs_le.mp h1).1, le_max_left K K', h3.1]
            · linarith only [(abs_le.mp h2).2, le_max_right K K', h3.2]
          have hbbd : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j, Bd (fun n => b n (q n) j) := by
            clear * - hP3 T Bd hBd b hev0
            intro q hq j
            rw [hBd]
            refine ⟨T, ?_⟩
            filter_upwards [hev0] with n hn
            have h3 := hP3 n hn.1 (q n) (hq n).1 j
            have h4 : ((q n : ℚ) : ℝ) ≤ T := (Rat.cast_le.2 (hq n).2).trans_eq (Rat.cast_natCast T)
            rw [abs_of_nonneg h3.1]; linarith only [h3.2, h4]
          have hmn : ∀ q : ℕ → ℚ, ∀ j, ∀ᶠ n : ℕ in atTop, (m n (q n) j : ℝ) / n = (Real.sqrt n)⁻¹ * σ n (q n) j + mun n j * b n (q n) j := by
            clear * - mun m b σ hσ
            intro q j
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.2 hn)
            have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
            rw [hσ]
            have : (m n (q n) j : ℝ) / n = (Real.sqrt n)⁻¹ * (m n (q n) j / Real.sqrt n) := by
              rw [← div_eq_inv_mul, div_div, hsq]
            rw [this]
            have hs : (Real.sqrt n)⁻¹ * Real.sqrt n = 1 := inv_mul_cancel₀ hsqpos.ne'
            simp only [div_eq_mul_inv]
            linear_combination (mun n j * b n (q n) j) * hs
          have hmnbd : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j, Bd (fun n => (m n (q n) j : ℝ) / n) := by
            clear * - T Bd bd_add bd_mul bd_tend bd_congr hsinv hmun m hσbd hbbd hmn
            intro q hq j
            exact bd_congr _ _ (bd_add _ _ (bd_mul _ _ (bd_tend _ _ hsinv) (hσbd q hq j))
              (bd_mul _ _ (bd_tend _ _ (hmun j)) (hbbd q hq j))) (hmn q j)
          have hmnev : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j, ∃ T' : ℕ, T ≤ T' ∧ ∀ᶠ n in atTop,
              0 ≤ ((m n (q n) j : ℚ) / n) ∧ ((m n (q n) j : ℚ) / n) ≤ T' := by
            clear * - T hBd m hmnbd
            intro q hq j
            have h := hmnbd q hq j
            rw [hBd] at h
            obtain ⟨K, hK⟩ := h
            obtain ⟨K', hK'⟩ := exists_nat_ge K
            refine ⟨max T K', le_max_left _ _, ?_⟩
            filter_upwards [hK] with n hn
            refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
            have h1 : (m n (q n) j : ℝ) / n ≤ ((max T K' : ℕ) : ℝ) := by
              have h2 : (K':ℝ) ≤ ((max T K' : ℕ) : ℝ) := Nat.cast_le.2 (le_max_right T K')
              linarith only [(abs_le.mp hn).2, hK', h2]
            refine (Rat.cast_le (K := ℝ)).1 ?_
            rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast]
            exact h1
          have hcast : ∀ n (q : ℚ) j, (((m n q j : ℚ) / n : ℚ) : ℝ) = (m n q j : ℝ) / n := by
            intro n q j; push_cast; rfl
          have hRseq : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ k j,
              Tendsto (fun n => (e n).2.2.2.1 (m n (q n) k / n) k j - e'.2.2.2.1 (m n (q n) k / n) k j) atTop (𝓝 0) ∧
              Bd (fun n => (e n).2.2.2.1 (m n (q n) k / n) k j) := by
            clear * - e e' hL5 T Bd hBd bd_add bd_tend bd_congr hUR m hmnev hcast
            intro q hq k j
            obtain ⟨T', hTT', hT'⟩ := hmnev q hq k
            have h1 := hUR T' (fun n => (m n (q n) k : ℝ) / n) (by
              filter_upwards [hT'] with n hn
              rw [← hcast]
              exact ⟨Rat.cast_nonneg.2 hn.1, (Rat.cast_le.2 hn.2).trans_eq (Rat.cast_natCast _)⟩) k j
            refine ⟨h1, ?_⟩
            obtain ⟨K, hK⟩ := hL5 T'
            have h2 : Bd (fun n => e'.2.2.2.1 (m n (q n) k / n) k j) := by
              rw [hBd]
              refine ⟨K, ?_⟩
              filter_upwards [hT'] with n hn
              rw [← hcast]
              exact (hK _ hn.1 hn.2 j).2.2.2 k
            exact bd_congr _ _ (bd_add _ _ (bd_tend _ _ h1) h2) (Eventually.of_forall fun n => by ring)
          have hqIcc : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ᶠ n in atTop, (q n : ℝ) ∈ Set.Icc (0:ℝ) T := by
            clear * - T
            intro q hq
            exact Eventually.of_forall fun n => ⟨Rat.cast_nonneg.2 (hq n).1, (Rat.cast_le.2 (hq n).2).trans_eq (Rat.cast_natCast T)⟩
          have hAseq : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j,
              Tendsto (fun n => (e n).2.1 (q n) j - e'.2.1 (q n) j) atTop (𝓝 0) ∧ Bd (fun n => (e n).2.1 (q n) j) := by
            clear * - e e' hL5 T hAc Bd hBd bd_add bd_tend bd_congr hU hqIcc
            intro q hq j
            have h1 := hU _ _ hAc T _ (hqIcc q hq) j
            refine ⟨h1, ?_⟩
            obtain ⟨K, hK⟩ := hL5 T
            have h2 : Bd (fun n => e'.2.1 (q n) j) := by
              rw [hBd]
              exact ⟨K, Eventually.of_forall fun n => (hK _ (hq n).1 (hq n).2 j).1⟩
            exact bd_congr _ _ (bd_add _ _ (bd_tend _ _ h1) h2) (Eventually.of_forall fun n => by ring)
          have hDseq : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j,
              Tendsto (fun n => (e n).2.2.2.2 (q n) j - e'.2.2.2.2 (q n) j) atTop (𝓝 0) ∧
              Bd (fun n => e'.2.2.2.2 (q n) j) ∧ Bd (fun n => (e n).2.2.2.2 (q n) j) := by
            clear * - e e' hL5 T hDc Bd hBd bd_add bd_tend bd_congr hU hqIcc
            intro q hq j
            have h1 := hU _ _ hDc T _ (hqIcc q hq) j
            obtain ⟨K, hK⟩ := hL5 T
            have h2 : Bd (fun n => e'.2.2.2.2 (q n) j) := by
              rw [hBd]
              exact ⟨K, Eventually.of_forall fun n => (hK _ (hq n).1 (hq n).2 j).2.2.1⟩
            exact ⟨h1, h2, bd_congr _ _ (bd_add _ _ (bd_tend _ _ h1) h2) (Eventually.of_forall fun n => by ring)⟩
          have hz0 : ∀ j, Tendsto (fun n => (e n).1 j) atTop (𝓝 (e'.1 j)) := fun j => tendsto_pi_nhds.mp hZ0c j
          have hxbd : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j, Bd (fun n => x n (q n) j) := by
            clear * - mun P e T Bd bd_add bd_mul bd_const bd_sub bd_sum bd_tend bd_congr hmun hdrift m σ x hxeq hev0 hqbd hσbd hRseq hAseq hDseq hz0
            intro q hq j
            have h1 := bd_add _ _ (bd_tend _ _ (hz0 j)) (hAseq q hq j).2
            have h2 := bd_sum (fun k n => (e n).2.2.2.1 (m n (q n) k / n) k j + P k j * σ n (q n) k)
              (fun k => bd_add _ _ (hRseq q hq k j).2 (bd_mul _ _ (bd_const (P k j)) (hσbd q hq k)))
            have h3 := bd_mul _ _ (bd_tend _ _ (hdrift j)) (hqbd q hq)
            have h4 := bd_mul _ _ (bd_tend _ _ (hmun j)) (hDseq q hq j).2.2
            have h5 := bd_sum (fun k n => mun n k * P k j * (e n).2.2.2.2 (q n) k)
              (fun k => bd_mul _ _ (bd_mul _ _ (bd_tend _ _ (hmun k)) (bd_const (P k j))) (hDseq q hq k).2.2)
            refine bd_congr _ _ (bd_sub _ _ (bd_add _ _ (bd_add _ _ (bd_sub _ _ (bd_add _ _ h1 h2) (hσbd q hq j)) h3) h4) h5) ?_
            filter_upwards [hev0] with n hn
            exact hxeq n hn.1 hn.2.1 (q n) (hq n).1 j
          have hscale : ∀ (zz yy : ℚ → Fin J → ℝ) (a : Fin J → ℝ) (c : ℝ), (∀ j, 0 ≤ a j) → 0 ≤ c →
              (∀ q : ℚ, 0 ≤ q → ∀ j, ∀ i : ℕ, yy q j ≤ 1 / ((i : ℝ) + 1) ∨
                ∃ s : ℚ, 0 ≤ s ∧ s ≤ q ∧ zz s j ≤ 1 / ((i : ℝ) + 1) ∧ yy q j ≤ yy s j + 1 / ((i : ℝ) + 1)) →
              ∀ q, 0 ≤ q → ∀ j, ∀ ε : ℝ, 0 < ε → a j * yy q j ≤ ε ∨ ∃ s, 0 ≤ s ∧ s ≤ q ∧ c * zz s j ≤ ε ∧ a j * yy q j ≤ a j * yy s j + ε := by
            clear * - J
            intro zz yy a c ha hc h q hq j ε hε
            obtain ⟨i, hi⟩ := exists_nat_gt ((a j + c) / ε)
            have hi' : (a j + c) * (1 / ((i:ℝ) + 1)) ≤ ε := by
              rw [div_lt_iff₀ hε] at hi
              rw [mul_one_div, div_le_iff₀ (by linarith only [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])]
              linarith only [hi, hε]
            have hi0 : (0:ℝ) < 1 / ((i:ℝ) + 1) := Nat.one_div_pos_of_nat
            have ha' : a j * (1 / ((i:ℝ) + 1)) ≤ ε := ((le_add_of_nonneg_right (mul_nonneg hc hi0.le)).trans_eq (add_mul _ _ _).symm).trans hi'
            have hc' : c * (1 / ((i:ℝ) + 1)) ≤ ε := ((le_add_of_nonneg_left (mul_nonneg (ha j) hi0.le)).trans_eq (add_mul _ _ _).symm).trans hi'
            rcases h q hq j i with h1 | ⟨s, hs, hsq, h1, h2⟩
            · left; exact (mul_le_mul_of_nonneg_left h1 (ha j)).trans ha'
            · right
              refine ⟨s, hs, hsq, (mul_le_mul_of_nonneg_left h1 hc).trans hc', ?_⟩
              have := mul_le_mul_of_nonneg_left h2 (ha j)
              rw [mul_add] at this; exact this.trans (add_le_add_right ha' _)
          -- fluid limit
          have hfluid0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q : ℚ, 0 ≤ q → q ≤ T → ∀ j, |mun n j * y n q j * (Real.sqrt n)⁻¹| ≤ ε := by
            clear * - mun P C hstab z y hP1 hP2 hP5 T hunif zero_mul_bd hsinv x hx hev0 hxbd hscale hC0
            intro ε hε
            have h1 := hunif (fun n q j => (Real.sqrt n)⁻¹ * x n q j) (fun q hq j => zero_mul_bd _ _ hsinv (hxbd q hq j))
              (ε / (C + 1)) (div_pos hε (by linarith only [hC0]))
            filter_upwards [h1, hev0] with n hn hn0 q hq hqT j
            have hs0 : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
            have h2 := hstab T (ε / (C + 1)) (fun q j => ((Real.sqrt n)⁻¹ * mun n j) * y n q j) (fun _ _ => 0)
              (fun q j => (Real.sqrt n)⁻¹ * z n q j) (fun _ _ => 0) (div_pos hε (by linarith only [hC0])).le
              (fun q hq j => mul_nonneg hs0 (hP1 n hn0.1 q hq j)) (fun _ _ _ => le_rfl)
              (fun q r hq hqr j => ⟨mul_nonneg (mul_nonneg hs0 (hn0.2.2 j).le) (hP2 n hn0.1 q r hq hqr j).1,
                mul_le_mul_of_nonneg_left (hP2 n hn0.1 q r hq hqr j).2 (mul_nonneg hs0 (hn0.2.2 j).le)⟩)
              (fun _ _ _ _ _ => ⟨le_rfl, le_rfl⟩)
              (hscale (z n) (y n) (fun j => (Real.sqrt n)⁻¹ * mun n j) _ (fun j => mul_nonneg hs0 (hn0.2.2 j).le) hs0 (hP5 n hn0.1))
              (fun _ _ _ ε hε => Or.inl hε.le)
              (by
                intro q hq hqT j
                have h3 := hn q hq hqT j
                rw [hx] at h3
                convert h3 using 2
                simp only [mul_zero, Finset.sum_const_zero, sub_zero]
                have : ∑ k, P k j * ((Real.sqrt n)⁻¹ * mun n k * y n q k) = (Real.sqrt n)⁻¹ * ∑ k, P k j * (mun n k * y n q k) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
                rw [this]; ring)
              q hq hqT j
            simp only [sub_zero] at h2
            have h4 : C * (ε / (C + 1)) ≤ ε := by
              have hC1 : 0 < C + 1 := add_pos_of_nonneg_of_pos hC0 one_pos
              exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (div_pos hε hC1).le).trans_eq (mul_div_cancel₀ ε hC1.ne')
            calc |mun n j * y n q j * (Real.sqrt n)⁻¹| = |(Real.sqrt n)⁻¹ * mun n j * y n q j| := by congr 1; ring
              _ ≤ _ := h2.trans h4
          have hseqof : ∀ (f : ℕ → ℚ → Fin J → ℝ), (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q : ℚ, 0 ≤ q → q ≤ T → ∀ j, |f n q j| ≤ ε) →
              ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j, Tendsto (fun n => f n (q n) j) atTop (𝓝 0) := by
            clear * - J T
            intro f hf q hq j
            rw [Metric.tendsto_nhds]
            intro ε hε
            filter_upwards [hf (ε/2) (half_pos hε)] with n hn
            rw [Real.dist_eq, sub_zero]
            linarith only [hn (q n) (hq n).1 (hq n).2 j, half_lt_self hε]
          have hyfl : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j, Tendsto (fun n => y n (q n) j * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
            clear * - mun y T hmuninv hev0 hfluid0 hseqof
            intro q hq j
            have h1 := (hseqof (fun n q j => mun n j * y n q j * (Real.sqrt n)⁻¹) hfluid0 q hq j).mul (hmuninv j)
            rw [zero_mul] at h1
            refine h1.congr' ?_
            filter_upwards [hev0] with n hn
            have hmu1 : mun n j * (mun n j)⁻¹ = 1 := mul_inv_cancel₀ (hn.2.2 j).ne'
            linear_combination (y n (q n) j * (Real.sqrt n)⁻¹) * hmu1
          have hbseq : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j, Tendsto (fun n => b n (q n) j - nu j * q n) atTop (𝓝 0) := by
            clear * - nun nu T zero_mul_bd hsinv hnun b hb hqbd hDseq hyfl
            intro q hq j
            have h1 : Tendsto (fun n => nun n j - nu j) atTop (𝓝 0) := by
              have := (hnun j).sub_const (nu j); rwa [sub_self] at this
            have h2 := ((zero_mul_bd _ _ h1 (hqbd q hq)).sub (zero_mul_bd _ _ hsinv (hDseq q hq j).2.2)).sub (hyfl q hq j)
            simp only [sub_zero] at h2
            refine h2.congr fun n => ?_
            rw [hb]
            simp only [div_eq_mul_inv]
            ring
          have hσlim : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j, Tendsto (fun n => σ n (q n) j - e'.2.2.1 (nu j * q n) j) atTop (𝓝 0) := by
            clear * - nu e e' hL4S T b σ hinv1 hσseq hbdS hbseq
            intro q hq j
            obtain ⟨r, r', hr, hr', hrb, hr'b, hsw⟩ := hσseq q hq j
            have key : ∀ r : ℕ → ℚ, (∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ ((T + 1 : ℕ) : ℚ)) →
                Tendsto (fun n => (r n : ℝ) - b n (q n) j) atTop (𝓝 0) →
                Tendsto (fun n => (e n).2.2.1 (r n) j - e'.2.2.1 (nu j * q n) j) atTop (𝓝 0) := by
              intro r hr hrb
              have h1 : Tendsto (fun n => (r n : ℝ) - nu j * q n) atTop (𝓝 0) := by
                have := hrb.add (hbseq q hq j)
                simp only [add_zero] at this
                exact this.congr fun n => by ring
              have h2 : Tendsto (fun n => e'.2.2.1 (r n) j - e'.2.2.1 (nu j * q n) j) atTop (𝓝 0) := by
                rw [Metric.tendsto_nhds]
                intro ε hε
                obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
                obtain ⟨i', hi'⟩ := hL4S (T + 1) i
                have h3 := h1.abs
                rw [abs_zero] at h3
                have hi'0 : (0:ℝ) < 1 / ((i':ℝ) + 1) := Nat.one_div_pos_of_nat
                filter_upwards [h3.eventually (gt_mem_nhds hi'0), hr] with n hn hrn
                rw [Real.dist_eq, sub_zero]
                have hqT : q n ≤ ((T + 1 : ℕ) : ℚ) := (hq n).2.trans (Nat.cast_le.2 (Nat.le_succ T))
                exact (hi' (q n) (r n) (hq n).1 hqT hrn.1 hrn.2 j hn.le).trans_lt hi
              have := (hbdS r hr j).1.add h2
              simp only [add_zero] at this
              exact this.congr fun n => by ring
            have hlo := (key r hr hrb).sub hinv1
            have hhi := (key r' hr' hr'b).add hinv1
            simp only [sub_zero, add_zero] at hlo hhi
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
            · filter_upwards [hsw] with n hn; linarith only [hn.1]
            · filter_upwards [hsw] with n hn; linarith only [hn.2]
          have hRlim : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ k j, Tendsto (fun n => (e n).2.2.2.1 (m n (q n) k / n) k j - e'.2.2.2.1 (mu k * nu k * q n) k j) atTop (𝓝 0) := by
            clear * - mun mu nu e e' hL4R T zero_mul_bd hsinv hmun m hσbd hbbd hmn hmnev hcast hRseq hbseq
            intro q hq k j
            obtain ⟨T', hTT', hT'⟩ := hmnev q hq k
            have h1 : Tendsto (fun n => (m n (q n) k : ℝ) / n - mu k * nu k * q n) atTop (𝓝 0) := by
              have hmu' : Tendsto (fun n => mun n k - mu k) atTop (𝓝 0) := by
                have := (hmun k).sub_const (mu k); rwa [sub_self] at this
              have h2 := ((zero_mul_bd _ _ hsinv (hσbd q hq k)).add (zero_mul_bd _ _ hmu' (hbbd q hq k))).add
                ((hbseq q hq k).const_mul (mu k))
              simp only [add_zero, mul_zero] at h2
              refine h2.congr' ?_
              filter_upwards [hmn q k] with n hn
              rw [hn]; ring
            have h2 : Tendsto (fun n => e'.2.2.2.1 (m n (q n) k / n) k j - e'.2.2.2.1 (mu k * nu k * q n) k j) atTop (𝓝 0) := by
              rw [Metric.tendsto_nhds]
              intro ε hε
              obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
              obtain ⟨i', hi'⟩ := hL4R T' i
              have h3 := h1.abs
              rw [abs_zero] at h3
              have hi'0 : (0:ℝ) < 1 / ((i':ℝ) + 1) := Nat.one_div_pos_of_nat
              filter_upwards [h3.eventually (gt_mem_nhds hi'0), hT'] with n hn hrn
              rw [Real.dist_eq, sub_zero]
              have hqT : q n ≤ (T' : ℚ) := (hq n).2.trans (by exact_mod_cast hTT')
              rw [← hcast] at hn ⊢
              exact (hi' (q n) _ (hq n).1 hqT hrn.1 hrn.2 k j hn.le).trans_lt hi
            have := (hRseq q hq k j).1.add h2
            simp only [add_zero] at this
            exact this.congr fun n => by ring
          have hxlim : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j,
              Tendsto (fun n => x n (q n) j - (z' (q n) j - (mu j * y' (q n) j - ∑ k, P k j * (mu k * y' (q n) k)))) atTop (𝓝 0) := by
            clear * - lamn mun nun mu nu clam cmu cnu P e e' z' y' hLeq T zero_mul_bd hmun hdrift m σ x hxeq hev0 hqbd hAseq hDseq hz0 hσlim hRlim
            intro q hq j
            have hz0' : Tendsto (fun n => (e n).1 j - e'.1 j) atTop (𝓝 0) := by
              have := (hz0 j).sub_const (e'.1 j); rwa [sub_self] at this
            have hdr' : Tendsto (fun n : ℕ => Real.sqrt n * (lamn n j + ∑ k, P k j * (mun n k * nun n k) - mun n j * nun n j)
                - (clam j - (mu j * cnu j + nu j * cmu j) + ∑ k, P k j * (mu k * cnu k + nu k * cmu k))) atTop (𝓝 0) := by
              have := (hdrift j).sub_const ((clam j - (mu j * cnu j + nu j * cmu j) + ∑ k, P k j * (mu k * cnu k + nu k * cmu k)))
              rwa [sub_self] at this
            have hmuD : ∀ k, Tendsto (fun n => mun n k * (e n).2.2.2.2 (q n) k - mu k * e'.2.2.2.2 (q n) k) atTop (𝓝 0) := by
              intro k
              have hmu' : Tendsto (fun n => mun n k - mu k) atTop (𝓝 0) := by
                have := (hmun k).sub_const (mu k); rwa [sub_self] at this
              have h2 := (zero_mul_bd _ _ hmu' (hDseq q hq k).2.2).add ((hDseq q hq k).1.const_mul (mu k))
              simp only [add_zero, mul_zero] at h2
              exact h2.congr fun n => by ring
            have hs1 : Tendsto (fun n => ∑ k, (((e n).2.2.2.1 (m n (q n) k / n) k j - e'.2.2.2.1 (mu k * nu k * q n) k j)
                + P k j * (σ n (q n) k - e'.2.2.1 (nu k * q n) k))) atTop (𝓝 0) := by
              have := tendsto_finsetSum Finset.univ (fun k (_ : k ∈ Finset.univ) => (hRlim q hq k j).add ((hσlim q hq k).const_mul (P k j)))
              simp only [add_zero, mul_zero, Finset.sum_const_zero] at this; exact this
            have hs2 : Tendsto (fun n => ∑ k, P k j * (mun n k * (e n).2.2.2.2 (q n) k - mu k * e'.2.2.2.2 (q n) k)) atTop (𝓝 0) := by
              have := tendsto_finsetSum Finset.univ (fun k (_ : k ∈ Finset.univ) => (hmuD k).const_mul (P k j))
              simp only [add_zero, mul_zero, Finset.sum_const_zero] at this; exact this
            have h := ((((hz0'.add (hAseq q hq j).1).add hs1).sub (hσlim q hq j)).add (zero_mul_bd _ _ hdr' (hqbd q hq))).add (hmuD j) |>.sub hs2
            simp only [add_zero, sub_zero] at h
            refine h.congr' ?_
            filter_upwards [hev0] with n hn
            rw [hxeq n hn.1 hn.2.1 (q n) (hq n).1 j, hLeq (q n) (hq n).1 j]
            have e1 : ∑ k, (((e n).2.2.2.1 (m n (q n) k / n) k j - e'.2.2.2.1 (mu k * nu k * q n) k j)
                + P k j * (σ n (q n) k - e'.2.2.1 (nu k * q n) k)) =
                ∑ k, ((e n).2.2.2.1 (m n (q n) k / n) k j + P k j * σ n (q n) k)
                - ∑ k, (e'.2.2.2.1 (mu k * nu k * q n) k j + P k j * e'.2.2.1 (nu k * q n) k) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
            have e2 : ∑ k, P k j * (mun n k * (e n).2.2.2.2 (q n) k - mu k * e'.2.2.2.2 (q n) k) =
                ∑ k, mun n k * P k j * (e n).2.2.2.2 (q n) k - ∑ k, mu k * P k j * e'.2.2.2.2 (q n) k := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
            rw [e1, e2]
            ring
          have hulim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q : ℚ, 0 ≤ q → q ≤ T → ∀ j, |mun n j * y n q j - mu j * y' q j| ≤ ε := by
            clear * - mun mu P C hstab z y z' y' hP1 hP2 hP5 hL1 hL2 hL3 T hmu0 hunif x hx hev0 hscale hxlim hC0
            intro ε hε
            have h1 := hunif (fun n q j => x n q j - (z' q j - (mu j * y' q j - ∑ k, P k j * (mu k * y' q k)))) hxlim (ε / (C + 1)) (div_pos hε (by linarith only [hC0]))
            filter_upwards [h1, hev0] with n hn hn0 q hq hqT j
            have h2 := hstab T (ε / (C + 1)) (fun q j => mun n j * y n q j) (fun q j => mu j * y' q j)
              (fun q j => 1 * z n q j) (fun q j => 1 * z' q j) (div_pos hε (by linarith only [hC0])).le
              (fun q hq j => mul_nonneg zero_le_one (hP1 n hn0.1 q hq j)) (fun q hq j => mul_nonneg zero_le_one (hL1 q hq j))
              (fun q r hq hqr j => ⟨mul_nonneg (hn0.2.2 j).le (hP2 n hn0.1 q r hq hqr j).1,
                mul_le_mul_of_nonneg_left (hP2 n hn0.1 q r hq hqr j).2 (hn0.2.2 j).le⟩)
              (fun q r hq hqr j => ⟨mul_nonneg (hmu0 j).le (hL2 q r hq hqr j).1,
                mul_le_mul_of_nonneg_left (hL2 q r hq hqr j).2 (hmu0 j).le⟩)
              (hscale (z n) (y n) (mun n) 1 (fun j => (hn0.2.2 j).le) zero_le_one (hP5 n hn0.1))
              (hscale z' y' mu 1 (fun j => (hmu0 j).le) zero_le_one hL3)
              (by
                intro q hq hqT j
                have h3 := hn q hq hqT j
                rw [hx] at h3
                simp only [one_mul]
                exact h3)
              q hq hqT j
            have h4 : C * (ε / (C + 1)) ≤ ε := by
              have hC1 : 0 < C + 1 := add_pos_of_nonneg_of_pos hC0 one_pos
              exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (div_pos hε hC1).le).trans_eq (mul_div_cancel₀ ε hC1.ne')
            exact h2.trans h4
          have hus := hseqof (fun n q j => mun n j * y n q j - mu j * y' q j) hulim
          have hzs : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j, Tendsto (fun n => z n (q n) j - z' (q n) j) atTop (𝓝 0) := by
            clear * - mun mu P z y z' y' T hx hxlim hus
            intro q hq j
            have hs : Tendsto (fun n => ∑ k, P k j * (mun n k * y n (q n) k - mu k * y' (q n) k)) atTop (𝓝 0) := by
              have := tendsto_finsetSum Finset.univ (fun k (_ : k ∈ Finset.univ) => (hus q hq k).const_mul (P k j))
              simp only [add_zero, mul_zero, Finset.sum_const_zero] at this; exact this
            have h := ((hxlim q hq j).add (hus q hq j)).sub hs
            simp only [add_zero, sub_zero] at h
            refine h.congr fun n => ?_
            simp only [hx, mul_sub, Finset.sum_sub_distrib]
            ring
          have hys : ∀ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ q n ≤ T) → ∀ j, Tendsto (fun n => y n (q n) j - y' (q n) j) atTop (𝓝 0) := by
            clear * - mun mu y y' hL2 T Bd hBd zero_mul_bd hmun hmuninv hev0 hus
            intro q hq j
            have hmu' : Tendsto (fun n => mu j - mun n j) atTop (𝓝 0) := by
              have := (hmun j).const_sub (mu j); rwa [sub_self] at this
            have hy'bd : Bd (fun n => y' (q n) j) := by
              rw [hBd]
              refine ⟨y' T j, Eventually.of_forall fun n => ?_⟩
              have := hL2 (q n) T (hq n).1 (hq n).2 j
              rw [abs_of_nonneg this.1]; exact this.2
            have h := ((hus q hq j).add (zero_mul_bd _ _ hmu' hy'bd)).mul (hmuninv j)
            simp only [add_zero, zero_mul] at h
            refine h.congr' ?_
            filter_upwards [hev0] with n hn
            have hmu1 : mun n j * (mun n j)⁻¹ = 1 := mul_inv_cancel₀ (hn.2.2 j).ne'
            linear_combination (y n (q n) j - y' (q n) j) * hmu1
          intro ε hε
          filter_upwards [hunif (fun n q j => z n q j - z' q j) hzs ε hε, hunif (fun n q j => y n q j - y' q j) hys ε hε] with n h1 h2 q hq hqT j
          exact ⟨h1 q hq hqT j, h2 q hq hqT j⟩
        have aux_lim : ∀ {J : ℕ} (L : LimitData5 J) (mu nu clam cmu cnu : Fin J → ℝ) (P : Matrix (Fin J) (Fin J) ℝ)
            (Zh Yh : ℝ → Fin J → ℝ) (_ : ∀ j, 0 < mu j) (_ : ∀ j, 0 ≤ nu j ∧ nu j ≤ 1)
            (_ : LimitRegular5 L)
            (_ : IsReflection P.transpose (XHat5 L mu nu clam cmu cnu P) (fun t => mu * Yh t) Zh),
            (∀ t, 0 ≤ t → ∀ j, ContinuousWithinAt (fun s => Zh s j) (Set.Ici t) t ∧
              ContinuousWithinAt (fun s => Yh s j) (Set.Ici t) t ∧ ContinuousWithinAt (fun s => L.D s j) (Set.Ici t) t) ∧
            (∀ q : ℚ, 0 ≤ q → ∀ j, 0 ≤ Zh q j) ∧
            (∀ q r : ℚ, 0 ≤ q → q ≤ r → ∀ j, 0 ≤ Yh q j ∧ Yh q j ≤ Yh r j) ∧
            (∀ q : ℚ, 0 ≤ q → ∀ j, ∀ i : ℕ, Yh q j ≤ 1 / ((i : ℝ) + 1) ∨
              ∃ s : ℚ, 0 ≤ s ∧ s ≤ q ∧ Zh s j ≤ 1 / ((i : ℝ) + 1) ∧ Yh q j ≤ Yh s j + 1 / ((i : ℝ) + 1)) ∧
            (∀ q : ℚ, 0 ≤ q → ∀ j, Zh q j = L.toPrim5.1 j + L.toPrim5.2.1 q j
              + ∑ k, (L.toPrim5.2.2.2.1 (mu k * nu k * q) k j + P k j * L.toPrim5.2.2.1 (nu k * q) k) - L.toPrim5.2.2.1 (nu j * q) j
              + (clam j - (mu j * cnu j + nu j * cmu j) + ∑ k, P k j * (mu k * cnu k + nu k * cmu k)) * q
              + mu j * L.toPrim5.2.2.2.2 q j - ∑ k, mu k * P k j * L.toPrim5.2.2.2.2 q k
              + (mu j * Yh q j - ∑ k, P k j * (mu k * Yh q k))) ∧
            (∀ T i : ℕ, ∃ i' : ℕ, ∀ q r : ℚ, 0 ≤ q → q ≤ T → 0 ≤ r → r ≤ T → ∀ k,
              |(r : ℝ) - nu k * q| ≤ 1 / ((i' : ℝ) + 1) → |L.toPrim5.2.2.1 r k - L.toPrim5.2.2.1 (nu k * q) k| ≤ 1 / ((i : ℝ) + 1)) ∧
            (∀ T i : ℕ, ∃ i' : ℕ, ∀ q r : ℚ, 0 ≤ q → q ≤ T → 0 ≤ r → r ≤ T → ∀ k j,
              |(r : ℝ) - mu k * nu k * q| ≤ 1 / ((i' : ℝ) + 1) →
                |L.toPrim5.2.2.2.1 r k j - L.toPrim5.2.2.2.1 (mu k * nu k * q) k j| ≤ 1 / ((i : ℝ) + 1)) ∧
            (∀ T : ℕ, ∃ K : ℕ, ∀ q : ℚ, 0 ≤ q → q ≤ T → ∀ j, |L.toPrim5.2.1 q j| ≤ K ∧ |L.toPrim5.2.2.1 q j| ≤ K ∧
              |L.toPrim5.2.2.2.2 q j| ≤ K ∧ ∀ k, |L.toPrim5.2.2.2.1 q k j| ≤ K) ∧
            (∀ T : ℕ, ∃ K : ℕ, ∀ q : ℚ, 0 ≤ q → q ≤ T → ∀ j, |Zh q j| ≤ K ∧ |Yh q j| ≤ K) := by
          clear * -
          intro J L mu nu clam cmu cnu P Zh Yh hmu0 hnu01 hreg hrefl
          obtain ⟨hA, hS, hR, hD⟩ := hreg
          obtain ⟨hzx, hF⟩ := hrefl
          choose F hFe hFm using hF
          have hA' : ∀ j, ContinuousOn (fun t => L.A t j) (Set.Ici 0) := fun j => continuousOn_pi.mp hA j
          have hS' : ∀ j, ContinuousOn (fun t => L.S t j) (Set.Ici 0) := fun j => continuousOn_pi.mp hS j
          have hD' : ∀ j, ContinuousOn (fun t => L.D t j) (Set.Ici 0) := fun j => continuousOn_pi.mp hD j
          have hR' : ∀ k j, ContinuousOn (fun t => L.R t k j) (Set.Ici 0) := fun k j =>
            continuousOn_pi.mp (continuousOn_pi.mp hR k) j
          have hscl : ∀ (f : ℝ → ℝ) (c : ℝ), 0 ≤ c → ContinuousOn f (Set.Ici 0) → ContinuousOn (fun t => f (c * t)) (Set.Ici 0) := by
            intro f c hc hf
            exact hf.comp (continuous_const.mul continuous_id).continuousOn (fun t ht => mul_nonneg hc ht)
          have hXc : ∀ j, ContinuousOn (fun t => XHat5 L mu nu clam cmu cnu P t j) (Set.Ici 0) := by
            intro j
            simp only [XHat5, xiHat5, etaHat5, Pi.add_apply]
            refine ContinuousOn.add (ContinuousOn.add continuousOn_const ?_) ?_
            · refine ContinuousOn.sub (ContinuousOn.add (hA' j) ?_) (hscl (fun t => L.S t j) _ (hnu01 j).1 (hS' j))
              refine continuousOn_finsetSum _ fun k _ => ContinuousOn.add ?_ ?_
              · exact hscl (fun t => L.R t k j) _ (mul_nonneg (hmu0 k).le (hnu01 k).1) (hR' k j)
              · exact continuousOn_const.mul (hscl (fun t => L.S t k) _ (hnu01 k).1 (hS' k))
            · refine ContinuousOn.sub (ContinuousOn.add (by fun_prop) (continuousOn_const.mul (hD' j))) ?_
              exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hD' k)
          have hmv : ∀ t j, ((1 - P.transpose) *ᵥ (mu * Yh t)) j = mu j * Yh t j - ∑ k, P k j * (mu k * Yh t k) := by
            intro t j
            rw [Matrix.sub_mulVec, Matrix.one_mulVec]
            rfl
          have hz : ∀ t, 0 ≤ t → ∀ j, Zh t j = XHat5 L mu nu clam cmu cnu P t j + (mu j * Yh t j - ∑ k, P k j * (mu k * Yh t k)) := by
            intro t ht j
            rw [(hzx t ht).1, Pi.add_apply, hmv]
          have hz0 : ∀ t, 0 ≤ t → ∀ j, 0 ≤ Zh t j := fun t ht j => (hzx t ht).2 j
          have hFY : ∀ t, 0 ≤ t → ∀ j, F j t = mu j * Yh t j := by
            intro t ht j
            rw [hFe, if_neg (not_lt.mpr ht)]; rfl
          have hFneg : ∀ t, t < 0 → ∀ j, F j t = 0 := by
            intro t ht j
            rw [hFe, if_pos ht]
          have hYF : ∀ t, 0 ≤ t → ∀ j, Yh t j = (mu j)⁻¹ * F j t := by
            intro t ht j
            rw [hFY t ht j, ← mul_assoc, inv_mul_cancel₀ (hmu0 j).ne', one_mul]
          have hYrc : ∀ t, 0 ≤ t → ∀ j, ContinuousWithinAt (fun s => Yh s j) (Set.Ici t) t := by
            intro t ht j
            have h1 : ContinuousWithinAt (fun s => (mu j)⁻¹ * F j s) (Set.Ici t) t :=
              continuousWithinAt_const.mul ((F j).right_continuous t)
            exact h1.congr (fun s hs => hYF s (ht.trans hs) j) (hYF t ht j)
          have hZrc : ∀ t, 0 ≤ t → ∀ j, ContinuousWithinAt (fun s => Zh s j) (Set.Ici t) t := by
            intro t ht j
            have h1 : ContinuousWithinAt (fun s => XHat5 L mu nu clam cmu cnu P s j + (mu j * Yh s j - ∑ k, P k j * (mu k * Yh s k))) (Set.Ici t) t := by
              refine ContinuousWithinAt.add (((hXc j) t ht).mono (Set.Ici_subset_Ici.mpr ht)) (ContinuousWithinAt.sub ?_ ?_)
              · exact continuousWithinAt_const.mul (hYrc t ht j)
              · exact tendsto_finsetSum _ fun k _ => (continuousWithinAt_const.mul (continuousWithinAt_const.mul (hYrc t ht k)))
            exact h1.congr (fun s hs => hz s (ht.trans hs) j) (hz t ht j)
          have hFlim0 : ∀ j, Function.leftLim (F j) 0 = 0 := by
            intro j
            apply leftLim_eq_of_tendsto
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with s hs
            exact (hFneg s hs j).symm
          have hcompl : ∀ j t, 0 ≤ t → ∀ ε, 0 < ε → F j t ≤ ε ∨ ∃ s, 0 ≤ s ∧ s ≤ t ∧ Zh s j ≤ 0 ∧ F j t ≤ F j s + ε := by
            intro j t ht ε hε
            by_cases hne : ∃ s ∈ Set.Icc 0 t, Zh s j ≤ 0
            · right
              set Zs := {s | s ∈ Set.Icc 0 t ∧ Zh s j ≤ 0} with hZs
              have hbdd : BddAbove Zs := ⟨t, fun s hs => hs.1.2⟩
              have hZne : Zs.Nonempty := by obtain ⟨s, hs, h⟩ := hne; exact ⟨s, hs, h⟩
              set τ := sSup Zs
              have hτt : τ ≤ t := csSup_le hZne (fun s hs => hs.1.2)
              have hτ0 : 0 ≤ τ := by
                obtain ⟨s, hs⟩ := hZne; exact hs.1.1.trans (le_csSup hbdd hs)
              have hflat : F j t ≤ F j τ := by
                have h1 : (F j).measure (Set.Ioc τ t) = 0 := by
                  refine measure_mono_null ?_ (hFm j)
                  intro s hs
                  have hs0 : 0 ≤ s := hτ0.trans hs.1.le
                  refine ⟨hs0, ?_⟩
                  by_contra hc
                  have : s ≤ τ := le_csSup hbdd ⟨⟨hs0, hs.2⟩, not_lt.mp hc⟩
                  exact absurd hs.1 (not_lt.mpr this)
                rw [StieltjesFunction.measure_Ioc, ENNReal.ofReal_eq_zero] at h1
                exact sub_nonpos.mp h1
              by_cases hzτ : Zh τ j ≤ 0
              · exact ⟨τ, hτ0, hτt, hzτ, hflat.trans (le_add_of_nonneg_right hε.le)⟩
              · push Not at hzτ
                have h1 : (F j).measure {τ} = 0 := by
                  refine measure_mono_null ?_ (hFm j)
                  intro s hs
                  rw [Set.mem_singleton_iff] at hs
                  subst hs
                  exact ⟨hτ0, hzτ⟩
                rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h1
                have h2 := (F j).mono.tendsto_leftLim τ
                have h3 := h2.eventually (lt_mem_nhds (sub_lt_self _ hε))
                rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h3
                obtain ⟨η, hη, h3⟩ := h3
                obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup hZne (sub_lt_self _ hη)
                have hsτ : s ≤ τ := le_csSup hbdd hs
                have hsτ' : s < τ := lt_of_le_of_ne hsτ (by rintro rfl; exact absurd hs.2 (not_le.mpr hzτ))
                have h4 := h3 (y := s) (by rw [Real.dist_eq]; exact abs_sub_lt_iff.mpr ⟨(sub_neg.mpr hsτ').trans hη, sub_lt_comm.mp hlt⟩) hsτ'
                exact ⟨s, hs.1.1, hs.1.2, hs.2, by linarith only [hflat, h1, h4]⟩
            · left
              push Not at hne
              have h1 : (F j).measure (Set.Icc 0 t) = 0 := by
                refine measure_mono_null ?_ (hFm j)
                intro s hs
                exact ⟨hs.1, hne s hs⟩
              rw [StieltjesFunction.measure_Icc, ENNReal.ofReal_eq_zero, hFlim0] at h1
              rw [sub_zero] at h1; exact h1.trans hε.le
          have hYmono : ∀ q r : ℝ, 0 ≤ q → q ≤ r → ∀ j, 0 ≤ Yh q j ∧ Yh q j ≤ Yh r j := by
            intro q r hq' hqr' j
            have hinv : 0 ≤ (mu j)⁻¹ := inv_nonneg.mpr (hmu0 j).le
            rw [hYF _ hq', hYF _ (hq'.trans hqr')]
            refine ⟨mul_nonneg hinv ?_, mul_le_mul_of_nonneg_left ((F j).mono hqr') hinv⟩
            have := (F j).mono ((neg_nonpos.mpr zero_le_one).trans hq')
            rw [hFneg (-1) (by norm_num)] at this
            exact this
          refine ⟨fun t ht j => ⟨hZrc t ht j, hYrc t ht j, ((hD' j) t ht).mono (Set.Ici_subset_Ici.mpr ht)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro q hq j; exact hz0 _ (Rat.cast_nonneg.mpr hq) j
          · intro q r hq hqr j
            exact hYmono q r (Rat.cast_nonneg.mpr hq) (Rat.cast_le.mpr hqr) j
          · intro q hq j i
            have hq' : (0:ℝ) ≤ q := Rat.cast_nonneg.mpr hq
            have hi : (0:ℝ) < 1 / ((i:ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos i)
            have hmj := hmu0 j
            rcases hcompl j q hq' (mu j * (1 / ((i:ℝ) + 1))) (mul_pos hmj hi) with h | ⟨s, hs0, hsq, hzs, hFs⟩
            · left
              rw [hFY _ hq'] at h
              exact le_of_mul_le_mul_left h hmj
            · right
              obtain ⟨r, hr0, hrq, hsr, hZr⟩ : ∃ r : ℚ, 0 ≤ r ∧ r ≤ q ∧ s ≤ r ∧ Zh r j ≤ 1 / ((i:ℝ) + 1) := by
                rcases hsq.eq_or_lt with h | h
                · exact ⟨q, hq, le_rfl, h.le, by rw [← h]; exact hzs.trans hi.le⟩
                · have h1 := (hZrc s hs0 j).eventually (gt_mem_nhds (lt_of_le_of_lt hzs hi))
                  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
                  obtain ⟨η, hη, h1⟩ := h1
                  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show s < min (q:ℝ) (s + η) by
                    rw [lt_min_iff]; exact ⟨h, lt_add_of_pos_right _ hη⟩)
                  rw [lt_min_iff] at hr2
                  have hr0 : (0:ℝ) ≤ r := hs0.trans hr1.le
                  refine ⟨r, Rat.cast_nonneg.mp hr0, Rat.cast_le.mp hr2.1.le, hr1.le, ?_⟩
                  refine (h1 (y := (r:ℝ)) ?_ ?_).le
                  · rw [Real.dist_eq]; exact abs_sub_lt_iff.mpr ⟨sub_lt_iff_lt_add'.mpr hr2.2, (sub_neg.mpr hr1).trans hη⟩
                  · exact hr1.le
              refine ⟨r, hr0, hrq, hZr, ?_⟩
              have h1 := (F j).mono hsr
              rw [hFY _ (hs0.trans hsr)] at h1
              rw [hFY _ hq'] at hFs
              have h2 : mu j * Yh q j ≤ mu j * (Yh r j + 1 / ((i:ℝ) + 1)) := by rw [mul_add]; exact hFs.trans (add_le_add h1 le_rfl)
              exact le_of_mul_le_mul_left h2 hmj
          · intro q hq j
            have hq' : (0:ℝ) ≤ q := Rat.cast_nonneg.mpr hq
            rw [hz _ hq' j]
            have h1 : ∀ k, ¬ (nu k * (q:ℝ) < 0) := fun k => not_lt.mpr (mul_nonneg (hnu01 k).1 hq')
            have h2 : ∀ k, ¬ (mu k * nu k * (q:ℝ) < 0) := fun k => not_lt.mpr (mul_nonneg (mul_nonneg (hmu0 k).le (hnu01 k).1) hq')
            simp only [LimitData5.toPrim5, not_lt.mpr hq', h1, h2, if_false, XHat5, xiHat5, etaHat5, Pi.add_apply]
            ring
          · intro T i
            have hc := (isCompact_Icc (a := (0:ℝ)) (b := T)).uniformContinuousOn_of_continuous (hS.mono Set.Icc_subset_Ici_self)
            rw [Metric.uniformContinuousOn_iff] at hc
            obtain ⟨δ, hδ, hc⟩ := hc (1 / ((i:ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos i))
            obtain ⟨i', hi'⟩ := exists_nat_one_div_lt hδ
            refine ⟨i', fun q r hq hqT hr hrT k hk => ?_⟩
            have hq' : (0:ℝ) ≤ q := Rat.cast_nonneg.mpr hq
            have hr' : (0:ℝ) ≤ r := Rat.cast_nonneg.mpr hr
            have hqT' : (q:ℝ) ≤ T := (Rat.cast_le.mpr hqT).trans_eq (Rat.cast_natCast T)
            have hrT' : (r:ℝ) ≤ T := (Rat.cast_le.mpr hrT).trans_eq (Rat.cast_natCast T)
            have h0 : 0 ≤ nu k * (q:ℝ) := mul_nonneg (hnu01 k).1 hq'
            have h1 := hc r ⟨hr', hrT'⟩ (nu k * q) ⟨h0, (mul_le_of_le_one_left hq' (hnu01 k).2).trans hqT'⟩ (by rw [Real.dist_eq]; exact hk.trans_lt hi')
            simp only [LimitData5.toPrim5, not_lt.mpr hr', not_lt.mpr h0, if_false]
            rw [dist_eq_norm] at h1
            exact (norm_le_pi_norm (L.S r - L.S (nu k * q)) k).trans h1.le
          · intro T i
            have hc := (isCompact_Icc (a := (0:ℝ)) (b := (1 + ∑ k, mu k) * T)).uniformContinuousOn_of_continuous (hR.mono Set.Icc_subset_Ici_self)
            rw [Metric.uniformContinuousOn_iff] at hc
            obtain ⟨δ, hδ, hc⟩ := hc (1 / ((i:ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos i))
            obtain ⟨i', hi'⟩ := exists_nat_one_div_lt hδ
            refine ⟨i', fun q r hq hqT hr hrT k j hk => ?_⟩
            have hq' : (0:ℝ) ≤ q := Rat.cast_nonneg.mpr hq
            have hr' : (0:ℝ) ≤ r := Rat.cast_nonneg.mpr hr
            have hqT' : (q:ℝ) ≤ T := (Rat.cast_le.mpr hqT).trans_eq (Rat.cast_natCast T)
            have hrT' : (r:ℝ) ≤ T := (Rat.cast_le.mpr hrT).trans_eq (Rat.cast_natCast T)
            have hmk : mu k ≤ ∑ k, mu k := Finset.single_le_sum (fun l _ => (hmu0 l).le) (Finset.mem_univ k)
            have hmk0 := hmu0 k
            have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
            have h0 : 0 ≤ mu k * nu k * (q:ℝ) := mul_nonneg (mul_nonneg hmk0.le (hnu01 k).1) hq'
            have h1le : (1:ℝ) ≤ 1 + ∑ k, mu k := le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => (hmu0 l).le)
            have hb : mu k * nu k * (q:ℝ) ≤ (1 + ∑ k, mu k) * T :=
              mul_le_mul (((mul_le_of_le_one_right hmk0.le (hnu01 k).2).trans hmk).trans
                (le_add_of_nonneg_left zero_le_one)) hqT' hq' (zero_le_one.trans h1le)
            have h1 := hc r ⟨hr', hrT'.trans (le_mul_of_one_le_left hT0 h1le)⟩ (mu k * nu k * q) ⟨h0, hb⟩ (by rw [Real.dist_eq]; exact hk.trans_lt hi')
            simp only [LimitData5.toPrim5, not_lt.mpr hr', not_lt.mpr h0, if_false]
            rw [dist_eq_norm] at h1
            exact ((norm_le_pi_norm ((L.R r - L.R (mu k * nu k * q)) k) j).trans
              (norm_le_pi_norm (L.R r - L.R (mu k * nu k * q)) k)).trans h1.le
          · intro T
            obtain ⟨K1, hK1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn (hA.mono Set.Icc_subset_Ici_self)
            obtain ⟨K2, hK2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn (hS.mono Set.Icc_subset_Ici_self)
            obtain ⟨K3, hK3⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn (hD.mono Set.Icc_subset_Ici_self)
            obtain ⟨K4, hK4⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn (hR.mono Set.Icc_subset_Ici_self)
            obtain ⟨K, hK⟩ := exists_nat_ge (max (max K1 K2) (max K3 K4))
            refine ⟨K, fun q hq hqT j => ?_⟩
            have hq' : (0:ℝ) ≤ q := Rat.cast_nonneg.mpr hq
            have hqT' : (q:ℝ) ≤ T := (Rat.cast_le.mpr hqT).trans_eq (Rat.cast_natCast T)
            have hmem : (q:ℝ) ∈ Set.Icc (0:ℝ) T := ⟨hq', hqT'⟩
            simp only [max_le_iff] at hK
            simp only [LimitData5.toPrim5, not_lt.mpr hq', if_false]
            refine ⟨((norm_le_pi_norm (L.A q) j).trans (hK1 q hmem)).trans hK.1.1,
              ((norm_le_pi_norm (L.S q) j).trans (hK2 q hmem)).trans hK.1.2,
              ((norm_le_pi_norm (L.D q) j).trans (hK3 q hmem)).trans hK.2.1, fun k =>
              (((norm_le_pi_norm (L.R q k) j).trans (norm_le_pi_norm (L.R q) k)).trans (hK4 q hmem)).trans hK.2.2⟩
          · intro T
            have h1 : ∀ j, ∃ K, ∀ t ∈ Set.Icc (0:ℝ) T, ‖XHat5 L mu nu clam cmu cnu P t j‖ ≤ K := fun j =>
              (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn ((hXc j).mono Set.Icc_subset_Ici_self)
            choose K1 hK1 using h1
            have h2 : ∀ j, ∃ K2 : ℝ, ∀ q : ℚ, 0 ≤ q → q ≤ T → |Zh q j| ≤ K2 ∧ |Yh q j| ≤ K2 := by
              intro j
              refine ⟨max (K1 j + (mu j * Yh T j + ∑ k, |P k j| * (mu k * Yh T k))) (Yh T j), fun q hq hqT => ?_⟩
              have hq' : (0:ℝ) ≤ q := Rat.cast_nonneg.mpr hq
              have hqT' : (q:ℝ) ≤ T := (Rat.cast_le.mpr hqT).trans_eq (Rat.cast_natCast T)
              have hm := hYmono q T hq' hqT'
              constructor
              · refine le_trans ?_ (le_max_left _ _)
                rw [hz q hq' j]
                refine (abs_add_le _ _).trans (add_le_add (hK1 j q ⟨hq', hqT'⟩) ((abs_sub _ _).trans (add_le_add ?_ ?_)))
                · rw [abs_of_nonneg (mul_nonneg (hmu0 j).le (hm j).1)]
                  exact mul_le_mul_of_nonneg_left (hm j).2 (hmu0 j).le
                · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                  rw [abs_mul, abs_of_nonneg (mul_nonneg (hmu0 k).le (hm k).1)]
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm k).2 (hmu0 k).le) (abs_nonneg _)
              · refine le_trans ?_ (le_max_right _ _)
                rw [abs_of_nonneg (hm j).1]
                exact (hm j).2
            choose K2 hK2 using h2
            obtain ⟨K, hK⟩ := exists_nat_ge (∑ j, |K2 j|)
            refine ⟨K, fun q hq hqT j => ?_⟩
            have h3 : K2 j ≤ K := (le_abs_self _).trans ((Finset.single_le_sum (fun l _ => abs_nonneg (K2 l)) (Finset.mem_univ j)).trans hK)
            exact ⟨((hK2 j) q hq hqT).1.trans h3, ((hK2 j) q hq hqT).2.trans h3⟩
        have aux_ls : ∀ (a b : ℕ → ℝ) (K ε : ℝ), (∀ k, |b k| ≤ K) → (∀ k, |a k - b k| ≤ ε) →
            |limsup a atTop - limsup b atTop| ≤ ε := by
          clear * -
          have key : ∀ (a b : ℕ → ℝ) (K K' ε : ℝ), (∀ k, |b k| ≤ K) → (∀ k, |a k| ≤ K') → (∀ k, |a k - b k| ≤ ε) →
              limsup a atTop ≤ limsup b atTop + ε := by
            intro a b K K' ε hb ha hab
            have hbu : IsBoundedUnder (· ≤ ·) atTop b := isBoundedUnder_of ⟨K, fun k => (abs_le.mp (hb k)).2⟩
            have hbl : IsBoundedUnder (· ≥ ·) atTop b := isBoundedUnder_of ⟨-K, fun k => (abs_le.mp (hb k)).1⟩
            have hal : IsBoundedUnder (· ≥ ·) atTop a := isBoundedUnder_of ⟨-K', fun k => (abs_le.mp (ha k)).1⟩
            rw [← limsup_add_const atTop b ε hbu hbl.isCoboundedUnder_le]
            refine limsup_le_limsup (Eventually.of_forall fun k => ?_) hal.isCoboundedUnder_le ?_
            · linarith [(abs_le.mp (hab k)).2]
            · exact isBoundedUnder_of ⟨K + ε, fun k => by linarith [(abs_le.mp (hb k)).2]⟩
          intro a b K ε hb hab
          have ha : ∀ k, |a k| ≤ K + ε := by
            intro k
            have : a k = b k + (a k - b k) := by ring
            rw [this]
            exact (abs_add_le _ _).trans (add_le_add (hb k) (hab k))
          have h1 := key a b _ _ ε hb ha hab
          have h2 := key b a _ _ ε ha hb (fun k => by rw [abs_sub_comm]; exact hab k)
          rw [abs_le]; constructor <;> linarith
        have aux_qs : ∃ qs : ℝ → ℕ → ℚ, ∀ t, 0 ≤ t → (∀ k, 0 ≤ qs t k ∧ t ≤ qs t k ∧ (qs t k : ℝ) ≤ t + 1) ∧
            Tendsto (fun k => (qs t k : ℝ)) atTop (𝓝 t) := by
          clear * -
          have h : ∀ (t : ℝ) (k : ℕ), ∃ q : ℚ, t < q ∧ (q:ℝ) < t + 1 / ((k:ℝ) + 1) := by
            intro t k
            have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
            exact exists_rat_btwn (by linarith)
          choose qs h1 h2 using h
          refine ⟨qs, fun t ht => ⟨fun k => ⟨?_, (h1 t k).le, ?_⟩, ?_⟩⟩
          · have := h1 t k
            exact_mod_cast (show (0:ℝ) ≤ qs t k by linarith)
          · have h3 : 1 / ((k:ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
            linarith [h2 t k]
          · have h3 : Tendsto (fun k : ℕ => t + 1 / ((k:ℝ) + 1)) atTop (𝓝 t) := by
              simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun k => (h1 t k).le) (fun k => (h2 t k).le)
        classical
        obtain ⟨Ω₀, mΩ₀, Q, Yp, Yp', hQ, hYm, hY'm, hlaw, hlaw', hconv⟩ := hjoint
        obtain ⟨qs, hqs⟩ := aux_qs
        have hmu0 : ∀ j, 0 < mu j := hpar.2.2.2.1
        have hnu01 : ∀ j, 0 ≤ nu j ∧ nu j ≤ 1 := hpar.2.2.2.2.2.1
        have hPT : IsTransientSubstochastic P := hpar.2.2.2.2.2.2.2
        obtain ⟨C, hC0, hstab⟩ := aux_stab P hPT
        -- codes
        obtain ⟨X, hX⟩ : ∃ X : ℕ → Ω → PrimTuple5 J, ∀ n ω, X n ω = scaledPrimitives5 (χ ω) (net n ω) (lamn n) (mun n) (nun n) P n :=
          ⟨_, fun _ _ => rfl⟩
        have hXfun : ∀ n, (fun ω => scaledPrimitives5 (χ ω) (net n ω) (lamn n) (mun n) (nun n) P n) = X n := by
          intro n; funext ω; exact (hX n ω).symm
        obtain ⟨code, hcode⟩ : ∃ code : ℕ → Ω → PrimTuple5 J × ((ℚ → Fin J → ℝ) × (ℚ → Fin J → ℝ)), ∀ n ω, code n ω =
            (X n ω, (fun (q : ℚ) j => if 0 ≤ q then (Z n ω (n * q) j : ℝ) / Real.sqrt n else 0,
              fun (q : ℚ) j => if 0 ≤ q then idleTime (net n ω) (B n ω) (n * q) j / Real.sqrt n else 0)) := ⟨_, fun _ _ => rfl⟩
        obtain ⟨code', hcode'⟩ : ∃ code' : Ω' → PrimTuple5 J × ((ℚ → Fin J → ℝ) × (ℚ → Fin J → ℝ)), ∀ ω, code' ω =
            ((L ω).toPrim5, (fun (q : ℚ) j => if 0 ≤ q then Zh ω q j else 0, fun (q : ℚ) j => if 0 ≤ q then Yh ω q j else 0)) := ⟨_, fun _ => rfl⟩
        have hcode'm : Measurable code' := by
          have : code' = fun ω => ((L ω).toPrim5, (fun (q : ℚ) j => if 0 ≤ q then Zh ω q j else 0, fun (q : ℚ) j => if 0 ≤ q then Yh ω q j else 0)) := funext hcode'
          rw [this]
          refine hLmeas.prodMk (Measurable.prodMk ?_ ?_)
          · refine measurable_pi_lambda _ fun q => measurable_pi_lambda _ fun j => ?_
            by_cases hq : 0 ≤ q
            · simp only [if_pos hq]; exact (hZYmeas q (by exact_mod_cast hq) j).1
            · simp only [if_neg hq]; exact measurable_const
          · refine measurable_pi_lambda _ fun q => measurable_pi_lambda _ fun j => ?_
            by_cases hq : 0 ≤ q
            · simp only [if_pos hq]; exact (hZYmeas q (by exact_mod_cast hq) j).2
            · simp only [if_neg hq]; exact measurable_const
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hlaw
        simp only [hXfun] at hN₁
        obtain ⟨N₀, hN₀1, hN₀⟩ : ∃ N₀, 1 ≤ N₀ ∧ N₁ ≤ N₀ := ⟨max 1 N₁, le_max_left _ _, le_max_right _ _⟩
        have hXae : ∀ n, N₀ ≤ n → AEMeasurable (X n) Pr := by
          intro n hn
          by_contra hc
          have h1 := hN₁ n (hN₀.trans hn)
          rw [Measure.map_of_not_aemeasurable hc] at h1
          have h2 : IsProbabilityMeasure (Q.map (Yp n)) := Measure.isProbabilityMeasure_map (hYm n).aemeasurable
          rw [h1] at h2
          exact h2.ne_zero _ rfl
        have hcodeae : ∀ n, N₀ ≤ n → AEMeasurable (code n) Pr := by
          clear * - hN₀1 hcode hXae hZBmeas hX
          intro n hn
          have hn1 : 1 ≤ n := hN₀1.trans hn
          have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
          have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
          have : code n = fun ω => (X n ω, (fun (q : ℚ) j => if 0 ≤ q then (Z n ω (n * q) j : ℝ) / Real.sqrt n else 0,
              fun (q : ℚ) j => if 0 ≤ q then idleTime (net n ω) (B n ω) (n * q) j / Real.sqrt n else 0)) := funext (hcode n)
          rw [this]
          refine (hXae n hn).prodMk (AEMeasurable.prodMk ?_ ?_)
          · refine Measurable.aemeasurable ?_
            refine measurable_pi_lambda _ fun q => measurable_pi_lambda _ fun j => ?_
            by_cases hq : 0 ≤ q
            · simp only [if_pos hq]
              have h1 := (hZBmeas n (n * q) (mul_nonneg hnpos.le (by exact_mod_cast hq)) j).1
              exact ((measurable_from_top (f := fun z : ℤ => (z:ℝ))).comp h1).div_const _
            · simp only [if_neg hq]; exact measurable_const
          · refine aemeasurable_pi_lambda _ fun q => aemeasurable_pi_lambda _ fun j => ?_
            by_cases hq : 0 ≤ q
            · simp only [if_pos hq]
              have hq' : (0:ℝ) ≤ q := by exact_mod_cast hq
              have h1 := (hZBmeas n (n * q) (mul_nonneg hnpos.le hq') j).2
              have h2 : AEMeasurable (fun ω => (X n ω).2.2.2.2 q j) Pr := by
                have h3 : Measurable (fun p : PrimTuple5 J => p.2.2.2.2 (q:ℝ) j) := by fun_prop
                exact h3.comp_aemeasurable (hXae n hn)
              have h3 : (fun ω => idleTime (net n ω) (B n ω) (n * q) j / Real.sqrt n) =
                  fun ω => (nun n j * n * q - B n ω (n * q) j) / Real.sqrt n - (X n ω).2.2.2.2 q j := by
                funext ω
                rw [hX]
                simp only [scaledPrimitives5, centredDown, not_lt.mpr hq', if_false, idleTime, Interruptions.upTime]
                ring
              rw [h3]
              exact ((aemeasurable_const.sub h1.aemeasurable).div_const _).sub h2
            · simp only [if_neg hq]; exact aemeasurable_const
        -- glue
        obtain ⟨V, hV0, hVs⟩ : ∃ V : ℕ → Ω₀ → PrimTuple5 J, V 0 = Yp' ∧ ∀ n, V (n+1) = Yp n :=
          ⟨fun n => Nat.casesOn n Yp' Yp, rfl, fun _ => rfl⟩
        obtain ⟨ρ, hρ0, hρs⟩ : ∃ ρ : ℕ → Measure (PrimTuple5 J × ((ℚ → Fin J → ℝ) × (ℚ → Fin J → ℝ))),
            ρ 0 = Pr'.map code' ∧ ∀ n, ρ (n+1) = Pr.map (code n) :=
          ⟨fun n => Nat.casesOn n (Pr'.map code') (fun n => Pr.map (code n)), rfl, fun _ => rfl⟩
        have hSB1 : StandardBorelSpace (Fin J → ℝ) := inferInstance
        have hSB2 : StandardBorelSpace (ℚ → Fin J → ℝ) := inferInstance
        have hSB3 : StandardBorelSpace ((ℚ → Fin J → ℝ) × (ℚ → Fin J → ℝ)) := inferInstance
        obtain ⟨Q₁, W, hQ₁, hWm, hQ₁fst, hglue⟩ := aux_glue (PrimTuple5 J) ((ℚ → Fin J → ℝ) × (ℚ → Fin J → ℝ)) Ω₀ mΩ₀ Q hQ V
          (by
            intro n
            cases n with
            | zero => rw [hV0]; exact hY'm
            | succ n => rw [hVs]; exact hYm n) ρ
          (by
            intro n
            cases n with
            | zero => rw [hρ0]; infer_instance
            | succ n => rw [hρs]; infer_instance)
        have hg0 : Q₁.map (fun w => (Yp' w.1, W 0 w)) = Pr'.map code' := by
          have h := hglue 0
          rw [hV0, hρ0] at h
          refine h ?_
          rw [hlaw', Measure.fst, Measure.map_map measurable_fst hcode'm]
          congr 1
          funext ω
          simp [hcode']
        have hgs : ∀ n, N₀ ≤ n → Q₁.map (fun w => (Yp n w.1, W (n+1) w)) = Pr.map (code n) := by
          intro n hn
          have h := hglue (n+1)
          rw [hVs, hρs] at h
          refine h ?_
          rw [hN₁ n (hN₀.trans hn), Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hcodeae n hn)]
          congr 1
          funext ω
          simp [hcode]
        have hpm : ∀ n, Measurable (fun w : Ω₀ × (ℕ → unitInterval) => (Yp n w.1, W (n+1) w)) := fun n =>
          ((hYm n).comp measurable_fst).prodMk (hWm _)
        have hpm' : Measurable (fun w : Ω₀ × (ℕ → unitInterval) => (Yp' w.1, W 0 w)) :=
          (hY'm.comp measurable_fst).prodMk (hWm _)
        -- output map
        obtain ⟨raw, hraw⟩ : ∃ raw : PrimTuple5 J × ((ℚ → Fin J → ℝ) × (ℚ → Fin J → ℝ)) → ℚ → Fin 4 → Fin J → ℝ, ∀ p q,
            raw p q = ![p.2.1 q, fun j => - p.1.2.2.2.2 q j - p.2.2 q j, p.2.2 q, fun j => p.1.2.2.2.2 q j] := ⟨_, fun _ _ => rfl⟩
        obtain ⟨out, hout⟩ : ∃ out : PrimTuple5 J × ((ℚ → Fin J → ℝ) × (ℚ → Fin J → ℝ)) → ℝ → Fin 4 → Fin J → ℝ, ∀ p t i j,
            out p t i j = if t < 0 then 0 else limsup (fun k => raw p (qs t k) i j) atTop := ⟨fun p t i j => _, fun _ _ _ _ => rfl⟩
        have houtm : Measurable out := by
          clear * - hout hraw
          refine measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
          simp only [hout]
          by_cases ht : t < 0
          · simp only [if_pos ht]; exact measurable_const
          · simp only [if_neg ht]
            refine Measurable.limsup fun k => ?_
            simp only [hraw]
            fin_cases i
            · simp only [Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
            · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; fun_prop
            · simp only [Fin.reduceFinMk, Matrix.cons_val]; fun_prop
            · simp only [Fin.reduceFinMk, Matrix.cons_val]; fun_prop
        -- the limit side
        have hlimall : ∀ᵐ ω ∂Pr', LimitRegular5 (L ω) ∧ IsReflection P.transpose (XHat5 (L ω) mu nu clam cmu cnu P) (fun t => mu * Yh ω t) (Zh ω) :=
          hreg.and hrefl
        have hqsr : ∀ t, 0 ≤ t → Tendsto (fun k => (qs t k : ℝ)) atTop (𝓝[≥] t) := by
          intro t ht
          exact tendsto_nhdsWithin_iff.mpr ⟨(hqs t ht).2, Eventually.of_forall fun k => ((hqs t ht).1 k).2.1⟩
        have hout' : ∀ᵐ ω ∂Pr', out (code' ω) = jointLimit5 (L ω) (Zh ω) (Yh ω) := by
          clear * - hlimall aux_lim hmu0 hnu01 hout hqsr hqs hraw hcode'
          filter_upwards [hlimall] with ω hω
          obtain ⟨hrc, -⟩ := aux_lim (L ω) mu nu clam cmu cnu P (Zh ω) (Yh ω) hmu0 hnu01 hω.1 hω.2
          funext t i j
          rw [hout]
          by_cases ht : t < 0
          · simp [ht, jointLimit5]
          · rw [if_neg ht]
            have ht' : 0 ≤ t := not_lt.mp ht
            apply Tendsto.limsup_eq
            have h1 : Tendsto (fun k => Zh ω (qs t k) j) atTop (𝓝 (Zh ω t j)) := (hrc t ht' j).1.tendsto.comp (hqsr t ht')
            have h2 : Tendsto (fun k => Yh ω (qs t k) j) atTop (𝓝 (Yh ω t j)) := (hrc t ht' j).2.1.tendsto.comp (hqsr t ht')
            have h3 : Tendsto (fun k => (L ω).D (qs t k) j) atTop (𝓝 ((L ω).D t j)) := (hrc t ht' j).2.2.tendsto.comp (hqsr t ht')
            have hq0 : ∀ k, 0 ≤ qs t k := fun k => ((hqs t ht').1 k).1
            have hq0' : ∀ k, ¬ ((qs t k : ℝ) < 0) := fun k => not_lt.mpr (by exact_mod_cast hq0 k)
            simp only [hraw, hcode', hq0, if_true, jointLimit5, ht, if_false, LimitData5.toPrim5, hq0']
            fin_cases i
            · simpa using h1
            · simpa using h3.neg.sub h2
            · simpa using h2
            · simpa using h3
        have houtn : ∀ n, N₀ ≤ n → ∀ᵐ ω ∂Pr, out (code n ω) = jointScaled5 (net n ω) (Z n ω) (B n ω) (nun n) n := by
          clear * - hN₀1 hvalid hsol aux_pre hout hqs hraw hcode hX
          intro n hn
          have hn1 : 1 ≤ n := hN₀1.trans hn
          have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
          have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
          filter_upwards [hvalid n, hsol n] with ω hv hs
          obtain ⟨hZev, hinc, -⟩ := aux_pre (χ ω) (net n ω) (Z n ω) (B n ω) (lamn n) (mun n) (nun n) P n hn1 hv hs
          funext t i j
          rw [hout]
          by_cases ht : t < 0
          · simp [ht, jointScaled5]
          · rw [if_neg ht]
            have ht' : 0 ≤ t := not_lt.mp ht
            have hnt : 0 ≤ (n:ℝ) * t := mul_nonneg hnpos.le ht'
            apply Tendsto.limsup_eq
            have hnq : Tendsto (fun k => (n:ℝ) * qs t k) atTop (𝓝 (n * t)) := (hqs t ht').2.const_mul _
            have hnqle : ∀ k, (n:ℝ) * t ≤ n * qs t k := fun k => mul_le_mul_of_nonneg_left ((hqs t ht').1 k).2.1 hnpos.le
            have hnq' : Tendsto (fun k => (n:ℝ) * qs t k) atTop (𝓝[≥] (n * t)) :=
              tendsto_nhdsWithin_iff.mpr ⟨hnq, Eventually.of_forall hnqle⟩
            have h1 : Tendsto (fun k => (Z n ω (n * qs t k) j : ℝ) / Real.sqrt n) atTop (𝓝 ((Z n ω (n * t) j : ℝ) / Real.sqrt n)) := by
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [hnq'.eventually (hZev _ hnt j)] with k hk
              rw [hk]
            have hlip : ∀ f : ℝ → ℝ, (∀ b, (n:ℝ) * t ≤ b → 0 ≤ f b - f (n * t) ∧ f b - f (n * t) ≤ b - n * t) →
                Tendsto (fun k => f (n * qs t k)) atTop (𝓝 (f (n * t))) := by
              intro f hf
              have h5 : Tendsto (fun k => f (n * t) + ((n:ℝ) * qs t k - n * t)) atTop (𝓝 (f (n * t))) := by
                have := (hnq.sub_const ((n:ℝ) * t)).const_add (f (n * t))
                rwa [sub_self, add_zero] at this
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun k => ?_) (fun k => ?_)
              · exact sub_nonneg.mp (hf _ (hnqle k)).1
              · have := (hf _ (hnqle k)).2
                show f (n * qs t k) ≤ f (n * t) + (n * qs t k - n * t)
                linarith only [this]
            have h2 := hlip (fun s => B n ω s j) (fun b hb => (hinc _ b hnt hb j).1)
            have h3 := hlip (fun s => (net n ω).downTime j s) (fun b hb => (hinc _ b hnt hb j).2)
            have h4 : Tendsto (fun k => idleTime (net n ω) (B n ω) (n * qs t k) j / Real.sqrt n) atTop
                (𝓝 (idleTime (net n ω) (B n ω) (n * t) j / Real.sqrt n)) := by
              simp only [idleTime, Interruptions.upTime]
              exact ((hnq.sub h3).sub h2).div_const _
            have h5 : Tendsto (fun k => ((net n ω).downTime j (n * qs t k) - (1 - nun n j) * n * qs t k) / Real.sqrt n) atTop
                (𝓝 (((net n ω).downTime j (n * t) - (1 - nun n j) * n * t) / Real.sqrt n)) := by
              exact (h3.sub ((hqs t ht').2.const_mul _)).div_const _
            have hq0 : ∀ k, 0 ≤ qs t k := fun k => ((hqs t ht').1 k).1
            have hq0' : ∀ k, ¬ ((qs t k : ℝ) < 0) := fun k => not_lt.mpr (by exact_mod_cast hq0 k)
            have h6 : Tendsto (fun k => (B n ω (n * qs t k) j - nun n j * n * qs t k) / Real.sqrt n) atTop
                (𝓝 ((B n ω (n * t) j - nun n j * n * t) / Real.sqrt n)) := by
              exact (h2.sub ((hqs t ht').2.const_mul _)).div_const _
            simp only [hraw, hcode, hX, hq0, if_true, jointScaled5, ht, if_false, scaledPrimitives5, centredDown, hq0']
            fin_cases i
            · exact h1
            · have h7 : ∀ k, -(((net n ω).downTime j (n * qs t k) - (1 - nun n j) * n * qs t k) / Real.sqrt n)
                  - idleTime (net n ω) (B n ω) (n * qs t k) j / Real.sqrt n = (B n ω (n * qs t k) j - nun n j * n * qs t k) / Real.sqrt n := by
                intro k
                simp only [idleTime, Interruptions.upTime]
                ring
              exact h6.congr fun k => (h7 k).symm
            · exact h4
            · simpa [centredDown, ht] using h5
        -- good sets
        obtain ⟨GP, hGP⟩ : ∃ GP : ℕ → PrimTuple5 J × ((ℚ → Fin J → ℝ) × (ℚ → Fin J → ℝ)) → Prop, ∀ n p, GP n p =
          ((∀ q : ℚ, 0 ≤ q → ∀ j, 0 ≤ p.2.1 q j) ∧
          (∀ q r : ℚ, 0 ≤ q → q ≤ r → ∀ j, 0 ≤ p.2.2 q j ∧ p.2.2 q j ≤ p.2.2 r j) ∧
          (∀ q : ℚ, 0 ≤ q → ∀ j,
            0 ≤ (q : ℝ) - (p.1.2.2.2.2 q j / Real.sqrt n + (1 - nun n j) * q) - p.2.2 q j / Real.sqrt n ∧
            (q : ℝ) - (p.1.2.2.2.2 q j / Real.sqrt n + (1 - nun n j) * q) - p.2.2 q j / Real.sqrt n ≤ q) ∧
          (∀ q : ℚ, 0 ≤ q → ∃ m : Fin J → ℕ,
            (∀ j, ∀ r : ℚ, 0 ≤ r →
              ((r : ℝ) ≤ (q : ℝ) - (p.1.2.2.2.2 q j / Real.sqrt n + (1 - nun n j) * q) - p.2.2 q j / Real.sqrt n →
                p.1.2.2.1 r j + mun n j * Real.sqrt n * r ≤ m j / Real.sqrt n) ∧
              ((q : ℝ) - (p.1.2.2.2.2 q j / Real.sqrt n + (1 - nun n j) * q) - p.2.2 q j / Real.sqrt n < r →
                m j / Real.sqrt n ≤ p.1.2.2.1 r j + mun n j * Real.sqrt n * r)) ∧
            ∀ j, p.2.1 q j = p.1.1 j + p.1.2.1 q j + lamn n j * Real.sqrt n * q
              + ∑ k, (p.1.2.2.2.1 (m k / n) k j + P k j * (m k / Real.sqrt n)) - m j / Real.sqrt n) ∧
          (∀ q : ℚ, 0 ≤ q → ∀ j, ∀ i : ℕ, p.2.2 q j ≤ 1 / ((i : ℝ) + 1) ∨
            ∃ s : ℚ, 0 ≤ s ∧ s ≤ q ∧ p.2.1 s j ≤ 1 / ((i : ℝ) + 1) ∧ p.2.2 q j ≤ p.2.2 s j + 1 / ((i : ℝ) + 1))) :=
          ⟨_, fun _ _ => rfl⟩
        obtain ⟨GLim, hGL⟩ : ∃ GLim : PrimTuple5 J × ((ℚ → Fin J → ℝ) × (ℚ → Fin J → ℝ)) → Prop, ∀ p, GLim p =
          ((∀ q : ℚ, 0 ≤ q → ∀ j, 0 ≤ p.2.1 q j) ∧
          (∀ q r : ℚ, 0 ≤ q → q ≤ r → ∀ j, 0 ≤ p.2.2 q j ∧ p.2.2 q j ≤ p.2.2 r j) ∧
          (∀ q : ℚ, 0 ≤ q → ∀ j, ∀ i : ℕ, p.2.2 q j ≤ 1 / ((i : ℝ) + 1) ∨
            ∃ s : ℚ, 0 ≤ s ∧ s ≤ q ∧ p.2.1 s j ≤ 1 / ((i : ℝ) + 1) ∧ p.2.2 q j ≤ p.2.2 s j + 1 / ((i : ℝ) + 1)) ∧
          (∀ q : ℚ, 0 ≤ q → ∀ j, p.2.1 q j = p.1.1 j + p.1.2.1 q j
            + ∑ k, (p.1.2.2.2.1 (mu k * nu k * q) k j + P k j * p.1.2.2.1 (nu k * q) k) - p.1.2.2.1 (nu j * q) j
            + (clam j - (mu j * cnu j + nu j * cmu j) + ∑ k, P k j * (mu k * cnu k + nu k * cmu k)) * q
            + mu j * p.1.2.2.2.2 q j - ∑ k, mu k * P k j * p.1.2.2.2.2 q k
            + (mu j * p.2.2 q j - ∑ k, P k j * (mu k * p.2.2 q k))) ∧
          (∀ T i : ℕ, ∃ i' : ℕ, ∀ q r : ℚ, 0 ≤ q → q ≤ T → 0 ≤ r → r ≤ T → ∀ k,
            |(r : ℝ) - nu k * q| ≤ 1 / ((i' : ℝ) + 1) → |p.1.2.2.1 r k - p.1.2.2.1 (nu k * q) k| ≤ 1 / ((i : ℝ) + 1)) ∧
          (∀ T i : ℕ, ∃ i' : ℕ, ∀ q r : ℚ, 0 ≤ q → q ≤ T → 0 ≤ r → r ≤ T → ∀ k j,
            |(r : ℝ) - mu k * nu k * q| ≤ 1 / ((i' : ℝ) + 1) →
              |p.1.2.2.2.1 r k j - p.1.2.2.2.1 (mu k * nu k * q) k j| ≤ 1 / ((i : ℝ) + 1)) ∧
          (∀ T : ℕ, ∃ K : ℕ, ∀ q : ℚ, 0 ≤ q → q ≤ T → ∀ j, |p.1.2.1 q j| ≤ K ∧ |p.1.2.2.1 q j| ≤ K ∧
            |p.1.2.2.2.2 q j| ≤ K ∧ ∀ k, |p.1.2.2.2.1 q k j| ≤ K) ∧
          (∀ T : ℕ, ∃ K : ℕ, ∀ q : ℚ, 0 ≤ q → q ≤ T → ∀ j, |p.2.1 q j| ≤ K ∧ |p.2.2 q j| ≤ K)) :=
          ⟨_, fun _ => rfl⟩
        have mle : ∀ {f g : PrimTuple5 J × ((ℚ → Fin J → ℝ) × (ℚ → Fin J → ℝ)) → ℝ}, Measurable f → Measurable g →
            Measurable fun p => f p ≤ g p := fun hf hg => measurableSet_setOf.mp (measurableSet_le hf hg)
        have mlt : ∀ {f g : PrimTuple5 J × ((ℚ → Fin J → ℝ) × (ℚ → Fin J → ℝ)) → ℝ}, Measurable f → Measurable g →
            Measurable fun p => f p < g p := fun hf hg => measurableSet_setOf.mp (measurableSet_lt hf hg)
        have meq : ∀ {f g : PrimTuple5 J × ((ℚ → Fin J → ℝ) × (ℚ → Fin J → ℝ)) → ℝ}, Measurable f → Measurable g →
            Measurable fun p => f p = g p := fun hf hg => measurableSet_setOf.mp (measurableSet_eq_fun hf hg)
        have hGPm : ∀ n, MeasurableSet {p | GP n p} := by
          clear * - hGP mle mlt meq
          intro n
          apply measurableSet_setOf.mpr
          rw [funext (hGP n)]
          refine Measurable.and (Measurable.forall fun q => Measurable.imp measurable_const (Measurable.forall fun j => mle measurable_const ?_))
            (Measurable.and (Measurable.forall fun q => Measurable.forall fun r => Measurable.imp measurable_const (Measurable.imp measurable_const
              (Measurable.forall fun j => Measurable.and (mle measurable_const ?_) (mle ?_ ?_))))
            (Measurable.and (Measurable.forall fun q => Measurable.imp measurable_const (Measurable.forall fun j =>
                Measurable.and (mle measurable_const ?_) (mle ?_ measurable_const)))
            (Measurable.and (Measurable.forall fun q => Measurable.imp measurable_const (Measurable.exists fun m =>
                Measurable.and (Measurable.forall fun j => Measurable.forall fun r => Measurable.imp measurable_const
                  (Measurable.and (Measurable.imp (mle measurable_const ?_) (mle ?_ measurable_const))
                    (Measurable.imp (mlt ?_ measurable_const) (mle measurable_const ?_))))
                (Measurable.forall fun j => meq ?_ ?_)))
            (Measurable.forall fun q => Measurable.imp measurable_const (Measurable.forall fun j => Measurable.forall fun i =>
              Measurable.or (mle ?_ measurable_const) (Measurable.exists fun s => Measurable.and measurable_const
                (Measurable.and measurable_const (Measurable.and (mle ?_ measurable_const) (mle ?_ ?_)))))))))
          all_goals fun_prop
        have hGLm : MeasurableSet {p | GLim p} := by
          clear * - hGL mle mlt meq
          apply measurableSet_setOf.mpr
          rw [funext hGL]
          refine Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_
            (Measurable.and ?_ (Measurable.and ?_ ?_))))))
          · exact Measurable.forall fun q => Measurable.imp measurable_const (Measurable.forall fun j => mle measurable_const (by fun_prop))
          · exact Measurable.forall fun q => Measurable.forall fun r => Measurable.imp measurable_const (Measurable.imp measurable_const
              (Measurable.forall fun j => Measurable.and (mle measurable_const (by fun_prop)) (mle (by fun_prop) (by fun_prop))))
          · exact Measurable.forall fun q => Measurable.imp measurable_const (Measurable.forall fun j => Measurable.forall fun i =>
              Measurable.or (mle (by fun_prop) measurable_const) (Measurable.exists fun s => Measurable.and measurable_const
                (Measurable.and measurable_const (Measurable.and (mle (by fun_prop) measurable_const) (mle (by fun_prop) (by fun_prop))))))
          · exact Measurable.forall fun q => Measurable.imp measurable_const (Measurable.forall fun j => meq (by fun_prop) (by fun_prop))
          · exact Measurable.forall fun T => Measurable.forall fun i => Measurable.exists fun i' => Measurable.forall fun q =>
              Measurable.forall fun r => Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp measurable_const
                (Measurable.imp measurable_const (Measurable.forall fun k => Measurable.imp measurable_const (mle (by fun_prop) measurable_const)))))
          · exact Measurable.forall fun T => Measurable.forall fun i => Measurable.exists fun i' => Measurable.forall fun q =>
              Measurable.forall fun r => Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp measurable_const
                (Measurable.imp measurable_const (Measurable.forall fun k => Measurable.forall fun j =>
                  Measurable.imp measurable_const (mle (by fun_prop) measurable_const)))))
          · exact Measurable.forall fun T => Measurable.exists fun K => Measurable.forall fun q => Measurable.imp measurable_const
              (Measurable.imp measurable_const (Measurable.forall fun j => Measurable.and (mle (by fun_prop) measurable_const)
                (Measurable.and (mle (by fun_prop) measurable_const) (Measurable.and (mle (by fun_prop) measurable_const)
                  (Measurable.forall fun k => mle (by fun_prop) measurable_const)))))
          · exact Measurable.forall fun T => Measurable.exists fun K => Measurable.forall fun q => Measurable.imp measurable_const
              (Measurable.imp measurable_const (Measurable.forall fun j => Measurable.and (mle (by fun_prop) measurable_const) (mle (by fun_prop) measurable_const)))
        have hGPae : ∀ n, N₀ ≤ n → ∀ᵐ w ∂Q₁, GP n (Yp n w.1, W (n+1) w) := by
          clear * - hN₀1 hvalid hsol aux_pre hGP hcode hX hcodeae hGPm hgs hpm
          intro n hn
          have hn1 : 1 ≤ n := hN₀1.trans hn
          have h1 : ∀ᵐ ω ∂Pr, GP n (code n ω) := by
            filter_upwards [hvalid n, hsol n] with ω hv hs
            obtain ⟨-, -, a1, a2, a3, a4, a5⟩ := aux_pre (χ ω) (net n ω) (Z n ω) (B n ω) (lamn n) (mun n) (nun n) P n hn1 hv hs
            rw [hGP, hcode, hX]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro q hq j
              simp only [if_pos hq]; exact a1 q hq j
            · intro q r hq hqr j
              simp only [if_pos hq, if_pos (hq.trans hqr)]; exact a2 q r hq hqr j
            · intro q hq j
              simp only [if_pos hq]; exact a3 q hq j
            · intro q hq
              simp only [if_pos hq]; exact a4 q hq
            · intro q hq j i
              simp only [if_pos hq]
              rcases a5 q hq j i with h | ⟨s, hs, h⟩
              · exact Or.inl h
              · refine Or.inr ⟨s, hs, ?_⟩
                simp only [if_pos hs]; exact h
          have h2 := (ae_map_iff (hcodeae n hn) (hGPm n)).mpr h1
          rw [← hgs n hn] at h2
          exact (ae_map_iff (hpm n).aemeasurable (hGPm n)).mp h2
        have hGLae : ∀ᵐ w ∂Q₁, GLim (Yp' w.1, W 0 w) := by
          clear * - hlimall aux_lim hmu0 hnu01 hGL hcode' hcode'm hGLm hg0 hpm'
          have h1 : ∀ᵐ ω ∂Pr', GLim (code' ω) := by
            filter_upwards [hlimall] with ω hω
            obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8⟩ := aux_lim (L ω) mu nu clam cmu cnu P (Zh ω) (Yh ω) hmu0 hnu01 hω.1 hω.2
            rw [hGL, hcode']
            refine ⟨?_, ?_, ?_, ?_, a5, a6, a7, ?_⟩
            · intro q hq j
              simp only [if_pos hq]; exact a1 q hq j
            · intro q r hq hqr j
              simp only [if_pos hq, if_pos (hq.trans hqr)]; exact a2 q r hq hqr j
            · intro q hq j i
              simp only [if_pos hq]
              rcases a3 q hq j i with h | ⟨s, hs, h⟩
              · exact Or.inl h
              · refine Or.inr ⟨s, hs, ?_⟩
                simp only [if_pos hs]; exact h
            · intro q hq j
              simp only [if_pos hq]; exact a4 q hq j
            · intro T
              obtain ⟨K, hK⟩ := a8 T
              refine ⟨K, fun q hq hqT j => ?_⟩
              simp only [if_pos hq]; exact hK q hq hqT j
          have h2 := (ae_map_iff hcode'm.aemeasurable hGLm).mpr h1
          rw [← hg0] at h2
          exact (ae_map_iff hpm'.aemeasurable hGLm).mp h2
        have hconv1 : ∀ᵐ w ∂Q₁, PrimConv5 (fun n => Yp n w.1) (Yp' w.1) := by
          rw [← hQ₁fst] at hconv
          exact ae_of_ae_map measurable_fst.aemeasurable hconv
        -- conclusion
        refine ⟨Ω₀ × (ℕ → unitInterval), inferInstance, Q₁, fun n w => out (Yp n w.1, W (n+1) w), fun w => out (Yp' w.1, W 0 w),
          hQ₁, fun n => houtm.comp (hpm n), houtm.comp hpm', ?_, ?_, ?_⟩
        · filter_upwards [eventually_ge_atTop N₀] with n hn
          rw [← Measure.map_congr (houtn n hn)]
          have h1 := AEMeasurable.map_map_of_aemeasurable (μ := Pr) houtm.aemeasurable (hcodeae n hn)
          have h2 := Measure.map_map (μ := Q₁) houtm (hpm n)
          rw [hgs n hn, h1] at h2
          exact h2.symm
        · rw [← Measure.map_congr hout']
          have h1 := Measure.map_map (μ := Pr') houtm hcode'm
          have h2 := Measure.map_map (μ := Q₁) houtm hpm'
          rw [hg0, h1] at h2
          exact h2.symm
        · clear * - hGPae hGLae hconv1 hGP hGL aux_path hpar hC0 hstab hqs hout hraw aux_ls
          have hv1 : ∀ (z y d : Fin J → ℝ) (K1 K2 : ℝ) (j : Fin J), |d j| ≤ K1 → |z j| ≤ K2 → |y j| ≤ K2 → ∀ i : Fin 4,
              |(![z, fun j => -d j - y j, y, d] : Fin 4 → Fin J → ℝ) i j| ≤ K1 + K2 := by
            intro z y d K1 K2 j hd hz hy i
            have h1 : 0 ≤ K1 := (abs_nonneg _).trans hd
            have h2 : 0 ≤ K2 := (abs_nonneg _).trans hz
            fin_cases i
            · exact hz.trans (le_add_of_nonneg_left h1)
            · change |-d j - y j| ≤ K1 + K2
              exact (abs_sub _ _).trans (by rw [abs_neg]; exact add_le_add hd hy)
            · exact hy.trans (le_add_of_nonneg_left h1)
            · exact hd.trans (le_add_of_nonneg_right h2)
          have hv2 : ∀ (z y d z' y' d' : Fin J → ℝ) (e : ℝ) (j : Fin J), |d j - d' j| ≤ e → |z j - z' j| ≤ e → |y j - y' j| ≤ e →
              ∀ i : Fin 4, |(![z, fun j => -d j - y j, y, d] : Fin 4 → Fin J → ℝ) i j -
                (![z', fun j => -d' j - y' j, y', d'] : Fin 4 → Fin J → ℝ) i j| ≤ e + e := by
            intro z y d z' y' d' e j hd hz hy i
            have h1 : 0 ≤ e := (abs_nonneg _).trans hd
            fin_cases i
            · exact hz.trans (le_add_of_nonneg_left h1)
            · change |(-d j - y j) - (-d' j - y' j)| ≤ e + e
              rw [sub_sub_sub_comm, neg_sub_neg]
              exact (abs_sub _ _).trans (add_le_add (by rw [abs_sub_comm]; exact hd) hy)
            · exact hy.trans (le_add_of_nonneg_left h1)
            · exact hd.trans (le_add_of_nonneg_left h1)
          have hGPall : ∀ᵐ w ∂Q₁, ∀ n, N₀ ≤ n → GP n (Yp n w.1, W (n+1) w) := by
            rw [ae_all_iff]
            intro n
            by_cases hn : N₀ ≤ n
            · filter_upwards [hGPae n hn] with w hw _ using hw
            · exact Eventually.of_forall fun w h => absurd h hn
          filter_upwards [hGPall, hGLae, hconv1] with w hgp hgl hcv
          simp only [hGP] at hgp
          rw [hGL] at hgl
          obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := hgl
          have hmain := aux_path lamn mun nun lam mu nu clam cmu cnu P hpar C hC0 hstab (fun n => Yp n w.1) (Yp' w.1)
            (fun n => (W (n+1) w).1) (fun n => (W (n+1) w).2) (W 0 w).1 (W 0 w).2 N₀ hcv
            (fun n hn => (hgp n hn).1) (fun n hn => (hgp n hn).2.1) (fun n hn => (hgp n hn).2.2.1)
            (fun n hn => (hgp n hn).2.2.2.1) (fun n hn => (hgp n hn).2.2.2.2) l1 l2 l3 l4 l5 l6 l7
          intro T ε hε
          have hε4 : 0 < ε / 4 := div_pos hε four_pos
          obtain ⟨T', hT'⟩ := exists_nat_ge (T + 1)
          obtain ⟨K1, hK1⟩ := l7 T'
          obtain ⟨K2, hK2⟩ := l8 T'
          have hDc := hcv.2.2.2.2 T' (ε / 4) hε4
          filter_upwards [hmain T' (ε / 4) hε4, hDc] with n hn hnD t ht
          have hq : ∀ k, 0 ≤ qs t k ∧ qs t k ≤ T' := by
            intro k
            have h := (hqs t ht.1).1 k
            refine ⟨h.1, ?_⟩
            have : (qs t k : ℝ) ≤ T' := by linarith only [h.2.2, ht.2, hT']
            exact_mod_cast this
          have hDn : ∀ k j, |(Yp n w.1).2.2.2.2 (qs t k) j - (Yp' w.1).2.2.2.2 (qs t k) j| ≤ ε / 4 := by
            intro k j
            have h := hnD (qs t k) ⟨by exact_mod_cast (hq k).1, by exact_mod_cast (hq k).2⟩
            exact (norm_le_pi_norm ((Yp n w.1).2.2.2.2 (qs t k) - (Yp' w.1).2.2.2.2 (qs t k)) j).trans h.le
          have hε2 : 0 ≤ ε / 2 := (div_pos hε two_pos).le
          refine lt_of_le_of_lt (b := ε / 2) ?_ (half_lt_self hε)
          rw [pi_norm_le_iff_of_nonneg hε2]
          intro i
          rw [pi_norm_le_iff_of_nonneg hε2]
          intro j
          simp only [Pi.sub_apply, hout, if_neg (not_lt.mpr ht.1), Real.norm_eq_abs]
          refine aux_ls _ _ (K1 + K2) _ (fun k => ?_) (fun k => ?_)
          · rw [hraw]
            exact hv1 _ _ _ _ _ j (hK1 (qs t k) (hq k).1 (hq k).2 j).2.2.1 (hK2 (qs t k) (hq k).1 (hq k).2 j).1
              (hK2 (qs t k) (hq k).1 (hq k).2 j).2 i
          · obtain ⟨b5, b6⟩ := hn (qs t k) (hq k).1 (hq k).2 j
            rw [hraw, hraw]
            exact (hv2 _ _ _ _ _ _ _ j (hDn k j) b5 b6 i).trans_eq (by ring)
