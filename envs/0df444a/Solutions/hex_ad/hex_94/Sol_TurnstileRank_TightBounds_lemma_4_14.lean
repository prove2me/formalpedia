-- Prove2me | solution 1 for TurnstileRank.TightBounds.lemma_4_14
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:58:14.402335+00:00
-- url     : https://prove2.me/submissions/6d38c570-4b09-482f-8d98-99ad350f3bfa

import Definitions.hex_e7.hex_49.Def_TurnstileRank_TightBounds_HardInstance

open scoped BigOperators

noncomputable section

namespace TurnstileRank.TightBounds

private def Bounded {Ω : Type*} (f : Ω → ℝ) : Prop := ∃ M, ∀ x, |f x| ≤ M

private theorem bounded_add {Ω : Type*} {f g : Ω → ℝ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun x => (abs_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

private theorem bounded_sub {Ω : Type*} {f g : Ω → ℝ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun x => f x - g x) := by
  apply bounded_add hf
  obtain ⟨a, ha⟩ := hg
  exact ⟨a, fun x => by simpa only [abs_neg] using ha x⟩

private theorem bounded_mul {Ω : Type*} {f g : Ω → ℝ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a * b, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (ha x))

variable {Ω C D W : Type*}

private def weight (P : PMF Ω) (x : Ω) : ℝ := (P x).toReal

private def ev (P : PMF Ω) (f : Ω → ℝ) : ℝ := ∑' x, weight P x * f x

private def restrict (r : Ω → Prop) (f : Ω → ℝ) (x : Ω) : ℝ := by
  classical
  exact if r x then f x else 0

private theorem bounded_restrict {r : Ω → Prop} {f : Ω → ℝ} (hf : Bounded f) :
    Bounded (restrict r f) := by
  classical
  obtain ⟨M, hM⟩ := hf
  refine ⟨max M 0, fun x => ?_⟩
  by_cases hx : r x
  · simpa [restrict, hx] using (hM x).trans (le_max_left M 0)
  · simp [restrict, hx]

private theorem tsum_zero_of_forall {f : Ω → ℝ} (h : ∀ x, f x = 0) : (∑' x, f x) = 0 :=
  (tsum_congr h).trans tsum_zero

private theorem summable_ev (P : PMF Ω) {f : Ω → ℝ} (hf : Bounded f) :
    Summable (fun x => weight P x * f x) := by
  obtain ⟨M, hM⟩ := hf
  have hp : Summable (weight P) := ENNReal.summable_toReal P.tsum_coe_ne_top
  apply (hp.mul_right M).of_norm_bounded
  intro x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ weight P x from ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (hM x) ENNReal.toReal_nonneg

private theorem ev_add (P : PMF Ω) {f g : Ω → ℝ} (hf : Bounded f) (hg : Bounded g) :
    ev P (fun x => f x + g x) = ev P f + ev P g := by
  simp only [ev, mul_add]
  exact (summable_ev P hf).tsum_add (summable_ev P hg)

private theorem ev_sub (P : PMF Ω) {f g : Ω → ℝ} (hf : Bounded f) (hg : Bounded g) :
    ev P (fun x => f x - g x) = ev P f - ev P g := by
  simp only [ev, mul_sub]
  exact (summable_ev P hf).tsum_sub (summable_ev P hg)

private theorem ev_const_mul (P : PMF Ω) (a : ℝ) (f : Ω → ℝ) :
    ev P (fun x => a * f x) = a * ev P f := by
  simp only [ev, mul_left_comm (weight P _), tsum_mul_left]

private theorem condExp_eq (P : PMF Ω) (f : Ω → ℝ) (c : Ω → C) (x : Ω) :
    condExp P f c x = ev P (restrict (fun y => c y = c x) f) /
      ev P (restrict (fun y => c y = c x) (fun _ => 1)) := by
  classical
  unfold condExp prob ev
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · congr 1 <;> apply tsum_congr <;> intro y <;> by_cases h : c y = c x <;>
      simp [restrict, weight, h]
  · intro y
    by_cases h : c y = c x <;> simp [h, P.apply_ne_top]

private theorem condExp_bound (P : PMF Ω) {f : Ω → ℝ} (c : Ω → C) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) (x : Ω) : |condExp P f c x| ≤ M := by
  classical
  let r : Ω → Prop := fun y => c y = c x
  have h₁ : Bounded (restrict r (fun _ => 1)) := bounded_restrict ⟨1, by simp⟩
  have h₂ : Bounded (restrict r f) := bounded_restrict ⟨M, hf⟩
  have hmass : 0 ≤ ev P (restrict r (fun _ => 1)) := tsum_nonneg fun y => by
    apply mul_nonneg ENNReal.toReal_nonneg
    by_cases h : r y <;> simp [restrict, h]
  have hle : |ev P (restrict r f)| ≤ M * ev P (restrict r (fun _ => 1)) := by
    rw [← ev_const_mul, abs_le]
    have hb : Bounded (fun y => M * restrict r (fun _ => 1) y) :=
      bounded_mul ⟨|M|, fun _ => le_rfl⟩ h₁
    constructor
    · rw [← neg_one_mul (ev P (fun y => M * restrict r (fun _ => 1) y)), ← ev_const_mul]
      apply (summable_ev P (bounded_mul ⟨1, by simp⟩ hb)).tsum_le_tsum _ (summable_ev P h₂)
      intro y
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      by_cases hy : r y
      · simpa [restrict, hy] using (abs_le.mp (hf y)).1
      · simp [restrict, hy]
    · apply (summable_ev P h₂).tsum_le_tsum _ (summable_ev P hb)
      intro y
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      by_cases hy : r y
      · simpa [restrict, hy] using (abs_le.mp (hf y)).2
      · simp [restrict, hy]
  rw [condExp_eq]
  change |ev P (restrict r f) / ev P (restrict r (fun _ => 1))| ≤ M
  rcases hmass.eq_or_lt with hzero | hpos
  · simp [← hzero, hM]
  · rw [abs_div, abs_of_nonneg hmass, div_le_iff₀ hpos]
    exact hle

private theorem bounded_condExp (P : PMF Ω) {f : Ω → ℝ} (c : Ω → C) (hf : Bounded f) :
    Bounded (condExp P f c) := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨max M 0, fun x => condExp_bound P c (le_max_right _ _)
    (fun y => (hM y).trans (le_max_left _ _)) x⟩

private theorem condExp_same (P : PMF Ω) (f : Ω → ℝ) (c : Ω → C) {x y : Ω}
    (h : c x = c y) : condExp P f c x = condExp P f c y := by
  simp only [condExp_eq, h]

private theorem condExp_add (P : PMF Ω) {f g : Ω → ℝ} (c : Ω → C)
    (hf : Bounded f) (hg : Bounded g) (x : Ω) :
    condExp P (fun y => f y + g y) c x = condExp P f c x + condExp P g c x := by
  classical
  simp only [condExp_eq, ← add_div]
  congr 1
  rw [← ev_add P (bounded_restrict hf) (bounded_restrict hg)]
  congr 1
  funext y
  by_cases h : c y = c x <;> simp [restrict, h]

-- The residual of a conditional expectation has zero weighted sum on every fiber.
private theorem residual_zero (P : PMF Ω) {f : Ω → ℝ} (c : Ω → C) (hf : Bounded f) (v : C) :
    ev P (restrict (fun x => c x = v) (fun x => f x - condExp P f c x)) = 0 := by
  classical
  by_cases h : ∃ x, c x = v
  · obtain ⟨x, hx⟩ := h
    let r : Ω → Prop := fun y => c y = v
    let mass := ev P (restrict r (fun _ => 1))
    let num := ev P (restrict r f)
    have hsum : Summable (fun y => weight P y * restrict r (fun _ => 1) y) :=
      summable_ev P (bounded_restrict ⟨1, by simp⟩)
    have hfun : restrict r (fun y => f y - condExp P f c y) =
        (fun y => restrict r f y - (num / mass) * restrict r (fun _ => 1) y) := by
      funext y
      by_cases hy : c y = v
      · have hc := condExp_same P f c (hy.trans hx.symm)
        have hce : condExp P f c y = num / mass := by
          rw [hc, condExp_eq, hx]
        simp [restrict, r, hy, hce]
      · simp [restrict, r, hy]
    change ev P (restrict r (fun y => f y - condExp P f c y)) = 0
    rw [hfun, ev_sub P (bounded_restrict hf)
      (bounded_mul ⟨|num / mass|, fun _ => le_rfl⟩ (bounded_restrict ⟨1, by simp⟩)), ev_const_mul]
    change num - num / mass * mass = 0
    by_cases hmass : mass = 0
    · have hnum : num = 0 := by
        apply tsum_zero_of_forall
        intro y
        by_cases hy : c y = v
        · have hw : weight P y ≤ mass := by
            have hterm := hsum.le_tsum y (fun z _ => by
              apply mul_nonneg ENNReal.toReal_nonneg
              by_cases hz : c z = v <;> simp [restrict, r, hz])
            change weight P y * restrict r (fun _ => 1) y ≤ mass at hterm
            rw [show restrict r (fun _ => 1) y = 1 by simp [restrict, r, hy], mul_one] at hterm
            exact hterm
          rw [hmass] at hw
          have he : weight P y = 0 := le_antisymm hw ENNReal.toReal_nonneg
          simp [he]
        · simp [restrict, r, hy]
      simp [hnum]
    · rw [div_mul_cancel₀ _ hmass, sub_self]
  · unfold ev
    apply tsum_zero_of_forall
    intro x
    have hx : c x ≠ v := fun hx => h ⟨x, hx⟩
    simp [restrict, hx]

-- Group the weighted sum by the value of the conditioning variable.
private theorem ev_mul_of_slices_zero (P : PMF Ω) {f g : Ω → ℝ} (c : Ω → C)
    (hf : Bounded f) (hg : Bounded g) (hgconst : ∀ x y, c x = c y → g x = g y)
    (hz : ∀ v, ev P (restrict (fun x => c x = v) f) = 0) :
    ev P (fun x => f x * g x) = 0 := by
  classical
  let e := Equiv.sigmaFiberEquiv c
  unfold ev
  rw [← e.tsum_eq (fun x => weight P x * (f x * g x))]
  change (∑' x, ((fun y => weight P y * (f y * g y)) ∘ e) x) = 0
  rw [((summable_ev P (bounded_mul hf hg)).comp_injective e.injective).tsum_sigma]
  apply tsum_zero_of_forall
  intro v
  let T : Set Ω := {x | c x = v}
  change (∑' z : T, weight P z * (f z * g z)) = 0
  by_cases ht : Nonempty T
  · obtain ⟨z₀⟩ := ht
    calc
      _ = g z₀ * ∑' z : T, weight P z * f z := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro z
        rw [hgconst z z₀ (z.property.trans z₀.property.symm)]
        ring
      _ = 0 := by
        have hs := hz v
        unfold ev at hs
        rw [tsum_subtype T (fun x => weight P x * f x)]
        have he : Set.indicator {x | c x = v} (fun x => weight P x * f x) =
            (fun x => weight P x * restrict (fun y => c y = v) f x) := by
          funext x
          by_cases hx : c x = v <;> simp [Set.indicator, restrict, hx]
        rw [he, hs, mul_zero]
  · have := not_nonempty_iff.mp ht
    simp

private theorem condExp_zero_of_refinement (P : PMF Ω) {f : Ω → ℝ} (c : Ω → C) (d : Ω → D)
    (hf : Bounded f) (hcd : ∀ x y, d x = d y → c x = c y)
    (hz : ∀ v, ev P (restrict (fun x => d x = v) f) = 0) (x : Ω) :
    condExp P f c x = 0 := by
  classical
  rw [condExp_eq, ← zero_div (ev P (restrict (fun y => c y = c x) (fun _ => 1)))]
  congr 1
  have he := ev_mul_of_slices_zero P d hf
    (bounded_restrict (r := fun y => c y = c x) (f := fun _ => 1) ⟨1, by simp⟩)
    (fun a b hab => by simp only [restrict, hcd a b hab]) hz
  convert he using 1
  congr 1
  funext y
  by_cases h : c y = c x <;> simp [restrict, h]

-- Symmetry of an independent, uniform coordinate preserves the zero fiber sums.
private theorem zero_with_uniform_coord [Fintype W] (P : PMF Ω) {f : Ω → ℝ}
    (c : Ω → C) (w : Ω → W) (hf : Bounded f)
    (swapCoord : W → W → Ω ≃ Ω)
    (hp : ∀ a b x, weight P (swapCoord a b x) = weight P x)
    (hc : ∀ a b x, c (swapCoord a b x) = c x)
    (hr : ∀ a b x, f (swapCoord a b x) = f x)
    (hw : ∀ a b x, w (swapCoord a b x) = b ↔ w x = a)
    (hz : ∀ v, ev P (restrict (fun x => c x = v) f) = 0) (z : C × W) :
    ev P (restrict (fun x => (c x, w x) = z) f) = 0 := by
  classical
  let slice (b : W) := ev P (restrict (fun x => c x = z.1 ∧ w x = b) f)
  have hsame (b : W) : slice z.2 = slice b := by
    let e := swapCoord z.2 b
    unfold slice ev
    rw [← e.tsum_eq (fun x => weight P x * restrict (fun y => c y = z.1 ∧ w y = b) f x)]
    apply tsum_congr
    intro x
    simp only [e, restrict, hp, hc, hr, hw]
    by_cases h : c x = z.1 ∧ w x = z.2 <;> simp [h]
  have hsum : (∑ b, slice b) = 0 := by
    unfold slice ev
    rw [← Summable.tsum_finsetSum (fun b _ => summable_ev P (bounded_restrict hf))]
    calc
      _ = ev P (restrict (fun x => c x = z.1) f) := by
        apply tsum_congr
        intro x
        rw [← Finset.mul_sum]
        by_cases h : c x = z.1 <;> simp [restrict, h, eq_comm]
      _ = 0 := hz z.1
  have hcard : (Fintype.card W : ℝ) ≠ 0 := by
    have : Nonempty W := ⟨z.2⟩
    exact_mod_cast Fintype.card_ne_zero
  have hzero : slice z.2 = 0 := by
    simp_rw [← hsame] at hsum
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hcard
  simpa only [slice, Prod.ext_iff] using hzero

-- Orthogonality to the refined observations gives the one-step variance decomposition.
private theorem variance_step (P : PMF Ω) {f g : Ω → ℝ} (c c' : Ω → C) (d : Ω → D)
    (hf : Bounded f) (hg : Bounded g)
    (hc' : ∀ x y, d x = d y → c' x = c' y)
    (hgconst : ∀ x y, d x = d y →
      g x + condExp P f c x = g y + condExp P f c y)
    (hz : ∀ v, ev P (restrict (fun x => d x = v) (fun x => f x - condExp P f c x)) = 0) :
    condVar P (fun x => f x + g x) c' = condVar P f c +
      condVar P (fun x => g x + condExp P f c x) c' := by
  let r := fun x => f x - condExp P f c x
  let u := fun x => g x + condExp P f c x
  let q := fun x => u x - condExp P u c' x
  have hr : Bounded r := bounded_sub hf (bounded_condExp P c hf)
  have hu : Bounded u := bounded_add hg (bounded_condExp P c hf)
  have hq : Bounded q := bounded_sub hu (bounded_condExp P c' hu)
  have he : ∀ x, f x + g x - condExp P (fun y => f y + g y) c' x = r x + q x := by
    intro x
    have hfun : (fun y => f y + g y) = fun y => r y + u y := by
      funext y
      dsimp [r, u]
      ring
    have hzero := condExp_zero_of_refinement P c' d hr hc' hz x
    rw [hfun, condExp_add P c' hr hu, hzero, zero_add]
    dsimp [q]
    ring
  have horth := ev_mul_of_slices_zero P d hr hq (fun x y h => by
    dsimp [q]
    have hxy : u x = u y := hgconst x y h
    rw [hxy, condExp_same P u c' (hc' x y h)]) hz
  change ev P (fun x => (f x + g x - condExp P (fun y => f y + g y) c' x) ^ 2) =
    ev P (fun x => r x ^ 2) + ev P (fun x => q x ^ 2)
  simp_rw [he, add_sq]
  have hrs : Bounded (fun x => r x ^ 2) := by simpa only [pow_two] using bounded_mul hr hr
  have hqs : Bounded (fun x => q x ^ 2) := by simpa only [pow_two] using bounded_mul hq hq
  have hcross : Bounded (fun x => 2 * r x * q x) :=
    bounded_mul (bounded_mul ⟨2, by norm_num⟩ hr) hq
  rw [ev_add P (bounded_add hrs hcross) hqs, ev_add P hrs hcross]
  simp_rw [mul_assoc (2 : ℝ)]
  rw [ev_const_mul, horth, mul_zero, add_zero]

variable {d k : ℕ} {Ρ G : Type}


private def prefixSum {A : Type*} [AddCommMonoid A] (f : Fin d → A) (n : ℕ) : A :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < n), f i

private theorem prefix_succ {A : Type*} [AddCommMonoid A] (f : Fin d → A) (i : Fin d) :
    prefixSum f (i.val + 1) = prefixSum f i.val + f i := by
  classical
  have h : Finset.univ.filter (fun j : Fin d => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin d => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [prefixSum, h, Finset.sum_insert (by simp), add_comm]
  rfl

private theorem jointLaw_apply [AddCommGroup G] [NeZero k] (S : NoisySketch d k Ρ G) (ω : KeySample d k Ρ G) :
    S.jointLaw ω = S.law (ω.1, ω.2.1) * (Fintype.card (HardSample d k) : ENNReal)⁻¹ := by
  classical
  rcases ω with ⟨ρ, N, h⟩
  rw [NoisySketch.jointLaw, PMF.bind_apply, tsum_eq_single (ρ, N)]
  · rw [PMF.map_apply, tsum_eq_single h]
    · simp [hardLaw, PMF.uniformOfFintype_apply]
    · intro y hy
      simp [Ne.symm hy]
  · rintro ⟨ρ', N'⟩ hpn
    have hmap : (PMF.map (fun y => (ρ', N', y)) (hardLaw d k)) (ρ, N, h) = 0 := by
      rw [PMF.map_apply]
      apply ENNReal.tsum_eq_zero.mpr
      intro y
      have hn : (ρ, N, h) ≠ (ρ', N', y) := by
        intro hxy
        exact hpn (congrArg (fun z : KeySample d k Ρ G => (z.1, z.2.1)) hxy.symm)
      simp [hn]
    rw [hmap, mul_zero]

private def coordinateSwap (i : Fin d) (a b : Str d k) :
    KeySample d k Ρ G ≃ KeySample d k Ρ G := by
  classical
  exact (Equiv.refl Ρ).prodCongr ((Equiv.refl G).prodCongr
    ((Equiv.refl (Str d k)).prodCongr (Equiv.piCongrRight fun j =>
      if j = i then Equiv.swap a b else Equiv.refl (Str d k))))

private theorem swap_same_item (i t : Fin d) (hti : t ≠ i) (a b : Str d k)
    (x : KeySample d k Ρ G) : (coordinateSwap i a b x).2.2.V t = x.2.2.V t := by
  simp [coordinateSwap, HardSample.V, hti]

private theorem swap_coord (i : Fin d) (a b : Str d k) (x : KeySample d k Ρ G) :
    (coordinateSwap i a b x).2.2.2 i = b ↔ x.2.2.2 i = a := by
  classical
  have he : (coordinateSwap i a b x).2.2.2 i = Equiv.swap a b (x.2.2.2 i) := by
    simp [coordinateSwap]
  rw [he]
  calc
    _ ↔ Equiv.swap a b (x.2.2.2 i) = Equiv.swap a b a := by simp
    _ ↔ _ := (Equiv.swap a b).apply_eq_iff_eq

private def digitTerm (σ : Ρ → Str d k → ℝ) (i : Fin d) (x : KeySample d k Ρ G) : ℝ :=
  σ x.1 (x.2.2.V i) * digitCmp i x

private theorem digitTerm_bound {σ : Ρ → Str d k → ℝ} (hσ : IsSign σ) (i : Fin d)
    (x : KeySample d k Ρ G) : |digitTerm σ i x| ≤ 1 := by
  have h : |σ x.1 (x.2.2.V i)| = 1 := by
    rcases hσ x.1 (x.2.2.V i) with h | h <;> rw [h] <;> norm_num
  rw [digitTerm, abs_mul, h, one_mul]
  unfold digitCmp
  split <;> norm_num

private def obs [AddCommGroup G] (S : NoisySketch d k Ρ G) (n : ℕ) (x : KeySample d k Ρ G) : Ρ × Str d k × G :=
  (x.1, x.2.2.X, S.stateUpTo n x)

private theorem variance_prefix_step [AddCommGroup G] [NeZero k] (S : NoisySketch d k Ρ G) (σ : Ρ → Str d k → ℝ)
    (hσ : IsSign σ) (i : Fin d) :
    condVar S.jointLaw (fun x => prefixSum (fun t => digitTerm σ t x) (i.val + 1)) (obs S (i.val + 1)) =
    condVar S.jointLaw (fun x => prefixSum (fun t => digitTerm σ t x) i.val) (obs S i.val) +
    digitVar S σ i := by
  classical
  let f := fun x : KeySample d k Ρ G => prefixSum (fun t => digitTerm σ t x) i.val
  let g := digitTerm (G := G) σ i
  let c := obs S i.val
  let c' := obs S (i.val + 1)
  let w := fun x : KeySample d k Ρ G => x.2.2.2 i
  let e := fun (a b : Str d k) => coordinateSwap (Ρ := Ρ) (G := G) i a b
  have hf : Bounded f := by
    refine ⟨↑(Finset.univ.filter (fun t : Fin d => t.val < i.val)).card, fun x => ?_⟩
    calc
      |f x| ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin d => t.val < i.val), |digitTerm σ t x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin d => t.val < i.val), (1 : ℝ) :=
        Finset.sum_le_sum fun t _ => digitTerm_bound hσ t x
      _ = _ := by simp
  have hg : Bounded g := ⟨1, digitTerm_bound hσ i⟩
  have hc (a b) (x : KeySample d k Ρ G) : c (e a b x) = c x := by
    refine Prod.ext ?_ ?_
    · rfl
    refine Prod.ext ?_ ?_
    · rfl
    change S.stateUpTo i.val (e a b x) = S.stateUpTo i.val x
    unfold NoisySketch.stateUpTo
    apply congrArg (x.2.1 + ·)
    apply Finset.sum_congr rfl
    intro t ht
    have hti : t ≠ i := ne_of_lt (Finset.mem_filter.mp ht).2
    change S.item x.1 ((e a b x).2.2.V t) = S.item x.1 (x.2.2.V t)
    rw [swap_same_item i t hti]
  have hswap_f (a b) (x : KeySample d k Ρ G) : f (e a b x) = f x := by
    apply Finset.sum_congr rfl
    intro t ht
    have hti : t ≠ i := ne_of_lt (Finset.mem_filter.mp ht).2
    have hV := swap_same_item i t hti a b x
    change digitTerm σ t (e a b x) = digitTerm σ t x
    have hX : (e a b x).2.2.X = x.2.2.X := rfl
    have hρ : (e a b x).1 = x.1 := rfl
    simp only [digitTerm, digitCmp, hV, hX, hρ, e]
  have hstate (x : KeySample d k Ρ G) : S.stateUpTo (i.val + 1) x =
      S.stateUpTo i.val x + S.item x.1 (x.2.2.V i) := by
    change x.2.1 + prefixSum (fun t => S.item x.1 (x.2.2.V t)) (i.val + 1) = _
    rw [prefix_succ, ← add_assoc]
    rfl
  have hslices := zero_with_uniform_coord S.jointLaw c w (bounded_sub hf (bounded_condExp _ _ hf)) e
    (fun a b x => by simp only [weight, jointLaw_apply]; rfl)
    hc
    (fun a b x => by rw [hswap_f a b x, condExp_same _ f c (hc a b x)])
    (swap_coord i)
    (residual_zero _ c hf)
  have hVeq {x y : KeySample d k Ρ G} (h : (c x, w x) = (c y, w y)) :
      x.2.2.V i = y.2.2.V i := by
    have hx := congrArg (fun z : (Ρ × Str d k × G) × Str d k => z.1.2.1) h
    have hw := congrArg Prod.snd h
    change x.2.2.X = y.2.2.X at hx
    change x.2.2.2 i = y.2.2.2 i at hw
    change splice x.2.2.X (x.2.2.2 i) i = splice y.2.2.X (y.2.2.2 i) i
    rw [hx, hw]
  have hstep := variance_step S.jointLaw c c' (fun x => (c x, w x)) hf hg
    (fun x y h => by
      have hobs := congrArg Prod.fst h
      simp only [c, obs, Prod.ext_iff] at hobs
      simp only [c', obs, hstate, hobs.1, hobs.2.1, hobs.2.2, hVeq h])
    (fun x y h => by
      have hobs := congrArg Prod.fst h
      rw [condExp_same _ f c hobs]
      have hp : x.1 = y.1 := congrArg (fun z : Ρ × Str d k × G => z.1) hobs
      have hx : x.2.2.X = y.2.2.X := congrArg (fun z : Ρ × Str d k × G => z.2.1) hobs
      simp only [g, digitTerm, digitCmp, hp, hx, hVeq h])
    hslices
  simp_rw [prefix_succ]
  exact hstep

private theorem sum_steps (f g : ℕ → ℝ) (n : ℕ) (h0 : f 0 = 0)
    (h : ∀ j < n, f (j + 1) = f j + g j) : f n = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Finset.sum_range_succ, h n (Nat.lt_succ_self n),
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

end TurnstileRank.TightBounds

open TurnstileRank.TightBounds

/-- The expected conditional variance of the digit rank is the sum of the digitwise variances. -/
theorem solution (k : ℕ) [NeZero k] (_hk : KeyBase k) (d : ℕ) {Ρ G : Type} [AddCommGroup G]
    (S : NoisySketch d k Ρ G) (σ : Ρ → Str d k → ℝ) (hσ : IsSign σ) :
    condVar S.jointLaw (digitRank σ) (fun ω => (ω.1, ω.2.2.X, S.state ω)) =
      ∑ i : Fin d, digitVar S σ i := by
  classical
  let F (n : ℕ) := condVar S.jointLaw (fun x => prefixSum (fun t => digitTerm σ t x) n) (obs S n)
  let g (n : ℕ) := if h : n < d then digitVar S σ ⟨n, h⟩ else 0
  have hzero : F 0 = 0 := by simp [F, prefixSum, condVar, condExp]
  have hstep (j : ℕ) (hj : j < d) : F (j + 1) = F j + g j := by
    simpa only [F, g, dif_pos hj] using variance_prefix_step S σ hσ ⟨j, hj⟩
  have hfull : F d = condVar S.jointLaw (digitRank σ) (fun ω => (ω.1, ω.2.2.X, S.state ω)) := by
    have hp : (fun x => prefixSum (fun t => digitTerm σ t x) d) = digitRank (G := G) σ := by
      funext x
      simp [prefixSum, digitTerm, digitRank, Fin.is_lt]
    change condVar S.jointLaw _ _ = _
    rw [hp]
    rfl
  rw [← hfull, sum_steps F g d hzero hstep, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => dif_pos i.isLt
