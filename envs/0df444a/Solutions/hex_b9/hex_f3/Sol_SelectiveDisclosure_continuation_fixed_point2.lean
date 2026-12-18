-- Prove2me | solution 1 for SelectiveDisclosure.continuation_fixed_point2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:55:23.361842+00:00
-- url     : https://prove2.me/submissions/bc12042d-a656-4615-ac87-df6ce0ccf264

import Mathlib
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment
import Theorems.hex_f8.hex_a6.Thm_FanGlicksberg_kakutani_fan_glicksberg

/-! A finite-dimensional fixed point for the continuation game after an initial deviation, with an
additional player choosing from a compact convex set: a mixed receiver reply at the pooling
information set, a threshold concealment rule of the revealing types, and a best reply `y ∈ K`
of a further type whose payoff `f v y` depends on the pooling value `v`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Topology

namespace SelectiveDisclosure

namespace FixedPt2

variable {Θ A Y : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- the domain `Δ(A) × [0,1]^Θ × K` -/
def dom (Θ A : Type*) [Fintype Θ] [Fintype A] (K : Set Y) : Set ((A → ℝ) × (Θ → ℝ) × Y) :=
  stdSimplex ℝ A ×ˢ (Set.Icc (0 : Θ → ℝ) 1 ×ˢ K)

theorem dom_compact {K : Set Y} (hK : IsCompact K) : IsCompact (dom Θ A K) :=
  (isCompact_stdSimplex (𝕜 := ℝ) (ι := A)).prod (isCompact_Icc.prod hK)

theorem dom_convex {K : Set Y} (hK : Convex ℝ K) : Convex ℝ (dom Θ A K) :=
  (convex_stdSimplex ℝ A).prod ((convex_Icc _ _).prod hK)

/-- the sender's payoff from a mixed receiver action -/
def val (E : Environment Θ A) (l : A → ℝ) : ℝ := ∑ a, l a * E.us a

theorem continuous_val (E : Environment Θ A) : Continuous (val E) := by
  unfold val
  exact continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const

/-- the correspondence -/
def corr (E : Environment Θ A) (K : Set Y) (f : ℝ → Y → ℝ) (β : (Θ → ℝ) → Y → (Θ → ℝ))
    (w : Θ → ℝ) (x : (A → ℝ) × (Θ → ℝ) × Y) : Set ((A → ℝ) × (Θ → ℝ) × Y) :=
  {z | z ∈ dom Θ A K ∧ (∀ a, z.1 a ≠ 0 → a ∈ E.Astar (β x.2.1 x.2.2)) ∧
    (∀ θ, w θ < val E x.1 → z.2.1 θ = 1) ∧ (∀ θ, val E x.1 < w θ → z.2.1 θ = 0) ∧
    (∀ y' ∈ K, f (val E x.1) y' ≤ f (val E x.1) z.2.2)}

theorem astar_ne [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) : (E.Astar π).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => E.recvPayoff π a)
    Finset.univ_nonempty
  exact ⟨a, fun a' => ha a' (Finset.mem_univ a')⟩

theorem corr_nonempty [Nonempty A] (E : Environment Θ A) {K : Set Y} (hKne : K.Nonempty)
    (hKc : IsCompact K) {f : ℝ → Y → ℝ} (hf : Continuous fun q : ℝ × Y => f q.1 q.2)
    (β : (Θ → ℝ) → Y → (Θ → ℝ)) (w : Θ → ℝ) (x : (A → ℝ) × (Θ → ℝ) × Y) :
    (corr E K f β w x).Nonempty := by
  classical
  obtain ⟨a0, ha0⟩ := astar_ne E (β x.2.1 x.2.2)
  have hcont : ContinuousOn (f (val E x.1)) K :=
    (hf.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
  obtain ⟨y0, hy0K, hy0⟩ := hKc.exists_isMaxOn hKne hcont
  refine ⟨(Pi.single a0 1, fun θ => if w θ < val E x.1 then 1 else 0, y0),
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hy0K⟩, ?_, ?_, ?_, fun y' hy' => hy0 hy'⟩
  · intro a; by_cases h : a = a0 <;> simp [h]
  · simp
  · intro θ; by_cases h : w θ < val E x.1 <;> simp [h]
  · intro θ; by_cases h : w θ < val E x.1 <;> simp [h]
  · intro a ha
    by_cases h : a = a0
    · rw [h]; exact ha0
    · simp [h] at ha
  · intro θ h; simp [h]
  · intro θ h; simp [not_lt.2 h.le]

theorem corr_convex (E : Environment Θ A) {K : Set Y} (hKconv : Convex ℝ K) {f : ℝ → Y → ℝ}
    (hfc : ∀ v, ConcaveOn ℝ K (f v)) (β : (Θ → ℝ) → Y → (Θ → ℝ)) (w : Θ → ℝ)
    (x : (A → ℝ) × (Θ → ℝ) × Y) : Convex ℝ (corr E K f β w x) := by
  intro y hy z hz s t hs ht hst
  refine ⟨dom_convex hKconv hy.1 hz.1 hs ht hst, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha
    by_cases hya : y.1 a = 0
    · rw [hya, mul_zero, zero_add] at ha
      exact hz.2.1 a (right_ne_zero_of_mul ha)
    · exact hy.2.1 a hya
  · intro θ h
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hy.2.2.1 θ h, hz.2.2.1 θ h]; linarith
  · intro θ h
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hy.2.2.2.1 θ h, hz.2.2.2.1 θ h]; simp
  · intro y' hy'
    have h1 := hy.2.2.2.2 y' hy'
    have h2 := hz.2.2.2.2 y' hy'
    have hc := (hfc (val E x.1)).2 hy.1.2.2 hz.1.2.2 hs ht hst
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hc ⊢
    calc f (val E x.1) y' = s * f (val E x.1) y' + t * f (val E x.1) y' := by
          rw [← add_mul, hst, one_mul]
      _ ≤ s * f (val E x.1) y.2.2 + t * f (val E x.1) z.2.2 := by gcongr
      _ ≤ _ := hc

theorem continuous_recv (E : Environment Θ A) {β : (Θ → ℝ) → Y → (Θ → ℝ)}
    (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2) (a : A) :
    Continuous fun q : (Θ → ℝ) × Y => E.recvPayoff (β q.1 q.2) a := by
  unfold Environment.recvPayoff
  exact continuous_finsetSum _ fun θ _ => ((continuous_apply θ).comp hβ).mul continuous_const

/-- closed graph, sequential form -/
theorem corr_limit (E : Environment Θ A) {K : Set Y} (hKc : IsCompact K) {f : ℝ → Y → ℝ}
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) {β : (Θ → ℝ) → Y → (Θ → ℝ)}
    (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2) (w : Θ → ℝ)
    {x : ℕ → (A → ℝ) × (Θ → ℝ) × Y} {x0 : (A → ℝ) × (Θ → ℝ) × Y}
    (hx : Tendsto x atTop (𝓝 x0)) {y : ℕ → (A → ℝ) × (Θ → ℝ) × Y}
    (hy : ∀ n, y n ∈ corr E K f β w (x n))
    {y0 : (A → ℝ) × (Θ → ℝ) × Y} (hy0 : Tendsto y atTop (𝓝 y0)) : y0 ∈ corr E K f β w x0 := by
  have hx1 : Tendsto (fun n => (x n).1) atTop (𝓝 x0.1) := (continuous_fst.tendsto _).comp hx
  have hx2 : Tendsto (fun n => (x n).2) atTop (𝓝 x0.2) := (continuous_snd.tendsto _).comp hx
  have hy1 : ∀ a, Tendsto (fun n => (y n).1 a) atTop (𝓝 (y0.1 a)) := fun a =>
    ((continuous_apply a).tendsto _).comp ((continuous_fst.tendsto _).comp hy0)
  have hy2 : ∀ θ, Tendsto (fun n => (y n).2.1 θ) atTop (𝓝 (y0.2.1 θ)) := fun θ =>
    ((continuous_apply θ).tendsto _).comp
      ((continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hy0))
  have hy3 : Tendsto (fun n => (y n).2.2) atTop (𝓝 y0.2.2) :=
    (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hy0)
  have hv : Tendsto (fun n => val E (x n).1) atTop (𝓝 (val E x0.1)) :=
    ((continuous_val E).tendsto _).comp hx1
  have hx2' : Tendsto (fun n => ((x n).2.1, (x n).2.2)) atTop (𝓝 (x0.2.1, x0.2.2)) := hx2
  refine ⟨(dom_compact hKc).isClosed.mem_of_tendsto hy0 (Eventually.of_forall fun n => (hy n).1),
    ?_, ?_, ?_, ?_⟩
  · intro a ha a'
    have hev : ∀ᶠ n in atTop, (y n).1 a ≠ 0 :=
      (hy1 a).eventually (isOpen_ne.mem_nhds ha)
    have hle : ∀ᶠ n in atTop, E.recvPayoff (β (x n).2.1 (x n).2.2) a' ≤
        E.recvPayoff (β (x n).2.1 (x n).2.2) a :=
      hev.mono fun n hn => (hy n).2.1 a hn a'
    exact le_of_tendsto_of_tendsto (((continuous_recv E hβ a').tendsto _).comp hx2')
      (((continuous_recv E hβ a).tendsto _).comp hx2') hle
  · intro θ h
    have hev : ∀ᶠ n in atTop, w θ < val E (x n).1 := hv.eventually (lt_mem_nhds h)
    have : ∀ᶠ n in atTop, (y n).2.1 θ = 1 := hev.mono fun n hn => (hy n).2.2.1 θ hn
    exact tendsto_nhds_unique (hy2 θ) (tendsto_const_nhds.congr' (this.mono fun n hn => hn.symm))
  · intro θ h
    have hev : ∀ᶠ n in atTop, val E (x n).1 < w θ := hv.eventually (gt_mem_nhds h)
    have : ∀ᶠ n in atTop, (y n).2.1 θ = 0 := hev.mono fun n hn => (hy n).2.2.2.1 θ hn
    exact tendsto_nhds_unique (hy2 θ) (tendsto_const_nhds.congr' (this.mono fun n hn => hn.symm))
  · intro y' hy'
    have h1 : Tendsto (fun n => f (val E (x n).1) y') atTop (𝓝 (f (val E x0.1) y')) :=
      ((hf.tendsto (val E x0.1, y')).comp (hv.prodMk_nhds tendsto_const_nhds) :)
    have h2 : Tendsto (fun n => f (val E (x n).1) (y n).2.2) atTop
        (𝓝 (f (val E x0.1) y0.2.2)) :=
      ((hf.tendsto (val E x0.1, y0.2.2)).comp (hv.prodMk_nhds hy3) :)
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => (hy n).2.2.2.2 y' hy')

theorem corr_closed (E : Environment Θ A) {K : Set Y} (hKc : IsCompact K) {f : ℝ → Y → ℝ}
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) {β : (Θ → ℝ) → Y → (Θ → ℝ)}
    (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2) (w : Θ → ℝ)
    (x : (A → ℝ) × (Θ → ℝ) × Y) : IsClosed (corr E K f β w x) := by
  refine isClosed_of_closure_subset fun y0 hy0 => ?_
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hy0
  exact corr_limit E hKc hf hβ w tendsto_const_nhds hy hlim

theorem corr_uhc (E : Environment Θ A) {K : Set Y} (hKc : IsCompact K) {f : ℝ → Y → ℝ}
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) {β : (Θ → ℝ) → Y → (Θ → ℝ)}
    (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2) (w : Θ → ℝ) :
    UpperHemicontinuousOn (corr E K f β w) (dom Θ A K) := by
  intro x0 _
  refine UpperHemicontinuousAt.upperHemicontinuousWithinAt _ ?_
  exact UpperHemicontinuousAt.of_sequences (dom_compact hKc).isSeqCompact
    (Eventually.of_forall fun x y hy => hy.1)
    fun x hx y hy y0 hy0 => corr_limit E hKc hf hβ w hx hy hy0

/-- **Continuation fixed point with a further best-replying player.** -/
theorem continuation_fixed_point2 [Nonempty A] (E : Environment Θ A) (K : Set Y)
    (hKne : K.Nonempty) (hKc : IsCompact K) (hKconv : Convex ℝ K) (f : ℝ → Y → ℝ)
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) (hfc : ∀ v, ConcaveOn ℝ K (f v))
    (β : (Θ → ℝ) → Y → (Θ → ℝ)) (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2)
    (w : Θ → ℝ) :
    ∃ (l : A → ℝ) (c : Θ → ℝ) (y : Y), (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧
      (∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) ∧ y ∈ K ∧ (∀ a, l a ≠ 0 → a ∈ E.Astar (β c y)) ∧
      (∀ θ, w θ < ∑ a, l a * E.us a → c θ = 1) ∧ (∀ θ, ∑ a, l a * E.us a < w θ → c θ = 0) ∧
      (∀ y' ∈ K, f (∑ a, l a * E.us a) y' ≤ f (∑ a, l a * E.us a) y) := by
  have hne : (dom Θ A K).Nonempty := by
    obtain ⟨a0⟩ := (inferInstance : Nonempty A)
    obtain ⟨y0, hy0⟩ := hKne
    classical
    exact ⟨(Pi.single a0 1, 0, y0), ⟨fun a => by by_cases h : a = a0 <;> simp [h], by simp⟩,
      ⟨le_refl _, zero_le_one⟩, hy0⟩
  obtain ⟨x, hxK, hx⟩ := FanGlicksberg.kakutani_fan_glicksberg (dom Θ A K) hne (dom_compact hKc)
    (dom_convex hKconv) (corr E K f β w) (corr_uhc E hKc hf hβ w) (fun x _ y hy => hy.1)
    (fun x _ => corr_nonempty E hKne hKc hf β w x) (fun x _ => corr_convex E hKconv hfc β w x)
    (fun x _ => corr_closed E hKc hf hβ w x)
  exact ⟨x.1, x.2.1, x.2.2, hx.1.1.1, hx.1.1.2, fun θ => ⟨hx.1.2.1.1 θ, hx.1.2.1.2 θ⟩, hx.1.2.2,
    hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩

end FixedPt2

end SelectiveDisclosure

open SelectiveDisclosure in
theorem solution {Θ A Y : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [Nonempty A] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (E : Environment Θ A) (K : Set Y)
    (hKne : K.Nonempty) (hKc : IsCompact K) (hKconv : Convex ℝ K) (f : ℝ → Y → ℝ)
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) (hfc : ∀ v, ConcaveOn ℝ K (f v))
    (β : (Θ → ℝ) → Y → (Θ → ℝ)) (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2)
    (w : Θ → ℝ) :
    ∃ (l : A → ℝ) (c : Θ → ℝ) (y : Y), (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧
      (∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) ∧ y ∈ K ∧ (∀ a, l a ≠ 0 → a ∈ E.Astar (β c y)) ∧
      (∀ θ, w θ < ∑ a, l a * E.us a → c θ = 1) ∧ (∀ θ, ∑ a, l a * E.us a < w θ → c θ = 0) ∧
      (∀ y' ∈ K, f (∑ a, l a * E.us a) y' ≤ f (∑ a, l a * E.us a) y) := by
  classical
  exact FixedPt2.continuation_fixed_point2 E K hKne hKc hKconv f hf hfc β hβ w
