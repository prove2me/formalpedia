-- Prove2me | solution 1 for SelectiveDisclosure.continuation_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:01:44.129126+00:00
-- url     : https://prove2.me/submissions/21e7dc94-906d-4c6f-a84b-9b8915a7a58c

import Mathlib
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment
import Theorems.hex_f8.hex_a6.Thm_FanGlicksberg_kakutani_fan_glicksberg

/-! A finite-dimensional fixed point for the continuation game after an initial deviation:
a mixed receiver reply at the deviation information set together with a threshold concealment
rule of the strategic types. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Topology

namespace SelectiveDisclosure

namespace FixedPt

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]

/-- the domain `Δ(A) × [0,1]^Θ` -/
def dom (Θ A : Type*) [Fintype Θ] [Fintype A] : Set ((A → ℝ) × (Θ → ℝ)) :=
  stdSimplex ℝ A ×ˢ Set.Icc (0 : Θ → ℝ) 1

theorem dom_compact : IsCompact (dom Θ A) :=
  (isCompact_stdSimplex (𝕜 := ℝ) (ι := A)).prod isCompact_Icc

theorem dom_convex : Convex ℝ (dom Θ A) :=
  (convex_stdSimplex ℝ A).prod (convex_Icc _ _)

theorem dom_closed : IsClosed (dom Θ A) := dom_compact.isClosed

/-- the sender's payoff from a mixed receiver action -/
def val (E : Environment Θ A) (l : A → ℝ) : ℝ := ∑ a, l a * E.us a

theorem continuous_val (E : Environment Θ A) : Continuous (val E) := by
  unfold val
  exact continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const

/-- the correspondence -/
def corr (E : Environment Θ A) (β : (Θ → ℝ) → (Θ → ℝ)) (w : Θ → ℝ)
    (x : (A → ℝ) × (Θ → ℝ)) : Set ((A → ℝ) × (Θ → ℝ)) :=
  {y | y ∈ dom Θ A ∧ (∀ a, y.1 a ≠ 0 → a ∈ E.Astar (β x.2)) ∧
    (∀ θ, w θ < val E x.1 → y.2 θ = 1) ∧ (∀ θ, val E x.1 < w θ → y.2 θ = 0)}

theorem astar_ne [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) : (E.Astar π).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => E.recvPayoff π a)
    Finset.univ_nonempty
  exact ⟨a, fun a' => ha a' (Finset.mem_univ a')⟩

theorem corr_nonempty [Nonempty A] (E : Environment Θ A) (β : (Θ → ℝ) → (Θ → ℝ)) (w : Θ → ℝ)
    (x : (A → ℝ) × (Θ → ℝ)) : (corr E β w x).Nonempty := by
  classical
  obtain ⟨a0, ha0⟩ := astar_ne E (β x.2)
  refine ⟨(Pi.single a0 1, fun θ => if w θ < val E x.1 then 1 else 0),
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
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

theorem corr_convex (E : Environment Θ A) (β : (Θ → ℝ) → (Θ → ℝ)) (w : Θ → ℝ)
    (x : (A → ℝ) × (Θ → ℝ)) : Convex ℝ (corr E β w x) := by
  intro y hy z hz s t hs ht hst
  refine ⟨dom_convex hy.1 hz.1 hs ht hst, ?_, ?_, ?_⟩
  · intro a ha
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha
    by_cases hya : y.1 a = 0
    · rw [hya, mul_zero, zero_add] at ha
      exact hz.2.1 a (right_ne_zero_of_mul ha)
    · exact hy.2.1 a hya
  · intro θ h
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hy.2.2.1 θ h, hz.2.2.1 θ h]; linarith
  · intro θ h
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hy.2.2.2 θ h, hz.2.2.2 θ h]; simp

theorem continuous_recv (E : Environment Θ A) {β : (Θ → ℝ) → (Θ → ℝ)} (hβ : Continuous β)
    (a : A) : Continuous fun c => E.recvPayoff (β c) a := by
  unfold Environment.recvPayoff
  exact continuous_finsetSum _ fun θ _ => ((continuous_apply θ).comp hβ).mul continuous_const

/-- closed graph, sequential form -/
theorem corr_limit (E : Environment Θ A) {β : (Θ → ℝ) → (Θ → ℝ)} (hβ : Continuous β)
    (w : Θ → ℝ) {x : ℕ → (A → ℝ) × (Θ → ℝ)} {x0 : (A → ℝ) × (Θ → ℝ)}
    (hx : Tendsto x atTop (𝓝 x0)) {y : ℕ → (A → ℝ) × (Θ → ℝ)} (hy : ∀ n, y n ∈ corr E β w (x n))
    {y0 : (A → ℝ) × (Θ → ℝ)} (hy0 : Tendsto y atTop (𝓝 y0)) : y0 ∈ corr E β w x0 := by
  have hx1 : Tendsto (fun n => (x n).1) atTop (𝓝 x0.1) := (continuous_fst.tendsto _).comp hx
  have hx2 : Tendsto (fun n => (x n).2) atTop (𝓝 x0.2) := (continuous_snd.tendsto _).comp hx
  have hy1 : ∀ a, Tendsto (fun n => (y n).1 a) atTop (𝓝 (y0.1 a)) := fun a =>
    ((continuous_apply a).tendsto _).comp ((continuous_fst.tendsto _).comp hy0)
  have hy2 : ∀ θ, Tendsto (fun n => (y n).2 θ) atTop (𝓝 (y0.2 θ)) := fun θ =>
    ((continuous_apply θ).tendsto _).comp ((continuous_snd.tendsto _).comp hy0)
  have hv : Tendsto (fun n => val E (x n).1) atTop (𝓝 (val E x0.1)) :=
    ((continuous_val E).tendsto _).comp hx1
  refine ⟨dom_closed.mem_of_tendsto hy0 (Eventually.of_forall fun n => (hy n).1), ?_, ?_, ?_⟩
  · intro a ha a'
    have hev : ∀ᶠ n in atTop, (y n).1 a ≠ 0 :=
      (hy1 a).eventually (isOpen_ne.mem_nhds ha)
    have hle : ∀ᶠ n in atTop, E.recvPayoff (β (x n).2) a' ≤ E.recvPayoff (β (x n).2) a :=
      hev.mono fun n hn => (hy n).2.1 a hn a'
    exact le_of_tendsto_of_tendsto (((continuous_recv E hβ a').tendsto _).comp hx2)
      (((continuous_recv E hβ a).tendsto _).comp hx2) hle
  · intro θ h
    have hev : ∀ᶠ n in atTop, w θ < val E (x n).1 := hv.eventually (lt_mem_nhds h)
    have : ∀ᶠ n in atTop, (y n).2 θ = 1 := hev.mono fun n hn => (hy n).2.2.1 θ hn
    exact tendsto_nhds_unique (hy2 θ) (tendsto_const_nhds.congr' (this.mono fun n hn => hn.symm))
  · intro θ h
    have hev : ∀ᶠ n in atTop, val E (x n).1 < w θ := hv.eventually (gt_mem_nhds h)
    have : ∀ᶠ n in atTop, (y n).2 θ = 0 := hev.mono fun n hn => (hy n).2.2.2 θ hn
    exact tendsto_nhds_unique (hy2 θ) (tendsto_const_nhds.congr' (this.mono fun n hn => hn.symm))

theorem corr_closed (E : Environment Θ A) {β : (Θ → ℝ) → (Θ → ℝ)} (hβ : Continuous β)
    (w : Θ → ℝ) (x : (A → ℝ) × (Θ → ℝ)) : IsClosed (corr E β w x) := by
  refine isClosed_of_closure_subset fun y0 hy0 => ?_
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hy0
  exact corr_limit E hβ w tendsto_const_nhds hy hlim

theorem corr_uhc (E : Environment Θ A) {β : (Θ → ℝ) → (Θ → ℝ)} (hβ : Continuous β)
    (w : Θ → ℝ) : UpperHemicontinuousOn (corr E β w) (dom Θ A) := by
  intro x0 _
  refine UpperHemicontinuousAt.upperHemicontinuousWithinAt _ ?_
  exact UpperHemicontinuousAt.of_sequences dom_compact.isSeqCompact
    (Eventually.of_forall fun x y hy => hy.1)
    fun x hx y hy y0 hy0 => corr_limit E hβ w hx hy hy0

/-- **Continuation fixed point.** For every continuous map `β` from concealment profiles
`c ∈ [0,1]^Θ` to (unnormalized) receiver beliefs, and every vector `w` of disclosure payoffs,
there are a mixed receiver action `λ ∈ Δ(A)` and a concealment profile `c` such that `λ` is
supported on best replies to `β(c)`, and `c(θ) = 1` whenever `w(θ)` is below the sender's payoff
`v = Σ_a λ(a) uˢ(a)` from `λ`, and `c(θ) = 0` whenever it is above. -/
theorem continuation_fixed_point [Nonempty A] (E : Environment Θ A)
    (β : (Θ → ℝ) → (Θ → ℝ)) (hβ : Continuous β) (w : Θ → ℝ) :
    ∃ (l : A → ℝ) (c : Θ → ℝ), (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧ (∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) ∧
      (∀ a, l a ≠ 0 → a ∈ E.Astar (β c)) ∧
      (∀ θ, w θ < ∑ a, l a * E.us a → c θ = 1) ∧ (∀ θ, ∑ a, l a * E.us a < w θ → c θ = 0) := by
  have hne : (dom Θ A).Nonempty := by
    obtain ⟨a0⟩ := (inferInstance : Nonempty A)
    classical
    exact ⟨(Pi.single a0 1, 0), ⟨fun a => by by_cases h : a = a0 <;> simp [h], by simp⟩,
      ⟨le_refl _, zero_le_one⟩⟩
  obtain ⟨x, hxK, hx⟩ := FanGlicksberg.kakutani_fan_glicksberg (dom Θ A) hne dom_compact
    dom_convex (corr E β w) (corr_uhc E hβ w) (fun x _ y hy => hy.1)
    (fun x _ => corr_nonempty E β w x) (fun x _ => corr_convex E β w x)
    (fun x _ => corr_closed E hβ w x)
  refine ⟨x.1, x.2, hx.1.1.1, hx.1.1.2, fun θ => ⟨hx.1.2.1 θ, hx.1.2.2 θ⟩, hx.2.1, hx.2.2.1,
    hx.2.2.2⟩

end FixedPt

end SelectiveDisclosure

open SelectiveDisclosure in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [Nonempty A] (E : Environment Θ A) (β : (Θ → ℝ) → (Θ → ℝ)) (hβ : Continuous β)
    (w : Θ → ℝ) :
    ∃ (l : A → ℝ) (c : Θ → ℝ), (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧ (∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) ∧
      (∀ a, l a ≠ 0 → a ∈ E.Astar (β c)) ∧
      (∀ θ, w θ < ∑ a, l a * E.us a → c θ = 1) ∧
      (∀ θ, ∑ a, l a * E.us a < w θ → c θ = 0) := by
  classical
  exact FixedPt.continuation_fixed_point E β hβ w
