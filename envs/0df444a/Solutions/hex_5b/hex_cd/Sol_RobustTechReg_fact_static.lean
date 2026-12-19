-- Prove2me | solution 1 for RobustTechReg.fact_static
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:05:28.53666+00:00
-- url     : https://prove2.me/submissions/511b36f3-1cb2-4161-bf12-dd378eed19c5

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_12.hex_93.Def_RobustTechReg_staticTax

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

namespace FactStatic

/-- The argmax set of `W(µ, ·)` over the technology space. -/
def argmaxSet (v : StatePayoff) (L : TechSpace) (μ : ℝ) : Set ℝ :=
  {l | l ∈ L.carrier ∧ ∀ l' ∈ L.carrier, v.ind μ l' ≤ v.ind μ l}

lemma contOn_ind {v : StatePayoff} (hv : IsPrincipalPayoff v) (L : TechSpace) (μ : ℝ) :
    ContinuousOn (fun l => v.ind μ l) L.carrier := by
  have h1 := hv.good_C1.continuousOn.mono L.nonneg
  have h0 := hv.bad_C1.continuousOn.mono L.nonneg
  unfold StatePayoff.ind
  exact (continuousOn_const.mul h1).add (continuousOn_const.mul h0)

lemma argmax_closed {v : StatePayoff} (hv : IsPrincipalPayoff v) (L : TechSpace) (μ : ℝ) :
    IsClosed (argmaxSet v L μ) := by
  have hC : IsClosed L.carrier := L.isCompact.isClosed
  have : argmaxSet v L μ = ⋂ l' ∈ L.carrier, (L.carrier ∩ {l | v.ind μ l' ≤ v.ind μ l}) ∪
      (L.carrier ∩ ∅) := by
    ext l
    simp only [argmaxSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff,
      Set.mem_empty_iff_false, and_false, or_false]
    constructor
    · rintro ⟨hl, h⟩ l' hl'; exact ⟨hl, h l' hl'⟩
    · intro h
      obtain ⟨x, hx⟩ := L.nonempty
      exact ⟨(h x hx).1, fun l' hl' => (h l' hl').2⟩
  rw [this]
  refine isClosed_biInter fun l' _ => ?_
  rw [Set.inter_empty, Set.union_empty]
  exact (contOn_ind hv L μ).preimage_isClosed_of_isClosed hC isClosed_Ici

lemma argmax_nonempty {v : StatePayoff} (hv : IsPrincipalPayoff v) (L : TechSpace) (μ : ℝ) :
    (argmaxSet v L μ).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := L.isCompact.exists_isMaxOn L.nonempty (contOn_ind hv L μ)
  exact ⟨x, hx, fun l' hl' => hmax hl'⟩

lemma staticOpt_mem {v : StatePayoff} (hv : IsPrincipalPayoff v) (L : TechSpace) (μ : ℝ) :
    staticOpt v L μ ∈ argmaxSet v L μ := by
  have hcpt : IsCompact (argmaxSet v L μ) :=
    L.isCompact.of_isClosed_subset (argmax_closed hv L μ) fun l hl => hl.1
  exact hcpt.sSup_mem (argmax_nonempty hv L μ)

lemma le_staticOpt {v : StatePayoff} (L : TechSpace) (μ : ℝ) {l : ℝ}
    (hl : l ∈ argmaxSet v L μ) : l ≤ staticOpt v L μ :=
  le_csSup (L.isCompact.bddAbove.mono fun x hx => hx.1) hl

end FactStatic

open FactStatic in
/-- **Fact** (Online Appendix VII, p. OA-27). -/
theorem fact_static_aux (L : TechSpace) (Lbar : ℝ) (hLbar : 0 < Lbar) (hL : L.carrier = Set.Icc 0 Lbar)
    (v : StatePayoff) (hv : IsPrincipalPayoff v) :
    StrictMonoOn (staticOpt v L) {μ | μ ∈ Set.Icc (lowBelief v L) 1 ∧
      staticOpt v L μ ∈ Set.Ioo (0 : ℝ) Lbar ∧ deriv v.bad (staticOpt v L μ) < 0} := by
  intro μ₁ h₁ μ₂ h₂ hμ
  set l₁ := staticOpt v L μ₁ with hl₁
  set l₂ := staticOpt v L μ₂ with hl₂
  have m₁ := staticOpt_mem hv L μ₁
  have m₂ := staticOpt_mem hv L μ₂
  -- monotonicity (Topkis): `l₁ ≤ l₂`
  have hle : l₁ ≤ l₂ := by
    by_contra hcon
    push Not at hcon
    have hmem : l₁ ∈ argmaxSet v L μ₂ := by
      refine ⟨m₁.1, fun l' hl' => le_trans (m₂.2 l' hl') ?_⟩
      have h0 : 0 ≤ (0:ℝ) := le_refl _
      have hl20 : (0:ℝ) ≤ l₂ := L.nonneg m₂.1
      have hl10 : (0:ℝ) ≤ l₁ := L.nonneg m₁.1
      have g1 : v.good l₂ < v.good l₁ := hv.good_strictMono hl20 hl10 hcon
      have g0 : v.bad l₁ < v.bad l₂ := hv.bad_strictAnti hl20 hl10 hcon
      have hopt := m₁.2 l₂ m₂.1
      simp only [StatePayoff.ind] at hopt ⊢
      nlinarith
    exact absurd (le_staticOpt L μ₂ hmem) (not_le.2 hcon)
  refine lt_of_le_of_ne hle fun heq => ?_
  -- strictness from the first-order conditions
  obtain ⟨_, hint, hd⟩ := h₁
  have hint' : l₁ ∈ Set.Ioo (0:ℝ) Lbar := hint
  have hpos : (0:ℝ) < l₁ := hint'.1
  have hnhds : Set.Icc 0 Lbar ∈ 𝓝 l₁ := Icc_mem_nhds hint'.1 hint'.2
  have hIci : Set.Ici (0:ℝ) ∈ 𝓝 l₁ := Ici_mem_nhds hpos
  have d1 : DifferentiableAt ℝ v.good l₁ :=
    (hv.good_C1.contDiffAt hIci).differentiableAt (by norm_num)
  have d0 : DifferentiableAt ℝ v.bad l₁ :=
    (hv.bad_C1.contDiffAt hIci).differentiableAt (by norm_num)
  have foc : ∀ μ, l₁ ∈ argmaxSet v L μ →
      μ * deriv v.good l₁ + (1 - μ) * deriv v.bad l₁ = 0 := by
    intro μ hm
    have hmax : IsLocalMax (fun l => v.ind μ l) l₁ := by
      filter_upwards [hnhds] with x hx
      rw [← hL] at hx
      exact hm.2 x hx
    have hder : HasDerivAt (fun l => v.ind μ l) (μ * deriv v.good l₁ + (1 - μ) * deriv v.bad l₁) l₁ := by
      unfold StatePayoff.ind
      exact (d1.hasDerivAt.const_mul μ).add (d0.hasDerivAt.const_mul (1 - μ))
    exact hmax.hasDerivAt_eq_zero hder
  have e1 := foc μ₁ m₁
  have e2 := foc μ₂ (by rw [heq]; exact m₂)
  have hd' : deriv v.bad l₁ < 0 := hd
  have hdiff : deriv v.good l₁ = deriv v.bad l₁ := by
    have : (μ₂ - μ₁) * (deriv v.good l₁ - deriv v.bad l₁) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  rw [hdiff] at e1
  have : deriv v.bad l₁ = 0 := by linarith
  linarith

end RobustTechReg

open RobustTechReg in
theorem solution (L : TechSpace) (Lbar : ℝ) (hLbar : 0 < Lbar) (hL : L.carrier = Set.Icc 0 Lbar)
    (v : StatePayoff) (hv : IsPrincipalPayoff v) :
    StrictMonoOn (staticOpt v L) {μ | μ ∈ Set.Icc (lowBelief v L) 1 ∧
      staticOpt v L μ ∈ Set.Ioo (0 : ℝ) Lbar ∧ deriv v.bad (staticOpt v L μ) < 0} :=
  fact_static_aux L Lbar hLbar hL v hv
